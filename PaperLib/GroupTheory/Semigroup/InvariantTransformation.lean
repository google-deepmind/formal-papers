module

public import PaperLib.GroupTheory.Semigroup.PreInverse
public import PaperLib.GroupTheory.Semigroup.SurjectiveTransformation

/-!
# Invariant-Set Transformation Semigroups: Canonical Submonoids and Prior Regularity

This module develops the canonical invariant-set transformation submonoids on a type $X$ with
invariant subset $Y \subseteq X$, realized in `(Function.End X)ᵐᵒᵖ` with diagram-order
composition `(α * β).1.unop x = β.1.unop (α.1.unop x)`:

1. **The four invariant-set submonoids and restriction homomorphisms**:
   - `Semigroup.invariantEndOp X Y` ($\overline{T}(X, Y)$): maps satisfying `f '' Y ⊆ Y`.
   - `Semigroup.surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$): maps satisfying
     `f '' Y = Y`.
   - `Semigroup.bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$): maps satisfying
     `Set.BijOn f Y Y`.
   - `Semigroup.fixingEndOp X Y` ($\mathrm{Fix}(X, Y)$): maps fixing $Y$ pointwise.
   Together with the inclusion chain, the `MulEquiv` identification at `Y = Set.univ`,
   restriction homomorphisms onto `(Function.End Y)ᵐᵒᵖ`, `surjectiveEndOp Y`, and
   `(Equiv.Perm Y)ᵐᵒᵖ`, and Ganyushkin–Mazorchuk's finiteness dichotomy
   `bijectiveInvariantEndOp X Y = surjectiveInvariantEndOp X Y ↔ Y.Finite`.
2. **Units, transversal construction, and Laysirikul's regularity theorem**:
   unit characterizations across all four monoids, the inner-inverse transversal construction
   `Setoid.isTransversal_range_comp_of_isInnerInverse`, and Laysirikul's theorem that
   `Semigroup.bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) is von Neumann regular.

## Main declarations

- `Semigroup.invariantEndOp`, `Semigroup.surjectiveInvariantEndOp`,
  `Semigroup.bijectiveInvariantEndOp`, `Semigroup.fixingEndOp`: the four invariant-set submonoids.
- `Semigroup.fixingEndOp_le_bijectiveInvariantEndOp`,
  `Semigroup.bijectiveInvariantEndOp_le_surjectiveInvariantEndOp`,
  `Semigroup.surjectiveInvariantEndOp_le_invariantEndOp`,
  `Semigroup.bijectiveInvariantEndOp_le_invariantEndOp`: submonoid inclusions.
- `Semigroup.surjectiveInvariantEndOpUnivMulEquiv`,
  `Semigroup.invariantEndOp.restrictHom`, `Semigroup.surjectiveInvariantEndOp.restrictHom`,
  `Semigroup.bijectiveInvariantEndOp.restrictEquiv`,
  `Semigroup.bijectiveInvariantEndOp.restrictPermHom`,
  `Semigroup.bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff_finite`: $Y = X$
  identification, restriction maps, and finite-$Y$ collapse.
- `Semigroup.isUnit_invariantEndOp_iff`, `Semigroup.isUnit_surjectiveInvariantEndOp_iff`,
  `Semigroup.isUnit_bijectiveInvariantEndOp_iff`, `Semigroup.isUnit_fixingEndOp_iff`,
  `Setoid.isTransversal_range_comp_of_isInnerInverse`,
  `Semigroup.isRegular_bijectiveInvariantEndOp`: unit characterizations, kernel transversals from
  inner inverses, and Laysirikul's regularity theorem.

## References

* Mosarof Sarkar, Shubh N. Singh, *On certain semigroups of transformations with an invariant
  set*, arXiv:2107.00726 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. The Four Invariant-Set Submonoids and Restriction Maps -/

section InvariantSubmonoids

/-- The monoid $\overline{T}(X, Y)$ of transformations preserving `Y` (`α.unop '' Y ⊆ Y`),
realized as a submonoid of `(Function.End X)ᵐᵒᵖ` with diagram-order multiplication. -/
def invariantEndOp (X : Type*) (Y : Set X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | Set.MapsTo α.unop Y Y}
  one_mem' := Set.mapsTo_id Y
  mul_mem' hα hβ := hβ.comp hα

/-- Definitional unfolding of `Semigroup.invariantEndOp`. -/
lemma invariantEndOp_def (X : Type*) (Y : Set X) :
    (invariantEndOp X Y : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | Set.MapsTo α.unop Y Y} := rfl

/-- Membership characterization for `Semigroup.invariantEndOp`. -/
@[simp, grind =] theorem mem_invariantEndOp_iff {X : Type*} {Y : Set X}
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ invariantEndOp X Y ↔ Set.MapsTo α.unop Y Y := Iff.rfl

/-- Extensionality for `Semigroup.invariantEndOp X Y`. -/
@[ext] theorem invariantEndOp_ext {X : Type*} {Y : Set X} {α β : invariantEndOp X Y}
    (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Constructs an element of `invariantEndOp X Y` from `f : X → X` with `Set.MapsTo f Y Y`. -/
def mkInvariantEndOp {X : Type*} {Y : Set X} (f : X → X) (hf : Set.MapsTo f Y Y) :
    invariantEndOp X Y := ⟨MulOpposite.op f, hf⟩

/-- Definitional unfolding of `Semigroup.mkInvariantEndOp`. -/
lemma mkInvariantEndOp_def {X : Type*} {Y : Set X} (f : X → X) (hf : Set.MapsTo f Y Y) :
    mkInvariantEndOp f hf = ⟨MulOpposite.op f, hf⟩ := rfl

/-- Pointwise evaluation of `Semigroup.mkInvariantEndOp`. -/
@[simp, grind =] theorem mkInvariantEndOp_unop {X : Type*} {Y : Set X} (f : X → X)
    (hf : Set.MapsTo f Y Y) (x : X) : (mkInvariantEndOp f hf).val.unop x = f x := rfl

/-- The monoid $\overline{\Omega}(X, Y)$ of transformations mapping `Y` onto `Y`, realized as a
submonoid of `(Function.End X)ᵐᵒᵖ`. -/
def surjectiveInvariantEndOp (X : Type*) (Y : Set X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | α.unop '' Y = Y}
  one_mem' := Set.image_id Y
  mul_mem' {α β} hα hβ := by
    let αf : X → X := α.unop
    let βf : X → X := β.unop
    change (βf ∘ αf) '' Y = Y
    rw [Set.image_comp, hα, hβ]

/-- Definitional unfolding of `Semigroup.surjectiveInvariantEndOp`. -/
lemma surjectiveInvariantEndOp_def (X : Type*) (Y : Set X) :
    (surjectiveInvariantEndOp X Y : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | α.unop '' Y = Y} := rfl

/-- Membership characterization for `Semigroup.surjectiveInvariantEndOp`. -/
@[simp, grind =] theorem mem_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ surjectiveInvariantEndOp X Y ↔ α.unop '' Y = Y := Iff.rfl

/-- Extensionality for `Semigroup.surjectiveInvariantEndOp X Y`. -/
@[ext] theorem surjectiveInvariantEndOp_ext {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Constructs an element of `surjectiveInvariantEndOp X Y` from `f : X → X` with `f '' Y = Y`. -/
def mkSurjectiveInvariantEndOp {X : Type*} {Y : Set X} (f : X → X) (hf : f '' Y = Y) :
    surjectiveInvariantEndOp X Y := ⟨MulOpposite.op f, hf⟩

/-- Definitional unfolding of `Semigroup.mkSurjectiveInvariantEndOp`. -/
lemma mkSurjectiveInvariantEndOp_def {X : Type*} {Y : Set X} (f : X → X) (hf : f '' Y = Y) :
    mkSurjectiveInvariantEndOp f hf = ⟨MulOpposite.op f, hf⟩ := rfl

/-- Pointwise evaluation of `Semigroup.mkSurjectiveInvariantEndOp`. -/
@[simp, grind =] theorem mkSurjectiveInvariantEndOp_unop {X : Type*} {Y : Set X} (f : X → X)
    (hf : f '' Y = Y) (x : X) : (mkSurjectiveInvariantEndOp f hf).val.unop x = f x := rfl

/-- The monoid $\overline{S}(X, Y)$ of transformations restricting to a permutation of `Y`. -/
def bijectiveInvariantEndOp (X : Type*) (Y : Set X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | Set.BijOn α.unop Y Y}
  one_mem' := Set.bijOn_id Y
  mul_mem' hα hβ := hβ.comp hα

/-- Definitional unfolding of `Semigroup.bijectiveInvariantEndOp`. -/
lemma bijectiveInvariantEndOp_def (X : Type*) (Y : Set X) :
    (bijectiveInvariantEndOp X Y : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | Set.BijOn α.unop Y Y} := rfl

/-- Membership characterization for `Semigroup.bijectiveInvariantEndOp`. -/
@[simp, grind =] theorem mem_bijectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ bijectiveInvariantEndOp X Y ↔ Set.BijOn α.unop Y Y := Iff.rfl

/-- Extensionality for `Semigroup.bijectiveInvariantEndOp X Y`. -/
@[ext] theorem bijectiveInvariantEndOp_ext {X : Type*} {Y : Set X}
    {α β : bijectiveInvariantEndOp X Y} (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Constructs an element of `bijectiveInvariantEndOp X Y` from `Set.BijOn f Y Y`. -/
def mkBijectiveInvariantEndOp {X : Type*} {Y : Set X} (f : X → X) (hf : Set.BijOn f Y Y) :
    bijectiveInvariantEndOp X Y := ⟨MulOpposite.op f, hf⟩

/-- Definitional unfolding of `Semigroup.mkBijectiveInvariantEndOp`. -/
lemma mkBijectiveInvariantEndOp_def {X : Type*} {Y : Set X} (f : X → X) (hf : Set.BijOn f Y Y) :
    mkBijectiveInvariantEndOp f hf = ⟨MulOpposite.op f, hf⟩ := rfl

/-- Pointwise evaluation of `Semigroup.mkBijectiveInvariantEndOp`. -/
@[simp, grind =] theorem mkBijectiveInvariantEndOp_unop {X : Type*} {Y : Set X} (f : X → X)
    (hf : Set.BijOn f Y Y) (x : X) : (mkBijectiveInvariantEndOp f hf).val.unop x = f x := rfl

/-- The monoid $\mathrm{Fix}(X, Y)$ of transformations fixing `Y` pointwise. -/
def fixingEndOp (X : Type*) (Y : Set X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | Set.EqOn α.unop id Y}
  one_mem' _ _ := rfl
  mul_mem' {_ β} hα hβ _ hy :=
    (congrArg (β.unop : X → X) (hα hy)).trans (hβ hy)

/-- Definitional unfolding of `Semigroup.fixingEndOp`. -/
lemma fixingEndOp_def (X : Type*) (Y : Set X) :
    (fixingEndOp X Y : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | Set.EqOn α.unop id Y} := rfl

/-- Membership characterization for `Semigroup.fixingEndOp`. -/
@[simp, grind =] theorem mem_fixingEndOp_iff {X : Type*} {Y : Set X}
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ fixingEndOp X Y ↔ Set.EqOn α.unop id Y := Iff.rfl

/-- Extensionality for `Semigroup.fixingEndOp X Y`. -/
@[ext] theorem fixingEndOp_ext {X : Type*} {Y : Set X} {α β : fixingEndOp X Y}
    (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Constructs an element of `fixingEndOp X Y` from `Set.EqOn f id Y`. -/
def mkFixingEndOp {X : Type*} {Y : Set X} (f : X → X) (hf : Set.EqOn f id Y) :
    fixingEndOp X Y := ⟨MulOpposite.op f, hf⟩

/-- Definitional unfolding of `Semigroup.mkFixingEndOp`. -/
lemma mkFixingEndOp_def {X : Type*} {Y : Set X} (f : X → X) (hf : Set.EqOn f id Y) :
    mkFixingEndOp f hf = ⟨MulOpposite.op f, hf⟩ := rfl

/-- Pointwise evaluation of `Semigroup.mkFixingEndOp`. -/
@[simp, grind =] theorem mkFixingEndOp_unop {X : Type*} {Y : Set X} (f : X → X)
    (hf : Set.EqOn f id Y) (x : X) : (mkFixingEndOp f hf).val.unop x = f x := rfl

/-- $\mathrm{Fix}(X, Y) \le \overline{S}(X, Y)$. -/
theorem fixingEndOp_le_bijectiveInvariantEndOp (X : Type*) (Y : Set X) :
    fixingEndOp X Y ≤ bijectiveInvariantEndOp X Y := fun _ h ↦
  ⟨fun _ hy ↦ (h hy).symm ▸ hy, fun _ hx _ hy hxy ↦ by rwa [h hx, h hy] at hxy,
    fun y hy ↦ ⟨y, hy, h hy⟩⟩

/-- $\overline{S}(X, Y) \le \overline{\Omega}(X, Y)$. -/
theorem bijectiveInvariantEndOp_le_surjectiveInvariantEndOp (X : Type*) (Y : Set X) :
    bijectiveInvariantEndOp X Y ≤ surjectiveInvariantEndOp X Y := fun _ h ↦ h.image_eq

/-- $\overline{\Omega}(X, Y) \le \overline{T}(X, Y)$. -/
theorem surjectiveInvariantEndOp_le_invariantEndOp (X : Type*) (Y : Set X) :
    surjectiveInvariantEndOp X Y ≤ invariantEndOp X Y := fun _ h ↦
  Set.mapsTo_iff_image_subset.mpr h.le

/-- $\overline{S}(X, Y) \le \overline{T}(X, Y)$. -/
theorem bijectiveInvariantEndOp_le_invariantEndOp (X : Type*) (Y : Set X) :
    bijectiveInvariantEndOp X Y ≤ invariantEndOp X Y :=
  (bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y).trans
    (surjectiveInvariantEndOp_le_invariantEndOp X Y)

/-- Canonical `MulEquiv` identifying `surjectiveInvariantEndOp X Set.univ` with
`surjectiveEndOp X`. -/
def surjectiveInvariantEndOpUnivMulEquiv (X : Type*) :
    surjectiveInvariantEndOp X Set.univ ≃* surjectiveEndOp X where
  toFun α := ⟨α.val, by
    let αf : X → X := α.val.unop
    change Function.Surjective αf
    rw [← Set.range_eq_univ, ← Set.image_univ]
    exact α.property⟩
  invFun α := ⟨α.val, by
    let αf : X → X := α.val.unop
    change αf '' Set.univ = Set.univ
    rw [Set.image_univ, Set.range_eq_univ.mpr α.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Semigroup.surjectiveInvariantEndOpUnivMulEquiv`. -/
lemma surjectiveInvariantEndOpUnivMulEquiv_def (X : Type*)
    (α : surjectiveInvariantEndOp X Set.univ) :
    surjectiveInvariantEndOpUnivMulEquiv X α = ⟨α.val, by
      let αf : X → X := α.val.unop
      change Function.Surjective αf
      rw [← Set.range_eq_univ, ← Set.image_univ]
      exact α.property⟩ := rfl

/-- Forward action of `Semigroup.surjectiveInvariantEndOpUnivMulEquiv`. -/
@[simp, grind =] theorem surjectiveInvariantEndOpUnivMulEquiv_apply {X : Type*}
    (α : surjectiveInvariantEndOp X Set.univ) :
    (surjectiveInvariantEndOpUnivMulEquiv X α).val = α.val := rfl

/-- Inverse action of `Semigroup.surjectiveInvariantEndOpUnivMulEquiv`. -/
@[simp, grind =] theorem surjectiveInvariantEndOpUnivMulEquiv_symm_apply {X : Type*}
    (α : surjectiveEndOp X) :
    ((surjectiveInvariantEndOpUnivMulEquiv X).symm α).val = α.val := rfl

/-- Restriction monoid homomorphism `invariantEndOp X Y →* (Function.End Y)ᵐᵒᵖ`. -/
def invariantEndOp.restrictHom {X : Type*} {Y : Set X} :
    invariantEndOp X Y →* (Function.End Y)ᵐᵒᵖ where
  toFun α := MulOpposite.op (α.property.restrict α.val.unop Y Y)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `invariantEndOp.restrictHom`. -/
lemma invariantEndOp.restrictHom_def {X : Type*} {Y : Set X} (α : invariantEndOp X Y) :
    invariantEndOp.restrictHom α = MulOpposite.op (α.property.restrict α.val.unop Y Y) := rfl

/-- Evaluation of `invariantEndOp.restrictHom` on `y : Y`. -/
@[simp, grind =] theorem invariantEndOp.restrictHom_apply_unop {X : Type*} {Y : Set X}
    (α : invariantEndOp X Y) (y : Y) :
    ((invariantEndOp.restrictHom α).unop y).val = α.val.unop y.val := rfl

/-- Restriction monoid homomorphism `surjectiveInvariantEndOp X Y →* surjectiveEndOp Y`. -/
def surjectiveInvariantEndOp.restrictHom {X : Type*} {Y : Set X} :
    surjectiveInvariantEndOp X Y →* surjectiveEndOp Y where
  toFun α :=
    mkSurjectiveEndOp
      ((surjectiveInvariantEndOp_le_invariantEndOp X Y α.property).restrict α.val.unop Y Y)
      (fun ⟨y, hy⟩ ↦ by
        have hy' : y ∈ (α.val.unop : X → X) '' Y := α.property.symm ▸ hy
        obtain ⟨x, hx, hxy⟩ := hy'
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `surjectiveInvariantEndOp.restrictHom`. -/
lemma surjectiveInvariantEndOp.restrictHom_def {X : Type*} {Y : Set X}
    (α : surjectiveInvariantEndOp X Y) :
    surjectiveInvariantEndOp.restrictHom α =
      mkSurjectiveEndOp
        ((surjectiveInvariantEndOp_le_invariantEndOp X Y α.property).restrict α.val.unop Y Y)
        (fun ⟨y, hy⟩ ↦ by
          have hy' : y ∈ (α.val.unop : X → X) '' Y := α.property.symm ▸ hy
          obtain ⟨x, hx, hxy⟩ := hy'
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩) := rfl

/-- Evaluation of `surjectiveInvariantEndOp.restrictHom` on `y : Y`. -/
@[simp, grind =] theorem surjectiveInvariantEndOp.restrictHom_apply_unop {X : Type*} {Y : Set X}
    (α : surjectiveInvariantEndOp X Y) (y : Y) :
    ((surjectiveInvariantEndOp.restrictHom α).val.unop y).val = α.val.unop y.val := rfl

/-- Bijection `Y ≃ Y` induced by an element of `bijectiveInvariantEndOp X Y`. -/
noncomputable def bijectiveInvariantEndOp.restrictEquiv {X : Type*} {Y : Set X}
    (α : bijectiveInvariantEndOp X Y) : Y ≃ Y :=
  α.property.equiv α.val.unop

/-- Definitional unfolding of `bijectiveInvariantEndOp.restrictEquiv`. -/
lemma bijectiveInvariantEndOp.restrictEquiv_def {X : Type*} {Y : Set X}
    (α : bijectiveInvariantEndOp X Y) :
    bijectiveInvariantEndOp.restrictEquiv α = α.property.equiv α.val.unop := rfl

/-- Forward action of `bijectiveInvariantEndOp.restrictEquiv` on `y : Y`. -/
@[simp, grind =] theorem bijectiveInvariantEndOp.restrictEquiv_apply {X : Type*} {Y : Set X}
    (α : bijectiveInvariantEndOp X Y) (y : Y) :
    (bijectiveInvariantEndOp.restrictEquiv α y).val = α.val.unop y.val := rfl

/-- Inverse action of `bijectiveInvariantEndOp.restrictEquiv` on `y : Y`. -/
@[simp, grind =] theorem bijectiveInvariantEndOp.restrictEquiv_symm_apply {X : Type*} {Y : Set X}
    (α : bijectiveInvariantEndOp X Y) (y : Y) :
    α.val.unop ((bijectiveInvariantEndOp.restrictEquiv α).symm y).val = y.val :=
  congrArg Subtype.val ((bijectiveInvariantEndOp.restrictEquiv α).apply_symm_apply y)

/-- Restriction monoid homomorphism `bijectiveInvariantEndOp X Y →* (Equiv.Perm Y)ᵐᵒᵖ`. -/
noncomputable def bijectiveInvariantEndOp.restrictPermHom {X : Type*} {Y : Set X} :
    bijectiveInvariantEndOp X Y →* (Equiv.Perm Y)ᵐᵒᵖ where
  toFun α := MulOpposite.op (bijectiveInvariantEndOp.restrictEquiv α)
  map_one' := MulOpposite.unop_injective (Equiv.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := MulOpposite.unop_injective (Equiv.ext fun _ ↦ Subtype.ext rfl)

/-- Definitional unfolding of `bijectiveInvariantEndOp.restrictPermHom`. -/
lemma bijectiveInvariantEndOp.restrictPermHom_def {X : Type*} {Y : Set X}
    (α : bijectiveInvariantEndOp X Y) :
    bijectiveInvariantEndOp.restrictPermHom α =
      MulOpposite.op (bijectiveInvariantEndOp.restrictEquiv α) := rfl

/-- Every element of `bijectiveInvariantEndOp X Y` restricts on `Y` to `(Equiv.Perm Y)ᵐᵒᵖ`. -/
@[simp, grind =] theorem bijectiveInvariantEndOp.restrictPermHom_apply_unop {X : Type*}
    {Y : Set X} (α : bijectiveInvariantEndOp X Y) (y : Y) :
    ((bijectiveInvariantEndOp.restrictPermHom α).unop y).val = α.val.unop y.val := rfl

/-- **Ganyushkin–Mazorchuk**: $\overline{S}(X, Y) = \overline{\Omega}(X, Y)$ iff `Y` is finite.
-/
theorem bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff_finite {X : Type*} {Y : Set X} :
    bijectiveInvariantEndOp X Y = surjectiveInvariantEndOp X Y ↔ Y.Finite := by
  classical
  refine ⟨fun hEq ↦ ?_, fun hfin ↦ ?_⟩
  · by_contra hnotfin
    have hnf : ¬ Finite Y := fun hfin ↦ hnotfin (Set.finite_coe_iff.mp hfin)
    have hnotreg : ¬ IsRegular (surjectiveEndOp Y) := by
      rwa [isRegular_surjectiveEndOp_iff_finite]
    simp only [isRegular_iff, not_forall] at hnotreg
    obtain ⟨γ, hγ⟩ := hnotreg
    have hnbij : ¬ Function.Bijective γ.val.unop := by
      rwa [← isUnit_surjectiveEndOp_iff_bijective,
        ← isVonNeumannRegularElem_surjectiveEndOp_iff]
    let f : X → X := fun x ↦ if hx : x ∈ Y then (γ.val.unop ⟨x, hx⟩).val else x
    have hf_surj : f '' Y = Y := by
      ext y
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [f, dite_eq_left hx]
        exact (γ.val.unop ⟨x, hx⟩).property
      · obtain ⟨⟨x, hx⟩, hxy⟩ := γ.property ⟨y, hy⟩
        refine ⟨x, hx, ?_⟩
        simp only [f, dite_eq_left hx]
        exact congrArg Subtype.val hxy
    have hf_mem : MulOpposite.op f ∈ surjectiveInvariantEndOp X Y := hf_surj
    rw [← hEq] at hf_mem
    have hbij : Set.BijOn f Y Y := hf_mem
    refine hnbij ?_
    have hres : (γ.val.unop : Y → Y) = hbij.mapsTo.restrict f Y Y := by
      funext ⟨x, hx⟩
      refine Subtype.ext ?_
      change (γ.val.unop ⟨x, hx⟩).val = f x
      simp only [f, dite_eq_left hx]
    rw [hres]
    exact hbij.bijective
  · refine le_antisymm (bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y) ?_
    intro α hα
    have hα_img : (α.unop : X → X) '' Y = Y := hα
    have hmap : Set.MapsTo α.unop Y Y := Set.mapsTo_iff_image_subset.mpr hα_img.le
    have hsurj : Set.SurjOn α.unop Y Y := fun y hy ↦ by
      rw [← hα_img] at hy
      exact hy
    have : Finite Y := Set.finite_coe_iff.mpr hfin
    have hres_surj : Function.Surjective (hmap.restrict α.unop Y Y) := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, hxy⟩ := hsurj hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hres_inj : Function.Injective (hmap.restrict α.unop Y Y) :=
      Finite.injective_iff_surjective.mpr hres_surj
    refine ⟨hmap, fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, hsurj⟩
    exact congrArg Subtype.val (@hres_inj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (Subtype.ext hx))

end InvariantSubmonoids

/-! ### 2. Units, Transversal Criterion, and Laysirikul's Regularity Theorem -/

section UnitsAndRegularity

/-- An element of `invariantEndOp X Y` is a unit iff its underlying map is a bijection of `X`
mapping `Y` bijectively onto `Y`. -/
theorem isUnit_invariantEndOp_iff {X : Type*} {Y : Set X} {α : invariantEndOp X Y} :
    IsUnit α ↔ Function.Bijective α.val.unop ∧ Set.BijOn α.val.unop Y Y := by
  refine ⟨?_, fun ⟨hbij, hbijOn⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    let αf : X → X := u.val.val.unop
    let vf : X → X := (u⁻¹ : (invariantEndOp X Y)ˣ).val.val.unop
    have huv : ∀ x : X, vf (αf x) = x := fun x ↦
      congrArg (fun γ : invariantEndOp X Y ↦ γ.val.unop x) u.mul_inv
    have hvu : ∀ x : X, αf (vf x) = x := fun x ↦
      congrArg (fun γ : invariantEndOp X Y ↦ γ.val.unop x) u.inv_mul
    have hbij : Function.Bijective αf := Function.bijective_iff_has_inverse.mpr ⟨vf, huv, hvu⟩
    exact ⟨hbij, u.val.property, hbij.1.injOn, fun y hy ↦ ⟨vf y, (u⁻¹ : _).val.property hy, hvu y⟩⟩
  · let e : X ≃ X := Equiv.ofBijective α.val.unop hbij
    have hinv_map : Set.MapsTo e.symm Y Y := fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hbijOn.surjOn hy
      exact (e.symm_apply_eq.mpr hxy.symm).symm ▸ hx
    refine ⟨{ val := α
              inv := mkInvariantEndOp e.symm hinv_map
              val_inv := invariantEndOp_ext e.symm_apply_apply
              inv_val := invariantEndOp_ext e.apply_symm_apply }, rfl⟩

/-- An element of `surjectiveInvariantEndOp X Y` is a unit iff its underlying map is bijective on
`X`. -/
theorem isUnit_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : surjectiveInvariantEndOp X Y} :
    IsUnit α ↔ Function.Bijective α.val.unop := by
  refine ⟨?_, fun hbij ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    let αf : X → X := u.val.val.unop
    let vf : X → X := (u⁻¹ : (surjectiveInvariantEndOp X Y)ˣ).val.val.unop
    have huv : ∀ x : X, vf (αf x) = x := fun x ↦
      congrArg (fun γ : surjectiveInvariantEndOp X Y ↦ γ.val.unop x) u.mul_inv
    have hvu : ∀ x : X, αf (vf x) = x := fun x ↦
      congrArg (fun γ : surjectiveInvariantEndOp X Y ↦ γ.val.unop x) u.inv_mul
    exact Function.bijective_iff_has_inverse.mpr ⟨vf, huv, hvu⟩
  · let e : X ≃ X := Equiv.ofBijective α.val.unop hbij
    have hinv_img : (e.symm : X → X) '' Y = Y := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨α.val.unop y,
        (surjectiveInvariantEndOp_le_invariantEndOp X Y α.property) hy, e.symm_apply_apply y⟩⟩
      rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ (α.val.unop : X → X) '' Y := by rw [α.property]; exact hz
      obtain ⟨x, hx, hxz⟩ := hz'
      exact (e.symm_apply_eq.mpr hxz.symm).symm ▸ hx
    refine ⟨{ val := α
              inv := mkSurjectiveInvariantEndOp e.symm hinv_img
              val_inv := surjectiveInvariantEndOp_ext e.symm_apply_apply
              inv_val := surjectiveInvariantEndOp_ext e.apply_symm_apply }, rfl⟩

/-- An element of `bijectiveInvariantEndOp X Y` is a unit iff its underlying map is bijective on
`X`. -/
theorem isUnit_bijectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : bijectiveInvariantEndOp X Y} :
    IsUnit α ↔ Function.Bijective α.val.unop := by
  refine ⟨fun h ↦ (isUnit_surjectiveInvariantEndOp_iff.mp
      (h.map ((Submonoid.inclusion (bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y))))),
    fun hbij ↦ ?_⟩
  let e : X ≃ X := Equiv.ofBijective α.val.unop hbij
  have hinv_bij : Set.BijOn e.symm Y Y :=
    ⟨fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := α.property.surjOn hy
      exact (e.symm_apply_eq.mpr hxy.symm).symm ▸ hx,
     e.symm.injective.injOn,
     fun x hx ↦ ⟨α.val.unop x, α.property.mapsTo hx, e.symm_apply_apply x⟩⟩
  refine ⟨{ val := α
            inv := mkBijectiveInvariantEndOp e.symm hinv_bij
            val_inv := bijectiveInvariantEndOp_ext e.symm_apply_apply
            inv_val := bijectiveInvariantEndOp_ext e.apply_symm_apply }, rfl⟩

/-- An element of `fixingEndOp X Y` is a unit iff its underlying map is bijective on `X`. -/
theorem isUnit_fixingEndOp_iff {X : Type*} {Y : Set X} {α : fixingEndOp X Y} :
    IsUnit α ↔ Function.Bijective α.val.unop := by
  refine ⟨fun h ↦ isUnit_bijectiveInvariantEndOp_iff.mp
      (h.map (Submonoid.inclusion (fixingEndOp_le_bijectiveInvariantEndOp X Y))),
    fun hbij ↦ ?_⟩
  let e : X ≃ X := Equiv.ofBijective α.val.unop hbij
  have hinv_fix : Set.EqOn e.symm id Y := fun y hy ↦ by
    change e.symm y = y
    exact e.symm_apply_eq.mpr (α.property hy).symm
  refine ⟨{ val := α
            inv := mkFixingEndOp e.symm hinv_fix
            val_inv := fixingEndOp_ext e.symm_apply_apply
            inv_val := fixingEndOp_ext e.apply_symm_apply }, rfl⟩

end UnitsAndRegularity

end Semigroup

namespace Setoid

/-- If `f (g (f x)) = f x` for all `x : X`, then `Set.range (g ∘ f)` is a transversal of
`Setoid.ker f`. -/
theorem isTransversal_range_comp_of_isInnerInverse {X : Type*} {f g : X → X}
    (h : ∀ x : X, f (g (f x)) = f x) : (Setoid.ker f).IsTransversal (Set.range (g ∘ f)) :=
  Function.range_comp_isTransversal_ker h

end Setoid

namespace Semigroup

section Laysirikul

/-- **Laysirikul's Theorem**: `Semigroup.bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) is a
von Neumann regular monoid for every `X` and `Y`. -/
theorem isRegular_bijectiveInvariantEndOp (X : Type*) (Y : Set X) :
    IsRegular (bijectiveInvariantEndOp X Y) := by
  classical
  intro α
  let αf : X → X := α.val.unop
  let eY : Y ≃ Y := bijectiveInvariantEndOp.restrictEquiv α
  let g : X → X := fun x ↦
    if hxY : x ∈ Y then (eY.symm ⟨x, hxY⟩).val
    else if hxR : x ∈ Set.range αf then Classical.choose hxR
    else x
  have hg_bij : Set.BijOn g Y Y := by
    have h_eq : ∀ y : Y, g y.val = (eY.symm y).val := fun y ↦ by
      simp only [g, dite_eq_left y.property]
    refine ⟨fun y hy ↦ ?_, fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [h_eq ⟨y, hy⟩]; exact (eY.symm ⟨y, hy⟩).property
    · rw [h_eq ⟨x₁, hx₁⟩, h_eq ⟨x₂, hx₂⟩] at hx
      exact congrArg Subtype.val (eY.symm.injective (Subtype.ext hx))
    · refine ⟨(eY ⟨y, hy⟩).val, (eY ⟨y, hy⟩).property, ?_⟩
      rw [h_eq (eY ⟨y, hy⟩), eY.symm_apply_apply]
  refine ⟨mkBijectiveInvariantEndOp g hg_bij, bijectiveInvariantEndOp_ext fun a ↦ ?_⟩
  change αf (g (αf a)) = αf a
  by_cases haR : αf a ∈ Y
  · simp only [g, dite_eq_left haR]
    exact congrArg Subtype.val (eY.apply_symm_apply ⟨αf a, haR⟩)
  · have hmem : αf a ∈ Set.range αf := ⟨a, rfl⟩
    simp only [g, haR, ↓reduceDIte, dite_eq_left hmem]
    exact Classical.choose_spec hmem

end Laysirikul

end Semigroup
