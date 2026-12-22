module

public import PaperLib.GroupTheory.GroupAction.MonoidBurnsideRing
public import Mathlib.Algebra.Module.Congruence.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Congruences, Isomorphism Theorems, Rees Quotients, and Amalgamations of Monoid Actions

This module develops the domain-agnostic theory of scalar and monoid-action congruences
(`SMulCon`), generated congruences, equivariant quotient isomorphism and correspondence theorems,
Rees congruences and quotients of `SubMulAction`s, and binary and indexed amalgamated coproducts
(pushouts) of `S`-acts with injectivity and intersection transfer for monomorphic spans.

## Main declarations

- **Equivariant bijection helper**:
  `PaperLib.MulActionEquiv.ofBijective`, `PaperLib.MulActionEquiv.ofBijective_def`,
  `PaperLib.MulActionEquiv.ofBijective_apply`.
- **Core `SMulCon` lattice and closure API**:
  `SMulCon.Inductive`, `SMulCon.instFunLike`, `SMulCon.toSetoid_injective`,
  `SMulCon.toSetoid_inj`, `SMulCon.rel_eq_coe`, `SMulCon.rel_mk`, `SMulCon.ext`,
  `SMulCon.ext_iff`, `SMulCon.coe_inj`, `SMulCon.refl`, `SMulCon.symm`, `SMulCon.trans`,
  `SMulCon.smul_rel`, `SMulCon.ker_apply`, `SMulCon.instCompleteLattice`, `SMulCon.le_def`,
  `SMulCon.bot_rel`, `SMulCon.top_rel`, `SMulCon.inf_rel`, `SMulCon.sInf_rel`,
  `SMulCon.iInf_rel`, `SMulCon.eq_bot_iff`, `SMulCon.eq_top_iff`, `SMulCon.ker_eq_bot_iff`,
  `SMulCon.smulConGen`, `SMulCon.smulConGen_def`, `SMulCon.smulConGen_rel_iff_inductive`,
  `SMulCon.smulConGen_eq`, `SMulCon.rel_smulConGen_of`, `SMulCon.smulConGen_le`,
  `SMulCon.smulConGen_mono`, `SMulCon.smulConGen_induction`, `SMulCon.gi`,
  `SMulCon.sup_eq_smulConGen`, `SMulCon.sSup_eq_smulConGen`, `SMulCon.comap`,
  `SMulCon.comap_def`, `SMulCon.comap_rel`, `SMulCon.comap_mono`.
- **Sub-act image/preimage/range and Rees quotients**:
  `SubMulAction.map`, `SubMulAction.map_comp`, `SubMulAction.comap`,
  `SubMulAction.gc_map_comap`, `SubMulAction.range`, `SubMulAction.codRestrict`,
  `SubMulAction.rangeRestrict`, `SubMulAction.rangeRestrict_surjective`,
  `SubMulAction.reesCon`, `SubMulAction.reesCon_rel`, `SubMulAction.reesCon_mono`,
  `SubMulAction.reesCon_mk'_eq_of_mem`, `SubMulAction.reesCon_mk'_eq_iff_of_notMem`,
  `SubMulAction.injOn_compl_reesCon_mk'`, `SubMulAction.reesZero`,
  `SubMulAction.reesCon_mk'_eq_reesZero_of_mem`, `SubMulAction.smul_reesZero`,
  `SubMulAction.preimage_reesZero`, `SubMulAction.reesLift`, `SubMulAction.reesLiftEquiv`,
  `SubMulAction.natCard_reesCon_quotient_eq_compl_add_one`,
  `SubMulAction.natCard_reesCon_quotient_add_natCard`.
- **Quotient morphisms and the three isomorphism + correspondence theorems**:
  `SMulCon.mk'`, `SMulCon.mk'_def`, `SMulCon.mk'_apply`, `SMulCon.quotient_mk_eq_mk'`,
  `SMulCon.mk'_surjective`, `SMulCon.eq_iff`, `SMulCon.ker_mk'`, `SMulCon.Quotient.inductionOn`,
  `SMulCon.Quotient.inductionOn₂`, `SMulCon.hom_ext`, `SMulCon.lift`, `SMulCon.lift_mk'`,
  `SMulCon.lift_unique`, `SMulCon.liftEquiv`, `SMulCon.mapOfLE`, `SMulCon.quotientBotEquiv`,
  `SMulCon.kerLift`, `SMulCon.kerLift_mk'`, `SMulCon.kerLift_injective`,
  `SMulCon.quotientKerEquivRange`, `SMulCon.quotientKerEquivOfRightInverse`,
  `SMulCon.quotientKerEquivOfSurjective`, `SMulCon.quotientCon`, `SMulCon.quotientQuotientEquiv`,
  `SMulCon.correspondenceOrderIso`, `SMulCon.saturation`, `SMulCon.le_saturation`,
  `SMulCon.quotientComapSubtypeEquivMapMk'`, `SMulCon.mapMk'EquivQuotientComapSaturation`,
  `SMulCon.mapMk'EquivQuotientComapSaturation_apply_of_mem`, `SMulCon.diamondEquiv`.
- **Coproduct combinators and binary/indexed amalgamated pushouts**:
  `MulActionHom.inl`, `MulActionHom.inr`, `MulActionHom.sumElim`, `MulActionHom.sigmaMk`,
  `MulActionHom.sigmaDesc`, `MulAction.amalgamCon`, `MulAction.Amalgam`,
  `MulAction.Amalgam.inl`, `MulAction.Amalgam.inr`, `MulAction.Amalgam.inl_apply_eq_inr_apply`,
  `MulAction.Amalgam.inl_comp_eq_inr_comp`, `MulAction.Amalgam.range_inl_union_range_inr`,
  `MulAction.Amalgam.desc`, `MulAction.Amalgam.descEquiv`, `MulAction.Amalgam.hom_ext`,
  `MulAction.Amalgam.inl_injective_of_right_injective`,
  `MulAction.Amalgam.inr_injective_of_left_injective`,
  `MulAction.Amalgam.inl_eq_inr_iff`, `MulAction.Amalgam.range_inl_inter_range_inr`,
  `MulAction.indexedAmalgamCon`, `MulAction.IndexedAmalgam`, `MulAction.IndexedAmalgam.mk`,
  `MulAction.IndexedAmalgam.mk_apply_eq`, `MulAction.IndexedAmalgam.mk_comp_eq`,
  `MulAction.IndexedAmalgam.desc`, `MulAction.IndexedAmalgam.descEquiv`,
  `MulAction.IndexedAmalgam.hom_ext`, `MulAction.IndexedAmalgam.mk_injective`,
  `MulAction.IndexedAmalgam.mk_eq_iff`, `MulAction.IndexedAmalgam.mk_eq_iff_of_ne`.
- **Non-vacuity and hypothesis-sharpness witnesses**:
  `SMulCon.exists_strict_chain_perm_bool`, `SubMulAction.exists_nontrivial_reesCon_perm_bool`,
  `MulAction.Amalgam.exists_nontrivial_injective_amalgam`,
  `MulAction.Amalgam.exists_not_injective_inl_of_not_injective_right`.

## References

* Yang Dandan, Victoria Gould, *Coherency for monoids and purity for their acts*,
  arXiv:2209.01915 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib
open scoped PaperLib.MulActionEquiv

namespace PaperLib.MulActionEquiv

/-- Promote a bijective `G`-equivariant map `f : X →[G] Y` to a bundled `G`-equivariant bijection
`X ≃[G] Y`. -/
noncomputable def ofBijective {G X Y : Type*} [SMul G X] [SMul G Y]
    (f : X →[G] Y) (hf : Function.Bijective f) : X ≃[G] Y where
  __ := Equiv.ofBijective f hf
  map_smul' := f.map_smul'
/-- Definitional unfolding of `PaperLib.MulActionEquiv.ofBijective`. -/
theorem ofBijective_def {G X Y : Type*} [SMul G X] [SMul G Y]
    (f : X →[G] Y) (hf : Function.Bijective f) :
    ofBijective f hf = { __ := Equiv.ofBijective f hf, map_smul' := f.map_smul' } := rfl
/-- Applying `PaperLib.MulActionEquiv.ofBijective f hf` evaluates `f`. -/
@[simp, grind =] theorem ofBijective_apply {G X Y : Type*} [SMul G X] [SMul G Y]
    (f : X →[G] Y) (hf : Function.Bijective f) (x : X) :
    ofBijective f hf x = f x := rfl

end PaperLib.MulActionEquiv

/-! ### 1. Core `SMulCon` Coercions, Complete Lattice, Closure, and Pullbacks -/

namespace SMulCon

/-- Inductive reflexive-symmetric-transitive scalar-action closure of a binary relation `r` on `M`
under scalar multiplication by `S`. -/
inductive Inductive (S : Type*) {M : Type*} [SMul S M] (r : M → M → Prop) : M → M → Prop
  /-- Every generating pair `r x y` lies in `Inductive S r`. -/
  | of {x y : M} : r x y → Inductive S r x y
  /-- Reflexive closure of `Inductive S r`. -/
  | refl (x : M) : Inductive S r x x
  /-- Symmetric closure of `Inductive S r`. -/
  | symm {x y : M} : Inductive S r x y → Inductive S r y x
  /-- Transitive closure of `Inductive S r`. -/
  | trans {x y z : M} : Inductive S r x y → Inductive S r y z → Inductive S r x z
  /-- Closure under scalar multiplication by `s : S`. -/
  | smul (s : S) {x y : M} : Inductive S r x y → Inductive S r (s • x) (s • y)

section Basic

variable {S M N P : Type*} [SMul S M]

/-- Forgetting scalar compatibility from `SMulCon S M` to `Setoid M` is injective. -/
theorem toSetoid_injective : Function.Injective (toSetoid (S := S) (M := M)) :=
  fun c d h ↦ by cases c; cases d; cases h; rfl
/-- Two scalar congruences are equal if and only if their underlying setoids are equal. -/
@[simp, grind =] theorem toSetoid_inj {c d : SMulCon S M} : c.toSetoid = d.toSetoid ↔ c = d :=
  toSetoid_injective.eq_iff
/-- `FunLike` instance coercing `c : SMulCon S M` to its binary relation `M → M → Prop`. -/
@[macro_inline]
instance instFunLike : FunLike (SMulCon S M) M (M → Prop) where
  coe c := c.r
  coe_injective x y h := by
    rcases x with ⟨⟨x, _⟩, _⟩
    rcases y with ⟨⟨y, _⟩, _⟩
    have hxy : x = y := h
    subst hxy
    rfl
/-- The underlying relation field `c.r` coincides with coercing `c` as a binary relation. -/
theorem rel_eq_coe (c : SMulCon S M) : c.r = ⇑c := rfl
/-- Evaluating `SMulCon.mk s h` on `(x, y)` reduces to `s x y`. -/
@[simp, grind =]
theorem rel_mk (s : Setoid M) (h : ∀ (a : S) {x y : M}, s x y → s (a • x) (a • y)) (x y : M) :
    SMulCon.mk s h x y ↔ s x y := Iff.rfl
/-- Extensionality for scalar congruences by pointwise equivalence on pairs. -/
@[ext] theorem ext {c₁ c₂ : SMulCon S M} (h : ∀ x y : M, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.coe_injective <| by ext; apply h
/-- Pointwise characterization of equality for `SMulCon`. -/
add_decl_doc SMulCon.ext_iff
/-- Two scalar congruences are equal if and only if their coerced binary relations are equal. -/
theorem coe_inj {c₁ c₂ : SMulCon S M} : (c₁ : M → M → Prop) = c₂ ↔ c₁ = c₂ :=
  DFunLike.coe_injective.eq_iff
/-- Reflexivity of a scalar congruence `c : SMulCon S M`. -/
@[refl, simp] theorem refl (c : SMulCon S M) (x : M) : c x x := c.iseqv.refl x
/-- Symmetry of a scalar congruence `c : SMulCon S M`. -/
@[symm] theorem symm {c : SMulCon S M} {x y : M} (h : c x y) : c y x := c.iseqv.symm h
/-- Transitivity of a scalar congruence `c : SMulCon S M`. -/
@[trans] theorem trans {c : SMulCon S M} {x y z : M} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.iseqv.trans h₁ h₂
/-- Compatibility of `c : SMulCon S M` with scalar multiplication under `FunLike` application. -/
theorem smul_rel (c : SMulCon S M) (s : S) {x y : M} (h : c x y) : c (s • x) (s • y) :=
  c.smul s h
/-- `SMulCon.ker f` relates `x` and `y` iff `f x = f y`. -/
@[simp, grind =] theorem ker_apply {R : Type*} [SMul R N] {φ : S → R} (f : M →ₑ[φ] N) (x y : M) :
    SMulCon.ker f x y ↔ f x = f y := Iff.rfl
/-- Inclusion order on `SMulCon S M` by implication of underlying binary relations. -/
instance instLE : LE (SMulCon S M) where
  le c₁ c₂ := ∀ ⦃x y : M⦄, c₁ x y → c₂ x y
/-- Unfolding `c₁ ≤ c₂` on `SMulCon S M` to pointwise implication. -/
theorem le_def {c₁ c₂ : SMulCon S M} : c₁ ≤ c₂ ↔ ∀ {x y : M}, c₁ x y → c₂ x y := Iff.rfl
/-- The bottom scalar congruence `⊥` is equality on `M`. -/
instance instBot : Bot (SMulCon S M) where
  bot := { toSetoid := ⊥, smul := fun s _ _ h ↦ congrArg (s • ·) h }
/-- The top scalar congruence `⊤` relates every pair of elements of `M`. -/
instance instTop : Top (SMulCon S M) where
  top := { toSetoid := ⊤, smul := fun _ _ _ _ ↦ trivial }
/-- Binary infimum `c₁ ⊓ c₂` of two scalar congruences is pointwise conjunction. -/
instance instMin : Min (SMulCon S M) where
  min c₁ c₂ :=
    { toSetoid := c₁.toSetoid ⊓ c₂.toSetoid
      smul := fun s _ _ h ↦ ⟨c₁.smul s h.1, c₂.smul s h.2⟩ }
/-- Arbitrary infimum `sInf C` of a set of scalar congruences is intersection of relations. -/
instance instInfSet : InfSet (SMulCon S M) where
  sInf C :=
    { r := fun x y ↦ ∀ c ∈ C, c x y
      iseqv := ⟨fun x c _ ↦ c.refl x, fun h c hc ↦ c.symm (h c hc),
        fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩
      smul := fun s _ _ h c hc ↦ c.smul s (h c hc) }
/-- Partial order on `SMulCon S M`. -/
instance instPartialOrder : PartialOrder (SMulCon S M) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩
/-- Complete lattice structure on `SMulCon S M`, constructed from `sInf` with explicit `⊥`, `⊤`,
and binary `⊓`. -/
instance instCompleteLattice : CompleteLattice (SMulCon S M) where
  __ := completeLatticeOfInf (SMulCon S M) fun _ ↦
    ⟨fun _ hc _ _ h ↦ h _ hc, fun _ hc _ _ h _ hc' ↦ hc hc' h⟩
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := Top.top
  le_top _ _ _ _ := trivial
  bot := Bot.bot
  bot_le c x _ h := h ▸ c.refl x
/-- `SMulCon S M` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (SMulCon S M) where default := ⊥
/-- The bottom scalar congruence `⊥` relates `x` and `y` iff `x = y`. -/
@[simp, grind =] theorem bot_rel (x y : M) : (⊥ : SMulCon S M) x y ↔ x = y := Iff.rfl
/-- The top scalar congruence `⊤` relates every pair `(x, y)`. -/
@[simp, grind =] theorem top_rel (x y : M) : (⊤ : SMulCon S M) x y ↔ True := Iff.rfl
/-- `c₁ ⊓ c₂` relates `x` and `y` iff both `c₁` and `c₂` relate `x` and `y`. -/
@[simp, grind =]
theorem inf_rel (c₁ c₂ : SMulCon S M) (x y : M) : (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl
/-- `sInf C` relates `x` and `y` iff every `c ∈ C` relates `x` and `y`. -/
@[simp, grind =]
theorem sInf_rel (C : Set (SMulCon S M)) (x y : M) : sInf C x y ↔ ∀ c ∈ C, c x y := Iff.rfl
/-- `⨅ i, f i` relates `x` and `y` iff `f i x y` holds for all `i`. -/
@[simp, grind =] theorem iInf_rel {ι : Sort*} (f : ι → SMulCon S M) (x y : M) :
    (⨅ i, f i) x y ↔ ∀ i, f i x y := by simp [iInf]
/-- Underlying setoid of `⊥ : SMulCon S M` is `⊥ : Setoid M`. -/
@[simp, grind =] theorem toSetoid_bot : (⊥ : SMulCon S M).toSetoid = ⊥ := rfl
/-- Underlying setoid of `⊤ : SMulCon S M` is `⊤ : Setoid M`. -/
@[simp, grind =] theorem toSetoid_top : (⊤ : SMulCon S M).toSetoid = ⊤ := rfl
/-- A scalar congruence equals `⊥` iff it implies equality on all pairs. -/
theorem eq_bot_iff {c : SMulCon S M} : c = ⊥ ↔ ∀ x y : M, c x y → x = y :=
  ⟨fun h _ _ hxy ↦ by rw [h] at hxy; exact hxy, fun h ↦ le_bot_iff.mp fun _ _ hxy ↦ h _ _ hxy⟩
/-- A scalar congruence equals `⊤` iff it relates all pairs of elements. -/
theorem eq_top_iff {c : SMulCon S M} : c = ⊤ ↔ ∀ x y : M, c x y :=
  ⟨fun h x y ↦ by rw [h]; trivial, fun h ↦ top_unique fun x y _ ↦ h x y⟩
/-- `SMulCon.ker f = ⊥` holds if and only if `f` is injective. -/
@[simp, grind =] theorem ker_eq_bot_iff {R : Type*} [SMul R N] {φ : S → R} {f : M →ₑ[φ] N} :
    SMulCon.ker f = ⊥ ↔ Function.Injective f :=
  ⟨fun h _ _ hxy ↦ (eq_bot_iff.mp h) _ _ hxy, fun hf ↦ eq_bot_iff.mpr fun _ _ hxy ↦ hf hxy⟩
/-- The smallest scalar congruence `SMulCon S M` containing a binary relation `r : M → M → Prop`. -/
def smulConGen (r : M → M → Prop) : SMulCon S M where
  r := Inductive S r
  iseqv := ⟨Inductive.refl, Inductive.symm, Inductive.trans⟩
  smul := Inductive.smul
/-- Definitional unfolding of `SMulCon.smulConGen` in terms of `SMulCon.Inductive`. -/
theorem smulConGen_def (r : M → M → Prop) :
    (smulConGen r : SMulCon S M) =
      { r := Inductive S r
        iseqv := ⟨Inductive.refl, Inductive.symm, Inductive.trans⟩
        smul := Inductive.smul } := rfl
/-- Two elements are related by `smulConGen r` iff they lie in `Inductive S r`. -/
theorem smulConGen_rel_iff_inductive {r : M → M → Prop} {x y : M} :
    (smulConGen r : SMulCon S M) x y ↔ Inductive S r x y := Iff.rfl
/-- Every pair satisfying `r x y` is related by `smulConGen r`. -/
theorem rel_smulConGen_of {r : M → M → Prop} {x y : M} (h : r x y) :
    (smulConGen r : SMulCon S M) x y := Inductive.of h
/-- Structural induction principle for `(smulConGen r : SMulCon S M) x y`, eliminating any need for
callers to unfold `smulConGen`. -/
@[elab_as_elim]
theorem smulConGen_induction {r : M → M → Prop}
    {motive : ∀ x y : M, (smulConGen r : SMulCon S M) x y → Prop}
    (of : ∀ ⦃x y : M⦄ (h : r x y), motive x y (rel_smulConGen_of h))
    (refl : ∀ x : M, motive x x ((smulConGen r).refl x))
    (symm : ∀ ⦃x y : M⦄ (h : (smulConGen r : SMulCon S M) x y),
      motive x y h → motive y x ((smulConGen r).symm h))
    (trans : ∀ ⦃x y z : M⦄ (h₁ : (smulConGen r : SMulCon S M) x y)
      (h₂ : (smulConGen r : SMulCon S M) y z),
      motive x y h₁ → motive y z h₂ → motive x z ((smulConGen r).trans h₁ h₂))
    (smul : ∀ (s : S) ⦃x y : M⦄ (h : (smulConGen r : SMulCon S M) x y),
      motive x y h → motive (s • x) (s • y) ((smulConGen r).smul s h))
    {x y : M} (h : (smulConGen r : SMulCon S M) x y) : motive x y h := by
  induction h with
  | of h₀ => exact of h₀
  | refl x => exact refl x
  | symm h₀ ih => exact symm h₀ ih
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂
  | smul s h₀ ih => exact smul s h₀ ih
/-- Galois connection property: `smulConGen r ≤ c` iff `c` contains every generating pair of `r`. -/
@[simp, grind =] theorem smulConGen_le {r : M → M → Prop} {c : SMulCon S M} :
    smulConGen r ≤ c ↔ ∀ x y : M, r x y → c x y := by
  refine ⟨fun h x y hxy ↦ h (rel_smulConGen_of hxy), fun h x y hxy ↦ ?_⟩
  induction hxy using smulConGen_induction with
  | of h₀ => exact h _ _ h₀
  | refl z => exact c.refl z
  | symm _ ih => exact c.symm ih
  | trans _ _ ih₁ ih₂ => exact c.trans ih₁ ih₂
  | smul s _ ih => exact c.smul s ih
/-- Lattice characterization of `smulConGen r` as the infimum of all `c : SMulCon S M` above `r`. -/
theorem smulConGen_eq (r : M → M → Prop) :
    (smulConGen r : SMulCon S M) = sInf {c : SMulCon S M | ∀ x y : M, r x y → c x y} :=
  le_antisymm (le_sInf fun _ hc ↦ smulConGen_le.mpr hc) (sInf_le fun _ _ h ↦ rel_smulConGen_of h)
/-- Monotonicity of `smulConGen` with respect to pointwise implication of generating relations. -/
theorem smulConGen_mono {r₁ r₂ : M → M → Prop} (h : ∀ x y : M, r₁ x y → r₂ x y) :
    (smulConGen r₁ : SMulCon S M) ≤ smulConGen r₂ :=
  smulConGen_le.mpr fun x y hxy ↦ rel_smulConGen_of (h x y hxy)
/-- Generating a scalar congruence from an existing `c : SMulCon S M` returns `c`. -/
@[simp, grind =] theorem smulConGen_of_smulCon (c : SMulCon S M) : smulConGen c = c :=
  le_antisymm (smulConGen_le.mpr fun _ _ h ↦ h) fun _ _ h ↦ rel_smulConGen_of h
/-- Galois insertion between binary relations `M → M → Prop` and congruences `SMulCon S M`. -/
def gi : GaloisInsertion (smulConGen (S := S) (M := M)) DFunLike.coe where
  choice r _ := smulConGen r
  gc _ _ := smulConGen_le
  le_l_u _ _ _ h := rel_smulConGen_of h
  choice_eq _ _ := rfl
/-- The supremum `c₁ ⊔ c₂` of two scalar congruences is generated by their pointwise disjunction. -/
theorem sup_eq_smulConGen (c₁ c₂ : SMulCon S M) :
    c₁ ⊔ c₂ = smulConGen fun x y ↦ c₁ x y ∨ c₂ x y :=
  le_antisymm
    (sup_le (fun _ _ h ↦ rel_smulConGen_of (Or.inl h)) fun _ _ h ↦ rel_smulConGen_of (Or.inr h))
    (smulConGen_le.mpr fun _ _ h ↦
      h.elim (fun h₁ ↦ (le_sup_left : c₁ ≤ c₁ ⊔ c₂) h₁)
        fun h₂ ↦ (le_sup_right : c₂ ≤ c₁ ⊔ c₂) h₂)
/-- The supremum `sSup C` of a set of scalar congruences is generated by their union. -/
theorem sSup_eq_smulConGen (C : Set (SMulCon S M)) :
    sSup C = smulConGen fun x y ↦ ∃ c ∈ C, c x y :=
  le_antisymm (sSup_le fun c hc _ _ h ↦ rel_smulConGen_of ⟨c, hc, h⟩)
    (smulConGen_le.mpr fun _ _ ⟨_, hc, hxy⟩ ↦ le_sSup hc hxy)
/-- Pullback of a scalar congruence `c : SMulCon S N` along `f : M →[S] N`. -/
def comap [SMul S N] (f : M →[S] N) (c : SMulCon S N) : SMulCon S M where
  toSetoid := c.toSetoid.comap f
  smul s x y h := by
    change c (f (s • x)) (f (s • y))
    rw [f.map_smul, f.map_smul]
    exact c.smul s h
/-- Definitional unfolding of `SMulCon.comap`. -/
theorem comap_def [SMul S N] (f : M →[S] N) (c : SMulCon S N) :
    SMulCon.comap f c =
      { toSetoid := c.toSetoid.comap f
        smul := fun s x y h ↦ by
          change c (f (s • x)) (f (s • y))
          rw [f.map_smul, f.map_smul]
          exact c.smul s h } := rfl
/-- `SMulCon.comap f c` relates `x` and `y` iff `c` relates `f x` and `f y`. -/
@[simp, grind =] theorem comap_rel [SMul S N] (f : M →[S] N) (c : SMulCon S N) (x y : M) :
    SMulCon.comap f c x y ↔ c (f x) (f y) := Iff.rfl
/-- Pulling back along `MulActionHom.id S` is the identity on `SMulCon S M`. -/
@[simp, grind =] theorem comap_id (c : SMulCon S M) : SMulCon.comap (MulActionHom.id S) c = c := rfl
/-- Contravariant functoriality of `SMulCon.comap` under composition of equivariant maps. -/
@[simp, grind =]
theorem comap_comp [SMul S N] [SMul S P] (g : N →[S] P) (f : M →[S] N) (c : SMulCon S P) :
    SMulCon.comap (g.comp f) c = SMulCon.comap f (SMulCon.comap g c) := rfl
/-- Pulling back `⊥` along `f : M →[S] N` recovers `SMulCon.ker f`. -/
@[simp, grind =]
theorem comap_bot [SMul S N] (f : M →[S] N) : SMulCon.comap f ⊥ = SMulCon.ker f := rfl
/-- Pulling back `⊤` along `f : M →[S] N` yields `⊤`. -/
@[simp, grind =] theorem comap_top [SMul S N] (f : M →[S] N) : SMulCon.comap f ⊤ = ⊤ := rfl
/-- Monotonicity of `SMulCon.comap f` in the congruence argument. -/
theorem comap_mono [SMul S N] (f : M →[S] N) {c₁ c₂ : SMulCon S N} (h : c₁ ≤ c₂) :
    SMulCon.comap f c₁ ≤ SMulCon.comap f c₂ := fun _ _ hxy ↦ h hxy

end Basic

end SMulCon

/-! ### 2. `SubMulAction` Images, Preimages, Ranges, Quotient Morphisms, and Rees Quotients -/

namespace SubMulAction

variable {S M N P : Type*} [SMul S M] [SMul S N] [SMul S P]

/-- Covariant image `SubMulAction.map f p` of `p : SubMulAction S M` along `f : M →[S] N`. -/
def map (f : M →[S] N) (p : SubMulAction S M) : SubMulAction S N where
  carrier := f '' p
  smul_mem' s _ := by rintro ⟨x, hx, rfl⟩; exact ⟨s • x, p.smul_mem s hx, map_smul f s x⟩
/-- Definitional unfolding of `SubMulAction.map`. -/
theorem map_def (f : M →[S] N) (p : SubMulAction S M) :
    p.map f =
      { carrier := f '' p
        smul_mem' := fun s _ ↦ by
          rintro ⟨x, hx, rfl⟩; exact ⟨s • x, p.smul_mem s hx, map_smul f s x⟩ } := rfl
/-- Underlying set of `p.map f` is `f '' p`. -/
@[simp, grind =]
theorem coe_map (f : M →[S] N) (p : SubMulAction S M) : (p.map f : Set N) = f '' p := rfl
/-- Membership in `p.map f` holds iff the element has the form `f x` for some `x ∈ p`. -/
@[simp, grind =] theorem mem_map {f : M →[S] N} {p : SubMulAction S M} {y : N} :
    y ∈ p.map f ↔ ∃ x ∈ p, f x = y := Iff.rfl
/-- Mapping along `MulActionHom.id S` leaves a `SubMulAction` unchanged. -/
@[simp, grind =] theorem map_id (p : SubMulAction S M) : p.map (MulActionHom.id S) = p :=
  SetLike.coe_injective (Set.image_id _)
/-- Functoriality of `SubMulAction.map` under composition of equivariant maps. -/
theorem map_comp (g : N →[S] P) (f : M →[S] N) (p : SubMulAction S M) :
    p.map (g.comp f) = (p.map f).map g :=
  SetLike.coe_injective (Set.image_comp g f p)
/-- Contravariant preimage `q.comap f` of `q : SubMulAction S N` along `f : M →[S] N`. -/
def comap (f : M →[S] N) (q : SubMulAction S N) : SubMulAction S M where
  carrier := f ⁻¹' q
  smul_mem' s x hx := by change f (s • x) ∈ q; rw [f.map_smul]; exact q.smul_mem s hx
/-- Definitional unfolding of `SubMulAction.comap`. -/
theorem comap_def (f : M →[S] N) (q : SubMulAction S N) :
    q.comap f =
      { carrier := f ⁻¹' q
        smul_mem' := fun s x hx ↦ by
          change f (s • x) ∈ q; rw [f.map_smul]; exact q.smul_mem s hx } := rfl
/-- Underlying set of `q.comap f` is `f ⁻¹' q`. -/
@[simp, grind =]
theorem coe_comap (f : M →[S] N) (q : SubMulAction S N) : (q.comap f : Set M) = f ⁻¹' q := rfl
/-- Membership in `q.comap f` holds iff `f x ∈ q`. -/
@[simp, grind =] theorem mem_comap {f : M →[S] N} {q : SubMulAction S N} {x : M} :
    x ∈ q.comap f ↔ f x ∈ q := Iff.rfl
/-- Galois connection between `SubMulAction.map f` and `SubMulAction.comap f`. -/
theorem gc_map_comap (f : M →[S] N) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff
/-- The equivariant image `SubMulAction.range f` of `f : M →[S] N` as a `SubMulAction S N`. -/
def range (f : M →[S] N) : SubMulAction S N where
  carrier := Set.range f
  smul_mem' s _ := by rintro ⟨x, rfl⟩; exact ⟨s • x, map_smul f s x⟩
/-- Definitional unfolding of `SubMulAction.range`. -/
theorem range_def (f : M →[S] N) :
    range f =
      { carrier := Set.range f
        smul_mem' := fun s _ ↦ by rintro ⟨x, rfl⟩; exact ⟨s • x, map_smul f s x⟩ } := rfl
/-- Underlying set of `SubMulAction.range f` is `Set.range f`. -/
@[simp, grind =] theorem coe_range (f : M →[S] N) : (range f : Set N) = Set.range f := rfl
/-- Membership in `SubMulAction.range f` holds iff the element lies in `Set.range f`. -/
@[simp, grind =]
theorem mem_range {f : M →[S] N} {y : N} : y ∈ range f ↔ ∃ x : M, f x = y := Iff.rfl
/-- Mapping `⊤ : SubMulAction S M` along `f` recovers `SubMulAction.range f`. -/
@[simp, grind =] theorem map_top (f : M →[S] N) : (⊤ : SubMulAction S M).map f = range f :=
  SetLike.coe_injective Set.image_univ
/-- Restrict the codomain of `f : M →[S] N` to a `SubMulAction S N` containing its image. -/
def codRestrict (p : SubMulAction S N) (f : M →[S] N) (hf : ∀ x : M, f x ∈ p) : M →[S] p where
  toFun x := ⟨f x, hf x⟩
  map_smul' s x := Subtype.ext (map_smul f s x)
/-- Definitional unfolding of `SubMulAction.codRestrict`. -/
theorem codRestrict_def (p : SubMulAction S N) (f : M →[S] N) (hf : ∀ x : M, f x ∈ p) :
    codRestrict p f hf =
      { toFun := fun x ↦ ⟨f x, hf x⟩, map_smul' := fun s x ↦ Subtype.ext (map_smul f s x) } := rfl
/-- Coercing `codRestrict p f hf x` to `N` yields `f x`. -/
@[simp, grind =]
theorem coe_codRestrict_apply (p : SubMulAction S N) (f : M →[S] N) (hf : ∀ x : M, f x ∈ p)
    (x : M) : (codRestrict p f hf x : N) = f x := rfl
/-- Restrict an equivariant map `f : M →[S] N` onto its image `SubMulAction.range f`. -/
def rangeRestrict (f : M →[S] N) : M →[S] range f := codRestrict (range f) f fun x ↦ ⟨x, rfl⟩
/-- Definitional unfolding of `SubMulAction.rangeRestrict`. -/
theorem rangeRestrict_def (f : M →[S] N) :
    rangeRestrict f = codRestrict (range f) f fun x ↦ ⟨x, rfl⟩ := rfl
/-- Coercing `rangeRestrict f x` to `N` yields `f x`. -/
@[simp, grind =]
theorem coe_rangeRestrict_apply (f : M →[S] N) (x : M) : (rangeRestrict f x : N) = f x := rfl
/-- `SubMulAction.rangeRestrict f` is surjective onto `SubMulAction.range f`. -/
theorem rangeRestrict_surjective (f : M →[S] N) : Function.Surjective (rangeRestrict f) :=
  fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

end SubMulAction

namespace SMulCon

section QuotientAndFirstIso

variable {S M N : Type*} [SMul S M] [SMul S N]

/-- Canonical `S`-equivariant quotient projection `M →[S] c.Quotient` of a scalar congruence `c`. -/
def mk' (c : SMulCon S M) : M →[S] c.Quotient where
  toFun := Quotient.mk c.toSetoid
  map_smul' _ _ := rfl
/-- Definitional unfolding of `SMulCon.mk'`. -/
theorem mk'_def (c : SMulCon S M) : c.mk' = ⟨Quotient.mk c.toSetoid, fun _ _ ↦ rfl⟩ := rfl
/-- Evaluating `c.mk'` on `x : M` yields `Quotient.mk c.toSetoid x` (untagged so `c.mk' x` remains
the `simp` normal form for `eq_iff` and `lift_mk'`). -/
theorem mk'_apply (c : SMulCon S M) (x : M) : c.mk' x = Quotient.mk c.toSetoid x := rfl
/-- Equivalence of raw `Quotient.mk c.toSetoid x` with `c.mk' x`. -/
theorem quotient_mk_eq_mk' (c : SMulCon S M) (x : M) :
    (Quotient.mk c.toSetoid x : c.Quotient) = c.mk' x := rfl
/-- The canonical quotient projection `c.mk'` is surjective. -/
theorem mk'_surjective (c : SMulCon S M) : Function.Surjective c.mk' := Quotient.mk_surjective
/-- Two elements have equal images in `c.Quotient` under `c.mk'` iff they are related by `c`. -/
@[simp, grind =]
theorem eq_iff {c : SMulCon S M} {x y : M} : c.mk' x = c.mk' y ↔ c x y := Quotient.eq
/-- The kernel congruence of `c.mk'` equals `c`. -/
@[simp, grind =] theorem ker_mk' (c : SMulCon S M) : SMulCon.ker c.mk' = c := ext fun _ _ ↦ c.eq_iff
/-- Induction principle for `c.Quotient` via `c.mk'`. -/
@[elab_as_elim, induction_eliminator]
protected theorem Quotient.inductionOn {c : SMulCon S M} {motive : c.Quotient → Prop}
    (q : c.Quotient) (h : ∀ x : M, motive (c.mk' x)) : motive q := Quotient.ind h q
/-- Two-variable induction principle for `c.Quotient` and `d.Quotient` via `mk'`. -/
@[elab_as_elim]
protected theorem Quotient.inductionOn₂ {c : SMulCon S M} {d : SMulCon S N}
    {motive : c.Quotient → d.Quotient → Prop} (q₁ : c.Quotient) (q₂ : d.Quotient)
    (h : ∀ (x : M) (y : N), motive (c.mk' x) (d.mk' y)) : motive q₁ q₂ :=
  _root_.Quotient.inductionOn₂ q₁ q₂ h
/-- Two equivariant maps out of `c.Quotient` are equal iff their compositions with `c.mk'` agree. -/
theorem hom_ext {c : SMulCon S M} {g₁ g₂ : c.Quotient →[S] N}
    (h : g₁.comp c.mk' = g₂.comp c.mk') : g₁ = g₂ :=
  MulActionHom.ext fun q ↦ q.inductionOn fun x ↦ MulActionHom.congr_fun h x
/-- Universal descent of `f : M →[S] N` satisfying `c ≤ SMulCon.ker f` to `c.Quotient →[S] N`. -/
def lift (c : SMulCon S M) (f : M →[S] N) (h : c ≤ SMulCon.ker f) : c.Quotient →[S] N where
  toFun q := Quotient.liftOn' q f fun _ _ hxy ↦ h hxy
  map_smul' s q := q.inductionOn fun x ↦ map_smul f s x
/-- Definitional unfolding of `SMulCon.lift`. -/
theorem lift_def (c : SMulCon S M) (f : M →[S] N) (h : c ≤ SMulCon.ker f) :
    c.lift f h =
      { toFun := fun q ↦ Quotient.liftOn' q f fun _ _ hxy ↦ h hxy
        map_smul' := fun s q ↦ q.inductionOn fun x ↦ map_smul f s x } := rfl
/-- Evaluating `c.lift f h` on `c.mk' x` recovers `f x`. -/
@[simp, grind =] theorem lift_mk' (c : SMulCon S M) (f : M →[S] N) (h : c ≤ SMulCon.ker f) (x : M) :
    c.lift f h (c.mk' x) = f x := rfl
/-- Composing `c.lift f h` with `c.mk'` recovers `f`. -/
@[simp, grind =] theorem lift_comp_mk' (c : SMulCon S M) (f : M →[S] N) (h : c ≤ SMulCon.ker f) :
    (c.lift f h).comp c.mk' = f := MulActionHom.ext fun _ ↦ rfl
/-- Uniqueness of universal quotient factorization through `c.mk'`. -/
theorem lift_unique {c : SMulCon S M} {f : M →[S] N} (h : c ≤ SMulCon.ker f)
    (g : c.Quotient →[S] N) (hg : g.comp c.mk' = f) : g = c.lift f h :=
  hom_ext (hg.trans (c.lift_comp_mk' f h).symm)
/-- Universal equivalence between equivariant maps `M →[S] N` killing `c` and equivariant maps
`c.Quotient →[S] N`. -/
def liftEquiv (c : SMulCon S M) :
    {f : M →[S] N // c ≤ SMulCon.ker f} ≃ (c.Quotient →[S] N) where
  toFun f := c.lift f.val f.property
  invFun g := ⟨g.comp c.mk', fun _ _ hxy ↦ congrArg g (c.eq_iff.mpr hxy)⟩
  left_inv f := Subtype.ext (c.lift_comp_mk' f.val f.property)
  right_inv g := (lift_unique (f := g.comp c.mk')
    (fun _ _ hxy ↦ congrArg g (c.eq_iff.mpr hxy)) g rfl).symm
/-- Applying `c.liftEquiv` on `f` evaluates `c.lift f.1 f.2`. -/
@[simp, grind =]
theorem liftEquiv_apply (c : SMulCon S M) (f : {f : M →[S] N // c ≤ SMulCon.ker f}) :
    (c.liftEquiv f : c.Quotient →[S] N) = c.lift f.val f.property := rfl
/-- Applying `c.liftEquiv.symm` precomposes with `c.mk'`. -/
@[simp, grind =] theorem coe_liftEquiv_symm_apply (c : SMulCon S M) (g : c.Quotient →[S] N) :
    ((c.liftEquiv.symm g : {f : M →[S] N // c ≤ SMulCon.ker f}) : M →[S] N) = g.comp c.mk' := rfl
/-- Canonical equivariant quotient transition map `c.Quotient →[S] d.Quotient` for `c ≤ d`. -/
def mapOfLE {c d : SMulCon S M} (h : c ≤ d) : c.Quotient →[S] d.Quotient :=
  c.lift d.mk' fun _ _ hxy ↦ d.eq_iff.mpr (h hxy)
/-- Definitional unfolding of `SMulCon.mapOfLE`. -/
theorem mapOfLE_def {c d : SMulCon S M} (h : c ≤ d) :
    mapOfLE h = c.lift d.mk' fun _ _ hxy ↦ d.eq_iff.mpr (h hxy) := rfl
/-- Evaluating `mapOfLE h` on `c.mk' x` yields `d.mk' x`. -/
@[simp, grind =]
theorem mapOfLE_mk' {c d : SMulCon S M} (h : c ≤ d) (x : M) : mapOfLE h (c.mk' x) = d.mk' x := rfl
/-- The quotient by `⊥ : SMulCon S M` is `S`-equivariantly isomorphic to `M`. -/
def quotientBotEquiv : (⊥ : SMulCon S M).Quotient ≃[S] M where
  toFun := (⊥ : SMulCon S M).lift (MulActionHom.id S) fun _ _ h ↦ h
  invFun := (⊥ : SMulCon S M).mk'
  left_inv q := q.inductionOn fun _ ↦ rfl
  right_inv _ := rfl
  map_smul' _ q := q.inductionOn fun _ ↦ rfl
/-- Applying `quotientBotEquiv` to `⊥.mk' x` returns `x`. -/
@[simp, grind =]
theorem quotientBotEquiv_mk' (x : M) : quotientBotEquiv ((⊥ : SMulCon S M).mk' x) = x := rfl
/-- Applying `quotientBotEquiv.symm` to `x` returns `⊥.mk' x`. -/
@[simp, grind =] theorem quotientBotEquiv_symm_apply (x : M) :
    (quotientBotEquiv : (⊥ : SMulCon S M).Quotient ≃[S] M).symm x = (⊥ : SMulCon S M).mk' x :=
  (quotientBotEquiv (S := S) (M := M)).toEquiv.injective (by simp)
/-- Canonical injective equivariant lift `(SMulCon.ker f).Quotient →[S] N` of `f : M →[S] N`. -/
def kerLift (f : M →[S] N) : (SMulCon.ker f).Quotient →[S] N :=
  (SMulCon.ker f).lift f fun _ _ h ↦ h
/-- Definitional unfolding of `SMulCon.kerLift`. -/
theorem kerLift_def (f : M →[S] N) : kerLift f = (SMulCon.ker f).lift f fun _ _ h ↦ h := rfl
/-- Evaluating `SMulCon.kerLift f` on `(SMulCon.ker f).mk' x` yields `f x`. -/
@[simp, grind =]
theorem kerLift_mk' (f : M →[S] N) (x : M) : kerLift f ((SMulCon.ker f).mk' x) = f x := rfl
/-- `SMulCon.kerLift f` is always injective. -/
theorem kerLift_injective (f : M →[S] N) : Function.Injective (kerLift f) :=
  fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦ (SMulCon.ker f).eq_iff.mpr h
/-- **First Isomorphism Theorem for `S`-acts**: `(SMulCon.ker f).Quotient` is `S`-equivariantly
isomorphic to `SubMulAction.range f`. -/
noncomputable def quotientKerEquivRange (f : M →[S] N) :
    (SMulCon.ker f).Quotient ≃[S] SubMulAction.range f :=
  MulActionEquiv.ofBijective
    ((SMulCon.ker f).lift (SubMulAction.rangeRestrict f) fun _ _ h ↦ Subtype.ext h)
    ⟨fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        (SMulCon.ker f).eq_iff.mpr (congrArg Subtype.val h),
     fun ⟨_, x, rfl⟩ ↦ ⟨(SMulCon.ker f).mk' x, rfl⟩⟩
/-- Applying `quotientKerEquivRange f` to `(SMulCon.ker f).mk' x` yields `rangeRestrict f x`. -/
@[simp, grind =] theorem quotientKerEquivRange_mk' (f : M →[S] N) (x : M) :
    quotientKerEquivRange f ((SMulCon.ker f).mk' x) = SubMulAction.rangeRestrict f x := rfl
/-- Computable **First Isomorphism Theorem** for `f : M →[S] N` with explicit right inverse `g`. -/
def quotientKerEquivOfRightInverse (f : M →[S] N) (g : N → M)
    (hf : Function.RightInverse g f) : (SMulCon.ker f).Quotient ≃[S] N where
  toFun := kerLift f
  invFun y := (SMulCon.ker f).mk' (g y)
  left_inv q := q.inductionOn fun x ↦ (SMulCon.ker f).eq_iff.mpr (hf (f x))
  right_inv := hf
  map_smul' := map_smul (kerLift f)
/-- Evaluating `quotientKerEquivOfRightInverse f g hf` on `(SMulCon.ker f).mk' x` yields `f x`. -/
@[simp, grind =] theorem quotientKerEquivOfRightInverse_mk' (f : M →[S] N) (g : N → M)
    (hf : Function.RightInverse g f) (x : M) :
    quotientKerEquivOfRightInverse f g hf ((SMulCon.ker f).mk' x) = f x := rfl
/-- Evaluating `(quotientKerEquivOfRightInverse f g hf).symm` on `y` yields
`(SMulCon.ker f).mk' (g y)`. -/
@[simp, grind =] theorem quotientKerEquivOfRightInverse_symm_apply (f : M →[S] N) (g : N → M)
    (hf : Function.RightInverse g f) (y : N) :
    (quotientKerEquivOfRightInverse f g hf).symm y = (SMulCon.ker f).mk' (g y) :=
  (quotientKerEquivOfRightInverse f g hf).toEquiv.injective (by simp [hf y])
/-- **First Isomorphism Theorem for surjective `S`-equivariant maps**: if `f : M →[S] N` is
surjective, `(SMulCon.ker f).Quotient` is `S`-equivariantly isomorphic to `N`. -/
noncomputable def quotientKerEquivOfSurjective (f : M →[S] N) (hf : Function.Surjective f) :
    (SMulCon.ker f).Quotient ≃[S] N :=
  quotientKerEquivOfRightInverse f (Function.surjInv hf) (Function.rightInverse_surjInv hf)
/-- Evaluating `quotientKerEquivOfSurjective f hf` on `(SMulCon.ker f).mk' x` yields `f x`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_mk' (f : M →[S] N) (hf : Function.Surjective f) (x : M) :
    quotientKerEquivOfSurjective f hf ((SMulCon.ker f).mk' x) = f x := rfl

end QuotientAndFirstIso

end SMulCon

namespace SubMulAction

section ReesQuotient

variable {S M N : Type*} [SMul S M] [SMul S N]

/-- The **Rees congruence** `p.reesCon : SMulCon S M` collapsing `p : SubMulAction S M` to a single
congruence class while leaving elements outside `p` in singleton classes. -/
def reesCon (p : SubMulAction S M) : SMulCon S M where
  r x y := x = y ∨ x ∈ p ∧ y ∈ p
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩,
     fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _⟩ ↦
       h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩
  smul s _ _ h := h.elim (fun e ↦ Or.inl (congrArg (s • ·) e))
    fun ⟨hx, hy⟩ ↦ Or.inr ⟨p.smul_mem s hx, p.smul_mem s hy⟩
/-- Definitional unfolding of `SubMulAction.reesCon`. -/
theorem reesCon_def (p : SubMulAction S M) :
    p.reesCon =
      { r := fun x y ↦ x = y ∨ x ∈ p ∧ y ∈ p
        iseqv :=
          ⟨fun _ ↦ Or.inl rfl,
           fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩,
           fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _⟩ ↦
             h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩
        smul := fun s _ _ h ↦ h.elim (fun e ↦ Or.inl (congrArg (s • ·) e))
          fun ⟨hx, hy⟩ ↦ Or.inr ⟨p.smul_mem s hx, p.smul_mem s hy⟩ } := rfl
/-- `p.reesCon` relates `x` and `y` iff `x = y` or both `x` and `y` belong to `p`. -/
@[simp, grind =] theorem reesCon_rel (p : SubMulAction S M) (x y : M) :
    p.reesCon x y ↔ x = y ∨ x ∈ p ∧ y ∈ p := Iff.rfl
/-- The Rees congruence of `⊥` is `⊥`. -/
@[simp, grind =] theorem reesCon_bot : (⊥ : SubMulAction S M).reesCon = ⊥ :=
  SMulCon.ext fun _ _ ↦ ⟨fun h ↦ h.elim id fun ⟨hx, _⟩ ↦ False.elim hx, Or.inl⟩
/-- The Rees congruence of `⊤` is `⊤`. -/
@[simp, grind =] theorem reesCon_top : (⊤ : SubMulAction S M).reesCon = ⊤ :=
  SMulCon.eq_top_iff.mpr fun _ _ ↦ Or.inr ⟨trivial, trivial⟩
/-- Monotonicity of `SubMulAction.reesCon` with respect to inclusion of sub-acts. -/
theorem reesCon_mono {p q : SubMulAction S M} (h : p ≤ q) : p.reesCon ≤ q.reesCon :=
  fun _ _ hxy ↦ hxy.elim Or.inl fun ⟨hx, hy⟩ ↦ Or.inr ⟨h hx, h hy⟩
/-- Any two elements of `p` map to the same class in `p.reesCon.Quotient`. -/
theorem reesCon_mk'_eq_of_mem {p : SubMulAction S M} {x y : M} (hx : x ∈ p) (hy : y ∈ p) :
    p.reesCon.mk' x = p.reesCon.mk' y := p.reesCon.eq_iff.mpr (Or.inr ⟨hx, hy⟩)
/-- For `x ∉ p`, `p.reesCon.mk' x = p.reesCon.mk' y` holds if and only if `x = y`. -/
theorem reesCon_mk'_eq_iff_of_notMem {p : SubMulAction S M} {x y : M} (hx : x ∉ p) :
    p.reesCon.mk' x = p.reesCon.mk' y ↔ x = y :=
  ⟨fun h ↦ (p.reesCon.eq_iff.mp h).elim id fun ⟨hxp, _⟩ ↦ (hx hxp).elim, fun h ↦ h ▸ rfl⟩
/-- `p.reesCon.mk'` is injective on `(p : Set M)ᶜ`. -/
theorem injOn_compl_reesCon_mk' (p : SubMulAction S M) : Set.InjOn p.reesCon.mk' (p : Set M)ᶜ :=
  fun _ hx _ _ hxy ↦ (reesCon_mk'_eq_iff_of_notMem hx).mp hxy
/-- The collapsed fixed point (zero element) in `p.reesCon.Quotient` when `p` is nonempty. -/
noncomputable def reesZero (p : SubMulAction S M) (hp : (p : Set M).Nonempty) :
    p.reesCon.Quotient := p.reesCon.mk' hp.some
/-- Definitional unfolding of `SubMulAction.reesZero`. -/
theorem reesZero_def (p : SubMulAction S M) (hp : (p : Set M).Nonempty) :
    p.reesZero hp = p.reesCon.mk' hp.some := rfl
/-- Every element of `p` maps to `p.reesZero hp` in `p.reesCon.Quotient`. -/
theorem reesCon_mk'_eq_reesZero_of_mem {p : SubMulAction S M} (hp : (p : Set M).Nonempty)
    {x : M} (hx : x ∈ p) : p.reesCon.mk' x = p.reesZero hp :=
  reesCon_mk'_eq_of_mem hx hp.some_mem
/-- An element `x : M` maps to `p.reesZero hp` iff `x ∈ p`. -/
@[simp, grind =]
theorem reesCon_mk'_eq_reesZero_iff {p : SubMulAction S M} (hp : (p : Set M).Nonempty) {x : M} :
    p.reesCon.mk' x = p.reesZero hp ↔ x ∈ p :=
  ⟨fun h ↦ (p.reesCon.eq_iff.mp h).elim (fun e ↦ e ▸ hp.some_mem) And.left,
   reesCon_mk'_eq_reesZero_of_mem hp⟩
/-- The collapsed class `p.reesZero hp` is a fixed point for scalar multiplication by `S`. -/
@[simp, grind =] theorem smul_reesZero {p : SubMulAction S M} (hp : (p : Set M).Nonempty) (s : S) :
    s • p.reesZero hp = p.reesZero hp := by
  rw [reesZero_def, ← map_smul]
  exact reesCon_mk'_eq_reesZero_of_mem hp (p.smul_mem s hp.some_mem)
/-- The preimage of `{p.reesZero hp}` under `p.reesCon.mk'` is `(p : Set M)`. -/
theorem preimage_reesZero {p : SubMulAction S M} (hp : (p : Set M).Nonempty) :
    p.reesCon.mk' ⁻¹' {p.reesZero hp} = (p : Set M) :=
  Set.ext fun _ ↦ reesCon_mk'_eq_reesZero_iff hp
/-- Universal lift of `f : M →[S] N` constant on `p` to `p.reesCon.Quotient →[S] N`. -/
def reesLift (p : SubMulAction S M) (f : M →[S] N) (hf : ∀ x ∈ p, ∀ y ∈ p, f x = f y) :
    p.reesCon.Quotient →[S] N :=
  p.reesCon.lift f fun _ _ h ↦ h.elim (congrArg f) fun ⟨hx, hy⟩ ↦ hf _ hx _ hy
/-- Definitional unfolding of `SubMulAction.reesLift`. -/
theorem reesLift_def (p : SubMulAction S M) (f : M →[S] N) (hf : ∀ x ∈ p, ∀ y ∈ p, f x = f y) :
    p.reesLift f hf =
      p.reesCon.lift f fun _ _ h ↦ h.elim (congrArg f) fun ⟨hx, hy⟩ ↦ hf _ hx _ hy := rfl
/-- Evaluating `p.reesLift f hf` on `p.reesCon.mk' x` yields `f x`. -/
@[simp, grind =]
theorem reesLift_mk' (p : SubMulAction S M) (f : M →[S] N) (hf : ∀ x ∈ p, ∀ y ∈ p, f x = f y)
    (x : M) : p.reesLift f hf (p.reesCon.mk' x) = f x := rfl
/-- Universal bijection between equivariant maps `p.reesCon.Quotient →[S] N` and equivariant maps
`M →[S] N` constant on `p`. -/
def reesLiftEquiv (p : SubMulAction S M) :
    (p.reesCon.Quotient →[S] N) ≃ {f : M →[S] N // ∀ x ∈ p, ∀ y ∈ p, f x = f y} where
  toFun g := ⟨g.comp p.reesCon.mk', fun _ hx _ hy ↦ congrArg g (reesCon_mk'_eq_of_mem hx hy)⟩
  invFun f := p.reesLift f.val f.property
  left_inv _ := SMulCon.hom_ext rfl
  right_inv _ := Subtype.ext (MulActionHom.ext fun _ ↦ rfl)
/-- Applying `p.reesLiftEquiv` precomposes with `p.reesCon.mk'`. -/
@[simp, grind =]
theorem coe_reesLiftEquiv_apply (p : SubMulAction S M) (g : p.reesCon.Quotient →[S] N) :
    ((p.reesLiftEquiv g : {f : M →[S] N // ∀ x ∈ p, ∀ y ∈ p, f x = f y}) : M →[S] N) =
      g.comp p.reesCon.mk' := rfl
/-- Applying `p.reesLiftEquiv.symm` evaluates `p.reesLift`. -/
@[simp, grind =] theorem reesLiftEquiv_symm_apply (p : SubMulAction S M)
    (f : {f : M →[S] N // ∀ x ∈ p, ∀ y ∈ p, f x = f y}) :
    p.reesLiftEquiv.symm f = p.reesLift f.val f.property := rfl
private noncomputable def reesQuotientEquivOption (p : SubMulAction S M)
    (hp : (p : Set M).Nonempty) : Option ((p : Set M)ᶜ : Set M) ≃ p.reesCon.Quotient :=
  Equiv.ofBijective (fun o ↦ o.elim (p.reesZero hp) fun x ↦ p.reesCon.mk' x.val)
    ⟨fun a b h ↦ match a, b with
      | none, none => rfl
      | none, some y => (y.property ((reesCon_mk'_eq_reesZero_iff hp).mp h.symm)).elim
      | some x, none => (x.property ((reesCon_mk'_eq_reesZero_iff hp).mp h)).elim
      | some x, some _ => congrArg some (Subtype.ext
          ((reesCon_mk'_eq_iff_of_notMem x.property).mp h)),
     fun q ↦ q.inductionOn fun x ↦ (Classical.em (x ∈ p)).elim
       (fun hx ↦ ⟨none, (reesCon_mk'_eq_reesZero_of_mem hp hx).symm⟩)
       fun hx ↦ ⟨some ⟨x, hx⟩, rfl⟩⟩
/-- Cardinality of a Rees quotient when `(p : Set M)ᶜ` is finite and `p` is nonempty:
`Nat.card p.reesCon.Quotient = Nat.card (p : Set M)ᶜ + 1`. -/
theorem natCard_reesCon_quotient_eq_compl_add_one {p : SubMulAction S M}
    (hp : (p : Set M).Nonempty) (hc : (p : Set M)ᶜ.Finite) :
    Nat.card p.reesCon.Quotient = Nat.card ((p : Set M)ᶜ : Set M) + 1 := by
  have _inst : Finite ((p : Set M)ᶜ : Set M) := hc.to_subtype
  rw [Nat.card_congr ((reesQuotientEquivOption p hp).symm.trans
      (Equiv.optionEquivSumPUnit.{0} _)), Nat.card_sum, Nat.card_unique (α := PUnit)]
/-- **Rees Quotient Cardinality Identity**: for finite `M` and nonempty `p : SubMulAction S M`,
`Nat.card p.reesCon.Quotient + Nat.card p = Nat.card M + 1`. -/
theorem natCard_reesCon_quotient_add_natCard [Finite M] {p : SubMulAction S M}
    (hp : (p : Set M).Nonempty) :
    Nat.card p.reesCon.Quotient + Nat.card p = Nat.card M + 1 := by
  have hsum : Nat.card (p : Set M) + Nat.card ((p : Set M)ᶜ : Set M) = Nat.card M := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (@Equiv.Set.sumCompl M (p : Set M) (Classical.decPred _))
  have hpcard : Nat.card (p : Set M) = Nat.card p := rfl
  rw [natCard_reesCon_quotient_eq_compl_add_one hp (Set.toFinite _)]
  omega

end ReesQuotient

end SubMulAction

/-! ### 3. Third Isomorphism, Correspondence, and Second (Diamond) Isomorphism Theorems -/

namespace SMulCon

section SecondAndThirdIso

variable {S M : Type*} [SMul S M]

/-- Induced scalar congruence `(d / c)` on `c.Quotient` for `c ≤ d : SMulCon S M`, relating
`c.mk' x` and `c.mk' y` iff `d x y`. -/
def quotientCon {c d : SMulCon S M} (h : c ≤ d) : SMulCon S c.Quotient where
  r := Quotient.lift₂ (fun x y ↦ d x y) fun _ _ _ _ hx hy ↦
    propext ⟨fun hxy ↦ d.trans (d.symm (h hx)) (d.trans hxy (h hy)),
             fun hxy ↦ d.trans (h hx) (d.trans hxy (d.symm (h hy)))⟩
  iseqv :=
    ⟨fun q ↦ q.inductionOn fun x ↦ d.refl x,
     fun {q₁ q₂} ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ hxy ↦ d.symm hxy,
     fun {q₁ q₂ q₃} ↦ by
       induction q₁ using SMulCon.Quotient.inductionOn
       induction q₂ using SMulCon.Quotient.inductionOn
       induction q₃ using SMulCon.Quotient.inductionOn
       exact fun h₁ h₂ ↦ d.trans h₁ h₂⟩
  smul s {q₁ q₂} := SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ hxy ↦ d.smul s hxy
/-- `quotientCon h` relates `c.mk' x` and `c.mk' y` iff `d x y`. -/
@[simp, grind =] theorem quotientCon_mk' {c d : SMulCon S M} (h : c ≤ d) (x y : M) :
    quotientCon h (c.mk' x) (c.mk' y) ↔ d x y := Iff.rfl
/-- Pulling back `quotientCon h` along `c.mk'` recovers `d`. -/
@[simp, grind =] theorem comap_mk'_quotientCon {c d : SMulCon S M} (h : c ≤ d) :
    SMulCon.comap c.mk' (quotientCon h) = d := rfl
/-- **Third Isomorphism Theorem for `S`-acts**: for `c ≤ d : SMulCon S M`, the iterated quotient
`(quotientCon h).Quotient` is `S`-equivariantly isomorphic to `d.Quotient`. -/
def quotientQuotientEquiv {c d : SMulCon S M} (h : c ≤ d) :
    (quotientCon h).Quotient ≃[S] d.Quotient where
  toFun := (quotientCon h).lift (mapOfLE h) fun q₁ q₂ ↦
    SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ hxy ↦ d.eq_iff.mpr hxy
  invFun := d.lift ((quotientCon h).mk'.comp c.mk') fun _ _ hxy ↦ (quotientCon h).eq_iff.mpr hxy
  left_inv Q := Q.inductionOn fun q ↦ q.inductionOn fun _ ↦ rfl
  right_inv q := q.inductionOn fun _ ↦ rfl
  map_smul' _ Q := Q.inductionOn fun q ↦ q.inductionOn fun _ ↦ rfl
/-- Evaluating `quotientQuotientEquiv h` on `(quotientCon h).mk' (c.mk' x)` yields `d.mk' x`. -/
@[simp, grind =] theorem quotientQuotientEquiv_mk' {c d : SMulCon S M} (h : c ≤ d) (x : M) :
    quotientQuotientEquiv h ((quotientCon h).mk' (c.mk' x)) = d.mk' x := rfl
/-- Evaluating `(quotientQuotientEquiv h).symm` on `d.mk' x` yields
`(quotientCon h).mk' (c.mk' x)`. -/
@[simp, grind =] theorem quotientQuotientEquiv_symm_mk' {c d : SMulCon S M} (h : c ≤ d) (x : M) :
    (quotientQuotientEquiv h).symm (d.mk' x) = (quotientCon h).mk' (c.mk' x) :=
  (quotientQuotientEquiv h).toEquiv.injective (by simp)
/-- **Correspondence (Lattice Isomorphism) Theorem for `S`-acts**: order isomorphism between scalar
congruences on `c.Quotient` and scalar congruences on `M` containing `c`. -/
def correspondenceOrderIso (c : SMulCon S M) : SMulCon S c.Quotient ≃o Set.Ici c where
  toFun e := ⟨SMulCon.comap c.mk' e, fun _ _ hxy ↦ by
    change e (c.mk' _) (c.mk' _); rw [c.eq_iff.mpr hxy]⟩
  invFun d := quotientCon d.property
  left_inv e := ext fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Iff.rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {e₁ e₂} :=
    ⟨fun h q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ h (x := x) (y := y) hxy,
     fun h _ _ hxy ↦ h hxy⟩
/-- Coercing `correspondenceOrderIso c e` to `SMulCon S M` yields `SMulCon.comap c.mk' e`. -/
@[simp, grind =]
theorem coe_correspondenceOrderIso_apply (c : SMulCon S M) (e : SMulCon S c.Quotient) :
    (correspondenceOrderIso c e : SMulCon S M) = SMulCon.comap c.mk' e := rfl
/-- Evaluating `(correspondenceOrderIso c).symm` on `d : Set.Ici c` yields `quotientCon d.2`. -/
@[simp, grind =] theorem correspondenceOrderIso_symm_apply (c : SMulCon S M) (d : Set.Ici c) :
    (correspondenceOrderIso c).symm d = quotientCon d.property := rfl
/-- The `c`-saturation of `p : SubMulAction S M`, consisting of all `x : M` congruent modulo `c` to
some element of `p`. -/
def saturation (c : SMulCon S M) (p : SubMulAction S M) : SubMulAction S M where
  carrier := {x : M | ∃ y ∈ p, c x y}
  smul_mem' s _ := fun ⟨y, hy, hxy⟩ ↦ ⟨s • y, p.smul_mem s hy, c.smul s hxy⟩
/-- Definitional unfolding of `SMulCon.saturation`. -/
theorem saturation_def (c : SMulCon S M) (p : SubMulAction S M) :
    c.saturation p =
      { carrier := {x : M | ∃ y ∈ p, c x y}
        smul_mem' := fun s _ ⟨y, hy, hxy⟩ ↦ ⟨s • y, p.smul_mem s hy, c.smul s hxy⟩ } := rfl
/-- Membership in `c.saturation p` holds iff `∃ y ∈ p, c x y`. -/
@[simp, grind =] theorem mem_saturation {c : SMulCon S M} {p : SubMulAction S M} {x : M} :
    x ∈ c.saturation p ↔ ∃ y ∈ p, c x y := Iff.rfl
/-- Every `SubMulAction` is contained in its `c`-saturation. -/
theorem le_saturation (c : SMulCon S M) (p : SubMulAction S M) : p ≤ c.saturation p :=
  fun x hx ↦ ⟨x, hx, c.refl x⟩
/-- Preimage under `c.mk'` of `p.map c.mk'` equals `c.saturation p`. -/
@[simp, grind =] theorem comap_mk'_map_mk' (c : SMulCon S M) (p : SubMulAction S M) :
    (p.map c.mk').comap c.mk' = c.saturation p :=
  SubMulAction.ext fun _ ↦
    ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, c.eq_iff.mp h.symm⟩,
     fun ⟨y, hy, h⟩ ↦ ⟨y, hy, c.eq_iff.mpr (c.symm h)⟩⟩
/-- Projecting `c.saturation p` to `c.Quotient` agrees with projecting `p`. -/
@[simp, grind =] theorem map_mk'_saturation (c : SMulCon S M) (p : SubMulAction S M) :
    (c.saturation p).map c.mk' = p.map c.mk' :=
  le_antisymm
    (by rintro _ ⟨x, ⟨y, hy, hxy⟩, rfl⟩; exact ⟨y, hy, c.eq_iff.mpr (c.symm hxy)⟩)
    ((SubMulAction.gc_map_comap c.mk').monotone_l (c.le_saturation p))
/-- `SMulCon.saturation c` is idempotent. -/
@[simp, grind =] theorem saturation_idem (c : SMulCon S M) (p : SubMulAction S M) :
    c.saturation (c.saturation p) = c.saturation p :=
  le_antisymm (fun _ ⟨_, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨z, hz, c.trans hxy hyz⟩) (c.le_saturation _)
/-- **Second (Diamond) Isomorphism Theorem for `S`-acts** (sub-act quotient to quotient image):
`(SMulCon.comap p.subtype c).Quotient ≃[S] p.map c.mk'`. -/
noncomputable def quotientComapSubtypeEquivMapMk' (c : SMulCon S M) (p : SubMulAction S M) :
    (SMulCon.comap p.subtype c).Quotient ≃[S] p.map c.mk' :=
  MulActionEquiv.ofBijective
    ((SMulCon.comap p.subtype c).lift
      (SubMulAction.codRestrict (p.map c.mk')
          (c.mk'.comp p.subtype) fun x ↦ ⟨x.val, x.property, rfl⟩)
      fun _ _ h ↦ Subtype.ext (c.eq_iff.mpr h))
    ⟨fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        (SMulCon.comap p.subtype c).eq_iff.mpr (c.eq_iff.mp (congrArg Subtype.val h)),
     fun ⟨_, x, hx, rfl⟩ ↦ ⟨(SMulCon.comap p.subtype c).mk' ⟨x, hx⟩, rfl⟩⟩
/-- Evaluating `quotientComapSubtypeEquivMapMk' c p` on `(SMulCon.comap p.subtype c).mk' x` yields
`c.mk' x.1` inside `p.map c.mk'`. -/
@[simp, grind =]
theorem coe_quotientComapSubtypeEquivMapMk'_mk' (c : SMulCon S M) (p : SubMulAction S M) (x : p) :
    (quotientComapSubtypeEquivMapMk' c p ((SMulCon.comap p.subtype c).mk' x) : c.Quotient) =
      c.mk' x.val := rfl
/-- **Second (Diamond) Isomorphism Theorem for `S`-acts** (quotient image to saturated sub-act
quotient): `p.map c.mk' ≃[S] (SMulCon.comap (c.saturation p).subtype c).Quotient`. -/
noncomputable def mapMk'EquivQuotientComapSaturation (c : SMulCon S M) (p : SubMulAction S M) :
    p.map c.mk' ≃[S] (SMulCon.comap (c.saturation p).subtype c).Quotient :=
  MulActionEquiv.symm <| MulActionEquiv.ofBijective
    ((SMulCon.comap (c.saturation p).subtype c).lift
      (SubMulAction.codRestrict (p.map c.mk') (c.mk'.comp (c.saturation p).subtype)
        fun x ↦ let ⟨y, hy, hxy⟩ := x.property; ⟨y, hy, c.eq_iff.mpr (c.symm hxy)⟩)
      fun _ _ h ↦ Subtype.ext (c.eq_iff.mpr h))
    ⟨fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        (SMulCon.comap (c.saturation p).subtype c).eq_iff.mpr
          (c.eq_iff.mp (congrArg Subtype.val h)),
     fun ⟨_, x, hx, rfl⟩ ↦
       ⟨(SMulCon.comap (c.saturation p).subtype c).mk' ⟨x, c.le_saturation p hx⟩, rfl⟩⟩
/-- Evaluating `(mapMk'EquivQuotientComapSaturation c p).symm` on
`(SMulCon.comap (c.saturation p).subtype c).mk' x` yields `c.mk' x.1` in `p.map c.mk'`. -/
@[simp, grind =]
theorem coe_mapMk'EquivQuotientComapSaturation_symm_mk' (c : SMulCon S M) (p : SubMulAction S M)
    (x : c.saturation p) :
    ((mapMk'EquivQuotientComapSaturation c p).symm
      ((SMulCon.comap (c.saturation p).subtype c).mk' x) : c.Quotient) = c.mk' x.val := by
  rw [mapMk'EquivQuotientComapSaturation, MulActionEquiv.symm_symm]
  rfl
/-- Evaluating `mapMk'EquivQuotientComapSaturation c p` on `⟨c.mk' x, hx'⟩` for `hx : x ∈ p` yields
`(SMulCon.comap (c.saturation p).subtype c).mk' ⟨x, c.le_saturation p hx⟩`. -/
theorem mapMk'EquivQuotientComapSaturation_apply_of_mem (c : SMulCon S M) (p : SubMulAction S M)
    {x : M} (hx : x ∈ p) (hx' : c.mk' x ∈ p.map c.mk') :
    mapMk'EquivQuotientComapSaturation c p ⟨c.mk' x, hx'⟩ =
      (SMulCon.comap (c.saturation p).subtype c).mk' ⟨x, c.le_saturation p hx⟩ := by
  apply (mapMk'EquivQuotientComapSaturation c p).symm.toEquiv.injective
  simp only [MulActionEquiv.apply_eq_toEquiv, MulActionEquiv.symm_apply_apply]
  exact Subtype.ext (coe_mapMk'EquivQuotientComapSaturation_symm_mk' c p
    ⟨x, c.le_saturation p hx⟩).symm
/-- Composite **Diamond Isomorphism** `(SMulCon.comap p.subtype c).Quotient ≃[S]
(SMulCon.comap (c.saturation p).subtype c).Quotient`. -/
noncomputable def diamondEquiv (c : SMulCon S M) (p : SubMulAction S M) :
    (SMulCon.comap p.subtype c).Quotient ≃[S]
      (SMulCon.comap (c.saturation p).subtype c).Quotient :=
  (quotientComapSubtypeEquivMapMk' c p).trans (mapMk'EquivQuotientComapSaturation c p)
/-- Evaluating `diamondEquiv c p` on `(SMulCon.comap p.subtype c).mk' x` embeds `x` into
`c.saturation p`. -/
@[simp, grind =] theorem diamondEquiv_mk' (c : SMulCon S M) (p : SubMulAction S M) (x : p) :
    diamondEquiv c p ((SMulCon.comap p.subtype c).mk' x) =
      (SMulCon.comap (c.saturation p).subtype c).mk' ⟨x.val, c.le_saturation p x.property⟩ := by
  rw [diamondEquiv, MulActionEquiv.trans_apply]
  have heq : quotientComapSubtypeEquivMapMk' c p ((SMulCon.comap p.subtype c).mk' x) =
      ⟨c.mk' x.val, x.val, x.property, rfl⟩ :=
          Subtype.ext (coe_quotientComapSubtypeEquivMapMk'_mk' c p x)
  rw [heq]
  exact mapMk'EquivQuotientComapSaturation_apply_of_mem c p x.property ⟨x.val, x.property, rfl⟩

end SecondAndThirdIso

end SMulCon

/-! ### 4. Coproduct Combinators and Binary & Indexed Amalgamations (Pushouts) of `S`-Acts -/

namespace MulActionHom

section Coproducts

variable {S ι A B X : Type*} {F : ι → Type*}

/-- Left coproduct injection `Sum.inl` as a bundled `S`-equivariant map `A →[S] A ⊕ B`. -/
def inl (S A B : Type*) [SMul S A] [SMul S B] : A →[S] A ⊕ B := ⟨Sum.inl, fun _ _ ↦ rfl⟩
/-- Definitional unfolding of `MulActionHom.inl`. -/
theorem inl_def (S A B : Type*) [SMul S A] [SMul S B] :
    inl S A B = ⟨Sum.inl, fun _ _ ↦ rfl⟩ := rfl
/-- Applying `MulActionHom.inl S A B` yields `Sum.inl`. -/
@[simp, grind =] theorem inl_apply [SMul S A] [SMul S B] (a : A) : inl S A B a = Sum.inl a := rfl
/-- Right coproduct injection `Sum.inr` as a bundled `S`-equivariant map `B →[S] A ⊕ B`. -/
def inr (S A B : Type*) [SMul S A] [SMul S B] : B →[S] A ⊕ B := ⟨Sum.inr, fun _ _ ↦ rfl⟩
/-- Definitional unfolding of `MulActionHom.inr`. -/
theorem inr_def (S A B : Type*) [SMul S A] [SMul S B] :
    inr S A B = ⟨Sum.inr, fun _ _ ↦ rfl⟩ := rfl
/-- Applying `MulActionHom.inr S A B` yields `Sum.inr`. -/
@[simp, grind =] theorem inr_apply [SMul S A] [SMul S B] (b : B) : inr S A B b = Sum.inr b := rfl
/-- Coproduct elimination `Sum.elim φ ψ` as a bundled `S`-equivariant map `A ⊕ B →[S] X`. -/
def sumElim [SMul S A] [SMul S B] [SMul S X] (φ : A →[S] X) (ψ : B →[S] X) : A ⊕ B →[S] X where
  toFun := Sum.elim φ ψ
  map_smul' s x := by cases x <;> simp
/-- Definitional unfolding of `MulActionHom.sumElim`. -/
theorem sumElim_def [SMul S A] [SMul S B] [SMul S X] (φ : A →[S] X) (ψ : B →[S] X) :
    sumElim φ ψ = ⟨Sum.elim φ ψ, fun s x ↦ by cases x <;> simp⟩ := rfl
/-- Evaluating `sumElim φ ψ` on `Sum.inl a` yields `φ a`. -/
@[simp, grind =]
theorem sumElim_inl [SMul S A] [SMul S B] [SMul S X] (φ : A →[S] X) (ψ : B →[S] X) (a : A) :
    sumElim φ ψ (Sum.inl a) = φ a := rfl
/-- Evaluating `sumElim φ ψ` on `Sum.inr b` yields `ψ b`. -/
@[simp, grind =]
theorem sumElim_inr [SMul S A] [SMul S B] [SMul S X] (φ : A →[S] X) (ψ : B →[S] X) (b : B) :
    sumElim φ ψ (Sum.inr b) = ψ b := rfl
/-- Indexed coproduct injection `Sigma.mk i` as a bundled map `F i →[S] Σ j, F j`. -/
def sigmaMk (S : Type*) {ι : Type*} (F : ι → Type*) [∀ i, SMul S (F i)] (i : ι) :
    F i →[S] Σ j, F j := ⟨Sigma.mk i, fun _ _ ↦ rfl⟩
/-- Definitional unfolding of `MulActionHom.sigmaMk`. -/
theorem sigmaMk_def (S : Type*) {ι : Type*} (F : ι → Type*) [∀ i, SMul S (F i)] (i : ι) :
    sigmaMk S F i = ⟨Sigma.mk i, fun _ _ ↦ rfl⟩ := rfl
/-- Applying `MulActionHom.sigmaMk S F i` yields `Sigma.mk i`. -/
@[simp, grind =]
theorem sigmaMk_apply [∀ i, SMul S (F i)] (i : ι) (a : F i) : sigmaMk S F i a = ⟨i, a⟩ := rfl
/-- Indexed coproduct elimination out of `Σ i, F i` from a family `g : ∀ i, F i →[S] X`. -/
def sigmaDesc [∀ i, SMul S (F i)] [SMul S X] (g : ∀ i, F i →[S] X) : (Σ i, F i) →[S] X where
  toFun x := g x.1 x.2
  map_smul' s x := by cases x; exact map_smul (g _) s _
/-- Definitional unfolding of `MulActionHom.sigmaDesc`. -/
theorem sigmaDesc_def [∀ i, SMul S (F i)] [SMul S X] (g : ∀ i, F i →[S] X) :
    sigmaDesc g = ⟨fun x ↦ g x.1 x.2, fun s x ↦ by cases x; exact map_smul (g _) s _⟩ := rfl
/-- Evaluating `sigmaDesc g` on `⟨i, a⟩` yields `g i a`. -/
@[simp, grind =]
theorem sigmaDesc_mk [∀ i, SMul S (F i)] [SMul S X] (g : ∀ i, F i →[S] X) (i : ι) (a : F i) :
    sigmaDesc g ⟨i, a⟩ = g i a := rfl

end Coproducts

end MulActionHom

namespace MulAction

section BinaryAmalgam

variable {S U A B X : Type*}

/-- Scalar congruence on `A ⊕ B` generated by identifying `Sum.inl (f u)` with `Sum.inr (g u)` for
all `u : U`. -/
def amalgamCon [SMul S U] [SMul S A] [SMul S B] (f : U →[S] A) (g : U →[S] B) :
    SMulCon S (A ⊕ B) :=
  SMulCon.smulConGen fun x y ↦ ∃ u : U, x = Sum.inl (f u) ∧ y = Sum.inr (g u)
/-- Definitional unfolding of `MulAction.amalgamCon`. -/
theorem amalgamCon_def [SMul S U] [SMul S A] [SMul S B] (f : U →[S] A) (g : U →[S] B) :
    amalgamCon f g =
      SMulCon.smulConGen fun x y ↦ ∃ u : U, x = Sum.inl (f u) ∧ y = Sum.inr (g u) := rfl
/-- The **binary amalgamated coproduct** (pushout) `A ⊔^U B` of `S`-acts along `f : U →[S] A` and
`g : U →[S] B`. -/
def Amalgam [SMul S U] [SMul S A] [SMul S B] (f : U →[S] A) (g : U →[S] B) : Type _ :=
  (amalgamCon f g).Quotient
/-- Definitional unfolding of `MulAction.Amalgam`. -/
theorem Amalgam.def_eq [SMul S U] [SMul S A] [SMul S B] (f : U →[S] A) (g : U →[S] B) :
    Amalgam f g = (amalgamCon f g).Quotient := rfl

namespace Amalgam

/-- Scalar multiplication on `Amalgam f g`. -/
instance instSMul [SMul S U] [SMul S A] [SMul S B] (f : U →[S] A) (g : U →[S] B) :
    SMul S (Amalgam f g) := inferInstanceAs (SMul S (amalgamCon f g).Quotient)
/-- Monoid action on `Amalgam f g`. -/
instance instMulAction [Monoid S] [MulAction S U] [MulAction S A] [MulAction S B]
    (f : U →[S] A) (g : U →[S] B) : MulAction S (Amalgam f g) :=
  inferInstanceAs (MulAction S (amalgamCon f g).Quotient)

section Universal

variable [SMul S U] [SMul S A] [SMul S B] [SMul S X]

/-- Left canonical `S`-equivariant leg `A →[S] Amalgam f g`. -/
def inl (f : U →[S] A) (g : U →[S] B) : A →[S] Amalgam f g :=
  (amalgamCon f g).mk'.comp (MulActionHom.inl S A B)
/-- Definitional unfolding of `MulAction.Amalgam.inl`. -/
theorem inl_def (f : U →[S] A) (g : U →[S] B) :
    inl f g = (amalgamCon f g).mk'.comp (MulActionHom.inl S A B) := rfl
/-- Right canonical `S`-equivariant leg `B →[S] Amalgam f g`. -/
def inr (f : U →[S] A) (g : U →[S] B) : B →[S] Amalgam f g :=
  (amalgamCon f g).mk'.comp (MulActionHom.inr S A B)
/-- Definitional unfolding of `MulAction.Amalgam.inr`. -/
theorem inr_def (f : U →[S] A) (g : U →[S] B) :
    inr f g = (amalgamCon f g).mk'.comp (MulActionHom.inr S A B) := rfl
/-- Pointwise pushout gluing law: `inl f g (f u) = inr f g (g u)` for every `u : U`. -/
theorem inl_apply_eq_inr_apply (f : U →[S] A) (g : U →[S] B) (u : U) :
    inl f g (f u) = inr f g (g u) :=
  (amalgamCon f g).eq_iff.mpr (SMulCon.rel_smulConGen_of ⟨u, rfl, rfl⟩)
/-- Pushout square commutativity: `(inl f g).comp f = (inr f g).comp g`. -/
theorem inl_comp_eq_inr_comp (f : U →[S] A) (g : U →[S] B) :
    (inl f g).comp f = (inr f g).comp g :=
  MulActionHom.ext (inl_apply_eq_inr_apply f g)
/-- Case-analysis induction principle for `Amalgam f g` along `inl f g` and `inr f g`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {f : U →[S] A} {g : U →[S] B} {motive : Amalgam f g → Prop}
    (z : Amalgam f g) (hinl : ∀ a : A, motive (inl f g a)) (hinr : ∀ b : B, motive (inr f g b)) :
    motive z :=
  SMulCon.Quotient.inductionOn z fun x ↦ by
    cases x with | inl a => exact hinl a | inr b => exact hinr b
/-- The images of `inl f g` and `inr f g` jointly cover `Amalgam f g`. -/
theorem range_inl_union_range_inr (f : U →[S] A) (g : U →[S] B) :
    Set.range (inl f g) ∪ Set.range (inr f g) = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ z.inductionOn (fun a ↦ Or.inl ⟨a, rfl⟩) fun b ↦ Or.inr ⟨b, rfl⟩
/-- Morphisms out of `Amalgam f g` are uniquely determined by their compositions with `inl` and
`inr`. -/
theorem hom_ext {f : U →[S] A} {g : U →[S] B} {k₁ k₂ : Amalgam f g →[S] X}
    (h₁ : k₁.comp (inl f g) = k₂.comp (inl f g)) (h₂ : k₁.comp (inr f g) = k₂.comp (inr f g)) :
    k₁ = k₂ :=
  MulActionHom.ext fun z ↦ z.inductionOn
    (fun a ↦ MulActionHom.congr_fun h₁ a) (fun b ↦ MulActionHom.congr_fun h₂ b)
/-- Universal pushout cocone map `Amalgam f g →[S] X` induced by `φ : A →[S] X` and `ψ : B →[S] X`
with `φ.comp f = ψ.comp g`. -/
def desc {f : U →[S] A} {g : U →[S] B} (φ : A →[S] X) (ψ : B →[S] X)
    (h : φ.comp f = ψ.comp g) : Amalgam f g →[S] X :=
  (amalgamCon f g).lift (MulActionHom.sumElim φ ψ) <|
    SMulCon.smulConGen_le.mpr fun _ _ ⟨u, hx, hy⟩ ↦ by subst hx hy; exact MulActionHom.congr_fun h u
/-- Definitional unfolding of `MulAction.Amalgam.desc`. -/
theorem desc_def {f : U →[S] A} {g : U →[S] B} (φ : A →[S] X) (ψ : B →[S] X)
    (h : φ.comp f = ψ.comp g) :
    desc φ ψ h = (amalgamCon f g).lift (MulActionHom.sumElim φ ψ)
      (SMulCon.smulConGen_le.mpr fun _ _ ⟨u, hx, hy⟩ ↦ by
        subst hx hy; exact MulActionHom.congr_fun h u) := rfl
/-- Evaluating `Amalgam.desc φ ψ h` on `inl f g a` yields `φ a`. -/
@[simp, grind =] theorem desc_inl {f : U →[S] A} {g : U →[S] B} (φ : A →[S] X) (ψ : B →[S] X)
    (h : φ.comp f = ψ.comp g) (a : A) : desc φ ψ h (inl f g a) = φ a := rfl
/-- Evaluating `Amalgam.desc φ ψ h` on `inr f g b` yields `ψ b`. -/
@[simp, grind =] theorem desc_inr {f : U →[S] A} {g : U →[S] B} (φ : A →[S] X) (ψ : B →[S] X)
    (h : φ.comp f = ψ.comp g) (b : B) : desc φ ψ h (inr f g b) = ψ b := rfl
/-- Composing `Amalgam.desc φ ψ h` with `inl f g` recovers `φ`. -/
@[simp, grind =] theorem desc_comp_inl {f : U →[S] A} {g : U →[S] B} (φ : A →[S] X) (ψ : B →[S] X)
    (h : φ.comp f = ψ.comp g) : (desc φ ψ h).comp (inl f g) = φ := MulActionHom.ext fun _ ↦ rfl
/-- Composing `Amalgam.desc φ ψ h` with `inr f g` recovers `ψ`. -/
@[simp, grind =] theorem desc_comp_inr {f : U →[S] A} {g : U →[S] B} (φ : A →[S] X) (ψ : B →[S] X)
    (h : φ.comp f = ψ.comp g) : (desc φ ψ h).comp (inr f g) = ψ := MulActionHom.ext fun _ ↦ rfl
/-- Universal pushout equivalence between compatible pairs `(φ, ψ)` with `φ.comp f = ψ.comp g` and
equivariant maps `Amalgam f g →[S] X`. -/
def descEquiv (f : U →[S] A) (g : U →[S] B) :
    {p : (A →[S] X) × (B →[S] X) // p.1.comp f = p.2.comp g} ≃ (Amalgam f g →[S] X) where
  toFun p := desc p.val.1 p.val.2 p.property
  invFun k := ⟨(k.comp (inl f g), k.comp (inr f g)),
    MulActionHom.ext fun u ↦ congrArg k (inl_apply_eq_inr_apply f g u)⟩
  left_inv p := Subtype.ext (Prod.ext (desc_comp_inl p.val.1 p.val.2 p.property)
    (desc_comp_inr p.val.1 p.val.2 p.property))
  right_inv _ := hom_ext rfl rfl
/-- Applying `Amalgam.descEquiv` evaluates `Amalgam.desc`. -/
@[simp, grind =] theorem descEquiv_apply (f : U →[S] A) (g : U →[S] B)
    (p : {p : (A →[S] X) × (B →[S] X) // p.1.comp f = p.2.comp g}) :
    (descEquiv f g p : Amalgam f g →[S] X) = desc p.val.1 p.val.2 p.property := rfl
/-- Applying `(Amalgam.descEquiv f g).symm` restricts along `(inl f g, inr f g)`. -/
@[simp, grind =]
theorem coe_descEquiv_symm_apply (f : U →[S] A) (g : U →[S] B) (k : Amalgam f g →[S] X) :
    ((descEquiv f g).symm k : (A →[S] X) × (B →[S] X)) = (k.comp (inl f g), k.comp (inr f g)) :=
  rfl

end Universal

section InjectivityTransfer

variable [SMul S U] [SMul S A] [SMul S B]

private def rightExactRel (f : U →[S] A) (g : U →[S] B) : (A ⊕ B) → (A ⊕ B) → Prop
  | .inl a₁, .inl a₂ => a₁ = a₂
  | .inr b₁, .inr b₂ => b₁ = b₂ ∨ ∃ u₁ u₂ : U, f u₁ = f u₂ ∧ g u₁ = b₁ ∧ g u₂ = b₂
  | .inl a, .inr b => ∃ u : U, f u = a ∧ g u = b
  | .inr b, .inl a => ∃ u : U, f u = a ∧ g u = b
private def rightExactCon (f : U →[S] A) {g : U →[S] B}
    (hg : Function.Injective g) : SMulCon S (A ⊕ B) where
  r := rightExactRel f g
  iseqv :=
    ⟨fun | .inl _ => rfl | .inr _ => Or.inl rfl,
     fun {x y} h ↦ match x, y with
       | .inl _, .inl _ => h.symm
       | .inr _, .inr _ =>
         h.elim (Or.inl ∘ Eq.symm) fun ⟨u₁, u₂, hf, hb₁, hb₂⟩ ↦ Or.inr ⟨u₂, u₁, hf.symm, hb₂, hb₁⟩
       | .inl _, .inr _ | .inr _, .inl _ => h,
     fun {x y z} h₁ h₂ ↦ match x, y, z with
       | .inl _, .inl _, .inl _ => h₁.trans h₂
       | .inl _, .inl _, .inr _ => h₁ ▸ h₂
       | .inl _, .inr _, .inl _ =>
         let ⟨_, ha₁, hb₁⟩ := h₁; let ⟨_, ha₂, hb₂⟩ := h₂
         ha₁.symm.trans ((congrArg f (hg (hb₁.trans hb₂.symm))).trans ha₂)
       | .inl _, .inr _, .inr _ =>
         let ⟨u, ha, hb⟩ := h₁
         h₂.elim (fun hyz ↦ ⟨u, ha, hb.trans hyz⟩) fun ⟨_, u₂, hfu, hbu, hb₂⟩ ↦
           ⟨u₂, hfu.symm.trans ((congrArg f (hg (hbu.trans hb.symm))).trans ha), hb₂⟩
       | .inr _, .inl _, .inl _ => h₂ ▸ h₁
       | .inr _, .inl _, .inr _ =>
         let ⟨u₁, ha₁, hb₁⟩ := h₁; let ⟨u₂, ha₂, hb₂⟩ := h₂
         Or.inr ⟨u₁, u₂, ha₁.trans ha₂.symm, hb₁, hb₂⟩
       | .inr _, .inr _, .inl _ =>
         let ⟨u, ha, hb⟩ := h₂
         h₁.elim (fun hxy ↦ ⟨u, ha, hb.trans hxy.symm⟩) fun ⟨u₁, _, hfu, hb₁, hbu⟩ ↦
           ⟨u₁, hfu.trans ((congrArg f (hg (hbu.trans hb.symm))).trans ha), hb₁⟩
       | .inr _, .inr _, .inr _ =>
         h₁.elim (· ▸ h₂) fun ⟨u₁, u₂, hf₁, hb₁, hb₂⟩ ↦
           h₂.elim (fun hyz ↦ Or.inr ⟨u₁, u₂, hf₁, hb₁, hb₂.trans hyz⟩) fun ⟨_, u₄, hf₂, hb₃, hb₄⟩ ↦
             Or.inr ⟨u₁, u₄, hf₁.trans ((congrArg f (hg (hb₂.trans hb₃.symm))).trans hf₂),
               hb₁, hb₄⟩⟩
  smul s {x y} h := match x, y with
    | .inl _, .inl _ => congrArg (s • ·) h
    | .inl _, .inr _ | .inr _, .inl _ =>
      let ⟨u, ha, hb⟩ := h; ⟨s • u, by rw [f.map_smul, ha], by rw [g.map_smul, hb]⟩
    | .inr _, .inr _ =>
      h.elim (Or.inl ∘ congrArg (s • ·)) fun ⟨u₁, u₂, hfu, hb₁, hb₂⟩ ↦
        Or.inr ⟨s • u₁, s • u₂, by rw [f.map_smul, f.map_smul, hfu],
          by rw [g.map_smul, hb₁], by rw [g.map_smul, hb₂]⟩
private theorem amalgamCon_le_rightExactCon (f : U →[S] A) {g : U →[S] B}
    (hg : Function.Injective g) : amalgamCon f g ≤ rightExactCon f hg :=
  SMulCon.smulConGen_le.mpr fun _ _ ⟨u, hx, hy⟩ ↦ by subst hx hy; exact ⟨u, rfl, rfl⟩
/-- **One-Sided Pushout Injectivity (Left Leg)**: if `g : U →[S] B` is injective (with no
injectivity assumption on `f`), then `Amalgam.inl f g : A →[S] Amalgam f g` is injective. -/
theorem inl_injective_of_right_injective {f : U →[S] A} {g : U →[S] B}
    (hg : Function.Injective g) : Function.Injective (inl f g) := fun _ _ h ↦
  amalgamCon_le_rightExactCon f hg ((amalgamCon f g).eq_iff.mp h)
/-- **One-Sided Pushout Injectivity (Right Leg)**: if `f : U →[S] A` is injective (with no
injectivity assumption on `g`), then `Amalgam.inr f g : B →[S] Amalgam f g` is injective. -/
theorem inr_injective_of_left_injective {f : U →[S] A} {g : U →[S] B}
    (hf : Function.Injective f) : Function.Injective (inr f g) := fun _ _ h ↦
  inl_injective_of_right_injective (f := g) hf
    (congrArg (desc (inr g f) (inl g f) (inl_comp_eq_inr_comp g f).symm) h)
private def exactRel (f : U →[S] A) (g : U →[S] B) : (A ⊕ B) → (A ⊕ B) → Prop
  | Sum.inl a₁, Sum.inl a₂ => a₁ = a₂
  | Sum.inr b₁, Sum.inr b₂ => b₁ = b₂
  | Sum.inl a, Sum.inr b => ∃ u : U, f u = a ∧ g u = b
  | Sum.inr b, Sum.inl a => ∃ u : U, f u = a ∧ g u = b
private def exactCon {f : U →[S] A} {g : U →[S] B}
    (hf : Function.Injective f) (hg : Function.Injective g) : SMulCon S (A ⊕ B) where
  r := exactRel f g
  iseqv :=
    ⟨fun x ↦ by cases x <;> rfl,
     fun {x y} h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h,
     fun {x y z} h₁ h₂ ↦ match x, y, z with
       | .inl _, .inl _, .inl _ => h₁.trans h₂
       | .inl _, .inl _, .inr _ => h₁ ▸ h₂
       | .inl _, .inr _, .inl _ =>
         let ⟨_, ha₁, hb₁⟩ := h₁; let ⟨_, ha₂, hb₂⟩ := h₂
         ha₁.symm.trans ((congrArg f (hg (hb₁.trans hb₂.symm))).trans ha₂)
       | .inl _, .inr _, .inr _ => h₂ ▸ h₁
       | .inr _, .inl _, .inl _ => h₂ ▸ h₁
       | .inr _, .inl _, .inr _ =>
         let ⟨_, ha₁, hb₁⟩ := h₁; let ⟨_, ha₂, hb₂⟩ := h₂
         hb₁.symm.trans ((congrArg g (hf (ha₁.trans ha₂.symm))).trans hb₂)
       | .inr _, .inr _, .inl _ => h₁ ▸ h₂
       | .inr _, .inr _, .inr _ => h₁.trans h₂⟩
  smul s {x y} h := match x, y with
    | .inl _, .inl _ => congrArg (s • ·) h
    | .inl _, .inr _ | .inr _, .inl _ =>
      let ⟨u, ha, hb⟩ := h; ⟨s • u, by rw [f.map_smul, ha], by rw [g.map_smul, hb]⟩
    | .inr _, .inr _ => congrArg (s • ·) h
private theorem amalgamCon_eq_exactCon {f : U →[S] A} {g : U →[S] B}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    amalgamCon f g = exactCon hf hg := by
  refine le_antisymm (SMulCon.smulConGen_le.mpr fun _ _ ⟨u, hx, hy⟩ ↦ ?_) fun x y h ↦ ?_
  · subst hx hy; exact ⟨u, rfl, rfl⟩
  · cases x <;> cases y
    · exact h ▸ (amalgamCon f g).refl _
    · rcases h with ⟨u, rfl, rfl⟩; exact SMulCon.rel_smulConGen_of ⟨u, rfl, rfl⟩
    · rcases h with ⟨u, rfl, rfl⟩
      exact (amalgamCon f g).symm (SMulCon.rel_smulConGen_of ⟨u, rfl, rfl⟩)
    · exact h ▸ (amalgamCon f g).refl _
/-- **Strong Amalgamation (Cross-Term Criterion)**: if `f` and `g` are both injective, then
`inl f g a = inr f g b` holds in `Amalgam f g` iff `∃ u : U, f u = a ∧ g u = b`. -/
theorem inl_eq_inr_iff {f : U →[S] A} {g : U →[S] B}
    (hf : Function.Injective f) (hg : Function.Injective g) {a : A} {b : B} :
    inl f g a = inr f g b ↔ ∃ u : U, f u = a ∧ g u = b := by
  change (amalgamCon f g).mk' (Sum.inl a) = (amalgamCon f g).mk' (Sum.inr b) ↔ _
  rw [(amalgamCon f g).eq_iff, amalgamCon_eq_exactCon hf hg]; rfl
/-- **Strong Amalgamation (Intersection Property)**: if `f` and `g` are both injective, the
intersection of the embedded copies of `A` and `B` inside `Amalgam f g` equals the embedded image
of `U`. -/
theorem range_inl_inter_range_inr {f : U →[S] A} {g : U →[S] B}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Set.range (inl f g) ∩ Set.range (inr f g) = Set.range ((inl f g).comp f) := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_range, MulActionHom.comp_apply]
  refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨⟨f u, hu⟩, ⟨g u, ?_⟩⟩⟩
  · obtain ⟨u, rfl, _⟩ := (inl_eq_inr_iff hf hg).mp (ha.trans hb.symm); exact ⟨u, ha⟩
  · rw [← inl_apply_eq_inr_apply, hu]

end InjectivityTransfer

end Amalgam

end BinaryAmalgam

section IndexedAmalgam

variable {S ι U X : Type*} {A : ι → Type*}

/-- Scalar congruence on `Σ i, A i` generated by identifying `⟨i, f i u⟩` with `⟨j, f j u⟩` for all
`i j : ι` and `u : U`. -/
def indexedAmalgamCon [SMul S U] [∀ i, SMul S (A i)] (f : ∀ i, U →[S] A i) :
    SMulCon S (Σ i, A i) :=
  SMulCon.smulConGen fun x y ↦ ∃ (i j : ι) (u : U), x = ⟨i, f i u⟩ ∧ y = ⟨j, f j u⟩
/-- Definitional unfolding of `MulAction.indexedAmalgamCon`. -/
theorem indexedAmalgamCon_def [SMul S U] [∀ i, SMul S (A i)] (f : ∀ i, U →[S] A i) :
    indexedAmalgamCon f =
      SMulCon.smulConGen fun x y ↦ ∃ (i j : ι) (u : U), x = ⟨i, f i u⟩ ∧ y = ⟨j, f j u⟩ := rfl
/-- The **indexed amalgamated coproduct** (wide pushout) of `A : ι → Type*` along
`f : ∀ i, U →[S] A i`. -/
def IndexedAmalgam [SMul S U] [∀ i, SMul S (A i)] (f : ∀ i, U →[S] A i) : Type _ :=
  (indexedAmalgamCon f).Quotient
/-- Definitional unfolding of `MulAction.IndexedAmalgam`. -/
theorem IndexedAmalgam.def_eq [SMul S U] [∀ i, SMul S (A i)] (f : ∀ i, U →[S] A i) :
    IndexedAmalgam f = (indexedAmalgamCon f).Quotient := rfl

namespace IndexedAmalgam

/-- Scalar multiplication on `IndexedAmalgam f`. -/
instance instSMul [SMul S U] [∀ i, SMul S (A i)] (f : ∀ i, U →[S] A i) :
    SMul S (IndexedAmalgam f) := inferInstanceAs (SMul S (indexedAmalgamCon f).Quotient)
/-- Monoid action on `IndexedAmalgam f`. -/
instance instMulAction [Monoid S] [MulAction S U] [∀ i, MulAction S (A i)]
    (f : ∀ i, U →[S] A i) : MulAction S (IndexedAmalgam f) :=
  inferInstanceAs (MulAction S (indexedAmalgamCon f).Quotient)

section Universal

variable [SMul S U] [∀ i, SMul S (A i)] [SMul S X]

/-- Canonical `i`-th leg `A i →[S] IndexedAmalgam f` of an indexed amalgam. -/
def mk (f : ∀ i, U →[S] A i) (i : ι) : A i →[S] IndexedAmalgam f :=
  (indexedAmalgamCon f).mk'.comp (MulActionHom.sigmaMk S A i)
/-- Definitional unfolding of `MulAction.IndexedAmalgam.mk`. -/
theorem mk_def (f : ∀ i, U →[S] A i) (i : ι) :
    mk f i = (indexedAmalgamCon f).mk'.comp (MulActionHom.sigmaMk S A i) := rfl
/-- Pointwise gluing identity: `mk f i (f i u) = mk f j (f j u)` for all `i j : ι`, `u : U`. -/
theorem mk_apply_eq (f : ∀ i, U →[S] A i) (i j : ι) (u : U) :
    mk f i (f i u) = mk f j (f j u) :=
  (indexedAmalgamCon f).eq_iff.mpr (SMulCon.rel_smulConGen_of ⟨i, j, u, rfl, rfl⟩)
/-- Wide pushout commutativity: `(mk f i).comp (f i) = (mk f j).comp (f j)`. -/
theorem mk_comp_eq (f : ∀ i, U →[S] A i) (i j : ι) :
    (mk f i).comp (f i) = (mk f j).comp (f j) :=
  MulActionHom.ext (mk_apply_eq f i j)
/-- Induction principle for `IndexedAmalgam f` along the family of legs `mk f i`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {f : ∀ i, U →[S] A i} {motive : IndexedAmalgam f → Prop}
    (z : IndexedAmalgam f) (h : ∀ (i : ι) (a : A i), motive (mk f i a)) : motive z :=
  SMulCon.Quotient.inductionOn z fun ⟨i, a⟩ ↦ h i a
/-- Morphisms out of `IndexedAmalgam f` are uniquely determined by their compositions with all legs
`mk f i`. -/
theorem hom_ext {f : ∀ i, U →[S] A i} {k₁ k₂ : IndexedAmalgam f →[S] X}
    (h : ∀ i : ι, k₁.comp (mk f i) = k₂.comp (mk f i)) : k₁ = k₂ :=
  MulActionHom.ext fun z ↦ z.inductionOn fun i a ↦ MulActionHom.congr_fun (h i) a
/-- Universal wide pushout descent `IndexedAmalgam f →[S] X` from a compatible cocone
`g : ∀ i, A i →[S] X`. -/
def desc {f : ∀ i, U →[S] A i} (g : ∀ i, A i →[S] X)
    (hg : ∀ i j : ι, (g i).comp (f i) = (g j).comp (f j)) : IndexedAmalgam f →[S] X :=
  (indexedAmalgamCon f).lift (MulActionHom.sigmaDesc g) <|
    SMulCon.smulConGen_le.mpr fun _ _ ⟨i, j, u, hx, hy⟩ ↦ by
      subst hx hy; exact MulActionHom.congr_fun (hg i j) u
/-- Definitional unfolding of `MulAction.IndexedAmalgam.desc`. -/
theorem desc_def {f : ∀ i, U →[S] A i} (g : ∀ i, A i →[S] X)
    (hg : ∀ i j : ι, (g i).comp (f i) = (g j).comp (f j)) :
    desc g hg = (indexedAmalgamCon f).lift (MulActionHom.sigmaDesc g)
      (SMulCon.smulConGen_le.mpr fun _ _ ⟨i, j, u, hx, hy⟩ ↦ by
        subst hx hy; exact MulActionHom.congr_fun (hg i j) u) := rfl
/-- Evaluating `IndexedAmalgam.desc g hg` on `mk f i a` yields `g i a`. -/
@[simp, grind =] theorem desc_mk {f : ∀ i, U →[S] A i} (g : ∀ i, A i →[S] X)
    (hg : ∀ i j : ι, (g i).comp (f i) = (g j).comp (f j)) (i : ι) (a : A i) :
    desc g hg (mk f i a) = g i a := rfl
/-- Composing `IndexedAmalgam.desc g hg` with `mk f i` recovers `g i`. -/
@[simp, grind =] theorem desc_comp_mk {f : ∀ i, U →[S] A i} (g : ∀ i, A i →[S] X)
    (hg : ∀ i j : ι, (g i).comp (f i) = (g j).comp (f j)) (i : ι) :
    (desc g hg).comp (mk f i) = g i := MulActionHom.ext fun _ ↦ rfl
/-- Universal equivalence between compatible cocones `g : ∀ i, A i →[S] X` and equivariant maps
`IndexedAmalgam f →[S] X`. -/
def descEquiv (f : ∀ i, U →[S] A i) :
    {g : ∀ i, A i →[S] X // ∀ i j : ι, (g i).comp (f i) = (g j).comp (f j)} ≃
      (IndexedAmalgam f →[S] X) where
  toFun g := desc g.val g.property
  invFun k := ⟨fun i ↦ k.comp (mk f i),
    fun i j ↦ MulActionHom.ext fun u ↦ congrArg k (mk_apply_eq f i j u)⟩
  left_inv g := Subtype.ext (funext fun i ↦ desc_comp_mk g.val g.property i)
  right_inv _ := hom_ext fun _ ↦ rfl
/-- Applying `IndexedAmalgam.descEquiv` evaluates `IndexedAmalgam.desc`. -/
@[simp, grind =] theorem descEquiv_apply (f : ∀ i, U →[S] A i)
    (g : {g : ∀ i, A i →[S] X // ∀ i j : ι, (g i).comp (f i) = (g j).comp (f j)}) :
    (descEquiv f g : IndexedAmalgam f →[S] X) = desc g.val g.property := rfl
/-- Applying `(IndexedAmalgam.descEquiv f).symm` restricts along each leg `mk f i`. -/
@[simp, grind =]
theorem coe_descEquiv_symm_apply (f : ∀ i, U →[S] A i) (k : IndexedAmalgam f →[S] X) (i : ι) :
    ((descEquiv f).symm k : ∀ j, A j →[S] X) i = k.comp (mk f i) := rfl

end Universal

section InjectivityTransfer

variable [SMul S U] [∀ i, SMul S (A i)]

private def exactIndexedRel (f : ∀ i, U →[S] A i) : (Σ i, A i) → (Σ i, A i) → Prop
  | ⟨i, a⟩, ⟨j, b⟩ => (i = j ∧ HEq a b) ∨ ∃ u : U, f i u = a ∧ f j u = b
private def exactIndexedCon {f : ∀ i, U →[S] A i}
    (hf : ∀ i : ι, Function.Injective (f i)) : SMulCon S (Σ i, A i) where
  r := exactIndexedRel f
  iseqv :=
    ⟨fun ⟨_, _⟩ ↦ Or.inl ⟨rfl, HEq.rfl⟩,
     fun {x y} h ↦ match x, y with
       | ⟨_, _⟩, ⟨_, _⟩ =>
         h.elim (fun ⟨hi, ha⟩ ↦ Or.inl ⟨hi.symm, ha.symm⟩) fun ⟨u, hx, hy⟩ ↦ Or.inr ⟨u, hy, hx⟩,
     fun {x y z} h₁ h₂ ↦ match x, y, z with
       | ⟨_, _⟩, ⟨j, _⟩, ⟨_, _⟩ => by
         rcases h₁ with ⟨hxy₁, hxy₂⟩ | ⟨u₁, hxu₁, hyu₁⟩
         · cases hxy₁; cases hxy₂; exact h₂
         · rcases h₂ with ⟨hyz₁, hyz₂⟩ | ⟨u₂, hyu₂, hzu₂⟩
           · cases hyz₁; cases hyz₂; exact Or.inr ⟨u₁, hxu₁, hyu₁⟩
           · have hu : u₁ = u₂ := hf j (hyu₁.trans hyu₂.symm)
             subst hu; exact Or.inr ⟨u₁, hxu₁, hzu₂⟩⟩
  smul s {x y} h := match x, y with
    | ⟨i, a⟩, ⟨j, b⟩ => by
      rcases h with ⟨hij, hab⟩ | ⟨u, ha, hb⟩
      · cases hij; cases hab; exact Or.inl ⟨rfl, HEq.rfl⟩
      · change exactIndexedRel f ⟨i, s • a⟩ ⟨j, s • b⟩
        exact Or.inr ⟨s • u, by rw [(f i).map_smul, ha], by rw [(f j).map_smul, hb]⟩
private theorem indexedAmalgamCon_eq_exactIndexedCon {f : ∀ i, U →[S] A i}
    (hf : ∀ i : ι, Function.Injective (f i)) :
    indexedAmalgamCon f = exactIndexedCon hf := by
  refine le_antisymm
    (SMulCon.smulConGen_le.mpr fun _ _ ⟨i, j, u, hx, hy⟩ ↦ ?_)
    fun ⟨i, a⟩ ⟨j, b⟩ h ↦ ?_
  · subst hx hy; exact Or.inr ⟨u, rfl, rfl⟩
  · rcases h with ⟨hij, hab⟩ | ⟨u, ha, hb⟩
    · cases hij; cases hab; exact (indexedAmalgamCon f).refl _
    · subst ha hb; exact SMulCon.rel_smulConGen_of ⟨i, j, u, rfl, rfl⟩
/-- **Wide Strong Amalgamation (Equality Criterion)**: if every `f i : U →[S] A i` is injective,
then `mk f i a = mk f j b` holds in `IndexedAmalgam f` iff `(i = j ∧ HEq a b)` or
`∃ u : U, f i u = a ∧ f j u = b`. -/
theorem mk_eq_iff {f : ∀ i, U →[S] A i} (hf : ∀ i : ι, Function.Injective (f i))
    {i j : ι} {a : A i} {b : A j} :
    mk f i a = mk f j b ↔ (i = j ∧ HEq a b) ∨ ∃ u : U, f i u = a ∧ f j u = b := by
  change (indexedAmalgamCon f).mk' ⟨i, a⟩ = (indexedAmalgamCon f).mk' ⟨j, b⟩ ↔ _
  rw [(indexedAmalgamCon f).eq_iff, indexedAmalgamCon_eq_exactIndexedCon hf]; rfl
/-- **Wide Strong Amalgamation (Distinct-Index Criterion)**: for `i ≠ j`, if all `f k` are
injective, `mk f i a = mk f j b` holds iff `∃ u : U, f i u = a ∧ f j u = b`. -/
theorem mk_eq_iff_of_ne {f : ∀ i, U →[S] A i} (hf : ∀ i : ι, Function.Injective (f i))
    {i j : ι} (hij : i ≠ j) {a : A i} {b : A j} :
    mk f i a = mk f j b ↔ ∃ u : U, f i u = a ∧ f j u = b := by
  rw [mk_eq_iff hf]
  exact ⟨fun h ↦ h.elim (fun ⟨heq, _⟩ ↦ (hij heq).elim) id, Or.inr⟩
/-- **Wide Strong Amalgamation (Leg Injectivity)**: if every `f i : U →[S] A i` is injective, then
every canonical leg `mk f i : A i →[S] IndexedAmalgam f` is injective. -/
theorem mk_injective {f : ∀ i, U →[S] A i} (hf : ∀ i : ι, Function.Injective (f i)) (i : ι) :
    Function.Injective (mk f i) := by
  intro a₁ a₂ h
  rcases (mk_eq_iff hf).mp h with ⟨_, hheq⟩ | ⟨_, rfl, rfl⟩
  · exact eq_of_heq hheq
  · rfl

end InjectivityTransfer

end IndexedAmalgam

end IndexedAmalgam

end MulAction

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on the `[Nontrivial]` `Equiv.Perm Bool`-act `Bool ⊕ Unit`: the Rees
congruence of the embedded `Bool` orbit forms a strict chain `⊥ < p.reesCon < ⊤` with Rees quotient
cardinality `2` (`2 + 2 = 3 + 1`). -/
theorem SubMulAction.exists_nontrivial_reesCon_perm_bool :
    ∃ p : SubMulAction (Equiv.Perm Bool) (Bool ⊕ Unit),
      (p : Set (Bool ⊕ Unit)).Nonempty ∧ ⊥ < p.reesCon ∧ p.reesCon < ⊤ ∧
        Nat.card p.reesCon.Quotient = 2 := by
  let p : SubMulAction (Equiv.Perm Bool) (Bool ⊕ Unit) :=
    SubMulAction.range (MulActionHom.inl (Equiv.Perm Bool) Bool Unit)
  have hpt : Sum.inl true ∈ p := ⟨true, rfl⟩
  have hpf : Sum.inl false ∈ p := ⟨false, rfl⟩
  have hpu : Sum.inr () ∉ p := by rintro ⟨b, hb⟩; cases hb
  have hp_ne : (p : Set (Bool ⊕ Unit)).Nonempty := ⟨Sum.inl true, hpt⟩
  refine ⟨p, hp_ne, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have htf : (⊥ : SMulCon (Equiv.Perm Bool) (Bool ⊕ Unit)) (Sum.inl true) (Sum.inl false) := by
      rw [h]; exact Or.inr ⟨hpt, hpf⟩
    cases (SMulCon.bot_rel (Sum.inl true) (Sum.inl false)).mp htf
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have htu : p.reesCon (Sum.inr ()) (Sum.inl true) := by rw [h]; trivial
    rcases (p.reesCon_rel _ _).mp htu with heq | ⟨hu, _⟩
    · cases heq
    · exact hpu hu
  · have hsum := SubMulAction.natCard_reesCon_quotient_add_natCard hp_ne
    have hbool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    have hcardM : Nat.card (Bool ⊕ Unit) = 3 := by
      rw [Nat.card_sum, hbool, Nat.card_unique (α := Unit)]
    have hp_equiv : p ≃ Bool :=
      { toFun := fun x ↦ match x.val with | Sum.inl b => b | Sum.inr () => false
        invFun := fun b ↦ ⟨Sum.inl b, b, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with ⟨b, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
    have hcardp : Nat.card p = 2 := by rw [Nat.card_congr hp_equiv, hbool]
    omega
/-- Non-vacuity witness for `SMulCon`: there exists `c : SMulCon (Equiv.Perm Bool) (Bool ⊕ Unit)`
strictly between `⊥` and `⊤`. -/
theorem SMulCon.exists_strict_chain_perm_bool :
    ∃ c : SMulCon (Equiv.Perm Bool) (Bool ⊕ Unit), ⊥ < c ∧ c < ⊤ :=
  let ⟨p, _, hbot, htop, _⟩ := SubMulAction.exists_nontrivial_reesCon_perm_bool
  ⟨p.reesCon, hbot, htop⟩
/-- Non-vacuity witness for `MulAction.Amalgam` on `[Nontrivial]` `Equiv.Perm Bool`-acts:
amalgamating `Bool ⊕ Unit` and `Unit ⊕ Bool` along the faithful `Bool` orbit yields injective legs
identifying the `Bool` summands while keeping the two `Unit` fixed points distinct. -/
theorem MulAction.Amalgam.exists_nontrivial_injective_amalgam :
    ∃ (f : Bool →[Equiv.Perm Bool] Bool ⊕ Unit) (g : Bool →[Equiv.Perm Bool] Unit ⊕ Bool),
      Function.Injective (MulAction.Amalgam.inl f g) ∧
      Function.Injective (MulAction.Amalgam.inr f g) ∧
      MulAction.Amalgam.inl f g (Sum.inl true) = MulAction.Amalgam.inr f g (Sum.inr true) ∧
      MulAction.Amalgam.inl f g (Sum.inr ()) ≠ MulAction.Amalgam.inr f g (Sum.inl ()) := by
  let f : Bool →[Equiv.Perm Bool] Bool ⊕ Unit := MulActionHom.inl (Equiv.Perm Bool) Bool Unit
  let g : Bool →[Equiv.Perm Bool] Unit ⊕ Bool := MulActionHom.inr (Equiv.Perm Bool) Unit Bool
  have hf : Function.Injective f := Sum.inl_injective
  have hg : Function.Injective g := Sum.inr_injective
  refine ⟨f, g, MulAction.Amalgam.inl_injective_of_right_injective hg,
    MulAction.Amalgam.inr_injective_of_left_injective hf,
    MulAction.Amalgam.inl_apply_eq_inr_apply f g true, fun h ↦ ?_⟩
  obtain ⟨u, hu, _⟩ := (MulAction.Amalgam.inl_eq_inr_iff hf hg).mp h
  cases hu
/-- Hypothesis-sharpness counterexample for `MulAction.Amalgam.inl_injective_of_right_injective`:
when `f` is injective (`MulActionHom.id`) while `g : Bool ⊕ Bool →[Equiv.Perm Bool] Unit` is not
injective, the pushout leg `MulAction.Amalgam.inl f g` fails to be injective. -/
theorem MulAction.Amalgam.exists_not_injective_inl_of_not_injective_right :
    ∃ (f : Bool ⊕ Bool →[Equiv.Perm Bool] Bool ⊕ Bool)
      (g : Bool ⊕ Bool →[Equiv.Perm Bool] Unit),
      Function.Injective f ∧ ¬ Function.Injective (MulAction.Amalgam.inl f g) := by
  let f : Bool ⊕ Bool →[Equiv.Perm Bool] Bool ⊕ Bool := MulActionHom.id (Equiv.Perm Bool)
  let g : Bool ⊕ Bool →[Equiv.Perm Bool] Unit := ⟨fun _ ↦ (), fun _ _ ↦ rfl⟩
  refine ⟨f, g, Function.injective_id, fun hinj ↦ ?_⟩
  have h1 : MulAction.Amalgam.inl f g (Sum.inl true) = MulAction.Amalgam.inr f g () :=
    MulAction.Amalgam.inl_apply_eq_inr_apply f g (Sum.inl true)
  have h2 : MulAction.Amalgam.inl f g (Sum.inr true) = MulAction.Amalgam.inr f g () :=
    MulAction.Amalgam.inl_apply_eq_inr_apply f g (Sum.inr true)
  cases hinj (h1.trans h2.symm)

end Witnesses
