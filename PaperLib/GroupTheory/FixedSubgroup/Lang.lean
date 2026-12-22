module

public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.GroupTheory.FixedSubgroup

/-!
# The Lang Map, Twisted Conjugacy, and Pointed First Nonabelian Cohomology

For a group endomorphism `F : G →* G`, Mathlib defines the Lang (or `F`-commutator) map
`MonoidHom.commutatorMap F : G → G` by `g ↦ g / F g`, and `TauCeti.GroupTheory.FixedSubgroup.Lang`
proves the commutative iterate-telescoping surjectivity and invariant-subgroup lifting lemmas.
This module develops the general nonabelian cocycle, coset-fiber, twisted-conjugation, Steinberg
inner-twist, and pointed first cohomology (`H¹(F, G)`) theory of `MonoidHom.commutatorMap F` over
arbitrary groups:

1. **Cocycle identities, commutative Lang homomorphism, and left-coset fibers**: identity and
   multiplicative cocycle rules for `MonoidHom.commutatorMap F`, unit-fiber identification with
   `TauCeti.fixedSubgroup F`, the bundled endomorphism `MonoidHom.commLangHom F : T →* T` on
   commutative groups, left-coset fiber characterization `commutatorMap F x = commutatorMap F y ↔
   x⁻¹ * y ∈ fixedSubgroup F`, sharp injectivity (and finite-group bijectivity) characterizations
   via `fixedSubgroup F = ⊥` and `MonoidHom.FixedPointFree F`, the injective descent
   `MonoidHom.langQuotientLift F :
   G ⧸ fixedSubgroup F → G`, canonical bijections with `Set.range (commutatorMap F)` and (when
   surjective) `G`, and the finite-group cardinality formula
   `Nat.card G = Nat.card ↥(fixedSubgroup F) * Nat.card ↥(Set.range (commutatorMap F))`.
2. **Twisted conjugation, stabilizers, and Steinberg inner-twist isomorphism**: the twisted
   conjugation action `MonoidHom.twistedConj F g x = g * x * (F g)⁻¹`, equivariance along
   intertwining homomorphisms, identification of the twisted stabilizer of `a : G` with
   `TauCeti.fixedSubgroup ((MulAut.conj a).toMonoidHom.comp F)`, and Steinberg's inner-conjugation
   isomorphism `MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv F c` between
   `fixedSubgroup (((MulAut.conj (commutatorMap F c)).toMonoidHom).comp F)` and `fixedSubgroup F`.
3. **Twisted conjugacy classes (`H¹(F, G)`)**: the equivalence relation `MonoidHom.IsTwistedConj F`,
   setoid `MonoidHom.twistedConjSetoid F`, pointed quotient `MonoidHom.TwistedConjClasses F` with
   basepoint `1`, functorial pushforward `MonoidHom.TwistedConjClasses.map`, vanishing criterion
   `Subsingleton (TwistedConjClasses F) ↔ Function.Surjective (commutatorMap F)`, and nontrivial
   group witnesses for both vanishing and non-vanishing `TwistedConjClasses`.

## Main declarations

- `MonoidHom.commutatorMap_one`, `MonoidHom.commutatorMap_mul`,
  `MonoidHom.commutatorMap_eq_one_iff`, `MonoidHom.commutatorMap_eq_iff`
- `MonoidHom.commLangHom`, `MonoidHom.ker_commLangHom`, `MonoidHom.coe_range_commLangHom`
- `MonoidHom.injective_commutatorMap_iff`, `MonoidHom.injective_commutatorMap_iff_fixedPointFree`,
  `MonoidHom.bijective_commutatorMap_iff`, `MonoidHom.bijective_commutatorMap_iff_fixedPointFree`
- `MonoidHom.langQuotientLift`, `MonoidHom.injective_langQuotientLift`,
  `MonoidHom.range_langQuotientLift`, `MonoidHom.quotientFixedSubgroupEquivRangeCommutatorMap`,
  `MonoidHom.quotientFixedSubgroupEquivOfSurjectiveCommutatorMap`,
  `MonoidHom.natCard_eq_natCard_fixedSubgroup_mul_range_commutatorMap`
- `MonoidHom.twistedConj`, `MonoidHom.map_twistedConj`, `MonoidHom.twistedConj_eq_self_iff`,
  `MonoidHom.conj_inv_comp_conj_commutatorMap_comp`,
  `MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv`
- `MonoidHom.IsTwistedConj`, `MonoidHom.twistedConjSetoid`, `MonoidHom.TwistedConjClasses`,
  `MonoidHom.TwistedConjClasses.mk`, `MonoidHom.TwistedConjClasses.map`,
  `MonoidHom.TwistedConjClasses.subsingleton_iff_surjective_commutatorMap`
- `MonoidHom.TwistedConjClasses.subsingleton_multiplicative_zmod_three_witness`,
  `MonoidHom.TwistedConjClasses.nontrivial_multiplicative_int_id_witness`

## References

* Alex Evetts, Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian
  groups*, arXiv:2410.18753 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MonoidHom

open TauCeti

section CocycleAndFibers

variable {G : Type*} [Group G]

/-- The Lang map `MonoidHom.commutatorMap F` of a group endomorphism `F : G →* G` maps `1` to
`1`. -/
@[simp↓, grind =]
theorem commutatorMap_one (F : G →* G) : commutatorMap F (1 : G) = 1 := by
  simp

/-- Multiplicative cocycle identity for the Lang map of `F : G →* G`:
`commutatorMap F (x * y) = x * commutatorMap F y * (F x)⁻¹`. -/
theorem commutatorMap_mul (F : G →* G) (x y : G) :
    commutatorMap F (x * y) = x * commutatorMap F y * (F x)⁻¹ := by
  simp only [commutatorMap_apply, map_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc]

/-- An element `x : G` lies in the unit fiber of `MonoidHom.commutatorMap F` if and only if `x`
belongs to `TauCeti.fixedSubgroup F`. -/
@[simp↓, grind =]
theorem commutatorMap_eq_one_iff (F : G →* G) {x : G} :
    commutatorMap F x = 1 ↔ x ∈ fixedSubgroup F := by
  rw [commutatorMap_apply, div_eq_one, mem_fixedSubgroup, eq_comm]

/-- Two group elements `x, y : G` have the same image under `MonoidHom.commutatorMap F` if and
only if `x⁻¹ * y ∈ TauCeti.fixedSubgroup F`, i.e., `x` and `y` lie in the same left coset of
`fixedSubgroup F`. -/
theorem commutatorMap_eq_iff (F : G →* G) {x y : G} :
    commutatorMap F x = commutatorMap F y ↔ x⁻¹ * y ∈ fixedSubgroup F := by
  calc commutatorMap F x = commutatorMap F y
      ↔ x * (F x)⁻¹ = y * (F y)⁻¹ := by simp only [commutatorMap_apply, div_eq_mul_inv]
    _ ↔ (F x)⁻¹ = x⁻¹ * (y * (F y)⁻¹) := eq_inv_mul_iff_mul_eq.symm
    _ ↔ (F x)⁻¹ * F y = x⁻¹ * y := by rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
    _ ↔ x⁻¹ * y ∈ fixedSubgroup F := by rw [← map_inv, ← map_mul, mem_fixedSubgroup]

/-- For a group endomorphism `F : G →* G`, the Lang map `MonoidHom.commutatorMap F` is injective
if and only if `TauCeti.fixedSubgroup F = ⊥`. -/
theorem injective_commutatorMap_iff (F : G →* G) :
    Function.Injective (commutatorMap F) ↔ fixedSubgroup F = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  refine ⟨fun hinj x hx ↦ hinj ((commutatorMap_eq_one_iff F).mpr hx |>.trans
    (commutatorMap_one F).symm), fun hbot x y hxy ↦ ?_⟩
  exact inv_mul_eq_one.mp (hbot (x⁻¹ * y) ((commutatorMap_eq_iff F).mp hxy))

/-- For a group endomorphism `F : G →* G`, the Lang map `MonoidHom.commutatorMap F` is injective
if and only if `F` is fixed-point-free (`MonoidHom.FixedPointFree F`). -/
theorem injective_commutatorMap_iff_fixedPointFree (F : G →* G) :
    Function.Injective (commutatorMap F) ↔ FixedPointFree F := by
  rw [injective_commutatorMap_iff, Subgroup.eq_bot_iff_forall]
  rfl

/-- For an endomorphism `F : G →* G` of a finite group `G`, the Lang map
`MonoidHom.commutatorMap F` is bijective if and only if `TauCeti.fixedSubgroup F = ⊥`. -/
theorem bijective_commutatorMap_iff [Finite G] (F : G →* G) :
    Function.Bijective (commutatorMap F) ↔ fixedSubgroup F = ⊥ :=
  ⟨fun h ↦ (injective_commutatorMap_iff F).mp h.1, fun h ↦ by
    have hinj := (injective_commutatorMap_iff F).mpr h
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩⟩

/-- For an endomorphism `F : G →* G` of a finite group `G`, the Lang map
`MonoidHom.commutatorMap F` is bijective if and only if `F` is fixed-point-free
(`MonoidHom.FixedPointFree F`). -/
theorem bijective_commutatorMap_iff_fixedPointFree [Finite G] (F : G →* G) :
    Function.Bijective (commutatorMap F) ↔ FixedPointFree F := by
  rw [bijective_commutatorMap_iff, Subgroup.eq_bot_iff_forall]
  rfl

/-- Descent of `MonoidHom.commutatorMap F` along the left-coset relation
`QuotientGroup.leftRel (fixedSubgroup F)` to a map `G ⧸ fixedSubgroup F → G`. -/
def langQuotientLift (F : G →* G) : G ⧸ fixedSubgroup F → G :=
  Quotient.lift (s := QuotientGroup.leftRel (fixedSubgroup F)) (commutatorMap F)
    fun _ _ h ↦ (commutatorMap_eq_iff F).mpr (QuotientGroup.leftRel_apply.mp h)

/-- Definitional unfolding of `MonoidHom.langQuotientLift`. -/
theorem langQuotientLift_def (F : G →* G) :
    langQuotientLift F =
      Quotient.lift (s := QuotientGroup.leftRel (fixedSubgroup F)) (commutatorMap F)
        fun _ _ h ↦ (commutatorMap_eq_iff F).mpr (QuotientGroup.leftRel_apply.mp h) :=
  rfl

/-- Evaluating `MonoidHom.langQuotientLift F` on the left coset `QuotientGroup.mk x` yields
`MonoidHom.commutatorMap F x`. -/
@[simp, grind =]
theorem langQuotientLift_mk (F : G →* G) (x : G) :
    langQuotientLift F (QuotientGroup.mk x) = commutatorMap F x :=
  rfl

/-- The descended Lang map `MonoidHom.langQuotientLift F : G ⧸ fixedSubgroup F → G` is
injective. -/
theorem injective_langQuotientLift (F : G →* G) :
    Function.Injective (langQuotientLift F) := by
  intro q₁ q₂ h
  induction q₁ using QuotientGroup.induction_on
  induction q₂ using QuotientGroup.induction_on
  exact QuotientGroup.eq.mpr ((commutatorMap_eq_iff F).mp h)

/-- The range of `MonoidHom.langQuotientLift F` coincides with `Set.range (commutatorMap F)`. -/
theorem range_langQuotientLift (F : G →* G) :
    Set.range (langQuotientLift F) = Set.range (commutatorMap F) :=
  (QuotientGroup.mk_surjective.range_comp (langQuotientLift F)).symm

/-- Canonical bijection `G ⧸ fixedSubgroup F ≃ ↥(Set.range (commutatorMap F))` induced by the
injective left-coset descent `MonoidHom.langQuotientLift F`. -/
noncomputable def quotientFixedSubgroupEquivRangeCommutatorMap (F : G →* G) :
    G ⧸ fixedSubgroup F ≃ ↥(Set.range (commutatorMap F)) :=
  (Equiv.ofInjective (langQuotientLift F) (injective_langQuotientLift F)).trans
    (Equiv.subtypeEquivProp (congrArg (fun s x ↦ x ∈ s) (range_langQuotientLift F)))

/-- Definitional unfolding of `MonoidHom.quotientFixedSubgroupEquivRangeCommutatorMap`. -/
theorem quotientFixedSubgroupEquivRangeCommutatorMap_def (F : G →* G) :
    quotientFixedSubgroupEquivRangeCommutatorMap F =
      (Equiv.ofInjective (langQuotientLift F) (injective_langQuotientLift F)).trans
        (Equiv.subtypeEquivProp (congrArg (fun s x ↦ x ∈ s) (range_langQuotientLift F))) :=
  rfl

/-- Underlying group value of `MonoidHom.quotientFixedSubgroupEquivRangeCommutatorMap F` on an
arbitrary left coset `q : G ⧸ fixedSubgroup F`. -/
theorem coe_quotientFixedSubgroupEquivRangeCommutatorMap_apply (F : G →* G)
    (q : G ⧸ fixedSubgroup F) :
    (quotientFixedSubgroupEquivRangeCommutatorMap F q : G) = langQuotientLift F q :=
  rfl

/-- Underlying group value of `MonoidHom.quotientFixedSubgroupEquivRangeCommutatorMap F` on a
coset representative `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem coe_quotientFixedSubgroupEquivRangeCommutatorMap_mk (F : G →* G) (x : G) :
    (quotientFixedSubgroupEquivRangeCommutatorMap F (QuotientGroup.mk x) : G) =
      commutatorMap F x :=
  rfl

/-- Canonical bijection `G ⧸ fixedSubgroup F ≃ G` induced by `MonoidHom.langQuotientLift F` when
`MonoidHom.commutatorMap F` is surjective. -/
noncomputable def quotientFixedSubgroupEquivOfSurjectiveCommutatorMap (F : G →* G)
    (hF : Function.Surjective (commutatorMap F)) : G ⧸ fixedSubgroup F ≃ G :=
  Equiv.ofBijective (langQuotientLift F)
    ⟨injective_langQuotientLift F, fun g ↦ let ⟨x, hx⟩ := hF g; ⟨QuotientGroup.mk x, hx⟩⟩

/-- Definitional unfolding of `MonoidHom.quotientFixedSubgroupEquivOfSurjectiveCommutatorMap`. -/
theorem quotientFixedSubgroupEquivOfSurjectiveCommutatorMap_def (F : G →* G)
    (hF : Function.Surjective (commutatorMap F)) :
    quotientFixedSubgroupEquivOfSurjectiveCommutatorMap F hF =
      Equiv.ofBijective (langQuotientLift F)
        ⟨injective_langQuotientLift F, fun g ↦ let ⟨x, hx⟩ := hF g; ⟨QuotientGroup.mk x, hx⟩⟩ :=
  rfl

/-- Evaluating `MonoidHom.quotientFixedSubgroupEquivOfSurjectiveCommutatorMap F hF` on
`QuotientGroup.mk x` yields `MonoidHom.commutatorMap F x`. -/
@[simp, grind =]
theorem quotientFixedSubgroupEquivOfSurjectiveCommutatorMap_mk (F : G →* G)
    (hF : Function.Surjective (commutatorMap F)) (x : G) :
    quotientFixedSubgroupEquivOfSurjectiveCommutatorMap F hF (QuotientGroup.mk x) =
      commutatorMap F x :=
  rfl

/-- For a finite group `G` and an endomorphism `F : G →* G`, the order of `G` factors as the
product of the order of `TauCeti.fixedSubgroup F` and the cardinality of the image of
`MonoidHom.commutatorMap F`. -/
theorem natCard_eq_natCard_fixedSubgroup_mul_range_commutatorMap [Finite G] (F : G →* G) :
    Nat.card G = Nat.card ↥(fixedSubgroup F) * Nat.card ↥(Set.range (commutatorMap F)) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite ↥(fixedSubgroup F)
  let _ := Fintype.ofFinite ↥(Set.range (commutatorMap F))
  simp only [Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact Fintype.card_congr
    (Subgroup.groupEquivQuotientProdSubgroup.trans
      ((Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (quotientFixedSubgroupEquivRangeCommutatorMap F))))

end CocycleAndFibers

section CommGroup

variable {T : Type*} [CommGroup T]

/-- On a commutative group `T`, the Lang map `t ↦ commutatorMap F t = t / F t` of an endomorphism
`F : T →* T` is itself a group endomorphism `T →* T`. -/
def commLangHom (F : T →* T) : T →* T :=
  MonoidHom.mk' (commutatorMap F) fun x y ↦ by
    rw [commutatorMap_mul, mul_right_comm, ← div_eq_mul_inv, ← commutatorMap_apply]

/-- Definitional characterization of `MonoidHom.commLangHom F` on elements `t : T`. -/
theorem commLangHom_def (F : T →* T) (t : T) :
    commLangHom F t = t / F t :=
  rfl

/-- Applying `MonoidHom.commLangHom F` evaluates `MonoidHom.commutatorMap F`. -/
@[simp, grind =]
theorem commLangHom_apply (F : T →* T) (t : T) :
    commLangHom F t = commutatorMap F t :=
  rfl

/-- The underlying function of `MonoidHom.commLangHom F` is `MonoidHom.commutatorMap F`. -/
theorem coe_commLangHom (F : T →* T) :
    ⇑(commLangHom F) = commutatorMap F :=
  rfl

/-- The kernel of `MonoidHom.commLangHom F` on a commutative group `T` is
`TauCeti.fixedSubgroup F`. -/
theorem ker_commLangHom (F : T →* T) :
    (commLangHom F).ker = fixedSubgroup F := by
  ext t
  rw [mem_ker, commLangHom_apply, commutatorMap_eq_one_iff]

/-- The underlying set of the subgroup range `(commLangHom F).range` is
`Set.range (commutatorMap F)`. -/
theorem coe_range_commLangHom (F : T →* T) :
    ((commLangHom F).range : Set T) = Set.range (commutatorMap F) := by
  rw [coe_range, coe_commLangHom]

end CommGroup

section TwistedConj

variable {G H : Type*} [Group G] [Group H]

/-- Twisted conjugation (`F`-conjugation) of `x : G` by `g : G` relative to a group endomorphism
`F : G →* G`, defined by `g * x * (F g)⁻¹`. -/
def twistedConj (F : G →* G) (g x : G) : G :=
  g * x * (F g)⁻¹

/-- Definitional unfolding of `MonoidHom.twistedConj`. -/
theorem twistedConj_def (F : G →* G) (g x : G) :
    twistedConj F g x = g * x * (F g)⁻¹ :=
  rfl

/-- Twisted conjugation by `1 : G` acts as the identity on `G`. -/
@[simp, grind =]
theorem twistedConj_one_left (F : G →* G) (x : G) :
    twistedConj F 1 x = x := by
  simp [twistedConj_def]

/-- Multiplicative action law for twisted conjugation:
`twistedConj F (g * h) x = twistedConj F g (twistedConj F h x)`. -/
theorem twistedConj_mul (F : G →* G) (g h x : G) :
    twistedConj F (g * h) x = twistedConj F g (twistedConj F h x) := by
  simp only [twistedConj_def, map_mul, mul_inv_rev, mul_assoc]

/-- Twisted conjugation by `g⁻¹` cancels twisted conjugation by `g`. -/
@[simp, grind =]
theorem twistedConj_inv_twistedConj (F : G →* G) (g x : G) :
    twistedConj F g⁻¹ (twistedConj F g x) = x := by
  rw [← twistedConj_mul, inv_mul_cancel, twistedConj_one_left]

/-- Twisted conjugation by `g` cancels twisted conjugation by `g⁻¹`. -/
@[simp, grind =]
theorem twistedConj_twistedConj_inv (F : G →* G) (g x : G) :
    twistedConj F g (twistedConj F g⁻¹ x) = x := by
  rw [← twistedConj_mul, mul_inv_cancel, twistedConj_one_left]

/-- Twisted conjugation of `1 : G` by `g : G` equals the Lang image `MonoidHom.commutatorMap F g`.
-/
@[simp, grind =]
theorem twistedConj_one_right (F : G →* G) (g : G) :
    twistedConj F g 1 = commutatorMap F g := by
  rw [twistedConj_def, mul_one, ← div_eq_mul_inv, ← commutatorMap_apply]

/-- Any group homomorphism `ψ : G →* H` intertwining `F : G →* G` with `F' : H →* H` preserves
twisted conjugation: `ψ (twistedConj F g x) = twistedConj F' (ψ g) (ψ x)`. -/
theorem map_twistedConj {F : G →* G} {F' : H →* H} (ψ : G →* H)
    (hψ : ψ.comp F = F'.comp ψ) (g x : G) :
    ψ (twistedConj F g x) = twistedConj F' (ψ g) (ψ x) := by
  have hFg : ψ (F g) = F' (ψ g) := DFunLike.congr_fun hψ g
  simp only [twistedConj_def, map_mul, map_inv, hFg]

/-- An element `g : G` fixes `a : G` under `F`-twisted conjugation if and only if `g` belongs to
the fixed subgroup of the inner-twisted endomorphism `(MulAut.conj a).toMonoidHom.comp F`. -/
theorem twistedConj_eq_self_iff (F : G →* G) {g a : G} :
    twistedConj F g a = a ↔ g ∈ fixedSubgroup ((MulAut.conj a).toMonoidHom.comp F) := by
  rw [twistedConj_def, mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, eq_comm]
  rfl

/-- Steinberg's inner-twist intertwining identity: for every `c : G`, inner conjugation by `c⁻¹`
intertwines `((MulAut.conj (commutatorMap F c)).toMonoidHom).comp F` with `F`. -/
theorem conj_inv_comp_conj_commutatorMap_comp (F : G →* G) (c : G) :
    (MulAut.conj c⁻¹).toMonoidHom.comp (((MulAut.conj (commutatorMap F c)).toMonoidHom).comp F) =
      F.comp (MulAut.conj c⁻¹).toMonoidHom := by
  ext x
  simp [commutatorMap_apply, MulAut.conj_apply, div_eq_mul_inv, mul_assoc]

/-- Steinberg's group isomorphism from the fixed subgroup of the inner twist
`((MulAut.conj (commutatorMap F c)).toMonoidHom).comp F` along the Lang image of `c : G` onto
`TauCeti.fixedSubgroup F`, given by inner conjugation `x ↦ c⁻¹ * x * c`. -/
def fixedSubgroupConjCommutatorMapMulEquiv (F : G →* G) (c : G) :
    ↥(fixedSubgroup (((MulAut.conj (commutatorMap F c)).toMonoidHom).comp F)) ≃*
      ↥(fixedSubgroup F) :=
  fixedSubgroupCongr (MulAut.conj c⁻¹) (conj_inv_comp_conj_commutatorMap_comp F c)

/-- Definitional unfolding of `MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv` in terms of
`TauCeti.fixedSubgroupCongr`. -/
theorem fixedSubgroupConjCommutatorMapMulEquiv_def (F : G →* G) (c : G) :
    fixedSubgroupConjCommutatorMapMulEquiv F c =
      fixedSubgroupCongr (MulAut.conj c⁻¹) (conj_inv_comp_conj_commutatorMap_comp F c) :=
  rfl

/-- Applying `MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv F c` conjugates the underlying
group element by `c⁻¹`, sending `x` to `c⁻¹ * x * c`. -/
@[simp↓, grind =]
theorem coe_fixedSubgroupConjCommutatorMapMulEquiv_apply (F : G →* G) (c : G)
    (x : ↥(fixedSubgroup (((MulAut.conj (commutatorMap F c)).toMonoidHom).comp F))) :
    (fixedSubgroupConjCommutatorMapMulEquiv F c x : G) = c⁻¹ * x * c :=
  (coe_fixedSubgroupCongr_apply (MulAut.conj c⁻¹) _ x).trans (by simp)

/-- Applying `(MonoidHom.fixedSubgroupConjCommutatorMapMulEquiv F c).symm` conjugates the
underlying fixed element by `c`, sending `y` to `c * y * c⁻¹`. -/
@[simp↓, grind =]
theorem coe_fixedSubgroupConjCommutatorMapMulEquiv_symm_apply (F : G →* G) (c : G)
    (y : ↥(fixedSubgroup F)) :
    ((fixedSubgroupConjCommutatorMapMulEquiv F c).symm y : G) = c * y * c⁻¹ :=
  (coe_fixedSubgroupCongr_symm_apply (MulAut.conj c⁻¹) _ y).trans (by simp)

end TwistedConj

section TwistedConjClasses

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Two elements `x, y : G` are `F`-twisted conjugate (`MonoidHom.IsTwistedConj F x y`) when
`twistedConj F g x = y` for some `g : G`. -/
def IsTwistedConj (F : G →* G) (x y : G) : Prop :=
  ∃ g : G, twistedConj F g x = y

/-- Unfolding characterization of `MonoidHom.IsTwistedConj F x y`. -/
@[grind =]
theorem isTwistedConj_iff (F : G →* G) {x y : G} :
    IsTwistedConj F x y ↔ ∃ g : G, twistedConj F g x = y :=
  Iff.rfl

/-- Reflexivity of `F`-twisted conjugacy. -/
@[refl, simp]
theorem IsTwistedConj.refl (F : G →* G) (x : G) :
    IsTwistedConj F x x :=
  ⟨1, twistedConj_one_left F x⟩

/-- Symmetry of `F`-twisted conjugacy. -/
@[symm]
theorem IsTwistedConj.symm {F : G →* G} {x y : G} (h : IsTwistedConj F x y) :
    IsTwistedConj F y x :=
  let ⟨g, hg⟩ := h
  ⟨g⁻¹, by rw [← hg, twistedConj_inv_twistedConj]⟩

/-- Transitivity of `F`-twisted conjugacy. -/
@[trans]
theorem IsTwistedConj.trans {F : G →* G} {x y z : G}
    (hxy : IsTwistedConj F x y) (hyz : IsTwistedConj F y z) :
    IsTwistedConj F x z :=
  let ⟨g, hg⟩ := hxy
  let ⟨h, hh⟩ := hyz
  ⟨h * g, by rw [twistedConj_mul, hg, hh]⟩

/-- Intertwining group homomorphisms preserve twisted conjugacy. -/
theorem IsTwistedConj.map {F : G →* G} {F' : H →* H} (ψ : G →* H)
    (hψ : ψ.comp F = F'.comp ψ) {x y : G} (h : IsTwistedConj F x y) :
    IsTwistedConj F' (ψ x) (ψ y) :=
  let ⟨g, hg⟩ := h
  ⟨ψ g, by rw [← map_twistedConj ψ hψ, hg]⟩

/-- `MonoidHom.IsTwistedConj F` is an equivalence relation on `G`. -/
theorem isTwistedConj_equivalence (F : G →* G) :
    Equivalence (IsTwistedConj F) :=
  ⟨IsTwistedConj.refl F, IsTwistedConj.symm, IsTwistedConj.trans⟩

/-- The `F`-twisted conjugacy class of `1 : G` is precisely `Set.range (commutatorMap F)`. -/
theorem isTwistedConj_one_left_iff (F : G →* G) {x : G} :
    IsTwistedConj F 1 x ↔ x ∈ Set.range (commutatorMap F) := by
  simp only [isTwistedConj_iff, twistedConj_one_right, Set.mem_range]

/-- The setoid on `G` defined by the `F`-twisted conjugacy relation `MonoidHom.IsTwistedConj F`.
-/
def twistedConjSetoid (F : G →* G) : Setoid G :=
  ⟨IsTwistedConj F, isTwistedConj_equivalence F⟩

/-- Definitional unfolding of `MonoidHom.twistedConjSetoid`. -/
theorem twistedConjSetoid_def (F : G →* G) :
    twistedConjSetoid F = ⟨IsTwistedConj F, isTwistedConj_equivalence F⟩ :=
  rfl

/-- The underlying relation of `MonoidHom.twistedConjSetoid F` is `MonoidHom.IsTwistedConj F`. -/
@[simp]
theorem twistedConjSetoid_r (F : G →* G) :
    (twistedConjSetoid F).r = IsTwistedConj F :=
  rfl

/-- The quotient set `H¹(F, G) = G / ~_F` of `F`-twisted conjugacy classes of a group `G`, viewed
as a pointed set with distinguished class `[1]_F`. -/
def TwistedConjClasses (F : G →* G) : Type _ :=
  Quotient (twistedConjSetoid F)

namespace TwistedConjClasses

/-- Canonical projection `G → TwistedConjClasses F` sending `x : G` to its `F`-twisted conjugacy
class `[x]_F`. -/
def mk (F : G →* G) (x : G) : TwistedConjClasses F :=
  Quotient.mk (twistedConjSetoid F) x

/-- Definitional unfolding of `MonoidHom.TwistedConjClasses.mk`. -/
theorem mk_def (F : G →* G) (x : G) :
    TwistedConjClasses.mk F x = Quotient.mk (twistedConjSetoid F) x :=
  rfl

/-- Distinguished basepoint class `1 = [1]_F` in `MonoidHom.TwistedConjClasses F`. -/
instance instOne (F : G →* G) : One (TwistedConjClasses F) :=
  ⟨TwistedConjClasses.mk F 1⟩

/-- `MonoidHom.TwistedConjClasses F` is inhabited by its distinguished basepoint class `1`. -/
instance instInhabited (F : G →* G) : Inhabited (TwistedConjClasses F) :=
  ⟨1⟩

/-- The `F`-twisted conjugacy class of `1 : G` is the basepoint `1 : TwistedConjClasses F`. -/
@[simp, grind =]
theorem mk_one (F : G →* G) :
    TwistedConjClasses.mk F 1 = 1 :=
  rfl

/-- The canonical projection `MonoidHom.TwistedConjClasses.mk F` is surjective. -/
theorem mk_surjective (F : G →* G) :
    Function.Surjective (TwistedConjClasses.mk F) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `MonoidHom.TwistedConjClasses F`. -/
@[elab_as_elim]
theorem induction_on {F : G →* G} {motive : TwistedConjClasses F → Prop}
    (q : TwistedConjClasses F) (h : ∀ x : G, motive (TwistedConjClasses.mk F x)) :
    motive q :=
  Quotient.inductionOn q h

/-- Two elements `x, y : G` represent the same class in `MonoidHom.TwistedConjClasses F` if and
only if they are `F`-twisted conjugate (`MonoidHom.IsTwistedConj F x y`). -/
theorem mk_eq_mk_iff {F : G →* G} {x y : G} :
    TwistedConjClasses.mk F x = TwistedConjClasses.mk F y ↔ IsTwistedConj F x y :=
  Quotient.eq

/-- An element `x : G` represents the trivial class `1 : TwistedConjClasses F` if and only if `x`
lies in `Set.range (commutatorMap F)`. -/
theorem mk_eq_one_iff {F : G →* G} {x : G} :
    TwistedConjClasses.mk F x = 1 ↔ x ∈ Set.range (commutatorMap F) := by
  rw [← mk_one, eq_comm, mk_eq_mk_iff, isTwistedConj_one_left_iff]

/-- Functorial map `TwistedConjClasses F → TwistedConjClasses F'` induced by an intertwining
group homomorphism `ψ : G →* H` satisfying `ψ.comp F = F'.comp ψ`. -/
def map {F : G →* G} {F' : H →* H} (ψ : G →* H) (hψ : ψ.comp F = F'.comp ψ) :
    TwistedConjClasses F → TwistedConjClasses F' :=
  Quotient.lift (s := twistedConjSetoid F) (fun x ↦ TwistedConjClasses.mk F' (ψ x))
    fun _ _ h ↦ mk_eq_mk_iff.mpr (h.map ψ hψ)

/-- Definitional unfolding of `MonoidHom.TwistedConjClasses.map`. -/
theorem map_def {F : G →* G} {F' : H →* H} (ψ : G →* H) (hψ : ψ.comp F = F'.comp ψ) :
    TwistedConjClasses.map ψ hψ =
      Quotient.lift (s := twistedConjSetoid F) (fun x ↦ TwistedConjClasses.mk F' (ψ x))
        fun _ _ h ↦ mk_eq_mk_iff.mpr (h.map ψ hψ) :=
  rfl

/-- `MonoidHom.TwistedConjClasses.map ψ hψ` sends `[x]_F` to `[ψ x]_{F'}`. -/
@[simp, grind =]
theorem map_mk {F : G →* G} {F' : H →* H} (ψ : G →* H) (hψ : ψ.comp F = F'.comp ψ) (x : G) :
    TwistedConjClasses.map ψ hψ (TwistedConjClasses.mk F x) =
      TwistedConjClasses.mk F' (ψ x) :=
  rfl

/-- `MonoidHom.TwistedConjClasses.map ψ hψ` preserves the distinguished basepoint `1`. -/
@[simp, grind =]
theorem map_one {F : G →* G} {F' : H →* H} (ψ : G →* H) (hψ : ψ.comp F = F'.comp ψ) :
    TwistedConjClasses.map ψ hψ 1 = 1 := by
  rw [← mk_one, map_mk, _root_.map_one, mk_one]

/-- Pushing forward along `MonoidHom.id G` acts as the identity on `TwistedConjClasses F`. -/
@[simp, grind =]
theorem map_id {F : G →* G}
    (hF : (MonoidHom.id G).comp F = F.comp (MonoidHom.id G)) (q : TwistedConjClasses F) :
    TwistedConjClasses.map (MonoidHom.id G) hF q = q := by
  induction q using induction_on
  rfl

/-- Functoriality of `MonoidHom.TwistedConjClasses.map` under composition of intertwining
homomorphisms. -/
theorem map_comp {F : G →* G} {F' : H →* H} {F'' : K →* K}
    (ψ : G →* H) (hψ : ψ.comp F = F'.comp ψ)
    (χ : H →* K) (hχ : χ.comp F' = F''.comp χ)
    (hχψ : (χ.comp ψ).comp F = F''.comp (χ.comp ψ))
    (q : TwistedConjClasses F) :
    TwistedConjClasses.map χ hχ (TwistedConjClasses.map ψ hψ q) =
      TwistedConjClasses.map (χ.comp ψ) hχψ q := by
  induction q using induction_on
  rfl

/-- The pointed first cohomology set `MonoidHom.TwistedConjClasses F` is a subsingleton if and
only if the Lang map `MonoidHom.commutatorMap F` is surjective. -/
theorem subsingleton_iff_surjective_commutatorMap (F : G →* G) :
    Subsingleton (TwistedConjClasses F) ↔ Function.Surjective (commutatorMap F) := by
  refine ⟨fun h y ↦ mk_eq_one_iff.mp (Subsingleton.elim (TwistedConjClasses.mk F y) 1),
    fun hsurj ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
  obtain ⟨x₁, rfl⟩ := mk_surjective F q₁
  obtain ⟨x₂, rfl⟩ := mk_surjective F q₂
  exact (mk_eq_one_iff.mpr (hsurj x₁)).trans (mk_eq_one_iff.mpr (hsurj x₂)).symm

/-- Non-vacuity witness for vanishing `H¹(F, G)`: on the nontrivial cyclic group
`Multiplicative (ZMod 3)` of odd order `3`, inversion `invMonoidHom` is fixed-point-free, so its
twisted conjugacy quotient `TwistedConjClasses invMonoidHom` is a subsingleton. -/
theorem subsingleton_multiplicative_zmod_three_witness :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      Subsingleton
        (TwistedConjClasses
          (invMonoidHom : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3))) := by
  have hnt : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have hfpf : FixedPointFree
      (invMonoidHom : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)) := by
    have key : ∀ a : ZMod 3, -a = a → a = 0 := by decide
    intro g hg
    exact Multiplicative.toAdd.injective (key (Multiplicative.toAdd g)
      (congrArg Multiplicative.toAdd hg))
  exact ⟨hnt, (subsingleton_iff_surjective_commutatorMap _).mpr hfpf.commutatorMap_surjective⟩

/-- Non-vacuity witness for non-vanishing `H¹(F, G)`: on the nontrivial infinite cyclic group
`Multiplicative ℤ`, the identity endomorphism `MonoidHom.id (Multiplicative ℤ)` has trivial Lang
map and nontrivial twisted conjugacy quotient `TwistedConjClasses (MonoidHom.id _)`. -/
theorem nontrivial_multiplicative_int_id_witness :
    Nontrivial (Multiplicative ℤ) ∧
      Nontrivial (TwistedConjClasses (MonoidHom.id (Multiplicative ℤ))) := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    ⟨1, TwistedConjClasses.mk (MonoidHom.id (Multiplicative ℤ)) (Multiplicative.ofAdd 1), ?_⟩⟩
  intro h
  obtain ⟨g, hg⟩ := mk_eq_one_iff.mp h.symm
  simp only [commutatorMap_apply, id_apply, div_self'] at hg
  exact absurd (congrArg Multiplicative.toAdd hg) (by decide)

end TwistedConjClasses

end TwistedConjClasses

end MonoidHom
