module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.GroupTheory.GroupExtension.ZModFour

import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Pullback, Pushout, and Baer Sum of Group Extensions

Contravariant pullback, covariant pushout along equivariant coefficient homomorphisms, and the
geometric Baer sum of abelian-kernel group extensions, culminating in the canonical additive group
isomorphism $\mathrm{Ext}_{\mathrm{grp}}(G, M) \simeq_+ H^2(G, M)$.

## Main declarations

* `Rep.resOfMulDistribMulActionHom`, `Rep.ofMulDistribMulActionHom`,
  `TauCeti.FactorSet.instCommGroup`,
  `TauCeti.FactorSet.cohomologyClassAddHom`, `TauCeti.FactorSet.cohomologyClassAddEquiv`.
* `GroupExtension.pullbackLift`, `GroupExtension.Section.pullback`,
  `GroupExtension.Splitting.pullback`, `GroupExtension.PushoutGroup`,
  `GroupExtension.pushout`, `GroupExtension.prodExt`, `GroupExtension.baerSkewHom`,
  `GroupExtension.baerSum`, `GroupExtension.baerSumViaPushoutEquiv`.
* `SemidirectProduct.inducesAction_toGroupExtension`, `GroupExtension.ExtClass`,
  `GroupExtension.extClassAddEquivH2`, `GroupExtension.exists_nontrivial_two_torsion_extClass`.
-/

@[expose] public section
namespace MulDistribMulActionHom
variable (G M : Type*) [Monoid G]
/-- Multiplication `(m₁, m₂) ↦ m₁ * m₂` bundled as `(M × M) →*[G] M`. -/
def mul [CommMonoid M] [MulDistribMulAction G M] : (M × M) →*[G] M :=
  { toFun p := p.1 * p.2, map_one' := mul_one 1, map_mul' p q := mul_mul_mul_comm p.1 q.1 p.2 q.2,
    map_smul' g p := (smul_mul' g p.1 p.2).symm }

@[simp, grind =] theorem mul_apply [CommMonoid M] [MulDistribMulAction G M] (p : M × M) :
    mul G M p = p.1 * p.2 := rfl

/-- Inversion `m ↦ m⁻¹` bundled as `M →*[G] M`. -/
def inv [CommGroup M] [MulDistribMulAction G M] : M →*[G] M :=
  { toFun m := m⁻¹, map_one' := inv_one, map_mul' a b := mul_inv a b,
    map_smul' g m := (smul_inv' g m).symm }

@[simp, grind =] theorem inv_apply [CommGroup M] [MulDistribMulAction G M] (m : M) :
    inv G M m = m⁻¹ := rfl
end MulDistribMulActionHom
namespace Rep
variable {G G' M M' : Type} [Group G] [Group G'] [CommGroup M] [CommGroup M']
  [MulDistribMulAction G M] [MulDistribMulAction G' M] [MulDistribMulAction G M']
/-- `ℤ`-linear representation morphism `Res(f)(M) ⟶ M` from compatible actions along `f`. -/
def resOfMulDistribMulActionHom (f : G' →* G) (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M :=
  Rep.ofHom ⟨LinearMap.id, fun g' ↦ by
    ext m; exact congrArg Additive.ofMul (hsmul g' (@Additive.toMul M m)).symm⟩

/-- Defining expression for `Rep.resOfMulDistribMulActionHom`. -/
theorem resOfMulDistribMulActionHom_def (f : G' →* G)
    (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    resOfMulDistribMulActionHom f hsmul = Rep.ofHom ⟨LinearMap.id, fun g' ↦ by
      ext m; exact congrArg Additive.ofMul (hsmul g' (@Additive.toMul M m)).symm⟩ := rfl

@[simp] theorem resOfMulDistribMulActionHom_hom_toLinearMap (f : G' →* G)
    (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    (dsimp% only (resOfMulDistribMulActionHom f hsmul).hom.toLinearMap) = LinearMap.id := rfl

@[simp, grind =] theorem resOfMulDistribMulActionHom_hom_apply (f : G' →* G)
    (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) (m : Rep.ofMulDistribMulAction G M) :
    (dsimp% only ((resOfMulDistribMulActionHom f hsmul).hom m)) = m := rfl

/-- `ℤ`-linear representation morphism `Res(id)(M) ⟶ M'` induced by `φ : M →*[G] M'`. -/
def ofMulDistribMulActionHom (φ : M →*[G] M') :
    Rep.res (MonoidHom.id G) (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G M' :=
  Rep.ofHom ⟨φ.toMonoidHom.toAdditive.toIntLinearMap, fun g ↦ by
    ext m; exact congrArg Additive.ofMul (map_smul φ g (@Additive.toMul M m))⟩

/-- Defining expression for `Rep.ofMulDistribMulActionHom`. -/
theorem ofMulDistribMulActionHom_def (φ : M →*[G] M') :
    ofMulDistribMulActionHom φ = Rep.ofHom ⟨φ.toMonoidHom.toAdditive.toIntLinearMap, fun g ↦ by
      ext m; exact congrArg Additive.ofMul (map_smul φ g (@Additive.toMul M m))⟩ := rfl

@[simp] theorem ofMulDistribMulActionHom_hom_toLinearMap (φ : M →*[G] M') :
    (dsimp% only (ofMulDistribMulActionHom φ).hom.toLinearMap) =
      φ.toMonoidHom.toAdditive.toIntLinearMap := rfl

@[simp, grind =] theorem ofMulDistribMulActionHom_hom_apply (φ : M →*[G] M')
    (m : Rep.ofMulDistribMulAction G M) :
    (dsimp% only ((ofMulDistribMulActionHom φ).hom m)) =
      Additive.ofMul (φ (@Additive.toMul M m)) := rfl
end Rep
namespace TauCeti.FactorSet
open _root_.groupCohomology
section CommGroup
universe u v
variable {G : Type u} {M : Type v} [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- The identity factor set is `TauCeti.FactorSet.trivial G M`. -/
instance instOne : One (FactorSet G M) := ⟨trivial G M⟩

/-- The identity `1 : FactorSet G M` is `TauCeti.FactorSet.trivial G M`. -/
theorem one_eq_trivial : (1 : FactorSet G M) = trivial G M := rfl

@[simp, grind =] theorem one_apply (p : G × G) : (1 : FactorSet G M) p = 1 := trivial_apply G M p

/-- Pointwise multiplication of factor sets. -/
instance instMul : Mul (FactorSet G M) :=
  ⟨fun α β ↦ ⟨fun p ↦ α p * β p, fun g h j ↦ by
    rw [mul_mul_mul_comm, α.isMulCocycle₂ g h j, β.isMulCocycle₂ g h j, smul_mul']
    exact mul_mul_mul_comm _ _ _ _,
    by rw [α.map_one_one, β.map_one_one, mul_one]⟩⟩

@[simp, grind =] theorem mul_apply (α β : FactorSet G M) (p : G × G) : (α * β) p = α p * β p := rfl

/-- Pointwise inversion of factor sets. -/
instance instInv : Inv (FactorSet G M) :=
  ⟨fun α ↦ ⟨fun p ↦ (α p)⁻¹, fun g h j ↦ by
    rw [← mul_inv, α.isMulCocycle₂ g h j, mul_inv, smul_inv'], by rw [α.map_one_one, inv_one]⟩⟩

@[simp, grind =] theorem inv_apply (α : FactorSet G M) (p : G × G) : α⁻¹ p = (α p)⁻¹ := rfl

/-- Pointwise division of factor sets. -/
instance instDiv : Div (FactorSet G M) :=
  ⟨fun α β ↦ ⟨fun p ↦ α p / β p, fun g h j ↦ by
    simp only [div_eq_mul_inv]; exact (α * β⁻¹).isMulCocycle₂ g h j,
    by rw [α.map_one_one, β.map_one_one, div_one]⟩⟩

@[simp, grind =] theorem div_apply (α β : FactorSet G M) (p : G × G) : (α / β) p = α p / β p := rfl

/-- Pointwise natural-number power of a factor set. -/
instance instPowNat : Pow (FactorSet G M) ℕ :=
  ⟨fun α n ↦ ⟨fun p ↦ α p ^ n, fun g h j ↦ by
    rw [← mul_pow, α.isMulCocycle₂ g h j, mul_pow, smul_pow'], by rw [α.map_one_one, one_pow]⟩⟩

@[simp, grind =] theorem npow_apply (α : FactorSet G M) (n : ℕ) (p : G × G) :
    (α ^ n) p = α p ^ n := rfl

/-- Pointwise integer power of a factor set. -/
instance instPowInt : Pow (FactorSet G M) ℤ :=
  ⟨fun α n ↦ ⟨fun p ↦ α p ^ n, fun g h j ↦ by
    rw [← mul_zpow, α.isMulCocycle₂ g h j, mul_zpow, smul_zpow'], by rw [α.map_one_one, one_zpow]⟩⟩

@[simp, grind =] theorem zpow_apply (α : FactorSet G M) (n : ℤ) (p : G × G) :
    (α ^ n) p = α p ^ n := rfl

/-- Factor sets `FactorSet G M` form an abelian group under pointwise operations. -/
instance instCommGroup : CommGroup (FactorSet G M) :=
  DFunLike.coe_injective.commGroup _ (funext one_apply) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end CommGroup
section CohomologyHom
variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- The cohomology class of `1 : FactorSet G M` is zero. -/
@[simp] theorem cohomologyClass_one : (1 : FactorSet G M).cohomologyClass = 0 := by
  rw [one_eq_trivial, cohomologyClass_trivial]

/-- `cohomologyClass` sends pointwise products to sums in $H^2(G, M)$. -/
@[simp] theorem cohomologyClass_mul (α β : FactorSet G M) :
    (α * β).cohomologyClass = α.cohomologyClass + β.cohomologyClass := by
  have h : (α * β).toCocycles₂ = α.toCocycles₂ + β.toCocycles₂ := cocycles₂_ext fun g k ↦ by
    change (⇑(α * β).toCocycles₂) (g, k) = (⇑α.toCocycles₂) (g, k) + (⇑β.toCocycles₂) (g, k)
    simp only [coe_toCocycles₂, mul_apply, ofMul_mul]; rfl
  rw [cohomologyClass_def, h, map_add, ← cohomologyClass_def, ← cohomologyClass_def]

/-- `cohomologyClass` sends pointwise inverses to negations in $H^2(G, M)$. -/
@[simp] theorem cohomologyClass_inv (α : FactorSet G M) :
    α⁻¹.cohomologyClass = -α.cohomologyClass := by
  have h : α⁻¹.toCocycles₂ = -α.toCocycles₂ := cocycles₂_ext fun g k ↦ by
    change (⇑α⁻¹.toCocycles₂) (g, k) = -(⇑α.toCocycles₂) (g, k)
    simp only [coe_toCocycles₂, inv_apply, ofMul_inv]; rfl
  rw [cohomologyClass_def, h, map_neg, ← cohomologyClass_def]

/-- `cohomologyClass` sends pointwise quotients to differences in $H^2(G, M)$. -/
@[simp] theorem cohomologyClass_div (α β : FactorSet G M) :
    (α / β).cohomologyClass = α.cohomologyClass - β.cohomologyClass := by
  rw [div_eq_mul_inv, cohomologyClass_mul, cohomologyClass_inv, sub_eq_add_neg]

/-- `cohomologyClass` sends natural powers to scalar multiples in $H^2(G, M)$. -/
@[simp] theorem cohomologyClass_npow (α : FactorSet G M) (n : ℕ) :
    (α ^ n).cohomologyClass = n • α.cohomologyClass := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, cohomologyClass_mul, ih, succ_nsmul]

/-- `cohomologyClass` sends integer powers to integer scalar multiples in $H^2(G, M)$. -/
@[simp] theorem cohomologyClass_zpow (α : FactorSet G M) (n : ℤ) :
    (α ^ n).cohomologyClass = n • α.cohomologyClass := by
  cases n with | ofNat n => simp | negSucc n => simp [negSucc_zsmul]

private theorem cohomologyClass_eq_map₂ {G' M' : Type} [Group G'] [CommGroup M']
    [MulDistribMulAction G' M'] (α : FactorSet G M) (β : FactorSet G' M') (f : G' →* G)
    (ψ : Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M')
    (hψ : ∀ g h, (⇑β.toCocycles₂) (g, h) = ψ.hom (α.toCocycles₂ (f g, f h))) :
    β.cohomologyClass = groupCohomology.map f ψ 2 α.cohomologyClass := by
  rw [cohomologyClass_def, cohomologyClass_def, groupCohomology.H2π_comp_map_apply]
  congr 1; exact cocycles₂_ext fun g h ↦
    (hψ g h).trans (TauCeti.groupCohomology.mapCocycles₂_apply f ψ α.toCocycles₂ (g, h)).symm

/-- Naturality of `cohomologyClass` under pushforward `FactorSet.map` along `φ : M →*[G] M'`. -/
theorem cohomologyClass_map {M' : Type} [CommGroup M'] [MulDistribMulAction G M']
    (α : FactorSet G M) (φ : M →*[G] M') : (α.map φ).cohomologyClass =
      groupCohomology.map (MonoidHom.id G) (Rep.ofMulDistribMulActionHom φ) 2 α.cohomologyClass :=
  cohomologyClass_eq_map₂ α (α.map φ) (MonoidHom.id G) (Rep.ofMulDistribMulActionHom φ)
    fun _ _ ↦ by simp only [coe_toCocycles₂, map_apply, MonoidHom.id_apply]; rfl

/-- Naturality of `cohomologyClass` under pullback `FactorSet.comap` along `f : G' →* G`. -/
theorem cohomologyClass_comap {G' : Type} [Group G'] [MulDistribMulAction G' M]
    (α : FactorSet G M) (f : G' →* G) (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    (α.comap f hsmul).cohomologyClass =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f hsmul) 2 α.cohomologyClass :=
  cohomologyClass_eq_map₂ α (α.comap f hsmul) f (Rep.resOfMulDistribMulActionHom f hsmul)
    fun _ _ ↦ by rw [coe_toCocycles₂, coe_toCocycles₂]; simp only [comap_apply]; rfl

variable (G M) in
/-- `TauCeti.FactorSet.cohomologyClass` bundled as `Additive (FactorSet G M) →+ H²(G, M)`. -/
noncomputable def cohomologyClassAddHom :
    Additive (FactorSet G M) →+ H2 (Rep.ofMulDistribMulAction G M) :=
  { toFun α := (Additive.toMul α).cohomologyClass, map_zero' := cohomologyClass_one,
    map_add' α β := cohomologyClass_mul (Additive.toMul α) (Additive.toMul β) }

@[simp, grind =] theorem cohomologyClassAddHom_apply (α : Additive (FactorSet G M)) :
    cohomologyClassAddHom G M α = (Additive.toMul α).cohomologyClass := rfl

private theorem setoid_rel_iff {α β : FactorSet G M} :
    (isCohomologousSetoid G M).r α β ↔ α.cohomologyClass = β.cohomologyClass :=
  isCohomologousSetoid_apply.trans isCohomologous_iff_cohomologyClass_eq

/-- Zero element on `Quotient (isCohomologousSetoid G M)`. -/
noncomputable instance instZeroQuotientIsCohomologous :
    Zero (Quotient (isCohomologousSetoid G M)) := ⟨Quotient.mk _ 1⟩

/-- Addition on `Quotient (isCohomologousSetoid G M)` induced by pointwise multiplication. -/
noncomputable instance instAddQuotientIsCohomologous : Add (Quotient (isCohomologousSetoid G M)) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ by
    exact setoid_rel_iff.mpr (by simp [setoid_rel_iff.mp h₁, setoid_rel_iff.mp h₂])⟩

/-- Negation on `Quotient (isCohomologousSetoid G M)` induced by pointwise inversion. -/
noncomputable instance instNegQuotientIsCohomologous : Neg (Quotient (isCohomologousSetoid G M)) :=
  ⟨Quotient.map (·⁻¹) fun _ _ h ↦ by exact setoid_rel_iff.mpr (by simp [setoid_rel_iff.mp h])⟩

@[simp] theorem mk_one_isCohomologousSetoid : Quotient.mk (isCohomologousSetoid G M) 1 = 0 := rfl

@[simp] theorem mk_mul_isCohomologousSetoid (α β : FactorSet G M) :
    Quotient.mk (isCohomologousSetoid G M) (α * β) =
      Quotient.mk (isCohomologousSetoid G M) α + Quotient.mk (isCohomologousSetoid G M) β := rfl

@[simp] theorem mk_inv_isCohomologousSetoid (α : FactorSet G M) :
    Quotient.mk (isCohomologousSetoid G M) α⁻¹ = -Quotient.mk (isCohomologousSetoid G M) α := rfl

/-- Quotient abelian group structure on factor sets modulo coboundaries. -/
noncomputable instance instAddCommGroupQuotientIsCohomologous :
    AddCommGroup (Quotient (isCohomologousSetoid G M)) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun α β γ ↦
    congrArg (Quotient.mk _) (mul_assoc α β γ)
  zero_add x := Quotient.inductionOn x fun α ↦ congrArg (Quotient.mk _) (one_mul α)
  add_zero x := Quotient.inductionOn x fun α ↦ congrArg (Quotient.mk _) (mul_one α)
  neg_add_cancel x := Quotient.inductionOn x fun α ↦ congrArg (Quotient.mk _) (inv_mul_cancel α)
  add_comm x y := Quotient.inductionOn₂ x y fun α β ↦ congrArg (Quotient.mk _) (mul_comm α β)
  nsmul := nsmulRec; zsmul := zsmulRec

variable (G M) in
/-- **Additive group isomorphism between factor sets modulo coboundaries and $H^2(G, M)$**. -/
noncomputable def cohomologyClassAddEquiv :
    Quotient (isCohomologousSetoid G M) ≃+ H2 (Rep.ofMulDistribMulAction G M) where
  toFun := cohomologyClassEquiv G M; invFun := (cohomologyClassEquiv G M).symm
  left_inv := (cohomologyClassEquiv G M).left_inv; right_inv := (cohomologyClassEquiv G M).right_inv
  map_add' x y := Quotient.inductionOn₂ x y fun α β ↦ by
    rw [← mk_mul_isCohomologousSetoid, cohomologyClassEquiv_apply_mk,
      cohomologyClassEquiv_apply_mk, cohomologyClassEquiv_apply_mk, cohomologyClass_mul]

@[simp, grind =] theorem cohomologyClassAddEquiv_apply_mk (α : FactorSet G M) :
    cohomologyClassAddEquiv G M (Quotient.mk (isCohomologousSetoid G M) α) = α.cohomologyClass :=
  cohomologyClassEquiv_apply_mk α

@[simp, grind =] theorem cohomologyClassAddEquiv_symm_apply (α : FactorSet G M) :
    (cohomologyClassAddEquiv G M).symm α.cohomologyClass =
      Quotient.mk (isCohomologousSetoid G M) α :=
  (cohomologyClassAddEquiv G M).symm_apply_eq.mpr (cohomologyClassAddEquiv_apply_mk α).symm
end CohomologyHom
end TauCeti.FactorSet
namespace GroupExtension
/-! ### Pullback of group extensions -/
section Pullback
variable {N E G G' : Type*} [Group N] [Group E] [Group G] [Group G']
  (S : GroupExtension N E G) (f : G' →* G)
/-- **Universal property of `S.pullbackSubgroup f`** for homomorphisms equalizing projections. -/
def pullbackLift {H : Type*} [Group H] (φE : H →* E) (φG' : H →* G')
    (hcomm : S.rightHom.comp φE = f.comp φG') : H →* S.pullbackSubgroup f :=
  (φG'.prod φE).codRestrict (S.pullbackSubgroup f) fun h ↦
    (S.mem_pullbackSubgroup f).2 (DFunLike.congr_fun hcomm h).symm

@[simp, grind =] theorem coe_pullbackLift_apply {H : Type*} [Group H] (φE : H →* E)
    (φG' : H →* G') (hcomm : S.rightHom.comp φE = f.comp φG') (h : H) :
    (S.pullbackLift f φE φG' hcomm h : G' × E) = (φG' h, φE h) := rfl

@[simp] theorem pullbackSnd_comp_pullbackLift {H : Type*} [Group H] (φE : H →* E) (φG' : H →* G')
    (hcomm : S.rightHom.comp φE = f.comp φG') :
    (S.pullbackSnd f).comp (S.pullbackLift f φE φG' hcomm) = φE := by
  ext h; simp

@[simp] theorem pullback_rightHom_comp_pullbackLift {H : Type*} [Group H] (φE : H →* E)
    (φG' : H →* G') (hcomm : S.rightHom.comp φE = f.comp φG') :
    (S.pullback f).rightHom.comp (S.pullbackLift f φE φG' hcomm) = φG' := by
  ext h; simp

/-- Uniqueness of the universal lift into `S.pullbackSubgroup f`. -/
theorem pullbackLift_unique {H : Type*} [Group H] {φE : H →* E} {φG' : H →* G'}
    (hcomm : S.rightHom.comp φE = f.comp φG') {ψ : H →* S.pullbackSubgroup f}
    (h₁ : (S.pullbackSnd f).comp ψ = φE) (h₂ : (S.pullback f).rightHom.comp ψ = φG') :
    ψ = S.pullbackLift f φE φG' hcomm := by
  ext h
  · exact (S.pullback_rightHom_apply f (ψ h)).symm.trans (DFunLike.congr_fun h₂ h)
  · exact (S.pullbackSnd_apply f (ψ h)).symm.trans (DFunLike.congr_fun h₁ h)

/-- Conjugation on the kernel in `S.pullback f` factors through `S.pullbackSnd f`. -/
@[simp] theorem pullback_conjAct (x : S.pullbackSubgroup f) :
    (S.pullback f).conjAct x = S.conjAct (S.pullbackSnd f x) := by
  ext n; apply S.inl_injective; rw [pullbackSnd_apply, S.inl_conjAct_comm]
  simpa only [coe_pullback_inl, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv]
    using congrArg (fun y : S.pullbackSubgroup f ↦ y.val.2)
      ((S.pullback f).inl_conjAct_comm (e := x) (n := n))
end Pullback
section PullbackSection
variable {N E G G' : Type*} [Group N] [Group E] [Group G] [Group G'] {S : GroupExtension N E G}
/-- Pullback of a set-theoretic section along `f : G' →* G`. -/
def Section.pullback (σ : S.Section) (f : G' →* G) : (S.pullback f).Section :=
  ⟨fun g' ↦ ⟨(g', σ (f g')), (S.mem_pullbackSubgroup f).2 (σ.rightHom_section (f g')).symm⟩,
    fun _ ↦ by simp⟩

@[simp, grind =] theorem Section.coe_pullback_apply (σ : S.Section) (f : G' →* G) (g' : G') :
    (σ.pullback f g' : G' × E) = (g', σ (f g')) := rfl

@[simp] theorem Section.pullback_one_eq_one_iff (σ : S.Section) (f : G' →* G) :
    σ.pullback f 1 = 1 ↔ σ 1 = 1 := by simp [Subtype.ext_iff, Prod.ext_iff]

@[simp] theorem Section.factorSetFun_pullback (σ : S.Section) (f : G' →* G) (g' h' : G') :
    TauCeti.GroupExtension.factorSetFun (σ.pullback f) (g', h') =
      TauCeti.GroupExtension.factorSetFun σ (f g', f h') := S.inl_injective <| by
  rw [TauCeti.GroupExtension.inl_factorSetFun σ (f g') (f h')]
  simpa only [coe_pullback_inl, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv,
    Section.coe_pullback_apply, map_mul] using congrArg (fun y : S.pullbackSubgroup f ↦ y.val.2)
      (TauCeti.GroupExtension.inl_factorSetFun (σ.pullback f) g' h')

/-- Pullback of a homomorphic splitting along `f : G' →* G`. -/
def Splitting.pullback (s : S.Splitting) (f : G' →* G) : (S.pullback f).Splitting :=
  { toFun := s.toSection.pullback f, map_one' := Subtype.ext <| Prod.ext rfl (by simp),
    map_mul' _ _ := Subtype.ext <| Prod.ext rfl (by simp [map_mul]),
    rightInverse_rightHom _ := by simp }

@[simp] theorem Splitting.pullback_toSection (s : S.Splitting) (f : G' →* G) :
    (s.pullback f).toSection = s.toSection.pullback f := rfl

@[simp, grind =] theorem Splitting.coe_pullback_apply (s : S.Splitting) (f : G' →* G) (g' : G') :
    (s.pullback f g' : G' × E) = (g', s (f g')) := rfl

/-- Pulling back an extension preserves `InducesAction` for any compatible quotient action. -/
theorem InducesAction.pullback [MulDistribMulAction G N] [MulDistribMulAction G' N]
    (hact : S.InducesAction) (f : G' →* G) (hsmul : ∀ (g' : G') (n : N), g' • n = f g' • n) :
    (S.pullback f).InducesAction := by
  rw [inducesAction_iff]; intro x n
  rw [pullback_conjAct, inducesAction_iff.mp hact, pullbackSnd_apply,
    ← (S.mem_pullbackSubgroup f).1 x.property, pullback_rightHom_apply, ← hsmul]
end PullbackSection
/-! ### Pushout of group extensions -/
private theorem con_mk_eq_one_iff {H : Type*} [Group H] {K : Subgroup H} (hK : K.Normal) (x : H) :
    (@QuotientGroup.con H _ K hK).mk' x = 1 ↔ x ∈ K := by
  let _ : K.Normal := hK
  change ((x : (QuotientGroup.con K).Quotient) = ((1 : H) : (QuotientGroup.con K).Quotient)) ↔ x ∈ K
  rw [Con.eq]; exact (QuotientGroup.leftRel_apply.trans (by rw [mul_one, inv_mem_iff]))

private theorem con_le_ker_iff {H P : Type*} [Group H] [Group P] {K : Subgroup H} (hK : K.Normal)
    (f : H →* P) : @QuotientGroup.con H _ K hK ≤ Con.ker f ↔ K ≤ f.ker := by
  let _ : K.Normal := hK
  refine ⟨fun h x hx ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rw [MonoidHom.mem_ker, ← map_one f]
    exact h (show QuotientGroup.leftRel K x 1 by
      rw [QuotientGroup.leftRel_apply, mul_one, inv_mem_iff]; exact hx)
  · have hf : f (x⁻¹ * y) = 1 := h (by rwa [← QuotientGroup.leftRel_apply])
    rwa [map_mul, map_inv, inv_mul_eq_one] at hf
section PushoutAct
variable {G M E : Type*} [Group G] [Group M] [Group E] (S : GroupExtension M E G)
  (M' : Type*) [CommGroup M'] [MulDistribMulAction G M']
/-- Action `(MulDistribMulAction.toMulAut G M').comp S.rightHom` of `E` on `M'` via `S.rightHom`. -/
def pushoutAct : E →* MulAut M' := (MulDistribMulAction.toMulAut G M').comp S.rightHom

variable {M'} in
@[simp, grind =] theorem pushoutAct_apply (e : E) (m' : M') :
    S.pushoutAct M' e m' = S.rightHom e • m' := rfl
end PushoutAct
section Pushout
variable {G M M' E : Type*} [Group G] [CommGroup M] [CommGroup M'] [Group E]
  [MulDistribMulAction G M] [MulDistribMulAction G M']
/-- Anti-diagonal homomorphism `m ↦ ⟨(φ m)⁻¹, S.inl m⟩` into `M' ⋊[S.pushoutAct M'] E`. -/
def pushoutRelHom (S : GroupExtension M E G) (φ : M →*[G] M') : M →* M' ⋊[S.pushoutAct M'] E :=
  { toFun m := ⟨(φ m)⁻¹, S.inl m⟩, map_one' := by ext <;> simp,
    map_mul' _ _ := by ext <;> simp [mul_comm] }

@[simp, grind =] theorem pushoutRelHom_left (S : GroupExtension M E G) (φ : M →*[G] M') (m : M) :
    (S.pushoutRelHom φ m).left = (φ m)⁻¹ := rfl

@[simp, grind =] theorem pushoutRelHom_right (S : GroupExtension M E G) (φ : M →*[G] M') (m : M) :
    (S.pushoutRelHom φ m).right = S.inl m := rfl

/-- Anti-diagonal subgroup `{⟨(φ m)⁻¹, S.inl m⟩ | m : M}` of `M' ⋊[S.pushoutAct M'] E`. -/
def pushoutRelSubgroup (S : GroupExtension M E G) (φ : M →*[G] M') :
    Subgroup (M' ⋊[S.pushoutAct M'] E) := (S.pushoutRelHom φ).range

@[simp, grind =] theorem mem_pushoutRelSubgroup_iff (S : GroupExtension M E G) (φ : M →*[G] M')
    {x : M' ⋊[S.pushoutAct M'] E} :
    x ∈ S.pushoutRelSubgroup φ ↔
      ∃ m : M, (⟨(φ m)⁻¹, S.inl m⟩ : M' ⋊[S.pushoutAct M'] E) = x := Iff.rfl
section WithAct
variable (S : GroupExtension M E G) (hact : InducesAction S) (φ : M →*[G] M')
include hact
/-- Normality of `S.pushoutRelSubgroup φ` when `S` induces the ambient `G`-action on `M`. -/
theorem normal_pushoutRelSubgroup : (S.pushoutRelSubgroup φ).Normal where
  conj_mem := by
    rintro _ ⟨m, rfl⟩ g
    refine ⟨S.rightHom g.right • m, ?_⟩; symm; rw [mul_inv_eq_iff_eq_mul]; ext
    · simp [map_smul, smul_inv', mul_comm]
    · change g.right * S.inl m = S.inl (S.rightHom g.right • m) * g.right
      rw [← inducesAction_iff.mp hact g.right m, S.inl_conjAct_comm, inv_mul_cancel_right]

/-- **Pushout total group** `(M' ⋊[S.pushoutAct M'] E) ⧸ {((φ m)⁻¹, S.inl m) | m : M}`. -/
abbrev PushoutGroup : Type _ :=
  (@QuotientGroup.con _ _ (S.pushoutRelSubgroup φ) (S.normal_pushoutRelSubgroup hact φ)).Quotient

/-- Quotient homomorphism `M' ⋊[S.pushoutAct M'] E →* S.PushoutGroup hact φ`. -/
def pushoutMk : M' ⋊[S.pushoutAct M'] E →* S.PushoutGroup hact φ :=
  (@QuotientGroup.con _ _ (S.pushoutRelSubgroup φ) (S.normal_pushoutRelSubgroup hact φ)).mk'

@[simp] theorem pushoutMk_eq_one_iff (x : M' ⋊[S.pushoutAct M'] E) :
    S.pushoutMk hact φ x = 1 ↔ x ∈ S.pushoutRelSubgroup φ :=
  con_mk_eq_one_iff (S.normal_pushoutRelSubgroup hact φ) x

private theorem pushoutMk_inl_mul_eq (m' : M') (m : M) :
    S.pushoutMk hact φ ⟨m' * φ m, 1⟩ = S.pushoutMk hact φ ⟨m', S.inl m⟩ := by
  symm; rw [← inv_mul_eq_one, ← map_inv, ← map_mul, pushoutMk_eq_one_iff]
  refine ⟨m⁻¹, ?_⟩; rw [eq_inv_mul_iff_mul_eq]; ext <;> simp [mul_assoc]

/-- **Covariant pushout of a group extension** `S : GroupExtension M E G` along `φ : M →*[G] M'`. -/
def pushout : GroupExtension M' (S.PushoutGroup hact φ) G where
  inl := (S.pushoutMk hact φ).comp SemidirectProduct.inl
  rightHom := Con.lift _ (S.rightHom.comp SemidirectProduct.rightHom) <| by
    rw [con_le_ker_iff]; rintro _ ⟨m, rfl⟩; simp [MonoidHom.mem_ker]
  inl_injective m₁ m₂ h := by
    rw [← mul_inv_eq_one] at h ⊢
    obtain ⟨m, hm⟩ := (S.pushoutMk_eq_one_iff hact φ _).mp (by rwa [← map_inv, ← map_mul] at h)
    have hm1 : m = 1 := S.inl_injective (by simpa using congrArg SemidirectProduct.right hm)
    subst hm1; simpa using (congrArg SemidirectProduct.left hm).symm
  range_inl_eq_ker_rightHom := by
    ext q; refine Con.induction_on q fun ⟨m', e⟩ ↦ ?_
    change (∃ a, S.pushoutMk hact φ ⟨a, 1⟩ = S.pushoutMk hact φ ⟨m', e⟩) ↔ S.rightHom e = 1
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨m, hm⟩ : (⟨a, 1⟩ : M' ⋊[S.pushoutAct M'] E)⁻¹ * ⟨m', e⟩ ∈ S.pushoutRelSubgroup φ := by
        rw [← pushoutMk_eq_one_iff S hact φ, map_mul, map_inv, ha, inv_mul_cancel]
      rw [← (by simpa using congrArg SemidirectProduct.right hm : S.inl m = e), S.rightHom_inl]
    · obtain ⟨m, rfl⟩ : e ∈ S.inl.range := S.range_inl_eq_ker_rightHom ▸ he
      exact ⟨m' * φ m, S.pushoutMk_inl_mul_eq hact φ m' m⟩
  rightHom_surjective g := let ⟨e, he⟩ := S.rightHom_surjective g; ⟨S.pushoutMk hact φ ⟨1, e⟩, he⟩

@[simp, grind =] theorem pushout_inl_apply (m' : M') :
    (S.pushout hact φ).inl m' = S.pushoutMk hact φ ⟨m', 1⟩ := rfl

@[simp, grind =] theorem pushout_rightHom_pushoutMk (x : M' ⋊[S.pushoutAct M'] E) :
    (S.pushout hact φ).rightHom (S.pushoutMk hact φ x) = S.rightHom x.right := rfl

/-- Canonical morphism `E →* S.PushoutGroup hact φ` sending `e` to `⟦(1, e)⟧`. -/
def toPushout : E →* S.PushoutGroup hact φ := (S.pushoutMk hact φ).comp SemidirectProduct.inr

/-- Unfolding of `S.toPushout hact φ` at `e : E`. -/
theorem toPushout_apply (e : E) : S.toPushout hact φ e = S.pushoutMk hact φ ⟨1, e⟩ := rfl

@[simp, grind =] theorem toPushout_inl (m : M) :
    S.toPushout hact φ (S.inl m) = (S.pushout hact φ).inl (φ m) := by
  simpa [pushout_inl_apply, toPushout_apply] using (S.pushoutMk_inl_mul_eq hact φ 1 m).symm

@[simp] theorem toPushout_comp_inl :
    (S.toPushout hact φ).comp S.inl = (S.pushout hact φ).inl.comp φ.toMonoidHom :=
  MonoidHom.ext (S.toPushout_inl hact φ)

@[simp] theorem pushout_rightHom_toPushout (e : E) :
    (S.pushout hact φ).rightHom (S.toPushout hact φ e) = S.rightHom e := rfl

@[simp] theorem pushout_rightHom_comp_toPushout :
    (S.pushout hact φ).rightHom.comp (S.toPushout hact φ) = S.rightHom := rfl

/-- The pushout extension `S.pushout hact φ` induces the ambient `G`-action on `M'`. -/
theorem inducesAction_pushout : InducesAction (S.pushout hact φ) := by
  rw [inducesAction_iff]; intro q m'; refine Con.induction_on q fun g ↦ ?_
  apply (S.pushout hact φ).inl_injective; rw [(S.pushout hact φ).inl_conjAct_comm]
  change S.pushoutMk hact φ g * S.pushoutMk hact φ ⟨m', 1⟩ * (S.pushoutMk hact φ g)⁻¹ =
    S.pushoutMk hact φ ⟨S.rightHom g.right • m', 1⟩
  rw [← map_mul, ← map_inv, ← map_mul]; congr 1; rw [mul_inv_eq_iff_eq_mul]; ext <;> simp [mul_comm]
section Desc
variable {H : Type*} [Group H] (fM' : M' →* H) (fE : E →* H)
  (hconj : ∀ (e : E) (m' : M'), fM' (S.rightHom e • m') = fE e * fM' m' * (fE e)⁻¹)
  (hagree : fE.comp S.inl = fM'.comp φ.toMonoidHom)
include hconj hagree
/-- **Universal property of `S.PushoutGroup hact φ`** for compatible morphisms on `M'` and `E`. -/
def pushoutDesc : S.PushoutGroup hact φ →* H :=
  Con.lift _ (SemidirectProduct.lift fM' fE fun e ↦ MonoidHom.ext fun m' ↦ hconj e m') <| by
    rw [con_le_ker_iff]; rintro _ ⟨m, rfl⟩; rw [MonoidHom.mem_ker]
    have hm : fE (S.inl m) = fM' (φ m) := DFunLike.congr_fun hagree m
    have hrel : S.pushoutRelHom φ m =
        SemidirectProduct.inl (φ m)⁻¹ * SemidirectProduct.inr (S.inl m) := by ext <;> simp
    rw [hrel, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, map_inv, hm,
      inv_mul_cancel]

@[simp, grind =] theorem pushoutDesc_pushoutMk (x : M' ⋊[S.pushoutAct M'] E) :
    S.pushoutDesc hact φ fM' fE hconj hagree (S.pushoutMk hact φ x) = fM' x.left * fE x.right := by
  change @SemidirectProduct.lift M' E H _ _ _ (S.pushoutAct M') fM' fE
    (fun e ↦ MonoidHom.ext fun m' ↦ hconj e m') x = fM' x.left * fE x.right
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]

@[simp] theorem pushoutDesc_comp_inl :
    (S.pushoutDesc hact φ fM' fE hconj hagree).comp (S.pushout hact φ).inl = fM' := by ext; simp

@[simp] theorem pushoutDesc_comp_toPushout :
    (S.pushoutDesc hact φ fM' fE hconj hagree).comp (S.toPushout hact φ) = fE := by
  ext; simp [toPushout_apply]

variable {fM' fE} in
/-- Uniqueness of morphisms out of `S.PushoutGroup hact φ` determined on `M'` and `E`. -/
theorem pushoutDesc_unique {ψ : S.PushoutGroup hact φ →* H}
    (h₁ : ψ.comp (S.pushout hact φ).inl = fM') (h₂ : ψ.comp (S.toPushout hact φ) = fE) :
    ψ = S.pushoutDesc hact φ fM' fE hconj hagree := by
  refine MonoidHom.ext fun q ↦ Con.induction_on q fun x ↦ ?_
  change ψ (S.pushoutMk hact φ x) = S.pushoutDesc hact φ fM' fE hconj hagree (S.pushoutMk hact φ x)
  have hx : S.pushoutMk hact φ x = (S.pushout hact φ).inl x.left * S.toPushout hact φ x.right := by
    rw [pushout_inl_apply, toPushout_apply, ← map_mul]
    exact congrArg (S.pushoutMk hact φ) (SemidirectProduct.inl_left_mul_inr_right x).symm
  rw [pushoutDesc_pushoutMk, hx, map_mul, ← MonoidHom.comp_apply, h₁, ← MonoidHom.comp_apply, h₂]
end Desc
/-- Universal characterization of `S.pushout hact φ` via the Short Five Lemma. -/
noncomputable def pushoutEquivOfHom {E' : Type*} [Group E'] (T : GroupExtension M' E' G)
    (hactT : InducesAction T) (fE : E →* E') (hinl : fE.comp S.inl = T.inl.comp φ.toMonoidHom)
    (hright : T.rightHom.comp fE = S.rightHom) : (S.pushout hact φ).Equiv T :=
  let hconj : ∀ (e : E) (m' : M'), T.inl (S.rightHom e • m') = fE e * T.inl m' * (fE e)⁻¹ :=
    fun e m' ↦ by
      have hre : S.rightHom e = T.rightHom (fE e) := (DFunLike.congr_fun hright e).symm
      rw [hre, ← inducesAction_iff.mp hactT (fE e) m', T.inl_conjAct_comm]
  Equiv.ofMonoidHom (S.pushoutDesc hact φ T.inl fE hconj hinl)
    (S.pushoutDesc_comp_inl hact φ T.inl fE hconj hinl)
    (MonoidHom.ext fun q ↦ Con.induction_on q fun x ↦ by
      change T.rightHom (S.pushoutDesc hact φ T.inl fE hconj hinl (S.pushoutMk hact φ x)) =
        (S.pushout hact φ).rightHom (S.pushoutMk hact φ x)
      rw [pushoutDesc_pushoutMk, map_mul, T.rightHom_inl, one_mul, pushout_rightHom_pushoutMk]
      exact DFunLike.congr_fun hright x.right)
end WithAct
/-- Pushout respects equivalences of extensions. -/
noncomputable def pushoutCongr {E' : Type*} [Group E'] {S : GroupExtension M E G}
    {S' : GroupExtension M E' G} (hact : InducesAction S) (hact' : InducesAction S')
    (φ : M →*[G] M') (e : S.Equiv S') : (S.pushout hact φ).Equiv (S'.pushout hact' φ) :=
  S.pushoutEquivOfHom hact φ _ (S'.inducesAction_pushout hact' φ)
    ((S'.toPushout hact' φ).comp e.toMulEquiv.toMonoidHom)
    (MonoidHom.ext fun m ↦ (congrArg (S'.toPushout hact' φ) (e.map_inl m)).trans
      (S'.toPushout_inl hact' φ m)) (by ext x; simp)

/-- Transport a section of `S` to `S.pushout hact φ` along `S.toPushout hact φ`. -/
def Section.pushout {S : GroupExtension M E G} (σ : S.Section) (hact : InducesAction S)
    (φ : M →*[G] M') : (S.pushout hact φ).Section :=
  σ.monoidHomComp (S.toPushout hact φ) (S.pushout_rightHom_comp_toPushout hact φ)

@[simp, grind =] theorem Section.pushout_apply {S : GroupExtension M E G} (σ : S.Section)
    (hact : InducesAction S) (φ : M →*[G] M') (g : G) :
    σ.pushout hact φ g = S.toPushout hact φ (σ g) :=
  σ.monoidHomComp_apply (S.toPushout hact φ) (S.pushout_rightHom_comp_toPushout hact φ) g
end Pushout
end GroupExtension
namespace TauCeti.GroupExtension
section PullbackPushoutFactorSet
variable {G M E : Type*} [Group G] [CommGroup M] [Group E] [MulDistribMulAction G M]
  {S : GroupExtension M E G}
/-- **Factor set of a pulled-back section** equals `(factorSet σ hσ hact).comap f hsmul`. -/
theorem factorSet_pullback {G' : Type*} [Group G'] [MulDistribMulAction G' M]
    (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) (f : G' →* G)
    (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    factorSet (σ.pullback f) ((σ.pullback_one_eq_one_iff f).mpr hσ) (hact.pullback f hsmul) =
      (factorSet σ hσ hact).comap f hsmul := by ext ⟨g', h'⟩; simp

/-- **Factor set of a pushed-out section** equals `(factorSet σ hσ hact).map φ`. -/
theorem factorSet_pushout {M' : Type*} [CommGroup M'] [MulDistribMulAction G M']
    (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) (φ : M →*[G] M') :
    factorSet (σ.pushout hact φ) (by simp [hσ]) (S.inducesAction_pushout hact φ) =
      (factorSet σ hσ hact).map φ :=
  factorSet_monoidHomComp σ hσ hact (S.inducesAction_pushout hact φ) φ (S.toPushout hact φ)
    (S.toPushout_comp_inl hact φ) (S.pushout_rightHom_comp_toPushout hact φ)
end PullbackPushoutFactorSet
section PullbackPushoutCohomology
variable {G G' M M' : Type} [Group G] [Group G'] [CommGroup M] [CommGroup M']
  [MulDistribMulAction G M] [MulDistribMulAction G' M] [MulDistribMulAction G M']
  {E : Type*} [Group E] {S : GroupExtension M E G}
/-- Pulling back `S` along `f : G' →* G` applies `groupCohomology.map f _ 2` to its `H²` class. -/
theorem cohomologyClass_factorSet_pullback (σ : S.Section) (hσ : σ 1 = 1)
    (hact : S.InducesAction) (f : G' →* G) (hsmul : ∀ (g' : G') (m : M), g' • m = f g' • m) :
    (factorSet (σ.pullback f) ((σ.pullback_one_eq_one_iff f).mpr hσ)
      (hact.pullback f hsmul)).cohomologyClass = groupCohomology.map f
        (Rep.resOfMulDistribMulActionHom f hsmul) 2 (factorSet σ hσ hact).cohomologyClass := by
  rw [factorSet_pullback, FactorSet.cohomologyClass_comap]

/-- Pushing out `S` along `φ : M →*[G] M'` applies `groupCohomology.map (MonoidHom.id G) _ 2`. -/
theorem cohomologyClass_factorSet_pushout (σ : S.Section) (hσ : σ 1 = 1)
    (hact : S.InducesAction) (φ : M →*[G] M') :
    (factorSet (σ.pushout hact φ) (by simp [hσ]) (S.inducesAction_pushout hact φ)).cohomologyClass =
      groupCohomology.map (MonoidHom.id G) (Rep.ofMulDistribMulActionHom φ) 2
        (factorSet σ hσ hact).cohomologyClass := by
  rw [factorSet_pushout, FactorSet.cohomologyClass_map]
end PullbackPushoutCohomology
end TauCeti.GroupExtension
namespace GroupExtension
/-! ### Product of group extensions and geometric Baer sum -/
section ProdExt
variable {N₁ E₁ G₁ N₂ E₂ G₂ : Type*} [Group N₁] [Group E₁] [Group G₁]
  [Group N₂] [Group E₂] [Group G₂]
/-- External direct product `1 → N₁ × N₂ → E₁ × E₂ → G₁ × G₂ → 1` of two group extensions. -/
def prodExt (S₁ : GroupExtension N₁ E₁ G₁) (S₂ : GroupExtension N₂ E₂ G₂) :
    GroupExtension (N₁ × N₂) (E₁ × E₂) (G₁ × G₂) where
  inl := S₁.inl.prodMap S₂.inl
  rightHom := S₁.rightHom.prodMap S₂.rightHom
  inl_injective := S₁.inl_injective.prodMap S₂.inl_injective
  range_inl_eq_ker_rightHom := by
    ext ⟨e₁, e₂⟩
    change (∃ p : N₁ × N₂, (S₁.inl p.1, S₂.inl p.2) = (e₁, e₂)) ↔
      (S₁.rightHom e₁, S₂.rightHom e₂) = (1, 1)
    simp only [Prod.exists, Prod.mk.injEq, exists_and_left, exists_and_right]
    exact and_congr (by rw [← MonoidHom.mem_range, S₁.range_inl_eq_ker_rightHom, MonoidHom.mem_ker])
      (by rw [← MonoidHom.mem_range, S₂.range_inl_eq_ker_rightHom, MonoidHom.mem_ker])
  rightHom_surjective := S₁.rightHom_surjective.prodMap S₂.rightHom_surjective

@[simp, grind =] theorem prodExt_inl_apply (S₁ : GroupExtension N₁ E₁ G₁)
    (S₂ : GroupExtension N₂ E₂ G₂) (n : N₁ × N₂) :
    (S₁.prodExt S₂).inl n = (S₁.inl n.1, S₂.inl n.2) := rfl

@[simp, grind =] theorem prodExt_rightHom_apply (S₁ : GroupExtension N₁ E₁ G₁)
    (S₂ : GroupExtension N₂ E₂ G₂) (e : E₁ × E₂) :
    (S₁.prodExt S₂).rightHom e = (S₁.rightHom e.1, S₂.rightHom e.2) := rfl
end ProdExt
section BaerSkew
variable {G M E₁ E₂ : Type*} [Group G] [CommGroup M] [Group E₁] [Group E₂]
  (S₁ : GroupExtension M E₁ G) (S₂ : GroupExtension M E₂ G)
/-- Fiber-product subgroup `{p : E₁ × E₂ | S₁.rightHom p.1 = S₂.rightHom p.2}`. -/
def BaerPullback : Subgroup (E₁ × E₂) :=
  MonoidHom.eqLocus (S₁.rightHom.comp (MonoidHom.fst E₁ E₂))
    (S₂.rightHom.comp (MonoidHom.snd E₁ E₂))

variable {S₁ S₂} in
@[simp, grind =] theorem mem_baerPullback_iff {p : E₁ × E₂} :
    p ∈ BaerPullback S₁ S₂ ↔ S₁.rightHom p.1 = S₂.rightHom p.2 := Iff.rfl

/-- Skew-diagonal kernel homomorphism `m ↦ ⟨(S₁.inl m, S₂.inl m⁻¹), ...⟩`. -/
def baerSkewHom : M →* BaerPullback S₁ S₂ :=
  (S₁.inl.prod (S₂.inl.comp invMonoidHom)).codRestrict (BaerPullback S₁ S₂) fun _ ↦ by simp

/-- Defining expression for `GroupExtension.baerSkewHom`. -/
theorem baerSkewHom_def : baerSkewHom S₁ S₂ =
    (S₁.inl.prod (S₂.inl.comp invMonoidHom)).codRestrict (BaerPullback S₁ S₂) fun _ ↦ by simp := rfl

@[simp, grind =] theorem coe_baerSkewHom_apply (m : M) :
    (baerSkewHom S₁ S₂ m : E₁ × E₂) = (S₁.inl m, S₂.inl m⁻¹) := rfl

/-- Skew-diagonal subgroup `{(S₁.inl m, S₂.inl m⁻¹) | m : M}` inside `BaerPullback S₁ S₂`. -/
def baerSkewSubgroup : Subgroup (BaerPullback S₁ S₂) := (baerSkewHom S₁ S₂).range

variable {S₁ S₂} in
@[simp, grind =] theorem mem_baerSkewSubgroup_iff {x : BaerPullback S₁ S₂} :
    x ∈ baerSkewSubgroup S₁ S₂ ↔ ∃ m : M, baerSkewHom S₁ S₂ m = x := Iff.rfl
end BaerSkew
section BaerSum
variable {G M E₁ E₂ : Type*} [Group G] [CommGroup M] [Group E₁] [Group E₂]
  [MulDistribMulAction G M] {S₁ : GroupExtension M E₁ G} {S₂ : GroupExtension M E₂ G}
  (h₁ : InducesAction S₁) (h₂ : InducesAction S₂)
section Core
include h₁ h₂
/-- Normality of `baerSkewSubgroup S₁ S₂` when `S₁` and `S₂` induce the ambient `G`-action. -/
theorem normal_baerSkewSubgroup : (baerSkewSubgroup S₁ S₂).Normal where
  conj_mem := by
    rintro _ ⟨m, rfl⟩ ⟨⟨e₁, e₂⟩, hp⟩
    refine ⟨S₁.rightHom e₁ • m, Subtype.ext <| Prod.ext ?_ ?_⟩
    · change S₁.inl (S₁.rightHom e₁ • m) = e₁ * S₁.inl m * e₁⁻¹
      rw [← inducesAction_iff.mp h₁ e₁ m, S₁.inl_conjAct_comm]
    · have hp' : S₁.rightHom e₁ = S₂.rightHom e₂ := hp
      change S₂.inl (S₁.rightHom e₁ • m)⁻¹ = e₂ * S₂.inl m⁻¹ * e₂⁻¹
      rw [hp', ← smul_inv', ← inducesAction_iff.mp h₂ e₂ m⁻¹, S₂.inl_conjAct_comm]

/-- **Baer sum total group** `BaerPullback S₁ S₂ ⧸ {(S₁.inl m, S₂.inl m⁻¹) | m : M}`. -/
abbrev BaerSumGroup : Type _ :=
  (@QuotientGroup.con _ _ (baerSkewSubgroup S₁ S₂) (normal_baerSkewSubgroup h₁ h₂)).Quotient

/-- Quotient projection `BaerPullback S₁ S₂ →* BaerSumGroup h₁ h₂`. -/
def baerSumMk : BaerPullback S₁ S₂ →* BaerSumGroup h₁ h₂ :=
  (@QuotientGroup.con _ _ (baerSkewSubgroup S₁ S₂) (normal_baerSkewSubgroup h₁ h₂)).mk'

@[simp] theorem baerSumMk_eq_one_iff (x : BaerPullback S₁ S₂) :
    baerSumMk h₁ h₂ x = 1 ↔ x ∈ baerSkewSubgroup S₁ S₂ :=
  con_mk_eq_one_iff (normal_baerSkewSubgroup h₁ h₂) x

private theorem baerSumMk_pair_inl (m₁ m₂ : M) :
    baerSumMk h₁ h₂ ⟨(S₁.inl m₁, S₂.inl m₂), by simp⟩ =
      baerSumMk h₁ h₂ ⟨(S₁.inl (m₁ * m₂), 1), by simp⟩ := by
  symm; rw [← inv_mul_eq_one, ← map_inv, ← map_mul, baerSumMk_eq_one_iff]
  refine ⟨m₂⁻¹, Subtype.ext <| Prod.ext ?_ ?_⟩
  · change S₁.inl m₂⁻¹ = (S₁.inl (m₁ * m₂))⁻¹ * S₁.inl m₁; simp [← map_inv, ← map_mul]
  · change S₂.inl (m₂⁻¹)⁻¹ = (1 : E₂)⁻¹ * S₂.inl m₂; simp

/-- **Geometric Baer sum extension** `1 → M → BaerSumGroup h₁ h₂ → G → 1`. -/
def baerSum : GroupExtension M (BaerSumGroup h₁ h₂) G where
  inl := (baerSumMk h₁ h₂).comp
    ((S₁.inl.prod 1).codRestrict (BaerPullback S₁ S₂) fun _ ↦ by simp)
  rightHom := Con.lift _
    (S₁.rightHom.comp ((MonoidHom.fst E₁ E₂).comp (BaerPullback S₁ S₂).subtype)) <| by
      rw [con_le_ker_iff]; rintro _ ⟨m, rfl⟩; simp [MonoidHom.mem_ker]
  inl_injective m₁ m₂ h := by
    rw [← mul_inv_eq_one] at h ⊢
    obtain ⟨m, hm⟩ := (baerSumMk_eq_one_iff h₁ h₂ _).mp (by rwa [← map_inv, ← map_mul] at h)
    have hsnd : S₂.inl m⁻¹ = 1 := congrArg (fun y : BaerPullback S₁ S₂ ↦ y.val.2) hm
    obtain rfl : m = 1 := inv_eq_one.mp (S₂.inl_injective (hsnd.trans (map_one S₂.inl).symm))
    exact S₁.inl_injective (by simpa using (congrArg (fun y : BaerPullback S₁ S₂ ↦
      y.val.1) hm).symm)
  range_inl_eq_ker_rightHom := by
    ext q; refine Con.induction_on q fun ⟨⟨e₁, e₂⟩, hp⟩ ↦ ?_
    change (∃ m, baerSumMk h₁ h₂ ⟨(S₁.inl m, 1), _⟩ = baerSumMk h₁ h₂ ⟨(e₁, e₂), hp⟩) ↔
      S₁.rightHom e₁ = 1
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun he₁ ↦ ?_⟩
    · obtain ⟨n, hn⟩ : (⟨(S₁.inl m, 1), by simp⟩ : BaerPullback S₁ S₂)⁻¹ * ⟨(e₁, e₂), hp⟩ ∈
          baerSkewSubgroup S₁ S₂ := by
        rw [← baerSumMk_eq_one_iff h₁ h₂, map_mul, map_inv, hm, inv_mul_cancel]
      have he₁ : (S₁.inl m)⁻¹ * e₁ = S₁.inl n :=
        (congrArg (fun y : BaerPullback S₁ S₂ ↦ y.val.1) hn).symm
      rw [inv_mul_eq_iff_eq_mul.mp he₁, map_mul, S₁.rightHom_inl, S₁.rightHom_inl, mul_one]
    · obtain ⟨m₁, rfl⟩ : e₁ ∈ S₁.inl.range := S₁.range_inl_eq_ker_rightHom ▸ he₁
      obtain ⟨m₂, rfl⟩ : e₂ ∈ S₂.inl.range := S₂.range_inl_eq_ker_rightHom ▸ hp.symm.trans he₁
      exact ⟨m₁ * m₂, (baerSumMk_pair_inl h₁ h₂ m₁ m₂).symm⟩
  rightHom_surjective g :=
    let ⟨e₁, he₁⟩ := S₁.rightHom_surjective g; let ⟨e₂, he₂⟩ := S₂.rightHom_surjective g
    ⟨baerSumMk h₁ h₂ ⟨(e₁, e₂), he₁.trans he₂.symm⟩, he₁⟩

@[simp, grind =] theorem baerSum_inl_apply (m : M) :
    (baerSum h₁ h₂).inl m = baerSumMk h₁ h₂ ⟨(S₁.inl m, 1), by simp⟩ := rfl

@[simp, grind =] theorem baerSum_rightHom_mk (x : BaerPullback S₁ S₂) :
    (baerSum h₁ h₂).rightHom (baerSumMk h₁ h₂ x) = S₁.rightHom x.val.1 := rfl

@[simp] theorem baerSumMk_inl_inl (m₁ m₂ : M) :
    baerSumMk h₁ h₂ ⟨(S₁.inl m₁, S₂.inl m₂), by simp⟩ = (baerSum h₁ h₂).inl (m₁ * m₂) :=
  baerSumMk_pair_inl h₁ h₂ m₁ m₂

/-- The geometric Baer sum `baerSum h₁ h₂` induces the ambient `G`-action on `M`. -/
theorem inducesAction_baerSum : InducesAction (baerSum h₁ h₂) := by
  rw [inducesAction_iff]; intro q m; refine Con.induction_on q fun ⟨⟨e₁, e₂⟩, hp⟩ ↦ ?_
  apply (baerSum h₁ h₂).inl_injective; rw [(baerSum h₁ h₂).inl_conjAct_comm]
  change baerSumMk h₁ h₂ ⟨(e₁, e₂), hp⟩ * baerSumMk h₁ h₂ ⟨(S₁.inl m, 1), _⟩ *
      (baerSumMk h₁ h₂ ⟨(e₁, e₂), hp⟩)⁻¹ =
    baerSumMk h₁ h₂ ⟨(S₁.inl (S₁.rightHom e₁ • m), 1), _⟩
  rw [← map_mul, ← map_inv, ← map_mul]; congr 1; apply Subtype.ext; refine Prod.ext ?_ (by simp)
  change e₁ * S₁.inl m * e₁⁻¹ = S₁.inl (S₁.rightHom e₁ • m)
  rw [← inducesAction_iff.mp h₁ e₁ m, S₁.inl_conjAct_comm]

/-- Section `g ↦ ⟦(σ₁ g, σ₂ g)⟧` of `baerSum h₁ h₂` induced by sections of `S₁` and `S₂`. -/
def baerSumSection (σ₁ : S₁.Section) (σ₂ : S₂.Section) : (baerSum h₁ h₂).Section :=
  ⟨fun g ↦ baerSumMk h₁ h₂ ⟨(σ₁ g, σ₂ g), by simp⟩, fun g ↦ σ₁.rightHom_section g⟩

@[simp, grind =] theorem baerSumSection_apply (σ₁ : S₁.Section) (σ₂ : S₂.Section) (g : G) :
    baerSumSection h₁ h₂ σ₁ σ₂ g = baerSumMk h₁ h₂ ⟨(σ₁ g, σ₂ g), by simp⟩ := rfl

/-- `baerSumSection` preserves normalization at `1`. -/
theorem baerSumSection_one {σ₁ : S₁.Section} {σ₂ : S₂.Section} (hσ₁ : σ₁ 1 = 1) (hσ₂ : σ₂ 1 = 1) :
    baerSumSection h₁ h₂ σ₁ σ₂ 1 = 1 :=
  (congrArg (baerSumMk h₁ h₂) (Subtype.ext (Prod.ext hσ₁ hσ₂))).trans (map_one _)

/-- Pulling back `S₁.prodExt S₂` along the diagonal induces the `G`-action on `M × M`. -/
theorem inducesAction_pullback_prodExt_diag :
    InducesAction ((S₁.prodExt S₂).pullback ((MonoidHom.id G).prod (MonoidHom.id G))) := by
  rw [inducesAction_iff]; intro ⟨⟨g, ⟨e₁, e₂⟩⟩, hg⟩ ⟨m₁, m₂⟩
  have hg' := ((S₁.prodExt S₂).mem_pullbackSubgroup ((MonoidHom.id G).prod (MonoidHom.id G))).1 hg
  have hg₁ : S₁.rightHom e₁ = g := (congrArg Prod.fst hg').symm
  have hg₂ : S₂.rightHom e₂ = g := (congrArg Prod.snd hg').symm
  apply ((S₁.prodExt S₂).pullback ((MonoidHom.id G).prod (MonoidHom.id G))).inl_injective
  rw [GroupExtension.inl_conjAct_comm]; apply Subtype.ext
  simp only [coe_pullback_inl, pullback_rightHom_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · exact (S₁.inl_conjAct_comm.symm.trans (congrArg S₁.inl (inducesAction_iff.mp h₁ e₁ m₁))).trans
      (congrArg (fun x ↦ S₁.inl (x • m₁)) hg₁)
  · exact (S₂.inl_conjAct_comm.symm.trans (congrArg S₂.inl (inducesAction_iff.mp h₂ e₂ m₂))).trans
      (congrArg (fun x ↦ S₂.inl (x • m₂)) hg₂)

/-- **Universal presentation of the Baer sum** via diagonal pullback followed by `mul` pushout. -/
def baerSumViaPushout : GroupExtension M
    (((S₁.prodExt S₂).pullback ((MonoidHom.id G).prod (MonoidHom.id G))).PushoutGroup
      (inducesAction_pullback_prodExt_diag h₁ h₂) (MulDistribMulActionHom.mul G M)) G :=
  ((S₁.prodExt S₂).pullback ((MonoidHom.id G).prod (MonoidHom.id G))).pushout
    (inducesAction_pullback_prodExt_diag h₁ h₂) (MulDistribMulActionHom.mul G M)

/-- **Canonical equivalence between `baerSumViaPushout h₁ h₂` and `baerSum h₁ h₂`**. -/
noncomputable def baerSumViaPushoutEquiv : (baerSumViaPushout h₁ h₂).Equiv (baerSum h₁ h₂) :=
  ((S₁.prodExt S₂).pullback ((MonoidHom.id G).prod (MonoidHom.id G))).pushoutEquivOfHom
    (inducesAction_pullback_prodExt_diag h₁ h₂) (MulDistribMulActionHom.mul G M)
    (baerSum h₁ h₂) (inducesAction_baerSum h₁ h₂)
    ((baerSumMk h₁ h₂).comp
      (((S₁.prodExt S₂).pullbackSnd ((MonoidHom.id G).prod (MonoidHom.id G))).codRestrict
        (BaerPullback S₁ S₂) fun x ↦ by
          have hx := ((S₁.prodExt S₂).mem_pullbackSubgroup
            ((MonoidHom.id G).prod (MonoidHom.id G))).1 x.property
          simpa using (congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx)))
    (MonoidHom.ext fun ⟨m₁, m₂⟩ ↦ by
      have h : ((S₁.prodExt S₂).pullbackSnd ((MonoidHom.id G).prod (MonoidHom.id G)))
          (((S₁.prodExt S₂).pullback ((MonoidHom.id G).prod (MonoidHom.id G))).inl (m₁, m₂)) =
          (S₁.inl m₁, S₂.inl m₂) := by simp
      exact (congrArg (baerSumMk h₁ h₂) (Subtype.ext h)).trans (baerSumMk_inl_inl h₁ h₂ m₁ m₂))
    (MonoidHom.ext fun x ↦ by
      have hx := ((S₁.prodExt S₂).mem_pullbackSubgroup
        ((MonoidHom.id G).prod (MonoidHom.id G))).1 x.property
      simpa using (congrArg Prod.fst hx).symm)
end Core
/-- Congruence of `baerSum` across equivalences of group extensions. -/
noncomputable def baerSumCongr {E₁' E₂' : Type*} [Group E₁'] [Group E₂']
    {S₁' : GroupExtension M E₁' G} {S₂' : GroupExtension M E₂' G}
    (h₁' : InducesAction S₁') (h₂' : InducesAction S₂') (e₁ : S₁.Equiv S₁') (e₂ : S₂.Equiv S₂') :
    (baerSum h₁ h₂).Equiv (baerSum h₁' h₂') :=
  let φP : BaerPullback S₁ S₂ →* BaerPullback S₁' S₂' :=
    ((e₁.toMulEquiv.toMonoidHom.prodMap e₂.toMulEquiv.toMonoidHom).comp
      (BaerPullback S₁ S₂).subtype).codRestrict (BaerPullback S₁' S₂') fun x ↦ by
        change S₁'.rightHom (e₁ x.val.1) = S₂'.rightHom (e₂ x.val.2)
        rw [e₁.rightHom_map, e₂.rightHom_map]; exact x.property
  Equiv.ofMonoidHom
    (Con.lift _ ((baerSumMk h₁' h₂').comp φP) <| by
      rw [con_le_ker_iff]; rintro _ ⟨m, rfl⟩; rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      have hskew : φP (baerSkewHom S₁ S₂ m) = baerSkewHom S₁' S₂' m :=
        Subtype.ext (Prod.ext (e₁.map_inl m) (e₂.map_inl m⁻¹))
      rw [hskew, baerSumMk_eq_one_iff]; exact ⟨m, rfl⟩)
    (MonoidHom.ext fun m ↦ congrArg (baerSumMk h₁' h₂') (Subtype.ext (Prod.ext (e₁.map_inl m)
      (map_one e₂))))
    (MonoidHom.ext fun q ↦ Con.induction_on q fun x ↦ e₁.rightHom_map x.val.1)
end BaerSum
end GroupExtension
namespace TauCeti.GroupExtension
/-- **Factor-set product theorem**: `factorSet (baerSumSection ...)` is the pointwise product. -/
theorem factorSet_baerSumSection {G M E₁ E₂ : Type*} [Group G] [CommGroup M] [Group E₁] [Group E₂]
    [MulDistribMulAction G M] {S₁ : GroupExtension M E₁ G} {S₂ : GroupExtension M E₂ G}
    (h₁ : S₁.InducesAction) (h₂ : S₂.InducesAction) (σ₁ : S₁.Section) (σ₂ : S₂.Section)
    (hσ₁ : σ₁ 1 = 1) (hσ₂ : σ₂ 1 = 1) :
    factorSet (_root_.GroupExtension.baerSumSection h₁ h₂ σ₁ σ₂)
      (_root_.GroupExtension.baerSumSection_one h₁ h₂ hσ₁ hσ₂)
      (_root_.GroupExtension.inducesAction_baerSum h₁ h₂) =
      factorSet σ₁ hσ₁ h₁ * factorSet σ₂ hσ₂ h₂ := by
  ext ⟨g, k⟩; apply (_root_.GroupExtension.baerSum h₁ h₂).inl_injective
  rw [inl_factorSet, FactorSet.mul_apply, ← _root_.GroupExtension.baerSumMk_inl_inl h₁ h₂]
  simp only [_root_.GroupExtension.baerSumSection_apply, ← map_inv, ← map_mul]
  exact congrArg (_root_.GroupExtension.baerSumMk h₁ h₂)
    (Subtype.ext (Prod.ext (inl_factorSet σ₁ hσ₁ h₁ g k).symm (inl_factorSet σ₂ hσ₂ h₂ g k).symm))

/-- In $H^2(G, M)$, the cohomology class of `baerSum h₁ h₂` is the sum of the two classes. -/
theorem cohomologyClass_factorSet_baerSumSection {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] {E₁ E₂ : Type*} [Group E₁] [Group E₂] {S₁ : GroupExtension M E₁ G}
    {S₂ : GroupExtension M E₂ G} (h₁ : S₁.InducesAction) (h₂ : S₂.InducesAction) (σ₁ : S₁.Section)
    (σ₂ : S₂.Section) (hσ₁ : σ₁ 1 = 1) (hσ₂ : σ₂ 1 = 1) :
    (factorSet (_root_.GroupExtension.baerSumSection h₁ h₂ σ₁ σ₂)
      (_root_.GroupExtension.baerSumSection_one h₁ h₂ hσ₁ hσ₂)
      (_root_.GroupExtension.inducesAction_baerSum h₁ h₂)).cohomologyClass =
      (factorSet σ₁ hσ₁ h₁).cohomologyClass + (factorSet σ₂ hσ₂ h₂).cohomologyClass := by
  rw [factorSet_baerSumSection, FactorSet.cohomologyClass_mul]
end TauCeti.GroupExtension
open scoped IsMulCommutative in
/-- The group extension associated to `M ⋊[MulDistribMulAction.toMulAut G M] G` induces the
ambient `MulDistribMulAction G M` on its commutative kernel `M`. -/
theorem SemidirectProduct.inducesAction_toGroupExtension {G M : Type*} [Group G] [Group M]
    [IsMulCommutative M] [MulDistribMulAction G M] :
    GroupExtension.InducesAction
      (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G M)) := by
  rw [GroupExtension.inducesAction_iff]; intro x m
  apply (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G M)).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  ext <;> simp [SemidirectProduct.toGroupExtension_inl, SemidirectProduct.toGroupExtension_rightHom,
    mul_comm x.left, mul_assoc]
namespace GroupExtension
open TauCeti TauCeti.GroupExtension _root_.groupCohomology
/-! ### Equivalence classes of abelian extensions and isomorphism with $H^2(G, M)$ -/
section ExtClass
variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- Bundled group extension `1 → M → E → G → 1` with `E : Type` inducing the ambient `G`-action. -/
structure AbelianExtension : Type 1 where
  /-- Underlying total group of the extension. -/
  Carrier : Type
  /-- Group instance on `Carrier`. -/
  [instGroup : Group Carrier]
  /-- Underlying `GroupExtension` bundled with its `InducesAction` witness. -/
  extension : {S : GroupExtension M Carrier G // InducesAction S}
attribute [instance] AbelianExtension.instGroup
/-- Equivalence relation `Nonempty (S₁.Equiv S₂)` on `AbelianExtension G M`. -/
def AbelianExtension.equivSetoid : Setoid (AbelianExtension G M) :=
  ⟨fun X Y ↦ Nonempty (X.extension.val.Equiv Y.extension.val),
    ⟨fun X ↦ ⟨Equiv.refl X.extension.val⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩

/-- **Equivalence classes $\mathrm{Ext}_{\mathrm{grp}}(G, M)$ of abelian group extensions**. -/
def ExtClass : Type 1 := Quotient (AbelianExtension.equivSetoid G M)
variable {G M}
/-- Equivalence class `[S] ∈ ExtClass G M` of an extension `S` with `hact : InducesAction S`. -/
def ExtClass.mk {E : Type} [Group E] (S : GroupExtension M E G) (hact : InducesAction S) :
    ExtClass G M := Quotient.mk (AbelianExtension.equivSetoid G M) ⟨E, ⟨S, hact⟩⟩

@[simp, grind =] theorem ExtClass.mk_eq_mk_iff {E₁ E₂ : Type} [Group E₁] [Group E₂]
    (S₁ : GroupExtension M E₁ G) (S₂ : GroupExtension M E₂ G)
    (h₁ : InducesAction S₁) (h₂ : InducesAction S₂) :
    ExtClass.mk S₁ h₁ = ExtClass.mk S₂ h₂ ↔ Nonempty (S₁.Equiv S₂) := Quotient.eq

/-- Zero of `ExtClass G M` is the class of `SemidirectProduct.toGroupExtension`. -/
instance ExtClass.instZero : Zero (ExtClass G M) :=
  ⟨ExtClass.mk (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G M))
    SemidirectProduct.inducesAction_toGroupExtension⟩

/-- Unfolding of `0 : ExtClass G M` as the class of `SemidirectProduct.toGroupExtension`. -/
theorem ExtClass.zero_def : (0 : ExtClass G M) =
    ExtClass.mk (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G M))
      SemidirectProduct.inducesAction_toGroupExtension := rfl

/-- Geometric Baer sum addition on `ExtClass G M`. -/
noncomputable instance ExtClass.instAdd : Add (ExtClass G M) :=
  ⟨Quotient.map₂ (fun X Y ↦ ⟨_, ⟨baerSum X.extension.property Y.extension.property,
    inducesAction_baerSum X.extension.property Y.extension.property⟩⟩)
    fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨baerSumCongr _ _ _ _ e₁ e₂⟩⟩

/-- Geometric negation on `ExtClass G M` via pushout along `m ↦ m⁻¹`. -/
noncomputable instance ExtClass.instNeg : Neg (ExtClass G M) :=
  ⟨Quotient.map (fun X ↦ ⟨_,
    ⟨X.extension.val.pushout X.extension.property (MulDistribMulActionHom.inv G M),
    X.extension.val.inducesAction_pushout X.extension.property (MulDistribMulActionHom.inv G M)⟩⟩)
    fun _ _ ⟨e⟩ ↦ ⟨pushoutCongr _ _ _ e⟩⟩

@[simp] theorem ExtClass.mk_add_mk {E₁ E₂ : Type} [Group E₁] [Group E₂]
    (S₁ : GroupExtension M E₁ G) (S₂ : GroupExtension M E₂ G)
    (h₁ : InducesAction S₁) (h₂ : InducesAction S₂) :
    ExtClass.mk S₁ h₁ + ExtClass.mk S₂ h₂ =
      ExtClass.mk (baerSum h₁ h₂) (inducesAction_baerSum h₁ h₂) := rfl

@[simp] theorem ExtClass.neg_mk {E : Type} [Group E] (S : GroupExtension M E G)
    (hact : InducesAction S) :
    -ExtClass.mk S hact = ExtClass.mk (S.pushout hact (MulDistribMulActionHom.inv G M))
      (S.inducesAction_pushout hact (MulDistribMulActionHom.inv G M)) := rfl

/-- **Splitting characterization**: `[S] = 0` in `ExtClass G M` iff `S` admits a splitting. -/
@[simp] theorem ExtClass.mk_eq_zero_iff {E : Type} [Group E] (S : GroupExtension M E G)
    (hact : InducesAction S) : ExtClass.mk S hact = 0 ↔ Nonempty S.Splitting := by
  rw [ExtClass.zero_def, ExtClass.mk_eq_mk_iff]
  refine ⟨fun ⟨e⟩ ↦ e.symm.nonempty_splitting_iff.mp
    ⟨SemidirectProduct.inr_splitting (MulDistribMulAction.toMulAut G M)⟩, fun ⟨s⟩ ↦ ?_⟩
  have hs : s.conjAct = MulDistribMulAction.toMulAut G M := by
    ext g m; exact (inducesAction_iff.mp hact (s g) m).trans (by rw [s.rightHom_splitting]; rfl)
  exact ⟨hs ▸ s.semidirectProductToGroupExtensionEquiv.symm⟩

variable (G M) in
/-- Bijection between `ExtClass G M` and $H^2(G, M)$ underlying `extClassAddEquivH2`. -/
noncomputable def extClassEquivH2 : ExtClass G M ≃ H2 (Rep.ofMulDistribMulAction G M) :=
  _root_.Equiv.ofBijective
    (Quotient.lift (fun X : AbelianExtension G M ↦
      (factorSet (normalizeSection X.extension.val.surjInvRightHom) (normalizeSection_one _)
        X.extension.property).cohomologyClass)
      fun _ _ hXY ↦ (nonempty_equiv_iff_cohomologyClass_factorSet_eq _ _ _ _ _ _).mp hXY)
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun _ _ h ↦ Quotient.sound
      ((nonempty_equiv_iff_cohomologyClass_factorSet_eq _ _ _ _ _ _).mpr h),
      fun c ↦ let ⟨α, hα⟩ := FactorSet.exists_cohomologyClass_eq c
        ⟨ExtClass.mk α.groupExtension α.inducesAction_groupExtension,
          (cohomologyClass_factorSet_eq _ α.canonicalSection _ α.canonicalSection_one
            α.inducesAction_groupExtension).trans
            ((congrArg FactorSet.cohomologyClass (factorSet_canonicalSection α)).trans hα)⟩⟩

private theorem extClassEquivH2_zero : extClassEquivH2 G M 0 = 0 := by
  let s := SemidirectProduct.inr_splitting (MulDistribMulAction.toMulAut G M)
  have hact := SemidirectProduct.inducesAction_toGroupExtension (G := G) (M := M)
  have hfac : factorSet s.toSection (map_one s) hact = 1 := FactorSet.ext fun ⟨g, h⟩ ↦
    (SemidirectProduct.toGroupExtension _).inl_injective <| by
      rw [inl_factorSet]; simp [Splitting.toSection_apply, ← map_mul]
  exact (cohomologyClass_factorSet_eq _ s.toSection _ (map_one s) hact).trans
    (by rw [hfac, FactorSet.cohomologyClass_one])

private theorem extClassEquivH2_add (x y : ExtClass G M) :
    extClassEquivH2 G M (x + y) = extClassEquivH2 G M x + extClassEquivH2 G M y :=
  Quotient.inductionOn₂ x y fun X Y ↦
    let σX := normalizeSection X.extension.val.surjInvRightHom
    let σY := normalizeSection Y.extension.val.surjInvRightHom
    (cohomologyClass_factorSet_eq _
      (baerSumSection X.extension.property Y.extension.property σX σY) _
      (baerSumSection_one _ _ (normalizeSection_one _) (normalizeSection_one _))
      (inducesAction_baerSum X.extension.property Y.extension.property)).trans
      (cohomologyClass_factorSet_baerSumSection X.extension.property Y.extension.property σX σY
        (normalizeSection_one _) (normalizeSection_one _))

private theorem extClassEquivH2_neg (x : ExtClass G M) :
    extClassEquivH2 G M (-x) = -extClassEquivH2 G M x :=
  Quotient.inductionOn x fun X ↦ by
    set σX := normalizeSection X.extension.val.surjInvRightHom
    set α := factorSet σX (normalizeSection_one _) X.extension.property
    refine (cohomologyClass_factorSet_eq _ (σX.pushout X.extension.property _) _ (by simp
      [σX]) _).trans ?_
    rw [factorSet_pushout σX (normalizeSection_one _) X.extension.property _,
      show α.map (MulDistribMulActionHom.inv G M) = α⁻¹ by ext; simp]
    exact FactorSet.cohomologyClass_inv α

/-- **Genuine geometric Baer sum `AddCommGroup` structure on `ExtClass G M`**. -/
noncomputable instance ExtClass.instAddCommGroup : AddCommGroup (ExtClass G M) where
  add_assoc _ _ _ := (extClassEquivH2 _ _).injective (by simp [extClassEquivH2_add, add_assoc])
  zero_add _ := (extClassEquivH2 _ _).injective (by
    simp [extClassEquivH2_add, extClassEquivH2_zero])
  add_zero _ := (extClassEquivH2 _ _).injective (by
    simp [extClassEquivH2_add, extClassEquivH2_zero])
  neg_add_cancel _ := (extClassEquivH2 _ _).injective (by
    simp [extClassEquivH2_add, extClassEquivH2_neg, extClassEquivH2_zero])
  add_comm _ _ := (extClassEquivH2 _ _).injective (by simp [extClassEquivH2_add, add_comm])
  nsmul := nsmulRec; zsmul := zsmulRec

variable (G M) in
/-- **Canonical additive isomorphism $\mathrm{Ext}_{\mathrm{grp}}(G, M) \simeq_+ H^2(G, M)$**. -/
noncomputable def extClassAddEquivH2 : ExtClass G M ≃+ H2 (Rep.ofMulDistribMulAction G M) :=
  { extClassEquivH2 G M with map_add' := by exact extClassEquivH2_add }

@[simp, grind =] theorem extClassAddEquivH2_mk {E : Type} [Group E] (S : GroupExtension M E G)
    (hact : InducesAction S) : extClassAddEquivH2 G M (ExtClass.mk S hact) =
      (factorSet (normalizeSection S.surjInvRightHom) (normalizeSection_one _)
        hact).cohomologyClass := rfl

/-- Evaluating `extClassAddEquivH2` on `[S]` agrees with any normalized section `σ` of `S`. -/
theorem extClassAddEquivH2_mk_of_section {E : Type} [Group E] (S : GroupExtension M E G)
    (hact : InducesAction S) (σ : S.Section) (hσ : σ 1 = 1) :
    extClassAddEquivH2 G M (ExtClass.mk S hact) = (factorSet σ hσ hact).cohomologyClass :=
  cohomologyClass_factorSet_eq _ σ (normalizeSection_one _) hσ hact

@[simp, grind =] theorem extClassAddEquivH2_symm_cohomologyClass (α : FactorSet G M) :
    (extClassAddEquivH2 G M).symm α.cohomologyClass =
      ExtClass.mk α.groupExtension α.inducesAction_groupExtension := by
  apply (extClassAddEquivH2 G M).injective
  rw [AddEquiv.apply_symm_apply, extClassAddEquivH2_mk_of_section _ _ α.canonicalSection
    α.canonicalSection_one, factorSet_canonicalSection]
end ExtClass
/-! ### Non-vacuity and nontrivial two-torsion witness (`ZMod 4` over `ZMod 2`) -/
section ZModFourWitness
attribute [local instance] TauCeti.trivialMulDistribMulAction
/-- `TauCeti.zmodFourExtension` induces the trivial action on its kernel. -/
theorem zmodFourExtension_inducesAction : InducesAction zmodFourExtension :=
  (inducesAction_iff_smul_eq_self (le_top.trans_eq Subgroup.center_eq_top.symm)).2
    fun _ _ ↦ trivialMulDistribMulAction_smul _ _

/-- The extension class of `TauCeti.zmodFourExtension` is nonzero. -/
theorem zmodFourExtClass_ne_zero :
    ExtClass.mk zmodFourExtension zmodFourExtension_inducesAction ≠ 0 := by
  rw [Ne, ExtClass.mk_eq_zero_iff, not_nonempty_iff]; exact isEmpty_splitting_zmodFourExtension

/-- The geometric Baer sum of `TauCeti.zmodFourExtension` with itself vanishes in `ExtClass`. -/
theorem zmodFourExtClass_add_self :
    ExtClass.mk zmodFourExtension zmodFourExtension_inducesAction +
      ExtClass.mk zmodFourExtension zmodFourExtension_inducesAction = 0 := by
  apply (extClassAddEquivH2 (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).injective
  rw [map_add, map_zero, extClassAddEquivH2_mk, ← FactorSet.cohomologyClass_mul]
  set α := factorSet (normalizeSection zmodFourExtension.surjInvRightHom)
    (normalizeSection_one _) zmodFourExtension_inducesAction
  have hsq : α * α = 1 := FactorSet.ext fun p ↦ by
    rw [FactorSet.mul_apply, FactorSet.one_apply]; generalize α p = m; revert m; decide
  rw [hsq, FactorSet.cohomologyClass_one]

/-- The geometric Baer sum `baerSum` of `TauCeti.zmodFourExtension` with itself splits. -/
theorem nonempty_splitting_baerSum_zmodFour :
    Nonempty (baerSum zmodFourExtension_inducesAction zmodFourExtension_inducesAction).Splitting :=
  (ExtClass.mk_eq_zero_iff _ _).mp (by rw [← ExtClass.mk_add_mk]; exact zmodFourExtClass_add_self)

/-- **Non-vacuity and $2$-torsion witness** on nontrivial `G` and `M` (`c ≠ 0` and `c + c = 0`). -/
theorem exists_nontrivial_two_torsion_extClass :
    ∃ (G M : Type) (_ : Group G) (_ : CommGroup M) (_ : MulDistribMulAction G M)
      (_ : Nontrivial G) (_ : Nontrivial M) (c : ExtClass G M), c ≠ 0 ∧ c + c = 0 :=
  ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    TauCeti.trivialMulDistribMulAction _ _, inferInstance, inferInstance,
    ExtClass.mk zmodFourExtension zmodFourExtension_inducesAction,
    zmodFourExtClass_ne_zero, zmodFourExtClass_add_self⟩
end ZModFourWitness
end GroupExtension
