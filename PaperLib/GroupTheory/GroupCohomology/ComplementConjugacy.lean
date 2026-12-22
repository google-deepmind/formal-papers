module

public import PaperLib.GroupTheory.Finite.Gaschutz.ComplementConjugacy
public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Complement.CrossedProjection
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.GroupTheory.GroupExtension.Quotient.Action

import PaperLib.GroupTheory.GroupCohomology.BaerSum
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Abelian $H^1$ Classification of Splittings, Complement Conjugacy, and Gaschütz's Theorem

First-cohomological classification of splittings of group extensions with abelian kernel,
classification of conjugacy classes of subgroup complements of abelian normal subgroups, and the
cohomological Gaschütz and Schur–Zassenhaus complement conjugacy theorems.

## Main declarations

* `groupCohomology.instCommGroupSubtypeIsMulCocycle₁`, `groupCohomology.mulCoboundary₁Subgroup`,
  `groupCohomology.quotientMulCoboundary₁AddEquivH1`,
  `TauCeti.GroupExtension.sectionDiff_div_sectionDiff`,
  `GroupExtension.Splitting.toMulCocycle₁`, `GroupExtension.Splitting.ofMulCocycle₁`,
  `GroupExtension.Splitting.toMulCocycle₁_div_toMulCocycle₁`,
  `GroupExtension.Splitting.mulCocycle₁Equiv`, `GroupExtension.Splitting.torsorMulCocycle₁`,
  `GroupExtension.conj_splitting_iff_sectionDiff_eq`,
  `GroupExtension.isConj_iff_isMulCoboundary₁_div`,
  `GroupExtension.Splitting.conjClassesEquivH1`, `GroupExtension.addActionH1ConjClasses`,
  `GroupExtension.addTorsorH1ConjClasses`, `SemidirectProduct.conjClassesEquivH1`.
* `Subgroup.IsComplement'.exists_conjAct_smul_eq_iff`, `Subgroup.ComplementConjClasses`,
  `Subgroup.quotientExtension_isConj_iff_exists_mem_conjAct_smul_eq`,
  `Subgroup.IsComplement'.conjAct_smul_eq_iff_div_crossedProjection_eq`,
  `Subgroup.IsComplement'.exists_mem_conjAct_smul_iff_isMulCoboundary₁_div_crossedProjection`,
  `Subgroup.IsComplement'.complementConjClassesEquivH1`.
* `Subgroup.IsComplement'.exists_mem_conjAct_smul_eq_of_coprime_index`,
  `Subgroup.exists_isComplement'_and_conj_of_coprime`,
  `Subgroup.subsingleton_groupCohomology_quotient_of_coprime`,
  `Subgroup.kleinFour_non_conjugate_complements`, `Subgroup.permFinThree_conjugate_complements`.
-/

public section
open scoped Pointwise IsMulCommutative
open CategoryTheory groupCohomology

/-! ### 1. Pointwise Group of Multiplicative $1$-Cocycles and Splitting Torsor -/
namespace groupCohomology
section MulCocycle₁Group
variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- Multiplicative $1$-cocycles `G → M` form a commutative group under pointwise operations. -/
instance instCommGroupSubtypeIsMulCocycle₁ : CommGroup {f : G → M // IsMulCocycle₁ f} where
  mul f₁ f₂ := ⟨f₁.val * f₂.val, fun g h ↦ by
    simp only [Pi.mul_apply, f₁.property g h, f₂.property g h, smul_mul']; ac_rfl⟩
  one := ⟨1, fun _ _ ↦ by simp⟩
  inv f := ⟨f.val⁻¹, fun g h ↦ by simp only [Pi.inv_apply, f.property g h, smul_inv', mul_inv_rev,
      mul_comm]⟩
  div f₁ f₂ := ⟨f₁.val / f₂.val, fun g h ↦ by
    simp only [Pi.div_apply, f₁.property g h, f₂.property g h, smul_div', div_mul_div_comm]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _); one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _); inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)
  div_eq_mul_inv _ _ := Subtype.ext (div_eq_mul_inv _ _); mul_comm _ _ := Subtype.ext (mul_comm _ _)

@[simp, grind =] theorem subtypeIsMulCocycle₁_mul_apply (f₁ f₂ : {f : G → M // IsMulCocycle₁ f})
    (g : G) : (f₁ * f₂).val g = f₁.val g * f₂.val g := (rfl)

@[simp] theorem subtypeIsMulCocycle₁_one_apply (g : G) :
    (1 : {f : G → M // IsMulCocycle₁ f}).val g = 1 := (rfl)

@[simp, grind =] theorem subtypeIsMulCocycle₁_inv_apply (f : {f : G → M // IsMulCocycle₁ f})
    (g : G) : f⁻¹.val g = (f.val g)⁻¹ := (rfl)

@[simp, grind =] theorem subtypeIsMulCocycle₁_div_apply (f₁ f₂ : {f : G → M // IsMulCocycle₁ f})
    (g : G) : (f₁ / f₂).val g = f₁.val g / f₂.val g := (rfl)

variable (G M) in
/-- Subgroup of multiplicative $1$-coboundaries inside `{f : G → M // IsMulCocycle₁ f}`. -/
def mulCoboundary₁Subgroup : Subgroup {f : G → M // IsMulCocycle₁ f} where
  carrier := {f | IsMulCoboundary₁ f.val}
  one_mem' := ⟨1, fun _ ↦ by simp⟩
  mul_mem' := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
    ⟨m₁ * m₂, fun g ↦ by rw [smul_mul', mul_div_mul_comm, hm₁ g, hm₂ g]; rfl⟩
  inv_mem' := fun ⟨m, hm⟩ ↦ ⟨m⁻¹, fun g ↦ by
    change g • m⁻¹ / m⁻¹ = (_)⁻¹
    rw [← hm g, smul_inv', div_eq_mul_inv, div_eq_mul_inv, mul_inv]⟩

variable (G M) in
/-- Underlying carrier set of `groupCohomology.mulCoboundary₁Subgroup`. -/
theorem mulCoboundary₁Subgroup_def :
    (mulCoboundary₁Subgroup G M : Set {f : G → M // IsMulCocycle₁ f}) =
      {f | IsMulCoboundary₁ f.val} := (rfl)

@[simp, grind =] theorem mem_mulCoboundary₁Subgroup_iff {f : {f : G → M // IsMulCocycle₁ f}} :
    f ∈ mulCoboundary₁Subgroup G M ↔ IsMulCoboundary₁ f.val := Iff.rfl
end MulCocycle₁Group
section MulCocycle₁QuotientH1
variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]
private noncomputable def mulCocycle₁ToH1Hom :
    {f : G → M // IsMulCocycle₁ f} →* Multiplicative (H1 (Rep.ofMulDistribMulAction G M)) where
  toFun f := Multiplicative.ofAdd
    (H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ f.property))
  map_one' := by
    rw [show cocyclesOfIsMulCocycle₁ (1 : {f : G → M // IsMulCocycle₁ f}).property = 0 by ext; rfl,
      map_zero, ofAdd_zero]
  map_mul' f₁ f₂ := by
    rw [show cocyclesOfIsMulCocycle₁ (f₁ * f₂).property =
      cocyclesOfIsMulCocycle₁ f₁.property +
          cocyclesOfIsMulCocycle₁ f₂.property by ext; rfl, map_add, ofAdd_add]

private noncomputable def quotientMulCoboundary₁MulEquiv :
    ({f : G → M // IsMulCocycle₁ f} ⧸ mulCoboundary₁Subgroup G M) ≃*
      Multiplicative (H1 (Rep.ofMulDistribMulAction G M)) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (mulCoboundary₁Subgroup G M) (mulCocycle₁ToH1Hom G M) fun f hf ↦
      congrArg Multiplicative.ofAdd ((H1π_eq_zero_iff _).mpr
          (coboundariesOfIsMulCoboundary₁ hf).property))
    ⟨(injective_iff_map_eq_one _).mpr fun q ↦ QuotientGroup.induction_on q fun f hq ↦ by
        obtain ⟨x, hx⟩ := (H1π_eq_zero_iff (cocyclesOfIsMulCocycle₁ f.property)).mp
          (Multiplicative.ofAdd.injective hq)
        exact (QuotientGroup.eq_one_iff f).mpr ⟨Additive.toMul x, fun g ↦ congrFun hx g⟩,
      fun y ↦ by
        rw [← ofAdd_toAdd y]; refine H1_induction_on y.toAdd fun c ↦
          ⟨QuotientGroup.mk ⟨fun g ↦ Additive.toMul (c g),
            isMulCocycle₁_of_mem_cocycles₁ (M := M) c c.property⟩, congrArg Multiplicative.ofAdd <|
            congrArg (H1π _) (by ext; rfl)⟩⟩

/-- **Canonical additive group isomorphism $Z^1_{\mathrm{mul}}(G, M) / B^1_{\mathrm{mul}}(G, M)
\simeq_+ H^1(G, M)$**. -/
noncomputable def quotientMulCoboundary₁AddEquivH1 :
    Additive ({f : G → M // IsMulCocycle₁ f} ⧸ mulCoboundary₁Subgroup G M) ≃+
      H1 (Rep.ofMulDistribMulAction G M) where
  toFun x := ((quotientMulCoboundary₁MulEquiv G M) x.toMul).toAdd
  invFun y := Additive.ofMul ((quotientMulCoboundary₁MulEquiv G M).symm (Multiplicative.ofAdd y))
  left_inv x := congrArg Additive.ofMul
    ((quotientMulCoboundary₁MulEquiv G M).symm_apply_apply x.toMul)
  right_inv y := congrArg Multiplicative.toAdd
    ((quotientMulCoboundary₁MulEquiv G M).apply_symm_apply (Multiplicative.ofAdd y))
  map_add' x₁ x₂ := congrArg Multiplicative.toAdd
    ((quotientMulCoboundary₁MulEquiv G M).map_mul x₁.toMul x₂.toMul)

variable {G M} in
@[simp, grind =] theorem quotientMulCoboundary₁AddEquivH1_apply_mk
    (f : {f : G → M // IsMulCocycle₁ f}) :
    quotientMulCoboundary₁AddEquivH1 G M (Additive.ofMul (QuotientGroup.mk f)) =
      H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ f.property) := (rfl)

variable {G M} in
@[simp, grind =] theorem quotientMulCoboundary₁AddEquivH1_symm_H1π
    (f : {f : G → M // IsMulCocycle₁ f}) :
    (quotientMulCoboundary₁AddEquivH1 G M).symm
        (dsimp% only (H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ f.property))) =
      Additive.ofMul (QuotientGroup.mk f) :=
  (quotientMulCoboundary₁AddEquivH1 G M).symm_apply_eq.mpr
    (quotientMulCoboundary₁AddEquivH1_apply_mk f).symm
end MulCocycle₁QuotientH1
end groupCohomology
/-- Chasles identity for section differences over an arbitrary kernel group `M`:
`sectionDiff σ ρ g / sectionDiff τ ρ g = sectionDiff σ τ g`. -/
theorem TauCeti.GroupExtension.sectionDiff_div_sectionDiff {G M E : Type*} [Group G] [Group M]
    [Group E] {S : GroupExtension M E G} (σ τ ρ : S.Section) (g : G) :
    TauCeti.GroupExtension.sectionDiff σ ρ g / TauCeti.GroupExtension.sectionDiff τ ρ g =
      TauCeti.GroupExtension.sectionDiff σ τ g := S.inl_injective <| by
  rw [map_div, div_eq_mul_inv, TauCeti.GroupExtension.inl_sectionDiff,
    TauCeti.GroupExtension.inl_sectionDiff, TauCeti.GroupExtension.inl_sectionDiff]; group
namespace GroupExtension
section SplittingsPolymorphic
universe u v w
variable {G : Type u} {M : Type v} {E : Type w} [Group G] [CommGroup M] [Group E]
  [MulDistribMulAction G M] {S : GroupExtension M E G}
/-- Fixed-element conjugacy criterion for splittings: `t` equals the `S.inl m`-conjugate of `u` if
and only if `sectionDiff t.toSection u.toSection` equals `g ↦ g • m⁻¹ / m⁻¹`. -/
theorem conj_splitting_iff_sectionDiff_eq (hact : GroupExtension.InducesAction S)
    (t u : S.Splitting) (m : M) :
    (∀ g : G, t g = S.inl m * u g * (S.inl m)⁻¹) ↔
      ∀ g : G, TauCeti.GroupExtension.sectionDiff t.toSection u.toSection g = g • m⁻¹ / m⁻¹ := by
  refine forall_congr' fun g ↦ ?_
  have hrhs : S.inl (g • m⁻¹ / m⁻¹) * u g = S.inl m * u g * (S.inl m)⁻¹ := by
    rw [div_eq_mul_inv, inv_inv, mul_comm (g • m⁻¹) m, map_mul,
      GroupExtension.Section.inl_smul u.toSection hact, Splitting.toSection_apply, map_inv]; group
  have hlhs : S.inl (TauCeti.GroupExtension.sectionDiff t.toSection u.toSection g) * u g = t g := by
    rw [TauCeti.GroupExtension.inl_sectionDiff, Splitting.toSection_apply,
      Splitting.toSection_apply, inv_mul_cancel_right]
  rw [← hlhs, ← hrhs, mul_left_inj, S.inl_injective.eq_iff]

/-- Two splittings of an extension with abelian kernel inducing the ambient action are `M`-conjugate
if and only if `sectionDiff t.toSection u.toSection` is a multiplicative $1$-coboundary. -/
theorem isConj_iff_isMulCoboundary₁_div (hact : GroupExtension.InducesAction S)
    (t u : S.Splitting) :
    S.IsConj t u ↔
      IsMulCoboundary₁ (TauCeti.GroupExtension.sectionDiff t.toSection u.toSection) := by
  change (∃ m : M, (t : G → E) = fun g ↦ S.inl m * u g * (S.inl m)⁻¹) ↔
    ∃ x : M, ∀ g : G, g • x / x = TauCeti.GroupExtension.sectionDiff t.toSection u.toSection g
  simp only [funext_iff, conj_splitting_iff_sectionDiff_eq hact t u, eq_comm]
  exact (_root_.Equiv.inv M).exists_congr fun m ↦ forall_congr' fun _ ↦ by simp
namespace Splitting
/-- Twist a reference splitting `s` on the left by a multiplicative $1$-cocycle `f : G → M`,
sending `g` to `S.inl (f g) * s g`. -/
def ofMulCocycle₁ (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (f : {f : G → M // IsMulCocycle₁ f}) : S.Splitting where
  toFun g := S.inl (f.val g) * s g
  map_one' := by simp [map_one_of_isMulCocycle₁ f.property]
  map_mul' g h := by
    rw [f.property g h, mul_comm (g • f.val h) (f.val g), map_mul,
      GroupExtension.Section.inl_smul s.toSection hact, Splitting.toSection_apply, map_mul]; group
  rightInverse_rightHom g := by simp

/-- Underlying function of `GroupExtension.Splitting.ofMulCocycle₁`. -/
theorem ofMulCocycle₁_def (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (f : {f : G → M // IsMulCocycle₁ f}) :
    (s.ofMulCocycle₁ hact f : G → E) = fun g ↦ S.inl (f.val g) * s g := (rfl)

@[simp, grind =] theorem ofMulCocycle₁_apply (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (f : {f : G → M // IsMulCocycle₁ f})
    (g : G) : s.ofMulCocycle₁ hact f g = S.inl (f.val g) * s g := (rfl)

/-- The difference cocycle of a splitting `t` relative to a reference splitting `s`, given by
`TauCeti.GroupExtension.sectionDiff t.toSection s.toSection`. -/
noncomputable def toMulCocycle₁ (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (t : S.Splitting) : {f : G → M // IsMulCocycle₁ f} :=
  ⟨TauCeti.GroupExtension.sectionDiff t.toSection s.toSection, fun g h ↦ by
    rw [mul_comm (g • _) _]; apply S.inl_injective
    simp only [TauCeti.GroupExtension.inl_sectionDiff, Splitting.toSection_apply, map_mul,
      GroupExtension.Section.inl_smul s.toSection hact]; group⟩

@[simp, grind =] theorem coe_toMulCocycle₁ (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t : S.Splitting) :
    (s.toMulCocycle₁ hact t).val = TauCeti.GroupExtension.sectionDiff t.toSection s.toSection :=
        (rfl)

/-- Embedding the difference cocycle into the extension gives the quotient of the splittings. -/
@[grind =] theorem inl_toMulCocycle₁ (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t : S.Splitting) (g : G) :
    S.inl ((toMulCocycle₁ s hact t).val g) = t g * (s g)⁻¹ :=
  TauCeti.GroupExtension.inl_sectionDiff t.toSection s.toSection g

/-- Chasles identity for splitting difference cocycles:
`s.toMulCocycle₁ hact t / s.toMulCocycle₁ hact u = u.toMulCocycle₁ hact t`. -/
@[simp, grind =] theorem toMulCocycle₁_div_toMulCocycle₁ (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t u : S.Splitting) :
    s.toMulCocycle₁ hact t / s.toMulCocycle₁ hact u = u.toMulCocycle₁ hact t :=
  Subtype.ext (funext (TauCeti.GroupExtension.sectionDiff_div_sectionDiff
    t.toSection u.toSection s.toSection))

@[simp] theorem toMulCocycle₁_self (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) : s.toMulCocycle₁ hact s = 1 := by
  ext; exact S.inl_injective (by simp)

@[simp] theorem ofMulCocycle₁_one (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) : s.ofMulCocycle₁ hact 1 = s :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem ofMulCocycle₁_mul (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (f₁ f₂ : {f : G → M // IsMulCocycle₁ f}) :
    (s.ofMulCocycle₁ hact f₂).ofMulCocycle₁ hact f₁ = s.ofMulCocycle₁ hact (f₁ * f₂) :=
  DFunLike.ext _ _ fun g ↦ by simp [mul_assoc]

@[simp] theorem ofMulCocycle₁_toMulCocycle₁ (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t : S.Splitting) :
    s.ofMulCocycle₁ hact (s.toMulCocycle₁ hact t) = t := DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem toMulCocycle₁_ofMulCocycle₁ (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (f : {f : G → M // IsMulCocycle₁ f}) :
    s.toMulCocycle₁ hact (s.ofMulCocycle₁ hact f) = f := by
  ext g; exact S.inl_injective (by simp)

/-- Equivalence between splittings of `S` and multiplicative $1$-cocycles `G → M` relative to a
reference splitting `s`. -/
noncomputable def mulCocycle₁Equiv (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    S.Splitting ≃ {f : G → M // IsMulCocycle₁ f} := ⟨s.toMulCocycle₁ hact, s.ofMulCocycle₁ hact,
  s.ofMulCocycle₁_toMulCocycle₁ hact, s.toMulCocycle₁_ofMulCocycle₁ hact⟩

/-- Underlying forward map of `GroupExtension.Splitting.mulCocycle₁Equiv`. -/
theorem mulCocycle₁Equiv_def (s : S.Splitting) (hact : GroupExtension.InducesAction S) :
    ⇑(s.mulCocycle₁Equiv hact) = s.toMulCocycle₁ hact := (rfl)

@[simp, grind =] theorem mulCocycle₁Equiv_apply (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t : S.Splitting) :
    s.mulCocycle₁Equiv hact t = s.toMulCocycle₁ hact t := (rfl)

@[simp, grind =] theorem mulCocycle₁Equiv_symm_apply (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (f : {f : G → M // IsMulCocycle₁ f}) :
    (s.mulCocycle₁Equiv hact).symm f = s.ofMulCocycle₁ hact f := (rfl)

/-- Fixed-element conjugacy criterion in terms of difference cocycles relative to `s`. -/
theorem conj_splitting_iff_toMulCocycle₁_div_eq (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t u : S.Splitting) (m : M) :
    (∀ g : G, t g = S.inl m * u g * (S.inl m)⁻¹) ↔
      ∀ g : G, (s.toMulCocycle₁ hact t).val g / (s.toMulCocycle₁ hact u).val g = g • m⁻¹ / m⁻¹ := by
  rw [conj_splitting_iff_sectionDiff_eq hact t u m]
  exact forall_congr' fun g ↦ by
    rw [← subtypeIsMulCocycle₁_div_apply, toMulCocycle₁_div_toMulCocycle₁, coe_toMulCocycle₁]

/-- Two splittings are `M`-conjugate if and only if the pointwise ratio of their difference
cocycles relative to `s` is a multiplicative $1$-coboundary. -/
theorem isConj_iff_isMulCoboundary₁_toMulCocycle₁_div (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t u : S.Splitting) :
    S.IsConj t u ↔
      IsMulCoboundary₁ (fun g ↦ (s.toMulCocycle₁ hact t).val g /
          (s.toMulCocycle₁ hact u).val g) := by
  rw [isConj_iff_isMulCoboundary₁_div hact t u,
    show (fun g ↦ (s.toMulCocycle₁ hact t).val g / (s.toMulCocycle₁ hact u).val g) =
      (s.toMulCocycle₁ hact t / s.toMulCocycle₁ hact u).val from rfl,
    toMulCocycle₁_div_toMulCocycle₁, coe_toMulCocycle₁]

/-- Left multiplicative action of `{f : G → M // IsMulCocycle₁ f}` on `S.Splitting` by twisting on
the left via `ofMulCocycle₁`. -/
@[expose, instance_reducible] def mulActionMulCocycle₁
    (hact : GroupExtension.InducesAction S) :
    MulAction {f : G → M // IsMulCocycle₁ f} S.Splitting where
  smul f s := s.ofMulCocycle₁ hact f; one_smul s := s.ofMulCocycle₁_one hact
  mul_smul f₁ f₂ s := (s.ofMulCocycle₁_mul hact f₁ f₂).symm

@[simp, grind =] theorem smul_splitting_eq (hact : GroupExtension.InducesAction S)
    (f : {f : G → M // IsMulCocycle₁ f}) (u : S.Splitting) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (mulActionMulCocycle₁ hact).toSMul) f u =
      u.ofMulCocycle₁ hact f := (rfl)

/-- Free and transitive `Torsor` structure of `{f : G → M // IsMulCocycle₁ f}` on `S.Splitting`
when `S` admits a splitting `s`. -/
@[expose, instance_reducible] noncomputable def torsorMulCocycle₁ (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    Torsor {f : G → M // IsMulCocycle₁ f} S.Splitting :=
  let _ := mulActionMulCocycle₁ hact
  { nonempty := ⟨s⟩, sdiv t u := u.toMulCocycle₁ hact t
    sdiv_smul' t u := u.ofMulCocycle₁_toMulCocycle₁ hact t
    smul_sdiv' f u := u.toMulCocycle₁_ofMulCocycle₁ hact f }

@[simp] theorem vdiv_splitting_eq (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t u : S.Splitting) :
    @SDiv.sdiv _ _ (s.torsorMulCocycle₁ hact).toSDiv t u = u.toMulCocycle₁ hact t := (rfl)

/-- Every splitting `t` is uniquely of the form `f • s` where `f = s.toMulCocycle₁ hact t`. -/
theorem existsUnique_ofMulCocycle₁_eq (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t : S.Splitting) :
    ∃! f : {f : G → M // IsMulCocycle₁ f}, s.ofMulCocycle₁ hact f = t :=
  (s.mulCocycle₁Equiv hact).symm.bijective.existsUnique t
end Splitting
end SplittingsPolymorphic

/-! ### 2. Classification of `S.ConjClasses` by `groupCohomology.H1` and $H^1$-Torsor -/
section H1Classification
variable {G M : Type} {E : Type*} [Group G] [CommGroup M] [Group E]
  [MulDistribMulAction G M] {S : GroupExtension M E G}
private lemma H1π_cocyclesOfIsMulCocycle₁_eq_iff {f₁ f₂ : G → M}
    (hf₁ : IsMulCocycle₁ f₁) (hf₂ : IsMulCocycle₁ f₂) :
    H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ hf₁) =
      H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ hf₂) ↔
      IsMulCoboundary₁ (f₁ / f₂) := by
  rw [H1π_eq_iff]
  have hsub : ⇑(cocyclesOfIsMulCocycle₁ hf₁) - ⇑(cocyclesOfIsMulCocycle₁ hf₂) =
      Additive.ofMul ∘ (f₁ / f₂) := by ext; rfl
  rw [hsub]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Additive.toMul x, fun g ↦ congrFun hx g⟩,
    fun h ↦ (coboundariesOfIsMulCoboundary₁ h).property⟩

private def mulCocycleOfCocycles₁ (c : cocycles₁ (Rep.ofMulDistribMulAction G M)) :
    {f : G → M // IsMulCocycle₁ f} :=
  ⟨fun g ↦ Additive.toMul (c g), isMulCocycle₁_of_mem_cocycles₁ (M := M) c c.property⟩

private lemma cocyclesOfIsMulCocycle₁_mulCocycleOfCocycles₁
    (c : cocycles₁ (Rep.ofMulDistribMulAction G M)) :
    cocyclesOfIsMulCocycle₁ (mulCocycleOfCocycles₁ c).property = c := by ext; rfl
namespace Splitting
/-- The cohomology class in `H1 (Rep.ofMulDistribMulAction G M)` measuring a splitting `t`
relative to a reference splitting `s`. -/
noncomputable def toH1 (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (t : S.Splitting) : H1 (Rep.ofMulDistribMulAction G M) :=
  H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ (s.toMulCocycle₁ hact t).property)

/-- Defining expression for `GroupExtension.Splitting.toH1`. -/
theorem toH1_def (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (t : S.Splitting) : s.toH1 hact t =
      H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁
          (s.toMulCocycle₁ hact t).property) :=
  (rfl)

@[simp] theorem toH1_self (s : S.Splitting) (hact : GroupExtension.InducesAction S) :
    s.toH1 hact s = 0 := by
  rw [toH1, H1π_eq_zero_iff]
  have hc0 : cocyclesOfIsMulCocycle₁ (s.toMulCocycle₁ hact s).property = 0 := by
    ext g; change Additive.ofMul ((s.toMulCocycle₁ hact s).val g) = 0
    rw [s.toMulCocycle₁_self hact]; rfl
  exact hc0 ▸ Submodule.zero_mem _

/-- Two splittings have the same relative class in $H^1(G, M)$ if and only if they are
`M`-conjugate. -/
theorem toH1_eq_iff_isConj (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (t u : S.Splitting) :
    s.toH1 hact t = s.toH1 hact u ↔ S.IsConj t u := by
  rw [toH1, toH1, H1π_cocyclesOfIsMulCocycle₁_eq_iff,
    s.isConj_iff_isMulCoboundary₁_toMulCocycle₁_div hact]; rfl

/-- Chasles identity for relative cohomology classes of splittings:
`s.toH1 hact t - s.toH1 hact u = u.toH1 hact t`. -/
theorem toH1_sub_toH1 (s : S.Splitting) (hact : GroupExtension.InducesAction S)
    (t u : S.Splitting) :
    s.toH1 hact t - s.toH1 hact u = u.toH1 hact t := by
  rw [toH1, toH1, toH1, ← map_sub]; congr 1; ext g
  change Additive.ofMul ((s.toMulCocycle₁ hact t).val g) -
    Additive.ofMul ((s.toMulCocycle₁ hact u).val g) =
        Additive.ofMul ((u.toMulCocycle₁ hact t).val g)
  rw [← ofMul_div]
  exact congrArg Additive.ofMul
    (TauCeti.GroupExtension.sectionDiff_div_sectionDiff t.toSection u.toSection s.toSection g)

/-- Canonical bijection between `M`-conjugacy classes of splittings `S.ConjClasses` and
`groupCohomology.H1 (Rep.ofMulDistribMulAction G M)` sending the class of `s` to `0`. -/
noncomputable def conjClassesEquivH1 (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    S.ConjClasses ≃ H1 (Rep.ofMulDistribMulAction G M) :=
  _root_.Equiv.ofBijective
    (Quotient.lift (s.toH1 hact) fun t u h ↦ (s.toH1_eq_iff_isConj hact t u).mpr h)
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun t u h ↦
      Quotient.sound ((s.toH1_eq_iff_isConj hact t u).mp h),
     fun z ↦ H1_induction_on z fun c ↦ by
      let f := mulCocycleOfCocycles₁ c
      refine ⟨(Quotient.mk (IsConj.setoid S) (s.ofMulCocycle₁ hact f) : S.ConjClasses), ?_⟩
      change s.toH1 hact (s.ofMulCocycle₁ hact f) = H1π _ c; rw [toH1]
      congr 1; ext g
      change Additive.ofMul ((s.toMulCocycle₁ hact (s.ofMulCocycle₁ hact f)).val g) = c g
      rw [s.toMulCocycle₁_ofMulCocycle₁ hact f]; exact ofMul_toMul (c g)⟩

@[simp] theorem conjClassesEquivH1_mk (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t : S.Splitting) :
    s.conjClassesEquivH1 hact (Quotient.mk _ t) = s.toH1 hact t := (rfl)

/-- The reference splitting maps to zero in `H¹(G, M)`. -/
theorem conjClassesEquivH1_mk_self (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    s.conjClassesEquivH1 hact (Quotient.mk _ s) = 0 := s.toH1_self hact

@[simp, grind =] theorem conjClassesEquivH1_symm_H1π (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (f : {f : G → M // IsMulCocycle₁ f}) :
    (s.conjClassesEquivH1 hact).symm
        (dsimp% only (H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ f.property))) =
      Quotient.mk _ (s.ofMulCocycle₁ hact f) := by
  apply (s.conjClassesEquivH1 hact).injective; rw [_root_.Equiv.apply_symm_apply]
  change H1π _ _ = s.toH1 hact (s.ofMulCocycle₁ hact f); rw [toH1]
  congr 1; ext g
  exact congrArg Additive.ofMul
    (congrFun (congrArg Subtype.val (s.toMulCocycle₁_ofMulCocycle₁ hact f).symm) g)

@[simp] theorem conjClassesEquivH1_symm_zero (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    (s.conjClassesEquivH1 hact).symm 0 = Quotient.mk _ s :=
  (s.conjClassesEquivH1 hact).injective <| by
    rw [_root_.Equiv.apply_symm_apply, s.conjClassesEquivH1_mk_self hact]

/-- All splittings of `S` are `M`-conjugate if and only if $H^1(G, M)$ is trivial. -/
theorem subsingleton_conjClasses_iff_subsingleton_H1 (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    Subsingleton S.ConjClasses ↔ Subsingleton (H1 (Rep.ofMulDistribMulAction G M)) :=
  (s.conjClassesEquivH1 hact).subsingleton_congr
end Splitting
/-- Basepoint-independent additive action of `H1 (Rep.ofMulDistribMulAction G M)` on
`S.ConjClasses`, defined on any splitting class `⟦s⟧` by twisting `s` by a representing
$1$-cocycle. -/
@[expose, instance_reducible] noncomputable def addActionH1ConjClasses
    (hact : GroupExtension.InducesAction S) :
    AddAction (H1 (Rep.ofMulDistribMulAction G M)) S.ConjClasses where
  vadd z q := Quotient.liftOn q (fun s ↦ (s.conjClassesEquivH1 hact).symm z)
    fun s₁ s₂ (hs : S.IsConj s₁ s₂) ↦ by
        induction z using H1_induction_on with | _ c =>
        let f := mulCocycleOfCocycles₁ c
        rw [(cocyclesOfIsMulCocycle₁_mulCocycleOfCocycles₁ c).symm,
          s₁.conjClassesEquivH1_symm_H1π hact f, s₂.conjClassesEquivH1_symm_H1π hact f]
        apply Quotient.sound; change S.IsConj _ _
        rw [isConj_iff_isMulCoboundary₁_div hact] at hs ⊢
        suffices heq : TauCeti.GroupExtension.sectionDiff
            (s₁.ofMulCocycle₁ hact f).toSection (s₂.ofMulCocycle₁ hact f).toSection =
            TauCeti.GroupExtension.sectionDiff s₁.toSection s₂.toSection by rwa [heq]
        funext g; apply S.inl_injective
        rw [TauCeti.GroupExtension.inl_sectionDiff, Splitting.toSection_apply,
          Splitting.toSection_apply, Splitting.ofMulCocycle₁_apply,
          Splitting.ofMulCocycle₁_apply, ← Splitting.toSection_apply s₁,
          ← Splitting.toSection_apply s₂]
        have hmul : S.inl (f.val g) * s₁.toSection g * (S.inl (f.val g) * s₂.toSection g)⁻¹ =
            S.inl (f.val g) * (s₁.toSection g * (s₂.toSection g)⁻¹) * (S.inl (f.val g))⁻¹ := by
          group
        rw [hmul, ← TauCeti.GroupExtension.inl_sectionDiff s₁.toSection s₂.toSection g,
          ← map_inv, ← map_mul, ← map_mul, mul_comm (f.val g), mul_inv_cancel_right]
  zero_vadd q := Quotient.inductionOn q fun s ↦ s.conjClassesEquivH1_symm_zero hact
  add_vadd z₁ z₂ q := Quotient.inductionOn q fun s ↦ by
    induction z₁ using H1_induction_on with | _ c₁ =>
    induction z₂ using H1_induction_on with | _ c₂ =>
    let f₁ := mulCocycleOfCocycles₁ c₁; let f₂ := mulCocycleOfCocycles₁ c₂
    have hc₁ := (cocyclesOfIsMulCocycle₁_mulCocycleOfCocycles₁ c₁).symm
    have hc₂ := (cocyclesOfIsMulCocycle₁_mulCocycleOfCocycles₁ c₂).symm
    change (s.conjClassesEquivH1 hact).symm (H1π _ c₁ + H1π _ c₂) = _
    rw [← map_add, show c₁ + c₂ = cocyclesOfIsMulCocycle₁ (f₁ * f₂).property by ext; rfl,
      s.conjClassesEquivH1_symm_H1π hact (f₁ * f₂)]
    change Quotient.mk _ (s.ofMulCocycle₁ hact (f₁ * f₂)) =
      Quotient.liftOn ((s.conjClassesEquivH1 hact).symm (H1π _ c₂)) _ _
    rw [hc₂, s.conjClassesEquivH1_symm_H1π hact f₂]
    change Quotient.mk _ (s.ofMulCocycle₁ hact (f₁ * f₂)) =
      ((s.ofMulCocycle₁ hact f₂).conjClassesEquivH1 hact).symm (H1π _ c₁)
    rw [hc₁, (s.ofMulCocycle₁ hact f₂).conjClassesEquivH1_symm_H1π hact f₁,
      s.ofMulCocycle₁_mul hact f₁ f₂]

/-- Evaluating `+ᵥ` of `addActionH1ConjClasses hact` on a cocycle class `[f]` and `⟦u⟧`. -/
@[simp, grind =] theorem vadd_conjClasses_H1π (hact : GroupExtension.InducesAction S)
    (f : {f : G → M // IsMulCocycle₁ f}) (u : S.Splitting) :
    @HVAdd.hVAdd _ _ _ (@instHVAdd _ _ (addActionH1ConjClasses hact).toVAdd)
        (dsimp% only (H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ f.property)))
        (Quotient.mk (IsConj.setoid S) u : S.ConjClasses) =
      (Quotient.mk (IsConj.setoid S) (u.ofMulCocycle₁ hact f) : S.ConjClasses) :=
  u.conjClassesEquivH1_symm_H1π hact f

/-- Free and transitive `AddTorsor` structure of `H1 (Rep.ofMulDistribMulAction G M)` on
`S.ConjClasses` when `S` splits; its translation operation `+ᵥ` is `addActionH1ConjClasses hact`,
independent of the basepoint `s`. -/
@[expose, instance_reducible] noncomputable def addTorsorH1ConjClasses (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    AddTorsor (H1 (Rep.ofMulDistribMulAction G M)) S.ConjClasses :=
  let _ := addActionH1ConjClasses hact
  { nonempty := ⟨Quotient.mk _ s⟩
    vsub q₁ q₂ := Quotient.liftOn₂ q₁ q₂ (fun t u ↦ u.toH1 hact t)
      fun t₁ u₁ t₂ u₂ (ht : S.IsConj t₁ t₂) (hu : S.IsConj u₁ u₂) ↦ by
          rw [← s.toH1_sub_toH1 hact t₁ u₁, ← s.toH1_sub_toH1 hact t₂ u₂,
            (s.toH1_eq_iff_isConj hact t₁ t₂).mpr ht, (s.toH1_eq_iff_isConj hact u₁ u₂).mpr hu]
    vsub_vadd' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun t u ↦ by
      change (u.conjClassesEquivH1 hact).symm (u.toH1 hact t) = (Quotient.mk _ t : S.ConjClasses)
      rw [← u.conjClassesEquivH1_mk hact t]
      exact (u.conjClassesEquivH1 hact).symm_apply_apply (Quotient.mk _ t : S.ConjClasses)
    vadd_vsub' z q := Quotient.inductionOn q fun u ↦ by
      induction z using H1_induction_on with | _ c =>
      let f := mulCocycleOfCocycles₁ c
      change Quotient.liftOn₂ ((u.conjClassesEquivH1 hact).symm (H1π _ c)) (Quotient.mk _ u) _ _ =
        H1π _ c
      rw [(cocyclesOfIsMulCocycle₁_mulCocycleOfCocycles₁ c).symm,
        u.conjClassesEquivH1_symm_H1π hact f]
      change u.toH1 hact (u.ofMulCocycle₁ hact f) = H1π _ (cocyclesOfIsMulCocycle₁ f.property)
      rw [← u.conjClassesEquivH1_mk hact (u.ofMulCocycle₁ hact f),
        ← u.conjClassesEquivH1_symm_H1π hact f]
      exact (u.conjClassesEquivH1 hact).apply_symm_apply _ }

/-- Evaluating `-ᵥ` of `addTorsorH1ConjClasses s hact` on `⟦t⟧` and `⟦u⟧` gives `u.toH1 hact t`. -/
@[simp] theorem vsub_conjClasses_mk (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) (t u : S.Splitting) :
    @VSub.vsub _ _ (addTorsorH1ConjClasses s hact).toVSub
        (Quotient.mk (IsConj.setoid S) t) (Quotient.mk (IsConj.setoid S) u) =
      u.toH1 hact t := (rfl)
end H1Classification
end GroupExtension

/-! ### 3. Specialization to Semidirect Products -/
namespace SemidirectProduct
section Polymorphic
variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
variable (G M) in
/-- Splittings of `toGroupExtension (MulDistribMulAction.toMulAut G M)` correspond bijectively to
multiplicative $1$-cocycles `G → M`, sending `inr_splitting` to `1`. -/
noncomputable def splittingMulCocycle₁Equiv :
    (toGroupExtension (MulDistribMulAction.toMulAut G M)).Splitting ≃
      {f : G → M // IsMulCocycle₁ f} :=
  (inr_splitting _).mulCocycle₁Equiv inducesAction_toGroupExtension

@[simp, grind =] theorem splittingMulCocycle₁Equiv_inr :
    splittingMulCocycle₁Equiv G M (inr_splitting (MulDistribMulAction.toMulAut G M)) = 1 :=
  (inr_splitting _).toMulCocycle₁_self inducesAction_toGroupExtension

@[simp, grind =] theorem splittingMulCocycle₁Equiv_symm_apply
    (f : {f : G → M // IsMulCocycle₁ f}) (g : G) :
    (splittingMulCocycle₁Equiv G M).symm f g = inl (f.val g) * inr g := (rfl)
end Polymorphic
section H1
variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- Canonical bijection between `M`-conjugacy classes of splittings of
`toGroupExtension (MulDistribMulAction.toMulAut G M)` and `groupCohomology.H1`, sending the
canonical splitting `inr_splitting` to `0`. -/
noncomputable def conjClassesEquivH1 :
    (toGroupExtension (MulDistribMulAction.toMulAut G M)).ConjClasses ≃
      H1 (Rep.ofMulDistribMulAction G M) :=
  (inr_splitting _).conjClassesEquivH1 inducesAction_toGroupExtension

@[simp] theorem conjClassesEquivH1_inr :
    conjClassesEquivH1 G M (Quotient.mk _ (inr_splitting (MulDistribMulAction.toMulAut G M))) =
      0 := (inr_splitting _).conjClassesEquivH1_mk_self inducesAction_toGroupExtension

@[simp] theorem conjClassesEquivH1_symm_zero :
    (conjClassesEquivH1 G M).symm 0 =
      Quotient.mk _ (inr_splitting (MulDistribMulAction.toMulAut G M)) :=
  (inr_splitting _).conjClassesEquivH1_symm_zero inducesAction_toGroupExtension

/-- Every splitting of the semidirect product `M ⋊ G` is `M`-conjugate to `inr_splitting` if and
only if $H^1(G, M)$ is trivial. -/
theorem subsingleton_conjClasses_iff_subsingleton_H1 :
    Subsingleton (toGroupExtension (MulDistribMulAction.toMulAut G M)).ConjClasses ↔
      Subsingleton (H1 (Rep.ofMulDistribMulAction G M)) :=
  (conjClassesEquivH1 G M).subsingleton_congr
end H1
end SemidirectProduct

/-! ### 4. Subgroup Complements, Crossed Projections, and $H^1(G / N, N)$ -/
namespace Subgroup
section GeneralComplementConjugacy
variable {G : Type*} [Group G] {N : Subgroup G}
/-- Two complements `D₁` and `D₂` of a subgroup `N` are `G`-conjugate if and only if they are
`N`-conjugate: decomposing `g = n * d` with `n ∈ N` and `d ∈ D₁` absorbs the `D₁`-factor into the
normalizer of `D₁`. -/
theorem IsComplement'.exists_conjAct_smul_eq_iff {D₁ D₂ : Subgroup G}
    (h₁ : N.IsComplement' D₁) :
    (∃ g : G, ConjAct.toConjAct g • D₁ = D₂) ↔ ∃ n ∈ N, ConjAct.toConjAct n • D₁ = D₂ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  obtain ⟨⟨n, d⟩, rfl⟩ := h₁.surjective g
  exact ⟨n, n.property,
    (conjAct_smul_mul_right_of_mem_normalizer D₁ n (le_normalizer d.property)).symm.trans hg⟩

variable (N) in
/-- `N`-conjugacy relation on bundled subgroup complements `{D : Subgroup G // N.IsComplement' D}`:
`D₁` is `N`-conjugate to `D₂` when `D₁ = n D₂ n⁻¹` for some `n ∈ N` (matching the orientation of
`GroupExtension.IsConj`). -/
def IsComplementConj (D₁ D₂ : {D : Subgroup G // N.IsComplement' D}) : Prop :=
  ∃ n ∈ N, ConjAct.toConjAct n • D₂.val = D₁.val

@[simp, grind =] theorem isComplementConj_iff (D₁ D₂ : {D : Subgroup G // N.IsComplement' D}) :
    N.IsComplementConj D₁ D₂ ↔ ∃ n ∈ N, ConjAct.toConjAct n • D₂.val = D₁.val := Iff.rfl

variable (N) in
/-- The equivalence relation of `N`-conjugacy on subgroup complements `{D // N.IsComplement' D}`. -/
def complementConjSetoid : Setoid {D : Subgroup G // N.IsComplement' D} where
  r := N.IsComplementConj
  iseqv :=
    { refl _ := ⟨1, N.one_mem, by simp⟩
      symm := fun ⟨n, hn, h⟩ ↦ ⟨n⁻¹, N.inv_mem hn, by rw [← h, map_inv, inv_smul_smul]⟩
      trans := fun ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩ ↦
        ⟨n₁ * n₂, N.mul_mem hn₁ hn₂, by rw [map_mul, mul_smul, h₂, h₁]⟩ }

variable (N) in
/-- The quotient of `{D : Subgroup G // N.IsComplement' D}` by `N`-conjugacy. -/
abbrev ComplementConjClasses : Type _ := Quotient N.complementConjSetoid
variable [N.Normal]
/-- Two splittings `s₁, s₂` of `N.quotientExtension` satisfy `N.quotientExtension.IsConj s₁ s₂` if
and only if the complement associated to `s₁` is an `N`-conjugate of the complement associated to
`s₂`. -/
theorem quotientExtension_isConj_iff_exists_mem_conjAct_smul_eq
    (s₁ s₂ : N.quotientExtension.Splitting) :
    N.quotientExtension.IsConj s₁ s₂ ↔
      ∃ n ∈ N, ConjAct.toConjAct n • (N.quotientSplittingEquiv s₂).val =
        (N.quotientSplittingEquiv s₁).val := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, n.property, ?_⟩
    ext x; rw [mem_conjAct_smul_iff]
    simp only [quotientSplittingEquiv_apply_coe, MonoidHom.mem_range,
      GroupExtension.Splitting.toMonoidHom_apply]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
    · have hsq : s₁ q = (n : G) * s₂ q * (n : G)⁻¹ := by simpa using congrFun hn q
      rw [hsq, hq]; group
    · have hsq : s₁ q = (n : G) * s₂ q * (n : G)⁻¹ := by simpa using congrFun hn q
      rw [← hq, hsq]; group
  · rintro ⟨n, hnN, hconj⟩
    refine ⟨⟨n, hnN⟩, funext fun q ↦ ?_⟩
    have hmem : n * s₂ q * n⁻¹ ∈ (N.quotientSplittingEquiv s₁).val := by
      rw [← hconj, mem_conjAct_smul_iff]
      have hinv : n⁻¹ * (n * s₂ q * n⁻¹) * n = s₂ q := by group
      rw [hinv, quotientSplittingEquiv_apply_coe]; exact ⟨q, rfl⟩
    rw [quotientSplittingEquiv_apply_coe] at hmem
    obtain ⟨q', hq'⟩ := hmem
    have hqq' : q' = q := by
      have h1 := congrArg (QuotientGroup.mk' N) hq'
      have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hnN
      have hs1 := s₁.rightHom_splitting q'; have hs2 := s₂.rightHom_splitting q
      rw [quotientExtension_rightHom] at hs1 hs2
      rw [GroupExtension.Splitting.toMonoidHom_apply, hs1, map_mul, map_mul, map_inv, hn1,
        hs2] at h1; simpa using h1
    simpa [hqq'] using hq'

/-- Two splittings of `N.quotientExtension` are `N`-conjugate if and only if their associated
subgroup complements are `G`-conjugate. -/
theorem quotientExtension_isConj_iff_exists_conjAct_smul_eq
    (s₁ s₂ : N.quotientExtension.Splitting) :
    N.quotientExtension.IsConj s₁ s₂ ↔
      ∃ g : G, ConjAct.toConjAct g • (N.quotientSplittingEquiv s₂).val =
        (N.quotientSplittingEquiv s₁).val := by
  rw [quotientExtension_isConj_iff_exists_mem_conjAct_smul_eq,
    (N.quotientSplittingEquiv s₂).property.exists_conjAct_smul_eq_iff]

/-- `N`-conjugacy of bundled complements coincides with `N.quotientExtension.IsConj` on their
associated quotient splittings. -/
theorem isComplementConj_iff_isConj_quotientSplittingEquiv_symm
    (D₁ D₂ : {D : Subgroup G // N.IsComplement' D}) :
    N.IsComplementConj D₁ D₂ ↔
      N.quotientExtension.IsConj (N.quotientSplittingEquiv.symm D₁)
        (N.quotientSplittingEquiv.symm D₂) := by
  rw [quotientExtension_isConj_iff_exists_mem_conjAct_smul_eq, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, isComplementConj_iff]

variable (N) in
/-- `N`-conjugacy classes of complements of `N` correspond canonically to `N`-conjugacy classes of
splittings of `N.quotientExtension`. -/
noncomputable def complementConjClassesEquivQuotientConjClasses :
    N.ComplementConjClasses ≃ N.quotientExtension.ConjClasses :=
  Equiv.ofBijective (Quotient.lift
    (fun D ↦ (Quotient.mk (GroupExtension.IsConj.setoid N.quotientExtension)
      (N.quotientSplittingEquiv.symm D) : N.quotientExtension.ConjClasses))
    fun D₁ D₂ h ↦ Quotient.sound
      ((isComplementConj_iff_isConj_quotientSplittingEquiv_symm D₁ D₂).mp h))
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun D₁ D₂ h ↦
      Quotient.sound ((isComplementConj_iff_isConj_quotientSplittingEquiv_symm D₁ D₂).mpr
        (Quotient.exact h)),
     fun q ↦ Quotient.inductionOn q fun s ↦
      ⟨Quotient.mk _ (N.quotientSplittingEquiv s), by
        change (Quotient.mk (GroupExtension.IsConj.setoid N.quotientExtension)
          (N.quotientSplittingEquiv.symm (N.quotientSplittingEquiv s)) :
          N.quotientExtension.ConjClasses) = Quotient.mk _ s
        rw [Equiv.symm_apply_apply]⟩⟩

@[simp] theorem complementConjClassesEquivQuotientConjClasses_mk
    (D : {D : Subgroup G // N.IsComplement' D}) :
    N.complementConjClassesEquivQuotientConjClasses (Quotient.mk _ D) =
      Quotient.mk _ (N.quotientSplittingEquiv.symm D) := (rfl)

@[simp] theorem complementConjClassesEquivQuotientConjClasses_symm_mk
    (s : N.quotientExtension.Splitting) :
    N.complementConjClassesEquivQuotientConjClasses.symm (Quotient.mk _ s) =
      Quotient.mk _ (N.quotientSplittingEquiv s) := by
  apply N.complementConjClassesEquivQuotientConjClasses.injective
  have hlhs := N.complementConjClassesEquivQuotientConjClasses.apply_symm_apply
    (Quotient.mk (GroupExtension.IsConj.setoid N.quotientExtension) s :
      N.quotientExtension.ConjClasses)
  rw [hlhs, complementConjClassesEquivQuotientConjClasses_mk, Equiv.symm_apply_apply]
end GeneralComplementConjugacy
section AbelianComplementConjugacy
variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] [IsMulCommutative N]
attribute [local instance] conjugationAction
private lemma crossedProjection_conj {D : Subgroup G} (h : N.IsComplement' D) (n : N) (g : G) :
    h.crossedProjection ((n : G)⁻¹ * g * n) = (g • n / n) * h.crossedProjection g := by
  have hc := h.isMulCocycle₁_crossedProjection
  rw [mul_assoc, hc (n : G)⁻¹ (g * n), hc g n, h.crossedProjection_coe n,
    show (n : G)⁻¹ = ((n⁻¹ : N) : G) from rfl, h.crossedProjection_coe n⁻¹,
    conjugationAction_coe_smul, div_eq_mul_inv]
  ac_rfl
namespace IsComplement'
/-- Fixed-element crossed-projection criterion: for complements `D₁, D₂` of an abelian normal
subgroup `N` and `n : N`, `ConjAct.toConjAct (n : G) • D₁ = D₂` holds if and only if
`h₂.crossedProjection g / h₁.crossedProjection g = g • n / n` for all `g : G`. -/
theorem conjAct_smul_eq_iff_div_crossedProjection_eq {D₁ D₂ : Subgroup G}
    (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) (n : N) :
    ConjAct.toConjAct (n : G) • D₁ = D₂ ↔
      ∀ g : G, h₂.crossedProjection g / h₁.crossedProjection g = g • n / n := by
  refine ⟨fun hconj g ↦ ?_, fun hdiv ↦ ?_⟩
  · subst hconj; obtain ⟨⟨m, d⟩, hg⟩ := h₁.surjective ((n : G)⁻¹ * g * n); dsimp only at hg
    have hd' : (n : G) * d * (n : G)⁻¹ ∈ ConjAct.toConjAct (n : G) • D₁ := by
      rw [mem_conjAct_smul_iff, show (n : G)⁻¹ * ((n : G) * d * (n : G)⁻¹) * n = d by group]
      exact d.property
    have hmn : (n : G) * m * (n : G)⁻¹ = m := by
      simpa only [coe_conjugationAction_smul] using
        congrArg Subtype.val (conjugationAction_coe_smul n m)
    have hg' : g = (m : G) * ((n : G) * d * (n : G)⁻¹) := by
      calc g = (n : G) * ((m : G) * d) * (n : G)⁻¹ := by rw [hg]; group
        _ = ((n : G) * m * (n : G)⁻¹) * ((n : G) * d * (n : G)⁻¹) := by group
        _ = (m : G) * ((n : G) * d * (n : G)⁻¹) := by rw [hmn]
    have hc₂ : h₂.crossedProjection g = m := hg' ▸ h₂.crossedProjection_mul m ⟨_, hd'⟩
    have hc₁ : h₁.crossedProjection ((n : G)⁻¹ * g * n) = m := hg ▸ h₁.crossedProjection_mul m d
    rw [hc₂, ← hc₁, crossedProjection_conj h₁ n g, mul_div_cancel_right]
  · ext g; rw [mem_conjAct_smul_iff, ← h₁.crossedProjection_eq_one_iff,
      ← h₂.crossedProjection_eq_one_iff, crossedProjection_conj h₁ n g, ← hdiv g, div_mul_cancel]

/-- Two complements `D₁` and `D₂` of an abelian normal subgroup `N` are `N`-conjugate if and only if
`g ↦ h₂.crossedProjection g / h₁.crossedProjection g` is a multiplicative $1$-coboundary. -/
theorem exists_mem_conjAct_smul_iff_isMulCoboundary₁_div_crossedProjection
    {D₁ D₂ : Subgroup G} (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) :
    (∃ n ∈ N, ConjAct.toConjAct n • D₁ = D₂) ↔
      IsMulCoboundary₁ (fun g ↦ h₂.crossedProjection g / h₁.crossedProjection g) := by
  refine ⟨fun ⟨n, hnN, h⟩ ↦ ⟨⟨n, hnN⟩, fun g ↦
    ((h₁.conjAct_smul_eq_iff_div_crossedProjection_eq h₂ ⟨n, hnN⟩).mp h g).symm⟩,
    fun ⟨n, h⟩ ↦ ⟨n, n.property,
      (h₁.conjAct_smul_eq_iff_div_crossedProjection_eq h₂ n).mpr fun g ↦ (h g).symm⟩⟩
end IsComplement'
end AbelianComplementConjugacy
section AbelianComplementH1
variable {G : Type} [Group G] {N D : Subgroup G} [N.Normal] [IsMulCommutative N]
attribute [local instance] quotientConjugationAction
/-- Given a reference complement `hD : N.IsComplement' D` of an abelian normal subgroup `N`,
`N`-conjugacy classes of complements of `N` correspond canonically to
`groupCohomology.H1 (Rep.ofMulDistribMulAction (G ⧸ N) N)`, sending `⟦⟨D, hD⟩⟧` to `0`. -/
noncomputable def IsComplement'.complementConjClassesEquivH1 (hD : N.IsComplement' D) :
    N.ComplementConjClasses ≃ H1 (Rep.ofMulDistribMulAction (G ⧸ N) N) :=
  N.complementConjClassesEquivQuotientConjClasses.trans
    (hD.quotientSplitting.conjClassesEquivH1 N.quotientExtension_inducesAction)

@[simp] theorem IsComplement'.complementConjClassesEquivH1_mk_self (hD : N.IsComplement' D) :
    hD.complementConjClassesEquivH1 (Quotient.mk _ ⟨D, hD⟩) = 0 := by
  change (hD.quotientSplitting.conjClassesEquivH1 N.quotientExtension_inducesAction)
    (N.complementConjClassesEquivQuotientConjClasses (Quotient.mk _ ⟨D, hD⟩)) = 0
  rw [complementConjClassesEquivQuotientConjClasses_mk,
    DFunLike.ext _ _ (N.quotientSplittingEquiv_symm_apply ⟨D, hD⟩),
    hD.quotientSplitting.conjClassesEquivH1_mk_self]

@[simp] theorem IsComplement'.complementConjClassesEquivH1_symm_zero (hD : N.IsComplement' D) :
    hD.complementConjClassesEquivH1.symm 0 = Quotient.mk _ ⟨D, hD⟩ :=
  hD.complementConjClassesEquivH1.injective
    (by rw [Equiv.apply_symm_apply, hD.complementConjClassesEquivH1_mk_self])

/-- Given a reference complement `hD : N.IsComplement' D` of an abelian normal subgroup `N`, all
complements of `N` are `N`-conjugate if and only if $H^1(G / N, N)$ is trivial. -/
theorem IsComplement'.subsingleton_complementConjClasses_iff (hD : N.IsComplement' D) :
    Subsingleton N.ComplementConjClasses ↔
      Subsingleton (H1 (Rep.ofMulDistribMulAction (G ⧸ N) N)) :=
  hD.complementConjClassesEquivH1.subsingleton_congr
end AbelianComplementH1

/-! ### 5. Gaschütz Complement Conjugacy and Cohomological Schur–Zassenhaus -/
section GaschutzConjugacy
variable {G : Type*} [Group G] {N H D₁ D₂ : Subgroup G} [N.Normal] [IsMulCommutative N]
attribute [local instance] conjugationAction Subgroup.fintypeQuotientOfFiniteIndex
/-- **Gaschütz's complement conjugacy theorem.** Let `N` be an abelian normal subgroup of `G`, and
let `H` be a subgroup of `G` with `N ≤ H` and `Nat.Coprime H.index (Nat.card N)`. If `D₁` and `D₂`
are complements of `N` in `G` whose intersections `D₁ ⊓ H` and `D₂ ⊓ H` are `N`-conjugate, then
`D₁` and `D₂` are `N`-conjugate in `G`, without finiteness assumptions on `G`, `H`, or `N`. -/
theorem IsComplement'.exists_mem_conjAct_smul_eq_of_coprime_index
    (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) (hNH : N ≤ H)
    (hcop : Nat.Coprime H.index (Nat.card N))
    (hinter : ∃ n ∈ N, ConjAct.toConjAct n • (D₁ ⊓ H) = D₂ ⊓ H) :
    ∃ n ∈ N, ConjAct.toConjAct n • D₁ = D₂ := by
  rcases eq_or_ne H.index 0 with hH0 | hH0
  · rw [hH0, Nat.coprime_zero_left, card_eq_one] at hcop; subst hcop
    rw [isComplement'_bot_left.mp h₁, isComplement'_bot_left.mp h₂]
    exact ⟨1, one_mem _, by simp⟩
  have _ : H.FiniteIndex := ⟨hH0⟩
  rcases eq_or_ne (Nat.card N) 0 with hN0 | hN0
  · rw [hN0, Nat.coprime_zero_right, index_eq_one] at hcop; subst hcop; simpa using hinter
  obtain ⟨n₀, hn₀N, hn₀⟩ := hinter
  let f : G → N := fun g ↦ h₂.crossedProjection g / h₁.crossedProjection g
  have hf : IsMulCocycle₁ f := fun g k ↦ by
    simp only [f, h₂.isMulCocycle₁_crossedProjection g k, h₁.isMulCocycle₁_crossedProjection g k,
      smul_div', div_mul_div_comm]
  let a : N := ⟨n₀, hn₀N⟩
  have hfH (x : H) : f x = (x : G) • a / a := by
    have hconjH : n₀⁻¹ * (x : G) * n₀ ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem (hNH hn₀N)) x.property) (hNH hn₀N)
    obtain ⟨⟨m₁, d₁⟩, hmd₁, _⟩ :=
      (h₁.isLocalComplement_inf hNH).existsUnique ⟨n₀⁻¹ * (x : G) * n₀, hconjH⟩
    dsimp only at hmd₁
    have hd₂ : n₀ * (d₁ : G) * n₀⁻¹ ∈ D₂ := by
      suffices n₀ * (d₁ : G) * n₀⁻¹ ∈ D₂ ⊓ H from this.1
      rw [← hn₀, mem_conjAct_smul_iff, show n₀⁻¹ * (n₀ * (d₁ : G) * n₀⁻¹) * n₀ = d₁ by group]
      exact d₁.property
    have hmn : n₀ * (m₁ : G) * n₀⁻¹ = m₁ := by
      have := congrArg Subtype.val (conjugationAction_coe_smul a m₁)
      rwa [coe_conjugationAction_smul] at this
    have hx_decomp : (x : G) = (m₁ : G) * (n₀ * (d₁ : G) * n₀⁻¹) := calc
      (x : G) = n₀ * ((m₁ : G) * d₁) * n₀⁻¹ := by rw [hmd₁]; group
      _ = (n₀ * (m₁ : G) * n₀⁻¹) * (n₀ * (d₁ : G) * n₀⁻¹) := by group
      _ = (m₁ : G) * (n₀ * (d₁ : G) * n₀⁻¹) := by rw [hmn]
    have hc₂ : h₂.crossedProjection x = m₁ := hx_decomp ▸ h₂.crossedProjection_mul m₁ ⟨_, hd₂⟩
    have hc₁ : h₁.crossedProjection (n₀⁻¹ * (x : G) * n₀) = m₁ :=
      hmd₁ ▸ h₁.crossedProjection_mul m₁ ⟨d₁, d₁.property.1⟩
    have hconj := crossedProjection_conj h₁ a x
    dsimp only [a] at hconj; rw [hc₁] at hconj; dsimp only [f]
    rw [hc₂, hconj, mul_div_cancel_right]
  have ht (u : G ⧸ H) : (QuotientGroup.mk u.out : G ⧸ H) = u := u.out_eq'
  let c₀ : G → N := fun g ↦ g • a / a
  have hc₀ : IsMulCocycle₁ c₀ := fun g k ↦ Additive.ofMul.injective (by
    simp only [c₀, mul_smul, smul_div', ofMul_mul, ofMul_div]; abel)
  let B₁ : N := ∏ u : G ⧸ H, f u.out; let B₂ : N := ∏ u : G ⧸ H, c₀ u.out
  let C : N := a ^ H.index * B₂ / B₁
  have hf_pow (g : G) : f g ^ H.index = g • C / C := by
    have heq : TauCeti.crossedTransfer H Quotient.out ht (fun x : H ↦ f x) g =
        TauCeti.crossedTransfer H Quotient.out ht (fun x : H ↦ c₀ x) g :=
      congrArg (fun r : H → N ↦ TauCeti.crossedTransfer H Quotient.out ht r g) (funext hfH)
    rw [TauCeti.crossedTransfer_restrict H Quotient.out ht hf g,
      TauCeti.crossedTransfer_restrict H Quotient.out ht hc₀ g] at heq
    have hc₀_pow : c₀ g ^ H.index = g • (a ^ H.index) / (a ^ H.index) := by
      simp only [c₀, div_pow, smul_pow']
    rw [hc₀_pow] at heq
    apply Additive.ofMul.injective
    have heq' := congrArg Additive.ofMul heq
    simp only [B₁, B₂, C, smul_div', smul_mul', ofMul_mul, ofMul_div] at heq' ⊢
    rw [show Additive.ofMul (f g ^ H.index) =
      (Additive.ofMul (f g ^ H.index) +
        (Additive.ofMul (g • ∏ u : G ⧸ H, f u.out) - Additive.ofMul (∏ u : G ⧸ H, f u.out))) -
        (Additive.ofMul (g • ∏ u : G ⧸ H, f u.out) - Additive.ofMul (∏ u : G ⧸ H, f u.out)) by abel,
      heq']; abel
  let e : ℕ := ((H.index : ZMod (Nat.card N))⁻¹).val
  refine (h₁.exists_mem_conjAct_smul_iff_isMulCoboundary₁_div_crossedProjection h₂).mpr
    ⟨C ^ e, fun g ↦ ?_⟩
  have hpow : (f g ^ H.index) ^ e = (g • C / C) ^ e := congrArg (· ^ e) (hf_pow g)
  rwa [pow_pow_zmod_val_inv hcop.symm, div_pow, ← smul_pow', eq_comm] at hpow

/-- **Cohomological Schur–Zassenhaus theorem for abelian normal subgroups.** If `N` is an abelian
normal subgroup of `G` with `Nat.Coprime N.index (Nat.card N)` (with no finiteness assumptions on
`G`), then `N` admits a complement in `G` and any two complements of `N` in `G` are `N`-conjugate.
Both assertions follow directly from Gaschütz existence and Gaschütz conjugacy at `H = N`. -/
theorem exists_isComplement'_and_conj_of_coprime (hcop : Nat.Coprime N.index (Nat.card N)) :
    (∃ D : Subgroup G, N.IsComplement' D) ∧
      ∀ D₁ D₂ : Subgroup G, N.IsComplement' D₁ → N.IsComplement' D₂ →
        ∃ n ∈ N, ConjAct.toConjAct n • D₁ = D₂ := by
  refine ⟨(isLocalComplement_self_left.mpr rfl).exists_isComplement'_of_coprime_index hcop,
    fun D₁ D₂ h₁ h₂ ↦ h₁.exists_mem_conjAct_smul_eq_of_coprime_index h₂ le_rfl hcop ?_⟩
  exact ⟨1, one_mem _, by simp [disjoint_iff.mp h₁.symm.disjoint, disjoint_iff.mp h₂.symm.disjoint]⟩
end GaschutzConjugacy
section SchurZassenhausCohomology
variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
attribute [local instance] quotientConjugationAction
private lemma nsmul_eq_zero_of_coprime {M : Type*} [AddCommGroup M] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : M} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have hgcd : (Nat.gcd a b : ℤ) • x = 0 := by
    rw [Nat.gcd_eq_gcd_ab, add_smul, mul_comm (a : ℤ), mul_comm (b : ℤ),
      mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ha, hb, smul_zero, smul_zero, add_zero]
  simpa [hcop.gcd_eq_one] using hgcd

/-- When `N` is an abelian normal subgroup of `G` with `Nat.Coprime N.index (Nat.card N)`, all
positive-degree group cohomology groups $H^{n + 1}(G / N, N)$ vanish (including edge cases
`N.index = 0` where `N = ⊥` and `Nat.card N = 0` where `N = ⊤`). -/
theorem subsingleton_groupCohomology_quotient_of_coprime
    (hcop : Nat.Coprime N.index (Nat.card N)) (n : ℕ) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction (G ⧸ N) N) (n + 1)) := by
  let A := Rep.ofMulDistribMulAction (G ⧸ N) N
  have hkill_id (m : ℕ) (hm : ∀ y : A, m • y = 0) (x : groupCohomology A (n + 1)) :
      m • x = 0 := by
    have hid : m • 𝟙 A = 0 := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext hm))
    have hmap : (HomologicalComplex.homologyFunctor _ _ (n + 1)).map
        ((cochainsFunctor ℤ (G ⧸ N)).map (m • 𝟙 A)) = m • 𝟙 (groupCohomology A (n + 1)) := by
      rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_nsmul,
        CategoryTheory.Functor.map_id]
      exact congrArg (m • ·) (CategoryTheory.Functor.map_id _ _)
    have hx := congrArg (fun f : groupCohomology A (n + 1) ⟶ groupCohomology A (n + 1) ↦ f x) hmap
    rwa [hid, CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero, eq_comm] at hx
  rcases eq_or_ne N.index 0 with hidx0 | hidx0
  · rw [hidx0, Nat.coprime_zero_left] at hcop
    have _ : Subsingleton N := (Nat.card_eq_one_iff_unique.mp hcop).1
    have _ : Subsingleton A := inferInstanceAs (Subsingleton (Additive N))
    exact subsingleton_of_forall_eq 0 fun x ↦
      (one_nsmul x).symm.trans (hkill_id 1 (fun _ ↦ Subsingleton.elim _ _) x)
  · have _ : N.FiniteIndex := ⟨hidx0⟩; have _ := Subgroup.finite_quotient_of_finiteIndex (H := N)
    rcases eq_or_ne (Nat.card N) 0 with hN0 | hN0
    · rw [hN0, Nat.coprime_zero_right] at hcop
      have _ : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.mp (N.index_eq_card ▸ hcop)).1
      exact ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton A n)
    · have _ : Finite N := Nat.finite_of_card_ne_zero hN0; have _ := Fintype.ofFinite N
      refine subsingleton_of_forall_eq 0 fun x ↦ nsmul_eq_zero_of_coprime hcop
        (N.index_eq_card ▸ natCard_nsmul_eq_zero x) (hkill_id (Nat.card N) (fun y ↦ ?_) x)
      let z : N := Additive.toMul (y : Additive N)
      have hz : z ^ Nat.card N = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact congrArg Additive.ofMul hz
end SchurZassenhausCohomology

/-! ### 6. Examples and Sharpness Counterexamples -/
/-- **Sharpness when coprimality fails (`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`).**
In the Klein four-group `G = Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, the first-factor
subgroup `N = MonoidHom.range (MonoidHom.inl _ _)` is normal and abelian of order `2` and index `2`,
and the second-factor subgroup `D₁` and diagonal subgroup `D₂` are distinct complements of `N` that
are not `G`-conjugate (and hence `N.ComplementConjClasses` is nontrivial). -/
theorem kleinFour_non_conjugate_complements :
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    let N : Subgroup G := MonoidHom.range (MonoidHom.inl _ _)
    let D₁ : Subgroup G := MonoidHom.range (MonoidHom.inr _ _)
    let D₂ : Subgroup G := MonoidHom.range ((MonoidHom.id _).prod (MonoidHom.id _))
    Nontrivial G ∧ N.IsComplement' D₁ ∧ N.IsComplement' D₂ ∧ D₁ ≠ D₂ ∧
      ¬∃ g : G, ConjAct.toConjAct g • D₁ = D₂ := by
  intro G N D₁ D₂; have hc1 : N.IsComplement' D₁ := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff_inf_le.mpr ?_)
      (Set.eq_univ_iff_forall.mpr fun ⟨a, b⟩ ↦
        ⟨(a, 1), ⟨a, rfl⟩, (1, b), ⟨b, rfl⟩, Prod.ext (mul_one a) (one_mul b)⟩)
    rintro ⟨a, b⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact Prod.ext (Prod.mk.inj (hy : (1, y) = (a, b))).1.symm
      (Prod.mk.inj (hx : (x, 1) = (a, b))).2.symm
  have hc2 : N.IsComplement' D₂ := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff_inf_le.mpr ?_)
      (Set.eq_univ_iff_forall.mpr fun ⟨a, b⟩ ↦
        ⟨(a * b⁻¹, 1), ⟨a * b⁻¹, rfl⟩, (b, b), ⟨b, rfl⟩,
          Prod.ext (inv_mul_cancel_right a b) (one_mul b)⟩)
    rintro ⟨a, b⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx' : (x, (1 : Multiplicative (ZMod 2))) = (a, b) := hx
    have hy' : (y, y) = (a, b) := hy
    exact Prod.ext ((Prod.mk.inj hy').1.symm.trans ((Prod.mk.inj hy').2.trans
      (Prod.mk.inj hx').2.symm)) (Prod.mk.inj hx').2.symm
  have hne : D₁ ≠ D₂ := fun heq ↦ by
    have hmem : (1, Multiplicative.ofAdd (1 : ZMod 2)) ∈ D₁ := ⟨Multiplicative.ofAdd 1, rfl⟩
    rw [heq] at hmem; obtain ⟨y, hy⟩ := hmem
    have hy' : (y, y) = (1, Multiplicative.ofAdd (1 : ZMod 2)) := hy
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
      (Prod.mk.inj hy').2.symm.trans (Prod.mk.inj hy').1
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  refine ⟨inferInstance, hc1, hc2, hne, fun ⟨g, hg⟩ ↦ hne (?_ : D₁ = D₂)⟩
  rw [← hg]; ext x; rw [Subgroup.mem_conjAct_smul_iff,
    show g⁻¹ * x * g = x by rw [mul_comm g⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]]

/-- **Non-vacuity when coprimality holds (`Equiv.Perm (Fin 3)`).**
In the symmetric group `Equiv.Perm (Fin 3)`, the alternating subgroup `N = alternatingGroup (Fin 3)`
is an abelian normal subgroup of order `3` and coprime index `2`, and the point stabilizers of `2`
and `1` (generated by `Equiv.swap 0 1` and `Equiv.swap 0 2`) are distinct complements of `N` that
are `N`-conjugate by the $3$-cycle `(finRotate 3)⁻¹ ∈ alternatingGroup (Fin 3)`. -/
theorem permFinThree_conjugate_complements :
    let N := alternatingGroup (Fin 3)
    let D₁ := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
    let D₂ := MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3)
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Nat.Coprime N.index (Nat.card N) ∧
      N.IsComplement' D₁ ∧ N.IsComplement' D₂ ∧ D₁ ≠ D₂ ∧
      ∃ n ∈ N, ConjAct.toConjAct n • D₁ = D₂ := by
  intro N D₁ D₂; have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have hcardN := TauCeti.card_alternatingGroup_fin_three
  have hcardD₁ := TauCeti.card_stabilizer_perm_fin_three 2
  have hcardD₂ := TauCeti.card_stabilizer_perm_fin_three 1
  have hc1 : N.IsComplement' D₁ :=
    Subgroup.isComplement'_of_coprime (by rw [hcardN, hcardD₁, hcardG])
      (by rw [hcardN, hcardD₁]; decide)
  have hc2 : N.IsComplement' D₂ :=
    Subgroup.isComplement'_of_coprime (by rw [hcardN, hcardD₂, hcardG])
      (by rw [hcardN, hcardD₂]; decide)
  have hcop : Nat.Coprime N.index (Nat.card N) := by
    rw [hc1.symm.index_eq_card, hcardD₁, hcardN]; decide
  have hne : D₁ ≠ D₂ := fun heq ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ D₁ := by rw [MulAction.mem_stabilizer_iff]; decide
    rw [heq, MulAction.mem_stabilizer_iff] at hmem
    exact absurd hmem (by decide)
  refine ⟨inferInstance, hcop, hc1, hc2, hne, (finRotate 3)⁻¹, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · ext g; rw [Subgroup.mem_conjAct_smul_iff, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]; revert g; decide
end Subgroup
