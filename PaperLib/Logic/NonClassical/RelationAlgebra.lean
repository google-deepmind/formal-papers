module

public import Mathlib.Order.BooleanSubalgebra
public import PaperLib.Algebra.Universal.RelationAlgebra.Reduct

import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Nonassociative Relation Algebras, Herds, and Atom-Wise Representations

Maddux's nonassociative relation algebras (`NonAssocRelAlg`), Tarski's associative relation algebras
(`RelAlg`, bridged to `PaperLib.RelationAlgebra`), herds and strong, qualitative, and feeble
representations on `SetRel U U` (bridged to `PaperLib.RelationAlgebra.ProperRepresentation` and
`PaperLib.RelationAlgebra.IsRepresentable`), and atom-wise characterizations for descending-chain
and complete atomic algebras.

## Main declarations

- `RelationAlgebra.NonAssocRelAlg`, `RelationAlgebra.RelAlg`,
  `RelationAlgebra.relAlgEquivRelationAlgebra`: nonassociative and associative relation algebras
  over `BooleanAlgebra`, with explicit bridges to `PaperLib.RelationAlgebra`.
- `RelationAlgebra.IsHerd`, `RelationAlgebra.Herd`: herds of binary relations on a base type `U`.
- `RelationAlgebra.IsHerdMap`, `RelationAlgebra.IsStrongSquareRep`, `RelationAlgebra.IsStrongRepOn`,
  `RelationAlgebra.IsQualRep`, `RelationAlgebra.IsFeebleRep`,
  `RelationAlgebra.isStrongSquareRep_iff_properRepresentation`,
  `RelationAlgebra.isStronglySquareRepresentable_of_isRepresentable`: strong, qualitative, and
  feeble representations into `SetRel U U` and bridges to `PaperLib.FullRelAlgebra` /
  `PaperLib.RelationAlgebra.ProperRepresentation`.
- `RelationAlgebra.strongSquareRep_iff_atoms`, `RelationAlgebra.qualRep_iff_atoms`,
  `RelationAlgebra.feebleRep_iff_atoms`: atom-level criteria for representations.

## References

* R. Hirsch, M. Jackson, and T. Kowalski (2019), Algebraic foundations for qualitative calculi
  and networks, Theor. Comput. Sci. 768, 99-116, doi:10.1016/j.tcs.2019.02.033.
* R. Maddux (1982), Some varieties containing relation algebras, Trans. Amer. Math. Soc. 272,
  501-526, doi:10.1090/s0002-9947-1982-0662049-7.
* A. Tarski (1941), On the calculus of relations, J. Symbolic Logic 6, 73-89, doi:10.2307/2268577.
* Badriah Al Juaid, Marcel Jackson, James Koussas, Tomasz Kowalski, *Qualitative representations
  of chromatic algebras*, arXiv:2201.03098 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace RelationAlgebra

universe u v w

open scoped PaperLib

/-! ### Nonassociative and associative relation algebras -/

/-- A nonassociative relation algebra (Maddux) is a Boolean algebra equipped with binary
relative composition `relComp`, unary converse `conv`, and identity `relId` satisfying unit,
involution, normality/operator, and Peircean triangle laws. -/
class NonAssocRelAlg (A : Type u) [BooleanAlgebra A] where
  /-- Relative composition `;`. -/
  relComp : A → A → A
  /-- Converse operation `⌣`. -/
  conv : A → A
  /-- Identity constant `1'`. -/
  relId : A
  /-- Left unit law `1' ; x = x`. -/
  relId_comp : ∀ x : A, relComp relId x = x
  /-- Right unit law `x ; 1' = x`. -/
  comp_relId : ∀ x : A, relComp x relId = x
  /-- Involution law `(x⌣)⌣ = x`. -/
  conv_conv : ∀ x : A, conv (conv x) = x
  /-- Left additivity `x ; (y ⊔ z) = (x ; y) ⊔ (x ; z)`. -/
  comp_sup_left : ∀ x y z : A, relComp x (y ⊔ z) = relComp x y ⊔ relComp x z
  /-- Right additivity `(x ⊔ y) ; z = (x ; z) ⊔ (y ; z)`. -/
  comp_sup_right : ∀ x y z : A, relComp (x ⊔ y) z = relComp x z ⊔ relComp y z
  /-- Right bottom annihilation `x ; ⊥ = ⊥`. -/
  comp_bot : ∀ x : A, relComp x ⊥ = ⊥
  /-- Left bottom annihilation `⊥ ; x = ⊥`. -/
  bot_comp : ∀ x : A, relComp ⊥ x = ⊥
  /-- Converse additivity `(x ⊔ y)⌣ = x⌣ ⊔ y⌣`. -/
  conv_sup : ∀ x y : A, conv (x ⊔ y) = conv x ⊔ conv y
  /-- Converse bottom preservation `⊥⌣ = ⊥`. -/
  conv_bot : conv (⊥ : A) = ⊥
  /-- First Peircean triangle equivalence `(x ; y) ⊓ z = ⊥ ↔ (x⌣ ; z) ⊓ y = ⊥`. -/
  peirce_left' : ∀ x y z : A, relComp x y ⊓ z = ⊥ ↔ relComp (conv x) z ⊓ y = ⊥
  /-- Second Peircean triangle equivalence `(x ; y) ⊓ z = ⊥ ↔ (z ; y⌣) ⊓ x = ⊥`. -/
  peirce_right' : ∀ x y z : A, relComp x y ⊓ z = ⊥ ↔ relComp z (conv y) ⊓ x = ⊥

/-- Scoped notation for relative composition in a `NonAssocRelAlg`. -/
scoped[RelationAlgebra] infixl:70 " ;ᵣ " => NonAssocRelAlg.relComp
/-- Scoped postfix notation for converse in a `NonAssocRelAlg`. -/
scoped[RelationAlgebra] postfix:max "⌣" => NonAssocRelAlg.conv

/-- An associative relation algebra (Tarski) is a `NonAssocRelAlg` whose relative composition is
associative. -/
class RelAlg (A : Type u) [BooleanAlgebra A] extends NonAssocRelAlg A where
  /-- Associativity of relative composition. -/
  comp_assoc : ∀ x y z : A, NonAssocRelAlg.relComp (NonAssocRelAlg.relComp x y) z =
    NonAssocRelAlg.relComp x (NonAssocRelAlg.relComp y z)

section BasicLaws

open scoped RelationAlgebra

/-- Converse packaged as an order-automorphism of a `NonAssocRelAlg`. -/
def convOrderIso (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] : A ≃o A where
  toFun := NonAssocRelAlg.conv
  invFun := NonAssocRelAlg.conv
  left_inv := NonAssocRelAlg.conv_conv
  right_inv := NonAssocRelAlg.conv_conv
  map_rel_iff' := by
    intro x y
    change x⌣ ≤ y⌣ ↔ x ≤ y
    constructor
    · intro h
      have h1 := congrArg NonAssocRelAlg.conv (sup_eq_right.mpr h)
      rw [NonAssocRelAlg.conv_sup, NonAssocRelAlg.conv_conv, NonAssocRelAlg.conv_conv] at h1
      exact le_sup_left.trans_eq h1
    · intro h
      have h1 := congrArg NonAssocRelAlg.conv (sup_eq_right.mpr h)
      rw [NonAssocRelAlg.conv_sup] at h1
      exact le_sup_left.trans_eq h1

variable {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A]

/-- First Peircean triangle equivalence `(x ;ᵣ y) ⊓ z = ⊥ ↔ (x⌣ ;ᵣ z) ⊓ y = ⊥`. -/
lemma peirce_left (x y z : A) : (x ;ᵣ y) ⊓ z = ⊥ ↔ (x⌣ ;ᵣ z) ⊓ y = ⊥ :=
  NonAssocRelAlg.peirce_left' x y z

/-- Second Peircean triangle equivalence `(x ;ᵣ y) ⊓ z = ⊥ ↔ (z ;ᵣ y⌣) ⊓ x = ⊥`. -/
lemma peirce_right (x y z : A) : (x ;ᵣ y) ⊓ z = ⊥ ↔ (z ;ᵣ y⌣) ⊓ x = ⊥ :=
  NonAssocRelAlg.peirce_right' x y z

/-- Left monotonicity of relative composition. -/
lemma comp_mono_left {x₁ x₂ : A} (y : A) (hx : x₁ ≤ x₂) : x₁ ;ᵣ y ≤ x₂ ;ᵣ y := by
  have h := congrArg (fun t ↦ t ;ᵣ y) (sup_eq_right.mpr hx)
  rw [NonAssocRelAlg.comp_sup_right] at h
  exact le_sup_left.trans_eq h

/-- Right monotonicity of relative composition. -/
lemma comp_mono_right (x : A) {y₁ y₂ : A} (hy : y₁ ≤ y₂) : x ;ᵣ y₁ ≤ x ;ᵣ y₂ := by
  have h := congrArg (fun t ↦ x ;ᵣ t) (sup_eq_right.mpr hy)
  rw [NonAssocRelAlg.comp_sup_left] at h
  exact le_sup_left.trans_eq h

/-- Joint monotonicity of relative composition. -/
lemma comp_mono {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ ;ᵣ y₁ ≤ x₂ ;ᵣ y₂ :=
  (comp_mono_left y₁ hx).trans (comp_mono_right x₂ hy)

/-- Monotonicity of converse. -/
lemma conv_mono {x y : A} (h : x ≤ y) : x⌣ ≤ y⌣ := by
  have h1 := congrArg NonAssocRelAlg.conv (sup_eq_right.mpr h)
  rw [NonAssocRelAlg.conv_sup] at h1
  exact le_sup_left.trans_eq h1

/-- Galois adjunction characterization of converse. -/
@[simp] lemma conv_le_iff {x y : A} : x⌣ ≤ y ↔ x ≤ y⌣ := by
  constructor <;> intro h
  · simpa [NonAssocRelAlg.conv_conv] using conv_mono h
  · simpa [NonAssocRelAlg.conv_conv] using conv_mono h

/-- Injectivity of converse. -/
lemma conv_inj {x y : A} (h : x⌣ = y⌣) : x = y := by
  have h1 := congrArg NonAssocRelAlg.conv h
  simpa [NonAssocRelAlg.conv_conv] using h1

@[simp] lemma convOrderIso_apply (x : A) : convOrderIso A x = x⌣ := by
  unfold convOrderIso; rfl

@[simp] lemma convOrderIso_symm_apply (x : A) : (convOrderIso A).symm x = x⌣ := by
  unfold convOrderIso; rfl

/-- Top element is self-converse: `⊤⌣ = ⊤`. -/
@[simp] lemma conv_top : (⊤ : A)⌣ = ⊤ := (convOrderIso A).map_top

/-- Converse distributes over binary meets: `(x ⊓ y)⌣ = x⌣ ⊓ y⌣`. -/
@[simp] lemma conv_inf (x y : A) : (x ⊓ y)⌣ = x⌣ ⊓ y⌣ := (convOrderIso A).map_inf x y

/-- Converse commutes with Boolean complement: `(xᶜ)⌣ = (x⌣)ᶜ`. -/
@[simp] lemma conv_compl (x : A) : (xᶜ)⌣ = (x⌣)ᶜ := by
  refine (IsCompl.compl_eq ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩).symm
  · rw [← conv_inf, inf_compl_eq_bot, NonAssocRelAlg.conv_bot]
  · rw [← NonAssocRelAlg.conv_sup, sup_compl_eq_top, conv_top]

/-- Identity element is self-converse: `(1')⌣ = 1'`. -/
@[simp] lemma conv_relId : (NonAssocRelAlg.relId : A)⌣ = NonAssocRelAlg.relId := by
  have hle : (NonAssocRelAlg.relId : A)⌣ ≤ NonAssocRelAlg.relId := by
    rw [← disjoint_compl_right_iff, disjoint_iff,
      ← NonAssocRelAlg.relId_comp ((NonAssocRelAlg.relId : A)⌣)]
    rw [peirce_right, NonAssocRelAlg.conv_conv, NonAssocRelAlg.comp_relId]
    exact compl_inf_eq_bot
  exact le_antisymm hle (conv_le_iff.mp hle)

/-- Converse reverses relative composition: `(x ;ᵣ y)⌣ = y⌣ ;ᵣ x⌣`. -/
@[simp] lemma conv_comp (x y : A) : (x ;ᵣ y)⌣ = y⌣ ;ᵣ x⌣ := by
  have hiff : ∀ w : A, (x ;ᵣ y)⌣ ≤ w ↔ y⌣ ;ᵣ x⌣ ≤ w := fun w ↦ by
    rw [conv_le_iff, ← disjoint_compl_right_iff, ← disjoint_compl_right_iff,
      disjoint_iff, disjoint_iff, ← conv_compl, peirce_right, peirce_left,
      NonAssocRelAlg.conv_conv]
    have h := peirce_right (y⌣) (x⌣) (wᶜ)
    rw [NonAssocRelAlg.conv_conv] at h
    exact h.symm
  exact le_antisymm ((hiff (y⌣ ;ᵣ x⌣)).mpr le_rfl) ((hiff ((x ;ᵣ y)⌣)).mp le_rfl)

/-- Right residuation law `x ;ᵣ y ≤ z ↔ y ≤ (x⌣ ;ᵣ zᶜ)ᶜ`. -/
lemma comp_le_iff_le_right_residual (x y z : A) :
    x ;ᵣ y ≤ z ↔ y ≤ (x⌣ ;ᵣ zᶜ)ᶜ := by
  rw [← disjoint_compl_right_iff, ← disjoint_compl_right_iff,
    disjoint_iff, disjoint_iff, compl_compl, peirce_left, inf_comm]

/-- Left residuation law `x ;ᵣ y ≤ z ↔ x ≤ (zᶜ ;ᵣ y⌣)ᶜ`. -/
lemma comp_le_iff_le_left_residual (x y z : A) :
    x ;ᵣ y ≤ z ↔ x ≤ (zᶜ ;ᵣ y⌣)ᶜ := by
  rw [← disjoint_compl_right_iff, ← disjoint_compl_right_iff,
    disjoint_iff, disjoint_iff, compl_compl, peirce_right, inf_comm]

end BasicLaws

section UpstreamRelationAlgebraBridge

open scoped RelationAlgebra

/-- Construct an upstream `PaperLib.RelationAlgebra A` structure from a `RelAlg A`. -/
@[instance_reducible]
def RelAlg.toRelationAlgebra {A : Type u} [BooleanAlgebra A] (R : RelAlg A) :
    PaperLib.RelationAlgebra A where
  toBooleanAlgebra := inferInstance
  toMonoid :=
    { mul := R.relComp
      mul_assoc := R.comp_assoc
      one := R.relId
      one_mul := R.relId_comp
      mul_one := R.comp_relId }
  toStar := { star := R.conv }
  star_involutive := R.conv_conv
  star_mul := @conv_comp A _ R.toNonAssocRelAlg
  sup_mul := R.comp_sup_right
  star_sup := R.conv_sup
  inf_mul_eq_bot_iff x y z := by
    rw [inf_comm x, inf_comm y]
    exact R.peirce_right' y z x

@[simp] lemma RelAlg.toRelationAlgebra_mul {A : Type u} [BooleanAlgebra A] (R : RelAlg A)
    (x y : A) :
    @HMul.hMul A A A (@instHMul A R.toRelationAlgebra.toMonoid.toMul) x y = R.relComp x y := by
  unfold RelAlg.toRelationAlgebra; rfl

@[simp] lemma RelAlg.toRelationAlgebra_one {A : Type u} [BooleanAlgebra A] (R : RelAlg A) :
    @OfNat.ofNat A 1 (@One.toOfNat1 A R.toRelationAlgebra.toMonoid.toOne) = R.relId := by
  unfold RelAlg.toRelationAlgebra; rfl

@[simp] lemma RelAlg.toRelationAlgebra_star {A : Type u} [BooleanAlgebra A] (R : RelAlg A)
    (x : A) : @Star.star A R.toRelationAlgebra.toStar x = R.conv x := by
  unfold RelAlg.toRelationAlgebra; rfl

/-- View an upstream `PaperLib.RelationAlgebra A` as a `NonAssocRelAlg A`. -/
@[instance_reducible]
def NonAssocRelAlg.ofRelationAlgebra {A : Type u} (R : PaperLib.RelationAlgebra A) :
    @NonAssocRelAlg A R.toBooleanAlgebra :=
  let _ : PaperLib.RelationAlgebra A := R
  { relComp := R.toMonoid.mul
    conv := R.toStar.star
    relId := R.toMonoid.one
    relId_comp := R.toMonoid.one_mul
    comp_relId := R.toMonoid.mul_one
    conv_conv := R.star_involutive
    comp_sup_left := R.mul_sup
    comp_sup_right := R.sup_mul
    comp_bot := R.mul_bot
    bot_comp := R.bot_mul
    conv_sup := R.star_sup
    conv_bot := R.star_bot
    peirce_left' := fun x y z ↦ by
      rw [inf_comm (R.toMonoid.mul x y), inf_comm (R.toMonoid.mul (R.toStar.star x) z)]
      exact R.inf_mul_eq_bot_iff_left z x y
    peirce_right' := fun x y z ↦ by
      rw [inf_comm (R.toMonoid.mul x y), inf_comm (R.toMonoid.mul z (R.toStar.star y))]
      exact R.inf_mul_eq_bot_iff z x y }

/-- View an upstream `PaperLib.RelationAlgebra A` as a `RelAlg A`. -/
@[instance_reducible]
def RelAlg.ofRelationAlgebra {A : Type u} (R : PaperLib.RelationAlgebra A) :
    @RelAlg A R.toBooleanAlgebra :=
  { toNonAssocRelAlg := NonAssocRelAlg.ofRelationAlgebra R
    comp_assoc := R.toMonoid.mul_assoc }

@[simp] lemma RelAlg.ofRelationAlgebra_relComp {A : Type u} (R : PaperLib.RelationAlgebra A)
    (x y : A) : (RelAlg.ofRelationAlgebra R).relComp x y = R.toMonoid.mul x y := by
  unfold RelAlg.ofRelationAlgebra NonAssocRelAlg.ofRelationAlgebra; rfl

@[simp] lemma RelAlg.ofRelationAlgebra_conv {A : Type u} (R : PaperLib.RelationAlgebra A)
    (x : A) : (RelAlg.ofRelationAlgebra R).conv x = R.toStar.star x := by
  unfold RelAlg.ofRelationAlgebra NonAssocRelAlg.ofRelationAlgebra; rfl

@[simp] lemma RelAlg.ofRelationAlgebra_relId {A : Type u} (R : PaperLib.RelationAlgebra A) :
    (RelAlg.ofRelationAlgebra R).relId = R.toMonoid.one := by
  unfold RelAlg.ofRelationAlgebra NonAssocRelAlg.ofRelationAlgebra; rfl

private lemma monoid_eq_of_one_mul {M : Type u} {m₁ m₂ : Monoid M}
    (hone : m₁.toOne.one = m₂.toOne.one) (hmul : m₁.toMul.mul = m₂.toMul.mul) : m₁ = m₂ := by
  cases m₁
  cases m₂
  rename_i o₁ mu₁ ma₁ om₁ mo₁ np₁ nz₁ ns₁ o₂ mu₂ ma₂ om₂ mo₂ np₂ nz₂ ns₂
  have ho : o₁ = o₂ := by cases o₁; cases o₂; exact congrArg One.mk hone
  have hmu : mu₁ = mu₂ := by cases mu₁; cases mu₂; exact congrArg Mul.mk hmul
  subst ho hmu
  have hnp : np₁ = np₂ := by
    cases np₁
    cases np₂
    congr
    funext n x
    induction n with
    | zero => exact (nz₁ x).trans (nz₂ x).symm
    | succ n ih => exact (ns₁ n x).trans ((congrArg (· * x) ih).trans (ns₂ n x).symm)
  subst hnp
  rfl

private lemma relationAlgebra_eq_of_fields {A : Type u}
    {r₁ r₂ : PaperLib.RelationAlgebra A}
    (hB : r₁.toBooleanAlgebra = r₂.toBooleanAlgebra)
    (hone : r₁.toMonoid.toOne.one = r₂.toMonoid.toOne.one)
    (hmul : r₁.toMonoid.toMul.mul = r₂.toMonoid.toMul.mul)
    (hstar : r₁.toStar.star = r₂.toStar.star) :
    r₁ = r₂ := by
  cases r₁
  cases r₂
  rename_i ba₁ mon₁ st₁ _ _ _ _ _ ba₂ mon₂ st₂ _ _ _ _ _
  change ba₁ = ba₂ at hB
  subst hB
  have hm : mon₁ = mon₂ := monoid_eq_of_one_mul hone hmul
  have hs : st₁ = st₂ := by
    cases st₁
    cases st₂
    exact congrArg Star.mk hstar
  subst hm hs
  rfl

private lemma toRelationAlgebra_cast_ofRelationAlgebra {A : Type u} (B : BooleanAlgebra A)
    (r : PaperLib.RelationAlgebra A) (hB : r.toBooleanAlgebra = B) :
    @RelAlg.toRelationAlgebra A B
      (@cast (@RelAlg A r.toBooleanAlgebra) (@RelAlg A B) (congrArg (@RelAlg A) hB)
        (RelAlg.ofRelationAlgebra r)) = r := by
  subst B
  rw [cast_eq]
  exact relationAlgebra_eq_of_fields rfl rfl rfl rfl

/-- Equivalence between `RelAlg A` structures over a fixed `[BooleanAlgebra A]` and upstream
`PaperLib.RelationAlgebra A` structures sharing that `BooleanAlgebra` instance. -/
def relAlgEquivRelationAlgebra (A : Type u) [B : BooleanAlgebra A] :
    RelAlg A ≃ { R : PaperLib.RelationAlgebra A // R.toBooleanAlgebra = B } where
  toFun R := ⟨R.toRelationAlgebra, rfl⟩
  invFun R :=
    @cast (@RelAlg A R.val.toBooleanAlgebra) (RelAlg A) (congrArg (@RelAlg A) R.property)
      (RelAlg.ofRelationAlgebra R.val)
  left_inv R := by
    cases R
    rename_i toNA _
    cases toNA
    rfl
  right_inv R := by
    rcases R with ⟨r, hB⟩
    exact Subtype.ext (toRelationAlgebra_cast_ofRelationAlgebra B r hB)

end UpstreamRelationAlgebraBridge

section CompleteLaws

open scoped RelationAlgebra

variable {A : Type u} [CompleteBooleanAlgebra A] [NonAssocRelAlg A]

/-- In a complete `NonAssocRelAlg`, relative composition distributes over arbitrary joins on the
left argument. -/
lemma sSup_comp (S : Set A) (y : A) :
    sSup S ;ᵣ y = ⨆ x ∈ S, x ;ᵣ y := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ comp_mono_left y (le_sSup hx))
  rw [comp_le_iff_le_left_residual]
  refine sSup_le fun x hx ↦ ?_
  rw [← comp_le_iff_le_left_residual]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- In a complete `NonAssocRelAlg`, relative composition distributes over arbitrary joins on the
right argument. -/
lemma comp_sSup (x : A) (S : Set A) :
    x ;ᵣ sSup S = ⨆ y ∈ S, x ;ᵣ y := by
  refine le_antisymm ?_ (iSup₂_le fun y hy ↦ comp_mono_right x (le_sSup hy))
  rw [comp_le_iff_le_right_residual]
  refine sSup_le fun y hy ↦ ?_
  rw [← comp_le_iff_le_right_residual]
  exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)

/-- In a complete `NonAssocRelAlg`, converse distributes over arbitrary joins. -/
lemma conv_sSup (S : Set A) :
    (sSup S)⌣ = ⨆ x ∈ S, x⌣ := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ conv_mono (le_sSup hx))
  rw [conv_le_iff]
  refine sSup_le fun x hx ↦ ?_
  rw [← conv_le_iff]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

end CompleteLaws

/-! ### Herds and representations into binary relations -/

section HerdsAndReps

open scoped RelationAlgebra SetRel

/-- A Boolean subalgebra `H` of `SetRel U U` is a *herd* if it contains `SetRel.id` and is closed
under relational converse `SetRel.inv`. -/
def IsHerd {U : Type v} (H : BooleanSubalgebra (SetRel U U)) : Prop :=
  SetRel.id ∈ H ∧ ∀ R ∈ H, R.inv ∈ H

/-- Definitional unfolding of `RelationAlgebra.IsHerd`. -/
lemma isHerd_def {U : Type v} (H : BooleanSubalgebra (SetRel U U)) :
    IsHerd H = (SetRel.id ∈ H ∧ ∀ R ∈ H, R.inv ∈ H) := by
  unfold IsHerd; rfl

/-- Characterization of `RelationAlgebra.IsHerd`. -/
@[simp, grind =] lemma isHerd_iff {U : Type v} {H : BooleanSubalgebra (SetRel U U)} :
    IsHerd H ↔ SetRel.id ∈ H ∧ ∀ R ∈ H, R.inv ∈ H := by
  unfold IsHerd; rfl

/-- A bundled herd of binary relations on `U`. -/
structure Herd (U : Type v) where
  /-- Underlying Boolean subalgebra of `SetRel U U`. -/
  subalgebra : BooleanSubalgebra (SetRel U U)
  /-- Membership of the identity relation. -/
  id_mem' : SetRel.id ∈ subalgebra
  /-- Closure under relational converse. -/
  inv_mem' : ∀ R ∈ subalgebra, R.inv ∈ subalgebra

/-- Extensionality for `RelationAlgebra.Herd`. -/
@[ext] theorem Herd.ext {U : Type v} {H₁ H₂ : Herd U}
    (h : H₁.subalgebra = H₂.subalgebra) : H₁ = H₂ := by
  cases H₁; cases H₂; cases h; rfl

/-- Every `Herd` satisfies `RelationAlgebra.IsHerd`. -/
lemma Herd.isHerd {U : Type v} (H : Herd U) : IsHerd H.subalgebra :=
  ⟨H.id_mem', H.inv_mem'⟩

/-- A map `φ : A → SetRel U U` is a *herd embedding* (conditions `(q1)`–`(q3)` plus injectivity)
if it is an injective Boolean algebra homomorphism sending `relId` to `SetRel.id` and commuting
with converse. -/
structure IsHerdMap {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop where
  /-- Injectivity of the representation. -/
  injective : Function.Injective φ
  /-- Preservation of bottom: `φ ⊥ = ∅`. -/
  map_bot : φ ⊥ = ∅
  /-- Preservation of top: `φ ⊤ = Set.univ`. -/
  map_top : φ ⊤ = Set.univ
  /-- Preservation of identity: `φ relId = SetRel.id`. -/
  map_relId : φ NonAssocRelAlg.relId = SetRel.id
  /-- Preservation of binary joins. -/
  map_sup : ∀ a b : A, φ (a ⊔ b) = φ a ∪ φ b
  /-- Preservation of binary meets. -/
  map_inf : ∀ a b : A, φ (a ⊓ b) = φ a ∩ φ b
  /-- Preservation of complements. -/
  map_compl : ∀ a : A, φ aᶜ = (φ a)ᶜ
  /-- Preservation of converse. -/
  map_conv : ∀ a : A, φ (a⌣) = (φ a).inv

/-- A herd map induces a bijection onto a herd (its range subalgebra). -/
lemma IsHerdMap.range_isHerd {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsHerdMap φ) :
    ∃ H : Herd U, Set.range φ = (H.subalgebra : Set (SetRel U U)) := by
  refine ⟨{
    subalgebra := {
      carrier := Set.range φ
      supClosed' := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊔ b, hφ.map_sup a b⟩
      infClosed' := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, hφ.map_inf a b⟩
      compl_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨aᶜ, hφ.map_compl a⟩
      bot_mem' := ⟨⊥, hφ.map_bot⟩
    }
    id_mem' := ⟨NonAssocRelAlg.relId, hφ.map_relId⟩
    inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⌣, hφ.map_conv a⟩
  }, rfl⟩

/-- Order preservation and reflection of a herd map. -/
lemma IsHerdMap.le_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsHerdMap φ) {a b : A} : φ a ⊆ φ b ↔ a ≤ b := by
  constructor
  · intro h
    have hinf : φ (a ⊓ b) = φ a := by
      rw [hφ.map_inf]
      exact Set.inter_eq_left.mpr h
    exact inf_eq_left.mp (hφ.injective hinf)
  · intro h
    have hinf : φ (a ⊓ b) = φ a := by rw [inf_eq_left.mpr h]
    rw [hφ.map_inf] at hinf
    exact Set.inter_eq_left.mp hinf

/-- A map `φ : A → SetRel U U` is a *strong square representation* if it is a herd embedding
satisfying `φ (a ;ᵣ b) = φ a ○ φ b`. -/
def IsStrongSquareRep {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop :=
  IsHerdMap φ ∧ ∀ a b : A, φ (a ;ᵣ b) = φ a ○ φ b

/-- Characterization of `RelationAlgebra.IsStrongSquareRep`. -/
lemma isStrongSquareRep_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} :
    IsStrongSquareRep φ ↔ IsHerdMap φ ∧ ∀ a b : A, φ (a ;ᵣ b) = φ a ○ φ b := by
  unfold IsStrongSquareRep; rfl

/-- Underlying herd embedding of a strong square representation. -/
lemma IsStrongSquareRep.isHerdMap {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) : IsHerdMap φ :=
  hφ.1

/-- A map `φ : A → SetRel U U` is a *strong representation* on an equivalence relation
`E : SetRel U U` if it is an injective homomorphism into `(𝒫(E), ∪, ∩, E \ ·, ∅, E, ○, ⁻¹ , id)`.
-/
structure IsStrongRepOn {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) (E : SetRel U U) : Prop where
  /-- `E` is an equivalence relation on `U`. -/
  equiv : Equivalence (fun x y : U ↦ (x, y) ∈ E)
  /-- Injectivity of `φ`. -/
  injective : Function.Injective φ
  /-- `φ ⊥ = ∅`. -/
  map_bot : φ ⊥ = ∅
  /-- `φ ⊤ = E`. -/
  map_top : φ ⊤ = E
  /-- `φ relId = SetRel.id`. -/
  map_relId : φ NonAssocRelAlg.relId = SetRel.id
  /-- Preservation of binary joins. -/
  map_sup : ∀ a b : A, φ (a ⊔ b) = φ a ∪ φ b
  /-- Preservation of binary meets. -/
  map_inf : ∀ a b : A, φ (a ⊓ b) = φ a ∩ φ b
  /-- Relative complement inside `E`. -/
  map_compl : ∀ a : A, φ aᶜ = E \ φ a
  /-- Preservation of converse. -/
  map_conv : ∀ a : A, φ (a⌣) = (φ a).inv
  /-- Preservation of relative composition. -/
  map_comp : ∀ a b : A, φ (a ;ᵣ b) = φ a ○ φ b

/-- Every strong square representation is a strong representation on `Set.univ`. -/
lemma IsStrongSquareRep.toIsStrongRepOn {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) :
    IsStrongRepOn φ Set.univ :=
  { equiv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
    injective := hφ.1.injective
    map_bot := hφ.1.map_bot
    map_top := hφ.1.map_top
    map_relId := hφ.1.map_relId
    map_sup := hφ.1.map_sup
    map_inf := hφ.1.map_inf
    map_compl := fun a ↦ by rw [hφ.1.map_compl, Set.compl_eq_univ_sdiff]
    map_conv := hφ.1.map_conv
    map_comp := hφ.2 }

/-- Order preservation and reflection for a strong representation on an equivalence `E`. -/
lemma IsStrongRepOn.le_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E) {a b : A} :
    φ a ⊆ φ b ↔ a ≤ b := by
  constructor
  · intro h
    have hinf : φ (a ⊓ b) = φ a := by rw [hφ.map_inf]; exact Set.inter_eq_left.mpr h
    exact inf_eq_left.mp (hφ.injective hinf)
  · intro h
    have hinf : φ (a ⊓ b) = φ a := by rw [inf_eq_left.mpr h]
    rw [hφ.map_inf] at hinf
    exact Set.inter_eq_left.mp hinf

/-- A map `φ : A → SetRel U U` is a *qualitative representation* if it is a herd embedding
satisfying `φ a ○ φ b ⊆ φ c ↔ a ;ᵣ b ≤ c` for all `a, b, c : A`. -/
def IsQualRep {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop :=
  IsHerdMap φ ∧ ∀ a b c : A, φ a ○ φ b ⊆ φ c ↔ a ;ᵣ b ≤ c

/-- Characterization of `RelationAlgebra.IsQualRep`. -/
lemma isQualRep_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} :
    IsQualRep φ ↔ IsHerdMap φ ∧ ∀ a b c : A, φ a ○ φ b ⊆ φ c ↔ a ;ᵣ b ≤ c := by
  unfold IsQualRep; rfl

/-- Underlying herd embedding of a qualitative representation. -/
lemma IsQualRep.isHerdMap {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsQualRep φ) : IsHerdMap φ :=
  hφ.1

/-- A map `φ : A → SetRel U U` is a *feeble representation* if it is a herd embedding satisfying
`φ a ○ φ b ⊆ φ (a ;ᵣ b)` for all `a, b : A`. -/
def IsFeebleRep {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop :=
  IsHerdMap φ ∧ ∀ a b : A, φ a ○ φ b ⊆ φ (a ;ᵣ b)

/-- Characterization of `RelationAlgebra.IsFeebleRep`. -/
lemma isFeebleRep_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} :
    IsFeebleRep φ ↔ IsHerdMap φ ∧ ∀ a b : A, φ a ○ φ b ⊆ φ (a ;ᵣ b) := by
  unfold IsFeebleRep; rfl

/-- Underlying herd embedding of a feeble representation. -/
lemma IsFeebleRep.isHerdMap {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsFeebleRep φ) : IsHerdMap φ :=
  hφ.1

/-- Every strong square representation is a qualitative representation. -/
lemma IsStrongSquareRep.isQualRep {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) : IsQualRep φ :=
  ⟨hφ.1, fun a b c ↦ by rw [← hφ.2, hφ.1.le_iff]⟩

/-- Every qualitative representation is a feeble representation. -/
lemma IsQualRep.isFeebleRep {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsQualRep φ) : IsFeebleRep φ :=
  ⟨hφ.1, fun a b ↦ (hφ.2 a b (a ;ᵣ b)).mpr le_rfl⟩

/-- `A` is strongly representable (with base and equivalence in `Type u`). -/
def IsStronglyRepresentable (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] : Prop :=
  ∃ (U : Type u) (φ : A → SetRel U U) (E : SetRel U U), IsStrongRepOn φ E

/-- Characterization of `RelationAlgebra.IsStronglyRepresentable`. -/
lemma isStronglyRepresentable_iff {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A] :
    IsStronglyRepresentable A ↔
      ∃ (U : Type u) (φ : A → SetRel U U) (E : SetRel U U), IsStrongRepOn φ E := by
  unfold IsStronglyRepresentable; rfl

/-- `A` is strongly square representable (with base in `Type u`). -/
def IsStronglySquareRepresentable (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] : Prop :=
  ∃ (U : Type u) (φ : A → SetRel U U), IsStrongSquareRep φ

/-- Characterization of `RelationAlgebra.IsStronglySquareRepresentable`. -/
lemma isStronglySquareRepresentable_iff {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A] :
    IsStronglySquareRepresentable A ↔
      ∃ (U : Type u) (φ : A → SetRel U U), IsStrongSquareRep φ := by
  unfold IsStronglySquareRepresentable; rfl

/-- `A` is qualitatively representable (with base in `Type u`). -/
def IsQualitativelyRepresentable (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] : Prop :=
  ∃ (U : Type u) (φ : A → SetRel U U), IsQualRep φ

/-- Characterization of `RelationAlgebra.IsQualitativelyRepresentable`. -/
lemma isQualitativelyRepresentable_iff {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A] :
    IsQualitativelyRepresentable A ↔ ∃ (U : Type u) (φ : A → SetRel U U), IsQualRep φ := by
  unfold IsQualitativelyRepresentable; rfl

/-- `A` is feebly representable (with base in `Type u`). -/
def IsFeeblyRepresentable (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] : Prop :=
  ∃ (U : Type u) (φ : A → SetRel U U), IsFeebleRep φ

/-- Characterization of `RelationAlgebra.IsFeeblyRepresentable`. -/
lemma isFeeblyRepresentable_iff {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A] :
    IsFeeblyRepresentable A ↔ ∃ (U : Type u) (φ : A → SetRel U U), IsFeebleRep φ := by
  unfold IsFeeblyRepresentable; rfl

/-- Pulling back a binary relation along a function `f : W → U`. -/
private def comapRel {W : Type w} {U : Type v} (f : W → U) (R : SetRel U U) : SetRel W W :=
  Prod.map f f ⁻¹' R

private lemma comapRel_id {W : Type w} {U : Type v} (f : W → U) (hf : Function.Injective f) :
    comapRel f (SetRel.id : SetRel U U) = SetRel.id := by
  ext ⟨x, y⟩; simp [comapRel, hf.eq_iff]

private lemma comapRel_inv {W : Type w} {U : Type v} (f : W → U) (R : SetRel U U) :
    comapRel f R.inv = (comapRel f R).inv := by
  ext ⟨x, y⟩; rfl

private lemma comapRel_comp_of_equiv {W : Type w} {U : Type v} (e : W ≃ U) (R S : SetRel U U) :
    comapRel e (R ○ S) = comapRel e R ○ comapRel e S := by
  ext ⟨x, y⟩
  simp only [comapRel, Set.mem_preimage, Prod.map_apply, SetRel.mem_comp]
  exact ⟨fun ⟨z, hxz, hzy⟩ ↦ ⟨e.symm z, by simpa using hxz, by simpa using hzy⟩,
    fun ⟨z, hxz, hzy⟩ ↦ ⟨e z, hxz, hzy⟩⟩

private lemma comapRel_subset_iff_of_equiv {W : Type w} {U : Type v} (e : W ≃ U)
    {R S : SetRel U U} : comapRel e R ⊆ comapRel e S ↔ R ⊆ S := by
  constructor
  · intro h ⟨x, y⟩ hxy
    have hx := @h (e.symm x, e.symm y) (by simpa [comapRel] using hxy)
    simpa [comapRel] using hx
  · intro h ⟨x, y⟩ hxy; exact h hxy

private lemma comapRel_inj_of_equiv {W : Type w} {U : Type v} (e : W ≃ U) :
    Function.Injective (comapRel (W := W) (U := U) e) := by
  intro R S h
  ext ⟨x, y⟩
  have hx := congrArg (fun T ↦ (e.symm x, e.symm y) ∈ T) h
  simpa [comapRel] using hx

/-- Transporting a herd embedding along a bijection `e : W ≃ U`. -/
lemma IsHerdMap.comap_equiv {A : Type u} {U : Type v} {W : Type w}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsHerdMap φ) (e : W ≃ U) :
    IsHerdMap (fun a ↦ Prod.map e e ⁻¹' φ a : A → SetRel W W) := by
  change IsHerdMap (fun a ↦ comapRel e (φ a))
  exact
    { injective := (comapRel_inj_of_equiv e).comp hφ.injective
      map_bot := by simp [hφ.map_bot, comapRel]
      map_top := by simp [hφ.map_top, comapRel]
      map_relId := by simp [hφ.map_relId, comapRel_id e e.injective]
      map_sup := fun a b ↦ by ext ⟨x, y⟩; simp [comapRel, hφ.map_sup]
      map_inf := fun a b ↦ by ext ⟨x, y⟩; simp [comapRel, hφ.map_inf]
      map_compl := fun a ↦ by ext ⟨x, y⟩; simp [comapRel, hφ.map_compl]
      map_conv := fun a ↦ by simp [hφ.map_conv, comapRel_inv] }

/-- Transporting a qualitative representation along a bijection `e : W ≃ U`. -/
lemma IsQualRep.comap_equiv {A : Type u} {U : Type v} {W : Type w}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsQualRep φ) (e : W ≃ U) :
    IsQualRep (fun a ↦ Prod.map e e ⁻¹' φ a : A → SetRel W W) :=
  ⟨hφ.1.comap_equiv e, fun a b c ↦ by
    change comapRel e (φ a) ○ comapRel e (φ b) ⊆ comapRel e (φ c) ↔ _
    rw [← comapRel_comp_of_equiv e, comapRel_subset_iff_of_equiv e, hφ.2]⟩

/-- Transporting a feeble representation along a bijection `e : W ≃ U`. -/
lemma IsFeebleRep.comap_equiv {A : Type u} {U : Type v} {W : Type w}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsFeebleRep φ)
    (e : W ≃ U) :
    IsFeebleRep (fun a ↦ Prod.map e e ⁻¹' φ a : A → SetRel W W) :=
  ⟨hφ.1.comap_equiv e, fun a b ↦ by
    change comapRel e (φ a) ○ comapRel e (φ b) ⊆ comapRel e (φ (a ;ᵣ b))
    rw [← comapRel_comp_of_equiv e, comapRel_subset_iff_of_equiv e]; exact hφ.2 a b⟩

/-- Transporting a strong square representation along a bijection `e : W ≃ U`. -/
lemma IsStrongSquareRep.comap_equiv {A : Type u} {U : Type v} {W : Type w}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ)
    (e : W ≃ U) :
    IsStrongSquareRep (fun a ↦ Prod.map e e ⁻¹' φ a : A → SetRel W W) :=
  ⟨hφ.1.comap_equiv e, fun a b ↦ by
    change comapRel e (φ (a ;ᵣ b)) = comapRel e (φ a) ○ comapRel e (φ b)
    rw [hφ.2, comapRel_comp_of_equiv e]⟩

/-- Transporting a strong representation on `E` along a bijection `e : W ≃ U`. -/
lemma IsStrongRepOn.comap_equiv {A : Type u} {U : Type v} {W : Type w}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U} {E : SetRel U U}
    (hφ : IsStrongRepOn φ E) (e : W ≃ U) :
    IsStrongRepOn (fun a ↦ Prod.map e e ⁻¹' φ a : A → SetRel W W) (Prod.map e e ⁻¹' E) :=
  { equiv := ⟨fun x ↦ hφ.equiv.refl (e x), fun h ↦ hφ.equiv.symm h,
      fun h₁ h₂ ↦ hφ.equiv.trans h₁ h₂⟩
    injective := (comapRel_inj_of_equiv e).comp hφ.injective
    map_bot := by simp [hφ.map_bot]
    map_top := by simp [hφ.map_top]
    map_relId := by
      change comapRel e (φ NonAssocRelAlg.relId) = SetRel.id
      rw [hφ.map_relId, comapRel_id e e.injective]
    map_sup := fun a b ↦ by ext ⟨x, y⟩; simp [hφ.map_sup]
    map_inf := fun a b ↦ by ext ⟨x, y⟩; simp [hφ.map_inf]
    map_compl := fun a ↦ by ext ⟨x, y⟩; simp [hφ.map_compl]
    map_conv := fun a ↦ by
      change comapRel e (φ (a⌣)) = (comapRel e (φ a)).inv
      rw [hφ.map_conv, comapRel_inv]
    map_comp := fun a b ↦ by
      change comapRel e (φ (a ;ᵣ b)) = comapRel e (φ a) ○ comapRel e (φ b)
      rw [hφ.map_comp, comapRel_comp_of_equiv e] }

/-- Lifting a herd embedding to `ULift.{w} U`. -/
lemma IsHerdMap.ulift {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsHerdMap φ) :
    IsHerdMap (fun a ↦ Prod.map ULift.down ULift.down ⁻¹' φ a :
      A → SetRel (ULift.{w} U) (ULift.{w} U)) :=
  hφ.comap_equiv Equiv.ulift

/-- Lifting a qualitative representation to `ULift.{w} U`. -/
lemma IsQualRep.ulift {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsQualRep φ) :
    IsQualRep (fun a ↦ Prod.map ULift.down ULift.down ⁻¹' φ a :
      A → SetRel (ULift.{w} U) (ULift.{w} U)) :=
  hφ.comap_equiv Equiv.ulift

/-- Lifting a feeble representation to `ULift.{w} U`. -/
lemma IsFeebleRep.ulift {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsFeebleRep φ) :
    IsFeebleRep (fun a ↦ Prod.map ULift.down ULift.down ⁻¹' φ a :
      A → SetRel (ULift.{w} U) (ULift.{w} U)) :=
  hφ.comap_equiv Equiv.ulift

/-- Lifting a strong square representation to `ULift.{w} U`. -/
lemma IsStrongSquareRep.ulift {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) :
    IsStrongSquareRep (fun a ↦ Prod.map ULift.down ULift.down ⁻¹' φ a :
      A → SetRel (ULift.{w} U) (ULift.{w} U)) :=
  hφ.comap_equiv Equiv.ulift

/-- Lifting a strong representation on `E` to `ULift.{w} U`. -/
lemma IsStrongRepOn.ulift {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E) :
    IsStrongRepOn
      (fun a ↦ Prod.map ULift.down ULift.down ⁻¹' φ a :
        A → SetRel (ULift.{w} U) (ULift.{w} U))
      (Prod.map ULift.down ULift.down ⁻¹' E) :=
  hφ.comap_equiv Equiv.ulift

/-- Any strong representation on `E` forces associativity of relative composition. -/
lemma IsStrongRepOn.comp_assoc {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E) (x y z : A) :
    (x ;ᵣ y) ;ᵣ z = x ;ᵣ (y ;ᵣ z) := by
  apply hφ.injective
  rw [hφ.map_comp, hφ.map_comp, hφ.map_comp, hφ.map_comp]
  exact SetRel.comp_assoc (φ x) (φ y) (φ z)

/-- Any strong square representation forces associativity of relative composition. -/
lemma IsStrongSquareRep.comp_assoc {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) (x y z : A) :
    (x ;ᵣ y) ;ᵣ z = x ;ᵣ (y ;ᵣ z) :=
  hφ.toIsStrongRepOn.comp_assoc x y z

section UpstreamRepBridge

open scoped FirstOrder
open PaperLib (FullRelAlgebra EquivRelAlgebra)
open PaperLib.RelationAlgebra (Signature reductLang mkReductEmbedding
  ProperRepresentation SquareProperRepresentation IsRepresentable IsSquareRepresentable)

/-- Convert a strong square representation of an upstream `PaperLib.RelationAlgebra A` into a
`PaperLib.RelationAlgebra.SquareProperRepresentation (Set.univ : Signature) A U`. -/
noncomputable def IsStrongSquareRep.toSquareProperRepresentation {A : Type u} {U : Type v}
    [R : PaperLib.RelationAlgebra A] {φ : A → SetRel U U}
    (hφ : @IsStrongSquareRep A U R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R) φ) :
    SquareProperRepresentation (Set.univ : Signature) A U :=
  let _ : BooleanAlgebra A := R.toBooleanAlgebra
  let _ : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  let f : A ↪[reductLang (Set.univ : Signature)] FullRelAlgebra U :=
    mkReductEmbedding (Set.univ : Signature) (fun a ↦ PaperLib.FullRelAlgebra.ofSetRel (φ a))
      (fun _ _ h ↦ hφ.1.injective (congrArg PaperLib.FullRelAlgebra.toSetRel h))
      (fun _ ↦ PaperLib.FullRelAlgebra.ext
        (hφ.1.map_bot.trans PaperLib.FullRelAlgebra.toSetRel_bot.symm))
      (fun _ ↦ PaperLib.FullRelAlgebra.ext
        (hφ.1.map_top.trans PaperLib.FullRelAlgebra.toSetRel_top.symm))
      (fun _ x ↦ PaperLib.FullRelAlgebra.ext ((hφ.1.map_compl x).trans
        (PaperLib.FullRelAlgebra.toSetRel_compl _).symm))
      (fun _ x y ↦ PaperLib.FullRelAlgebra.ext ((hφ.1.map_sup x y).trans
        (PaperLib.FullRelAlgebra.toSetRel_sup _ _).symm))
      (fun _ x y ↦ PaperLib.FullRelAlgebra.ext ((hφ.1.map_inf x y).trans
        (PaperLib.FullRelAlgebra.toSetRel_inf _ _).symm))
      (fun _ ↦ PaperLib.FullRelAlgebra.ext
        (hφ.1.map_relId.trans PaperLib.FullRelAlgebra.toSetRel_one.symm))
      (fun _ x ↦ PaperLib.FullRelAlgebra.ext ((hφ.1.map_conv x).trans
        (PaperLib.FullRelAlgebra.toSetRel_star _).symm))
      (fun _ x y ↦ PaperLib.FullRelAlgebra.ext ((hφ.2 x y).trans
        (PaperLib.FullRelAlgebra.toSetRel_mul _ _).symm))
  PaperLib.RelationAlgebra.SquareProperRepresentation.ofEmbedding f

/-- Underlying `A → SetRel U U` map extracted from a `SquareProperRepresentation`. -/
def SquareProperRepresentation.toStrongSquareRepFun {A : Type u} {U : Type v}
    [R : PaperLib.RelationAlgebra A] (rep : SquareProperRepresentation (Set.univ : Signature) A U)
    (a : A) : SetRel U U :=
  (rep.toEmbedding a).toSetRel

/-- Every `SquareProperRepresentation Set.univ A U` induces a strong square representation into
`SetRel U U`. -/
lemma SquareProperRepresentation.isStrongSquareRep {A : Type u} {U : Type v}
    [R : PaperLib.RelationAlgebra A] (rep : SquareProperRepresentation (Set.univ : Signature) A U) :
    @IsStrongSquareRep A U R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R)
      (SquareProperRepresentation.toStrongSquareRepFun rep) := by
  let _ : BooleanAlgebra A := R.toBooleanAlgebra
  let _ : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  refine ⟨⟨fun a b hab ↦ rep.toEmbedding.injective (PaperLib.FullRelAlgebra.ext hab), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (rep.toEmbedding ⊥).toSetRel = ∅
    rw [PaperLib.RelationAlgebra.Embedding.map_bot_of_zero_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_bot]
  · change (rep.toEmbedding ⊤).toSetRel = Set.univ
    rw [PaperLib.RelationAlgebra.Embedding.map_top_of_top_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_top]
  · change (rep.toEmbedding (1 : A)).toSetRel = SetRel.id
    rw [PaperLib.RelationAlgebra.Embedding.map_one_of_id_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_one]
  · intro a b
    change (rep.toEmbedding (a ⊔ b)).toSetRel = _
    rw [PaperLib.RelationAlgebra.Embedding.map_sup_of_add_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_sup]
    rfl
  · intro a b
    change (rep.toEmbedding (a ⊓ b)).toSetRel = _
    rw [PaperLib.RelationAlgebra.Embedding.map_inf_of_meet_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_inf]
    rfl
  · intro a
    change (rep.toEmbedding aᶜ).toSetRel = _
    rw [PaperLib.RelationAlgebra.Embedding.map_compl_of_compl_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_compl]
    rfl
  · intro a
    change (rep.toEmbedding (star a)).toSetRel = _
    rw [PaperLib.RelationAlgebra.Embedding.map_star_of_conv_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_star]
    rfl
  · intro a b
    change (rep.toEmbedding (a * b)).toSetRel = _
    rw [PaperLib.RelationAlgebra.Embedding.map_mul_of_comp_mem rep.toEmbedding (Set.mem_univ _),
      PaperLib.FullRelAlgebra.toSetRel_mul]
    rfl

/-- Characterization of `SquareProperRepresentation (Set.univ : Signature) A U` via
`IsStrongSquareRep`. -/
theorem isStrongSquareRep_iff_squareProperRepresentation (A : Type u)
    [R : PaperLib.RelationAlgebra A] (U : Type v) :
    (∃ φ : A → SetRel U U,
      @IsStrongSquareRep A U R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R) φ) ↔
      Nonempty (SquareProperRepresentation (Set.univ : Signature) A U) :=
  ⟨fun ⟨_, hφ⟩ ↦ ⟨hφ.toSquareProperRepresentation⟩,
    fun ⟨rep⟩ ↦ ⟨SquareProperRepresentation.toStrongSquareRepFun rep,
      SquareProperRepresentation.isStrongSquareRep rep⟩⟩

/-- Strong square representability over `U` agrees with `SquareProperRepresentation Set.univ`. -/
theorem isStrongSquareRep_iff_squareProperRepresentation_of_relAlg (A : Type u) [BooleanAlgebra A]
    [R : RelAlg A] (U : Type v) :
    (∃ φ : A → SetRel U U, IsStrongSquareRep φ) ↔
      let _ : PaperLib.RelationAlgebra A := R.toRelationAlgebra
      Nonempty (SquareProperRepresentation (Set.univ : Signature) A U) := by
  let R' := R.toRelationAlgebra
  have h1 : @IsStrongSquareRep A U R'.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R') =
      @IsStrongSquareRep A U ‹BooleanAlgebra A› R.toNonAssocRelAlg := by
    have hNA : NonAssocRelAlg.ofRelationAlgebra R' = R.toNonAssocRelAlg := by
      cases R
      rename_i toNA _
      cases toNA
      rfl
    change @IsStrongSquareRep A U ‹BooleanAlgebra A› (NonAssocRelAlg.ofRelationAlgebra R') = _
    rw [hNA]
  simpa [h1] using isStrongSquareRep_iff_squareProperRepresentation A (R := R') U

/-- Any strong square representation of a `NonAssocRelAlg` yields an associative `RelAlg`
structure and a `SquareProperRepresentation (Set.univ : Signature) A U`. -/
theorem IsStrongSquareRep.exists_squareProperRepresentation {A : Type u} {U : Type v}
    [BooleanAlgebra A] [NA : NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) :
    ∃ R : RelAlg A,
      R.toNonAssocRelAlg = NA ∧
      let _ : PaperLib.RelationAlgebra A := R.toRelationAlgebra
      Nonempty (SquareProperRepresentation (Set.univ : Signature) A U) := by
  let R : RelAlg A := { toNonAssocRelAlg := NA, comp_assoc := hφ.comp_assoc }
  refine ⟨R, rfl, ?_⟩
  exact (isStrongSquareRep_iff_squareProperRepresentation_of_relAlg A (R := R) U).mp ⟨φ, hφ⟩

/-- Any upstream `IsSquareRepresentable (Set.univ : Signature) A` implies strong square
representability. -/
theorem isStronglySquareRepresentable_of_isSquareRepresentable {A : Type u}
    [R : PaperLib.RelationAlgebra A] (h : IsSquareRepresentable (Set.univ : Signature) A) :
    @IsStronglySquareRepresentable A R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R) := by
  obtain ⟨U, ⟨rep⟩⟩ := h
  let _ : BooleanAlgebra A := R.toBooleanAlgebra
  let _ : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  exact ⟨ULift.{u} U, _, (SquareProperRepresentation.isStrongSquareRep rep).ulift⟩

/-- Convert a strong generalized representation `IsStrongRepOn φ {p | s.r p.1 p.2}` into a
`PaperLib.RelationAlgebra.ProperRepresentation (Set.univ : Signature) A U s`. -/
noncomputable def IsStrongRepOn.toProperRepresentation {A : Type u} {U : Type v}
    [R : PaperLib.RelationAlgebra A] {s : Setoid U} {φ : A → SetRel U U}
    (hφ : @IsStrongRepOn A U R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R)
      φ {p : U × U | s.r p.1 p.2}) :
    ProperRepresentation (Set.univ : Signature) A U s :=
  let _ : BooleanAlgebra A := R.toBooleanAlgebra
  let _ : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  have hsub : ∀ a : A, φ a ⊆ {p : U × U | s.r p.1 p.2} := fun a ↦
    (hφ.le_iff.mpr le_top).trans_eq hφ.map_top
  have hto : ∀ a : A, (PaperLib.EquivRelAlgebra.ofSetRel s (φ a)).toSetRel = φ a := fun a ↦
    PaperLib.EquivRelAlgebra.toSetRel_ofSetRel_of_subset (hsub a)
  let f : A ↪[reductLang (Set.univ : Signature)] EquivRelAlgebra s :=
    mkReductEmbedding (Set.univ : Signature) (fun a ↦ PaperLib.EquivRelAlgebra.ofSetRel s (φ a))
      (fun a b h ↦ hφ.injective <|
        (hto a).symm.trans ((congrArg PaperLib.EquivRelAlgebra.toSetRel h).trans (hto b)))
      (fun _ ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto ⊥).trans (hφ.map_bot.trans PaperLib.EquivRelAlgebra.toSetRel_bot.symm))
      (fun _ ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto ⊤).trans (hφ.map_top.trans PaperLib.EquivRelAlgebra.toSetRel_top.symm))
      (fun _ x ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto xᶜ).trans ((hφ.map_compl x).trans
          (by rw [PaperLib.EquivRelAlgebra.toSetRel_compl, hto x])))
      (fun _ x y ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto (x ⊔ y)).trans ((hφ.map_sup x y).trans
          (by rw [PaperLib.EquivRelAlgebra.toSetRel_sup, hto x, hto y])))
      (fun _ x y ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto (x ⊓ y)).trans ((hφ.map_inf x y).trans
          (by rw [PaperLib.EquivRelAlgebra.toSetRel_inf, hto x, hto y])))
      (fun _ ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto 1).trans (hφ.map_relId.trans PaperLib.EquivRelAlgebra.toSetRel_one.symm))
      (fun _ x ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto (star x)).trans ((hφ.map_conv x).trans
          (by rw [PaperLib.EquivRelAlgebra.toSetRel_star, hto x])))
      (fun _ x y ↦ PaperLib.EquivRelAlgebra.toSetRel_injective <|
        (hto (x * y)).trans ((hφ.map_comp x y).trans
          (by rw [PaperLib.EquivRelAlgebra.toSetRel_mul, hto x, hto y])))
  PaperLib.RelationAlgebra.ProperRepresentation.ofEmbedding f

/-- Underlying `A → SetRel U U` map extracted from a generalized `ProperRepresentation`. -/
def ProperRepresentation.toStrongRepFun {A : Type u} {U : Type v} {s : Setoid U}
    [R : PaperLib.RelationAlgebra A] (rep : ProperRepresentation (Set.univ : Signature) A U s)
    (a : A) : SetRel U U :=
  (rep.toEmbedding a).toSetRel

/-- Every generalized `ProperRepresentation Set.univ A U s` induces a strong representation on `s`.
-/
lemma ProperRepresentation.isStrongRepOn {A : Type u} {U : Type v} {s : Setoid U}
    [R : PaperLib.RelationAlgebra A] (rep : ProperRepresentation (Set.univ : Signature) A U s) :
    @IsStrongRepOn A U R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R)
      (ProperRepresentation.toStrongRepFun rep) {p : U × U | s.r p.1 p.2} := by
  let _ : BooleanAlgebra A := R.toBooleanAlgebra
  let _ : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  refine
    { equiv := s.iseqv
      injective := fun a b hab ↦
        rep.toEmbedding.injective (PaperLib.EquivRelAlgebra.toSetRel_injective hab)
      map_bot := by
        change (rep.toEmbedding ⊥).toSetRel = ∅
        rw [PaperLib.RelationAlgebra.Embedding.map_bot_of_zero_mem rep.toEmbedding (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_bot]
      map_top := by
        change (rep.toEmbedding ⊤).toSetRel = {p | s.r p.1 p.2}
        rw [PaperLib.RelationAlgebra.Embedding.map_top_of_top_mem rep.toEmbedding (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_top]
      map_relId := by
        change (rep.toEmbedding (1 : A)).toSetRel = SetRel.id
        rw [PaperLib.RelationAlgebra.Embedding.map_one_of_id_mem rep.toEmbedding (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_one]
      map_sup := fun a b ↦ by
        change (rep.toEmbedding (a ⊔ b)).toSetRel = _
        rw [PaperLib.RelationAlgebra.Embedding.map_sup_of_add_mem rep.toEmbedding (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_sup]
        rfl
      map_inf := fun a b ↦ by
        change (rep.toEmbedding (a ⊓ b)).toSetRel = _
        rw [PaperLib.RelationAlgebra.Embedding.map_inf_of_meet_mem rep.toEmbedding (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_inf]
        rfl
      map_compl := fun a ↦ by
        change (rep.toEmbedding aᶜ).toSetRel = _
        rw [PaperLib.RelationAlgebra.Embedding.map_compl_of_compl_mem rep.toEmbedding
            (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_compl]
        rfl
      map_conv := fun a ↦ by
        change (rep.toEmbedding (star a)).toSetRel = _
        rw [PaperLib.RelationAlgebra.Embedding.map_star_of_conv_mem rep.toEmbedding
            (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_star]
        rfl
      map_comp := fun a b ↦ by
        change (rep.toEmbedding (a * b)).toSetRel = _
        rw [PaperLib.RelationAlgebra.Embedding.map_mul_of_comp_mem rep.toEmbedding (Set.mem_univ _),
          PaperLib.EquivRelAlgebra.toSetRel_mul]
        rfl }

/-- Characterization of `ProperRepresentation (Set.univ : Signature) A U s` via `IsStrongRepOn`. -/
theorem isStrongRepOn_iff_properRepresentation (A : Type u) [R : PaperLib.RelationAlgebra A]
    (U : Type v) (s : Setoid U) :
    (∃ φ : A → SetRel U U,
      @IsStrongRepOn A U R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R)
        φ {p : U × U | s.r p.1 p.2}) ↔
      Nonempty (ProperRepresentation (Set.univ : Signature) A U s) :=
  ⟨fun ⟨_, hφ⟩ ↦ ⟨hφ.toProperRepresentation⟩,
    fun ⟨rep⟩ ↦ ⟨ProperRepresentation.toStrongRepFun rep,
      ProperRepresentation.isStrongRepOn rep⟩⟩

/-- Any upstream `IsRepresentable (Set.univ : Signature) A` implies strong representability. -/
theorem isStronglyRepresentable_of_isRepresentable {A : Type u}
    [R : PaperLib.RelationAlgebra A] (h : IsRepresentable (Set.univ : Signature) A) :
    @IsStronglyRepresentable A R.toBooleanAlgebra (NonAssocRelAlg.ofRelationAlgebra R) := by
  obtain ⟨U, s, ⟨rep⟩⟩ := h
  let _ : BooleanAlgebra A := R.toBooleanAlgebra
  let _ : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  exact ⟨ULift.{u} U, _, _, (ProperRepresentation.isStrongRepOn rep).ulift⟩

end UpstreamRepBridge

end HerdsAndReps

/-! ### Atom-wise characterizations of representations -/

section AtomRepChar

open scoped RelationAlgebra SetRel

/-- A map `φ : A → SetRel U U` is *atom-covering* if every pair `(x, y) : U × U` belongs to
`φ a` for some atom `a` of `A`. This holds automatically when `A` is finite. -/
def IsAtomCovering {A : Type u} {U : Type v} [PartialOrder A] [OrderBot A]
    (φ : A → SetRel U U) : Prop :=
  ∀ p : U × U, ∃ a : {a : A // IsAtom a}, p ∈ φ a.val

/-- Characterization of `RelationAlgebra.IsAtomCovering`. -/
lemma isAtomCovering_iff {A : Type u} {U : Type v} [PartialOrder A] [OrderBot A]
    {φ : A → SetRel U U} :
    IsAtomCovering φ ↔ ∀ p : U × U, ∃ a : {a : A // IsAtom a}, p ∈ φ a.val := by
  unfold IsAtomCovering; rfl

/-- For a finite Boolean algebra, any herd embedding is atom-covering. -/
lemma IsHerdMap.isAtomCovering_of_finite {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Finite A] {φ : A → SetRel U U} (hφ : IsHerdMap φ) :
    IsAtomCovering φ := by
  intro p
  have htop : (⊤ : A) = (BooleanAlgebra.atomsBelow (⊤ : A)).sup Subtype.val :=
    (BooleanAlgebra.sup_atomsBelow (⊤ : A)).symm
  have hp : p ∈ φ ((BooleanAlgebra.atomsBelow (⊤ : A)).sup Subtype.val) := by
    rw [← htop, hφ.map_top]; trivial
  have hfin : ∀ s : Finset {a : A // IsAtom a},
      p ∈ φ (s.sup Subtype.val) → ∃ a ∈ s, p ∈ φ a.val := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [hφ.map_bot]
    | @insert a s ha ih =>
      rw [Finset.sup_insert, hφ.map_sup]
      rintro (hpa | hps)
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · obtain ⟨b, hbs, hpb⟩ := ih hps
        exact ⟨b, Finset.mem_insert_of_mem hbs, hpb⟩
  obtain ⟨a, -, hpa⟩ := hfin (BooleanAlgebra.atomsBelow (⊤ : A)) hp
  exact ⟨a, hpa⟩

/-- Atom-wise condition for strong square representability: forward witness property whenever
`(a ; b) ⊓ c ≠ ⊥`, together with forbidden-triple avoidance (feeble atom condition). -/
def SatisfiesStrongAtomCond {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop :=
  (∀ a b c : {x : A // IsAtom x},
    (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ →
      ∀ x y : U, (x, y) ∈ φ c.val → ∃ z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val) ∧
  (∀ a b c : {x : A // IsAtom x},
    (∃ x y z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val ∧ (x, y) ∈ φ c.val) →
      (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥)

/-- Characterization of `RelationAlgebra.SatisfiesStrongAtomCond`. -/
lemma satisfiesStrongAtomCond_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} :
    SatisfiesStrongAtomCond φ ↔
      (∀ a b c : {x : A // IsAtom x},
        (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ →
          ∀ x y : U, (x, y) ∈ φ c.val → ∃ z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val) ∧
      (∀ a b c : {x : A // IsAtom x},
        (∃ x y z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val ∧ (x, y) ∈ φ c.val) →
          (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥) := by
  unfold SatisfiesStrongAtomCond; rfl

/-- Atom-wise condition (Q2) for qualitative representability. -/
def SatisfiesQualAtomCond {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop :=
  ∀ a b c : {x : A // IsAtom x},
    (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ ↔
      ∃ x y z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val ∧ (x, y) ∈ φ c.val

/-- Characterization of `RelationAlgebra.SatisfiesQualAtomCond`. -/
lemma satisfiesQualAtomCond_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} :
    SatisfiesQualAtomCond φ ↔
      ∀ a b c : {x : A // IsAtom x},
        (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ ↔
          ∃ x y z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val ∧ (x, y) ∈ φ c.val := by
  unfold SatisfiesQualAtomCond; rfl

/-- Atom-wise condition (F2) for feeble representability. -/
def SatisfiesFeebleAtomCond {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    (φ : A → SetRel U U) : Prop :=
  ∀ a b c : {x : A // IsAtom x},
    (∃ x y z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val ∧ (x, y) ∈ φ c.val) →
      (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥

/-- Characterization of `RelationAlgebra.SatisfiesFeebleAtomCond`. -/
lemma satisfiesFeebleAtomCond_iff {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} :
    SatisfiesFeebleAtomCond φ ↔
      ∀ a b c : {x : A // IsAtom x},
        (∃ x y z : U, (x, z) ∈ φ a.val ∧ (z, y) ∈ φ b.val ∧ (x, y) ∈ φ c.val) →
          (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ := by
  unfold SatisfiesFeebleAtomCond; rfl

lemma IsStrongSquareRep.satisfiesStrongAtomCond {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) :
    SatisfiesStrongAtomCond φ := by
  refine ⟨fun a b c hne x y hxy ↦ ?_, fun a b c ⟨x, y, z, hxz, hzy, hxy⟩ hbot ↦ ?_⟩
  · have hle : c.val ≤ a.val ;ᵣ b.val :=
      c.property.not_disjoint_iff_le.mp (fun hd ↦ hne (disjoint_iff.mp hd.symm))
    have hsub : φ c.val ⊆ φ a.val ○ φ b.val := by rw [← hφ.2]; exact hφ.1.le_iff.mpr hle
    exact hsub hxy
  · have hmem : (x, y) ∈ φ (a.val ;ᵣ b.val) ∩ φ c.val := by
      rw [hφ.2]; exact ⟨⟨z, hxz, hzy⟩, hxy⟩
    rw [← hφ.1.map_inf, hbot, hφ.1.map_bot] at hmem
    exact hmem

lemma IsQualRep.satisfiesQualAtomCond {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsQualRep φ) : SatisfiesQualAtomCond φ := by
  intro a b c
  constructor
  · intro hne
    have hle : c.val ≤ a.val ;ᵣ b.val :=
      c.property.not_disjoint_iff_le.mp (fun hd ↦ hne (disjoint_iff.mp hd.symm))
    have hnle : ¬ (a.val ;ᵣ b.val ≤ c.valᶜ) := by
      intro hcc
      exact c.property.ne_bot (le_bot_iff.mp ((le_inf le_rfl
          (hle.trans hcc)).trans inf_compl_eq_bot'.le))
    have hnsub : ¬ (φ a.val ○ φ b.val ⊆ φ c.valᶜ) := mt (hφ.2 a.val b.val c.valᶜ).mp hnle
    rw [Set.not_subset] at hnsub
    obtain ⟨⟨x, y⟩, ⟨z, hxz, hzy⟩, hxy⟩ := hnsub
    rw [hφ.1.map_compl, Set.mem_compl_iff, not_not] at hxy
    exact ⟨x, y, z, hxz, hzy, hxy⟩
  · rintro ⟨x, y, z, hxz, hzy, hxy⟩ hbot
    have hcc : a.val ;ᵣ b.val ≤ c.valᶜ := disjoint_compl_right_iff.mp (by
      rw [disjoint_iff, compl_compl]; exact hbot)
    have hsub := (hφ.2 a.val b.val c.valᶜ).mpr hcc
    have hn := @hsub (x, y) ⟨z, hxz, hzy⟩
    rw [hφ.1.map_compl, Set.mem_compl_iff] at hn
    exact hn hxy

lemma IsFeebleRep.satisfiesFeebleAtomCond {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsFeebleRep φ) :
    SatisfiesFeebleAtomCond φ := by
  rintro a b c ⟨x, y, z, hxz, hzy, hxy⟩ hbot
  have hmem : (x, y) ∈ φ (a.val ;ᵣ b.val) ∩ φ c.val :=
    ⟨hφ.2 a.val b.val ⟨z, hxz, hzy⟩, hxy⟩
  rw [← hφ.1.map_inf, hbot, hφ.1.map_bot] at hmem
  exact hmem

private lemma atom_le_of_mem_atom {A : Type u} {U : Type v} [BooleanAlgebra A] [NonAssocRelAlg A]
    {φ : A → SetRel U U} (hφ : IsHerdMap φ) {a : {t : A // IsAtom t}} {x : A}
    {p : U × U} (ha : p ∈ φ a.val) (hx : p ∈ φ x) : a.val ≤ x := by
  by_contra hn
  have hdisj : Disjoint a.val x := a.property.not_le_iff_disjoint.mp hn
  have hinter : p ∈ φ (a.val ⊓ x) := by rw [hφ.map_inf]; exact ⟨ha, hx⟩
  rw [disjoint_iff.mp hdisj, hφ.map_bot] at hinter
  exact hinter

/-- An atom-covering herd embedding into `SetRel U U` satisfies `(F1)` iff it satisfies `(F2)`. -/
theorem feebleRep_iff_atoms {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U}
    (hφ : IsHerdMap φ) (hcov : IsAtomCovering φ) :
    IsFeebleRep φ ↔ SatisfiesFeebleAtomCond φ := by
  refine ⟨IsFeebleRep.satisfiesFeebleAtomCond, fun hcond ↦ ⟨hφ, fun x y ⟨u, v⟩ ⟨w, huw, hwv⟩ ↦ ?_⟩⟩
  obtain ⟨a, hauw⟩ := hcov (u, w)
  obtain ⟨b, hbwv⟩ := hcov (w, v)
  obtain ⟨c, hcuv⟩ := hcov (u, v)
  have hax := atom_le_of_mem_atom hφ hauw huw
  have hby := atom_le_of_mem_atom hφ hbwv hwv
  have hne : (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ := hcond a b c ⟨u, v, w, hauw, hbwv, hcuv⟩
  have hc_le : c.val ≤ a.val ;ᵣ b.val :=
    c.property.not_disjoint_iff_le.mp (fun hd ↦ hne (disjoint_iff.mp hd.symm))
  exact hφ.le_iff.mpr (hc_le.trans (comp_mono hax hby)) hcuv

end AtomRepChar

section WellFoundedAtomRepChar

open scoped RelationAlgebra SetRel

private lemma finset_sup_comp {ι A : Type*} [BooleanAlgebra A] [NonAssocRelAlg A]
    (s : Finset ι) (f : ι → A) (y : A) :
    s.sup f ;ᵣ y = s.sup fun i ↦ f i ;ᵣ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NonAssocRelAlg.bot_comp]
  | insert a s ha ih => simp [Finset.sup_insert, NonAssocRelAlg.comp_sup_right, ih]

private lemma comp_finset_sup {ι A : Type*} [BooleanAlgebra A] [NonAssocRelAlg A]
    (x : A) (s : Finset ι) (f : ι → A) :
    x ;ᵣ s.sup f = s.sup fun i ↦ x ;ᵣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NonAssocRelAlg.comp_bot]
  | insert a s ha ih => simp [Finset.sup_insert, NonAssocRelAlg.comp_sup_left, ih]

private lemma exists_atom_comp_le_of_wellFoundedLT {A : Type u} [BooleanAlgebra A]
    [NonAssocRelAlg A] [WellFoundedLT A] {x y : A} {c : {c : A // IsAtom c}}
    (hc : c.val ≤ x ;ᵣ y) :
    ∃ a b : {t : A // IsAtom t}, a.val ≤ x ∧ b.val ≤ y ∧ c.val ≤ a.val ;ᵣ b.val := by
  rw [← BooleanAlgebra.sup_atomsBelow x, finset_sup_comp] at hc
  obtain ⟨a, ha, hca⟩ := (BooleanAlgebra.isAtom_le_finset_sup_iff c.property).mp hc
  rw [← BooleanAlgebra.sup_atomsBelow y, comp_finset_sup] at hca
  obtain ⟨b, hb, hcab⟩ := (BooleanAlgebra.isAtom_le_finset_sup_iff c.property).mp hca
  exact ⟨a, b, BooleanAlgebra.mem_atomsBelow.mp ha, BooleanAlgebra.mem_atomsBelow.mp hb, hcab⟩

/-- In a `NonAssocRelAlg` satisfying `WellFoundedLT`, an atom-covering herd embedding satisfies
`(Q1)` iff it satisfies `(Q2)`. -/
theorem qualRep_iff_atoms_of_wellFoundedLT {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [WellFoundedLT A] {φ : A → SetRel U U}
    (hφ : IsHerdMap φ) (hcov : IsAtomCovering φ) :
    IsQualRep φ ↔ SatisfiesQualAtomCond φ := by
  refine ⟨IsQualRep.satisfiesQualAtomCond, fun hcond ↦ ⟨hφ, fun x y z ↦ ?_⟩⟩
  have hfeeble : IsFeebleRep φ :=
    (feebleRep_iff_atoms hφ hcov).mpr (fun a b c hw ↦ (hcond a b c).mpr hw)
  refine ⟨fun hsub ↦ ?_, fun hle ↦ (hfeeble.2 x y).trans (hφ.le_iff.mpr hle)⟩
  by_contra hnle
  have hdiff : (x ;ᵣ y) ⊓ zᶜ ≠ ⊥ := by
    intro h0; exact hnle (disjoint_compl_right_iff.mp (disjoint_iff.mpr h0))
  obtain ⟨c, hc, hcle⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le ((x ;ᵣ y) ⊓ zᶜ)).resolve_left hdiff
  obtain ⟨a, b, hax, hby, hcab⟩ :=
    exists_atom_comp_le_of_wellFoundedLT (c := ⟨c, hc⟩) (hcle.trans inf_le_left)
  have hne : (a.val ;ᵣ b.val) ⊓ c ≠ ⊥ := by rw [inf_of_le_right hcab]; exact hc.ne_bot
  obtain ⟨u, v, w, huw, hwv, huv⟩ := (hcond a b ⟨c, hc⟩).mp hne
  have huv_z : (u, v) ∈ φ z :=
    hsub ⟨w, hφ.le_iff.mpr hax huw, hφ.le_iff.mpr hby hwv⟩
  have huv_zc : (u, v) ∈ φ zᶜ := hφ.le_iff.mpr (hcle.trans inf_le_right) huv
  rw [hφ.map_compl, Set.mem_compl_iff] at huv_zc
  exact huv_zc huv_z

/-- In a `NonAssocRelAlg` satisfying `WellFoundedLT`, an atom-covering herd embedding satisfies
`(R1)` iff it satisfies `SatisfiesStrongAtomCond`. -/
theorem strongSquareRep_iff_atoms_of_wellFoundedLT {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [WellFoundedLT A] {φ : A → SetRel U U}
    (hφ : IsHerdMap φ) (hcov : IsAtomCovering φ) :
    IsStrongSquareRep φ ↔ SatisfiesStrongAtomCond φ := by
  refine ⟨IsStrongSquareRep.satisfiesStrongAtomCond, fun ⟨h1, h2⟩ ↦ ⟨hφ, fun x y ↦ ?_⟩⟩
  have hfeeble : IsFeebleRep φ := (feebleRep_iff_atoms hφ hcov).mpr h2
  refine Set.Subset.antisymm ?_ (hfeeble.2 x y)
  rintro ⟨u, v⟩ huv
  obtain ⟨c, hcuv⟩ := hcov (u, v)
  have hcx : c.val ≤ x ;ᵣ y := atom_le_of_mem_atom hφ hcuv huv
  obtain ⟨a, b, hax, hby, hcab⟩ := exists_atom_comp_le_of_wellFoundedLT hcx
  have hne : (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ := by rw [inf_of_le_right hcab]; exact c.property.ne_bot
  obtain ⟨w, huw, hwv⟩ := h1 a b c hne u v hcuv
  exact ⟨w, hφ.le_iff.mpr hax huw, hφ.le_iff.mpr hby hwv⟩

end WellFoundedAtomRepChar

section CompleteAtomRepChar

open scoped RelationAlgebra SetRel

private lemma isAtom_sSup_decomp {A : Type u} [CompleteBooleanAlgebra A] [IsAtomic A]
    (x : A) : x = sSup {a : A | IsAtom a ∧ a ≤ x} := by
  refine le_antisymm ?_ (sSup_le fun _ h ↦ h.2)
  by_contra hn
  have hdiff : x ⊓ (sSup {a : A | IsAtom a ∧ a ≤ x})ᶜ ≠ ⊥ := by
    intro h0
    exact hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr h0))
  obtain ⟨a, ha, hale⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le (x ⊓ (sSup {a : A | IsAtom a ∧ a ≤ x})ᶜ)).resolve_left
      hdiff
  have has : a ≤ sSup {a : A | IsAtom a ∧ a ≤ x} :=
    le_sSup ⟨ha, hale.trans inf_le_left⟩
  exact ha.ne_bot
    (le_bot_iff.mp ((le_inf has (hale.trans inf_le_right)).trans inf_compl_eq_bot'.le))

private lemma exists_atom_comp_le {A : Type u} [CompleteBooleanAlgebra A] [NonAssocRelAlg A]
    [IsAtomic A] {x y : A} {c : {c : A // IsAtom c}} (hc : c.val ≤ x ;ᵣ y) :
    ∃ a b : {t : A // IsAtom t}, a.val ≤ x ∧ b.val ≤ y ∧ c.val ≤ a.val ;ᵣ b.val := by
  have hx : x = sSup {a : A | IsAtom a ∧ a ≤ x} := isAtom_sSup_decomp x
  have hy : y = sSup {b : A | IsAtom b ∧ b ≤ y} := isAtom_sSup_decomp y
  rw [hx, sSup_comp] at hc
  have ha_wit : ∃ a ∈ {a : A | IsAtom a ∧ a ≤ x}, c.val ≤ a ;ᵣ y := by
    by_contra hall
    push Not at hall
    have hle : (⨆ a ∈ {a : A | IsAtom a ∧ a ≤ x}, a ;ᵣ y) ≤ c.valᶜ :=
      iSup₂_le fun a ha ↦
        le_compl_iff_disjoint_left.mpr (c.property.not_le_iff_disjoint.mp (hall a ha))
    exact c.property.ne_bot (le_bot_iff.mp ((le_inf le_rfl
        (hc.trans hle)).trans inf_compl_eq_bot'.le))
  obtain ⟨a, ⟨ha, hax⟩, hca⟩ := ha_wit
  rw [hy, comp_sSup] at hca
  have hb_wit : ∃ b ∈ {b : A | IsAtom b ∧ b ≤ y}, c.val ≤ a ;ᵣ b := by
    by_contra hall
    push Not at hall
    have hle : (⨆ b ∈ {b : A | IsAtom b ∧ b ≤ y}, a ;ᵣ b) ≤ c.valᶜ :=
      iSup₂_le fun b hb ↦
        le_compl_iff_disjoint_left.mpr (c.property.not_le_iff_disjoint.mp (hall b hb))
    exact c.property.ne_bot (le_bot_iff.mp ((le_inf le_rfl
        (hca.trans hle)).trans inf_compl_eq_bot'.le))
  obtain ⟨b, ⟨hb, hby⟩, hcab⟩ := hb_wit
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hax, hby, hcab⟩

/-- In a complete atomic `NonAssocRelAlg`, an atom-covering herd embedding satisfies `(Q1)` iff
it satisfies `(Q2)`. -/
theorem qualRep_iff_atoms {A : Type u} {U : Type v} [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] {φ : A → SetRel U U}
    (hφ : IsHerdMap φ) (hcov : IsAtomCovering φ) :
    IsQualRep φ ↔ SatisfiesQualAtomCond φ := by
  refine ⟨IsQualRep.satisfiesQualAtomCond, fun hcond ↦ ⟨hφ, fun x y z ↦ ?_⟩⟩
  have hfeeble : IsFeebleRep φ :=
    (feebleRep_iff_atoms hφ hcov).mpr (fun a b c hw ↦ (hcond a b c).mpr hw)
  refine ⟨fun hsub ↦ ?_, fun hle ↦ (hfeeble.2 x y).trans (hφ.le_iff.mpr hle)⟩
  by_contra hnle
  have hdiff : (x ;ᵣ y) ⊓ zᶜ ≠ ⊥ := by
    intro h0; exact hnle (disjoint_compl_right_iff.mp (disjoint_iff.mpr h0))
  obtain ⟨c, hc, hcle⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le ((x ;ᵣ y) ⊓ zᶜ)).resolve_left hdiff
  obtain ⟨a, b, hax, hby, hcab⟩ := exists_atom_comp_le (c := ⟨c, hc⟩) (hcle.trans inf_le_left)
  have hne : (a.val ;ᵣ b.val) ⊓ c ≠ ⊥ := by rw [inf_of_le_right hcab]; exact hc.ne_bot
  obtain ⟨u, v, w, huw, hwv, huv⟩ := (hcond a b ⟨c, hc⟩).mp hne
  have huv_z : (u, v) ∈ φ z :=
    hsub ⟨w, hφ.le_iff.mpr hax huw, hφ.le_iff.mpr hby hwv⟩
  have huv_zc : (u, v) ∈ φ zᶜ := hφ.le_iff.mpr (hcle.trans inf_le_right) huv
  rw [hφ.map_compl, Set.mem_compl_iff] at huv_zc
  exact huv_zc huv_z

/-- In a complete atomic `NonAssocRelAlg`, an atom-covering herd embedding satisfies `(R1)` iff
it satisfies `SatisfiesStrongAtomCond`. -/
theorem strongSquareRep_iff_atoms {A : Type u} {U : Type v} [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] {φ : A → SetRel U U}
    (hφ : IsHerdMap φ) (hcov : IsAtomCovering φ) :
    IsStrongSquareRep φ ↔ SatisfiesStrongAtomCond φ := by
  refine ⟨IsStrongSquareRep.satisfiesStrongAtomCond, fun ⟨h1, h2⟩ ↦ ⟨hφ, fun x y ↦ ?_⟩⟩
  have hfeeble : IsFeebleRep φ := (feebleRep_iff_atoms hφ hcov).mpr h2
  refine Set.Subset.antisymm ?_ (hfeeble.2 x y)
  rintro ⟨u, v⟩ huv
  obtain ⟨c, hcuv⟩ := hcov (u, v)
  have hcx : c.val ≤ x ;ᵣ y := atom_le_of_mem_atom hφ hcuv huv
  obtain ⟨a, b, hax, hby, hcab⟩ := exists_atom_comp_le hcx
  have hne : (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ := by rw [inf_of_le_right hcab]; exact c.property.ne_bot
  obtain ⟨w, huw, hwv⟩ := h1 a b c hne u v hcuv
  exact ⟨w, hφ.le_iff.mpr hax huw, hφ.le_iff.mpr hby hwv⟩

end CompleteAtomRepChar

end RelationAlgebra
