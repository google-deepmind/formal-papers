module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup

/-!
# Regular Semigroups, Reductivity, Regular Bands, and $\mathcal{L}$-Unipotent Semigroups

Reusable infrastructure for regular semigroups: left and right reductivity
(`Semigroup.IsLeftReductive`, `Semigroup.IsRightReductive`), Green's idempotent representatives
and inheritance along regular subsemigroups, the posets `Semigroup.GreenRPoset` and
`Semigroup.GreenLPoset` of $\mathcal{R}$- and $\mathcal{L}$-classes, Hartwig–Nambooripad's natural
partial order `Semigroup.RegularLE`, right and left regular bands (`Semigroup.IsRightRegularBand`,
`Semigroup.IsLeftRegularBand`), $\mathcal{L}$-unipotent and $\mathcal{R}$-unipotent semigroups
(`Semigroup.IsLUnipotent`, `Semigroup.IsRUnipotent`), Venkatesan–Edwards's seven-way
characterization `Semigroup.isLUnipotent_tfae`, meet-semilattice structures on `GreenRPoset S` and
`GreenLPoset S`, equivalence with `Semigroup.HasUniqueInverses`, and `[Nontrivial]` witnesses.

## Main declarations

- `Semigroup.IsLeftReductive`, `Semigroup.IsRightReductive`, `Monoid.isLeftReductive`,
  `Monoid.isRightReductive`, `MulEquiv.isLeftReductive_iff`, `MulEquiv.isRightReductive_iff`.
- `Semigroup.IsRegular.exists_isIdempotentElem_greenL`,
  `Semigroup.IsRegular.exists_isIdempotentElem_greenR`,
  `Semigroup.IsRegularSubsemigroup.greenLLE_iff`, `Semigroup.IsRegularSubsemigroup.greenRLE_iff`.
- `Semigroup.GreenRPoset`, `Semigroup.GreenLPoset`, `MulEquiv.greenRPosetOrderIso`,
  `MulEquiv.greenLPosetOrderIso`, `Semigroup.GreenRPoset.mulOppositeOrderIsoGreenLPoset`.
- `Semigroup.RegularLE`, `Semigroup.RegularLE.refl`, `Semigroup.RegularLE.antisymm`,
  `Semigroup.RegularLE.trans`, `Semigroup.regularLE_iff_exists_greenR_mul`.
- `Semigroup.IsRightRegularBand`, `Semigroup.IsLeftRegularBand`,
  `Semigroup.IsRightRegularBand.isLeftReductive`, `Semigroup.IsLeftRegularBand.isRightReductive`.
- `Semigroup.IsLUnipotent`, `Semigroup.IsRUnipotent`, `Semigroup.isLUnipotent_tfae`,
  `Semigroup.isRUnipotent_tfae`, `Semigroup.IsLUnipotent.isLeftReductive`,
  `Semigroup.IsLUnipotent.greenRPosetSemilatticeInf`,
  `Semigroup.IsRUnipotent.greenLPosetSemilatticeInf`,
  `Semigroup.isLUnipotent_and_isRUnipotent_iff_hasUniqueInverses`.

## References

* C S Preenu, A R Rajan, K S Zeenath, *Partial Order in the Normal Category Arising from Normal
  Bands*, arXiv:2105.01135 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Left and Right Reductive Semigroups -/

section Reductivity

/-- A semigroup $S$ is *left reductive* if right multiplication is faithful:
$(\forall x \in S,\, x a = x b) \implies a = b$. -/
def IsLeftReductive (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃a b : S⦄, (∀ x : S, x * a = x * b) → a = b

/-- Definitional unfolding of `Semigroup.IsLeftReductive`. -/
lemma isLeftReductive_def (S : Type*) [Semigroup S] :
    IsLeftReductive S = ∀ ⦃a b : S⦄, (∀ x : S, x * a = x * b) → a = b := rfl

/-- Simp characterization of `Semigroup.IsLeftReductive`. -/
@[simp, grind =] theorem isLeftReductive_iff {S : Type*} [Semigroup S] :
    IsLeftReductive S ↔ ∀ ⦃a b : S⦄, (∀ x : S, x * a = x * b) → a = b := Iff.rfl

/-- A semigroup $S$ is *right reductive* if left multiplication is faithful:
$(\forall x \in S,\, a x = b x) \implies a = b$. -/
def IsRightReductive (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃a b : S⦄, (∀ x : S, a * x = b * x) → a = b

/-- Definitional unfolding of `Semigroup.IsRightReductive`. -/
lemma isRightReductive_def (S : Type*) [Semigroup S] :
    IsRightReductive S = ∀ ⦃a b : S⦄, (∀ x : S, a * x = b * x) → a = b := rfl

/-- Simp characterization of `Semigroup.IsRightReductive`. -/
@[simp, grind =] theorem isRightReductive_iff {S : Type*} [Semigroup S] :
    IsRightReductive S ↔ ∀ ⦃a b : S⦄, (∀ x : S, a * x = b * x) → a = b := Iff.rfl

/-- A semigroup $S$ is left reductive iff the right regular representation $a \mapsto (\cdot * a)$
is injective. -/
theorem isLeftReductive_iff_injective_rightMul {S : Type*} [Semigroup S] :
    IsLeftReductive S ↔ Function.Injective (fun a (x : S) ↦ x * a) :=
  ⟨fun h _ _ hab ↦ h (congrFun hab), fun h _ _ hab ↦ h (funext hab)⟩

/-- A semigroup $S$ is right reductive iff the left regular representation $a \mapsto (a * \cdot)$
is injective. -/
theorem isRightReductive_iff_injective_leftMul {S : Type*} [Semigroup S] :
    IsRightReductive S ↔ Function.Injective (fun a (x : S) ↦ a * x) :=
  ⟨fun h _ _ hab ↦ h (congrFun hab), fun h _ _ hab ↦ h (funext hab)⟩

/-- Passing to `MulOpposite` swaps `IsLeftReductive` and `IsRightReductive`. -/
theorem isLeftReductive_op_iff_isRightReductive {S : Type*} [Semigroup S] :
    IsLeftReductive Sᵐᵒᵖ ↔ IsRightReductive S := by
  refine ⟨fun h a b hab ↦ MulOpposite.op_injective (h fun y ↦ ?_), fun h a b hab ↦ ?_⟩
  · exact congrArg MulOpposite.op (hab y.unop)
  · refine MulOpposite.unop_injective (h fun x ↦ ?_)
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (hab (MulOpposite.op x))

/-- Passing to `MulOpposite` swaps `IsRightReductive` and `IsLeftReductive`. -/
theorem isRightReductive_op_iff_isLeftReductive {S : Type*} [Semigroup S] :
    IsRightReductive Sᵐᵒᵖ ↔ IsLeftReductive S := by
  refine ⟨fun h a b hab ↦ MulOpposite.op_injective (h fun y ↦ ?_), fun h a b hab ↦ ?_⟩
  · exact congrArg MulOpposite.op (hab y.unop)
  · refine MulOpposite.unop_injective (h fun x ↦ ?_)
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (hab (MulOpposite.op x))

end Reductivity

end Semigroup

namespace MulEquiv

section ReductivityEquiv

open Semigroup

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftReductive`. -/
theorem isLeftReductive_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsLeftReductive S ↔ IsLeftReductive T := by
  refine ⟨fun h a b hab ↦ e.symm.injective (h fun x ↦ ?_),
    fun h a b hab ↦ e.injective (h fun y ↦ ?_)⟩
  · simpa only [map_mul, symm_apply_apply] using congrArg e.symm (hab (e x))
  · simpa only [map_mul, apply_symm_apply] using congrArg e (hab (e.symm y))

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsRightReductive`. -/
theorem isRightReductive_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsRightReductive S ↔ IsRightReductive T := by
  refine ⟨fun h a b hab ↦ e.symm.injective (h fun x ↦ ?_),
    fun h a b hab ↦ e.injective (h fun y ↦ ?_)⟩
  · simpa only [map_mul, symm_apply_apply] using congrArg e.symm (hab (e x))
  · simpa only [map_mul, apply_symm_apply] using congrArg e (hab (e.symm y))

end ReductivityEquiv

end MulEquiv

namespace Monoid

/-- Every monoid is left reductive. -/
theorem isLeftReductive (M : Type*) [Monoid M] : Semigroup.IsLeftReductive M :=
  fun _ _ h ↦ by simpa only [one_mul] using h 1

/-- Every monoid is right reductive. -/
theorem isRightReductive (M : Type*) [Monoid M] : Semigroup.IsRightReductive M :=
  fun _ _ h ↦ by simpa only [mul_one] using h 1

end Monoid

namespace Semigroup

/-! ### 2. Regular Semigroups: Idempotents, Subsemigroups, Posets, and `RegularLE` -/

section RegularGreenAndSubsemigroups

variable {S : Type*} [Semigroup S]

/-- In a regular semigroup $S$, every $\mathcal{L}$-class contains an idempotent element. -/
theorem IsRegular.exists_isIdempotentElem_greenL (hS : IsRegular S) (a : S) :
    ∃ e : S, IsIdempotentElem e ∧ GreenL e a := by
  obtain ⟨x, hx⟩ := hS a
  exact ⟨x * a, hx.isIdempotentElem_mul_left,
    ⟨⟨x, (WithOne.coe_mul x a).symm⟩,
     ⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.eq]⟩⟩⟩

/-- In a regular semigroup $S$, every $\mathcal{R}$-class contains an idempotent element. -/
theorem IsRegular.exists_isIdempotentElem_greenR (hS : IsRegular S) (a : S) :
    ∃ e : S, IsIdempotentElem e ∧ GreenR e a := by
  obtain ⟨x, hx⟩ := hS a
  exact ⟨a * x, hx.isIdempotentElem_mul_right,
    ⟨⟨x, (WithOne.coe_mul a x).symm⟩,
     ⟨a, by rw [← WithOne.coe_mul, hx.eq]⟩⟩⟩

/-- In a regular semigroup $S$, every element is both $\mathcal{L}$-related and
$\mathcal{R}$-related to idempotent elements. -/
theorem IsRegular.exists_isIdempotentElem_greenL_and_greenR (hS : IsRegular S) (a : S) :
    ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ GreenL e a ∧ GreenR f a :=
  let ⟨e, he, hLe⟩ := hS.exists_isIdempotentElem_greenL a
  let ⟨f, hf, hRf⟩ := hS.exists_isIdempotentElem_greenR a
  ⟨e, f, he, hf, hLe, hRf⟩

/-- Regular subsemigroups inherit Green's $\le_{\mathcal{L}}$ quasi-order from the ambient
semigroup. -/
theorem IsRegularSubsemigroup.greenLLE_iff {T : Subsemigroup S} (hT : IsRegularSubsemigroup T)
    {a b : T} : GreenLLE a b ↔ GreenLLE (a : S) (b : S) := by
  refine ⟨fun h ↦ h.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : T →ₙ* S),
    fun h ↦ ?_⟩
  rcases h with ⟨u, hu⟩
  cases u with
  | one =>
    rw [one_mul, WithOne.coe_inj] at hu
    exact Subtype.ext hu.symm ▸ GreenLLE.refl b
  | coe s =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
    obtain ⟨y, hy⟩ := hT b
    have hy' : (b : S) * (y : S) * (b : S) = (b : S) := congrArg Subtype.val hy.eq
    refine ⟨(a * y : T), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    apply Subtype.ext
    change (a : S) * (y : S) * (b : S) = (a : S)
    rw [← hu, mul_assoc s, mul_assoc s, hy']

/-- Regular subsemigroups inherit Green's $\le_{\mathcal{R}}$ quasi-order from the ambient
semigroup. -/
theorem IsRegularSubsemigroup.greenRLE_iff {T : Subsemigroup S} (hT : IsRegularSubsemigroup T)
    {a b : T} : GreenRLE a b ↔ GreenRLE (a : S) (b : S) := by
  refine ⟨fun h ↦ h.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : T →ₙ* S),
    fun h ↦ ?_⟩
  rcases h with ⟨u, hu⟩
  cases u with
  | one =>
    rw [mul_one, WithOne.coe_inj] at hu
    exact Subtype.ext hu.symm ▸ GreenRLE.refl b
  | coe s =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
    obtain ⟨y, hy⟩ := hT b
    have hy' : (b : S) * (y : S) * (b : S) = (b : S) := congrArg Subtype.val hy.eq
    refine ⟨(y * a : T), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    apply Subtype.ext
    change (b : S) * ((y : S) * (a : S)) = (a : S)
    rw [← hu, ← mul_assoc, ← mul_assoc, hy']

/-- Regular subsemigroups inherit Green's $\mathcal{L}$-equivalence from the ambient semigroup. -/
theorem IsRegularSubsemigroup.greenL_iff {T : Subsemigroup S} (hT : IsRegularSubsemigroup T)
    {a b : T} : GreenL a b ↔ GreenL (a : S) (b : S) :=
  and_congr hT.greenLLE_iff hT.greenLLE_iff

/-- Regular subsemigroups inherit Green's $\mathcal{R}$-equivalence from the ambient semigroup. -/
theorem IsRegularSubsemigroup.greenR_iff {T : Subsemigroup S} (hT : IsRegularSubsemigroup T)
    {a b : T} : GreenR a b ↔ GreenR (a : S) (b : S) :=
  and_congr hT.greenRLE_iff hT.greenRLE_iff

end RegularGreenAndSubsemigroups

section GreenPosets

/-- The poset $S / \mathcal{R}$ of Green's $\mathcal{R}$-classes of a semigroup $S$, ordered by
$R_a \le R_b \iff a \le_{\mathcal{R}} b$. -/
def GreenRPoset (S : Type*) [Semigroup S] : Type _ := Quotient (greenRSetoid S)

namespace GreenRPoset

/-- Definitional unfolding of `Semigroup.GreenRPoset`. -/
lemma def_eq (S : Type*) [Semigroup S] : GreenRPoset S = Quotient (greenRSetoid S) := rfl

variable {S : Type*} [Semigroup S]

/-- Canonical quotient map $a \mapsto R_a$ into `Semigroup.GreenRPoset S`. -/
def mk (a : S) : GreenRPoset S := Quotient.mk (greenRSetoid S) a

/-- Definitional unfolding of `Semigroup.GreenRPoset.mk`. -/
lemma mk_def (a : S) : mk a = Quotient.mk (greenRSetoid S) a := rfl

/-- Universal property (lift) of `Semigroup.GreenRPoset S`. -/
def lift {α : Type*} (f : S → α) (hf : ∀ a b : S, GreenR a b → f a = f b) :
    GreenRPoset S → α :=
  Quotient.lift f hf

/-- Simplification of `Semigroup.GreenRPoset.lift` on `GreenRPoset.mk`. -/
@[simp, grind =] theorem lift_mk {α : Type*} (f : S → α)
    (hf : ∀ a b : S, GreenR a b → f a = f b) (a : S) : lift f hf (mk a) = f a := rfl

/-- Induction principle on `Semigroup.GreenRPoset S` via `GreenRPoset.mk`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : GreenRPoset S → Prop} (x : GreenRPoset S)
    (h : ∀ a : S, C (mk a)) : C x := Quotient.ind h x

/-- `Semigroup.GreenRPoset.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (S := S)) := Quotient.mk_surjective

/-- Equality of $\mathcal{R}$-classes in `GreenRPoset S`. -/
@[simp, grind =] theorem mk_eq_mk_iff {a b : S} : mk a = mk b ↔ GreenR a b := Quotient.eq

/-- Partial order $R_a \le R_b \iff a \le_{\mathcal{R}} b$ on `Semigroup.GreenRPoset S`. -/
instance instPartialOrder : PartialOrder (GreenRPoset S) where
  le := Quotient.lift₂ GreenRLE fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ (ha : GreenR _ _).2.trans (h.trans (hb : GreenR _ _).1),
     fun h ↦ (ha : GreenR _ _).1.trans (h.trans (hb : GreenR _ _).2)⟩
  le_refl x := x.inductionOn fun a ↦ GreenRLE.refl a
  le_trans x y z := x.inductionOn fun a ↦ y.inductionOn fun b ↦ z.inductionOn fun c hab hbc ↦
    GreenRLE.trans hab hbc
  le_antisymm x y := x.inductionOn fun a ↦ y.inductionOn fun b hab hba ↦
    Quotient.sound ⟨hab, hba⟩

/-- Simp characterization of the order on `Semigroup.GreenRPoset S`. -/
@[simp, grind =] theorem le_iff {a b : S} : mk a ≤ mk b ↔ GreenRLE a b := Iff.rfl

/-- Order characterization on `GreenRPoset S` via principal right ideal inclusion. -/
theorem le_iff_rightPrincipalIdeal_subset {a b : S} :
    mk a ≤ mk b ↔ rightPrincipalIdeal a ⊆ rightPrincipalIdeal b :=
  greenRLE_iff_rightPrincipalIdeal_subset

/-- In a regular semigroup $S$, every $\mathcal{R}$-class is represented by an idempotent. -/
theorem exists_isIdempotentElem_mk (hS : IsRegular S) (x : GreenRPoset S) :
    ∃ e : S, IsIdempotentElem e ∧ x = mk e :=
  x.inductionOn fun a ↦ let ⟨e, he, hRea⟩ := hS.exists_isIdempotentElem_greenR a
    ⟨e, he, (mk_eq_mk_iff.mpr hRea).symm⟩

end GreenRPoset

/-- The poset $S / \mathcal{L}$ of Green's $\mathcal{L}$-classes of a semigroup $S$, ordered by
$L_a \le L_b \iff a \le_{\mathcal{L}} b$. -/
def GreenLPoset (S : Type*) [Semigroup S] : Type _ := Quotient (greenLSetoid S)

namespace GreenLPoset

/-- Definitional unfolding of `Semigroup.GreenLPoset`. -/
lemma def_eq (S : Type*) [Semigroup S] : GreenLPoset S = Quotient (greenLSetoid S) := rfl

variable {S : Type*} [Semigroup S]

/-- Canonical quotient map $a \mapsto L_a$ into `Semigroup.GreenLPoset S`. -/
def mk (a : S) : GreenLPoset S := Quotient.mk (greenLSetoid S) a

/-- Definitional unfolding of `Semigroup.GreenLPoset.mk`. -/
lemma mk_def (a : S) : mk a = Quotient.mk (greenLSetoid S) a := rfl

/-- Universal property (lift) of `Semigroup.GreenLPoset S`. -/
def lift {α : Type*} (f : S → α) (hf : ∀ a b : S, GreenL a b → f a = f b) :
    GreenLPoset S → α :=
  Quotient.lift f hf

/-- Simplification of `Semigroup.GreenLPoset.lift` on `GreenLPoset.mk`. -/
@[simp, grind =] theorem lift_mk {α : Type*} (f : S → α)
    (hf : ∀ a b : S, GreenL a b → f a = f b) (a : S) : lift f hf (mk a) = f a := rfl

/-- Induction principle on `Semigroup.GreenLPoset S` via `GreenLPoset.mk`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : GreenLPoset S → Prop} (x : GreenLPoset S)
    (h : ∀ a : S, C (mk a)) : C x := Quotient.ind h x

/-- `Semigroup.GreenLPoset.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (S := S)) := Quotient.mk_surjective

/-- Equality of $\mathcal{L}$-classes in `GreenLPoset S`. -/
@[simp, grind =] theorem mk_eq_mk_iff {a b : S} : mk a = mk b ↔ GreenL a b := Quotient.eq

/-- Partial order $L_a \le L_b \iff a \le_{\mathcal{L}} b$ on `Semigroup.GreenLPoset S`. -/
instance instPartialOrder : PartialOrder (GreenLPoset S) where
  le := Quotient.lift₂ GreenLLE fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ (ha : GreenL _ _).2.trans (h.trans (hb : GreenL _ _).1),
     fun h ↦ (ha : GreenL _ _).1.trans (h.trans (hb : GreenL _ _).2)⟩
  le_refl x := x.inductionOn fun a ↦ GreenLLE.refl a
  le_trans x y z := x.inductionOn fun a ↦ y.inductionOn fun b ↦ z.inductionOn fun c hab hbc ↦
    GreenLLE.trans hab hbc
  le_antisymm x y := x.inductionOn fun a ↦ y.inductionOn fun b hab hba ↦
    Quotient.sound ⟨hab, hba⟩

/-- Simp characterization of the order on `Semigroup.GreenLPoset S`. -/
@[simp, grind =] theorem le_iff {a b : S} : mk a ≤ mk b ↔ GreenLLE a b := Iff.rfl

/-- Order characterization on `GreenLPoset S` via principal left ideal inclusion. -/
theorem le_iff_leftPrincipalIdeal_subset {a b : S} :
    mk a ≤ mk b ↔ leftPrincipalIdeal a ⊆ leftPrincipalIdeal b :=
  greenLLE_iff_leftPrincipalIdeal_subset

/-- In a regular semigroup $S$, every $\mathcal{L}$-class is represented by an idempotent. -/
theorem exists_isIdempotentElem_mk (hS : IsRegular S) (x : GreenLPoset S) :
    ∃ e : S, IsIdempotentElem e ∧ x = mk e :=
  x.inductionOn fun a ↦ let ⟨e, he, hLea⟩ := hS.exists_isIdempotentElem_greenL a
    ⟨e, he, (mk_eq_mk_iff.mpr hLea).symm⟩

end GreenLPoset

/-- Passing to `MulOpposite` identifies `GreenRPoset Sᵐᵒᵖ` with `GreenLPoset S`. -/
def GreenRPoset.mulOppositeOrderIsoGreenLPoset (S : Type*) [Semigroup S] :
    GreenRPoset Sᵐᵒᵖ ≃o GreenLPoset S where
  toFun := GreenRPoset.lift (fun a ↦ GreenLPoset.mk a.unop) fun _ _ hab ↦
    GreenLPoset.mk_eq_mk_iff.mpr
      (greenR_op_iff_greenL.mp (by simpa only [MulOpposite.op_unop] using hab))
  invFun := GreenLPoset.lift (fun a ↦ GreenRPoset.mk (MulOpposite.op a)) fun _ _ hab ↦
    GreenRPoset.mk_eq_mk_iff.mpr (greenR_op_iff_greenL.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by
    simp only [GreenRPoset.lift_mk, GreenLPoset.lift_mk, MulOpposite.op_unop]
  right_inv x := x.inductionOn fun a ↦ by
    simp only [GreenLPoset.lift_mk, GreenRPoset.lift_mk, MulOpposite.unop_op]
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenRPoset.lift_mk, GreenLPoset.le_iff, GreenRPoset.le_iff]
    simpa only [MulOpposite.op_unop] using
      (greenRLE_op_iff_greenLLE (a := a.unop) (b := b.unop)).symm

@[simp, grind =] theorem GreenRPoset.mulOppositeOrderIsoGreenLPoset_apply {S : Type*} [Semigroup S]
    (a : Sᵐᵒᵖ) :
    GreenRPoset.mulOppositeOrderIsoGreenLPoset S (GreenRPoset.mk a) = GreenLPoset.mk a.unop := rfl

@[simp, grind =] theorem GreenRPoset.mulOppositeOrderIsoGreenLPoset_symm_apply {S : Type*}
    [Semigroup S] (a : S) :
    (GreenRPoset.mulOppositeOrderIsoGreenLPoset S).symm (GreenLPoset.mk a) =
      GreenRPoset.mk (MulOpposite.op a) := by
  rw [OrderIso.symm_apply_eq]; rfl

/-- Passing to `MulOpposite` identifies `GreenLPoset Sᵐᵒᵖ` with `GreenRPoset S`. -/
def GreenLPoset.mulOppositeOrderIsoGreenRPoset (S : Type*) [Semigroup S] :
    GreenLPoset Sᵐᵒᵖ ≃o GreenRPoset S where
  toFun := GreenLPoset.lift (fun a ↦ GreenRPoset.mk a.unop) fun _ _ hab ↦
    GreenRPoset.mk_eq_mk_iff.mpr
      (greenL_op_iff_greenR.mp (by simpa only [MulOpposite.op_unop] using hab))
  invFun := GreenRPoset.lift (fun a ↦ GreenLPoset.mk (MulOpposite.op a)) fun _ _ hab ↦
    GreenLPoset.mk_eq_mk_iff.mpr (greenL_op_iff_greenR.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by
    simp only [GreenLPoset.lift_mk, GreenRPoset.lift_mk, MulOpposite.op_unop]
  right_inv x := x.inductionOn fun a ↦ by
    simp only [GreenRPoset.lift_mk, GreenLPoset.lift_mk, MulOpposite.unop_op]
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenLPoset.lift_mk, GreenRPoset.le_iff, GreenLPoset.le_iff]
    simpa only [MulOpposite.op_unop] using
      (greenLLE_op_iff_greenRLE (a := a.unop) (b := b.unop)).symm

@[simp, grind =] theorem GreenLPoset.mulOppositeOrderIsoGreenRPoset_apply {S : Type*} [Semigroup S]
    (a : Sᵐᵒᵖ) :
    GreenLPoset.mulOppositeOrderIsoGreenRPoset S (GreenLPoset.mk a) = GreenRPoset.mk a.unop := rfl

@[simp, grind =] theorem GreenLPoset.mulOppositeOrderIsoGreenRPoset_symm_apply {S : Type*}
    [Semigroup S] (a : S) :
    (GreenLPoset.mulOppositeOrderIsoGreenRPoset S).symm (GreenRPoset.mk a) =
      GreenLPoset.mk (MulOpposite.op a) := by
  rw [OrderIso.symm_apply_eq]; rfl

end GreenPosets

end Semigroup

namespace MulEquiv

section GreenPosetEquiv

open Semigroup

/-- Multiplicative equivalences induce order isomorphisms on `Semigroup.GreenRPoset`. -/
def greenRPosetOrderIso {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    GreenRPoset S ≃o GreenRPoset T where
  toFun := GreenRPoset.lift (fun a ↦ GreenRPoset.mk (e a)) fun _ _ hab ↦
    GreenRPoset.mk_eq_mk_iff.mpr (e.greenR_iff.mpr hab)
  invFun := GreenRPoset.lift (fun b ↦ GreenRPoset.mk (e.symm b)) fun _ _ hab ↦
    GreenRPoset.mk_eq_mk_iff.mpr (e.symm.greenR_iff.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by simp
  right_inv y := y.inductionOn fun b ↦ by simp
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenRPoset.lift_mk, GreenRPoset.le_iff, e.greenRLE_iff]

@[simp, grind =] theorem greenRPosetOrderIso_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : S) : e.greenRPosetOrderIso (GreenRPoset.mk a) = GreenRPoset.mk (e a) := rfl

@[simp, grind =] theorem greenRPosetOrderIso_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : T) :
    e.greenRPosetOrderIso.symm (GreenRPoset.mk b) = GreenRPoset.mk (e.symm b) := by
  rw [OrderIso.symm_apply_eq, greenRPosetOrderIso_apply, e.apply_symm_apply]

/-- Multiplicative equivalences induce order isomorphisms on `Semigroup.GreenLPoset`. -/
def greenLPosetOrderIso {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    GreenLPoset S ≃o GreenLPoset T where
  toFun := GreenLPoset.lift (fun a ↦ GreenLPoset.mk (e a)) fun _ _ hab ↦
    GreenLPoset.mk_eq_mk_iff.mpr (e.greenL_iff.mpr hab)
  invFun := GreenLPoset.lift (fun b ↦ GreenLPoset.mk (e.symm b)) fun _ _ hab ↦
    GreenLPoset.mk_eq_mk_iff.mpr (e.symm.greenL_iff.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by simp
  right_inv y := y.inductionOn fun b ↦ by simp
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenLPoset.lift_mk, GreenLPoset.le_iff, e.greenLLE_iff]

@[simp, grind =] theorem greenLPosetOrderIso_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : S) : e.greenLPosetOrderIso (GreenLPoset.mk a) = GreenLPoset.mk (e a) := rfl

@[simp, grind =] theorem greenLPosetOrderIso_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : T) :
    e.greenLPosetOrderIso.symm (GreenLPoset.mk b) = GreenLPoset.mk (e.symm b) := by
  rw [OrderIso.symm_apply_eq, greenLPosetOrderIso_apply, e.apply_symm_apply]

end GreenPosetEquiv

end MulEquiv

namespace Semigroup

section RegularOrder

variable {S : Type*} [Semigroup S]

/-- Hartwig–Nambooripad's natural partial order on regular elements:
$a \le b \iff \exists e, f \in E(S),\, a = b e \land a = f b$. -/
def RegularLE (a b : S) : Prop :=
  ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ a = b * e ∧ a = f * b

/-- Definitional unfolding of `Semigroup.RegularLE`. -/
lemma regularLE_def (a b : S) :
    RegularLE a b =
      (∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ a = b * e ∧ a = f * b) := rfl

/-- Simp characterization of `Semigroup.RegularLE`. -/
@[simp, grind =] theorem regularLE_iff {a b : S} :
    RegularLE a b ↔ ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ a = b * e ∧ a = f * b :=
  Iff.rfl

/-- Reflexivity of `Semigroup.RegularLE` on a regular semigroup. -/
theorem RegularLE.refl (hS : IsRegular S) (a : S) : RegularLE a a := by
  obtain ⟨x, hx⟩ := hS a
  exact ⟨x * a, a * x, hx.isIdempotentElem_mul_left, hx.isIdempotentElem_mul_right,
    (by rw [← mul_assoc, hx.eq]), hx.eq.symm⟩

/-- Antisymmetry of `Semigroup.RegularLE` in any semigroup. -/
theorem RegularLE.antisymm {a b : S} (hab : RegularLE a b) (hba : RegularLE b a) : a = b := by
  obtain ⟨e₁, _, he₁, _, habe, _⟩ := hab
  obtain ⟨_, f₂, _, _, _, hbaf⟩ := hba
  have hae : a * e₁ = a := by rw [habe, mul_assoc, he₁.eq]
  calc a = b * e₁ := habe
    _ = (f₂ * a) * e₁ := by rw [hbaf]
    _ = f₂ * (a * e₁) := mul_assoc f₂ a e₁
    _ = f₂ * a := by rw [hae]
    _ = b := hbaf.symm

/-- Transitivity of `Semigroup.RegularLE` on a regular semigroup. -/
theorem RegularLE.trans (hS : IsRegular S) {a b c : S} (hab : RegularLE a b)
    (hbc : RegularLE b c) : RegularLE a c := by
  obtain ⟨e₁, f₁, he₁, hf₁, habe, hafb⟩ := hab
  obtain ⟨e₂, f₂, he₂, hf₂, hbce, hbfc⟩ := hbc
  obtain ⟨x, hx⟩ := hS a
  have hae₁ : a * e₁ = a := by rw [habe, mul_assoc, he₁.eq]
  have hae₂ : a * e₂ = a := by rw [hafb, hbce, mul_assoc, mul_assoc c e₂ e₂, he₂.eq]
  have hf₁a : f₁ * a = a := by rw [hafb, ← mul_assoc, hf₁.eq]
  have hf₂a : f₂ * a = a := by rw [habe, hbfc, ← mul_assoc, ← mul_assoc f₂ f₂ c, hf₂.eq]
  refine ⟨e₂ * e₁ * x * a, a * x * f₁ * f₂, ?_, ?_, ?_, ?_⟩
  · calc (e₂ * e₁ * x * a) * (e₂ * e₁ * x * a) =
          e₂ * e₁ * x * (a * e₂) * e₁ * x * a := by simp only [mul_assoc]
      _ = e₂ * e₁ * x * (a * e₁) * x * a := by rw [hae₂]; simp only [mul_assoc]
      _ = e₂ * e₁ * x * (a * x * a) := by rw [hae₁]; simp only [mul_assoc]
      _ = e₂ * e₁ * x * a := by rw [hx.eq]
  · calc (a * x * f₁ * f₂) * (a * x * f₁ * f₂) =
          a * x * f₁ * (f₂ * a) * x * f₁ * f₂ := by simp only [mul_assoc]
      _ = a * x * (f₁ * a) * x * f₁ * f₂ := by rw [hf₂a]; simp only [mul_assoc]
      _ = (a * x * a) * x * f₁ * f₂ := by rw [hf₁a]
      _ = a * x * f₁ * f₂ := by rw [hx.eq]
  · symm
    calc c * (e₂ * e₁ * x * a) = (c * e₂) * e₁ * x * a := by simp only [mul_assoc]
      _ = (b * e₁) * x * a := by rw [hbce]
      _ = a * x * a := by rw [habe]
      _ = a := hx.eq
  · symm
    calc (a * x * f₁ * f₂) * c = a * x * (f₁ * (f₂ * c)) := by simp only [mul_assoc]
      _ = a * x * (f₁ * b) := by rw [hbfc]
      _ = a * x * a := by rw [hafb]
      _ = a := hx.eq

/-- `Semigroup.RegularLE` implies `Semigroup.GreenLLE`. -/
theorem RegularLE.greenLLE {a b : S} (h : RegularLE a b) : GreenLLE a b :=
  let ⟨_, f, _, _, _, hfb⟩ := h; ⟨f, (WithOne.coe_mul f b).symm.trans (congrArg _ hfb.symm)⟩

/-- `Semigroup.RegularLE` implies `Semigroup.GreenRLE`. -/
theorem RegularLE.greenRLE {a b : S} (h : RegularLE a b) : GreenRLE a b :=
  let ⟨e, _, _, _, hbe, _⟩ := h; ⟨e, (WithOne.coe_mul b e).symm.trans (congrArg _ hbe.symm)⟩

/-- On idempotents, `Semigroup.RegularLE` coincides with the Rees idempotent order
$e f = e \land f e = e$. -/
theorem regularLE_idempotents_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : RegularLE e f ↔ e * f = e ∧ f * e = e := by
  refine ⟨fun h ↦ ⟨hf.mul_eq_left_of_greenLLE h.greenLLE,
      hf.mul_eq_right_of_greenRLE h.greenRLE⟩,
    fun ⟨hef, hfe⟩ ↦ ⟨e, e, he, he, hfe.symm, hef.symm⟩⟩

/-- Passing to `MulOpposite` preserves `Semigroup.RegularLE`. -/
theorem regularLE_op_iff {a b : S} :
    RegularLE (MulOpposite.op a) (MulOpposite.op b) ↔ RegularLE a b := by
  refine ⟨fun ⟨e, f, he, hf, hbe, hfb⟩ ↦ ⟨f.unop, e.unop, ?_, ?_, ?_, ?_⟩,
    fun ⟨e, f, he, hf, hbe, hfb⟩ ↦ ⟨MulOpposite.op f, MulOpposite.op e, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [IsIdempotentElem, MulOpposite.unop_mul] using congrArg MulOpposite.unop hf.eq
  · simpa only [IsIdempotentElem, MulOpposite.unop_mul] using congrArg MulOpposite.unop he.eq
  · simpa only [MulOpposite.unop_op, MulOpposite.unop_mul] using congrArg MulOpposite.unop hfb
  · simpa only [MulOpposite.unop_op, MulOpposite.unop_mul] using congrArg MulOpposite.unop hbe
  · simp only [IsIdempotentElem, ← MulOpposite.op_mul, hf.eq]
  · simp only [IsIdempotentElem, ← MulOpposite.op_mul, he.eq]
  · simp only [← MulOpposite.op_mul, hfb]
  · simp only [← MulOpposite.op_mul, hbe]

/-- Nambooripad's characterization of `Semigroup.RegularLE` in a regular semigroup:
$a \le b \iff a \le_{\mathcal{R}} b \land
  \exists e \in E(S),\, e \mathrel{\mathcal{R}} a \land a = e b$. -/
theorem regularLE_iff_exists_greenR_mul (hS : IsRegular S) {a b : S} :
    RegularLE a b ↔ GreenRLE a b ∧ ∃ e : S, IsIdempotentElem e ∧ GreenR e a ∧ a = e * b := by
  refine ⟨fun h ↦ ⟨h.greenRLE, ?_⟩, fun ⟨hR, e, he, _, haeb⟩ ↦ ?_⟩
  · obtain ⟨_, f₁, _, hf₁, _, hafb⟩ := h
    obtain ⟨x, hx⟩ := hS a
    have hf₁a : f₁ * a = a := by rw [hafb, ← mul_assoc, hf₁.eq]
    refine ⟨a * x * f₁, ?_, ?_, ?_⟩
    · calc (a * x * f₁) * (a * x * f₁) = a * x * (f₁ * a) * x * f₁ := by simp only [mul_assoc]
        _ = (a * x * a) * x * f₁ := by rw [hf₁a]
        _ = a * x * f₁ := by rw [hx.eq]
    · exact ⟨⟨x * f₁, (WithOne.coe_mul a (x * f₁)).symm.trans
          (congrArg _ (mul_assoc a x f₁).symm)⟩,
        ⟨a, by rw [← WithOne.coe_mul, mul_assoc (a * x) f₁ a, hf₁a, hx.eq]⟩⟩
    · rw [mul_assoc, ← hafb, hx.eq]
  · obtain ⟨y, hy⟩ := hS b
    have hbya : (b * y) * a = a := by
      rcases hR with ⟨u, hu⟩
      cases u with
      | one =>
        rw [mul_one, WithOne.coe_inj] at hu
        rw [← hu]; exact hy.eq
      | coe s =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        rw [← hu, ← mul_assoc, hy.eq]
    have hea : e * a = a := by rw [haeb, ← mul_assoc, he.eq]
    have haya : a * y * a = a := by
      calc a * y * a = (e * b) * y * a := by rw [haeb]
        _ = e * ((b * y) * a) := by simp only [mul_assoc]
        _ = e * a := by rw [hbya]
        _ = a := hea
    refine ⟨y * a, e, ?_, he, hbya.symm.trans (mul_assoc b y a), haeb⟩
    rw [IsIdempotentElem, mul_assoc y a (y * a), ← mul_assoc a y a, haya]

end RegularOrder

/-! ### 3. Right Regular Bands and Left Regular Bands -/

section RegularBands

/-- A semigroup $S$ is a *right regular band* if it is a band ($x^2 = x$) satisfying $e f e = f e$
for all $e, f \in S$. -/
def IsRightRegularBand (S : Type*) [Semigroup S] : Prop :=
  IsBand S ∧ ∀ e f : S, e * f * e = f * e

/-- Definitional unfolding of `Semigroup.IsRightRegularBand`. -/
lemma isRightRegularBand_def (S : Type*) [Semigroup S] :
    IsRightRegularBand S = (IsBand S ∧ ∀ e f : S, e * f * e = f * e) := rfl

/-- Simp characterization of `Semigroup.IsRightRegularBand`. -/
@[simp, grind =] theorem isRightRegularBand_iff {S : Type*} [Semigroup S] :
    IsRightRegularBand S ↔ IsBand S ∧ ∀ e f : S, e * f * e = f * e := Iff.rfl

/-- Every right regular band is a band. -/
theorem IsRightRegularBand.isBand {S : Type*} [Semigroup S] (hS : IsRightRegularBand S) :
    IsBand S := hS.1

/-- Every right regular band is left reductive. -/
theorem IsRightRegularBand.isLeftReductive {S : Type*} [Semigroup S]
    (hS : IsRightRegularBand S) : IsLeftReductive S := fun a b h ↦ by
  have hab₁ : a * b = a := (h a).symm.trans (hS.1 a)
  have hab₂ : b * a = b := (h b).trans (hS.1 b)
  calc a = a * a := (hS.1 a).symm
    _ = a * b * a := by rw [hab₁]
    _ = b * a := hS.2 a b
    _ = b := hab₂

/-- A semigroup $S$ is a *left regular band* if it is a band ($x^2 = x$) satisfying $e f e = e f$
for all $e, f \in S$. -/
def IsLeftRegularBand (S : Type*) [Semigroup S] : Prop :=
  IsBand S ∧ ∀ e f : S, e * f * e = e * f

/-- Definitional unfolding of `Semigroup.IsLeftRegularBand`. -/
lemma isLeftRegularBand_def (S : Type*) [Semigroup S] :
    IsLeftRegularBand S = (IsBand S ∧ ∀ e f : S, e * f * e = e * f) := rfl

/-- Simp characterization of `Semigroup.IsLeftRegularBand`. -/
@[simp, grind =] theorem isLeftRegularBand_iff {S : Type*} [Semigroup S] :
    IsLeftRegularBand S ↔ IsBand S ∧ ∀ e f : S, e * f * e = e * f := Iff.rfl

/-- Every left regular band is a band. -/
theorem IsLeftRegularBand.isBand {S : Type*} [Semigroup S] (hS : IsLeftRegularBand S) :
    IsBand S := hS.1

/-- Passing to `MulOpposite` swaps `IsLeftRegularBand` and `IsRightRegularBand`. -/
theorem isLeftRegularBand_op_iff_isRightRegularBand {S : Type*} [Semigroup S] :
    IsLeftRegularBand Sᵐᵒᵖ ↔ IsRightRegularBand S := by
  simp only [isLeftRegularBand_iff, isRightRegularBand_iff, isBand_iff,
    MulOpposite.op_surjective.forall]
  refine and_congr ?_ ⟨fun h e f ↦ ?_, fun h e f ↦ ?_⟩
  · exact forall_congr' fun x ↦
      ⟨fun hx ↦ MulOpposite.op_injective hx, fun hx ↦ congrArg MulOpposite.op hx⟩
  · exact MulOpposite.op_injective (by simpa only [← MulOpposite.op_mul, mul_assoc] using h e f)
  · exact MulOpposite.unop_injective (by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using h e f)

/-- Passing to `MulOpposite` swaps `IsRightRegularBand` and `IsLeftRegularBand`. -/
theorem isRightRegularBand_op_iff_isLeftRegularBand {S : Type*} [Semigroup S] :
    IsRightRegularBand Sᵐᵒᵖ ↔ IsLeftRegularBand S := by
  simp only [isRightRegularBand_iff, isLeftRegularBand_iff, isBand_iff,
    MulOpposite.op_surjective.forall]
  refine and_congr ?_ ⟨fun h e f ↦ ?_, fun h e f ↦ ?_⟩
  · exact forall_congr' fun x ↦
      ⟨fun hx ↦ MulOpposite.op_injective hx, fun hx ↦ congrArg MulOpposite.op hx⟩
  · exact MulOpposite.op_injective (by simpa only [← MulOpposite.op_mul, mul_assoc] using h e f)
  · exact MulOpposite.unop_injective (by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using h e f)

/-- Every left regular band is right reductive. -/
theorem IsLeftRegularBand.isRightReductive {S : Type*} [Semigroup S]
    (hS : IsLeftRegularBand S) : IsRightReductive S := fun a b h ↦ by
  have hab₁ : b * a = a := (h a).symm.trans (hS.1 a)
  have hab₂ : a * b = b := (h b).trans (hS.1 b)
  calc a = a * a := (hS.1 a).symm
    _ = a * (b * a) := by rw [hab₁]
    _ = a * b * a := (mul_assoc a b a).symm
    _ = a * b := hS.2 a b
    _ = b := hab₂

end RegularBands

/-! ### 4. $\mathcal{L}$-Unipotent and $\mathcal{R}$-Unipotent Semigroups -/

section LRUnipotent

/-- A semigroup $S$ is *$\mathcal{L}$-unipotent* (right inverse) if $S$ is regular and every
$\mathcal{L}$-class contains at most one (hence a unique) idempotent. -/
def IsLUnipotent (S : Type*) [Semigroup S] : Prop :=
  IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenL e f → e = f

/-- Definitional unfolding of `Semigroup.IsLUnipotent`. -/
lemma isLUnipotent_def (S : Type*) [Semigroup S] :
    IsLUnipotent S =
      (IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenL e f → e = f) :=
  rfl

/-- Simp characterization of `Semigroup.IsLUnipotent`. -/
@[simp, grind =] theorem isLUnipotent_iff {S : Type*} [Semigroup S] :
    IsLUnipotent S ↔
      IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenL e f → e = f :=
  Iff.rfl

/-- Every $\mathcal{L}$-unipotent semigroup is regular. -/
theorem IsLUnipotent.isRegular {S : Type*} [Semigroup S] (hS : IsLUnipotent S) : IsRegular S :=
  hS.1

/-- A semigroup $S$ is *$\mathcal{R}$-unipotent* (left inverse) if $S$ is regular and every
$\mathcal{R}$-class contains at most one (hence a unique) idempotent. -/
def IsRUnipotent (S : Type*) [Semigroup S] : Prop :=
  IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenR e f → e = f

/-- Definitional unfolding of `Semigroup.IsRUnipotent`. -/
lemma isRUnipotent_def (S : Type*) [Semigroup S] :
    IsRUnipotent S =
      (IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenR e f → e = f) :=
  rfl

/-- Simp characterization of `Semigroup.IsRUnipotent`. -/
@[simp, grind =] theorem isRUnipotent_iff {S : Type*} [Semigroup S] :
    IsRUnipotent S ↔
      IsRegular S ∧ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → GreenR e f → e = f :=
  Iff.rfl

/-- Every $\mathcal{R}$-unipotent semigroup is regular. -/
theorem IsRUnipotent.isRegular {S : Type*} [Semigroup S] (hS : IsRUnipotent S) : IsRegular S :=
  hS.1

private lemma isIdempotentElem_op_iff {S : Type*} [Semigroup S] {e : S} :
    IsIdempotentElem (MulOpposite.op e) ↔ IsIdempotentElem e :=
  ⟨fun h ↦ MulOpposite.op_injective h, fun h ↦ congrArg MulOpposite.op h⟩

/-- Passing to `MulOpposite` swaps `IsRUnipotent` and `IsLUnipotent`. -/
theorem isRUnipotent_op_iff_isLUnipotent {S : Type*} [Semigroup S] :
    IsRUnipotent Sᵐᵒᵖ ↔ IsLUnipotent S := by
  simp only [isRUnipotent_iff, isLUnipotent_iff, isRegular_mulOpposite_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e f he hf hL ↦ MulOpposite.op_injective <|
    h (isIdempotentElem_op_iff.mpr he) (isIdempotentElem_op_iff.mpr hf)
      (greenR_op_iff_greenL.mpr hL), fun h e f he hf hR ↦ MulOpposite.unop_injective <|
    h (isIdempotentElem_op_iff.mp (by simpa only [MulOpposite.op_unop] using he))
      (isIdempotentElem_op_iff.mp (by simpa only [MulOpposite.op_unop] using hf))
      (greenR_op_iff_greenL.mp (by simpa only [MulOpposite.op_unop] using hR))⟩

/-- Passing to `MulOpposite` swaps `IsLUnipotent` and `IsRUnipotent`. -/
theorem isLUnipotent_op_iff_isRUnipotent {S : Type*} [Semigroup S] :
    IsLUnipotent Sᵐᵒᵖ ↔ IsRUnipotent S := by
  simp only [isLUnipotent_iff, isRUnipotent_iff, isRegular_mulOpposite_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e f he hf hR ↦ MulOpposite.op_injective <|
    h (isIdempotentElem_op_iff.mpr he) (isIdempotentElem_op_iff.mpr hf)
      (greenL_op_iff_greenR.mpr hR), fun h e f he hf hL ↦ MulOpposite.unop_injective <|
    h (isIdempotentElem_op_iff.mp (by simpa only [MulOpposite.op_unop] using he))
      (isIdempotentElem_op_iff.mp (by simpa only [MulOpposite.op_unop] using hf))
      (greenL_op_iff_greenR.mp (by simpa only [MulOpposite.op_unop] using hL))⟩

section LUnipotentTFAE

variable {S : Type*} [Semigroup S]

private lemma isIdempotentElem_mul_of_isLUnipotent (hS : IsLUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e * f) := by
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hS.isRegular (e * f))
  rcases isSemigroupInverse_iff.mp hx with ⟨hx1, hx2⟩
  let g : S := f * x * e
  have hg_idem : IsIdempotentElem g := by
    rw [IsIdempotentElem]
    calc (f * x * e) * (f * x * e) = f * (x * (e * f) * x) * e := by simp only [mul_assoc]
      _ = f * x * e := by rw [hx2]
  have hga : (e * f) * g * (e * f) = e * f := by
    calc (e * f) * (f * x * e) * (e * f) = (e * f) * x * (e * f) := by
          simp only [mul_assoc]; rw [← mul_assoc f f, hf.eq, ← mul_assoc e e, he.eq]
      _ = e * f := hx1
  have hgag : g * (e * f) * g = g := by
    calc (f * x * e) * (e * f) * (f * x * e) = f * (x * (e * f) * x) * e := by
          simp only [mul_assoc]; rw [← mul_assoc e e, he.eq, ← mul_assoc f f, hf.eq]
      _ = f * x * e := by rw [hx2]
  have hag_idem : IsIdempotentElem ((e * f) * g) := by
    rw [IsIdempotentElem, ← mul_assoc ((e * f) * g) (e * f) g, hga]
  have hga_idem : IsIdempotentElem (g * (e * f)) := by
    rw [IsIdempotentElem, mul_assoc g (e * f) (g * (e * f)), ← mul_assoc (e * f) g (e * f), hga]
  have hL : GreenL g ((e * f) * g) :=
    ⟨⟨g, by rw [← WithOne.coe_mul, ← mul_assoc, hgag]⟩, ⟨e * f, (WithOne.coe_mul (e * f) g).symm⟩⟩
  have h_eq : g = (e * f) * g := hS.2 hg_idem hag_idem hL
  rw [show e * f = g * (e * f) from hga.symm.trans (by rw [← h_eq])]; exact hga_idem

/-- **Venkatesan–Edwards 7-way characterization** of $\mathcal{L}$-unipotent semigroups within
the class of regular semigroups. -/
theorem isLUnipotent_tfae (hS : IsRegular S) :
    [IsLUnipotent S,
     ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
       rightPrincipalIdeal e ∩ rightPrincipalIdeal f = rightPrincipalIdeal (e * f) ∧
         rightPrincipalIdeal (e * f) = rightPrincipalIdeal (f * e),
     ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
       IsIdempotentElem (e * f) ∧ e * f * e = f * e,
     ∀ ⦃a x y : S⦄, IsSemigroupInverse a x → IsSemigroupInverse a y → x * a = y * a,
     ∀ ⦃a e x : S⦄, IsIdempotentElem e → GreenL e a → IsSemigroupInverse a x → e = x * a,
     ∀ ⦃a x y e : S⦄, IsSemigroupInverse a x → IsSemigroupInverse a y →
       IsIdempotentElem e → x * e * a = y * e * a,
     ∀ ⦃a x e : S⦄, IsSemigroupInverse a x → IsIdempotentElem e → a * x * e * a = e * a].TFAE := by
  tfae_have 1 → 3 := fun h1 e f he hf ↦ by
    have hef := isIdempotentElem_mul_of_isLUnipotent h1 he hf
    have hfe := isIdempotentElem_mul_of_isLUnipotent h1 hf he
    have hefe : IsIdempotentElem (e * f * e) := by
      have h' := isIdempotentElem_mul_of_isLUnipotent h1 hef hfe
      rwa [mul_assoc e f, ← mul_assoc f f e, hf.eq, ← mul_assoc] at h'
    have hL : GreenL (e * f * e) (f * e) :=
      ⟨⟨e, (WithOne.coe_mul e (f * e)).symm.trans (by rw [mul_assoc])⟩,
       ⟨f * e, (WithOne.coe_mul (f * e) (e * f * e)).symm.trans (congrArg _ <| by
         calc (f * e) * (e * f * e) = f * (e * e) * f * e := by simp only [mul_assoc]
           _ = (f * e) * (f * e) := by rw [he.eq]; simp only [mul_assoc]
           _ = f * e := hfe.eq)⟩⟩
    exact ⟨hef, h1.2 hefe hfe hL⟩
  tfae_have 3 → 2 := fun h3 e f he hf ↦ by
    refine ⟨Set.ext fun z ↦ ?_, greenR_iff_rightPrincipalIdeal_eq.mp ⟨?_, ?_⟩⟩
    · simp only [Set.mem_inter_iff, mem_rightPrincipalIdeal_iff]
      refine ⟨fun ⟨hze, hzf⟩ ↦ ⟨z, by rw [← WithOne.coe_mul, mul_assoc,
          hf.mul_eq_right_of_greenRLE hzf, he.mul_eq_right_of_greenRLE hze]⟩,
        fun hzef ↦ ⟨hzef.trans ⟨f, (WithOne.coe_mul e f).symm⟩,
          hzef.trans ⟨e * f, (WithOne.coe_mul f (e * f)).symm.trans
            (congrArg _ (by rw [← mul_assoc, (h3 hf he).2]))⟩⟩⟩
    · exact ⟨e * f, (WithOne.coe_mul (f * e) (e * f)).symm.trans (congrArg _ <| by
        calc (f * e) * (e * f) = f * (e * e) * f := by simp only [mul_assoc]
          _ = e * f := by rw [he.eq, (h3 hf he).2])⟩
    · exact ⟨f * e, (WithOne.coe_mul (e * f) (f * e)).symm.trans (congrArg _ <| by
        calc (e * f) * (f * e) = e * (f * f) * e := by simp only [mul_assoc]
          _ = f * e := by rw [hf.eq, (h3 he hf).2])⟩
  tfae_have 2 → 1 := fun h2 ↦ ⟨hS, fun e f he hf hL ↦ by
    have hef : e * f = e := hf.mul_eq_left_of_greenLLE hL.1
    have hfe : f * e = f := he.mul_eq_left_of_greenLLE hL.2
    have hR : GreenR e f := greenR_iff_rightPrincipalIdeal_eq.mpr <|
      calc rightPrincipalIdeal e = rightPrincipalIdeal (e * f) := by rw [hef]
        _ = rightPrincipalIdeal (f * e) := (h2 he hf).2
        _ = rightPrincipalIdeal f := by rw [hfe]
    exact hef.symm.trans (he.mul_eq_right_of_greenRLE hR.2)⟩
  tfae_have 1 → 5 := fun h1 a e x he hL hx ↦
    h1.2 he hx.mul_left_idempotent (hL.trans
      ⟨⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.isInnerInverse_left.eq]⟩,
       ⟨x, (WithOne.coe_mul x a).symm⟩⟩)
  tfae_have 5 → 4 := fun h5 a x y hx hy ↦
    h5 hx.mul_left_idempotent
      ⟨⟨x, (WithOne.coe_mul x a).symm⟩,
       ⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.isInnerInverse_left.eq]⟩⟩ hy
  tfae_have 4 → 1 := fun h4 ↦ ⟨hS, fun e f he hf hL ↦ by
    have hef := hf.mul_eq_left_of_greenLLE hL.1
    have hfe := he.mul_eq_left_of_greenLLE hL.2
    exact he.eq.symm.trans ((h4 he.isSemigroupInverse_self
      (isSemigroupInverse_iff.mpr ⟨by rw [hef, he.eq], by rw [hfe, hf.eq]⟩)).trans hfe)⟩
  tfae_have 3 → 7 := fun h3 a x e hx he ↦ by
    calc a * x * e * a = ((a * x) * e * (a * x)) * a := by
          simp only [mul_assoc, hx.isInnerInverse_left.eq]
      _ = (e * (a * x)) * a := by rw [(h3 hx.mul_right_idempotent he).2]
      _ = e * a := by rw [mul_assoc, hx.isInnerInverse_left.eq]
  tfae_have 7 → 4 := fun h7 a x y hx hy ↦ by
    have hxa : IsIdempotentElem (x * a) := hx.mul_left_idempotent
    calc x * a = (x * a) * (x * a) := hxa.eq.symm
      _ = x * (a * y * a) * (x * a) := by rw [hy.isInnerInverse_left.eq]
      _ = (x * a) * (x * a) * (y * a) * (x * a) := by rw [hxa.eq]; simp only [mul_assoc]
      _ = (y * a) * (x * a) := h7 hxa.isSemigroupInverse_self hy.mul_left_idempotent
      _ = y * a := by rw [mul_assoc y a (x * a), ← mul_assoc a x a, hx.isInnerInverse_left.eq]
  tfae_have 7 → 6 := fun h7 a x y e hx hy he ↦ by
    have hxa : IsIdempotentElem (x * a) := hx.mul_left_idempotent
    have hxy : x * a = y * a :=
      calc x * a = (x * a) * (x * a) := hxa.eq.symm
        _ = x * (a * y * a) * (x * a) := by rw [hy.isInnerInverse_left.eq]
        _ = (x * a) * (x * a) * (y * a) * (x * a) := by rw [hxa.eq]; simp only [mul_assoc]
        _ = (y * a) * (x * a) := h7 hxa.isSemigroupInverse_self hy.mul_left_idempotent
        _ = y * a := by rw [mul_assoc y a (x * a), ← mul_assoc a x a, hx.isInnerInverse_left.eq]
    calc x * e * a = x * (a * y * e * a) := by rw [mul_assoc x e a, ← h7 hy he]
      _ = (x * a) * y * e * a := by simp only [mul_assoc]
      _ = y * e * a := by rw [hxy, hy.isInnerInverse_right.eq]
  tfae_have 6 → 1 := fun h6 ↦ ⟨hS, fun e f he hf hL ↦ by
    have hef := hf.mul_eq_left_of_greenLLE hL.1
    have hfe := he.mul_eq_left_of_greenLLE hL.2
    have h6' := h6 he.isSemigroupInverse_self
      (isSemigroupInverse_iff.mpr ⟨by rw [hef, he.eq], by rw [hfe, hf.eq]⟩) he
    calc e = e * e * e := by rw [he.eq, he.eq]
      _ = f * e * e := h6'
      _ = f := by rw [hfe, hfe]⟩
  tfae_finish

/-- In an $\mathcal{L}$-unipotent semigroup, the intersection of two principal right ideals
generated by idempotents $e, f$ is generated by $e f$, and $e f \mathrel{\mathcal{R}} f e$. -/
theorem IsLUnipotent.rightPrincipalIdeal_inter (hS : IsLUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    rightPrincipalIdeal e ∩ rightPrincipalIdeal f = rightPrincipalIdeal (e * f) ∧
      rightPrincipalIdeal (e * f) = rightPrincipalIdeal (f * e) := by
  have h : IsLUnipotent S ↔ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
      rightPrincipalIdeal e ∩ rightPrincipalIdeal f = rightPrincipalIdeal (e * f) ∧
        rightPrincipalIdeal (e * f) = rightPrincipalIdeal (f * e) :=
    (isLUnipotent_tfae hS.isRegular).out 1 2
  exact h.mp hS he hf

/-- The product of two idempotents in an $\mathcal{L}$-unipotent semigroup is idempotent. -/
theorem IsLUnipotent.isIdempotentElem_mul (hS : IsLUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e * f) :=
  isIdempotentElem_mul_of_isLUnipotent hS he hf

/-- Idempotents in an $\mathcal{L}$-unipotent semigroup satisfy $e f e = f e$. -/
theorem IsLUnipotent.idem_mul_idem_eq (hS : IsLUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e * f * e = f * e := by
  have h : IsLUnipotent S ↔ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
      IsIdempotentElem (e * f) ∧ e * f * e = f * e := (isLUnipotent_tfae hS.isRegular).out 1 3
  exact (h.mp hS he hf).2

/-- In an $\mathcal{L}$-unipotent semigroup, $a x e a = e a$ for any inverse $x$ of $a$ and
idempotent $e$. -/
theorem IsLUnipotent.mul_inv_idem_eq (hS : IsLUnipotent S) {a x e : S}
    (hx : IsSemigroupInverse a x) (he : IsIdempotentElem e) : a * x * e * a = e * a := by
  have h : IsLUnipotent S ↔ ∀ ⦃a x e : S⦄,
      IsSemigroupInverse a x → IsIdempotentElem e → a * x * e * a = e * a :=
    (isLUnipotent_tfae hS.isRegular).out 1 7
  exact h.mp hS hx he

/-- Dual **Venkatesan–Edwards 7-way characterization** of $\mathcal{R}$-unipotent semigroups within
the class of regular semigroups. -/
theorem isRUnipotent_tfae (hS : IsRegular S) :
    [IsRUnipotent S,
     ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
       leftPrincipalIdeal e ∩ leftPrincipalIdeal f = leftPrincipalIdeal (e * f) ∧
         leftPrincipalIdeal (e * f) = leftPrincipalIdeal (f * e),
     ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
       IsIdempotentElem (e * f) ∧ e * f * e = e * f,
     ∀ ⦃a x y : S⦄, IsSemigroupInverse a x → IsSemigroupInverse a y → a * x = a * y,
     ∀ ⦃a e x : S⦄, IsIdempotentElem e → GreenR e a → IsSemigroupInverse a x → e = a * x,
     ∀ ⦃a x y e : S⦄, IsSemigroupInverse a x → IsSemigroupInverse a y →
       IsIdempotentElem e → a * e * x = a * e * y,
     ∀ ⦃a x e : S⦄, IsSemigroupInverse a x → IsIdempotentElem e → a * e * x * a = a * e].TFAE := by
  have hSop : IsRegular Sᵐᵒᵖ := isRegular_mulOpposite_iff.mpr hS
  have htfae := isLUnipotent_tfae hSop
  tfae_have 1 ↔ 2 := by
    have h12 : IsLUnipotent Sᵐᵒᵖ ↔ ∀ ⦃e f : Sᵐᵒᵖ⦄, IsIdempotentElem e → IsIdempotentElem f →
        rightPrincipalIdeal e ∩ rightPrincipalIdeal f = rightPrincipalIdeal (e * f) ∧
          rightPrincipalIdeal (e * f) = rightPrincipalIdeal (f * e) := htfae.out 1 2
    rw [isLUnipotent_op_iff_isRUnipotent] at h12
    refine h12.trans ⟨fun h e f he hf ↦ ?_, fun h e f he hf ↦ ?_⟩
    · have hop := h (isIdempotentElem_op_iff.mpr hf) (isIdempotentElem_op_iff.mpr he)
      refine ⟨Set.ext fun x ↦ ?_, ?_⟩
      · have hx := Set.ext_iff.mp hop.1 (MulOpposite.op x)
        simp only [Set.mem_inter_iff, mem_rightPrincipalIdeal_iff, mem_leftPrincipalIdeal_iff,
          ← MulOpposite.op_mul, greenRLE_op_iff_greenLLE] at hx ⊢
        exact and_comm.trans hx
      · rw [← greenL_iff_leftPrincipalIdeal_eq, ← greenR_op_iff_greenL, MulOpposite.op_mul,
          MulOpposite.op_mul, greenR_iff_rightPrincipalIdeal_eq]; exact hop.2
    · obtain ⟨e', rfl⟩ := MulOpposite.op_surjective e
      obtain ⟨f', rfl⟩ := MulOpposite.op_surjective f
      have hop := h (isIdempotentElem_op_iff.mp hf) (isIdempotentElem_op_iff.mp he)
      refine ⟨Set.ext fun x ↦ ?_, ?_⟩
      · obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
        have hx := Set.ext_iff.mp hop.1 x'
        simp only [Set.mem_inter_iff, mem_rightPrincipalIdeal_iff, mem_leftPrincipalIdeal_iff,
          ← MulOpposite.op_mul, greenRLE_op_iff_greenLLE] at hx ⊢
        exact and_comm.trans hx
      · rw [← greenR_iff_rightPrincipalIdeal_eq, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
          greenR_op_iff_greenL, greenL_iff_leftPrincipalIdeal_eq]; exact hop.2
  tfae_have 1 ↔ 3 := by
    have h13 : IsLUnipotent Sᵐᵒᵖ ↔ ∀ ⦃e f : Sᵐᵒᵖ⦄, IsIdempotentElem e → IsIdempotentElem f →
        IsIdempotentElem (e * f) ∧ e * f * e = f * e := htfae.out 1 3
    rw [isLUnipotent_op_iff_isRUnipotent] at h13
    refine h13.trans ⟨fun h e f he hf ↦ ?_, fun h e f he hf ↦ ?_⟩
    · exact ⟨isIdempotentElem_op_iff.mp (by simpa only [← MulOpposite.op_mul] using
          (h (isIdempotentElem_op_iff.mpr hf) (isIdempotentElem_op_iff.mpr he)).1),
        MulOpposite.op_injective (by simpa only [← MulOpposite.op_mul, mul_assoc] using
          (h (isIdempotentElem_op_iff.mpr he) (isIdempotentElem_op_iff.mpr hf)).2)⟩
    · obtain ⟨e', rfl⟩ := MulOpposite.op_surjective e
      obtain ⟨f', rfl⟩ := MulOpposite.op_surjective f
      exact ⟨isIdempotentElem_op_iff.mpr
          (h (isIdempotentElem_op_iff.mp hf) (isIdempotentElem_op_iff.mp he)).1,
        by simpa only [← MulOpposite.op_mul, mul_assoc] using congrArg MulOpposite.op <|
          (h (isIdempotentElem_op_iff.mp he) (isIdempotentElem_op_iff.mp hf)).2⟩
  tfae_have 1 ↔ 4 := by
    have h14 : IsLUnipotent Sᵐᵒᵖ ↔ ∀ ⦃a x y : Sᵐᵒᵖ⦄,
        IsSemigroupInverse a x → IsSemigroupInverse a y → x * a = y * a := htfae.out 1 4
    rw [isLUnipotent_op_iff_isRUnipotent] at h14
    refine h14.trans ⟨fun h a x y hx hy ↦ MulOpposite.op_injective <|
        h (isSemigroupInverse_op_iff.mpr hx) (isSemigroupInverse_op_iff.mpr hy),
      fun h a x y hx hy ↦ ?_⟩
    obtain ⟨a', rfl⟩ := MulOpposite.op_surjective a
    obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨y', rfl⟩ := MulOpposite.op_surjective y
    exact congrArg MulOpposite.op <|
      h (isSemigroupInverse_op_iff.mp hx) (isSemigroupInverse_op_iff.mp hy)
  tfae_have 1 ↔ 5 := by
    have h15 : IsLUnipotent Sᵐᵒᵖ ↔ ∀ ⦃a e x : Sᵐᵒᵖ⦄,
        IsIdempotentElem e → GreenL e a → IsSemigroupInverse a x → e = x * a := htfae.out 1 5
    rw [isLUnipotent_op_iff_isRUnipotent] at h15
    refine h15.trans ⟨fun h a e x he hR hx ↦ MulOpposite.op_injective <|
        h (isIdempotentElem_op_iff.mpr he) (greenL_op_iff_greenR.mpr hR)
          (isSemigroupInverse_op_iff.mpr hx),
      fun h a e x he hL hx ↦ ?_⟩
    obtain ⟨a', rfl⟩ := MulOpposite.op_surjective a
    obtain ⟨e', rfl⟩ := MulOpposite.op_surjective e
    obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op <| h (isIdempotentElem_op_iff.mp he)
      (greenL_op_iff_greenR.mp hL) (isSemigroupInverse_op_iff.mp hx)
  tfae_have 1 ↔ 6 := by
    have h16 : IsLUnipotent Sᵐᵒᵖ ↔ ∀ ⦃a x y e : Sᵐᵒᵖ⦄, IsSemigroupInverse a x →
        IsSemigroupInverse a y → IsIdempotentElem e → x * e * a = y * e * a := htfae.out 1 6
    rw [isLUnipotent_op_iff_isRUnipotent] at h16
    refine h16.trans ⟨fun h a x y e hx hy he ↦ MulOpposite.op_injective (by
        simpa only [← MulOpposite.op_mul, mul_assoc] using h (isSemigroupInverse_op_iff.mpr hx)
          (isSemigroupInverse_op_iff.mpr hy) (isIdempotentElem_op_iff.mpr he)),
      fun h a x y e hx hy he ↦ ?_⟩
    obtain ⟨a', rfl⟩ := MulOpposite.op_surjective a
    obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨y', rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨e', rfl⟩ := MulOpposite.op_surjective e
    simpa only [← MulOpposite.op_mul, mul_assoc] using congrArg MulOpposite.op <|
      h (isSemigroupInverse_op_iff.mp hx) (isSemigroupInverse_op_iff.mp hy)
        (isIdempotentElem_op_iff.mp he)
  tfae_have 1 ↔ 7 := by
    have h17 : IsLUnipotent Sᵐᵒᵖ ↔ ∀ ⦃a x e : Sᵐᵒᵖ⦄,
        IsSemigroupInverse a x → IsIdempotentElem e → a * x * e * a = e * a := htfae.out 1 7
    rw [isLUnipotent_op_iff_isRUnipotent] at h17
    refine h17.trans ⟨fun h a x e hx he ↦ MulOpposite.op_injective (by
        simpa only [← MulOpposite.op_mul, mul_assoc] using
          h (isSemigroupInverse_op_iff.mpr hx) (isIdempotentElem_op_iff.mpr he)),
      fun h a x e hx he ↦ ?_⟩
    obtain ⟨a', rfl⟩ := MulOpposite.op_surjective a
    obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨e', rfl⟩ := MulOpposite.op_surjective e
    simpa only [← MulOpposite.op_mul, mul_assoc] using congrArg MulOpposite.op <|
      h (isSemigroupInverse_op_iff.mp hx) (isIdempotentElem_op_iff.mp he)
  tfae_finish

/-- In an $\mathcal{R}$-unipotent semigroup, the intersection of two principal left ideals
generated by idempotents $e, f$ is generated by $e f$, and $e f \mathrel{\mathcal{L}} f e$. -/
theorem IsRUnipotent.leftPrincipalIdeal_inter (hS : IsRUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    leftPrincipalIdeal e ∩ leftPrincipalIdeal f = leftPrincipalIdeal (e * f) ∧
      leftPrincipalIdeal (e * f) = leftPrincipalIdeal (f * e) := by
  have h : IsRUnipotent S ↔ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
      leftPrincipalIdeal e ∩ leftPrincipalIdeal f = leftPrincipalIdeal (e * f) ∧
        leftPrincipalIdeal (e * f) = leftPrincipalIdeal (f * e) :=
    (isRUnipotent_tfae hS.isRegular).out 1 2
  exact h.mp hS he hf

/-- The product of two idempotents in an $\mathcal{R}$-unipotent semigroup is idempotent. -/
theorem IsRUnipotent.isIdempotentElem_mul (hS : IsRUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e * f) := by
  have h : IsRUnipotent S ↔ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
      IsIdempotentElem (e * f) ∧ e * f * e = e * f := (isRUnipotent_tfae hS.isRegular).out 1 3
  exact (h.mp hS he hf).1

/-- Idempotents in an $\mathcal{R}$-unipotent semigroup satisfy $e f e = e f$. -/
theorem IsRUnipotent.idem_mul_idem_eq (hS : IsRUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e * f * e = e * f := by
  have h : IsRUnipotent S ↔ ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
      IsIdempotentElem (e * f) ∧ e * f * e = e * f := (isRUnipotent_tfae hS.isRegular).out 1 3
  exact (h.mp hS he hf).2

end LUnipotentTFAE

section LUnipotentStructure

variable {S : Type*} [Semigroup S]

/-- The subsemigroup $E(S)$ of idempotent elements of an $\mathcal{L}$-unipotent semigroup $S$. -/
def IsLUnipotent.idempotentSubsemigroup (hS : IsLUnipotent S) : Subsemigroup S where
  carrier := {e : S | IsIdempotentElem e}
  mul_mem' he hf := hS.isIdempotentElem_mul he hf

/-- Definitional unfolding of `Semigroup.IsLUnipotent.idempotentSubsemigroup`. -/
lemma IsLUnipotent.idempotentSubsemigroup_def (hS : IsLUnipotent S) :
    (hS.idempotentSubsemigroup : Set S) = {e : S | IsIdempotentElem e} := rfl

/-- Membership characterization for `IsLUnipotent.idempotentSubsemigroup`. -/
@[simp, grind =] theorem IsLUnipotent.mem_idempotentSubsemigroup_iff (hS : IsLUnipotent S)
    {e : S} : e ∈ hS.idempotentSubsemigroup ↔ IsIdempotentElem e := Iff.rfl

/-- The idempotent subsemigroup $E(S)$ of an $\mathcal{L}$-unipotent semigroup is a right
regular band. -/
theorem IsLUnipotent.isRightRegularBand_idempotents (hS : IsLUnipotent S) :
    IsRightRegularBand hS.idempotentSubsemigroup :=
  ⟨fun e ↦ Subtype.ext e.property.eq, fun e f ↦ Subtype.ext
      (hS.idem_mul_idem_eq e.property f.property)⟩

/-- On idempotents of an $\mathcal{L}$-unipotent semigroup, Green's $\le_{\mathcal{L}}$ order
coincides with the natural partial order `Semigroup.RegularLE`. -/
theorem IsLUnipotent.idempotent_greenLLE_iff_regularLE (hS : IsLUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : GreenLLE e f ↔ RegularLE e f := by
  refine ⟨fun hL ↦ ?_, RegularLE.greenLLE⟩
  have hef : e * f = e := hf.mul_eq_left_of_greenLLE hL
  have hL' : GreenL e (f * e) :=
    ⟨⟨e, by rw [← WithOne.coe_mul, ← mul_assoc, hef, he.eq]⟩, ⟨f, (WithOne.coe_mul f e).symm⟩⟩
  exact (regularLE_idempotents_iff he hf).mpr
    ⟨hef, (hS.2 he (hS.isIdempotentElem_mul hf he) hL').symm⟩

/-- In an $\mathcal{L}$-unipotent semigroup, `RegularLE a b` holds iff $a = f b$ for some
idempotent $f \in E(S)$. -/
theorem IsLUnipotent.regularLE_iff_exists_idempotent_mul (hS : IsLUnipotent S) {a b : S} :
    RegularLE a b ↔ ∃ f : S, IsIdempotentElem f ∧ a = f * b := by
  refine ⟨fun ⟨_, f, _, hf, _, hfb⟩ ↦ ⟨f, hf, hfb⟩, fun ⟨f, hf, hfb⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hS.isRegular b)
  have hbxfb : b * x * f * b = f * b := hS.mul_inv_idem_eq hx hf
  refine ⟨x * f * b, f, ?_, hf, by rw [hfb, ← hbxfb]; simp only [mul_assoc], hfb⟩
  rw [IsIdempotentElem]
  calc (x * f * b) * (x * f * b) = x * f * (b * x * f * b) := by simp only [mul_assoc]
    _ = x * (f * f) * b := by rw [hbxfb]; simp only [mul_assoc]
    _ = x * f * b := by rw [hf.eq]

/-- In an $\mathcal{L}$-unipotent semigroup, distinct elements $a \ne b$ can be separated on the
left by an idempotent: $\exists f \in E(S),\, f a \ne f b$. -/
theorem IsLUnipotent.exists_idempotent_mul_ne_of_ne (hS : IsLUnipotent S) {a b : S}
    (hab : a ≠ b) : ∃ f : S, IsIdempotentElem f ∧ f * a ≠ f * b := by
  by_contra h; push Not at h
  obtain ⟨x, hx⟩ := hS.isRegular a; obtain ⟨y, hy⟩ := hS.isRegular b
  have hle₁ : RegularLE a b := hS.regularLE_iff_exists_idempotent_mul.mpr
    ⟨a * x, hx.isIdempotentElem_mul_right, hx.eq.symm.trans (h _ hx.isIdempotentElem_mul_right)⟩
  have hle₂ : RegularLE b a := hS.regularLE_iff_exists_idempotent_mul.mpr
    ⟨b * y, hy.isIdempotentElem_mul_right,
      hy.eq.symm.trans (h _ hy.isIdempotentElem_mul_right).symm⟩
  exact hab (hle₁.antisymm hle₂)

/-- Every $\mathcal{L}$-unipotent semigroup is left reductive. -/
theorem IsLUnipotent.isLeftReductive (hS : IsLUnipotent S) : IsLeftReductive S :=
  fun _ _ h ↦ by_contra fun hab ↦
    let ⟨f, _, hne⟩ := hS.exists_idempotent_mul_ne_of_ne hab; hne (h f)

/-- Meet-semilattice structure on `Semigroup.GreenRPoset S` for an $\mathcal{L}$-unipotent
semigroup $S$, with meet $R_e \sqcap R_f = R_{e f}$ for idempotents $e, f \in E(S)$. -/
@[instance_reducible]
noncomputable def IsLUnipotent.greenRPosetSemilatticeInf (hS : IsLUnipotent S) :
    SemilatticeInf (GreenRPoset S) :=
  let rep : GreenRPoset S → S :=
    fun x ↦ Classical.choose (GreenRPoset.exists_isIdempotentElem_mk hS.isRegular x)
  have rep_idem : ∀ x : GreenRPoset S, IsIdempotentElem (rep x) :=
    fun x ↦ (Classical.choose_spec (GreenRPoset.exists_isIdempotentElem_mk hS.isRegular x)).1
  have rep_mk : ∀ x : GreenRPoset S, GreenRPoset.mk (rep x) = x :=
    fun x ↦ (Classical.choose_spec (GreenRPoset.exists_isIdempotentElem_mk hS.isRegular x)).2.symm
  have h_inf_mk : ∀ {e f : S}, IsIdempotentElem e → IsIdempotentElem f →
      GreenRPoset.mk (rep (GreenRPoset.mk e) * rep (GreenRPoset.mk f)) = GreenRPoset.mk (e * f) :=
    fun {e f} he hf ↦ GreenRPoset.mk_eq_mk_iff.mpr <| greenR_iff_rightPrincipalIdeal_eq.mpr <| by
      rw [← (hS.rightPrincipalIdeal_inter (rep_idem _) (rep_idem _)).1,
        ← (hS.rightPrincipalIdeal_inter he hf).1,
        greenR_iff_rightPrincipalIdeal_eq.mp (GreenRPoset.mk_eq_mk_iff.mp (rep_mk _)),
        greenR_iff_rightPrincipalIdeal_eq.mp (GreenRPoset.mk_eq_mk_iff.mp (rep_mk _))]
  { inf := fun x y ↦ GreenRPoset.mk (rep x * rep y)
    inf_le_left := fun x y ↦ by
      have hx := rep_mk x; have hy := rep_mk y
      conv_lhs => rw [← hx, ← hy]
      conv_rhs => rw [← hx]
      rw [h_inf_mk (rep_idem x) (rep_idem y), GreenRPoset.le_iff_rightPrincipalIdeal_subset,
        ← (hS.rightPrincipalIdeal_inter (rep_idem x) (rep_idem y)).1]
      exact Set.inter_subset_left
    inf_le_right := fun x y ↦ by
      have hx := rep_mk x; have hy := rep_mk y
      conv_lhs => rw [← hx, ← hy]
      conv_rhs => rw [← hy]
      rw [h_inf_mk (rep_idem x) (rep_idem y), GreenRPoset.le_iff_rightPrincipalIdeal_subset,
        ← (hS.rightPrincipalIdeal_inter (rep_idem x) (rep_idem y)).1]
      exact Set.inter_subset_right
    le_inf := fun z x y hzx hzy ↦ by
      have hz := rep_mk z; have hx := rep_mk x; have hy := rep_mk y
      rw [← hz, ← hx] at hzx; rw [← hz, ← hy] at hzy
      rw [← hz, ← hx, ← hy, h_inf_mk (rep_idem x) (rep_idem y),
        GreenRPoset.le_iff_rightPrincipalIdeal_subset,
        ← (hS.rightPrincipalIdeal_inter (rep_idem x) (rep_idem y)).1]
      exact Set.subset_inter (GreenRPoset.le_iff_rightPrincipalIdeal_subset.mp hzx)
        (GreenRPoset.le_iff_rightPrincipalIdeal_subset.mp hzy) }

/-- On idempotents $e, f \in E(S)$, the binary meet in `IsLUnipotent.greenRPosetSemilatticeInf`
equals `GreenRPoset.mk (e * f)`. -/
theorem IsLUnipotent.greenRPosetSemilatticeInf_inf_mk (hS : IsLUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    @Min.min (GreenRPoset S) hS.greenRPosetSemilatticeInf.toMin
      (GreenRPoset.mk e) (GreenRPoset.mk f) = GreenRPoset.mk (e * f) := by
  let sl := hS.greenRPosetSemilatticeInf
  have h2 := (hS.rightPrincipalIdeal_inter he hf).1
  refine @le_antisymm _ GreenRPoset.instPartialOrder _ _ ?_ ?_
  · rcases GreenRPoset.mk_surjective (@Min.min _ sl.toMin (GreenRPoset.mk e) (GreenRPoset.mk f))
      with ⟨a, ha⟩
    have hle1 : GreenRPoset.mk a ≤ GreenRPoset.mk e :=
      ha.symm ▸ @inf_le_left _ sl (GreenRPoset.mk e) (GreenRPoset.mk f)
    have hle2 : GreenRPoset.mk a ≤ GreenRPoset.mk f :=
      ha.symm ▸ @inf_le_right _ sl (GreenRPoset.mk e) (GreenRPoset.mk f)
    have hsub : GreenRPoset.mk a ≤ GreenRPoset.mk (e * f) := by
      rw [GreenRPoset.le_iff_rightPrincipalIdeal_subset, ← h2]
      exact Set.subset_inter (GreenRPoset.le_iff_rightPrincipalIdeal_subset.mp hle1)
        (GreenRPoset.le_iff_rightPrincipalIdeal_subset.mp hle2)
    exact ha ▸ hsub
  · have hle1 : @LE.le _ sl.toPartialOrder.toLE (GreenRPoset.mk (e * f)) (GreenRPoset.mk e) := by
      change GreenRPoset.mk (e * f) ≤ GreenRPoset.mk e
      rw [GreenRPoset.le_iff_rightPrincipalIdeal_subset, ← h2]; exact Set.inter_subset_left
    have hle2 : @LE.le _ sl.toPartialOrder.toLE (GreenRPoset.mk (e * f)) (GreenRPoset.mk f) := by
      change GreenRPoset.mk (e * f) ≤ GreenRPoset.mk f
      rw [GreenRPoset.le_iff_rightPrincipalIdeal_subset, ← h2]; exact Set.inter_subset_right
    exact @le_inf _ sl (GreenRPoset.mk (e * f)) (GreenRPoset.mk e) (GreenRPoset.mk f) hle1 hle2

end LUnipotentStructure

section RUnipotentStructure

variable {S : Type*} [Semigroup S]

/-- The subsemigroup $E(S)$ of idempotent elements of an $\mathcal{R}$-unipotent semigroup $S$. -/
def IsRUnipotent.idempotentSubsemigroup (hS : IsRUnipotent S) : Subsemigroup S where
  carrier := {e : S | IsIdempotentElem e}
  mul_mem' he hf := hS.isIdempotentElem_mul he hf

/-- Definitional unfolding of `Semigroup.IsRUnipotent.idempotentSubsemigroup`. -/
lemma IsRUnipotent.idempotentSubsemigroup_def (hS : IsRUnipotent S) :
    (hS.idempotentSubsemigroup : Set S) = {e : S | IsIdempotentElem e} := rfl

/-- Membership characterization for `IsRUnipotent.idempotentSubsemigroup`. -/
@[simp, grind =] theorem IsRUnipotent.mem_idempotentSubsemigroup_iff (hS : IsRUnipotent S)
    {e : S} : e ∈ hS.idempotentSubsemigroup ↔ IsIdempotentElem e := Iff.rfl

/-- The idempotent subsemigroup $E(S)$ of an $\mathcal{R}$-unipotent semigroup is a left
regular band. -/
theorem IsRUnipotent.isLeftRegularBand_idempotents (hS : IsRUnipotent S) :
    IsLeftRegularBand hS.idempotentSubsemigroup :=
  ⟨fun e ↦ Subtype.ext e.property.eq, fun e f ↦ Subtype.ext
      (hS.idem_mul_idem_eq e.property f.property)⟩

/-- On idempotents of an $\mathcal{R}$-unipotent semigroup, Green's $\le_{\mathcal{R}}$ order
coincides with the natural partial order `Semigroup.RegularLE`. -/
theorem IsRUnipotent.idempotent_greenRLE_iff_regularLE (hS : IsRUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : GreenRLE e f ↔ RegularLE e f := by
  simpa only [greenLLE_op_iff_greenRLE, regularLE_op_iff] using
    (isLUnipotent_op_iff_isRUnipotent.mpr hS).idempotent_greenLLE_iff_regularLE
      (isIdempotentElem_op_iff.mpr he) (isIdempotentElem_op_iff.mpr hf)

/-- In an $\mathcal{R}$-unipotent semigroup, `RegularLE a b` holds iff $a = b e$ for some
idempotent $e \in E(S)$. -/
theorem IsRUnipotent.regularLE_iff_exists_mul_idempotent (hS : IsRUnipotent S) {a b : S} :
    RegularLE a b ↔ ∃ e : S, IsIdempotentElem e ∧ a = b * e := by
  have hop := (isLUnipotent_op_iff_isRUnipotent.mpr hS).regularLE_iff_exists_idempotent_mul
    (a := MulOpposite.op a) (b := MulOpposite.op b)
  rw [regularLE_op_iff] at hop
  refine hop.trans ⟨fun ⟨e, he, ha⟩ ↦ ⟨e.unop, ?_, ?_⟩, fun ⟨e, he, ha⟩ ↦
      ⟨MulOpposite.op e, isIdempotentElem_op_iff.mpr he, by simp only [← MulOpposite.op_mul, ha]⟩⟩
  · simpa only [IsIdempotentElem, MulOpposite.unop_mul] using congrArg MulOpposite.unop he.eq
  · simpa only [MulOpposite.unop_op, MulOpposite.unop_mul] using congrArg MulOpposite.unop ha

/-- In an $\mathcal{R}$-unipotent semigroup, distinct elements $a \ne b$ can be separated on the
right by an idempotent: $\exists e \in E(S),\, a e \ne b e$. -/
theorem IsRUnipotent.exists_mul_idempotent_ne_of_ne (hS : IsRUnipotent S) {a b : S}
    (hab : a ≠ b) : ∃ e : S, IsIdempotentElem e ∧ a * e ≠ b * e := by
  obtain ⟨e, he, hne⟩ := (isLUnipotent_op_iff_isRUnipotent.mpr hS).exists_idempotent_mul_ne_of_ne
    (MulOpposite.op_injective.ne hab)
  refine ⟨e.unop, ?_, fun h ↦ hne (MulOpposite.unop_injective
    (by simpa only [MulOpposite.unop_mul, MulOpposite.unop_op]))⟩
  simpa only [IsIdempotentElem, MulOpposite.unop_mul] using congrArg MulOpposite.unop he.eq

/-- Every $\mathcal{R}$-unipotent semigroup is right reductive. -/
theorem IsRUnipotent.isRightReductive (hS : IsRUnipotent S) : IsRightReductive S :=
  isLeftReductive_op_iff_isRightReductive.mp
    (isLUnipotent_op_iff_isRUnipotent.mpr hS).isLeftReductive

/-- Meet-semilattice structure on `Semigroup.GreenLPoset S` for an $\mathcal{R}$-unipotent
semigroup $S$, with meet $L_e \sqcap L_f = L_{e f}$ for idempotents $e, f \in E(S)$. -/
@[instance_reducible]
noncomputable def IsRUnipotent.greenLPosetSemilatticeInf (hS : IsRUnipotent S) :
    SemilatticeInf (GreenLPoset S) :=
  let rep : GreenLPoset S → S :=
    fun x ↦ Classical.choose (GreenLPoset.exists_isIdempotentElem_mk hS.isRegular x)
  have rep_idem : ∀ x : GreenLPoset S, IsIdempotentElem (rep x) :=
    fun x ↦ (Classical.choose_spec (GreenLPoset.exists_isIdempotentElem_mk hS.isRegular x)).1
  have rep_mk : ∀ x : GreenLPoset S, GreenLPoset.mk (rep x) = x :=
    fun x ↦ (Classical.choose_spec (GreenLPoset.exists_isIdempotentElem_mk hS.isRegular x)).2.symm
  have h_inf_mk : ∀ {e f : S}, IsIdempotentElem e → IsIdempotentElem f →
      GreenLPoset.mk (rep (GreenLPoset.mk e) * rep (GreenLPoset.mk f)) = GreenLPoset.mk (e * f) :=
    fun {e f} he hf ↦ GreenLPoset.mk_eq_mk_iff.mpr <| greenL_iff_leftPrincipalIdeal_eq.mpr <| by
      rw [← (hS.leftPrincipalIdeal_inter (rep_idem _) (rep_idem _)).1,
        ← (hS.leftPrincipalIdeal_inter he hf).1,
        greenL_iff_leftPrincipalIdeal_eq.mp (GreenLPoset.mk_eq_mk_iff.mp (rep_mk _)),
        greenL_iff_leftPrincipalIdeal_eq.mp (GreenLPoset.mk_eq_mk_iff.mp (rep_mk _))]
  { inf := fun x y ↦ GreenLPoset.mk (rep x * rep y)
    inf_le_left := fun x y ↦ by
      have hx := rep_mk x; have hy := rep_mk y
      conv_lhs => rw [← hx, ← hy]
      conv_rhs => rw [← hx]
      rw [h_inf_mk (rep_idem x) (rep_idem y), GreenLPoset.le_iff_leftPrincipalIdeal_subset,
        ← (hS.leftPrincipalIdeal_inter (rep_idem x) (rep_idem y)).1]
      exact Set.inter_subset_left
    inf_le_right := fun x y ↦ by
      have hx := rep_mk x; have hy := rep_mk y
      conv_lhs => rw [← hx, ← hy]
      conv_rhs => rw [← hy]
      rw [h_inf_mk (rep_idem x) (rep_idem y), GreenLPoset.le_iff_leftPrincipalIdeal_subset,
        ← (hS.leftPrincipalIdeal_inter (rep_idem x) (rep_idem y)).1]
      exact Set.inter_subset_right
    le_inf := fun z x y hzx hzy ↦ by
      have hz := rep_mk z; have hx := rep_mk x; have hy := rep_mk y
      rw [← hz, ← hx] at hzx; rw [← hz, ← hy] at hzy
      rw [← hz, ← hx, ← hy, h_inf_mk (rep_idem x) (rep_idem y),
        GreenLPoset.le_iff_leftPrincipalIdeal_subset,
        ← (hS.leftPrincipalIdeal_inter (rep_idem x) (rep_idem y)).1]
      exact Set.subset_inter (GreenLPoset.le_iff_leftPrincipalIdeal_subset.mp hzx)
        (GreenLPoset.le_iff_leftPrincipalIdeal_subset.mp hzy) }

/-- On idempotents $e, f \in E(S)$, the binary meet in `IsRUnipotent.greenLPosetSemilatticeInf`
equals `GreenLPoset.mk (e * f)`. -/
theorem IsRUnipotent.greenLPosetSemilatticeInf_inf_mk (hS : IsRUnipotent S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    @Min.min (GreenLPoset S) hS.greenLPosetSemilatticeInf.toMin
      (GreenLPoset.mk e) (GreenLPoset.mk f) = GreenLPoset.mk (e * f) := by
  let sl := hS.greenLPosetSemilatticeInf
  have h2 := (hS.leftPrincipalIdeal_inter he hf).1
  refine @le_antisymm _ GreenLPoset.instPartialOrder _ _ ?_ ?_
  · rcases GreenLPoset.mk_surjective (@Min.min _ sl.toMin (GreenLPoset.mk e) (GreenLPoset.mk f))
      with ⟨a, ha⟩
    have hle1 : GreenLPoset.mk a ≤ GreenLPoset.mk e :=
      ha.symm ▸ @inf_le_left _ sl (GreenLPoset.mk e) (GreenLPoset.mk f)
    have hle2 : GreenLPoset.mk a ≤ GreenLPoset.mk f :=
      ha.symm ▸ @inf_le_right _ sl (GreenLPoset.mk e) (GreenLPoset.mk f)
    have hsub : GreenLPoset.mk a ≤ GreenLPoset.mk (e * f) := by
      rw [GreenLPoset.le_iff_leftPrincipalIdeal_subset, ← h2]
      exact Set.subset_inter (GreenLPoset.le_iff_leftPrincipalIdeal_subset.mp hle1)
        (GreenLPoset.le_iff_leftPrincipalIdeal_subset.mp hle2)
    exact ha ▸ hsub
  · have hle1 : @LE.le _ sl.toPartialOrder.toLE (GreenLPoset.mk (e * f)) (GreenLPoset.mk e) := by
      change GreenLPoset.mk (e * f) ≤ GreenLPoset.mk e
      rw [GreenLPoset.le_iff_leftPrincipalIdeal_subset, ← h2]; exact Set.inter_subset_left
    have hle2 : @LE.le _ sl.toPartialOrder.toLE (GreenLPoset.mk (e * f)) (GreenLPoset.mk f) := by
      change GreenLPoset.mk (e * f) ≤ GreenLPoset.mk f
      rw [GreenLPoset.le_iff_leftPrincipalIdeal_subset, ← h2]; exact Set.inter_subset_right
    exact @le_inf _ sl (GreenLPoset.mk (e * f)) (GreenLPoset.mk e) (GreenLPoset.mk f) hle1 hle2

end RUnipotentStructure

section InverseAndUnipotent

variable {S : Type*} [Semigroup S]

/-- Every inverse semigroup (`Semigroup.HasUniqueInverses S`) is $\mathcal{L}$-unipotent. -/
theorem HasUniqueInverses.isLUnipotent (hU : HasUniqueInverses S) : IsLUnipotent S := by
  obtain ⟨hReg, hComm⟩ := hasUniqueInverses_iff_isRegular_and_comm.mp hU
  exact ⟨hReg, fun _ _ he hf hL ↦ (hf.mul_eq_left_of_greenLLE hL.1).symm.trans
    ((hComm he hf).trans (he.mul_eq_left_of_greenLLE hL.2))⟩

/-- Every inverse semigroup (`Semigroup.HasUniqueInverses S`) is $\mathcal{R}$-unipotent. -/
theorem HasUniqueInverses.isRUnipotent (hU : HasUniqueInverses S) : IsRUnipotent S := by
  obtain ⟨hReg, hComm⟩ := hasUniqueInverses_iff_isRegular_and_comm.mp hU
  exact ⟨hReg, fun _ _ he hf hR ↦ (hf.mul_eq_right_of_greenRLE hR.1).symm.trans
    ((hComm hf he).trans (he.mul_eq_right_of_greenRLE hR.2))⟩

/-- A semigroup has unique inverses iff it is both $\mathcal{L}$-unipotent and
$\mathcal{R}$-unipotent. -/
theorem isLUnipotent_and_isRUnipotent_iff_hasUniqueInverses :
    IsLUnipotent S ∧ IsRUnipotent S ↔ HasUniqueInverses S :=
  ⟨fun ⟨hL, hR⟩ ↦ hasUniqueInverses_iff_isRegular_and_comm.mpr
    ⟨hL.isRegular, fun _ _ he hf ↦ (hR.idem_mul_idem_eq he hf).symm.trans
      (hL.idem_mul_idem_eq he hf)⟩,
   fun hU ↦ ⟨hU.isLUnipotent, hU.isRUnipotent⟩⟩

end InverseAndUnipotent

end LRUnipotent

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Every right-zero semigroup is a right regular band. -/
theorem isRightRegularBand_rightZeroSemigroup (α : Type*) :
    IsRightRegularBand (RightZeroSemigroup α) := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every right-zero semigroup is $\mathcal{L}$-unipotent. -/
theorem isLUnipotent_rightZeroSemigroup (α : Type*) :
    IsLUnipotent (RightZeroSemigroup α) :=
  ⟨fun a ↦ ⟨a, rfl⟩, fun _ _ _ _ hL ↦ by
    rcases hL.1 with ⟨u, hu⟩
    cases u with
    | one => exact (WithOne.coe_inj.mp (by simpa only [one_mul] using hu)).symm
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu.symm⟩

/-- Every right-zero semigroup is left reductive. -/
theorem isLeftReductive_rightZeroSemigroup (α : Type*) :
    IsLeftReductive (RightZeroSemigroup α) :=
  (isRightRegularBand_rightZeroSemigroup α).isLeftReductive

/-- `RightZeroSemigroup Bool` is a nontrivial right regular band, $\mathcal{L}$-unipotent, and
left reductive, while failing $\mathcal{R}$-unipotency and right reductivity. -/
theorem rightZeroSemigroup_bool_witnesses :
    Nontrivial (RightZeroSemigroup Bool) ∧ IsRightRegularBand (RightZeroSemigroup Bool) ∧
      IsLUnipotent (RightZeroSemigroup Bool) ∧ IsLeftReductive (RightZeroSemigroup Bool) ∧
      ¬ IsRUnipotent (RightZeroSemigroup Bool) ∧ ¬ IsRightReductive (RightZeroSemigroup Bool) := by
  let t : RightZeroSemigroup Bool := ⟨true⟩; let f : RightZeroSemigroup Bool := ⟨false⟩
  refine ⟨inferInstance, isRightRegularBand_rightZeroSemigroup Bool,
    isLUnipotent_rightZeroSemigroup Bool, isLeftReductive_rightZeroSemigroup Bool, fun hR ↦ ?_,
    fun hRR ↦ absurd (congrArg RightZeroSemigroup.val (hRR fun _ ↦ rfl : t = f)) (by decide)⟩
  exact absurd (congrArg RightZeroSemigroup.val
    (hR.2 (rfl : t * t = t) (rfl : f * f = f) ⟨⟨t, rfl⟩, ⟨f, rfl⟩⟩)) (by decide)

/-- Every left-zero semigroup is a left regular band. -/
theorem isLeftRegularBand_leftZeroSemigroup (α : Type*) :
    IsLeftRegularBand (LeftZeroSemigroup α) := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `LeftZeroSemigroup Bool` is a nontrivial left regular band and right reductive, while failing
left reductivity and $\mathcal{L}$-unipotency. -/
theorem leftZeroSemigroup_bool_witnesses :
    Nontrivial (LeftZeroSemigroup Bool) ∧ IsLeftRegularBand (LeftZeroSemigroup Bool) ∧
      IsRightReductive (LeftZeroSemigroup Bool) ∧ ¬ IsLeftReductive (LeftZeroSemigroup Bool) ∧
      ¬ IsLUnipotent (LeftZeroSemigroup Bool) := by
  let t : LeftZeroSemigroup Bool := ⟨true⟩; let f : LeftZeroSemigroup Bool := ⟨false⟩
  refine ⟨inferInstance, isLeftRegularBand_leftZeroSemigroup Bool,
    (isLeftRegularBand_leftZeroSemigroup Bool).isRightReductive,
    fun hLR ↦ absurd (congrArg LeftZeroSemigroup.val (hLR fun _ ↦ rfl : t = f)) (by decide),
    fun hL ↦ absurd (congrArg LeftZeroSemigroup.val
      (hL.2 (rfl : t * t = t) (rfl : f * f = f) ⟨⟨t, rfl⟩, ⟨f, rfl⟩⟩)) (by decide)⟩

private def mulFin3 : Fin 3 → Fin 3 → Fin 3 := fun x y ↦ if x = 0 ∨ y = 0 then 0 else x

private lemma mulFin3_assoc (a b c : Fin 3) :
    mulFin3 (mulFin3 a b) c = mulFin3 a (mulFin3 b c) := by revert a b c; decide

private lemma mulFin3_reg (a : Fin 3) : mulFin3 (mulFin3 a a) a = a := by revert a; decide

private lemma mulFin3_eq_zero_or_eq (x y s : Fin 3) (h : mulFin3 y s = x) :
    x = 0 ∨ x = y := by revert x y s h; decide

private lemma mulFin3_zero (y : Fin 3) : mulFin3 y 0 = 0 := by revert y; decide

private lemma mulFin3_greenR_eq (x y : Fin 3)
    (h1 : x = 0 ∨ x = y) (h2 : y = 0 ∨ y = x) : x = y := by revert x y h1 h2; decide

/-- A 3-element regular semigroup on `Fin 3` (a 2-element left-zero semigroup with an adjoined
absorbing zero) whose `GreenRPoset` is a `SemilatticeInf`, yet it is not $\mathcal{L}$-unipotent. -/
theorem exists_fin3_regular_greenRPoset_semilatticeInf_not_isLUnipotent :
    ∃ (_ : Semigroup (Fin 3)),
      Nontrivial (Fin 3) ∧ IsRegular (Fin 3) ∧
        Nonempty (SemilatticeInf (GreenRPoset (Fin 3))) ∧ ¬ IsLUnipotent (Fin 3) := by
  let inst : Semigroup (Fin 3) := { mul := mulFin3, mul_assoc := mulFin3_assoc }
  have hReg : @IsRegular (Fin 3) inst := fun a ↦ ⟨a, mulFin3_reg a⟩
  have hRLE_iff : ∀ x y : Fin 3, @GreenRLE (Fin 3) inst x y ↔ x = 0 ∨ x = y := fun x y ↦ by
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
    · cases u with
      | one =>
        change (y : WithOne (Fin 3)) = (x : WithOne (Fin 3)) at hu
        exact Or.inr (WithOne.coe_inj.mp hu).symm
      | coe s =>
        rw [← @WithOne.coe_mul (Fin 3) inst.toMul, WithOne.coe_inj] at hu
        exact mulFin3_eq_zero_or_eq x y s hu
    · rintro (rfl | rfl)
      · exact ⟨((0 : Fin 3) : WithOne (Fin 3)),
          (@WithOne.coe_mul (Fin 3) inst.toMul y 0).symm.trans (congrArg _ (mulFin3_zero y))⟩
      · exact @GreenRLE.refl (Fin 3) inst _
  have hR_iff : ∀ x y : Fin 3, @GreenR (Fin 3) inst x y ↔ x = y := fun x y ↦
    ⟨fun ⟨h1, h2⟩ ↦ mulFin3_greenR_eq x y ((hRLE_iff x y).mp h1) ((hRLE_iff y x).mp h2),
     fun h ↦ h ▸ @GreenR.refl (Fin 3) inst x⟩
  have hle_mk : ∀ x y : Fin 3, @LE.le (@GreenRPoset (Fin 3) inst)
      (@GreenRPoset.instPartialOrder (Fin 3) inst).toLE
      (@GreenRPoset.mk (Fin 3) inst x) (@GreenRPoset.mk (Fin 3) inst y) ↔ x = 0 ∨ x = y :=
    fun x y ↦ (@GreenRPoset.le_iff (Fin 3) inst x y).trans (hRLE_iff x y)
  let sl : @SemilatticeInf (@GreenRPoset (Fin 3) inst) :=
    { toPartialOrder := @GreenRPoset.instPartialOrder (Fin 3) inst
      inf := Quotient.lift₂
          (fun x y : Fin 3 ↦ @GreenRPoset.mk (Fin 3) inst (if x = y then x else 0))
        fun x₁ x₂ y₁ y₂ (hx : @GreenR (Fin 3) inst x₁ y₁) (hy : @GreenR (Fin 3) inst x₂ y₂) ↦ by
          rw [(hR_iff x₁ y₁).mp hx, (hR_iff x₂ y₂).mp hy]
      inf_le_left := fun p q ↦ by
        induction p using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ x =>
        induction q using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ y =>
        refine (hle_mk (if x = y then x else 0) x).mpr ?_
        split_ifs with h <;> [exact Or.inr rfl; exact Or.inl rfl]
      inf_le_right := fun p q ↦ by
        induction p using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ x =>
        induction q using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ y =>
        refine (hle_mk (if x = y then x else 0) y).mpr ?_
        split_ifs with h <;> [exact Or.inr h; exact Or.inl rfl]
      le_inf := fun r p q hrp hrq ↦ by
        induction r using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ z =>
        induction p using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ x =>
        induction q using (@GreenRPoset.inductionOn (Fin 3) inst) with | _ y =>
        rw [hle_mk] at hrp hrq; refine (hle_mk z (if x = y then x else 0)).mpr ?_
        split_ifs with h
        · exact h ▸ hrp
        · exact hrp.elim Or.inl fun hzx ↦ hrq.elim Or.inl fun hzy ↦ False.elim (h (hzx ▸ hzy)) }
  refine ⟨inst, inferInstance, hReg, ⟨sl⟩, fun hL ↦ ?_⟩
  have h1 : @IsIdempotentElem (Fin 3) inst.toMul 1 := by change mulFin3 1 1 = 1; decide
  have h2 : @IsIdempotentElem (Fin 3) inst.toMul 2 := by change mulFin3 2 2 = 2; decide
  have hL12 : @GreenL (Fin 3) inst 1 2 :=
    ⟨⟨((1 : Fin 3) : WithOne (Fin 3)), by
        rw [← @WithOne.coe_mul (Fin 3) inst.toMul, WithOne.coe_inj]; decide⟩,
     ⟨((2 : Fin 3) : WithOne (Fin 3)), by
        rw [← @WithOne.coe_mul (Fin 3) inst.toMul, WithOne.coe_inj]; decide⟩⟩
  have h12 : (1 : Fin 3) = 2 := hL.2 h1 h2 hL12; revert h12; decide

end NontrivialWitnesses

end Semigroup
