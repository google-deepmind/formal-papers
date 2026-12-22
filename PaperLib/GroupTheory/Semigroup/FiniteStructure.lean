module

public import PaperLib.GroupTheory.Semigroup.Regular
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Green's $\mathcal{J}$-Poset, Regularity of $\mathcal{J}$-Classes, and Finite Structure

Reusable structure theory for finite and stable semigroups: the $\mathcal{J}$-class poset
`Semigroup.GreenJPoset`, invariance of von Neumann regularity across Green's relations and within
stable $\mathcal{J}$-classes `(J1)`–`(J3)`, the Miller–Clifford product regularity theorem and
strict $\mathcal{J}$-descent for non-regular classes `(J5)`, the unique minimal two-sided ideal
`Semigroup.kernelIdeal` of a finite nonempty semigroup `(J4)`, completely regular subsemigroups of
periodic/finite unions of groups, and concrete `[Nontrivial]` witnesses.

## Main declarations

- `Semigroup.GreenJPoset`, `Semigroup.GreenJPoset.mk`, `Semigroup.GreenJPoset.lift`,
  `Semigroup.GreenJPoset.instPartialOrder`, `Semigroup.GreenJPoset.instFinite`,
  `Semigroup.GreenJPoset.instNonempty`, `MulEquiv.greenJPosetOrderIso`,
  `Semigroup.GreenJPoset.mulOppositeOrderIso`: poset $S / \mathcal{J}$ and its functoriality.
- `IsVonNeumannRegularElem.of_greenL`, `IsVonNeumannRegularElem.of_greenR`,
  `IsVonNeumannRegularElem.of_greenD`, `Semigroup.greenD_isVonNeumannRegularElem_iff`,
  `Semigroup.IsStable.isVonNeumannRegularElem_iff_of_greenJ`,
  `Semigroup.isVonNeumannRegularElem_iff_of_greenJ_of_finite`,
  `Semigroup.exists_isIdempotentElem_mem_greenJClass_of_isVonNeumannRegularElem`,
  `Semigroup.exists_mul_mul_eq_mem_greenDClass`,
  `Semigroup.IsStable.exists_mul_mul_eq_mem_greenJClass`,
  `Semigroup.exists_mul_mul_eq_mem_greenJClass`: regularity invariance and `(J1)`–`(J3)`.
- `Semigroup.exists_isIdempotentElem_greenL_greenR_of_greenRLE_greenLLE`,
  `Semigroup.IsStable.isVonNeumannRegularElem_of_greenJ_mul`,
  `Semigroup.isVonNeumannRegularElem_of_greenJ_mul_of_finite`,
  `Semigroup.IsStable.greenJPoset_mul_lt_of_not_isVonNeumannRegularElem`,
  `Semigroup.greenJPoset_mul_lt_of_not_isVonNeumannRegularElem`: Miller–Clifford product regularity
  and strict $\mathcal{J}$-descent `(J5)`.
- `Semigroup.exists_least_greenJPoset_of_finite`, `Semigroup.kernelIdeal`,
  `Semigroup.isTwoSidedIdeal_kernelIdeal`, `Semigroup.kernelIdeal_nonempty`,
  `Semigroup.kernelIdeal_subset_of_isTwoSidedIdeal`, `Semigroup.kernelIdeal_eq_greenJClass`,
  `Semigroup.eq_kernelIdeal_of_minimal_isTwoSidedIdeal`,
  `Semigroup.existsUnique_minimal_isTwoSidedIdeal`,
  `Semigroup.IsStable.memSubgroup_of_mem_kernelIdeal`, `Semigroup.memSubgroup_of_mem_kernelIdeal`,
  `Semigroup.isVonNeumannRegularElem_of_mem_kernelIdeal`: minimal ideal `(J4)`.
- `Semigroup.MemSubgroup.isVonNeumannRegularElem`, `Semigroup.IsUnionOfGroups.isRegular`,
  `Semigroup.IsUnionOfGroups.subsemigroup_of_isPeriodic`,
  `Semigroup.IsUnionOfGroups.isRegularSubsemigroup_of_finite`,
  `Semigroup.isRegular_closure_singleton_iff_memSubgroup_of_isPeriodic`,
  `Semigroup.isUnionOfGroups_iff_forall_isRegularSubsemigroup_of_finite`: completely regular
  subsemigroup theory.
- `Semigroup.not_isRegular_finMonogenic_two_one`, `Semigroup.kernelIdeal_finMonogenic_two_one`,
  `Semigroup.greenJClass_gen_finMonogenic_two_one`,
  `Semigroup.isUnionOfGroups_multiplicative_zmod_two`,
  `Semigroup.exists_nontrivial_finite_nonregular_and_completelyRegular_witnesses`,
  `Semigroup.exists_nontrivial_sharpness_unionOfGroups_not_isRegularSubsemigroup`: `[Nontrivial]`
  witnesses and sharpness counterexample.

## References

* Ashley Clayton, Catherine Reilly, Nik Ruškuc, *A characterisation of semigroups with only
  countably many subdirect products with $\mathbb{Z}$*, arXiv:2404.18122 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Green's $\mathcal{J}$-Poset `GreenJPoset` -/

section GreenJPosetSection

/-- The poset $S / \mathcal{J}$ of Green's $\mathcal{J}$-classes of a semigroup $S$, ordered by
$J_a \le J_b \iff a \le_{\mathcal{J}} b$. -/
def GreenJPoset (S : Type*) [Semigroup S] : Type _ := Quotient (greenJSetoid S)

namespace GreenJPoset

/-- Definitional unfolding of `Semigroup.GreenJPoset`. -/
lemma def_eq (S : Type*) [Semigroup S] : GreenJPoset S = Quotient (greenJSetoid S) := rfl

variable {S : Type*} [Semigroup S]

/-- Canonical quotient map $a \mapsto J_a$ into `Semigroup.GreenJPoset S`. -/
def mk (a : S) : GreenJPoset S := Quotient.mk (greenJSetoid S) a

/-- Definitional unfolding of `Semigroup.GreenJPoset.mk`. -/
lemma mk_def (a : S) : mk a = Quotient.mk (greenJSetoid S) a := rfl

/-- Universal property (lift) of `Semigroup.GreenJPoset S`. -/
def lift {α : Type*} (f : S → α) (hf : ∀ a b : S, GreenJ a b → f a = f b) :
    GreenJPoset S → α :=
  Quotient.lift f hf

/-- Simplification of `Semigroup.GreenJPoset.lift` on `GreenJPoset.mk`. -/
@[simp, grind =] theorem lift_mk {α : Type*} (f : S → α)
    (hf : ∀ a b : S, GreenJ a b → f a = f b) (a : S) : lift f hf (mk a) = f a := rfl

/-- Induction principle on `Semigroup.GreenJPoset S` via `GreenJPoset.mk`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : GreenJPoset S → Prop} (x : GreenJPoset S)
    (h : ∀ a : S, C (mk a)) : C x := Quotient.ind h x

/-- `Semigroup.GreenJPoset.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (S := S)) := Quotient.mk_surjective

/-- Equality of $\mathcal{J}$-classes in `GreenJPoset S`. -/
@[simp, grind =] theorem mk_eq_mk_iff {a b : S} : mk a = mk b ↔ GreenJ a b := Quotient.eq

/-- Partial order $J_a \le J_b \iff a \le_{\mathcal{J}} b$ on `Semigroup.GreenJPoset S`. -/
instance instPartialOrder : PartialOrder (GreenJPoset S) where
  le := Quotient.lift₂ GreenJLE fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ (ha : GreenJ _ _).2.trans (h.trans (hb : GreenJ _ _).1),
     fun h ↦ (ha : GreenJ _ _).1.trans (h.trans (hb : GreenJ _ _).2)⟩
  le_refl x := x.inductionOn fun a ↦ GreenJLE.refl a
  le_trans x y z := x.inductionOn fun a ↦ y.inductionOn fun b ↦ z.inductionOn fun c hab hbc ↦
    GreenJLE.trans hab hbc
  le_antisymm x y := x.inductionOn fun a ↦ y.inductionOn fun b hab hba ↦
    Quotient.sound ⟨hab, hba⟩

/-- Simp characterization of the order on `Semigroup.GreenJPoset S`. -/
@[simp, grind =] theorem le_iff {a b : S} : mk a ≤ mk b ↔ GreenJLE a b := Iff.rfl

/-- Strict order characterization on `Semigroup.GreenJPoset S`. -/
theorem lt_iff {a b : S} : mk a < mk b ↔ GreenJLE a b ∧ ¬ GreenJLE b a := lt_iff_le_not_ge

/-- Order characterization on `GreenJPoset S` via principal two-sided ideal inclusion. -/
theorem le_iff_twoSidedPrincipalIdeal_subset {a b : S} :
    mk a ≤ mk b ↔ twoSidedPrincipalIdeal a ⊆ twoSidedPrincipalIdeal b :=
  greenJLE_iff_twoSidedPrincipalIdeal_subset

/-- Left multiplication decreases in `GreenJPoset S`. -/
theorem mk_mul_left_le (x a : S) : mk (x * a) ≤ mk a := greenJLE_mul_left x a

/-- Right multiplication decreases in `GreenJPoset S`. -/
theorem mk_mul_right_le (a x : S) : mk (a * x) ≤ mk a := greenJLE_mul_right a x

/-- Membership in `greenJClass a` is equivalent to equality in `GreenJPoset S`. -/
theorem mem_greenJClass_iff_mk_eq {a x : S} : x ∈ greenJClass a ↔ mk x = mk a :=
  mk_eq_mk_iff.symm

/-- Finiteness of `Semigroup.GreenJPoset S` for any finite semigroup $S$. -/
instance instFinite [Finite S] : Finite (GreenJPoset S) :=
  Finite.of_surjective mk mk_surjective

/-- Nonemptiness of `Semigroup.GreenJPoset S` for any nonempty semigroup $S$. -/
instance instNonempty [Nonempty S] : Nonempty (GreenJPoset S) :=
  Nonempty.map mk ‹Nonempty S›

end GreenJPoset

/-- Passing to `MulOpposite` induces an order isomorphism `GreenJPoset Sᵐᵒᵖ ≃o GreenJPoset S`. -/
def GreenJPoset.mulOppositeOrderIso (S : Type*) [Semigroup S] :
    GreenJPoset Sᵐᵒᵖ ≃o GreenJPoset S where
  toFun := GreenJPoset.lift (fun a ↦ GreenJPoset.mk a.unop) fun _ _ hab ↦
    GreenJPoset.mk_eq_mk_iff.mpr
      (greenJ_op_iff.mp (by simpa only [MulOpposite.op_unop] using hab))
  invFun := GreenJPoset.lift (fun a ↦ GreenJPoset.mk (MulOpposite.op a)) fun _ _ hab ↦
    GreenJPoset.mk_eq_mk_iff.mpr (greenJ_op_iff.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by
    simp only [GreenJPoset.lift_mk, MulOpposite.op_unop]
  right_inv x := x.inductionOn fun a ↦ by
    simp only [GreenJPoset.lift_mk, MulOpposite.unop_op]
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenJPoset.lift_mk, GreenJPoset.le_iff]
    simpa only [MulOpposite.op_unop] using (greenJLE_op_iff (a := a.unop) (b := b.unop)).symm

/-- Evaluation of `Semigroup.GreenJPoset.mulOppositeOrderIso` on `GreenJPoset.mk`. -/
@[simp, grind =] theorem GreenJPoset.mulOppositeOrderIso_apply {S : Type*} [Semigroup S]
    (a : Sᵐᵒᵖ) :
    GreenJPoset.mulOppositeOrderIso S (GreenJPoset.mk a) = GreenJPoset.mk a.unop := rfl

/-- Evaluation of `(Semigroup.GreenJPoset.mulOppositeOrderIso S).symm` on `GreenJPoset.mk`. -/
@[simp, grind =] theorem GreenJPoset.mulOppositeOrderIso_symm_apply {S : Type*} [Semigroup S]
    (a : S) :
    (GreenJPoset.mulOppositeOrderIso S).symm (GreenJPoset.mk a) =
      GreenJPoset.mk (MulOpposite.op a) := by
  rw [OrderIso.symm_apply_eq]; rfl

end GreenJPosetSection

end Semigroup

namespace MulEquiv

section GreenJPosetEquiv

open Semigroup

/-- Multiplicative equivalences induce order isomorphisms on `Semigroup.GreenJPoset`. -/
def greenJPosetOrderIso {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    GreenJPoset S ≃o GreenJPoset T where
  toFun := GreenJPoset.lift (fun a ↦ GreenJPoset.mk (e a)) fun _ _ hab ↦
    GreenJPoset.mk_eq_mk_iff.mpr (e.greenJ_iff.mpr hab)
  invFun := GreenJPoset.lift (fun b ↦ GreenJPoset.mk (e.symm b)) fun _ _ hab ↦
    GreenJPoset.mk_eq_mk_iff.mpr (e.symm.greenJ_iff.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by simp
  right_inv y := y.inductionOn fun b ↦ by simp
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenJPoset.lift_mk, GreenJPoset.le_iff, e.greenJLE_iff]

/-- Evaluation of `MulEquiv.greenJPosetOrderIso` on `GreenJPoset.mk`. -/
@[simp, grind =] theorem greenJPosetOrderIso_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : S) : e.greenJPosetOrderIso (GreenJPoset.mk a) = GreenJPoset.mk (e a) := rfl

/-- Evaluation of `MulEquiv.greenJPosetOrderIso.symm` on `GreenJPoset.mk`. -/
@[simp, grind =] theorem greenJPosetOrderIso_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (b : T) :
    e.greenJPosetOrderIso.symm (GreenJPoset.mk b) = GreenJPoset.mk (e.symm b) := by
  rw [OrderIso.symm_apply_eq, greenJPosetOrderIso_apply, e.apply_symm_apply]

end GreenJPosetEquiv

end MulEquiv

/-! ### 2. Regularity Invariance and Structure of Regular $\mathcal{D}$/$\mathcal{J}$-Classes -/

namespace IsVonNeumannRegularElem

section GreenInvariance

open Semigroup

variable {S : Type*} [Semigroup S]

/-- Von Neumann regularity is invariant along Green's $\mathcal{L}$-relation. -/
theorem of_greenL {a b : S} (ha : IsVonNeumannRegularElem a) (h : GreenL a b) :
    IsVonNeumannRegularElem b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨u, hu⟩ := h.1
  obtain ⟨v, hv⟩ := h.2
  refine ⟨mulWithOneRight x u, isInnerInverse_iff.mpr (WithOne.coe_inj.mp ?_)⟩
  calc ((b * mulWithOneRight x u * b : S) : WithOne S)
      = (b : WithOne S) * ((x : WithOne S) * u) * (b : WithOne S) := by
          rw [WithOne.coe_mul, WithOne.coe_mul, coe_mulWithOneRight]
    _ = (v * (a : WithOne S)) * (x : WithOne S) * (u * (b : WithOne S)) := by
          rw [hv]; simp only [mul_assoc]
    _ = v * ((a * x * a : S) : WithOne S) := by
          rw [hu, WithOne.coe_mul, WithOne.coe_mul]; simp only [mul_assoc]
    _ = (b : WithOne S) := by rw [hx.eq, hv]

/-- Von Neumann regularity is invariant along Green's $\mathcal{R}$-relation. -/
theorem of_greenR {a b : S} (ha : IsVonNeumannRegularElem a) (h : GreenR a b) :
    IsVonNeumannRegularElem b := by
  rw [← isVonNeumannRegularElem_op_iff]
  exact (isVonNeumannRegularElem_op_iff.mpr ha).of_greenL (greenL_op_iff_greenR.mpr h)

/-- Von Neumann regularity is invariant along Green's $\mathcal{D}$-relation. -/
theorem of_greenD {a b : S} (ha : IsVonNeumannRegularElem a) (h : GreenD a b) :
    IsVonNeumannRegularElem b :=
  let ⟨_, hac, hcb⟩ := h; (ha.of_greenL hac).of_greenR hcb

/-- Any von Neumann regular element is $\mathcal{R}$-related to an idempotent element. -/
theorem exists_isIdempotentElem_greenR {a : S} (ha : IsVonNeumannRegularElem a) :
    ∃ e : S, IsIdempotentElem e ∧ GreenR e a := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨a * x, hx.isIdempotentElem_mul_right,
    ⟨⟨x, (WithOne.coe_mul a x).symm⟩, ⟨a, by rw [← WithOne.coe_mul, hx.eq]⟩⟩⟩

/-- Any von Neumann regular element is $\mathcal{L}$-related to an idempotent element. -/
theorem exists_isIdempotentElem_greenL {a : S} (ha : IsVonNeumannRegularElem a) :
    ∃ e : S, IsIdempotentElem e ∧ GreenL e a := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨x * a, hx.isIdempotentElem_mul_left,
    ⟨⟨x, (WithOne.coe_mul x a).symm⟩, ⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.eq]⟩⟩⟩

/-- Any von Neumann regular element is $\mathcal{D}$-related to an idempotent element. -/
theorem exists_isIdempotentElem_greenD {a : S} (ha : IsVonNeumannRegularElem a) :
    ∃ e : S, IsIdempotentElem e ∧ GreenD e a :=
  let ⟨e, he, hRea⟩ := ha.exists_isIdempotentElem_greenR; ⟨e, he, hRea.greenD⟩

/-- Any von Neumann regular element is $\mathcal{J}$-related to an idempotent element. -/
theorem exists_isIdempotentElem_greenJ {a : S} (ha : IsVonNeumannRegularElem a) :
    ∃ e : S, IsIdempotentElem e ∧ GreenJ e a :=
  let ⟨e, he, hDea⟩ := ha.exists_isIdempotentElem_greenD; ⟨e, he, hDea.greenJ⟩

end GreenInvariance

end IsVonNeumannRegularElem

namespace Semigroup

section RegularClasses

variable {S : Type*} [Semigroup S]

/-- Elements in the same $\mathcal{L}$-class are simultaneously regular or non-regular. -/
theorem greenL_isVonNeumannRegularElem_iff {a b : S} (h : GreenL a b) :
    IsVonNeumannRegularElem a ↔ IsVonNeumannRegularElem b :=
  ⟨fun ha ↦ ha.of_greenL h, fun hb ↦ hb.of_greenL h.symm⟩

/-- Elements in the same $\mathcal{R}$-class are simultaneously regular or non-regular. -/
theorem greenR_isVonNeumannRegularElem_iff {a b : S} (h : GreenR a b) :
    IsVonNeumannRegularElem a ↔ IsVonNeumannRegularElem b :=
  ⟨fun ha ↦ ha.of_greenR h, fun hb ↦ hb.of_greenR h.symm⟩

/-- Elements in the same $\mathcal{D}$-class are simultaneously regular or non-regular. -/
theorem greenD_isVonNeumannRegularElem_iff {a b : S} (h : GreenD a b) :
    IsVonNeumannRegularElem a ↔ IsVonNeumannRegularElem b :=
  ⟨fun ha ↦ ha.of_greenD h, fun hb ↦ hb.of_greenD h.symm⟩

/-- **(J1) in stable semigroups**: elements in the same $\mathcal{J}$-class are simultaneously
von Neumann regular or non-regular. -/
theorem IsStable.isVonNeumannRegularElem_iff_of_greenJ (hSt : IsStable S) {a b : S}
    (h : GreenJ a b) : IsVonNeumannRegularElem a ↔ IsVonNeumannRegularElem b :=
  greenD_isVonNeumannRegularElem_iff (hSt.greenD_iff_greenJ.mpr h)

/-- **(J1) in finite semigroups**: elements in the same $\mathcal{J}$-class are simultaneously
von Neumann regular or non-regular. -/
theorem isVonNeumannRegularElem_iff_of_greenJ_of_finite [Finite S] {a b : S} (h : GreenJ a b) :
    IsVonNeumannRegularElem a ↔ IsVonNeumannRegularElem b :=
  isStable_of_finite.isVonNeumannRegularElem_iff_of_greenJ h

/-- **(J2)**: the $\mathcal{J}$-class of any von Neumann regular element contains an idempotent. -/
theorem exists_isIdempotentElem_mem_greenJClass_of_isVonNeumannRegularElem {a : S}
    (ha : IsVonNeumannRegularElem a) : ∃ e ∈ greenJClass a, IsIdempotentElem e :=
  let ⟨e, he, hJea⟩ := ha.exists_isIdempotentElem_greenJ
  ⟨e, mem_greenJClass_iff.mpr hJea, he⟩

/-- In any semigroup $S$, if $x \mathrel{\mathcal{D}} y$ and $x$ is von Neumann regular, then
$y = u_1 x u_2$ for some $u_1, u_2 \in D_x$. -/
theorem exists_mul_mul_eq_mem_greenDClass {x y : S} (hD : GreenD x y)
    (hx : IsVonNeumannRegularElem x) :
    ∃ u₁ ∈ greenDClass x, ∃ u₂ ∈ greenDClass x, u₁ * x * u₂ = y := by
  obtain ⟨c, hxc, hcy⟩ := hD
  have hc_reg : IsVonNeumannRegularElem c := hx.of_greenL hxc
  obtain ⟨x', hx'⟩ := hx
  obtain ⟨c', hc'⟩ := hc_reg
  obtain ⟨w, hw⟩ := hcy.2
  have hL_xx : GreenL x (x' * x) :=
    ⟨⟨x, by rw [← WithOne.coe_mul, ← mul_assoc, hx'.eq]⟩, ⟨x', (WithOne.coe_mul x' x).symm⟩⟩
  have hR_xx : GreenR (x * x') x :=
    ⟨⟨x', (WithOne.coe_mul x x').symm⟩, ⟨x, by rw [← WithOne.coe_mul, hx'.eq]⟩⟩
  have hL_cc : GreenL (c' * c) c :=
    ⟨⟨c', (WithOne.coe_mul c' c).symm⟩, ⟨c, by rw [← WithOne.coe_mul, ← mul_assoc, hc'.eq]⟩⟩
  have hu₁_mem : c * x' ∈ greenDClass x :=
    mem_greenDClass_iff.mpr ⟨x * x', hxc.symm.mul_right x', hR_xx⟩
  have hu₂_mem : c' * y ∈ greenDClass x := by
    rw [mem_greenDClass_iff]
    exact ((hcy.symm.mul_left c').greenD.trans hL_cc.greenD).trans hxc.symm.greenD
  have hcxx : c * x' * x = c := by
    rw [mul_assoc]
    exact hx'.isIdempotentElem_mul_left.mul_eq_left_of_greenLLE (hxc.symm.1.trans hL_xx.1)
  have hprod : (c * x' * x) * (c' * y) = y := WithOne.coe_inj.mp (by
    rw [hcxx, WithOne.coe_mul, WithOne.coe_mul, ← hw, ← mul_assoc, ← mul_assoc,
      ← WithOne.coe_mul c c', ← WithOne.coe_mul (c * c') c, hc'.eq, hw])
  exact ⟨c * x', hu₁_mem, c' * y, hu₂_mem, hprod⟩

/-- **(J3) in stable semigroups**: if $x \mathrel{\mathcal{J}} y$ and $x$ is von Neumann regular,
then $y = u_1 x u_2$ for some $u_1, u_2 \in J_x$. -/
theorem IsStable.exists_mul_mul_eq_mem_greenJClass (hSt : IsStable S) {x y : S} (hJ : GreenJ x y)
    (hx : IsVonNeumannRegularElem x) :
    ∃ u₁ ∈ greenJClass x, ∃ u₂ ∈ greenJClass x, u₁ * x * u₂ = y := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hprod⟩ :=
    exists_mul_mul_eq_mem_greenDClass (hSt.greenD_iff_greenJ.mpr hJ) hx
  exact ⟨u₁, mem_greenJClass_iff.mpr (mem_greenDClass_iff.mp hu₁).greenJ,
    u₂, mem_greenJClass_iff.mpr (mem_greenDClass_iff.mp hu₂).greenJ, hprod⟩

/-- **(J3) in finite semigroups**: if $x \mathrel{\mathcal{J}} y$ and $x$ is von Neumann regular,
then $y = u_1 x u_2$ for some $u_1, u_2 \in J_x$. -/
theorem exists_mul_mul_eq_mem_greenJClass [Finite S] {x y : S} (hJ : GreenJ x y)
    (hx : IsVonNeumannRegularElem x) :
    ∃ u₁ ∈ greenJClass x, ∃ u₂ ∈ greenJClass x, u₁ * x * u₂ = y :=
  isStable_of_finite.exists_mul_mul_eq_mem_greenJClass hJ hx

end RegularClasses

/-! ### 3. Miller–Clifford Product Regularity and Non-Regular $\mathcal{J}$-Classes -/

section MillerClifford

variable {S : Type*} [Semigroup S]

/-- **Miller–Clifford product theorem**: in any semigroup $S$, if $x \le_{\mathcal{R}} x y$ and
$y \le_{\mathcal{L}} x y$, then $R_y \cap L_x$ contains an idempotent $e$ with $x e = x$ and
$e y = y$. -/
theorem exists_isIdempotentElem_greenL_greenR_of_greenRLE_greenLLE {x y : S}
    (hR : GreenRLE x (x * y)) (hL : GreenLLE y (x * y)) :
    ∃ e : S, IsIdempotentElem e ∧ GreenL x e ∧ GreenR e y := by
  obtain ⟨u, hu⟩ := hR
  obtain ⟨v, hv⟩ := hL
  let e : S := mulWithOneRight y u
  have he_coe : (e : WithOne S) = (y : WithOne S) * u := coe_mulWithOneRight y u
  have hey : e * y = y := WithOne.coe_inj.mp (by
    calc ((e * y : S) : WithOne S) = ((y : WithOne S) * u) * (y : WithOne S) := by
          rw [WithOne.coe_mul, he_coe]
      _ = (v * ((x * y : S) : WithOne S)) * u * (y : WithOne S) := by rw [hv]
      _ = v * ((((x * y : S) : WithOne S) * u) * (y : WithOne S)) := by simp only [mul_assoc]
      _ = v * ((x * y : S) : WithOne S) := by rw [hu, WithOne.coe_mul x y]
      _ = (y : WithOne S) := hv)
  have hxe : x * e = x := WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, he_coe, ← mul_assoc, ← WithOne.coe_mul x y, hu])
  have he_idem : IsIdempotentElem e := WithOne.coe_inj.mp (by
    calc ((e * e : S) : WithOne S) = (e : WithOne S) * ((y : WithOne S) * u) := by
          rw [WithOne.coe_mul, he_coe]
      _ = ((e * y : S) : WithOne S) * u := by rw [← mul_assoc, WithOne.coe_mul]
      _ = (e : WithOne S) := by rw [hey, he_coe])
  have hRex : GreenL x e :=
    ⟨⟨x, by rw [← WithOne.coe_mul, hxe]⟩,
     ⟨v, by rw [he_coe, ← hu, ← mul_assoc, hv]⟩⟩
  have hRey : GreenR e y :=
    ⟨⟨u, he_coe.symm⟩, ⟨y, by rw [← WithOne.coe_mul, hey]⟩⟩
  exact ⟨e, he_idem, hRex, hRey⟩

/-- If $x \le_{\mathcal{R}} x y$ and $y \le_{\mathcal{L}} x y$ in a semigroup $S$, then both $x$
and $y$ are von Neumann regular. -/
theorem isVonNeumannRegularElem_of_greenRLE_of_greenLLE {x y : S}
    (hR : GreenRLE x (x * y)) (hL : GreenLLE y (x * y)) :
    IsVonNeumannRegularElem x ∧ IsVonNeumannRegularElem y :=
  let ⟨_, he, hLx, hRy⟩ := exists_isIdempotentElem_greenL_greenR_of_greenRLE_greenLLE hR hL
  ⟨he.isVonNeumannRegularElem.of_greenL hLx.symm, he.isVonNeumannRegularElem.of_greenR hRy⟩

/-- In a stable semigroup, if $x \mathrel{\mathcal{J}} y$ and $x y \mathrel{\mathcal{J}} x$, then
$x$ is von Neumann regular. -/
theorem IsStable.isVonNeumannRegularElem_of_greenJ_mul (hSt : IsStable S) {x y : S}
    (hxy : GreenJ x y) (hJ : GreenJ (x * y) x) : IsVonNeumannRegularElem x :=
  (isVonNeumannRegularElem_of_greenRLE_of_greenLLE
    ((hSt (a := x) (b := y)).1 hJ).2
    ((hSt (a := y) (b := x)).2 (hJ.trans hxy)).2).1

/-- In a stable semigroup, if $x \mathrel{\mathcal{J}} y$ and $x y \mathrel{\mathcal{J}} x$, then
$y$ is von Neumann regular. -/
theorem IsStable.isVonNeumannRegularElem_right_of_greenJ_mul (hSt : IsStable S) {x y : S}
    (hxy : GreenJ x y) (hJ : GreenJ (x * y) x) : IsVonNeumannRegularElem y :=
  (hSt.isVonNeumannRegularElem_iff_of_greenJ hxy).mp
    (hSt.isVonNeumannRegularElem_of_greenJ_mul hxy hJ)

/-- In a finite semigroup, if $x \mathrel{\mathcal{J}} y$ and $x y \mathrel{\mathcal{J}} x$, then
$x$ is von Neumann regular. -/
theorem isVonNeumannRegularElem_of_greenJ_mul_of_finite [Finite S] {x y : S}
    (hxy : GreenJ x y) (hJ : GreenJ (x * y) x) : IsVonNeumannRegularElem x :=
  isStable_of_finite.isVonNeumannRegularElem_of_greenJ_mul hxy hJ

/-- **(J5) in stable semigroups**: if $x$ is not von Neumann regular and
$x \mathrel{\mathcal{J}} y$, then $J_{x y} < J_x$. -/
theorem IsStable.greenJPoset_mul_lt_of_not_isVonNeumannRegularElem (hSt : IsStable S) {x y : S}
    (hx : ¬ IsVonNeumannRegularElem x) (hJ : GreenJ x y) :
    GreenJPoset.mk (x * y) < GreenJPoset.mk x :=
  lt_of_le_of_ne (GreenJPoset.mk_mul_right_le x y) fun heq ↦
    hx (hSt.isVonNeumannRegularElem_of_greenJ_mul hJ (GreenJPoset.mk_eq_mk_iff.mp heq))

/-- **(J5) in finite semigroups**: if $x$ is not von Neumann regular and
$x \mathrel{\mathcal{J}} y$, then $J_{x y} < J_x$. -/
theorem greenJPoset_mul_lt_of_not_isVonNeumannRegularElem [Finite S] {x y : S}
    (hx : ¬ IsVonNeumannRegularElem x) (hJ : GreenJ x y) :
    GreenJPoset.mk (x * y) < GreenJPoset.mk x :=
  isStable_of_finite.greenJPoset_mul_lt_of_not_isVonNeumannRegularElem hx hJ

/-- **(J5) right variant in stable semigroups**: if $y$ is not von Neumann regular and
$x \mathrel{\mathcal{J}} y$, then $J_{x y} < J_y$. -/
theorem IsStable.greenJPoset_mul_lt_right_of_not_isVonNeumannRegularElem (hSt : IsStable S)
    {x y : S} (hy : ¬ IsVonNeumannRegularElem y) (hJ : GreenJ x y) :
    GreenJPoset.mk (x * y) < GreenJPoset.mk y :=
  GreenJPoset.mk_eq_mk_iff.mpr hJ ▸
    hSt.greenJPoset_mul_lt_of_not_isVonNeumannRegularElem
      (fun hx ↦ hy ((hSt.isVonNeumannRegularElem_iff_of_greenJ hJ).mp hx)) hJ

/-- **(J5) right variant in finite semigroups**: if $y$ is not von Neumann regular and
$x \mathrel{\mathcal{J}} y$, then $J_{x y} < J_y$. -/
theorem greenJPoset_mul_lt_right_of_not_isVonNeumannRegularElem [Finite S] {x y : S}
    (hy : ¬ IsVonNeumannRegularElem y) (hJ : GreenJ x y) :
    GreenJPoset.mk (x * y) < GreenJPoset.mk y :=
  isStable_of_finite.greenJPoset_mul_lt_right_of_not_isVonNeumannRegularElem hy hJ

end MillerClifford

/-! ### 4. Minimal Ideal and Least $\mathcal{J}$-Class of a Finite Nonempty Semigroup -/

section KernelIdeal

/-- Every element belonging to a subgroup of $S$ is von Neumann regular. -/
theorem MemSubgroup.isVonNeumannRegularElem {S : Type*} [Semigroup S] {x : S} (hx : MemSubgroup x) :
    IsVonNeumannRegularElem x := by
  obtain ⟨G, hG, hxG⟩ := memSubgroup_iff.mp hx
  obtain ⟨e, _, _, hid, _, hinv⟩ := isSubgroupSet_iff.mp hG
  obtain ⟨y, _, hxy, _⟩ := hinv x hxG
  exact ⟨y, isInnerInverse_iff.mpr (by rw [hxy, (hid x hxG).1])⟩

/-- The kernel (minimal two-sided ideal) of a semigroup $S$, consisting of elements whose
$\mathcal{J}$-class is least in `Semigroup.GreenJPoset S`. -/
def kernelIdeal (S : Type*) [Semigroup S] : Set S :=
  {x : S | IsLeast (Set.univ : Set (GreenJPoset S)) (GreenJPoset.mk x)}

/-- Definitional unfolding of `Semigroup.kernelIdeal`. -/
lemma kernelIdeal_def (S : Type*) [Semigroup S] :
    kernelIdeal S = {x : S | IsLeast (Set.univ : Set (GreenJPoset S)) (GreenJPoset.mk x)} := rfl

section KernelIdealTheory

variable {S : Type*} [Semigroup S]

/-- Every finite nonempty semigroup admits a least element in `Semigroup.GreenJPoset S`. -/
theorem exists_least_greenJPoset_of_finite [Finite S] [Nonempty S] :
    ∃ J₀ : GreenJPoset S, ∀ J : GreenJPoset S, J₀ ≤ J := by
  classical
  have hFin : Fintype S := Fintype.ofFinite S
  suffices h : ∀ A : Finset S, ∃ k : S, ∀ a ∈ A, GreenJLE k a by
    obtain ⟨k, hk⟩ := h Finset.univ
    exact ⟨GreenJPoset.mk k, fun J ↦ J.inductionOn fun a ↦ hk a (Finset.mem_univ a)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact let ⟨s⟩ := ‹Nonempty S›; ⟨s, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert b A _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * b, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact greenJLE_mul_left k a
    · exact (greenJLE_mul_right k b).trans (hk a ha')

/-- Membership characterization for `Semigroup.kernelIdeal`. -/
@[simp, grind =] theorem mem_kernelIdeal_iff {x : S} :
    x ∈ kernelIdeal S ↔ IsLeast (Set.univ : Set (GreenJPoset S)) (GreenJPoset.mk x) := Iff.rfl

/-- Membership in `Semigroup.kernelIdeal` holds iff $x \le_{\mathcal{J}} y$ for all $y \in S$. -/
theorem mem_kernelIdeal_iff_forall_greenJLE {x : S} :
    x ∈ kernelIdeal S ↔ ∀ y : S, GreenJLE x y := by
  rw [mem_kernelIdeal_iff]
  refine ⟨fun h y ↦ GreenJPoset.le_iff.mp (h.2 trivial),
    fun h ↦ ⟨trivial, fun J _ ↦ J.inductionOn fun y ↦ GreenJPoset.le_iff.mpr (h y)⟩⟩

end KernelIdealTheory

/-- `Semigroup.kernelIdeal S` is a two-sided ideal of $S$. -/
theorem isTwoSidedIdeal_kernelIdeal (S : Type*) [Semigroup S] :
    IsTwoSidedIdeal (kernelIdeal S) := by
  rw [isTwoSidedIdeal_iff]
  refine ⟨fun s x hx ↦ mem_kernelIdeal_iff_forall_greenJLE.mpr fun y ↦ ?_,
    fun x s hx ↦ mem_kernelIdeal_iff_forall_greenJLE.mpr fun y ↦ ?_⟩
  · exact (greenJLE_mul_left s x).trans (mem_kernelIdeal_iff_forall_greenJLE.mp hx y)
  · exact (greenJLE_mul_right x s).trans (mem_kernelIdeal_iff_forall_greenJLE.mp hx y)

section KernelIdealProps

variable {S : Type*} [Semigroup S]

/-- In any finite nonempty semigroup $S$, `Semigroup.kernelIdeal S` is nonempty. -/
theorem kernelIdeal_nonempty [Finite S] [Nonempty S] : (kernelIdeal S).Nonempty := by
  obtain ⟨J₀, hJ₀⟩ := exists_least_greenJPoset_of_finite (S := S)
  obtain ⟨x, rfl⟩ := GreenJPoset.mk_surjective J₀
  exact ⟨x, mem_kernelIdeal_iff.mpr ⟨trivial, fun J _ ↦ hJ₀ J⟩⟩

/-- `Semigroup.kernelIdeal S` is contained in every nonempty two-sided ideal of $S$. -/
theorem kernelIdeal_subset_of_isTwoSidedIdeal {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : kernelIdeal S ⊆ I := fun x hx ↦ by
  obtain ⟨a, ha⟩ := hne
  exact hI.twoSidedPrincipalIdeal_subset ha (mem_kernelIdeal_iff_forall_greenJLE.mp hx a)

/-- Any two elements of `Semigroup.kernelIdeal S` are $\mathcal{J}$-related. -/
theorem greenJ_of_mem_kernelIdeal {x y : S} (hx : x ∈ kernelIdeal S) (hy : y ∈ kernelIdeal S) :
    GreenJ x y :=
  ⟨mem_kernelIdeal_iff_forall_greenJLE.mp hx y, mem_kernelIdeal_iff_forall_greenJLE.mp hy x⟩

/-- When $x \in \mathrm{kernelIdeal}\; S$, `Semigroup.kernelIdeal S` equals `greenJClass x`. -/
theorem kernelIdeal_eq_greenJClass {x : S} (hx : x ∈ kernelIdeal S) :
    kernelIdeal S = greenJClass x := by
  ext y
  rw [mem_greenJClass_iff]
  refine ⟨fun hy ↦ greenJ_of_mem_kernelIdeal hy hx, fun hJ ↦ ?_⟩
  rw [mem_kernelIdeal_iff, GreenJPoset.mk_eq_mk_iff.mpr hJ]
  exact mem_kernelIdeal_iff.mp hx

/-- In any finite nonempty semigroup $S$, `Semigroup.kernelIdeal S` is a single
$\mathcal{J}$-class. -/
theorem exists_kernelIdeal_eq_greenJClass [Finite S] [Nonempty S] :
    ∃ x : S, kernelIdeal S = greenJClass x :=
  let ⟨x, hx⟩ := kernelIdeal_nonempty (S := S); ⟨x, kernelIdeal_eq_greenJClass hx⟩

/-- `Semigroup.kernelIdeal S` contains no strictly smaller nonempty two-sided ideal. -/
theorem kernelIdeal_minimal {I : Set S} (hI : IsTwoSidedIdeal I) (hne : I.Nonempty)
    (hsub : I ⊆ kernelIdeal S) : I = kernelIdeal S :=
  Set.Subset.antisymm hsub (kernelIdeal_subset_of_isTwoSidedIdeal hI hne)

/-- Any minimal nonempty two-sided ideal of a finite nonempty semigroup equals `kernelIdeal S`. -/
theorem eq_kernelIdeal_of_minimal_isTwoSidedIdeal [Finite S] [Nonempty S] {I : Set S}
    (hI : IsTwoSidedIdeal I) (hne : I.Nonempty)
    (hmin : ∀ J : Set S, IsTwoSidedIdeal J → J.Nonempty → J ⊆ I → J = I) :
    I = kernelIdeal S :=
  (hmin (kernelIdeal S) (isTwoSidedIdeal_kernelIdeal S) kernelIdeal_nonempty
    (kernelIdeal_subset_of_isTwoSidedIdeal hI hne)).symm

/-- **(J4) ideal uniqueness**: a finite nonempty semigroup $S$ has a unique minimal nonempty
two-sided ideal, namely `Semigroup.kernelIdeal S`. -/
theorem existsUnique_minimal_isTwoSidedIdeal [Finite S] [Nonempty S] :
    ∃! I : Set S, IsTwoSidedIdeal I ∧ I.Nonempty ∧
      ∀ J : Set S, IsTwoSidedIdeal J → J.Nonempty → J ⊆ I → J = I :=
  ⟨kernelIdeal S, ⟨isTwoSidedIdeal_kernelIdeal S, kernelIdeal_nonempty,
    fun _ hJ hne hsub ↦ kernelIdeal_minimal hJ hne hsub⟩,
   fun _ ⟨hI, hne, hmin⟩ ↦ eq_kernelIdeal_of_minimal_isTwoSidedIdeal hI hne hmin⟩

/-- In a stable semigroup $S$, every element of `Semigroup.kernelIdeal S` belongs to a subgroup. -/
theorem IsStable.memSubgroup_of_mem_kernelIdeal (hSt : IsStable S) {x : S}
    (hx : x ∈ kernelIdeal S) : MemSubgroup x :=
  hSt.memSubgroup_of_greenJ_mul_self
    (greenJ_of_mem_kernelIdeal hx ((isTwoSidedIdeal_kernelIdeal S).mul_right hx x))

/-- In a finite semigroup $S$, every element of `Semigroup.kernelIdeal S` belongs to a subgroup. -/
theorem memSubgroup_of_mem_kernelIdeal [Finite S] {x : S} (hx : x ∈ kernelIdeal S) :
    MemSubgroup x :=
  isStable_of_finite.memSubgroup_of_mem_kernelIdeal hx

/-- In a stable semigroup $S$, every element of `Semigroup.kernelIdeal S` is von Neumann
regular. -/
theorem IsStable.isVonNeumannRegularElem_of_mem_kernelIdeal (hSt : IsStable S) {x : S}
    (hx : x ∈ kernelIdeal S) : IsVonNeumannRegularElem x :=
  (hSt.memSubgroup_of_mem_kernelIdeal hx).isVonNeumannRegularElem

/-- **(J4) regularity**: in any finite semigroup $S$, every element of `Semigroup.kernelIdeal S` is
von Neumann regular. -/
theorem isVonNeumannRegularElem_of_mem_kernelIdeal [Finite S] {x : S} (hx : x ∈ kernelIdeal S) :
    IsVonNeumannRegularElem x :=
  isStable_of_finite.isVonNeumannRegularElem_of_mem_kernelIdeal hx

end KernelIdealProps

end KernelIdeal

/-! ### 5. Completely Regular Semigroups and Subsemigroups -/

section CompletelyRegular

variable {S : Type*} [Semigroup S]

/-- Every union of groups (completely regular semigroup) is regular. -/
theorem IsUnionOfGroups.isRegular (hU : IsUnionOfGroups S) : IsRegular S :=
  fun x ↦ (hU x).isVonNeumannRegularElem

/-- In a periodic semigroup $S$, an element of a subsemigroup $T \le S$ belongs to a subgroup of
$T$ iff it belongs to a subgroup of $S$. -/
theorem memSubgroup_coe_iff_of_isPeriodic (hP : IsPeriodic S) (T : Subsemigroup S) (x : T) :
    MemSubgroup x ↔ MemSubgroup (x : S) := by
  rw [memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic (hP.subsemigroup T) x,
    memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic hP (x : S)]
  refine exists_congr fun r ↦ ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · simpa only [coe_ppow] using congrArg Subtype.val h
  · simpa only [coe_ppow] using h

/-- Every subsemigroup of a periodic union of groups is itself a union of groups. -/
theorem IsUnionOfGroups.subsemigroup_of_isPeriodic (hU : IsUnionOfGroups S) (hP : IsPeriodic S)
    (T : Subsemigroup S) : IsUnionOfGroups T :=
  fun x ↦ (memSubgroup_coe_iff_of_isPeriodic hP T x).mpr (hU (x : S))

/-- Every subsemigroup of a finite union of groups is itself a union of groups. -/
theorem IsUnionOfGroups.subsemigroup_of_finite [Finite S] (hU : IsUnionOfGroups S)
    (T : Subsemigroup S) : IsUnionOfGroups T :=
  hU.subsemigroup_of_isPeriodic (IsPeriodic.of_finite S) T

/-- Every subsemigroup of a periodic union of groups is a regular subsemigroup. -/
theorem IsUnionOfGroups.isRegularSubsemigroup_of_isPeriodic (hU : IsUnionOfGroups S)
    (hP : IsPeriodic S) (T : Subsemigroup S) : IsRegularSubsemigroup T :=
  (isRegularSubsemigroup_def T).symm ▸ (hU.subsemigroup_of_isPeriodic hP T).isRegular

/-- Every subsemigroup of a finite union of groups is a regular subsemigroup. -/
theorem IsUnionOfGroups.isRegularSubsemigroup_of_finite [Finite S] (hU : IsUnionOfGroups S)
    (T : Subsemigroup S) : IsRegularSubsemigroup T :=
  hU.isRegularSubsemigroup_of_isPeriodic (IsPeriodic.of_finite S) T

/-- If the monogenic subsemigroup $\langle s \rangle \le S$ is regular, then $s$ belongs to a
subgroup of $S$. -/
theorem memSubgroup_of_isRegular_closure_singleton {s : S}
    (hreg : IsRegular (Subsemigroup.closure ({s} : Set S))) : MemSubgroup s := by
  let s₀ : Subsemigroup.closure ({s} : Set S) := ⟨s, Subsemigroup.subset_closure rfl⟩
  obtain ⟨y, hy⟩ := hreg s₀
  obtain ⟨k, hk⟩ := mem_closure_singleton_iff_exists_ppow.mp y.property
  have hpow : ppow s 1 = ppow s (1 + (k + 1)) := by
    have hval := congrArg Subtype.val hy.eq
    change s * (y : S) * s = s at hval
    rw [← hk] at hval
    rw [ppow_one, ← add_assoc, ppow_add, ppow_add, ppow_one]
    exact hval.symm
  have hnot_inj : ¬ Function.Injective (ppow s) := fun hinj ↦ by
    have hne : (1 : ℕ+) ≠ 1 + (k + 1) := by
      intro heq
      have hval := congrArg PNat.val heq
      rw [PNat.add_coe, PNat.add_coe, PNat.one_coe] at hval
      have hk_pos := k.pos
      omega
    exact hne (hinj hpow)
  obtain ⟨m, r, hmr⟩ := exists_hasIndexPeriod_iff_finite_closure_singleton.mpr
    (finite_closure_singleton_iff_not_injective_ppow.mpr hnot_inj)
  have hm1 : m = 1 := le_antisymm (hmr.2.1 1 (k + 1) hpow) ((PNat.coe_le_coe 1 m).mp m.pos)
  exact hmr.memSubgroup_iff_index_eq_one.mpr hm1

/-- In a periodic semigroup $S$, the monogenic subsemigroup $\langle s \rangle$ is regular if and
only if $s$ belongs to a subgroup of $S$. -/
theorem isRegular_closure_singleton_iff_memSubgroup_of_isPeriodic (hP : IsPeriodic S) (s : S) :
    IsRegular (Subsemigroup.closure ({s} : Set S)) ↔ MemSubgroup s := by
  refine ⟨memSubgroup_of_isRegular_closure_singleton, fun hs ↦ ?_⟩
  obtain ⟨r, hr⟩ := (memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic hP s).mp hs
  intro a
  obtain ⟨n, hn⟩ := mem_closure_singleton_iff_exists_ppow.mp a.property
  have hpos : 0 < 2 * (n : ℕ) * (r : ℕ) - (n : ℕ) := by
    have hn_pos := n.pos
    have hr_pos := r.pos
    have hmul : (n : ℕ) ≤ (n : ℕ) * (r : ℕ) := Nat.le_mul_of_pos_right _ hr_pos
    have h2 : 2 * (n : ℕ) * (r : ℕ) = 2 * ((n : ℕ) * (r : ℕ)) := Nat.mul_assoc 2 _ _
    omega
  let k : ℕ+ := ⟨2 * (n : ℕ) * (r : ℕ) - (n : ℕ), hpos⟩
  refine ⟨⟨ppow s k, mem_closure_singleton_iff_exists_ppow.mpr ⟨k, rfl⟩⟩, ?_⟩
  rw [isInnerInverse_iff]
  apply Subtype.ext
  change (a : S) * ppow s k * (a : S) = (a : S)
  rw [← hn, ← ppow_add, ← ppow_add]
  have h1le : (1 : ℕ+) ≤ n := (PNat.coe_le_coe 1 n).mp n.pos
  have hq : n + k + n = n + (2 * n) * r := PNat.eq (by
    change (n : ℕ) + (2 * (n : ℕ) * (r : ℕ) - (n : ℕ)) + (n : ℕ) =
      (n : ℕ) + 2 * (n : ℕ) * (r : ℕ)
    have hn_pos := n.pos
    have hr_pos := r.pos
    have hmul : (n : ℕ) ≤ (n : ℕ) * (r : ℕ) := Nat.le_mul_of_pos_right _ hr_pos
    have h2 : 2 * (n : ℕ) * (r : ℕ) = 2 * ((n : ℕ) * (r : ℕ)) := Nat.mul_assoc 2 _ _
    omega)
  rw [hq]
  exact ppow_add_mul_eq_of_le (m := 1) (r := r) (by rw [ppow_one, hr]) h1le (2 * n)

/-- In a finite semigroup $S$, the monogenic subsemigroup $\langle s \rangle$ is regular if and
only if $s$ belongs to a subgroup of $S$. -/
theorem isRegular_closure_singleton_iff_memSubgroup_of_finite [Finite S] (s : S) :
    IsRegular (Subsemigroup.closure ({s} : Set S)) ↔ MemSubgroup s :=
  isRegular_closure_singleton_iff_memSubgroup_of_isPeriodic (IsPeriodic.of_finite S) s

/-- In a periodic semigroup $S$, `Subsemigroup.closure {s}` is a regular subsemigroup iff
`MemSubgroup s`. -/
theorem isRegularSubsemigroup_closure_singleton_iff_memSubgroup_of_isPeriodic (hP : IsPeriodic S)
    (s : S) : IsRegularSubsemigroup (Subsemigroup.closure ({s} : Set S)) ↔ MemSubgroup s := by
  rw [isRegularSubsemigroup_def]
  exact isRegular_closure_singleton_iff_memSubgroup_of_isPeriodic hP s

/-- In a finite semigroup $S$, `Subsemigroup.closure {s}` is a regular subsemigroup iff
`MemSubgroup s`. -/
theorem isRegularSubsemigroup_closure_singleton_iff_memSubgroup_of_finite [Finite S] (s : S) :
    IsRegularSubsemigroup (Subsemigroup.closure ({s} : Set S)) ↔ MemSubgroup s :=
  isRegularSubsemigroup_closure_singleton_iff_memSubgroup_of_isPeriodic (IsPeriodic.of_finite S) s

/-- If every subsemigroup of $S$ is regular, then $S$ is a union of groups. -/
theorem isUnionOfGroups_of_forall_isRegularSubsemigroup
    (h : ∀ T : Subsemigroup S, IsRegularSubsemigroup T) : IsUnionOfGroups S :=
  fun s ↦ memSubgroup_of_isRegular_closure_singleton
    ((isRegularSubsemigroup_def _).mp (h (Subsemigroup.closure ({s} : Set S))))

/-- A periodic semigroup $S$ is a union of groups iff every subsemigroup of $S$ is regular. -/
theorem isUnionOfGroups_iff_forall_isRegularSubsemigroup_of_isPeriodic (hP : IsPeriodic S) :
    IsUnionOfGroups S ↔ ∀ T : Subsemigroup S, IsRegularSubsemigroup T :=
  ⟨fun hU T ↦ hU.isRegularSubsemigroup_of_isPeriodic hP T,
   isUnionOfGroups_of_forall_isRegularSubsemigroup⟩

/-- A finite semigroup $S$ is a union of groups (completely regular) iff every subsemigroup of $S$
is regular. -/
theorem isUnionOfGroups_iff_forall_isRegularSubsemigroup_of_finite [Finite S] :
    IsUnionOfGroups S ↔ ∀ T : Subsemigroup S, IsRegularSubsemigroup T :=
  isUnionOfGroups_iff_forall_isRegularSubsemigroup_of_isPeriodic (IsPeriodic.of_finite S)

end CompletelyRegular

/-! ### 6. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

private lemma finMonogenic_two_one_mul_eq (a b : FinMonogenic 2 1) :
    a * b = (⟨⟨1, by decide⟩⟩ : FinMonogenic 2 1) := by
  have hz := isNullSemigroup_finMonogenic_two_one
  have h01 : (FinMonogenic.gen : FinMonogenic 2 1) * FinMonogenic.gen =
      ⟨⟨1, by decide⟩⟩ := by
    ext
    simp only [FinMonogenic.val_mul, FinMonogenic.val_gen, finMonogenicClamp_def]
    decide
  rcases hz with ⟨z, hz⟩
  exact (hz a b).trans ((hz FinMonogenic.gen FinMonogenic.gen).symm.trans h01)

private lemma finMonogenic_two_one_gen_ne_one :
    (FinMonogenic.gen : FinMonogenic 2 1) ≠ ⟨⟨1, by decide⟩⟩ := fun h ↦ by
  have hv := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.val) h
  simp only [FinMonogenic.val_gen] at hv
  omega

/-- In `FinMonogenic 2 1`, the generator `FinMonogenic.gen` is not von Neumann regular. -/
theorem not_isVonNeumannRegularElem_gen_finMonogenic_two_one :
    ¬ IsVonNeumannRegularElem (FinMonogenic.gen : FinMonogenic 2 1) := fun ⟨y, hy⟩ ↦ by
  have heq : (FinMonogenic.gen : FinMonogenic 2 1) * y * FinMonogenic.gen = FinMonogenic.gen :=
    hy.eq
  rw [finMonogenic_two_one_mul_eq] at heq
  exact finMonogenic_two_one_gen_ne_one heq.symm

/-- `FinMonogenic 2 1` is not a regular semigroup. -/
theorem not_isRegular_finMonogenic_two_one : ¬ IsRegular (FinMonogenic 2 1) :=
  fun h ↦ not_isVonNeumannRegularElem_gen_finMonogenic_two_one (h FinMonogenic.gen)

/-- In `FinMonogenic 2 1`, the minimal two-sided ideal `kernelIdeal` is the singleton `{1}`. -/
theorem kernelIdeal_finMonogenic_two_one :
    kernelIdeal (FinMonogenic 2 1) = ({⟨⟨1, by decide⟩⟩} : Set (FinMonogenic 2 1)) := by
  let z₀ : FinMonogenic 2 1 := ⟨⟨1, by decide⟩⟩
  ext x
  rw [mem_kernelIdeal_iff_forall_greenJLE, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := hx z₀
    cases u with
    | one => cases v with
      | one => rw [one_mul, mul_one, WithOne.coe_inj] at huv; exact huv.symm
      | coe b =>
        rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj, finMonogenic_two_one_mul_eq] at huv
        exact huv.symm
    | coe a => cases v with
      | one =>
        rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj, finMonogenic_two_one_mul_eq] at huv
        exact huv.symm
      | coe b =>
        rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj,
          finMonogenic_two_one_mul_eq] at huv
        exact huv.symm
  · subst hx
    exact ⟨(FinMonogenic.gen : FinMonogenic 2 1), 1,
      by rw [mul_one, ← WithOne.coe_mul, finMonogenic_two_one_mul_eq]⟩

/-- In `FinMonogenic 2 1`, the $\mathcal{J}$-class of `FinMonogenic.gen` is the singleton
`{0}`. -/
theorem greenJClass_gen_finMonogenic_two_one :
    greenJClass (FinMonogenic.gen : FinMonogenic 2 1) =
      ({FinMonogenic.gen} : Set (FinMonogenic 2 1)) := by
  ext x
  rw [mem_greenJClass_iff, Set.mem_singleton_iff]
  refine ⟨fun hJ ↦ ?_, fun h ↦ h ▸ GreenJ.refl _⟩
  obtain ⟨u, v, huv⟩ := hJ.2
  cases u with
  | one => cases v with
    | one => rw [one_mul, mul_one, WithOne.coe_inj] at huv; exact huv
    | coe b =>
      rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj, finMonogenic_two_one_mul_eq] at huv
      exact (finMonogenic_two_one_gen_ne_one huv.symm).elim
  | coe a => cases v with
    | one =>
      rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj, finMonogenic_two_one_mul_eq] at huv
      exact (finMonogenic_two_one_gen_ne_one huv.symm).elim
    | coe b =>
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj,
        finMonogenic_two_one_mul_eq] at huv
      exact (finMonogenic_two_one_gen_ne_one huv.symm).elim

/-- Strict `(J5)` descent in `FinMonogenic 2 1`:
`GreenJPoset.mk (gen * gen) < GreenJPoset.mk gen`. -/
theorem greenJPoset_mul_lt_finMonogenic_two_one :
    GreenJPoset.mk ((FinMonogenic.gen : FinMonogenic 2 1) * FinMonogenic.gen) <
      GreenJPoset.mk (FinMonogenic.gen : FinMonogenic 2 1) :=
  greenJPoset_mul_lt_of_not_isVonNeumannRegularElem
    not_isVonNeumannRegularElem_gen_finMonogenic_two_one (GreenJ.refl FinMonogenic.gen)

/-- `Multiplicative (ZMod 2)` is a finite nontrivial completely regular semigroup. -/
theorem isUnionOfGroups_multiplicative_zmod_two :
    IsUnionOfGroups (Multiplicative (ZMod 2)) :=
  Group.isUnionOfGroups (Multiplicative (ZMod 2))

/-- Bundled `[Nontrivial]` witness: `FinMonogenic 2 1` is finite, nontrivial, and non-regular with
minimal ideal `{1}` and non-regular $\mathcal{J}$-class `{0}`, while `Multiplicative (ZMod 2)` is
finite, nontrivial, completely regular, and has every subsemigroup regular. -/
theorem exists_nontrivial_finite_nonregular_and_completelyRegular_witnesses :
    (Nontrivial (FinMonogenic 2 1) ∧ Finite (FinMonogenic 2 1) ∧
        ¬ IsRegular (FinMonogenic 2 1) ∧
        kernelIdeal (FinMonogenic 2 1) = ({⟨⟨1, by decide⟩⟩} : Set (FinMonogenic 2 1)) ∧
        greenJClass (FinMonogenic.gen : FinMonogenic 2 1) =
          ({FinMonogenic.gen} : Set (FinMonogenic 2 1)) ∧
        ¬ IsVonNeumannRegularElem (FinMonogenic.gen : FinMonogenic 2 1)) ∧
      (Nontrivial (Multiplicative (ZMod 2)) ∧ Finite (Multiplicative (ZMod 2)) ∧
        IsUnionOfGroups (Multiplicative (ZMod 2)) ∧ IsRegular (Multiplicative (ZMod 2)) ∧
        ∀ T : Subsemigroup (Multiplicative (ZMod 2)), IsRegularSubsemigroup T) :=
  ⟨⟨nontrivial_finMonogenic_two_one, inferInstance, not_isRegular_finMonogenic_two_one,
      kernelIdeal_finMonogenic_two_one, greenJClass_gen_finMonogenic_two_one,
      not_isVonNeumannRegularElem_gen_finMonogenic_two_one⟩,
    ⟨inferInstance, inferInstance, isUnionOfGroups_multiplicative_zmod_two,
      isUnionOfGroups_multiplicative_zmod_two.isRegular,
      fun T ↦ isUnionOfGroups_multiplicative_zmod_two.isRegularSubsemigroup_of_finite T⟩⟩

/-- `[Nontrivial]` sharpness witness: periodicity cannot be omitted from
`IsUnionOfGroups.isRegularSubsemigroup_of_isPeriodic` or
`isRegular_closure_singleton_iff_memSubgroup_of_isPeriodic`, as `Multiplicative ℤ` is a nontrivial
union of groups whose monogenic subsemigroup generated by `ofAdd 1` is non-regular. -/
theorem exists_nontrivial_sharpness_unionOfGroups_not_isRegularSubsemigroup :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (s : S),
      IsUnionOfGroups S ∧ MemSubgroup s ∧ ¬ IsRegular (Subsemigroup.closure ({s} : Set S)) :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, Multiplicative.ofAdd (1 : ℤ),
    Group.isUnionOfGroups (Multiplicative ℤ),
    Group.isUnionOfGroups (Multiplicative ℤ) _, fun hreg ↦ by
      let s₀ : Subsemigroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
        ⟨Multiplicative.ofAdd (1 : ℤ), Subsemigroup.subset_closure rfl⟩
      obtain ⟨y, hy⟩ := hreg s₀
      obtain ⟨k, hk⟩ := mem_closure_singleton_iff_exists_ppow.mp y.property
      have hk_val : Multiplicative.toAdd (y : Multiplicative ℤ) = (k : ℕ) := by
        rw [← hk]
        clear hk hy hreg y s₀
        induction k using PNat.recOn with
        | one => rfl
        | succ m ih =>
          rw [ppow_succ, toAdd_mul, ih, PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
          rfl
      have hy_val := congrArg (fun a : Subsemigroup.closure
          ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ↦
        Multiplicative.toAdd (a : Multiplicative ℤ)) hy.eq
      change (1 : ℤ) + Multiplicative.toAdd (y : Multiplicative ℤ) + 1 = 1 at hy_val
      rw [hk_val] at hy_val
      have hk_pos : (0 : ℤ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
      omega⟩

end NontrivialWitnesses

end Semigroup
