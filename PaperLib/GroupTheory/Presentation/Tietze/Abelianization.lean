module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Exponent Sums and Abelianizations of Free and Presented Groups

For a free group $F(\alpha)$ on a generator type $\alpha$, the exponent-sum homomorphism
$F(\alpha) \to \mathrm{Multiplicative}(\alpha \to_0 \mathbb{Z})$ sends each generator $a \in \alpha$
to the basis vector $\mathrm{single}(a, 1)$ and induces an additive isomorphism
$\mathrm{Additive}(F(\alpha)^{\mathrm{ab}}) \simeq_+ (\alpha \to_0 \mathbb{Z})$.

Passing to a presented group $G = \langle \alpha \mid R \rangle$, this module establishes both the
multiplicative abelianization isomorphism
$G^{\mathrm{ab}} \simeq_* F(\alpha)^{\mathrm{ab}} / \langle \mathrm{ab}(R) \rangle$ and the
additive `Finsupp` presentation isomorphism
$\mathrm{Additive}(G^{\mathrm{ab}}) \simeq_+ (\alpha \to_0 \mathbb{Z}) /
\langle \mathrm{exp}(R) \rangle$, together with complete `@[simp]` evaluation lemmas on generators,
words, and inverses.

## Main declarations

* `FreeGroup.exponentSum`, `FreeGroup.exponentSum_def`, `FreeGroup.exponentSum_of`,
  `FreeGroup.toAdd_exponentSum_of`, `FreeGroup.exponentSum_commutator_eq_one`,
  `FreeGroup.ofMul_exponentSum_commutator_eq_zero`: exponent-sum homomorphism on `FreeGroup α`.
* `FreeGroup.abelianizationFinsuppAddEquiv`,
  `FreeGroup.abelianizationFinsuppAddEquiv_ofMul_of`,
  `FreeGroup.abelianizationFinsuppAddEquiv_ofMul_of_of`,
  `FreeGroup.abelianizationFinsuppAddEquiv_symm_single`: additive `Finsupp` abelianization
  isomorphism for `FreeGroup α`.
* `PresentedGroup.abelianizationMulEquiv`, `PresentedGroup.abelianizationMulEquiv_of_mk`,
  `PresentedGroup.abelianizationMulEquiv_of_of`,
  `PresentedGroup.abelianizationMulEquiv_symm_mk_of`: multiplicative abelianization isomorphism for
  `PresentedGroup R`.
* `PresentedGroup.abelianizationFinsuppAddEquiv`,
  `PresentedGroup.abelianizationFinsuppAddEquiv_ofMul_of_mk`,
  `PresentedGroup.abelianizationFinsuppAddEquiv_ofMul_of_of`,
  `PresentedGroup.abelianizationFinsuppAddEquiv_symm_mk_toAdd_exponentSum`,
  `PresentedGroup.abelianizationFinsuppAddEquiv_symm_mk_single`: additive `Finsupp` abelianization
  presentation for `PresentedGroup R`.

## References

* Marc Lackenby, *Every finite group admits a just finite presentation*, arXiv:2605.10402 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace FreeGroup

/-- The exponent-sum homomorphism $F(\alpha) \to \mathrm{Multiplicative}(\alpha \to_0 \mathbb{Z})$
sending each free generator $a$ to $\mathrm{single}(a, 1)$. -/
noncomputable def exponentSum {α : Type*} : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun a ↦ Multiplicative.ofAdd (Finsupp.single a 1)

/-- Unfolding lemma for `FreeGroup.exponentSum`. -/
theorem exponentSum_def {α : Type*} :
    (exponentSum : FreeGroup α →* Multiplicative (α →₀ ℤ)) =
      FreeGroup.lift fun a ↦ Multiplicative.ofAdd (Finsupp.single a 1) := by rw [exponentSum]

/-- `FreeGroup.exponentSum` sends a generator `FreeGroup.of a` to
`Multiplicative.ofAdd (Finsupp.single a 1)`. -/
@[simp, grind =]
theorem exponentSum_of {α : Type*} (a : α) :
    exponentSum (FreeGroup.of a) = Multiplicative.ofAdd (Finsupp.single a 1) := by
  rw [exponentSum, FreeGroup.lift_apply_of]

/-- The additive exponent-sum vector of a generator `FreeGroup.of a` is `Finsupp.single a 1`. -/
@[grind =]
theorem toAdd_exponentSum_of {α : Type*} (a : α) :
    Multiplicative.toAdd (exponentSum (FreeGroup.of a)) = Finsupp.single a 1 := by simp

/-- Every commutator in `FreeGroup α` lies in the kernel of `FreeGroup.exponentSum`. -/
@[grind =]
theorem exponentSum_commutator_eq_one {α : Type*} (x y : FreeGroup α) :
    exponentSum ⁅x, y⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact Commute.all _ _

/-- Viewed additively, the exponent sum of every commutator in `FreeGroup α` is zero. -/
@[grind =]
theorem ofMul_exponentSum_commutator_eq_zero {α : Type*} (x y : FreeGroup α) :
    Additive.ofMul (exponentSum ⁅x, y⁆) = 0 := by rw [exponentSum_commutator_eq_one, ofMul_one]

/-- **Abelianization of a Free Group (`Finsupp` Isomorphism)**: written additively, the
abelianization of `FreeGroup α` is canonically isomorphic to `α →₀ ℤ` via
`FreeGroup.exponentSum`. -/
noncomputable def abelianizationFinsuppAddEquiv {α : Type*} :
    Additive (Group.Abelianization (FreeGroup α)) ≃+ (α →₀ ℤ) :=
  let fwd : Additive (Group.Abelianization (FreeGroup α)) →+ (α →₀ ℤ) :=
    (Group.Abelianization.lift (exponentSum (α := α))).toAdditiveLeft
  let inv : (α →₀ ℤ) →+ Additive (Group.Abelianization (FreeGroup α)) :=
    Finsupp.liftAddHom fun a ↦
      zmultiplesHom (Additive (Group.Abelianization (FreeGroup α)))
        (Additive.ofMul (Group.Abelianization.of (FreeGroup.of a)))
  have hinv_exp (w : FreeGroup α) :
      inv (Multiplicative.toAdd (exponentSum w)) = Additive.ofMul (Group.Abelianization.of w) := by
    have hhom : inv.toMultiplicativeLeft.comp exponentSum = Group.Abelianization.of :=
      FreeGroup.ext_hom _ _ fun a ↦ by
        change Additive.toMul (inv (Multiplicative.toAdd (exponentSum (FreeGroup.of a)))) =
          Group.Abelianization.of (FreeGroup.of a)
        simp [inv]
    exact congrArg Additive.ofMul (DFunLike.congr_fun hhom w)
  AddMonoidHom.toAddEquiv fwd inv
    (AddMonoidHom.ext fun x ↦ by
      obtain ⟨w, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
      exact hinv_exp w)
    (Finsupp.addHom_ext fun a n ↦ by
      change fwd (inv (Finsupp.single a n)) = Finsupp.single a n
      simp only [fwd, inv, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul]
      change n • Multiplicative.toAdd (exponentSum (FreeGroup.of a)) = Finsupp.single a n
      rw [toAdd_exponentSum_of, ← Finsupp.singleAddHom_apply, ← map_zsmul, zsmul_one, Int.cast_id]
      rfl)

/-- `FreeGroup.abelianizationFinsuppAddEquiv` maps the abelianization class of `w` to its additive
exponent-sum vector. -/
@[simp, grind =]
theorem abelianizationFinsuppAddEquiv_ofMul_of {α : Type*} (w : FreeGroup α) :
    abelianizationFinsuppAddEquiv (Additive.ofMul (Group.Abelianization.of w)) =
      Multiplicative.toAdd (exponentSum w) := by
  rw [abelianizationFinsuppAddEquiv, AddMonoidHom.toAddEquiv_apply]; rfl

/-- `FreeGroup.abelianizationFinsuppAddEquiv` sends the abelianization class of a generator
`FreeGroup.of a` to `Finsupp.single a 1`. -/
@[grind =]
theorem abelianizationFinsuppAddEquiv_ofMul_of_of {α : Type*} (a : α) :
    abelianizationFinsuppAddEquiv (Additive.ofMul (Group.Abelianization.of (FreeGroup.of a))) =
      Finsupp.single a 1 := by
  simp

/-- The inverse of `FreeGroup.abelianizationFinsuppAddEquiv` sends `Finsupp.single a n` to the
`n`-fold multiple of the abelianization class of `FreeGroup.of a`. -/
@[simp, grind =]
theorem abelianizationFinsuppAddEquiv_symm_single {α : Type*} (a : α) (n : ℤ) :
    abelianizationFinsuppAddEquiv.symm (Finsupp.single a n) =
      n • Additive.ofMul (Group.Abelianization.of (FreeGroup.of a)) := by
  rw [abelianizationFinsuppAddEquiv, AddMonoidHom.toAddEquiv_symm_apply]
  simp

end FreeGroup

namespace PresentedGroup

/-- **Abelianization of a Presented Group (Multiplicative Form)**: the abelianization of
`PresentedGroup R` is canonically isomorphic to the quotient of `Abelianization (FreeGroup α)` by
the subgroup generated by `Abelianization.of '' R`. -/
noncomputable def abelianizationMulEquiv {α : Type*} (R : Set (FreeGroup α)) :
    Group.Abelianization (PresentedGroup R) ≃*
      Group.Abelianization (FreeGroup α) ⧸ Subgroup.closure (Group.Abelianization.of '' R) := by
  let q : Group.Abelianization (FreeGroup α) →*
      Group.Abelianization (FreeGroup α) ⧸ Subgroup.closure (Group.Abelianization.of '' R) :=
    QuotientGroup.mk' _
  have hrel : ∀ r ∈ R, FreeGroup.lift (fun a ↦ q (Group.Abelianization.of (FreeGroup.of a))) r =
    1 := by
    intro r hr
    have hcomp : FreeGroup.lift (fun a ↦ q (Group.Abelianization.of (FreeGroup.of a))) =
        q.comp Group.Abelianization.of := FreeGroup.ext_hom _ _ fun _ ↦ rfl
    rw [DFunLike.congr_fun hcomp r, MonoidHom.comp_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨r, hr, rfl⟩)
  let fwd : Group.Abelianization (PresentedGroup R) →*
      Group.Abelianization (FreeGroup α) ⧸ Subgroup.closure (Group.Abelianization.of '' R) :=
    Group.Abelianization.lift (toGroup hrel)
  let inv : Group.Abelianization (FreeGroup α) ⧸ Subgroup.closure (Group.Abelianization.of '' R) →*
      Group.Abelianization (PresentedGroup R) :=
    QuotientGroup.lift _ (Group.Abelianization.map (mk R)) <| by
      rw [Subgroup.closure_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Group.Abelianization.map_of, one_of_mem hr, map_one]
  refine MonoidHom.toMulEquiv fwd inv
    (Group.Abelianization.hom_ext _ _ <| ext fun a ↦ ?_)
    (MonoidHom.ext fun x ↦ ?_)
  · change inv (toGroup hrel (of a)) = Group.Abelianization.of (of a)
    rw [toGroup.of]; rfl
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
    change fwd (inv (q (Group.Abelianization.of w))) = q (Group.Abelianization.of w)
    have hinv : inv (q (Group.Abelianization.of w)) = Group.Abelianization.of (mk R w) := rfl
    rw [hinv]; change toGroup hrel (mk R w) = q (Group.Abelianization.of w)
    rw [toGroup_mk]
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      (FreeGroup.lift fun a ↦ q (Group.Abelianization.of (FreeGroup.of a)))
      (q.comp Group.Abelianization.of) fun _ ↦ rfl) w

/-- `PresentedGroup.abelianizationMulEquiv R` sends the abelianization class of `mk R w` to the
quotient class of `Abelianization.of w`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_mk {α : Type*} (R : Set (FreeGroup α)) (w : FreeGroup α) :
    abelianizationMulEquiv R (Group.Abelianization.of (mk R w)) =
      QuotientGroup.mk (Group.Abelianization.of w) := by
  rw [abelianizationMulEquiv, MonoidHom.toMulEquiv_apply, Group.Abelianization.lift_apply_of,
    toGroup_mk]
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    (FreeGroup.lift fun a ↦ (QuotientGroup.mk'
      (Subgroup.closure (Group.Abelianization.of '' R)))
      (Group.Abelianization.of (FreeGroup.of a)))
    ((QuotientGroup.mk' (Subgroup.closure (Group.Abelianization.of '' R))).comp
      Group.Abelianization.of)
    fun _ ↦ rfl) w

/-- `PresentedGroup.abelianizationMulEquiv R` sends the abelianization class of a generator `of a`
to the quotient class of `Abelianization.of (FreeGroup.of a)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_of {α : Type*} (R : Set (FreeGroup α)) (a : α) :
    abelianizationMulEquiv R (Group.Abelianization.of (of a)) =
      QuotientGroup.mk (Group.Abelianization.of (FreeGroup.of a)) :=
  abelianizationMulEquiv_of_mk R (FreeGroup.of a)

/-- The inverse of `PresentedGroup.abelianizationMulEquiv R` sends the coset of
`Abelianization.of w` to `Abelianization.of (mk R w)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_mk_of {α : Type*} (R : Set (FreeGroup α)) (w : FreeGroup α) :
    (abelianizationMulEquiv R).symm (QuotientGroup.mk (Group.Abelianization.of w)) =
      Group.Abelianization.of (mk R w) :=
  (abelianizationMulEquiv R).injective <|
    ((abelianizationMulEquiv R).apply_symm_apply _).trans (abelianizationMulEquiv_of_mk R w).symm

private lemma lift_mk_exponentSum {α : Type*} (R : Set (FreeGroup α)) :
    FreeGroup.lift
      (fun a ↦ Multiplicative.ofAdd
        ((QuotientAddGroup.mk (Finsupp.single a 1) :
          (α →₀ ℤ) ⧸ AddSubgroup.closure
            ((fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum r)) '' R)))) =
      (QuotientAddGroup.mk'
        (AddSubgroup.closure
          ((fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum r)) '' R))).toMultiplicative.comp
        FreeGroup.exponentSum :=
  FreeGroup.ext_hom _ _ fun _ ↦ by simp

private lemma lift_mk_exponentSum_eq_one {α : Type*} (R : Set (FreeGroup α)) :
    ∀ r ∈ R, FreeGroup.lift
      (fun a ↦ Multiplicative.ofAdd
        ((QuotientAddGroup.mk (Finsupp.single a 1) :
          (α →₀ ℤ) ⧸ AddSubgroup.closure
            ((fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum r)) '' R)))) r = 1 := by
  intro r hr
  rw [DFunLike.congr_fun (lift_mk_exponentSum R) r, MonoidHom.comp_apply]
  exact ofAdd_eq_one.mpr ((QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨r, hr, rfl⟩))

/-- **Abelianization of a Presented Group (`Finsupp` Presentation)**: written additively, the
abelianization of `PresentedGroup R` is canonically isomorphic to the quotient of `α →₀ ℤ` by the
additive subgroup generated by the relator exponent-sum vectors. -/
noncomputable def abelianizationFinsuppAddEquiv {α : Type*} (R : Set (FreeGroup α)) :
    Additive (Group.Abelianization (PresentedGroup R)) ≃+
      (α →₀ ℤ) ⧸ AddSubgroup.closure ((fun r ↦ Additive.ofMul (FreeGroup.exponentSum r)) '' R) := by
  let S : Set (α →₀ ℤ) := (fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum r)) '' R
  let q : (α →₀ ℤ) →+ (α →₀ ℤ) ⧸ AddSubgroup.closure S := QuotientAddGroup.mk' _
  let fwd : Additive (Group.Abelianization (PresentedGroup R)) →+
      (α →₀ ℤ) ⧸ AddSubgroup.closure S :=
    (Group.Abelianization.lift (toGroup (lift_mk_exponentSum_eq_one R))).toAdditive
  let baseInv : (α →₀ ℤ) →+ Additive (Group.Abelianization (PresentedGroup R)) :=
    (Group.Abelianization.map (mk R)).toAdditive.comp
      FreeGroup.abelianizationFinsuppAddEquiv.symm.toAddMonoidHom
  have hbase_exp (w : FreeGroup α) :
      baseInv (Multiplicative.toAdd (FreeGroup.exponentSum w)) =
        Additive.ofMul (Group.Abelianization.of (mk R w)) := by
    change Additive.ofMul ((Group.Abelianization.map (mk R))
      (Additive.toMul (FreeGroup.abelianizationFinsuppAddEquiv.symm
        (Multiplicative.toAdd (FreeGroup.exponentSum w))))) = _
    rw [← FreeGroup.abelianizationFinsuppAddEquiv_ofMul_of, AddEquiv.symm_apply_apply,
      toMul_ofMul, Group.Abelianization.map_of]
  let inv : (α →₀ ℤ) ⧸ AddSubgroup.closure S →+ Additive (Group.Abelianization (PresentedGroup R))
    :=
    QuotientAddGroup.lift _ baseInv <| by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hbase_exp r, one_of_mem hr, map_one, ofMul_one]
  exact AddMonoidHom.toAddEquiv fwd inv
    (AddMonoidHom.ext fun x ↦ by
      obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
      obtain ⟨w, rfl⟩ := mk_surjective R g
      change inv (Multiplicative.toAdd (toGroup (lift_mk_exponentSum_eq_one R) (mk R w))) = _
      rw [toGroup_mk, DFunLike.congr_fun (lift_mk_exponentSum R) w]
      exact hbase_exp w)
    (AddMonoidHom.ext fun y ↦ by
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
      revert v
      suffices inv_fwd : fwd.comp baseInv = q from fun v ↦ DFunLike.congr_fun inv_fwd v
      ext a
      change fwd (baseInv (Finsupp.single a 1)) = q (Finsupp.single a 1)
      simp only [baseInv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        FreeGroup.abelianizationFinsuppAddEquiv_symm_single, one_zsmul]
      change Multiplicative.toAdd (toGroup (lift_mk_exponentSum_eq_one R) (of a)) = _
      rw [toGroup.of]; rfl)

/-- `PresentedGroup.abelianizationFinsuppAddEquiv R` sends the abelianization class of `mk R w` to
the quotient class of the additive exponent-sum vector of `w`. -/
@[simp, grind =]
theorem abelianizationFinsuppAddEquiv_ofMul_of_mk {α : Type*} (R : Set (FreeGroup α))
    (w : FreeGroup α) :
    abelianizationFinsuppAddEquiv R (Additive.ofMul (Group.Abelianization.of (mk R w))) =
      QuotientAddGroup.mk (Multiplicative.toAdd (FreeGroup.exponentSum w)) := by
  have happ : abelianizationFinsuppAddEquiv R (Additive.ofMul (Group.Abelianization.of (mk R w))) =
      Multiplicative.toAdd (toGroup (lift_mk_exponentSum_eq_one R) (mk R w)) := by
    rw [abelianizationFinsuppAddEquiv]; rfl
  rw [happ, toGroup_mk, DFunLike.congr_fun (lift_mk_exponentSum R) w]; rfl

/-- `PresentedGroup.abelianizationFinsuppAddEquiv R` sends the abelianization class of a generator
`of a` to the quotient class of `Finsupp.single a 1`. -/
@[simp, grind =]
theorem abelianizationFinsuppAddEquiv_ofMul_of_of {α : Type*} (R : Set (FreeGroup α)) (a : α) :
    abelianizationFinsuppAddEquiv R (Additive.ofMul (Group.Abelianization.of (of a))) =
      QuotientAddGroup.mk (Finsupp.single a 1) := by
  rw [of, abelianizationFinsuppAddEquiv_ofMul_of_mk, FreeGroup.toAdd_exponentSum_of]
  rfl

/-- The inverse of `PresentedGroup.abelianizationFinsuppAddEquiv R` sends the quotient class of the
exponent-sum vector of `w` to `Additive.ofMul (Abelianization.of (mk R w))`. -/
@[simp, grind =]
theorem abelianizationFinsuppAddEquiv_symm_mk_toAdd_exponentSum {α : Type*}
    (R : Set (FreeGroup α)) (w : FreeGroup α) :
    (abelianizationFinsuppAddEquiv R).symm
        (QuotientAddGroup.mk (Multiplicative.toAdd (FreeGroup.exponentSum w))) =
      Additive.ofMul (Group.Abelianization.of (mk R w)) :=
  (abelianizationFinsuppAddEquiv R).injective <|
    ((abelianizationFinsuppAddEquiv R).apply_symm_apply _).trans
      (abelianizationFinsuppAddEquiv_ofMul_of_mk R w).symm

/-- The inverse of `PresentedGroup.abelianizationFinsuppAddEquiv R` sends the quotient class of the
basis vector `Finsupp.single a 1` to `Additive.ofMul (Abelianization.of (of a))`. -/
@[simp, grind =]
theorem abelianizationFinsuppAddEquiv_symm_mk_single {α : Type*} (R : Set (FreeGroup α))
    (a : α) :
    (abelianizationFinsuppAddEquiv R).symm (QuotientAddGroup.mk (Finsupp.single a 1)) =
      Additive.ofMul (Group.Abelianization.of (of a)) :=
  (abelianizationFinsuppAddEquiv R).injective <|
    ((abelianizationFinsuppAddEquiv R).apply_symm_apply _).trans
      (abelianizationFinsuppAddEquiv_ofMul_of_of R a).symm

end PresentedGroup

end
