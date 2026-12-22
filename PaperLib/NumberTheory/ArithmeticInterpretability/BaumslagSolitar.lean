module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.Ring.GeomSum

/-!
# Virtually Abelian Groups and Metabelian Baumslag–Solitar Groups

This module formalizes virtually abelian groups (`Group.IsVirtuallyAbelian`), the metabelian
Baumslag–Solitar groups $\mathrm{BS}(1, k) \cong \mathbb{Z}[1/k] \rtimes_k \mathbb{Z}$
(`BaumslagSolitarOne k` for `k : ℕ`), their finite generation, metabelian solvability, and the
sharp characterization that `BaumslagSolitarOne k` (`[NeZero k]`) is virtually abelian if and only
if `k = 1`, together with centralizer, normal-base, localization exponent-divisibility, and
oblong-integer characterizations used to interpret arithmetic in `BaumslagSolitarOne k` (`1 < k`).

## Main declarations

- `Group.IsVirtuallyAbelian`, `Group.isVirtuallyAbelian_iff`,
  `Group.IsVirtuallyAbelian.of_isMulCommutative`, `Group.IsVirtuallyAbelian.of_finite`,
  `Group.IsVirtuallyAbelian.subgroup`, `Group.IsVirtuallyAbelian.of_mulEquiv`,
  `MulEquiv.isVirtuallyAbelian_iff`: virtually abelian groups and closure under subgroups and
  multiplicative equivalences.
- `BaumslagSolitarOne.scaleUnit`, `BaumslagSolitarOne.scaleAddEquiv`,
  `BaumslagSolitarOne.scaleMulAut`, `BaumslagSolitarOne.scaleAction`, `BaumslagSolitarOne`,
  `BaumslagSolitarOne.a`, `BaumslagSolitarOne.b`, `BaumslagSolitarOne.conj_b_zpow_inl`,
  `BaumslagSolitarOne.conj_b_a`: semidirect-product construction of $\mathrm{BS}(1, k)$, canonical
  generators, and defining conjugation relations.
- `BaumslagSolitarOne.instNontrivial`, `BaumslagSolitarOne.instInfinite`,
  `BaumslagSolitarOne.instFG`, `BaumslagSolitarOne.instIsSolvable`,
  `BaumslagSolitarOne.isVirtuallyAbelian_one`, `BaumslagSolitarOne.not_isVirtuallyAbelian`,
  `BaumslagSolitarOne.isVirtuallyAbelian_iff`, `exists_nontrivial_isVirtuallyAbelian`,
  `exists_fg_solvable_not_isVirtuallyAbelian`: structural group-theoretic properties and the sharp
  separation between finitely generated solvable groups and virtually abelian groups.
- `BaumslagSolitarOne.commute_b_iff_left_eq_one`,
  `BaumslagSolitarOne.conj_b_eq_pow_iff_right_eq_one`,
  `BaumslagSolitarOne.scaleUnit_zpow_sub_one_dvd_iff`,
  `BaumslagSolitarOne.eq_mul_add_one_iff`: centralizer and normal-base characterizations,
  localization exponent-divisibility criterion, and oblong-integer divisibility characterization.

## References

* Alex Evetts, Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian
  groups*, arXiv:2410.18753 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Virtually Abelian Groups -/

section VirtuallyAbelian

namespace Group

/-- A group `G` is *virtually abelian* if it admits a commutative subgroup of finite index. -/
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, IsMulCommutative H ∧ H.FiniteIndex

/-- Definitional equality unfolding `Group.IsVirtuallyAbelian`. -/
lemma isVirtuallyAbelian_def (G : Type*) [Group G] :
    IsVirtuallyAbelian G = ∃ H : Subgroup G, IsMulCommutative H ∧ H.FiniteIndex := rfl

/-- Definitional characterization of `Group.IsVirtuallyAbelian`. -/
@[simp, grind =]
lemma isVirtuallyAbelian_iff (G : Type*) [Group G] :
    IsVirtuallyAbelian G ↔ ∃ H : Subgroup G, IsMulCommutative H ∧ H.FiniteIndex := Iff.rfl

/-- Every commutative group is virtually abelian, witnessed by the top subgroup `⊤`. -/
theorem IsVirtuallyAbelian.of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G] :
    IsVirtuallyAbelian G :=
  ⟨⊤, inferInstance, inferInstance⟩

/-- Every finite group is virtually abelian, witnessed by the trivial subgroup `⊥`. -/
theorem IsVirtuallyAbelian.of_finite {G : Type*} [Group G] [Finite G] :
    IsVirtuallyAbelian G :=
  ⟨⊥, ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩, inferInstance⟩

/-- Every subgroup `K` of a virtually abelian group `G` is virtually abelian. -/
theorem IsVirtuallyAbelian.subgroup {G : Type*} [Group G] (hG : Group.IsVirtuallyAbelian G)
    (K : Subgroup G) : Group.IsVirtuallyAbelian K := by
  obtain ⟨H, hcomm, hfi⟩ := hG
  have : H.FiniteIndex := hfi
  refine ⟨H.comap K.subtype, ⟨⟨fun x y ↦ ?_⟩⟩, inferInstance⟩
  have hxy := congrArg Subtype.val (hcomm.is_comm.comm ⟨x.val.val, x.property⟩ ⟨y.val.val,
    y.property⟩)
  exact Subtype.ext (Subtype.ext (by simpa only [Subgroup.coe_mul] using hxy))

/-- Virtual abelianity transfers forward along any multiplicative equivalence `e : G ≃* H`. -/
theorem IsVirtuallyAbelian.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Group.IsVirtuallyAbelian G) : Group.IsVirtuallyAbelian H := by
  obtain ⟨K, hcomm, hfi⟩ := hG
  have : K.FiniteIndex := hfi
  refine ⟨K.comap e.symm.toMonoidHom, ⟨⟨fun x y ↦ ?_⟩⟩, inferInstance⟩
  have hxy := congrArg Subtype.val (hcomm.is_comm.comm ⟨e.symm x.val, x.property⟩ ⟨e.symm y.val,
    y.property⟩)
  apply Subtype.ext; apply e.symm.injective
  simpa only [Subgroup.coe_mul, map_mul] using hxy

end Group

/-- Multiplicative equivalences preserve `Group.IsVirtuallyAbelian`. -/
theorem MulEquiv.isVirtuallyAbelian_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsVirtuallyAbelian G ↔ Group.IsVirtuallyAbelian H :=
  ⟨Group.IsVirtuallyAbelian.of_mulEquiv e, Group.IsVirtuallyAbelian.of_mulEquiv e.symm⟩

end VirtuallyAbelian

/-! ### Metabelian Baumslag–Solitar Groups $\mathrm{BS}(1, k)$ -/

section BaumslagSolitarConstruction

namespace BaumslagSolitarOne

/-- The canonical invertible image of `k` in `Localization.Away (k : ℤ)`. -/
noncomputable def scaleUnit (k : ℕ) : (Localization.Away (k : ℤ))ˣ where
  val := (k : Localization.Away (k : ℤ))
  inv := IsLocalization.Away.invSelf (k : ℤ)
  val_inv := by simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (k : ℤ)) (k : ℤ)
  inv_val := by
    rw [mul_comm]
    simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (k : ℤ)) (k : ℤ)

/-- Definitional characterization of `BaumslagSolitarOne.scaleUnit`. -/
lemma scaleUnit_def (k : ℕ) :
    scaleUnit k =
      ⟨(k : Localization.Away (k : ℤ)), IsLocalization.Away.invSelf (k : ℤ),
        by simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (k : ℤ)) (k : ℤ),
        by rw [mul_comm]; simpa using
          IsLocalization.Away.mul_invSelf (S := Localization.Away (k : ℤ)) (k : ℤ)⟩ := rfl

/-- The underlying element of `BaumslagSolitarOne.scaleUnit k` is the cast of `k`. -/
@[simp, grind =]
lemma val_scaleUnit (k : ℕ) :
    ((scaleUnit k : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) =
      (k : Localization.Away (k : ℤ)) := rfl

private def unitMulAut (R : Type*) [CommRing R] : Rˣ →* MulAut (Multiplicative R) where
  toFun u := AddEquiv.toMultiplicative
    { toFun := fun x ↦ (u : R) * x
      invFun := fun x ↦ ((u⁻¹ : Rˣ) : R) * x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc]
      map_add' := fun x y ↦ mul_add (u : R) x y }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

/-- Additive automorphism of `Localization.Away (k : ℤ)` given by multiplication by `k`. -/
noncomputable def scaleAddEquiv (k : ℕ) :
    Localization.Away (k : ℤ) ≃+ Localization.Away (k : ℤ) where
  toFun x := (scaleUnit k : Localization.Away (k : ℤ)) * x
  invFun x := (((scaleUnit k)⁻¹ : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := mul_add (scaleUnit k : Localization.Away (k : ℤ)) x y

/-- Definitional characterization of `BaumslagSolitarOne.scaleAddEquiv`. -/
lemma scaleAddEquiv_def (k : ℕ) :
    scaleAddEquiv k =
      { toFun := fun x ↦ (scaleUnit k : Localization.Away (k : ℤ)) * x
        invFun := fun x ↦
          (((scaleUnit k)⁻¹ : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) * x
        left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
        map_add' := fun x y ↦ mul_add (scaleUnit k : Localization.Away (k : ℤ)) x y } := rfl

/-- Evaluation of `BaumslagSolitarOne.scaleAddEquiv k` multiplies by `k`. -/
@[simp, grind =]
lemma scaleAddEquiv_apply (k : ℕ) (x : Localization.Away (k : ℤ)) :
    scaleAddEquiv k x = (k : Localization.Away (k : ℤ)) * x := rfl

/-- Evaluation of `(BaumslagSolitarOne.scaleAddEquiv k).symm` multiplies by `(scaleUnit k)⁻¹`. -/
@[simp, grind =]
lemma scaleAddEquiv_symm_apply (k : ℕ) (x : Localization.Away (k : ℤ)) :
    (scaleAddEquiv k).symm x =
      (((scaleUnit k)⁻¹ : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) * x := rfl

/-- Multiplicative automorphism of `Multiplicative (Localization.Away (k : ℤ))` induced by
`BaumslagSolitarOne.scaleAddEquiv k`. -/
noncomputable def scaleMulAut (k : ℕ) :
    MulAut (Multiplicative (Localization.Away (k : ℤ))) :=
  AddEquiv.toMultiplicative (scaleAddEquiv k)

/-- Definitional characterization of `BaumslagSolitarOne.scaleMulAut`. -/
lemma scaleMulAut_def (k : ℕ) :
    scaleMulAut k = AddEquiv.toMultiplicative (scaleAddEquiv k) := rfl

/-- Evaluation of `BaumslagSolitarOne.scaleMulAut k` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
lemma scaleMulAut_apply_ofAdd (k : ℕ) (x : Localization.Away (k : ℤ)) :
    scaleMulAut k (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((k : Localization.Away (k : ℤ)) * x) := rfl

/-- Evaluation of `(BaumslagSolitarOne.scaleMulAut k).symm` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
lemma scaleMulAut_symm_apply_ofAdd (k : ℕ) (x : Localization.Away (k : ℤ)) :
    (scaleMulAut k).symm (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd
        ((((scaleUnit k)⁻¹ : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) * x) := rfl

/-- Semidirect-product action of `Multiplicative ℤ` on `Multiplicative (Localization.Away (k : ℤ))`
generated by `BaumslagSolitarOne.scaleMulAut k`. -/
noncomputable def scaleAction (k : ℕ) :
    Multiplicative ℤ →* MulAut (Multiplicative (Localization.Away (k : ℤ))) :=
  zpowersHom _ (scaleMulAut k)

/-- Definitional characterization of `BaumslagSolitarOne.scaleAction`. -/
lemma scaleAction_def (k : ℕ) : scaleAction k = zpowersHom _ (scaleMulAut k) := rfl

/-- The action of `Multiplicative.ofAdd n` under `BaumslagSolitarOne.scaleAction k` multiplies by
`scaleUnit k ^ n`. -/
@[simp, grind =]
lemma scaleAction_apply_ofAdd (k : ℕ) (n : ℤ) (u : Localization.Away (k : ℤ)) :
    scaleAction k (Multiplicative.ofAdd n) (Multiplicative.ofAdd u) =
      Multiplicative.ofAdd
        (((scaleUnit k ^ n : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) * u) := by
  have heq : scaleMulAut k = unitMulAut (Localization.Away (k : ℤ)) (scaleUnit k) := by ext x; rfl
  change ((scaleMulAut k) ^ n) (Multiplicative.ofAdd u) = _
  rw [heq, ← map_zpow]; rfl

end BaumslagSolitarOne

/-- The metabelian Baumslag–Solitar group $\mathrm{BS}(1, k) \cong \mathbb{Z}[1/k] \rtimes_k
\mathbb{Z}$ for a natural number `k`. -/
abbrev BaumslagSolitarOne (k : ℕ) : Type :=
  Multiplicative (Localization.Away (k : ℤ)) ⋊[BaumslagSolitarOne.scaleAction k] Multiplicative ℤ

namespace BaumslagSolitarOne

/-- Base generator $a_k = (1, 0)$ of `BaumslagSolitarOne k`. -/
noncomputable def a (k : ℕ) : BaumslagSolitarOne k :=
  SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- Definitional characterization of `BaumslagSolitarOne.a`. -/
lemma a_def (k : ℕ) : a k = SemidirectProduct.inl (Multiplicative.ofAdd 1) := rfl

/-- Left semidirect-product coordinate of the base generator `BaumslagSolitarOne.a k`. -/
@[simp, grind =] lemma left_a (k : ℕ) :
    (a k).left = Multiplicative.ofAdd (1 : Localization.Away (k : ℤ)) := rfl

/-- Right semidirect-product coordinate of the base generator `BaumslagSolitarOne.a k`. -/
@[simp, grind =] lemma right_a (k : ℕ) : (a k).right = 1 := rfl

/-- Conjugating generator $b_k = (0, 1)$ of `BaumslagSolitarOne k`. -/
noncomputable def b (k : ℕ) : BaumslagSolitarOne k :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Definitional characterization of `BaumslagSolitarOne.b`. -/
lemma b_def (k : ℕ) : b k = SemidirectProduct.inr (Multiplicative.ofAdd 1) := rfl

/-- Left semidirect-product coordinate of the conjugating generator `BaumslagSolitarOne.b k`. -/
@[simp, grind =] lemma left_b (k : ℕ) : (b k).left = 1 := rfl

/-- Right semidirect-product coordinate of the conjugating generator `BaumslagSolitarOne.b k`. -/
@[simp, grind =] lemma right_b (k : ℕ) :
    (b k).right = Multiplicative.ofAdd (1 : ℤ) := rfl

/-- Integer powers of `BaumslagSolitarOne.a k` embed integers into the normal base subgroup. -/
theorem a_zpow (k : ℕ) (m : ℤ) :
    (a k) ^ m = SemidirectProduct.inl (Multiplicative.ofAdd (m : Localization.Away (k : ℤ))) := by
  rw [a_def, ← map_zpow]; congr 1; apply Multiplicative.toAdd.injective; simp

/-- Natural powers of `BaumslagSolitarOne.a k` embed natural numbers into the base subgroup. -/
theorem a_pow (k : ℕ) (m : ℕ) :
    (a k) ^ m = SemidirectProduct.inl (Multiplicative.ofAdd (m : Localization.Away (k : ℤ))) := by
  simpa using a_zpow k (m : ℤ)

/-- Integer powers of `BaumslagSolitarOne.b k` parameterize the right factor `Multiplicative ℤ`. -/
theorem b_zpow (k : ℕ) (n : ℤ) :
    (b k) ^ n = SemidirectProduct.inr (Multiplicative.ofAdd n) := by
  rw [b_def, ← map_zpow]; congr 1; apply Multiplicative.toAdd.injective; simp

/-- Natural powers of `BaumslagSolitarOne.b k`. -/
theorem b_pow (k : ℕ) (n : ℕ) :
    (b k) ^ n = SemidirectProduct.inr (Multiplicative.ofAdd (n : ℤ)) := by
  simpa using b_zpow k (n : ℤ)

/-- Left semidirect-product coordinate of `(BaumslagSolitarOne.b k) ^ n`. -/
@[simp, grind =] lemma left_b_zpow (k : ℕ) (n : ℤ) : ((b k) ^ n).left = 1 := by
  rw [b_zpow, SemidirectProduct.left_inr]

/-- Right semidirect-product coordinate of `(BaumslagSolitarOne.b k) ^ n`. -/
@[simp, grind =] lemma right_b_zpow (k : ℕ) (n : ℤ) :
    ((b k) ^ n).right = Multiplicative.ofAdd n := by
  rw [b_zpow, SemidirectProduct.right_inr]

/-- The map `n ↦ (b k) ^ n` from `ℤ` into `BaumslagSolitarOne k` is injective. -/
theorem injective_b_zpow (k : ℕ) : Function.Injective (fun n : ℤ ↦ (b k) ^ n) := by
  intro m n h
  simpa only [right_b_zpow, toAdd_ofAdd] using
    congrArg (fun g : BaumslagSolitarOne k ↦ Multiplicative.toAdd g.right) h

/-- Conjugation of any base element `SemidirectProduct.inl (Multiplicative.ofAdd u)` by `(b k) ^ n`
scales `u` by `scaleUnit k ^ n`. -/
theorem conj_b_zpow_inl (k : ℕ) (n : ℤ) (u : Localization.Away (k : ℤ)) :
    (b k) ^ n * SemidirectProduct.inl (Multiplicative.ofAdd u) * ((b k) ^ n)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (((scaleUnit k ^ n : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) * u)) := by
  rw [b_zpow, ← map_inv, ← SemidirectProduct.inl_aut, scaleAction_apply_ofAdd]

/-- Defining Baumslag–Solitar relation $b_k a_k b_k^{-1} = a_k^k$ in `BaumslagSolitarOne k`. -/
theorem conj_b_a (k : ℕ) : b k * a k * (b k)⁻¹ = (a k) ^ k := by
  have h := conj_b_zpow_inl k 1 1
  simp only [zpow_one, val_scaleUnit, mul_one] at h
  rw [a_pow k k, a_def, h]

/-- Every `BaumslagSolitarOne k` is nontrivial. -/
instance instNontrivial (k : ℕ) : Nontrivial (BaumslagSolitarOne k) :=
  ⟨⟨b k, 1, fun h ↦ by
    have hr := congrArg (fun g : BaumslagSolitarOne k ↦ Multiplicative.toAdd g.right) h
    simp at hr⟩⟩

/-- Every `BaumslagSolitarOne k` is infinite. -/
instance instInfinite (k : ℕ) : Infinite (BaumslagSolitarOne k) :=
  Infinite.of_injective (fun n : ℤ ↦ (b k) ^ n) (injective_b_zpow k)

/-- Every `BaumslagSolitarOne k` is finitely generated, generated by `{a k, b k}`. -/
instance instFG (k : ℕ) : Group.FG (BaumslagSolitarOne k) := by
  rw [Group.fg_iff]; refine ⟨{a k, b k}, ?_, Set.toFinite _⟩; rw [eq_top_iff]; intro g _
  have ha : a k ∈ Subgroup.closure ({a k, b k} : Set (BaumslagSolitarOne k)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : b k ∈ Subgroup.closure ({a k, b k} : Set (BaumslagSolitarOne k)) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [← SemidirectProduct.inl_left_mul_inr_right g]; refine mul_mem ?_ ?_
  · let u : Localization.Away (k : ℤ) := Multiplicative.toAdd g.left
    obtain ⟨r, m, hrm⟩ := IsLocalization.Away.surj (k : ℤ) u
    have hrm' : u * ((scaleUnit k ^ (r : ℤ) : (Localization.Away (k : ℤ))ˣ) :
        Localization.Away (k : ℤ)) = (m : Localization.Away (k : ℤ)) := by
      simpa [zpow_natCast] using hrm
    have hu : u = (((scaleUnit k ^ (-(r : ℤ)) : (Localization.Away (k : ℤ))ˣ) :
        Localization.Away (k : ℤ)) * (m : Localization.Away (k : ℤ))) := by
      have hunit : ((scaleUnit k ^ (r : ℤ) * scaleUnit k ^ (-(r : ℤ)) :
          (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) = 1 := by
        rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      calc
        u = u * ((scaleUnit k ^ (r : ℤ) * scaleUnit k ^ (-(r : ℤ)) :
              (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) := by rw [hunit, mul_one]
        _ = (((scaleUnit k ^ (-(r : ℤ)) : (Localization.Away (k : ℤ))ˣ) :
              Localization.Away (k : ℤ)) * (m : Localization.Away (k : ℤ))) := by
          rw [Units.val_mul, ← mul_assoc, hrm', mul_comm]
    have hg : g.left = Multiplicative.ofAdd u := rfl
    rw [hg, hu, ← conj_b_zpow_inl, ← a_zpow]
    exact mul_mem (mul_mem (zpow_mem hb _) (zpow_mem ha m)) (inv_mem (zpow_mem hb _))
  · rw [show SemidirectProduct.inr g.right = (b k) ^ (Multiplicative.toAdd g.right) by
      rw [b_zpow, ofAdd_toAdd]]
    exact zpow_mem hb _

/-- Every `BaumslagSolitarOne k` is metabelian, hence solvable. -/
instance instIsSolvable (k : ℕ) : Group.IsSolvable (BaumslagSolitarOne k) :=
  Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.range_inl_eq_ker_rightHom.ge

/-- At `k = 1`, `BaumslagSolitarOne 1` is isomorphic to $\mathbb{Z} \times \mathbb{Z}$, hence
commutative. -/
instance instIsMulCommutativeOne : IsMulCommutative (BaumslagSolitarOne 1) := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have hunit : scaleUnit 1 = 1 := by ext; simp
  have hact (z : Multiplicative ℤ) (u : Multiplicative (Localization.Away (1 : ℤ))) :
      scaleAction 1 z u = u := by
    have hz : z = Multiplicative.ofAdd (Multiplicative.toAdd z) := rfl
    have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := rfl
    rw [hz, hu, scaleAction_apply_ofAdd, hunit, one_zpow, Units.val_one, one_mul]
  ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hact, mul_comm]

/-- `BaumslagSolitarOne 1` is virtually abelian. -/
theorem isVirtuallyAbelian_one : Group.IsVirtuallyAbelian (BaumslagSolitarOne 1) :=
  Group.IsVirtuallyAbelian.of_isMulCommutative

/-- For `1 < k`, the metabelian Baumslag–Solitar group `BaumslagSolitarOne k` is not virtually
abelian. -/
theorem not_isVirtuallyAbelian {k : ℕ} (hk : 1 < k) :
    ¬ Group.IsVirtuallyAbelian (BaumslagSolitarOne k) := by
  rintro ⟨H, hcomm, hfi⟩
  obtain ⟨n, hn, -, hbn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfi.index_ne_zero (b k)
  obtain ⟨m, hm, -, ham⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfi.index_ne_zero (a k)
  have hcomm_elt : (b k) ^ n * (a k) ^ m = (a k) ^ m * (b k) ^ n :=
    congrArg Subtype.val (hcomm.is_comm.comm ⟨(b k) ^ n, hbn⟩ ⟨(a k) ^ m, ham⟩)
  have hconj : (b k) ^ (n : ℤ) * (a k) ^ m * ((b k) ^ (n : ℤ))⁻¹ = (a k) ^ m := by
    simp [zpow_natCast, hcomm_elt]
  rw [a_pow, conj_b_zpow_inl] at hconj
  have halg : algebraMap ℤ (Localization.Away (k : ℤ)) ((k : ℤ) ^ n * (m : ℤ)) =
      algebraMap ℤ (Localization.Away (k : ℤ)) (m : ℤ) := by
    simpa [zpow_natCast] using
      congrArg (fun g : BaumslagSolitarOne k ↦ Multiplicative.toAdd g.left) hconj
  obtain ⟨r, hr⟩ := IsLocalization.Away.exists_of_eq (k : ℤ) halg
  have hnat : k ^ r * (k ^ n * m) = k ^ r * m := by exact_mod_cast hr
  have hpos : 0 < k ^ r * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow hn.ne' hk) hpos
  linarith

/-- Sharp virtual-abelianity characterization: `BaumslagSolitarOne k` (`[NeZero k]`) is virtually
abelian if and only if `k = 1`. -/
theorem isVirtuallyAbelian_iff {k : ℕ} [NeZero k] :
    Group.IsVirtuallyAbelian (BaumslagSolitarOne k) ↔ k = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isVirtuallyAbelian_one⟩
  by_contra hk1; have hk0 : k ≠ 0 := NeZero.ne k
  exact not_isVirtuallyAbelian (by omega) h

end BaumslagSolitarOne

/-- Positive non-vacuity witness: there exists a nontrivial virtually abelian group. -/
theorem exists_nontrivial_isVirtuallyAbelian :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), Group.IsVirtuallyAbelian G :=
  ⟨BaumslagSolitarOne 1, inferInstance, inferInstance, BaumslagSolitarOne.isVirtuallyAbelian_one⟩

/-- Separation witness: there exists a nontrivial finitely generated solvable group that is not
virtually abelian (`BaumslagSolitarOne 2`). -/
theorem exists_fg_solvable_not_isVirtuallyAbelian :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.FG G) (_ : Group.IsSolvable G),
      ¬ Group.IsVirtuallyAbelian G :=
  ⟨BaumslagSolitarOne 2, inferInstance, inferInstance, inferInstance, inferInstance,
    BaumslagSolitarOne.not_isVirtuallyAbelian (by decide)⟩

end BaumslagSolitarConstruction

/-! ### Centralizer, Normal Base, Localization Divisibility, and Oblong Characterizations -/

section AlgebraicCharacterizations

namespace BaumslagSolitarOne

/-- An element `g : BaumslagSolitarOne k` with trivial right component `g.right = 1` lies in
the normal base subgroup `SemidirectProduct.inl`. -/
theorem eq_inl_of_right_eq_one {k : ℕ} {g : BaumslagSolitarOne k} (h : g.right = 1) :
    g = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) :=
  SemidirectProduct.ext rfl (by simp [h])

/-- For `1 < k`, an element `g : BaumslagSolitarOne k` commutes with `b k` iff `g.left = 1`
(cutting out the cyclic centralizer $C_{\mathrm{BS}(1, k)}(b_k) = \langle b_k \rangle$). -/
theorem commute_b_iff_left_eq_one {k : ℕ} (hk : 1 < k)
    (g : BaumslagSolitarOne k) : g * b k = b k * g ↔ g.left = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hl := congrArg (fun x : BaumslagSolitarOne k ↦ Multiplicative.toAdd x.left) h
    let u : Localization.Away (k : ℤ) := Multiplicative.toAdd g.left
    have hu_eq : u = (k : Localization.Away (k : ℤ)) * u := by
      have hg : g.left = Multiplicative.ofAdd u := rfl
      simpa [b_def, SemidirectProduct.mul_left, hg] using hl
    have hzero : algebraMap ℤ (Localization.Away (k : ℤ)) ((k : ℤ) - 1) * u = 0 := by
      simp [sub_mul, one_mul, ← hu_eq]
    have : IsDomain (Localization.Away (k : ℤ)) :=
      Localization.Away.isDomain (Nat.cast_ne_zero.mpr (by omega))
    have hkne : algebraMap ℤ (Localization.Away (k : ℤ)) ((k : ℤ) - 1) ≠ 0 := by
      intro h0
      rw [← map_zero (algebraMap ℤ (Localization.Away (k : ℤ)))] at h0
      obtain ⟨s, hs⟩ := IsLocalization.Away.exists_of_eq (k : ℤ) h0
      have hks : (k : ℤ) ^ s > 0 := pow_pos (by omega) s
      nlinarith [show (k : ℤ) - 1 > 0 by omega]
    exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hzero).resolve_left hkne)
  · have hg : g = SemidirectProduct.inr g.right := by ext <;> simp [h]
    rw [hg, b_def, ← map_mul, ← map_mul, mul_comm]

/-- For `1 < k`, conjugation by `b k` raises `g : BaumslagSolitarOne k` to the `k`-th power if and
only if `g.right = 1` (cutting out the normal base subgroup $\mathbb{Z}[1/k]$). -/
theorem conj_b_eq_pow_iff_right_eq_one {k : ℕ} (hk : 1 < k) (g : BaumslagSolitarOne k) :
    b k * g * (b k)⁻¹ = g ^ k ↔ g.right = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr := congrArg
      (fun x : BaumslagSolitarOne k ↦ Multiplicative.toAdd (SemidirectProduct.rightHom x)) h
    simp only [map_mul, map_inv, map_pow, SemidirectProduct.rightHom_eq_right, right_b,
      toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hr
    have hsub : ((k : ℤ) - 1) * Multiplicative.toAdd g.right = 0 := by linarith
    exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hsub).resolve_left (by omega))
  · have hconj := conj_b_zpow_inl k 1 (Multiplicative.toAdd g.left)
    simp only [zpow_one, val_scaleUnit] at hconj
    rw [eq_inl_of_right_eq_one h, hconj, ← map_pow]; congr 1
    apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]

/-- Commutator identity `[(b k) ^ m, inl u] = inl ((scaleUnit k ^ m - 1) * u)` in
`BaumslagSolitarOne k`. -/
theorem comm_b_zpow_inl (k : ℕ) (m : ℤ) (u : Localization.Away (k : ℤ)) :
    (b k) ^ m * SemidirectProduct.inl (Multiplicative.ofAdd u) * ((b k) ^ m)⁻¹ *
      (SemidirectProduct.inl (Multiplicative.ofAdd u))⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd
        ((((scaleUnit k ^ m : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) - 1) *
          u)) := by
  rw [conj_b_zpow_inl, ← map_inv, ← map_mul]; congr 1; apply Multiplicative.toAdd.injective
  simp; ring

private lemma associated_scaleUnit_zpow_sub_one (k : ℕ) (z : ℤ) :
    Associated
      (((scaleUnit k ^ z : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) - 1)
      (algebraMap ℤ (Localization.Away (k : ℤ)) ((k : ℤ) ^ z.natAbs - 1)) := by
  rcases le_or_gt 0 z with hz | hz
  · refine ⟨1, ?_⟩
    have hval : ((scaleUnit k ^ z : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) =
        (k : Localization.Away (k : ℤ)) ^ z.natAbs := by
      conv_lhs => rw [← Int.natAbs_of_nonneg hz]
      rw [zpow_natCast, Units.val_pow_eq_pow_val, val_scaleUnit]
    rw [Units.val_one, mul_one, hval]; simp
  · have hinv : ((scaleUnit k ^ z : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) *
        ((scaleUnit k ^ z.natAbs : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) =
        1 := by
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_add,
        show z + (z.natAbs : ℤ) = 0 by omega, zpow_zero, Units.val_one]
    refine ⟨-(scaleUnit k ^ z.natAbs), ?_⟩
    rw [Units.val_neg, mul_neg, sub_mul, hinv, one_mul, neg_sub, Units.val_pow_eq_pow_val,
      val_scaleUnit]; simp

private lemma algebraMap_pow_sub_one_dvd_iff {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    algebraMap ℤ (Localization.Away (k : ℤ)) ((k : ℤ) ^ M - 1) ∣
      algebraMap ℤ (Localization.Away (k : ℤ)) ((k : ℤ) ^ N - 1) ↔ M ∣ N := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨r, d, hrd⟩ := IsLocalization.Away.surj (k : ℤ) c
    have halg : algebraMap ℤ (Localization.Away (k : ℤ)) (((k : ℤ) ^ N - 1) * (k : ℤ) ^ r) =
        algebraMap ℤ (Localization.Away (k : ℤ)) (((k : ℤ) ^ M - 1) * d) := by
      rw [map_mul, map_pow, hc, mul_assoc, hrd, ← map_mul]
    obtain ⟨s, hs⟩ := IsLocalization.Away.exists_of_eq (k : ℤ) halg
    have hdvd_mul : ((k : ℤ) ^ M - 1) ∣ (k : ℤ) ^ (s + r) * ((k : ℤ) ^ N - 1) :=
      ⟨(k : ℤ) ^ s * d, by
        calc
          (k : ℤ) ^ (s + r) * ((k : ℤ) ^ N - 1) =
              (k : ℤ) ^ s * (((k : ℤ) ^ N - 1) * (k : ℤ) ^ r) := by rw [pow_add]; ring
          _ = ((k : ℤ) ^ M - 1) * ((k : ℤ) ^ s * d) := by rw [hs]; ring⟩
    rcases eq_or_ne M 0 with rfl | hM0
    · simp only [pow_zero, sub_self, zero_dvd_iff, mul_eq_zero] at hdvd_mul
      have hksr : (k : ℤ) ^ (s + r) ≠ 0 := pow_ne_zero _ (by omega)
      have hkN_nat : k ^ N = 1 := by
        have hkN : (k : ℤ) ^ N = 1 := by linarith [hdvd_mul.resolve_left hksr]
        exact_mod_cast hkN
      have hN0 : N = 0 := by by_contra hN; exact (Nat.one_lt_pow hN hk).ne' hkN_nat
      simp [hN0]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      have hcop_k : IsCoprime ((k : ℤ) ^ M - 1) (k : ℤ) :=
        ⟨-1, (k : ℤ) ^ (M - 1), by
          calc
            (-1 : ℤ) * ((k : ℤ) ^ M - 1) + (k : ℤ) ^ (M - 1) * (k : ℤ) =
                -((k : ℤ) ^ M) + 1 + (k : ℤ) ^ ((M - 1) + 1) := by rw [pow_succ]; ring
            _ = 1 := by rw [Nat.sub_add_cancel hMpos]; ring⟩
      have hdvd : ((k : ℤ) ^ M - 1) ∣ ((k : ℤ) ^ N - 1) :=
        (hcop_k.pow_right (n := s + r)).dvd_of_dvd_mul_left hdvd_mul
      have hdiv_eq : ((k : ℤ) ^ N - 1) =
          ((k : ℤ) ^ (M * (N / M)) - 1) * (k : ℤ) ^ (N % M) + ((k : ℤ) ^ (N % M) - 1) := by
        calc
          (k : ℤ) ^ N - 1 = (k : ℤ) ^ (M * (N / M) + N % M) - 1 := by rw [Nat.div_add_mod N M]
          _ = ((k : ℤ) ^ (M * (N / M)) - 1) * (k : ℤ) ^ (N % M) + ((k : ℤ) ^ (N % M) - 1) := by
            rw [pow_add]; ring
      have hdvd_quot : ((k : ℤ) ^ M - 1) ∣ ((k : ℤ) ^ (M * (N / M)) - 1) * (k : ℤ) ^ (N % M) := by
        rw [pow_mul]
        exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one ((k : ℤ) ^ M) (N / M)) _
      rw [hdiv_eq] at hdvd
      have hdvd_rem : ((k : ℤ) ^ M - 1) ∣ ((k : ℤ) ^ (N % M) - 1) :=
        (dvd_add_right hdvd_quot).mp hdvd
      have hrem_zero : N % M = 0 := by
        by_contra hrem
        have hpos_rem : 0 < (k : ℤ) ^ (N % M) - 1 := by
          have h1z : (1 : ℤ) < (k : ℤ) ^ (N % M) := by exact_mod_cast Nat.one_lt_pow hrem hk
          omega
        have hle := Int.le_of_dvd hpos_rem hdvd_rem
        have hlt_int : (k : ℤ) ^ (N % M) < (k : ℤ) ^ M := by
          exact_mod_cast Nat.pow_lt_pow_right hk (Nat.mod_lt N hMpos)
        omega
      exact Nat.dvd_of_mod_eq_zero hrem_zero
  · subst hq; rw [pow_mul]
    exact map_dvd (algebraMap ℤ (Localization.Away (k : ℤ)))
      (sub_one_dvd_pow_sub_one ((k : ℤ) ^ M) q)

/-- For `1 < k`, `(scaleUnit k ^ m - 1)` divides `(scaleUnit k ^ n - 1)` in
`Localization.Away (k : ℤ)` if and only if `m ∣ n` in `ℤ`. -/
theorem scaleUnit_zpow_sub_one_dvd_iff {k : ℕ} (hk : 1 < k) (m n : ℤ) :
    (((scaleUnit k ^ m : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) - 1) ∣
      (((scaleUnit k ^ n : (Localization.Away (k : ℤ))ˣ) : Localization.Away (k : ℤ)) - 1) ↔
      m ∣ n := by
  rw [(associated_scaleUnit_zpow_sub_one k m).dvd_iff_dvd_left,
    (associated_scaleUnit_zpow_sub_one k n).dvd_iff_dvd_right,
    algebraMap_pow_sub_one_dvd_iff hk, Int.natAbs_dvd_natAbs]

/-- Divisibility characterization of oblong integers: `w = m * (m + 1)` in `ℤ` holds if and only if
`w` is a common multiple of `m` and `m + 1` dividing every common multiple and satisfying
`(2 * m + 1) ∣ (4 * w + 1)`. -/
theorem eq_mul_add_one_iff (m w : ℤ) :
    w = m * (m + 1) ↔
      m ∣ w ∧ (m + 1) ∣ w ∧ (∀ z : ℤ, m ∣ z → (m + 1) ∣ z → w ∣ z) ∧
        (2 * m + 1) ∣ (4 * w + 1) := by
  have hcop : IsCoprime m (m + 1) := ⟨-1, 1, by ring⟩
  refine ⟨fun hw ↦ ?_, fun ⟨hmw, hm1w, hlcm, hodd⟩ ↦ ?_⟩
  · subst hw
    exact ⟨dvd_mul_right m (m + 1), dvd_mul_left (m + 1) m,
      fun z hmz hm1z ↦ hcop.mul_dvd hmz hm1z, ⟨2 * m + 1, by ring⟩⟩
  · have hdvd1 : m * (m + 1) ∣ w := hcop.mul_dvd hmw hm1w
    have hdvd2 : w ∣ m * (m + 1) := hlcm (m * (m + 1)) (dvd_mul_right m _) (dvd_mul_left _ m)
    have habs_eq : w.natAbs = (m * (m + 1)).natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd2) (Int.natAbs_dvd_natAbs.mpr hdvd1)
    rcases Int.natAbs_eq_natAbs_iff.mp habs_eq with hw | hw
    · exact hw
    · have h4w : (4 * w + 1) + (2 * m + 1) * (2 * m + 1) = 2 := by rw [hw]; ring
      have hdvd_two : (2 * m + 1) ∣ (2 : ℤ) := by
        have hdvd_sum := dvd_add hodd ⟨2 * m + 1, rfl⟩
        rwa [h4w] at hdvd_sum
      have habs : (2 * m + 1).natAbs ≤ 2 :=
        Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd_two)
      have hm0 : m = 0 ∨ m = -1 := by omega
      rcases hm0 with rfl | rfl <;> omega

end BaumslagSolitarOne

end AlgebraicCharacterizations
