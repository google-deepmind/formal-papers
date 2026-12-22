module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Special and Extraspecial $p$-Groups, Symplectic Commutator Forms, and Central Products

Philip Hall singled out $p$-groups in which $\Phi(G)$, $[G, G]$, and $Z(G)$ coincide; when
$|Z(G)| = p$ ($p$ prime), commutators $[x, y] = z^{B(\bar{x}, \bar{y})}$ induce a nondegenerate
alternating $(\mathbb{Z} / p\mathbb{Z})$-bilinear form on $G / Z(G)$, forcing even rank $2m$ and
order $p^{2m+1}$ when $G$ is finite. We formalize special and extraspecial $p$-groups, class-$\le 2$
commutator calculus, even dimension of left-separating alternating spaces (complementing
`LinearMap.BilinForm.IsAlt.even_finrank`), the symplectic commutator form, the order-$p^3$
criterion, central products, and positive/negative witnesses.

## Main declarations

* `IsSpecialPGroup`, `isSpecialPGroup_def`, `isSpecialPGroup_iff`, `IsSpecialPGroup.of_mulEquiv`,
  `isSpecialPGroup_congr`, `IsExtraspecialPGroup`, `isExtraspecialPGroup_def`,
  `isExtraspecialPGroup_iff`, `IsExtraspecialPGroup.isSpecialPGroup`,
  `IsExtraspecialPGroup.of_mulEquiv`, `isExtraspecialPGroup_congr`.
* `Group.isNilpotent_of_commutator_le_center`,
  `Group.nilpotencyClass_le_two_of_commutator_le_center`,
  `commutatorElement_mul_left_of_commutator_le_center`,
  `commutatorElement_mul_right_of_commutator_le_center`,
  `commutatorElement_pow_left_of_commutator_le_center`,
  `commutatorElement_pow_right_of_commutator_le_center`,
  `IsPGroup.normal_and_index_eq_prime_of_isCoatom_of_commutator_le_center`,
  `IsPGroup.pow_prime_mem_center`, `IsPGroup.commutatorElement_pow_prime_left_eq_one`,
  `IsPGroup.commutatorElement_pow_prime_eq_one`, `IsPGroup.pow_prime_eq_one_of_mem_center`,
  `IsExtraspecialPGroup.not_isMulCommutative`, `IsExtraspecialPGroup.isNilpotent`,
  `IsExtraspecialPGroup.nilpotencyClass_eq_two`, `IsExtraspecialPGroup.isCyclic_center`,
  `IsExtraspecialPGroup.finite_center`, `IsExtraspecialPGroup.isMulCommutative_quotient_center`,
  `IsExtraspecialPGroup.quotient_center_pow_prime_eq_one`,
  `IsExtraspecialPGroup.exponent_quotient_center`,
  `LinearMap.BilinForm.IsAlt.even_finrank_of_separatingLeft`.
* `IsExtraspecialPGroup.commGroupQuotientCenter`,
  `IsExtraspecialPGroup.moduleZModAdditiveQuotientCenter`,
  `IsExtraspecialPGroup.quotientCenterCommutator`,
  `IsExtraspecialPGroup.quotientCenterCommutator_def`,
  `IsExtraspecialPGroup.coe_quotientCenterCommutator_mk`, `IsExtraspecialPGroup.commutatorForm`,
  `IsExtraspecialPGroup.commutatorForm_def`, `IsExtraspecialPGroup.pow_commutatorForm_val`,
  `IsExtraspecialPGroup.commutatorForm_eq_iff`, `IsExtraspecialPGroup.isAlt_commutatorForm`,
  `IsExtraspecialPGroup.nondegenerate_commutatorForm`, `IsExtraspecialPGroup.even_rank`,
  `IsExtraspecialPGroup.exists_rank_and_natCard`,
  `isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube`.
* `Subgroup.centralProductDiag`, `Subgroup.centralProductDiag_def`,
  `Subgroup.mem_centralProductDiag_iff`, `Subgroup.centralProductDiag_le_center`,
  `Subgroup.normal_centralProductDiag`, `Subgroup.natCard_centralProductDiag`,
  `Group.CentralProduct`, `Group.CentralProduct.mkHom`, `Group.CentralProduct.mkHom_def`,
  `Group.CentralProduct.mkHom_surjective`, `Group.CentralProduct.ker_mkHom`,
  `Group.CentralProduct.inl`, `Group.CentralProduct.inl_def`, `Group.CentralProduct.inl_apply`,
  `Group.CentralProduct.inr`, `Group.CentralProduct.inr_def`, `Group.CentralProduct.inr_apply`,
  `Group.CentralProduct.inl_injective`, `Group.CentralProduct.inr_injective`,
  `Group.CentralProduct.commute_inl_inr`, `Group.CentralProduct.inl_range_sup_inr_range_eq_top`,
  `Group.CentralProduct.inl_coe_eq_inr_theta`, `Group.CentralProduct.inl_range_inf_inr_range`,
  `Group.CentralProduct.natCard_centralProduct_mul_natCard`,
  `Group.CentralProduct.isExtraspecialPGroup`,
  `Group.CentralProduct.natCard_mul_prime_of_isExtraspecialPGroup`,
  `Group.CentralProduct.natCard_of_isExtraspecialPGroup`,
  `Group.CentralProduct.rank_of_isExtraspecialPGroup`.
* `isExtraspecialPGroup_heisenbergGroup_zmod`, `isExtraspecialPGroup_two_dihedralGroup_four`,
  `isExtraspecialPGroup_two_quaternionGroup_two`, `isSpecialPGroup_multiplicative_fin_three_zmod`,
  `not_isExtraspecialPGroup_multiplicative_fin_three_zmod`,
  `isPGroup_multiplicative_zmod_prime_cube`, `not_isSpecialPGroup_multiplicative_zmod_prime_cube`,
  `not_isExtraspecialPGroup_multiplicative_zmod_prime_cube`, `isPGroup_two_dihedralGroup_eight`,
  `not_isMulCommutative_dihedralGroup_eight`, `not_isExtraspecialPGroup_two_dihedralGroup_eight`.

## References

* Peyman Niroomand, Francesco G. Russo, *On the tensor degree of finite groups*, arXiv:1303.1364
  (2013) (source licensed under CC BY 3.0).
-/

public section

open scoped commutatorElement

section Defs

/-- $G$ is a *special $p$-group* if $G$ is a $p$-group and either ($G$ is commutative with
$g^p = 1$ for all $g \in G$) or ($\Phi(G) = [G, G] = Z(G)$). -/
def IsSpecialPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧ ((IsMulCommutative G ∧ ∀ g : G, g ^ p = 1) ∨
    (frattini G = commutator G ∧ commutator G = Subgroup.center G))

/-- Definitional unfolding of `IsSpecialPGroup`. -/
theorem isSpecialPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsSpecialPGroup p G = (IsPGroup p G ∧ ((IsMulCommutative G ∧ ∀ g : G, g ^ p = 1) ∨
      (frattini G = commutator G ∧ commutator G = Subgroup.center G))) := (rfl)

/-- $G$ is *extraspecial* if $G$ is a $p$-group with $\Phi(G) = [G, G] = Z(G)$ and $|Z(G)| = p$. -/
def IsExtraspecialPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧ frattini G = commutator G ∧ commutator G = Subgroup.center G ∧
    Nat.card ↥(Subgroup.center G) = p

/-- Definitional unfolding of `IsExtraspecialPGroup`. -/
theorem isExtraspecialPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsExtraspecialPGroup p G = (IsPGroup p G ∧ frattini G = commutator G ∧
      commutator G = Subgroup.center G ∧ Nat.card ↥(Subgroup.center G) = p) := (rfl)

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Characterization of `IsSpecialPGroup p G` as a $p$-group that is either commutative of
exponent dividing $p$ or satisfies $\Phi(G) = [G, G] = Z(G)$. -/
@[simp, grind =] theorem isSpecialPGroup_iff :
    IsSpecialPGroup p G ↔ IsPGroup p G ∧ ((IsMulCommutative G ∧ ∀ g : G, g ^ p = 1) ∨
      (frattini G = commutator G ∧ commutator G = Subgroup.center G)) := Iff.rfl

/-- Characterization of `IsExtraspecialPGroup p G` as a $p$-group satisfying
$\Phi(G) = [G, G] = Z(G)$ and $|Z(G)| = p$. -/
@[simp, grind =] theorem isExtraspecialPGroup_iff :
    IsExtraspecialPGroup p G ↔ IsPGroup p G ∧ frattini G = commutator G ∧
      commutator G = Subgroup.center G ∧ Nat.card ↥(Subgroup.center G) = p := Iff.rfl

private lemma map_frattini_mulEquiv (e : G ≃* H) : (frattini G).map (e : G →* H) = frattini H :=
  (Subgroup.map_equiv_eq_comap_symm e _).trans e.symm.comapSubgroup.map_radical

private lemma map_commutator_mulEquiv (e : G ≃* H) :
    (commutator G).map (e : G →* H) = commutator H := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ e.surjective]

private lemma map_center_mulEquiv (e : G ≃* H) :
    (Subgroup.center G).map (e : G →* H) = Subgroup.center H := by
  ext y; rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦
    e.injective (by simpa using Subgroup.mem_center_iff.mp hy (e a)), e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩; refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
  calc b * e x = e (e.symm b * x) := by simp
    _ = e (x * e.symm b) := by rw [Subgroup.mem_center_iff.mp hx]
    _ = e x * b := by simp

/-- `IsSpecialPGroup` transfers along multiplicative equivalences. -/
theorem IsSpecialPGroup.of_mulEquiv (hG : IsSpecialPGroup p G) (e : G ≃* H) :
    IsSpecialPGroup p H := by
  refine ⟨hG.1.of_equiv e, hG.2.imp ?_ ?_⟩
  · rintro ⟨hcomm, hpow⟩
    exact ⟨⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
      fun x ↦ e.symm.injective (by rw [map_pow, hpow, map_one])⟩
  · rintro ⟨hΦ, hZ⟩
    exact ⟨by rw [← map_frattini_mulEquiv e, ← map_commutator_mulEquiv e, hΦ],
      by rw [← map_commutator_mulEquiv e, ← map_center_mulEquiv e, hZ]⟩

/-- Multiplicative equivalences preserve `IsSpecialPGroup`. -/
theorem isSpecialPGroup_congr (e : G ≃* H) : IsSpecialPGroup p G ↔ IsSpecialPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every extraspecial $p$-group is a special $p$-group. -/
theorem IsExtraspecialPGroup.isSpecialPGroup (hG : IsExtraspecialPGroup p G) :
    IsSpecialPGroup p G := ⟨hG.1, Or.inr ⟨hG.2.1, hG.2.2.1⟩⟩

/-- `IsExtraspecialPGroup` transfers along multiplicative equivalences. -/
theorem IsExtraspecialPGroup.of_mulEquiv (hG : IsExtraspecialPGroup p G) (e : G ≃* H) :
    IsExtraspecialPGroup p H :=
  ⟨hG.1.of_equiv e, by rw [← map_frattini_mulEquiv e, ← map_commutator_mulEquiv e, hG.2.1],
    by rw [← map_commutator_mulEquiv e, ← map_center_mulEquiv e, hG.2.2.1],
    by rw [← map_center_mulEquiv e,
      ← Nat.card_congr (Subgroup.equivMapOfInjective _ _ e.injective).toEquiv, hG.2.2.2]⟩

/-- Multiplicative equivalences preserve `IsExtraspecialPGroup`. -/
theorem isExtraspecialPGroup_congr (e : G ≃* H) :
    IsExtraspecialPGroup p G ↔ IsExtraspecialPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end Defs

section CommutatorCalculus

variable {G : Type*} [Group G]

private lemma comm_mem_center (hc : commutator G ≤ Subgroup.center G) (x y : G) :
    ⁅x, y⁆ ∈ Subgroup.center G :=
  hc (_root_.commutator_def G ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

private lemma upperCentralSeries_two_eq_top (hc : commutator G ≤ Subgroup.center G) :
    Subgroup.upperCentralSeries G 2 = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro x
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  exact fun y ↦ comm_mem_center hc x y

/-- Any group $G$ whose commutator subgroup lies in its center ($[G, G] \le Z(G)$) is nilpotent. -/
theorem Group.isNilpotent_of_commutator_le_center (hc : commutator G ≤ Subgroup.center G) :
    Group.IsNilpotent G := ⟨2, upperCentralSeries_two_eq_top hc⟩

/-- Any group $G$ satisfying $[G, G] \le Z(G)$ has nilpotency class at most $2$. -/
theorem Group.nilpotencyClass_le_two_of_commutator_le_center
    (hc : commutator G ≤ Subgroup.center G) : Group.nilpotencyClass G ≤ 2 :=
  have := Group.isNilpotent_of_commutator_le_center hc
  Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp (upperCentralSeries_two_eq_top hc)

/-- Left multiplicativity of commutators when $[G, G] \le Z(G)$: $[xy, z] = [x, z][y, z]$. -/
theorem commutatorElement_mul_left_of_commutator_le_center
    (hc : commutator G ≤ Subgroup.center G) (x y z : G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    Subgroup.mem_center_iff.mp (comm_mem_center hc y z) x, mul_inv_cancel_right,
    Subgroup.mem_center_iff.mp (comm_mem_center hc x z) ⁅y, z⁆]

/-- Right multiplicativity of commutators when $[G, G] \le Z(G)$: $[x, yz] = [x, y][x, z]$. -/
theorem commutatorElement_mul_right_of_commutator_le_center
    (hc : commutator G ≤ Subgroup.center G) (x y z : G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y ⁅x, z⁆,
    Subgroup.mem_center_iff.mp (comm_mem_center hc x z) y, ← mul_assoc, mul_inv_cancel_right]

private def commutatorLeftHom (hc : commutator G ≤ Subgroup.center G) (y : G) :
    G →* Subgroup.center G where
  toFun x := ⟨⁅x, y⁆, comm_mem_center hc x y⟩
  map_one' := Subtype.ext (commutatorElement_one_left y)
  map_mul' a b := Subtype.ext (commutatorElement_mul_left_of_commutator_le_center hc a b y)

private def commutatorRightHom (hc : commutator G ≤ Subgroup.center G) (x : G) :
    G →* Subgroup.center G where
  toFun y := ⟨⁅x, y⁆, comm_mem_center hc x y⟩
  map_one' := Subtype.ext (commutatorElement_one_right x)
  map_mul' a b := Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hc x a b)

/-- Left natural-power law for commutators when $[G, G] \le Z(G)$: $[x^n, y] = [x, y]^n$. -/
theorem commutatorElement_pow_left_of_commutator_le_center
    (hc : commutator G ≤ Subgroup.center G) (x y : G) (n : ℕ) : ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n :=
  congrArg Subtype.val ((commutatorLeftHom hc y).map_pow x n)

/-- Right natural-power law for commutators when $[G, G] \le Z(G)$: $[x, y^n] = [x, y]^n$. -/
theorem commutatorElement_pow_right_of_commutator_le_center
    (hc : commutator G ≤ Subgroup.center G) (x y : G) (n : ℕ) : ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n :=
  congrArg Subtype.val ((commutatorRightHom hc x).map_pow y n)

end CommutatorCalculus

namespace IsPGroup
section SpecialLaws

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- In a $p$-group with $[G, G] \le Z(G)$, every coatom $M < G$ is normal of index $p$. -/
theorem normal_and_index_eq_prime_of_isCoatom_of_commutator_le_center (hG : IsPGroup p G)
    (hc : commutator G ≤ Subgroup.center G) {M : Subgroup G} (hM : IsCoatom M) :
    M.Normal ∧ M.index = p :=
  have := Group.isNilpotent_of_commutator_le_center hc
  hG.normal_and_index_eq_prime_of_isCoatom hM

/-- When $\Phi(G) = [G, G] = Z(G)$ in a $p$-group ($p$ prime), $x^p \in Z(G)$ for all $x \in G$. -/
theorem pow_prime_mem_center (hG : IsPGroup p G) (hΦ : frattini G = commutator G)
    (hZ : commutator G = Subgroup.center G) (x : G) : x ^ p ∈ Subgroup.center G := by
  rw [← hZ, ← hΦ, frattini, Order.radical, Subgroup.mem_iInf]; intro M
  rw [Subgroup.mem_iInf]; intro hM
  obtain ⟨_, hMidx⟩ := hG.normal_and_index_eq_prime_of_isCoatom_of_commutator_le_center hZ.le hM
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← M.index_eq_card.symm.trans hMidx]
  exact pow_card_eq_one'

/-- When $\Phi(G) = [G, G] = Z(G)$ in a $p$-group ($p$ prime), $[x^p, y] = 1$. -/
theorem commutatorElement_pow_prime_left_eq_one (hG : IsPGroup p G)
    (hΦ : frattini G = commutator G) (hZ : commutator G = Subgroup.center G) (x y : G) :
    ⁅x ^ p, y⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp (hG.pow_prime_mem_center hΦ hZ x) y).symm

/-- When $\Phi(G) = [G, G] = Z(G)$ in a $p$-group ($p$ prime), $[x, y]^p = 1$. -/
theorem commutatorElement_pow_prime_eq_one (hG : IsPGroup p G) (hΦ : frattini G = commutator G)
    (hZ : commutator G = Subgroup.center G) (x y : G) : ⁅x, y⁆ ^ p = 1 := by
  rw [← commutatorElement_pow_left_of_commutator_le_center hZ.le,
    hG.commutatorElement_pow_prime_left_eq_one hΦ hZ]

/-- When $\Phi(G) = [G, G] = Z(G)$ in a $p$-group ($p$ prime), $z^p = 1$ for all $z \in Z(G)$. -/
theorem pow_prime_eq_one_of_mem_center (hG : IsPGroup p G) (hΦ : frattini G = commutator G)
    (hZ : commutator G = Subgroup.center G) {z : G} (hz : z ∈ Subgroup.center G) : z ^ p = 1 := by
  let P : Subgroup G :=
    { carrier := {w : G | w ∈ Subgroup.center G ∧ w ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow p⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, by
        rw [(Commute.symm (Subgroup.mem_center_iff.mp ha.1 b)).mul_pow, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hle : Subgroup.center G ≤ P := by
    rw [← hZ, _root_.commutator_def, Subgroup.commutator_le]
    exact fun x _ y _ ↦ ⟨comm_mem_center hZ.le x y,
      hG.commutatorElement_pow_prime_eq_one hΦ hZ x y⟩
  exact (hle hz).2

end SpecialLaws
end IsPGroup

namespace IsExtraspecialPGroup
section StructuralLaws

variable {p : ℕ} {G : Type*} [Group G]

/-- Every extraspecial $p$-group is nilpotent. -/
theorem isNilpotent (hG : IsExtraspecialPGroup p G) : Group.IsNilpotent G :=
  Group.isNilpotent_of_commutator_le_center hG.2.2.1.le

/-- In an extraspecial $p$-group, the central quotient $G / Z(G)$ is commutative. -/
theorem isMulCommutative_quotient_center (hG : IsExtraspecialPGroup p G) :
    IsMulCommutative (G ⧸ Subgroup.center G) :=
  (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mpr hG.2.2.1.le

variable [Fact p.Prime]

/-- The center $Z(G)$ of an extraspecial $p$-group ($p$ prime, $G$ not assumed finite) is finite. -/
theorem finite_center (hG : IsExtraspecialPGroup p G) : Finite ↥(Subgroup.center G) :=
  Nat.finite_of_card_ne_zero (hG.2.2.2.trans_ne (Fact.out : p.Prime).ne_zero)

/-- An extraspecial $p$-group ($p$ prime, not assumed finite) is noncommutative. -/
theorem not_isMulCommutative (hG : IsExtraspecialPGroup p G) : ¬ IsMulCommutative G := fun _ ↦ by
  have hbot : commutator G = ⊥ :=
    le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))
  have hcard : Nat.card ↥(Subgroup.center G) = 1 := by rw [← hG.2.2.1, hbot, Subgroup.card_bot]
  exact (Fact.out : p.Prime).ne_one (hG.2.2.2.symm.trans hcard)

/-- An extraspecial $p$-group ($p$ prime, not assumed finite) has exact nilpotency class $2$. -/
theorem nilpotencyClass_eq_two (hG : IsExtraspecialPGroup p G) : Group.nilpotencyClass G = 2 := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hle := Group.nilpotencyClass_le_two_of_commutator_le_center hG.2.2.1.le
  have hnot1 := mt Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hG.not_isMulCommutative
  omega

/-- The center $Z(G)$ of an extraspecial $p$-group ($p$ prime) is cyclic of order $p$. -/
theorem isCyclic_center (hG : IsExtraspecialPGroup p G) : IsCyclic ↥(Subgroup.center G) :=
  isCyclic_of_prime_card hG.2.2.2

/-- Every element of $G / Z(G)$ in an extraspecial $p$-group ($p$ prime) has $p$-th power $1$. -/
theorem quotient_center_pow_prime_eq_one (hG : IsExtraspecialPGroup p G)
    (q : G ⧸ Subgroup.center G) : q ^ p = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact hG.1.pow_prime_mem_center hG.2.1 hG.2.2.1 x

/-- In an extraspecial $p$-group ($p$ prime, not assumed finite), $G / Z(G)$ has exponent $p$. -/
theorem exponent_quotient_center (hG : IsExtraspecialPGroup p G) :
    Monoid.exponent (G ⧸ Subgroup.center G) = p := by
  have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one hG.quotient_center_pow_prime_eq_one
  refine ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left
    fun h1 ↦ hG.not_isMulCommutative ⟨⟨fun a b ↦ ?_⟩⟩
  have ha1 : (a : G ⧸ Subgroup.center G) = 1 := by
    rw [← pow_one (a : G ⧸ Subgroup.center G), ← h1, Monoid.pow_exponent_eq_one]
  exact (Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff a).mp ha1) b).symm

end StructuralLaws
end IsExtraspecialPGroup

namespace LinearMap.BilinForm.IsAlt

/-- Over any field $K$, a finite-dimensional space with a left-separating alternating form has even
dimension. -/
theorem even_finrank_of_separatingLeft {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hAlt : B.IsAlt)
    (hSep : B.SeparatingLeft) : Even (Module.finrank K V) :=
  hAlt.even_finrank (.ofSeparatingLeft hSep)

end LinearMap.BilinForm.IsAlt

namespace IsExtraspecialPGroup
section SymplecticCommutatorForm

variable {p : ℕ} {G : Type*} [Group G]

/-- Canonical `CommGroup` structure on $G / Z(G)$ for an extraspecial $p$-group $G$. -/
@[instance_reducible] def commGroupQuotientCenter (hG : IsExtraspecialPGroup p G) :
    CommGroup (G ⧸ Subgroup.center G) where
  mul_comm := have := hG.isMulCommutative_quotient_center; mul_comm'

/-- Canonical `(ZMod p)`-module structure on `Additive (G ⧸ Subgroup.center G)` ($p$ prime). -/
@[instance_reducible]
def moduleZModAdditiveQuotientCenter [Fact p.Prime] (hG : IsExtraspecialPGroup p G) :
    let _ := hG.commGroupQuotientCenter; Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := hG.commGroupQuotientCenter
  AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hG.quotient_center_pow_prime_eq_one, ofMul_one]

/-- Well-defined central commutator map $(G / Z(G)) \times (G / Z(G)) \to Z(G)$. -/
def quotientCenterCommutator (hG : IsExtraspecialPGroup p G) :
    G ⧸ Subgroup.center G → G ⧸ Subgroup.center G → ↥(Subgroup.center G) :=
  Quotient.lift₂ (fun x y : G ↦ ⟨⁅x, y⁆, comm_mem_center hG.2.2.1.le x y⟩) fun x₁ y₁ x₂ y₂ hx hy ↦
    Subtype.ext <| (TauCeti.commutatorElement_mul_mul_of_mem_center
      (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy)).symm.trans <|
      by rw [mul_inv_cancel_left, mul_inv_cancel_left]

/-- Defining equation for `IsExtraspecialPGroup.quotientCenterCommutator` on cosets in $Z(G)$. -/
theorem quotientCenterCommutator_def (hG : IsExtraspecialPGroup p G) (x y : G) :
    hG.quotientCenterCommutator (x : G ⧸ Subgroup.center G) (y : G ⧸ Subgroup.center G) =
      ⟨⁅x, y⁆, (isExtraspecialPGroup_iff.mp hG).2.2.1.le (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩ := (rfl)

/-- The underlying group element of `hG.quotientCenterCommutator` evaluated on cosets `x` and `y`
is the commutator `⁅x, y⁆`. -/
@[simp, grind =] theorem coe_quotientCenterCommutator_mk (hG : IsExtraspecialPGroup p G) (x y : G) :
    ((hG.quotientCenterCommutator (x : G ⧸ Subgroup.center G)
      (y : G ⧸ Subgroup.center G) : Subgroup.center G) : G) = ⁅x, y⁆ := (rfl)

variable [Fact p.Prime]

private lemma orderOf_center_generator (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) : orderOf (⟨z, hz⟩ : Subgroup.center G) = p :=
  (Subgroup.orderOf_coe ⟨z, hz⟩).symm.trans <|
    orderOf_eq_prime (hG.1.pow_prime_eq_one_of_mem_center hG.2.1 hG.2.2.1 hz) hz1

private lemma mem_zpowers_center_generator (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) (w : Subgroup.center G) :
    w ∈ Subgroup.zpowers (⟨z, hz⟩ : Subgroup.center G) := by
  have := hG.finite_center
  have htop : Subgroup.zpowers (⟨z, hz⟩ : Subgroup.center G) = ⊤ := Subgroup.eq_top_of_card_eq _ <|
    by rw [Nat.card_zpowers, hG.orderOf_center_generator hz hz1, hG.2.2.2]
  exact htop.symm ▸ Subgroup.mem_top w

private noncomputable def centerLogAddHom (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) : Additive ↥(Subgroup.center G) →+ ZMod p :=
  let _ := hG.finite_center
  let fMul : ↥(Subgroup.center G) →* Multiplicative (ZMod p) :=
    { toFun := fun w ↦ Multiplicative.ofAdd (TauCeti.cyclicLog (⟨z, hz⟩ : Subgroup.center G)
        (hG.mem_zpowers_center_generator hz hz1) w : ZMod p)
      map_one' := by
        rw [show (1 : Subgroup.center G) = (⟨z, hz⟩ : Subgroup.center G) ^ 0 from (pow_zero _).symm,
          TauCeti.cyclicLog_pow, Nat.zero_mod, Nat.cast_zero, ofAdd_zero]
      map_mul' := fun a b ↦ by
        rw [TauCeti.cyclicLog_mul, hG.orderOf_center_generator hz hz1, ZMod.natCast_mod,
          Nat.cast_add, ofAdd_add] }
  (AddEquiv.additiveMultiplicative (ZMod p)).toAddMonoidHom.comp fMul.toAdditive

/-- Symplectic commutator `(ZMod p)`-bilinear form on `Additive (G ⧸ Subgroup.center G)` for
$z \in Z(G) \setminus \{1\}$, characterized by $z^{B(\bar{x}, \bar{y})} = [x, y]$. -/
noncomputable def commutatorForm (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter
    LinearMap.BilinForm (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter
  let log := hG.centerLogAddHom hz hz1; let qc := hG.quotientCenterCommutator
  have hsmul : ∀ (c : ZMod p) (u : Additive (G ⧸ Subgroup.center G)),
      Additive.toMul (c • u) = (Additive.toMul u) ^ c.val := fun c u ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact toMul_nsmul c.val u
  LinearMap.mk₂ (ZMod p) (fun u v ↦ log (Additive.ofMul (qc u.toMul v.toMul)))
    (fun u₁ u₂ v ↦ by
      rw [toMul_add, show qc (u₁.toMul * u₂.toMul) v.toMul = qc u₁.toMul v.toMul *
        qc u₂.toMul v.toMul from Quotient.inductionOn₃ u₁.toMul u₂.toMul v.toMul fun x₁ x₂ y ↦
          Subtype.ext (commutatorElement_mul_left_of_commutator_le_center hG.2.2.1.le x₁ x₂ y),
        ofMul_mul, map_add])
    (fun c u v ↦ by
      rw [hsmul, show qc (u.toMul ^ c.val) v.toMul = qc u.toMul v.toMul ^ c.val from
        Quotient.inductionOn₂ u.toMul v.toMul fun x y ↦ Subtype.ext
          (commutatorElement_pow_left_of_commutator_le_center hG.2.2.1.le x y c.val),
        ofMul_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      rw [toMul_add, show qc u.toMul (v₁.toMul * v₂.toMul) = qc u.toMul v₁.toMul *
        qc u.toMul v₂.toMul from Quotient.inductionOn₃ u.toMul v₁.toMul v₂.toMul fun x y₁ y₂ ↦
          Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hG.2.2.1.le x y₁ y₂),
        ofMul_mul, map_add])
    (fun c u v ↦ by
      rw [hsmul, show qc u.toMul (v.toMul ^ c.val) = qc u.toMul v.toMul ^ c.val from
        Quotient.inductionOn₂ u.toMul v.toMul fun x y ↦ Subtype.ext
          (commutatorElement_pow_right_of_commutator_le_center hG.2.2.1.le x y c.val),
        ofMul_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul])

/-- Evaluation formula for `IsExtraspecialPGroup.commutatorForm` via `TauCeti.cyclicLog`. -/
theorem commutatorForm_def (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) (u v : Additive (G ⧸ Subgroup.center G)) :
    have := hG.finite_center
    ∃ hg : ∀ w : Subgroup.center G, w ∈ Subgroup.zpowers (⟨z, hz⟩ : Subgroup.center G),
      hG.commutatorForm hz hz1 u v = (TauCeti.cyclicLog (⟨z, hz⟩ : Subgroup.center G) hg
        (hG.quotientCenterCommutator (Additive.toMul u) (Additive.toMul v)) : ZMod p) :=
  ⟨hG.mem_zpowers_center_generator hz hz1, rfl⟩

/-- Raising the chosen nontrivial central generator $z$ to `hG.commutatorForm hz hz1` on cosets
of $x$ and $y$ recovers the commutator $[x, y]$. -/
@[simp, grind =] theorem pow_commutatorForm_val (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) (x y : G) :
    z ^ (hG.commutatorForm hz hz1 (Additive.ofMul (x : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G))).val = ⁅x, y⁆ := by
  have := hG.finite_center
  let hg := hG.mem_zpowers_center_generator hz hz1; let w := hG.quotientCenterCommutator ↑x ↑y
  change z ^ ((TauCeti.cyclicLog (⟨z, hz⟩ : Subgroup.center G) hg w : ZMod p)).val = ⁅x, y⁆
  have hlt : TauCeti.cyclicLog (⟨z, hz⟩ : Subgroup.center G) hg w < p := by
    simpa [hG.orderOf_center_generator hz hz1] using
      TauCeti.cyclicLog_lt (⟨z, hz⟩ : Subgroup.center G) hg w
  rw [ZMod.val_natCast_of_lt hlt]
  exact congrArg Subtype.val (TauCeti.pow_cyclicLog (⟨z, hz⟩ : Subgroup.center G) hg w)

/-- $B(\bar{x}, \bar{y}) = c$ in $\mathbb{Z} / p\mathbb{Z}$ iff $[x, y] = z^{c.\mathrm{val}}$. -/
theorem commutatorForm_eq_iff (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) (x y : G) (c : ZMod p) :
    hG.commutatorForm hz hz1 (Additive.ofMul (x : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G)) = c ↔ ⁅x, y⁆ = z ^ c.val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun h ↦ by rw [← h, hG.pow_commutatorForm_val hz hz1], fun h ↦ ?_⟩
  have hpow := (hG.pow_commutatorForm_val hz hz1 x y).trans h
  have hord : orderOf z = p := (Subgroup.orderOf_coe (⟨z, hz⟩ : Subgroup.center G)).trans
    (hG.orderOf_center_generator hz hz1)
  have hmod := pow_eq_pow_iff_modEq.mp hpow
  rw [Nat.ModEq, hord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt c)] at hmod
  exact ZMod.val_injective p hmod

/-- The commutator form `hG.commutatorForm hz hz1` is alternating. -/
theorem isAlt_commutatorForm (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter
    (hG.commutatorForm hz hz1).IsAlt := by
  dsimp only; intro u; obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
  rw [(ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm),
    hG.commutatorForm_eq_iff hz hz1, commutatorElement_self, ZMod.val_zero, pow_zero]

/-- The commutator form `hG.commutatorForm hz hz1` is nondegenerate without finiteness on $G$. -/
theorem nondegenerate_commutatorForm (hG : IsExtraspecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter
    (hG.commutatorForm hz hz1).Nondegenerate := by
  dsimp only; let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter
  have hAlt := hG.isAlt_commutatorForm hz hz1
  have hSep : (hG.commutatorForm hz hz1).SeparatingLeft := fun u hu ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
    have hu_eq : u = Additive.ofMul (x : G ⧸ Subgroup.center G) :=
      (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)
    have hxc : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y ↦ by
      have hy := hu (Additive.ofMul (y : G ⧸ Subgroup.center G))
      rw [hu_eq, hG.commutatorForm_eq_iff hz hz1, ZMod.val_zero, pow_zero] at hy
      exact (commutatorElement_eq_one_iff_mul_comm.mp hy).symm
    rw [hu_eq, (QuotientGroup.eq_one_iff x).mpr hxc, ofMul_one]
  exact ⟨hSep, fun v hv ↦ hSep v fun u ↦ hAlt.isRefl u v (hv u)⟩

end SymplecticCommutatorForm

section FiniteOrderAndRank

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

private lemma natCard_eq_pow_rank_succ (hG : IsExtraspecialPGroup p G) :
    Nat.card G = p ^ (Group.rank G + 1) := by
  rw [← (frattini G).card_mul_index, hG.1.index_frattini_eq_pow_rank,
    hG.2.1.trans hG.2.2.1, hG.2.2.2, mul_comm, ← pow_succ]

/-- Every finite extraspecial $p$-group ($p$ prime) has even generator rank `Group.rank G`. -/
theorem even_rank (hG : IsExtraspecialPGroup p G) : Even (Group.rank G) := by
  have hp : p.Prime := Fact.out
  let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter
  have : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hG.2.2.2.symm ▸ hp.one_lt)
  obtain ⟨z₀, hz₀⟩ := exists_ne (1 : Subgroup.center G)
  have hz1 : (z₀ : G) ≠ 1 := fun h ↦ hz₀ (Subtype.ext h)
  have heven := (hG.isAlt_commutatorForm z₀.property hz1).even_finrank
    (hG.nondegenerate_commutatorForm z₀.property hz1)
  have hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ Group.rank G :=
    (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq (hG.2.1.trans hG.2.2.1)).symm.toEquiv).trans
      hG.1.natCard_quotient_frattini_eq_pow_rank
  have hcardV : Nat.card (G ⧸ Subgroup.center G) =
      p ^ Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
    rw [← Nat.card_congr Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rwa [Nat.pow_right_injective hp.two_le (hcardQ.symm.trans hcardV)]

/-- Finite extraspecial $p$-groups ($p$ prime) have rank $2m$, $|G / Z(G)| = p^{2m}$, and
$|G| = p^{2m+1}$ for some $m \ge 1$. -/
theorem exists_rank_and_natCard (hG : IsExtraspecialPGroup p G) :
    ∃ m ≥ 1, Group.rank G = 2 * m ∧ Nat.card (G ⧸ Subgroup.center G) = p ^ (2 * m) ∧
      Nat.card G = p ^ (2 * m + 1) := by
  obtain ⟨m, hm⟩ := hG.even_rank
  have hrank : Group.rank G = 2 * m := by omega
  have hm1 : 1 ≤ m := by
    by_contra hm0; have hcyc : IsCyclic G := Group.isCyclic_iff_rank_le_one.mpr (by omega)
    exact hG.not_isMulCommutative ⟨⟨(IsCyclic.commGroup (α := G)).mul_comm⟩⟩
  have hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 * m) := by
    rw [← hrank,
      ← Nat.card_congr (QuotientGroup.quotientMulEquivOfEq (hG.2.1.trans hG.2.2.1)).toEquiv]
    exact hG.1.natCard_quotient_frattini_eq_pow_rank
  exact ⟨m, hm1, hrank, hcardQ, hrank ▸ hG.natCard_eq_pow_rank_succ⟩

end FiniteOrderAndRank
end IsExtraspecialPGroup

section PrimeCube

/-- For prime $p$, a group of order $p^3$ is extraspecial if and only if it is noncommutative. -/
theorem isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) :
    IsExtraspecialPGroup p G ↔ ¬ IsMulCommutative G := by
  refine ⟨fun hG ↦ hG.not_isMulCommutative, fun hnc ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨c, hc_pos, hc_card⟩ := IsPGroup.card_center_eq_prime_pow hcard (by decide)
  have hq_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  rw [hcard, hc_card] at hq_mul
  have hc_le : c ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ⟨Nat.card (G ⧸ Subgroup.center G), by rw [hq_mul, mul_comm]⟩
  have hnot_qcyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦ hnc <|
    (QuotientGroup.mk' (Subgroup.center G)).isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.ker_mk' _).le
  have hc1 : c = 1 := by
    interval_cases c
    · rfl
    · exact False.elim <| hnot_qcyc <| isCyclic_of_prime_card <|
        Nat.mul_right_cancel (pow_pos hp.pos 2) (hq_mul.symm.trans (by ring))
    · have : Subsingleton (G ⧸ Subgroup.center G) := Finite.card_le_one_iff_subsingleton.mp
        (Nat.mul_right_cancel (pow_pos hp.pos 3) (hq_mul.symm.trans (one_mul _).symm)).le
      exact False.elim (hnot_qcyc inferInstance)
  have hZ_card : Nat.card ↥(Subgroup.center G) = p := by simpa [hc1] using hc_card
  have hcomm_le_Z : commutator G ≤ Subgroup.center G := by
    have htop := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
      (IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (by decide : 2 ≤ 3) hcard)
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro x _ y _
    have hxy := (Subgroup.mem_upperCentralSeries_succ_iff.mp (htop.symm ▸ Subgroup.mem_top x)) y
    rwa [Subgroup.upperCentralSeries_one] at hxy
  have hcomm_ne_bot : commutator G ≠ ⊥ := fun hbot ↦ hnc ⟨⟨fun a b ↦
    commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp
      (hbot ▸ _root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))⟩⟩
  have hcomm_card : Nat.card ↥(commutator G) = p :=
    (hp.eq_one_or_self_of_dvd _ (hZ_card ▸ Subgroup.card_dvd_of_le hcomm_le_Z)).resolve_left
      fun h1 ↦ hcomm_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
  have hcomm_eq_Z : commutator G = Subgroup.center G :=
    Subgroup.eq_of_le_of_card_ge hcomm_le_Z (hZ_card.trans hcomm_card.symm).le
  have hidx_gt : p < (frattini G).index := not_le.mp
    (mt hG.isCyclic_iff_index_frattini_le.mpr fun _ ↦ hnc ⟨⟨(IsCyclic.commGroup).mul_comm⟩⟩)
  have hfrat_mul := (frattini G).card_mul_index; rw [hcard] at hfrat_mul
  obtain ⟨r, -, hidx_pow⟩ := (Nat.dvd_prime_pow hp).mp
    ⟨Nat.card ↥(frattini G), by rw [← hfrat_mul, mul_comm]⟩
  have hr2 : p ^ 2 ≤ (frattini G).index := hidx_pow ▸ Nat.pow_le_pow_right hp.pos (by
    by_contra hr1; have h := Nat.pow_le_pow_right hp.pos (by omega : r ≤ 1)
    rw [← hidx_pow, pow_one] at h; omega)
  have hfrat_card_le : Nat.card ↥(frattini G) ≤ p := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ hr2).trans_eq (hfrat_mul.trans (by ring))) (pow_pos hp.pos 2)
  exact ⟨hG, (Subgroup.eq_of_le_of_card_ge hG.commutator_le_frattini
    (hfrat_card_le.trans_eq hcomm_card.symm)).symm, hcomm_eq_Z, hZ_card⟩

end PrimeCube

namespace Subgroup
section CentralProductDiag

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}

private def centralProductDiagHom (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) : Z₁ →* G₁ × G₂ :=
  let invCenter₂ : ↥(Subgroup.center G₂) →* ↥(Subgroup.center G₂) :=
    { toFun := Inv.inv, map_one' := inv_one
      map_mul' := fun a b ↦ Subtype.ext <| by
        rw [Subgroup.coe_inv, Subgroup.coe_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv,
          Subgroup.coe_inv, ← Subgroup.mem_center_iff.mp (inv_mem b.property) (a : G₂)⁻¹] }
  ((Subgroup.center G₁).subtype.comp (Subgroup.inclusion hZ₁)).prod
    (((Subgroup.center G₂).subtype.comp invCenter₂).comp
      ((Subgroup.inclusion hZ₂).comp θ.toMonoidHom))

/-- Anti-diagonal central subgroup $\Delta_\theta = \{(z, \theta(z)^{-1}) \mid z \in Z_1\}$. -/
def centralProductDiag (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) : Subgroup (G₁ × G₂) := (centralProductDiagHom hZ₁ hZ₂ θ).range

/-- Definitional set-carrier unfolding of `Subgroup.centralProductDiag`. -/
theorem centralProductDiag_def (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) : (centralProductDiag hZ₁ hZ₂ θ : Set (G₁ × G₂)) =
      {x | ∃ z : Z₁, ((z : G₁), ((θ z : G₂))⁻¹) = x} := (rfl)

/-- Membership characterization for `Subgroup.centralProductDiag`: an element of $G_1 \times G_2$
belongs to $\Delta_\theta$ if and only if it has the form $(z, \theta(z)^{-1})$ for some
$z \in Z_1$. -/
@[simp, grind =]
theorem mem_centralProductDiag_iff {hZ₁ : Z₁ ≤ Subgroup.center G₁} {hZ₂ : Z₂ ≤ Subgroup.center G₂}
    {θ : Z₁ ≃* Z₂} {x : G₁ × G₂} :
    x ∈ centralProductDiag hZ₁ hZ₂ θ ↔ ∃ z : Z₁, ((z : G₁), ((θ z : G₂))⁻¹) = x := Iff.rfl

/-- `Subgroup.centralProductDiag` is contained in $Z(G_1 \times G_2)$. -/
theorem centralProductDiag_le_center (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) :
    centralProductDiag hZ₁ hZ₂ θ ≤ Subgroup.center (G₁ × G₂) := by
  rintro _ ⟨z, rfl⟩; rw [Subgroup.mem_center_iff]; rintro ⟨g₁, g₂⟩
  exact Prod.ext (Subgroup.mem_center_iff.mp (hZ₁ z.property) g₁)
    (Subgroup.mem_center_iff.mp (inv_mem (hZ₂ (θ z).property)) g₂)

/-- `Subgroup.centralProductDiag` is normal in $G_1 \times G_2$. -/
instance normal_centralProductDiag (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) : (centralProductDiag hZ₁ hZ₂ θ).Normal :=
  Subgroup.normal_of_le_center (centralProductDiag_le_center hZ₁ hZ₂ θ)

/-- Unconditional natural-cardinality equality $|\Delta_\theta| = |Z_1|$. -/
theorem natCard_centralProductDiag (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) :
    Nat.card ↥(centralProductDiag hZ₁ hZ₂ θ) = Nat.card Z₁ := by
  have hinj : Function.Injective (centralProductDiagHom hZ₁ hZ₂ θ) :=
    fun z₁ z₂ h ↦ Subtype.ext (congrArg Prod.fst h)
  rw [centralProductDiag, MonoidHom.range_eq_map,
    ← Nat.card_congr (Subgroup.equivMapOfInjective ⊤ _ hinj).toEquiv, Subgroup.card_top]

end CentralProductDiag
end Subgroup

namespace Group

/-- Central product $G_1 \circ_\theta G_2 = (G_1 \times G_2) / \Delta_\theta$ along central
subgroups $Z_1 \le Z(G_1)$, $Z_2 \le Z(G_2)$ and $\theta : Z_1 \simeq_* Z_2$. -/
@[expose] def CentralProduct {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁}
    {Z₂ : Subgroup G₂} (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) : Type _ := (G₁ × G₂) ⧸ Subgroup.centralProductDiag hZ₁ hZ₂ θ

namespace CentralProduct
section General

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
  (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)

/-- Group structure on `Group.CentralProduct hZ₁ hZ₂ θ`. -/
instance instGroup : Group (CentralProduct hZ₁ hZ₂ θ) :=
  inferInstanceAs (Group ((G₁ × G₂) ⧸ Subgroup.centralProductDiag hZ₁ hZ₂ θ))

/-- `Group.CentralProduct hZ₁ hZ₂ θ` is finite whenever $G_1$ and $G_2$ are finite. -/
instance instFinite [Finite G₁] [Finite G₂] : Finite (CentralProduct hZ₁ hZ₂ θ) :=
  inferInstanceAs (Finite ((G₁ × G₂) ⧸ Subgroup.centralProductDiag hZ₁ hZ₂ θ))

/-- Canonical quotient homomorphism $\pi : G_1 \times G_2 \to G_1 \circ_\theta G_2$. -/
def mkHom : G₁ × G₂ →* CentralProduct hZ₁ hZ₂ θ :=
  QuotientGroup.mk' (Subgroup.centralProductDiag hZ₁ hZ₂ θ)

/-- Definitional unfolding of `Group.CentralProduct.mkHom`. -/
theorem mkHom_def :
    mkHom hZ₁ hZ₂ θ = QuotientGroup.mk' (Subgroup.centralProductDiag hZ₁ hZ₂ θ) := (rfl)

/-- `Group.CentralProduct.mkHom` is surjective. -/
theorem mkHom_surjective : Function.Surjective (mkHom hZ₁ hZ₂ θ) :=
  QuotientGroup.mk'_surjective (Subgroup.centralProductDiag hZ₁ hZ₂ θ)

/-- The kernel of `Group.CentralProduct.mkHom` is `Subgroup.centralProductDiag`. -/
@[simp] theorem ker_mkHom : (mkHom hZ₁ hZ₂ θ).ker = Subgroup.centralProductDiag hZ₁ hZ₂ θ :=
  QuotientGroup.ker_mk' (Subgroup.centralProductDiag hZ₁ hZ₂ θ)

/-- Canonical left factor homomorphism $\iota_1 : G_1 \to G_1 \circ_\theta G_2$. -/
def inl : G₁ →* CentralProduct hZ₁ hZ₂ θ := (mkHom hZ₁ hZ₂ θ).comp (MonoidHom.inl G₁ G₂)

/-- Definitional unfolding of `Group.CentralProduct.inl`. -/
theorem inl_def : inl hZ₁ hZ₂ θ = (mkHom hZ₁ hZ₂ θ).comp (MonoidHom.inl G₁ G₂) := (rfl)

/-- Pointwise evaluation of `Group.CentralProduct.inl` as `mkHom (g₁, 1)`. -/
@[simp, grind =] theorem inl_apply (g₁ : G₁) : inl hZ₁ hZ₂ θ g₁ = mkHom hZ₁ hZ₂ θ (g₁, 1) := (rfl)

/-- Canonical right factor homomorphism $\iota_2 : G_2 \to G_1 \circ_\theta G_2$. -/
def inr : G₂ →* CentralProduct hZ₁ hZ₂ θ := (mkHom hZ₁ hZ₂ θ).comp (MonoidHom.inr G₁ G₂)

/-- Definitional unfolding of `Group.CentralProduct.inr`. -/
theorem inr_def : inr hZ₁ hZ₂ θ = (mkHom hZ₁ hZ₂ θ).comp (MonoidHom.inr G₁ G₂) := (rfl)

/-- Pointwise evaluation of `Group.CentralProduct.inr` as `mkHom (1, g₂)`. -/
@[simp, grind =] theorem inr_apply (g₂ : G₂) : inr hZ₁ hZ₂ θ g₂ = mkHom hZ₁ hZ₂ θ (1, g₂) := (rfl)

private lemma mkHom_prod (g₁ : G₁) (g₂ : G₂) :
    mkHom hZ₁ hZ₂ θ (g₁, g₂) = inl hZ₁ hZ₂ θ g₁ * inr hZ₁ hZ₂ θ g₂ := by
  rw [inl_apply, inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- The canonical homomorphism $\iota_1 : G_1 \to G_1 \circ_\theta G_2$ is injective. -/
theorem inl_injective : Function.Injective (inl hZ₁ hZ₂ θ) := by
  rw [injective_iff_map_eq_one]; intro g₁ hg₁
  have hmem : (g₁, (1 : G₂)) ∈ Subgroup.centralProductDiag hZ₁ hZ₂ θ := by
    rwa [← ker_mkHom, MonoidHom.mem_ker, ← inl_apply]
  obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hmem
  have hz1 : (z : G₁) = g₁ := congrArg Prod.fst hz
  have hθ1 : θ z = 1 := Subtype.ext (inv_eq_one.mp (congrArg Prod.snd hz))
  rw [← hz1, θ.injective (hθ1.trans (map_one θ).symm), OneMemClass.coe_one]

/-- The canonical homomorphism $\iota_2 : G_2 \to G_1 \circ_\theta G_2$ is injective. -/
theorem inr_injective : Function.Injective (inr hZ₁ hZ₂ θ) := by
  rw [injective_iff_map_eq_one]; intro g₂ hg₂
  have hmem : ((1 : G₁), g₂) ∈ Subgroup.centralProductDiag hZ₁ hZ₂ θ := by
    rwa [← ker_mkHom, MonoidHom.mem_ker, ← inr_apply]
  obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hmem
  have hθz : ((θ z : G₂))⁻¹ = g₂ := congrArg Prod.snd hz
  have hz1 : z = 1 := Subtype.ext (congrArg Prod.fst hz)
  rw [← hθz, hz1, map_one, OneMemClass.coe_one, inv_one]

/-- Elements from $\iota_1(G_1)$ and $\iota_2(G_2)$ commute elementwise. -/
theorem commute_inl_inr (g₁ : G₁) (g₂ : G₂) : Commute (inl hZ₁ hZ₂ θ g₁) (inr hZ₁ hZ₂ θ g₂) :=
  (show Commute ((g₁, (1 : G₂))) ((1 : G₁), g₂) by ext <;> simp).map (mkHom hZ₁ hZ₂ θ)

/-- The canonical images $\iota_1(G_1)$ and $\iota_2(G_2)$ generate $G_1 \circ_\theta G_2$. -/
theorem inl_range_sup_inr_range_eq_top : (inl hZ₁ hZ₂ θ).range ⊔ (inr hZ₁ hZ₂ θ).range = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro q; obtain ⟨⟨g₁, g₂⟩, rfl⟩ := mkHom_surjective hZ₁ hZ₂ θ q
  exact mkHom_prod hZ₁ hZ₂ θ g₁ g₂ ▸ Subgroup.mul_mem_sup ⟨g₁, rfl⟩ ⟨g₂, rfl⟩

/-- The canonical embeddings identify $z \in Z_1$ with $\theta(z) \in Z_2$. -/
theorem inl_coe_eq_inr_theta (z : Z₁) : inl hZ₁ hZ₂ θ (z : G₁) = inr hZ₁ hZ₂ θ (θ z : G₂) := by
  apply eq_of_mul_inv_eq_one
  rw [inl_apply, inr_apply, ← map_inv, ← map_mul, Prod.inv_mk, inv_one, Prod.mk_mul_mk, mul_one,
    one_mul, ← MonoidHom.mem_ker, ker_mkHom]
  exact ⟨z, rfl⟩

/-- The intersection $\iota_1(G_1) \cap \iota_2(G_2)$ equals $\iota_1(Z_1)$. -/
theorem inl_range_inf_inr_range :
    (inl hZ₁ hZ₂ θ).range ⊓ (inr hZ₁ hZ₂ θ).range = Z₁.map (inl hZ₁ hZ₂ θ) := by
  refine le_antisymm ?_ (by
    rintro _ ⟨g₁, hg₁, rfl⟩
    exact ⟨⟨g₁, rfl⟩, ⟨θ ⟨g₁, hg₁⟩, (inl_coe_eq_inr_theta hZ₁ hZ₂ θ ⟨g₁, hg₁⟩).symm⟩⟩)
  rintro q ⟨⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
  have hker : (g₁, g₂⁻¹) ∈ Subgroup.centralProductDiag hZ₁ hZ₂ θ := by
    rw [← ker_mkHom, MonoidHom.mem_ker]
    calc mkHom hZ₁ hZ₂ θ (g₁, g₂⁻¹)
        = inl hZ₁ hZ₂ θ g₁ * (inr hZ₁ hZ₂ θ g₂)⁻¹ := by
            rw [inl_apply, inr_apply, ← map_inv, ← map_mul]; simp
      _ = 1 := by rw [hg₂, mul_inv_cancel]
  obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hker
  exact ⟨z, z.property, congrArg (inl hZ₁ hZ₂ θ) (congrArg Prod.fst hz)⟩

/-- Unconditional cardinality identity $|G_1 \circ_\theta G_2| \cdot |Z_1| = |G_1| \cdot |G_2|$. -/
theorem natCard_centralProduct_mul_natCard :
    Nat.card (CentralProduct hZ₁ hZ₂ θ) * Nat.card Z₁ = Nat.card G₁ * Nat.card G₂ := by
  rw [← Subgroup.natCard_centralProductDiag hZ₁ hZ₂ θ, ← Nat.card_prod G₁ G₂]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

end General

section ExtraspecialClosure

variable {p : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂]

private lemma commutator_prod_eq : commutator (G₁ × G₂) = (commutator G₁).prod (commutator G₂) := by
  refine le_antisymm ?_ ?_
  · rw [_root_.commutator_def, Subgroup.commutator_le]; rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _
    exact ⟨_root_.commutator_def G₁ ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a₁) (Subgroup.mem_top b₁),
      _root_.commutator_def G₂ ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a₂) (Subgroup.mem_top b₂)⟩
  · have hleft : (commutator G₁).map (MonoidHom.inl G₁ G₂) ≤ commutator (G₁ × G₂) := by
      rw [_root_.commutator_def, _root_.commutator_def (G₁ × G₂), Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hright : (commutator G₂).map (MonoidHom.inr G₁ G₂) ≤ commutator (G₁ × G₂) := by
      rw [_root_.commutator_def, _root_.commutator_def (G₁ × G₂), Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    rintro ⟨c₁, c₂⟩ ⟨hc₁, hc₂⟩
    rw [show (c₁, c₂) = (c₁, (1 : G₂)) * ((1 : G₁), c₂) by simp]
    exact mul_mem (hleft ⟨c₁, hc₁, rfl⟩) (hright ⟨c₂, hc₂, rfl⟩)

/-- For extraspecial $p$-groups $G_1, G_2$, $|G_1 \circ_\theta G_2| \cdot p = |G_1| \cdot |G_2|$. -/
theorem natCard_mul_prime_of_isExtraspecialPGroup (hG₁ : IsExtraspecialPGroup p G₁)
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    Nat.card (CentralProduct (le_refl _) (le_refl _) θ) * p = Nat.card G₁ * Nat.card G₂ := by
  simpa [hG₁.2.2.2] using natCard_centralProduct_mul_natCard
    (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ

/-- For extraspecial $G_1, G_2$ ($p$ prime), $|G_1 \circ_\theta G_2| = |G_1||G_2| / p$. -/
theorem natCard_of_isExtraspecialPGroup [Fact p.Prime] (hG₁ : IsExtraspecialPGroup p G₁)
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    Nat.card (CentralProduct (le_refl _) (le_refl _) θ) = Nat.card G₁ * Nat.card G₂ / p := by
  rw [← natCard_mul_prime_of_isExtraspecialPGroup hG₁ θ,
    Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]

variable [Fact p.Prime] [Finite G₁] [Finite G₂]

/-- Central products preserve `IsExtraspecialPGroup` for finite factors ($p$ prime). -/
theorem isExtraspecialPGroup (hG₁ : IsExtraspecialPGroup p G₁)
    (hG₂ : IsExtraspecialPGroup p G₂) (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    IsExtraspecialPGroup p (CentralProduct (le_refl _) (le_refl _) θ) := by
  let π := mkHom (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  let ι₁ := inl (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  let ι₂ := inr (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  have hπ : Function.Surjective π := mkHom_surjective _ _ θ
  have hProdP : IsPGroup p (G₁ × G₂) := IsPGroup.prod hG₁.1 hG₂.1
  let C : Subgroup (CentralProduct (le_refl _) (le_refl _) θ) := (Subgroup.center G₁).map ι₁
  have hC_card : Nat.card ↥C = p := (Nat.card_congr
    (Subgroup.equivMapOfInjective _ ι₁ (inl_injective _ _ θ)).toEquiv).symm.trans hG₁.2.2.2
  have hmap_prod_center : ((Subgroup.center G₁).prod (Subgroup.center G₂)).map π = C := by
    refine le_antisymm ?_ (by rintro _ ⟨z₁, hz₁, rfl⟩; exact ⟨(z₁, 1), ⟨hz₁, one_mem _⟩, rfl⟩)
    rintro _ ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
    change mkHom _ _ θ (z₁, z₂) ∈ C; rw [mkHom_prod]
    have hι₂ : ι₂ z₂ = ι₁ (θ.symm ⟨z₂, hz₂⟩ : G₁) := by
      simpa [ι₁, ι₂] using (inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ (θ.symm ⟨z₂, hz₂⟩)).symm
    exact hι₂ ▸ mul_mem ⟨z₁, hz₁, rfl⟩ ⟨_, (θ.symm ⟨z₂, hz₂⟩).property, rfl⟩
  have hcenter_eq : Subgroup.center (CentralProduct (le_refl _) (le_refl _) θ) = C := by
    refine le_antisymm ?_ ?_
    · intro q hq; obtain ⟨⟨g₁, g₂⟩, rfl⟩ := hπ q
      have hg₁ : g₁ ∈ Subgroup.center G₁ := Subgroup.mem_center_iff.mpr fun x₁ ↦ by
        have h1 : ⁅π (g₁, g₂), π (x₁, 1)⁆ = 1 :=
          commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq (ι₁ x₁)).symm
        rw [← map_commutatorElement, show ⁅(g₁, g₂), (x₁, (1 : G₂))⁆ = (⁅g₁, x₁⁆, 1) from
          Prod.ext rfl (commutatorElement_one_right g₂)] at h1
        exact (commutatorElement_eq_one_iff_mul_comm.mp
          ((injective_iff_map_eq_one ι₁).mp (inl_injective _ _ θ) _ h1)).symm
      have hg₂ : g₂ ∈ Subgroup.center G₂ := Subgroup.mem_center_iff.mpr fun x₂ ↦ by
        have h1 : ⁅π (g₁, g₂), π (1, x₂)⁆ = 1 :=
          commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq (ι₂ x₂)).symm
        rw [← map_commutatorElement, show ⁅(g₁, g₂), ((1 : G₁), x₂)⁆ = (1, ⁅g₂, x₂⁆) from
          Prod.ext (commutatorElement_one_right g₁) rfl] at h1
        exact (commutatorElement_eq_one_iff_mul_comm.mp
          ((injective_iff_map_eq_one ι₂).mp (inr_injective _ _ θ) _ h1)).symm
      exact hmap_prod_center ▸ ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, rfl⟩
    · rintro _ ⟨z₁, hz₁, rfl⟩; rw [Subgroup.mem_center_iff]; intro q
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := hπ q
      change mkHom _ _ θ (x₁, x₂) * ι₁ z₁ = ι₁ z₁ * mkHom _ _ θ (x₁, x₂); rw [mkHom_prod]
      exact ((Commute.map (Subgroup.mem_center_iff.mp hz₁ x₁) ι₁).mul_left
        (commute_inl_inr _ _ θ z₁ x₂).symm).eq
  have hcomm_eq : commutator (CentralProduct (le_refl _) (le_refl _) θ) = C := by
    rw [← show (commutator (G₁ × G₂)).map π = commutator _ by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective π hπ],
      commutator_prod_eq, hG₁.2.2.1, hG₂.2.2.1, hmap_prod_center]
  have hfrat_prod : frattini (G₁ × G₂) = (Subgroup.center G₁).prod (Subgroup.center G₂) := by
    rw [hProdP.frattini_eq_top_agemo_sup_commutator, commutator_prod_eq, hG₁.2.2.1, hG₂.2.2.1]
    refine sup_eq_right.mpr (Subgroup.agemo_le_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_); rw [pow_one]
    exact ⟨hG₁.1.pow_prime_mem_center hG₁.2.1 hG₁.2.2.1 x₁,
      hG₂.1.pow_prime_mem_center hG₂.2.1 hG₂.2.2.1 x₂⟩
  have hfrat_eq : frattini (CentralProduct (le_refl _) (le_refl _) θ) = C := by
    rw [← hProdP.map_frattini_eq_of_surjective hπ, hfrat_prod, hmap_prod_center]
  exact ⟨hProdP.of_surjective π hπ, hfrat_eq.trans hcomm_eq.symm, hcomm_eq.trans hcenter_eq.symm,
    hcenter_eq ▸ hC_card⟩

/-- Additivity $\mathrm{rank}(G_1 \circ_\theta G_2) = \mathrm{rank}(G_1) + \mathrm{rank}(G_2)$. -/
theorem rank_of_isExtraspecialPGroup (hG₁ : IsExtraspecialPGroup p G₁)
    (hG₂ : IsExtraspecialPGroup p G₂) (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    Group.rank (CentralProduct (le_refl _) (le_refl _) θ) = Group.rank G₁ + Group.rank G₂ := by
  have hmul := natCard_mul_prime_of_isExtraspecialPGroup hG₁ θ
  rw [(isExtraspecialPGroup hG₁ hG₂ θ).natCard_eq_pow_rank_succ, hG₁.natCard_eq_pow_rank_succ,
    hG₂.natCard_eq_pow_rank_succ, ← pow_succ, ← pow_add] at hmul
  have hinj := Nat.pow_right_injective (Fact.out : p.Prime).two_le hmul
  omega

end ExtraspecialClosure
end CentralProduct

end Group

section Witnesses

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` is an extraspecial $p$-group. -/
theorem isExtraspecialPGroup_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    IsExtraspecialPGroup p (TauCeti.HeisenbergGroup (ZMod p)) := by
  rw [isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])]
  intro hcomm
  have h1 : ⁅(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)),
      (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod p))⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at h1
  have hz := congrArg TauCeti.HeisenbergGroup.z h1
  simp only [mul_one, mul_zero, sub_zero, TauCeti.HeisenbergGroup.one_z] at hz
  exact one_ne_zero hz

/-- The dihedral group $D_8$ (`DihedralGroup 4`) of order $8 = 2^3$ is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_two_dihedralGroup_four : IsExtraspecialPGroup 2 (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    (by rw [DihedralGroup.nat_card]; decide)]
  exact IsPGroup.not_isMulCommutative_dihedralGroup_four

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_two_quaternionGroup_two :
    IsExtraspecialPGroup 2 (QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide)]
  exact fun hcomm ↦ absurd (@mul_comm' (QuaternionGroup 2) _ hcomm (.a 1) (.xa 0)) (by decide)

/-- `Multiplicative (Fin 3 → ZMod p)` ($p$ prime) is a commutative special $p$-group. -/
theorem isSpecialPGroup_multiplicative_fin_three_zmod {p : ℕ} [Fact p.Prime] :
    IsSpecialPGroup p (Multiplicative (Fin 3 → ZMod p)) := by
  refine ⟨IsPGroup.of_card (n := 3) ?_, Or.inl ⟨inferInstance, fun g ↦ ?_⟩⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [← ofAdd_toAdd g, ← ofAdd_nsmul, ZModModule.char_nsmul_eq_zero p, ofAdd_zero]

/-- `Multiplicative (Fin 3 → ZMod p)` ($p$ prime) is not extraspecial. -/
theorem not_isExtraspecialPGroup_multiplicative_fin_three_zmod {p : ℕ} [Fact p.Prime] :
    ¬ IsExtraspecialPGroup p (Multiplicative (Fin 3 → ZMod p)) :=
  fun h ↦ h.not_isMulCommutative inferInstance

/-- The cyclic group `Multiplicative (ZMod (p ^ 3))` is a $p$-group for every $p \in \mathbb{N}$. -/
theorem isPGroup_multiplicative_zmod_prime_cube (p : ℕ) :
    IsPGroup p (Multiplicative (ZMod (p ^ 3))) :=
  IsPGroup.of_card (n := 3) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

/-- For prime $p$, `Multiplicative (ZMod (p ^ 3))` of order $p^3$ is not a special $p$-group. -/
theorem not_isSpecialPGroup_multiplicative_zmod_prime_cube {p : ℕ} [Fact p.Prime] :
    ¬ IsSpecialPGroup p (Multiplicative (ZMod (p ^ 3))) := by
  have hp : p.Prime := Fact.out
  have hp_lt : p < p ^ 3 := (pow_one p).symm.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by decide))
  have hpow_ne : (Multiplicative.ofAdd (1 : ZMod (p ^ 3))) ^ p ≠ 1 := fun h1 ↦ by
    rw [← ofAdd_nsmul, nsmul_one] at h1
    have hdvd := (ZMod.natCast_eq_zero_iff p (p ^ 3)).mp (Multiplicative.ofAdd.injective h1)
    exact (Nat.le_of_dvd hp.pos hdvd).not_gt hp_lt
  rintro ⟨-, ⟨-, hpow⟩ | ⟨-, hZ⟩⟩
  · exact hpow_ne (hpow _)
  · have hbot : commutator (Multiplicative (ZMod (p ^ 3))) = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id _))
    have htop : Subgroup.center (Multiplicative (ZMod (p ^ 3))) = ⊤ := Subgroup.center_eq_top
    have hsub : Subsingleton (Multiplicative (ZMod (p ^ 3))) :=
      Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top (hbot.symm.trans (hZ.trans htop)))
    exact hpow_ne (Subsingleton.elim _ _)

/-- For prime $p$, `Multiplicative (ZMod (p ^ 3))` is not an extraspecial $p$-group. -/
theorem not_isExtraspecialPGroup_multiplicative_zmod_prime_cube {p : ℕ} [Fact p.Prime] :
    ¬ IsExtraspecialPGroup p (Multiplicative (ZMod (p ^ 3))) :=
  fun h ↦ not_isSpecialPGroup_multiplicative_zmod_prime_cube h.isSpecialPGroup

/-- The dihedral group $D_{16}$ (`DihedralGroup 8`) of order $16 = 2^4$ is a $2$-group. -/
theorem isPGroup_two_dihedralGroup_eight : IsPGroup 2 (DihedralGroup 8) :=
  IsPGroup.of_card (n := 4) (by rw [DihedralGroup.nat_card]; decide)

/-- The dihedral group $D_{16}$ (`DihedralGroup 8`) of order $16$ is noncommutative. -/
theorem not_isMulCommutative_dihedralGroup_eight : ¬ IsMulCommutative (DihedralGroup 8) :=
  fun h ↦ absurd (@mul_comm' (DihedralGroup 8) _ h (.r 1) (.sr 0)) (by decide)

/-- The noncommutative $2$-group `DihedralGroup 8` of order $2^4$ is not extraspecial. -/
theorem not_isExtraspecialPGroup_two_dihedralGroup_eight :
    ¬ IsExtraspecialPGroup 2 (DihedralGroup 8) := fun h ↦ by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, -, -, -, hcard⟩ := h.exists_rank_and_natCard
  have h4 : 4 = 2 * m + 1 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) (DihedralGroup.nat_card.symm.trans hcard)
  omega

end Witnesses

end
