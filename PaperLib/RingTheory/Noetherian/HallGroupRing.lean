module

public import PaperLib.GroupTheory.Amenable.Elementary
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.Algebra.MonoidAlgebra.SubgroupAnnihilator
import PaperLib.RingTheory.Noetherian.NormalizingExtension
import PaperLib.RingTheory.OreLocalization.SkewPolynomial.HilbertBasis
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Philip Hall's Group-Ring Theorem and Noetherian Solvable Groups

This module develops the group-ring opposite involution, cyclic-quotient Noetherian ascent via
the skew-unit Hilbert basis theorem, Philip Hall's 1954 theorem for polycyclic and virtually
polycyclic group rings, Passman's subgroup-lattice Noetherian descent, and the Robinson
characterization of Noetherian solvable and virtually solvable groups:

- **Opposite involution on group rings**: for any semiring `R` and group `G`, the canonical ring
  isomorphisms `MonoidAlgebra.invOpRingEquiv : MonoidAlgebra R G ≃+* (MonoidAlgebra Rᵐᵒᵖ G)ᵐᵒᵖ`
  and `MonoidAlgebra.mulOppositeRingEquiv : (MonoidAlgebra R G)ᵐᵒᵖ ≃+* MonoidAlgebra Rᵐᵒᵖ G`
  sending `single g r ↦ op (single g⁻¹ (op r))`, giving the two-sided transfer
  `MonoidAlgebra.isNoetherianRing_mulOpposite_iff`; over a commutative semiring `R`, the
  `R`-algebra anti-involution
  `MonoidAlgebra.invOpAlgEquiv : MonoidAlgebra R G ≃ₐ[R] (MonoidAlgebra R G)ᵐᵒᵖ` and left–right
  equivalence `MonoidAlgebra.isNoetherianRing_iff_mulOpposite`.
- **Cyclic-quotient normal extension ascent**: if `N ⊴ G` has cyclic quotient `G ⧸ N` and
  `MonoidAlgebra R N` is left (resp. right) Noetherian, then `MonoidAlgebra R G` is left
  (resp. right) Noetherian (`MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_of_normal_isCyclic_quotient`), proved via
  `SkewPolynomial.isNoetherianRing_of_skewUnitSpan`.
- **Philip Hall's theorem (1954)**: over any left (resp. right) Noetherian ring `R`, the group
  ring `MonoidAlgebra R G` is left (resp. right) Noetherian whenever `G` is polycyclic or
  virtually polycyclic (`MonoidAlgebra.isNoetherianRing_of_isPolycyclic`,
  `MonoidAlgebra.isNoetherianRing_of_isVirtuallyPolycyclic`, and their `MulOpposite` counterparts),
  with corollaries for finitely generated nilpotent and virtually nilpotent groups.
- **Noetherian group-ring descent (Passman)**: over any nontrivial ring `R`, if
  `MonoidAlgebra R G` is left or right Noetherian then `G` satisfies the ascending chain condition
  on subgroups (`WellFoundedGT (Subgroup G)`), is finitely generated (`Group.FG G`), and is
  countable (`Countable G`).
- **Noetherian solvable and virtually solvable groups (Robinson)**: a solvable (resp. virtually
  solvable) group `G` is polycyclic (resp. virtually polycyclic) if and only if
  `WellFoundedGT (Subgroup G)`; combined with Hall's theorem and Passman's descent, over any
  nontrivial left Noetherian ring `R`, `MonoidAlgebra R G` is left Noetherian if and only if `G`
  is polycyclic (resp. virtually polycyclic).
- **Concrete positive and negative examples**: `MonoidAlgebra ℚ (DihedralGroup 0)` is left and
  right Noetherian, while `MonoidAlgebra ℚ (Multiplicative ℚ)` and
  `MonoidAlgebra ℚ (FreeGroup (Fin 2))` are not left Noetherian.

## Main declarations

- `MonoidAlgebra.invOpRingEquiv`, `MonoidAlgebra.invOpRingEquiv_single`,
  `MonoidAlgebra.invOpRingEquiv_symm_op_single`, `MonoidAlgebra.coeff_unop_invOpRingEquiv`,
  `MonoidAlgebra.mulOppositeRingEquiv`, `MonoidAlgebra.mulOppositeRingEquiv_op_single`,
  `MonoidAlgebra.mulOppositeRingEquiv_symm_single`, `MonoidAlgebra.coeff_mulOppositeRingEquiv`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_iff`, `MonoidAlgebra.invOpAlgEquiv`,
  `MonoidAlgebra.invOpAlgEquiv_single`, `MonoidAlgebra.invOpAlgEquiv_symm_op_single`,
  `MonoidAlgebra.unop_invOpAlgEquiv_apply`, `MonoidAlgebra.isNoetherianRing_iff_mulOpposite`.
- `MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_of_normal_isCyclic_quotient`.
- `MonoidAlgebra.isNoetherianRing_of_isPolycyclic`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_of_isPolycyclic`,
  `MonoidAlgebra.isNoetherianRing_of_isVirtuallyPolycyclic`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_of_isVirtuallyPolycyclic`,
  `MonoidAlgebra.isNoetherianRing_of_fg_isNilpotent`,
  `MonoidAlgebra.isNoetherianRing_of_fg_isVirtuallyNilpotent`.
- `MonoidAlgebra.wellFoundedGT_subgroup_of_isNoetherianRing`,
  `MonoidAlgebra.wellFoundedGT_subgroup_of_isNoetherianRing_mulOpposite`,
  `MonoidAlgebra.fg_of_isNoetherianRing`, `MonoidAlgebra.countable_of_isNoetherianRing`.
- `Group.isPolycyclic_iff_wellFoundedGT_of_isSolvable`,
  `Group.isVirtuallyPolycyclic_iff_wellFoundedGT_of_isVirtuallySolvable`,
  `MonoidAlgebra.isNoetherianRing_iff_isPolycyclic_of_isSolvable`,
  `MonoidAlgebra.isNoetherianRing_iff_isVirtuallyPolycyclic_of_isVirtuallySolvable`.
- `MonoidAlgebra.isNoetherianRing_rat_dihedralGroup_zero`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_rat_dihedralGroup_zero`,
  `MonoidAlgebra.not_isNoetherianRing_rat_multiplicative_rat`,
  `Group.not_wellFoundedGT_subgroup_freeGroup_fin_two`,
  `MonoidAlgebra.not_isNoetherianRing_rat_freeGroup_fin_two`.

## References

* Tullio Ceccherini-Silberstein, Michel Coornaert, Xuan Kien Phung, *On linear shifts of finite
  type and their endomorphisms*, arXiv:2011.14191 (2020) (source licensed under CC0 1.0).
-/

public section

/-! ### Opposite Involution on Group Rings -/

namespace MonoidAlgebra

section InvOpRing

variable {R G : Type*} [Semiring R] [Group G]

private noncomputable def invOpFun (x : MonoidAlgebra R G) : MonoidAlgebra Rᵐᵒᵖ G :=
  ofCoeff ((Finsupp.equivMapDomain (Equiv.inv G) x.coeff).mapRange MulOpposite.op rfl)

private noncomputable def invOpInvFun (y : MonoidAlgebra Rᵐᵒᵖ G) : MonoidAlgebra R G :=
  ofCoeff ((Finsupp.equivMapDomain (Equiv.inv G) y.coeff).mapRange MulOpposite.unop rfl)

private lemma coeff_invOpFun (x : MonoidAlgebra R G) (g : G) :
    (invOpFun x).coeff g = MulOpposite.op (x.coeff g⁻¹) := by
  simp [invOpFun, Finsupp.equivMapDomain_apply]

private lemma coeff_invOpInvFun (y : MonoidAlgebra Rᵐᵒᵖ G) (g : G) :
    (invOpInvFun y).coeff g = MulOpposite.unop (y.coeff g⁻¹) := by
  simp [invOpInvFun, Finsupp.equivMapDomain_apply]

private lemma invOpFun_single (g : G) (r : R) :
    invOpFun (single g r) = single g⁻¹ (MulOpposite.op r) := by
  classical
  ext h
  rw [coeff_invOpFun, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hg : h⁻¹ = g
  · subst hg; simp
  · have hne : h ≠ g⁻¹ := fun heq ↦ hg (by simpa using congrArg Inv.inv heq)
    simp [hg, hne]

private lemma invOpInvFun_single (g : G) (r : Rᵐᵒᵖ) :
    invOpInvFun (single g r) = single g⁻¹ r.unop := by
  classical
  ext h
  rw [coeff_invOpInvFun, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hg : h⁻¹ = g
  · subst hg; simp
  · have hne : h ≠ g⁻¹ := fun heq ↦ hg (by simpa using congrArg Inv.inv heq)
    simp [hg, hne]

private lemma invOpFun_zero : invOpFun (0 : MonoidAlgebra R G) = 0 := by
  ext g
  simp [coeff_invOpFun]

private lemma invOpFun_add (x y : MonoidAlgebra R G) :
    invOpFun (x + y) = invOpFun x + invOpFun y := by
  ext g
  simp [coeff_invOpFun]

private lemma invOpFun_mul (x y : MonoidAlgebra R G) :
    invOpFun (x * y) = invOpFun y * invOpFun x := by
  induction x using induction_linear with
  | zero =>
    rw [zero_mul, invOpFun_zero, mul_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, invOpFun_add, invOpFun_add, mul_add, hx₁, hx₂]
  | single g₁ r₁ =>
    induction y using induction_linear with
    | zero =>
      rw [mul_zero, invOpFun_zero, zero_mul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, invOpFun_add, invOpFun_add, add_mul, hy₁, hy₂]
    | single g₂ r₂ =>
      rw [single_mul_single, invOpFun_single, invOpFun_single, invOpFun_single,
        single_mul_single, mul_inv_rev, MulOpposite.op_mul]

variable (R G) in
/-- Canonical ring isomorphism `MonoidAlgebra R G ≃+* (MonoidAlgebra Rᵐᵒᵖ G)ᵐᵒᵖ` sending
`single g r` to `MulOpposite.op (single g⁻¹ (MulOpposite.op r))`. -/
noncomputable def invOpRingEquiv : MonoidAlgebra R G ≃+* (MonoidAlgebra Rᵐᵒᵖ G)ᵐᵒᵖ where
  toFun x := MulOpposite.op (invOpFun x)
  invFun y := invOpInvFun y.unop
  left_inv x := by
    ext g
    simp [coeff_invOpInvFun, coeff_invOpFun]
  right_inv y := by
    refine MulOpposite.unop_injective ?_
    ext g
    simp [coeff_invOpFun, coeff_invOpInvFun]
  map_mul' x y := by
    rw [invOpFun_mul, MulOpposite.op_mul]
  map_add' x y := by
    rw [invOpFun_add, MulOpposite.op_add]

@[simp, grind =]
theorem invOpRingEquiv_single (g : G) (r : R) :
    invOpRingEquiv R G (single g r) = MulOpposite.op (single g⁻¹ (MulOpposite.op r)) :=
  congrArg MulOpposite.op (invOpFun_single g r)

@[simp, grind =]
theorem invOpRingEquiv_symm_op_single (g : G) (r : Rᵐᵒᵖ) :
    (invOpRingEquiv R G).symm (MulOpposite.op (single g r)) = single g⁻¹ r.unop :=
  invOpInvFun_single g r

@[simp, grind =]
theorem coeff_unop_invOpRingEquiv (x : MonoidAlgebra R G) (g : G) :
    (MulOpposite.unop (invOpRingEquiv R G x)).coeff g = MulOpposite.op (x.coeff g⁻¹) :=
  coeff_invOpFun x g

variable (R G) in
/-- Canonical ring isomorphism `(MonoidAlgebra R G)ᵐᵒᵖ ≃+* MonoidAlgebra Rᵐᵒᵖ G` sending
`MulOpposite.op (single g r)` to `single g⁻¹ (MulOpposite.op r)`. -/
noncomputable def mulOppositeRingEquiv : (MonoidAlgebra R G)ᵐᵒᵖ ≃+* MonoidAlgebra Rᵐᵒᵖ G where
  toFun x := invOpFun x.unop
  invFun y := MulOpposite.op (invOpInvFun y)
  left_inv x := by
    refine MulOpposite.unop_injective ?_
    ext g
    simp [coeff_invOpInvFun, coeff_invOpFun]
  right_inv y := by
    ext g
    simp [coeff_invOpFun, coeff_invOpInvFun]
  map_mul' x y := by
    rw [MulOpposite.unop_mul, invOpFun_mul]
  map_add' x y := by
    rw [MulOpposite.unop_add, invOpFun_add]

@[simp, grind =]
theorem mulOppositeRingEquiv_op_single (g : G) (r : R) :
    mulOppositeRingEquiv R G (MulOpposite.op (single g r)) = single g⁻¹ (MulOpposite.op r) :=
  invOpFun_single g r

@[simp, grind =]
theorem mulOppositeRingEquiv_symm_single (g : G) (r : Rᵐᵒᵖ) :
    (mulOppositeRingEquiv R G).symm (single g r) = MulOpposite.op (single g⁻¹ r.unop) :=
  congrArg MulOpposite.op (invOpInvFun_single g r)

@[simp, grind =]
theorem coeff_mulOppositeRingEquiv (x : (MonoidAlgebra R G)ᵐᵒᵖ) (g : G) :
    (mulOppositeRingEquiv R G x).coeff g = MulOpposite.op (x.unop.coeff g⁻¹) :=
  coeff_invOpFun x.unop g

/-- For any associative unital semiring `R` and group `G`, `(MonoidAlgebra R G)ᵐᵒᵖ` is left
Noetherian (i.e. `MonoidAlgebra R G` is right Noetherian) if and only if `MonoidAlgebra Rᵐᵒᵖ G` is
left Noetherian. -/
theorem isNoetherianRing_mulOpposite_iff :
    IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ ↔ IsNoetherianRing (MonoidAlgebra Rᵐᵒᵖ G) :=
  ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ (mulOppositeRingEquiv R G),
    fun _ ↦ isNoetherianRing_of_ringEquiv _ (mulOppositeRingEquiv R G).symm⟩

end InvOpRing

section InvOpAlg

variable {R G : Type*} [CommSemiring R] [Group G]

private noncomputable def invAlgFun (x : MonoidAlgebra R G) : MonoidAlgebra R G :=
  ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) x.coeff)

private lemma coeff_invAlgFun (x : MonoidAlgebra R G) (g : G) :
    (invAlgFun x).coeff g = x.coeff g⁻¹ := by
  simp [invAlgFun, Finsupp.equivMapDomain_apply]

private lemma invAlgFun_single (g : G) (r : R) :
    invAlgFun (single g r) = single g⁻¹ r := by
  classical
  ext h
  rw [coeff_invAlgFun, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hg : h⁻¹ = g
  · subst hg; simp
  · have hne : h ≠ g⁻¹ := fun heq ↦ hg (by simpa using congrArg Inv.inv heq)
    simp [hg, hne]

private lemma invAlgFun_zero : invAlgFun (0 : MonoidAlgebra R G) = 0 := by
  ext g
  simp [coeff_invAlgFun]

private lemma invAlgFun_add (x y : MonoidAlgebra R G) :
    invAlgFun (x + y) = invAlgFun x + invAlgFun y := by
  ext g
  simp [coeff_invAlgFun]

private lemma invAlgFun_mul (x y : MonoidAlgebra R G) :
    invAlgFun (x * y) = invAlgFun y * invAlgFun x := by
  induction x using induction_linear with
  | zero =>
    rw [zero_mul, invAlgFun_zero, mul_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, invAlgFun_add, invAlgFun_add, mul_add, hx₁, hx₂]
  | single g₁ r₁ =>
    induction y using induction_linear with
    | zero =>
      rw [mul_zero, invAlgFun_zero, zero_mul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, invAlgFun_add, invAlgFun_add, add_mul, hy₁, hy₂]
    | single g₂ r₂ =>
      rw [single_mul_single, invAlgFun_single, invAlgFun_single, invAlgFun_single,
        single_mul_single, mul_inv_rev, mul_comm]

variable (R G) in
/-- Canonical `R`-algebra anti-involution `MonoidAlgebra R G ≃ₐ[R] (MonoidAlgebra R G)ᵐᵒᵖ` for a
commutative semiring `R` and group `G`, sending `single g r` to
`MulOpposite.op (single g⁻¹ r)`. -/
noncomputable def invOpAlgEquiv : MonoidAlgebra R G ≃ₐ[R] (MonoidAlgebra R G)ᵐᵒᵖ where
  toFun x := MulOpposite.op (invAlgFun x)
  invFun y := invAlgFun y.unop
  left_inv x := by
    ext g
    simp [coeff_invAlgFun]
  right_inv y := by
    refine MulOpposite.unop_injective ?_
    ext g
    simp [coeff_invAlgFun]
  map_mul' x y := by
    rw [invAlgFun_mul, MulOpposite.op_mul]
  map_add' x y := by
    rw [invAlgFun_add, MulOpposite.op_add]
  map_smul' r x := by
    refine MulOpposite.unop_injective ?_
    ext g
    simp [coeff_invAlgFun]

@[simp, grind =]
theorem invOpAlgEquiv_single (g : G) (r : R) :
    invOpAlgEquiv R G (single g r) = MulOpposite.op (single g⁻¹ r) :=
  congrArg MulOpposite.op (invAlgFun_single g r)

@[simp, grind =]
theorem invOpAlgEquiv_symm_op_single (g : G) (r : R) :
    (invOpAlgEquiv R G).symm (MulOpposite.op (single g r)) = single g⁻¹ r :=
  invAlgFun_single g r

@[simp, grind =]
theorem unop_invOpAlgEquiv_apply (x : MonoidAlgebra R G) (g : G) :
    (MulOpposite.unop (invOpAlgEquiv R G x)).coeff g = x.coeff g⁻¹ :=
  coeff_invAlgFun x g

/-- Over a commutative semiring `R`, the group ring `MonoidAlgebra R G` is left Noetherian if and
only if it is right Noetherian (i.e. `(MonoidAlgebra R G)ᵐᵒᵖ` is left Noetherian). -/
theorem isNoetherianRing_iff_mulOpposite :
    IsNoetherianRing (MonoidAlgebra R G) ↔ IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ :=
  ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ (invOpAlgEquiv R G).toRingEquiv,
    fun _ ↦ isNoetherianRing_of_ringEquiv _ (invOpAlgEquiv R G).symm.toRingEquiv⟩

end InvOpAlg

/-! ### Cyclic-Quotient Normal Extension Noetherianity -/

section CyclicQuotient

variable {R G : Type*} [Ring R] [Group G]

/-- **Cyclic-quotient Noetherian ascent for group rings**: if `N` is a normal subgroup of `G` with
cyclic quotient `G ⧸ N` and `MonoidAlgebra R N` is left Noetherian, then `MonoidAlgebra R G` is
left Noetherian. -/
theorem isNoetherianRing_of_normal_isCyclic_quotient (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] [IsNoetherianRing (MonoidAlgebra R N)] :
    IsNoetherianRing (MonoidAlgebra R G) := by
  classical
  obtain ⟨abar, habar⟩ := IsCyclic.exists_generator (α := G ⧸ N)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective abar
  let ι : MonoidAlgebra R N →+* MonoidAlgebra R G := mapDomainRingHom R N.subtype
  let x : MonoidAlgebra R G := single a (1 : R)
  let σ : MonoidAlgebra R N ≃+* MonoidAlgebra R N := mapDomainRingEquiv R (MulAut.conjNormal a)
  have hcomm : ∀ b : MonoidAlgebra R N, ∃ d : MonoidAlgebra R N, ι (σ b) * x = x * ι b + ι d := by
    intro b
    refine ⟨0, ?_⟩
    rw [map_zero, add_zero]
    induction b using induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ =>
      rw [map_add, map_add, map_add, add_mul, mul_add, hb₁, hb₂]
    | single h r =>
      simp only [ι, x, σ, mapDomainRingEquiv_single, mapDomainRingHom_apply, mapDomain_single,
        single_mul_single, one_mul, mul_one, Subgroup.coe_subtype, MulAut.conjNormal_apply]
      rw [inv_mul_cancel_right]
  have hx_pow : ∀ d : ℕ, x ^ d = single (a ^ d) (1 : R) := fun d ↦ by
    induction d with
    | zero => simp [one_def]
    | succ d ih =>
      rw [pow_succ, ih, single_mul_single, mul_one, pow_succ]
  choose exp hexp using fun g : G ↦ Subgroup.mem_zpowers_iff.mp (habar (QuotientGroup.mk g))
  have hmemN : ∀ g : G, (a ^ exp g)⁻¹ * g ∈ N := fun g ↦
    QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_zpow] using hexp g)
  refine SkewPolynomial.isNoetherianRing_of_skewUnitSpan ι σ.toRingHom x σ.surjective hcomm
    fun s ↦ ?_
  let m : ℕ := s.coeff.support.sup fun g ↦ (-exp g).toNat
  let n : ℕ := s.coeff.support.sup (fun g ↦ ((m : ℤ) + exp g).toNat) + 1
  let u : (MonoidAlgebra R G)ˣ :=
    ⟨single (a ^ m) 1, single (a ^ m)⁻¹ 1,
      by rw [single_mul_single, mul_inv_cancel, mul_one, ← one_def],
      by rw [single_mul_single, inv_mul_cancel, mul_one, ← one_def]⟩
  refine ⟨u, n, ?_⟩
  have hs_sum : s = ∑ g ∈ s.coeff.support, single g (s.coeff g) := by
    ext g
    rw [coeff_sum]
    simp only [coeff_single, sum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    by_cases hg : g ∈ s.coeff.support
    · simp [hg]
    · simp [hg, Finsupp.notMem_support_iff.mp hg]
  rw [hs_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun g hg ↦ ?_
  have hle_m : (-exp g).toNat ≤ m := Finset.le_sup (f := fun g ↦ (-exp g).toNat) hg
  have hnonneg : (0 : ℤ) ≤ (m : ℤ) + exp g := by omega
  let d : ℕ := ((m : ℤ) + exp g).toNat
  have hd_cast : (d : ℤ) = (m : ℤ) + exp g := Int.toNat_of_nonneg hnonneg
  have hd_lt : d < n := Nat.lt_succ_of_le
    (Finset.le_sup (f := fun g ↦ ((m : ℤ) + exp g).toNat) hg)
  let h : N := ⟨(a ^ exp g)⁻¹ * g, hmemN g⟩
  have hterm : (u : MonoidAlgebra R G) * single g (s.coeff g) =
      x ^ d * ι (single h (s.coeff g)) := by
    change single (a ^ m) (1 : R) * single g (s.coeff g) = x ^ d * ι (single h (s.coeff g))
    rw [hx_pow d, single_mul_single, one_mul]
    simp only [ι, mapDomainRingHom_apply, mapDomain_single, single_mul_single, one_mul,
      Subgroup.coe_subtype]
    congr 1
    calc
      a ^ m * g = a ^ (m : ℤ) * (a ^ exp g * ((a ^ exp g)⁻¹ * g)) := by
        rw [zpow_natCast, mul_inv_cancel_left]
      _ = a ^ ((m : ℤ) + exp g) * ((a ^ exp g)⁻¹ * g) := by
        rw [← mul_assoc, ← zpow_add]
      _ = a ^ d * (h : G) := by
        rw [← hd_cast, zpow_natCast]
  rw [hterm]
  exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι x hd_lt (single h (s.coeff g))

/-- Right Noetherian cyclic-quotient ascent for group rings: if `N ⊴ G` has cyclic quotient
`G ⧸ N` and `(MonoidAlgebra R N)ᵐᵒᵖ` is left Noetherian, then `(MonoidAlgebra R G)ᵐᵒᵖ` is left
Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_normal_isCyclic_quotient (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] [IsNoetherianRing (MonoidAlgebra R N)ᵐᵒᵖ] :
    IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ := by
  rw [isNoetherianRing_mulOpposite_iff]
  have : IsNoetherianRing (MonoidAlgebra Rᵐᵒᵖ N) :=
    isNoetherianRing_mulOpposite_iff.mp inferInstance
  exact isNoetherianRing_of_normal_isCyclic_quotient N

end CyclicQuotient

/-! ### Philip Hall's Theorem -/

section HallTheorem

variable {R G : Type*} [Ring R] [Group G]

/-- **Philip Hall's theorem (1954)**: over any left Noetherian ring `R` and polycyclic group `G`,
the group ring `MonoidAlgebra R G` is left Noetherian. -/
theorem isNoetherianRing_of_isPolycyclic [IsNoetherianRing R] [Group.IsPolycyclic G] :
    IsNoetherianRing (MonoidAlgebra R G) := by
  obtain ⟨r, S, hS⟩ := Group.IsPolycyclic.exists_isPolycyclicSeries (G := G)
  have hind : ∀ (k : ℕ) (hk : k ≤ r),
      IsNoetherianRing (MonoidAlgebra R ↥(S ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : S 0 = ⊥ := hS.bot_eq
      have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr h0).toEquiv.subsingleton
      exact isNoetherianRing_of_ringEquiv R (uniqueRingEquiv (R := R) ↥(S 0)).symm
    | succ k ih =>
      intro hk
      let i : Fin r := ⟨k, hk⟩
      have hprev : IsNoetherianRing (MonoidAlgebra R ↥(S i.castSucc)) := ih (Nat.le_of_lt hk)
      let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have hKN : K.Normal := hS.normal_subgroupOf i
      have hKC : IsCyclic (↥(S i.succ) ⧸ K) := hS.isCyclic_quotient i
      let eK : ↥K ≃* ↥(S i.castSucc) := Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i)
      have hKnoeth : IsNoetherianRing (MonoidAlgebra R ↥K) :=
        isNoetherianRing_of_ringEquiv _ (mapDomainRingEquiv R eK).symm
      exact @isNoetherianRing_of_normal_isCyclic_quotient R ↥(S i.succ) _ _ K hKN hKC hKnoeth
  have htop : IsNoetherianRing (MonoidAlgebra R ↥(S (Fin.last r))) := hind r le_rfl
  let eTop : ↥(S (Fin.last r)) ≃* G :=
    (MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv
  exact isNoetherianRing_of_ringEquiv _ (mapDomainRingEquiv R eTop)

/-- Right Noetherian version of Philip Hall's theorem for polycyclic groups: if `Rᵐᵒᵖ` is left
Noetherian and `G` is polycyclic, then `(MonoidAlgebra R G)ᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_isPolycyclic [IsNoetherianRing Rᵐᵒᵖ]
    [Group.IsPolycyclic G] : IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ :=
  isNoetherianRing_mulOpposite_iff.mpr isNoetherianRing_of_isPolycyclic

/-- **Philip Hall's theorem (virtually polycyclic form)**: over any left Noetherian ring `R` and
virtually polycyclic group `G`, the group ring `MonoidAlgebra R G` is left Noetherian. -/
theorem isNoetherianRing_of_isVirtuallyPolycyclic [IsNoetherianRing R]
    [Group.IsVirtuallyPolycyclic G] : IsNoetherianRing (MonoidAlgebra R G) := by
  obtain ⟨H, _, _⟩ := Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact (isNoetherianRing_iff_of_finiteIndex H).mpr isNoetherianRing_of_isPolycyclic

/-- Right Noetherian version of Philip Hall's theorem for virtually polycyclic groups: if `Rᵐᵒᵖ` is
left Noetherian and `G` is virtually polycyclic, then `(MonoidAlgebra R G)ᵐᵒᵖ` is left
Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_isVirtuallyPolycyclic [IsNoetherianRing Rᵐᵒᵖ]
    [Group.IsVirtuallyPolycyclic G] : IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ :=
  isNoetherianRing_mulOpposite_iff.mpr isNoetherianRing_of_isVirtuallyPolycyclic

/-- Over any left Noetherian ring `R` and finitely generated nilpotent group `G`, the group ring
`MonoidAlgebra R G` is left Noetherian. -/
theorem isNoetherianRing_of_fg_isNilpotent [IsNoetherianRing R] [Group.FG G]
    [Group.IsNilpotent G] : IsNoetherianRing (MonoidAlgebra R G) := by
  have : Group.IsPolycyclic G := Group.IsPolycyclic.of_fg_isNilpotent
  exact isNoetherianRing_of_isPolycyclic

/-- Over any left Noetherian ring `R` and finitely generated virtually nilpotent group `G`, the
group ring `MonoidAlgebra R G` is left Noetherian. -/
theorem isNoetherianRing_of_fg_isVirtuallyNilpotent [IsNoetherianRing R] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : IsNoetherianRing (MonoidAlgebra R G) := by
  have : Group.IsVirtuallyPolycyclic G := Group.IsVirtuallyPolycyclic.of_fg_isVirtuallyNilpotent h
  exact isNoetherianRing_of_isVirtuallyPolycyclic

end HallTheorem

end MonoidAlgebra

namespace Group

private lemma subgroup_fg_of_wellFoundedGT {G : Type*} [Group G] [WellFoundedGT (Subgroup G)]
    (H : Subgroup G) : H.FG := by
  by_contra hnotfg
  have hstep : ∀ K : Subgroup G, K.FG → K ≤ H → ∃ x ∈ H, x ∉ K := fun K hK hKH ↦ by
    by_contra! hsub
    exact hnotfg (le_antisymm hsub hKH ▸ hK)
  choose next hnextH hnextNot using hstep
  let seq : ℕ → Σ' K : Subgroup G, K.FG ∧ K ≤ H :=
    Nat.rec ⟨⊥, Subgroup.FG.bot, bot_le⟩ fun _ s ↦
      ⟨s.1 ⊔ Subgroup.zpowers (next s.1 s.2.1 s.2.2),
        s.2.1.sup ((Subgroup.fg_iff _).mpr ⟨{next s.1 s.2.1 s.2.2},
          (Subgroup.zpowers_eq_closure _).symm, Set.finite_singleton _⟩),
        sup_le s.2.2 (Subgroup.zpowers_le_of_mem (hnextH s.1 s.2.1 s.2.2))⟩
  have hmono : Monotone (fun n ↦ (seq n).1) :=
    monotone_nat_of_le_succ fun _ ↦ le_sup_left
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨fun n ↦ (seq n).1, hmono⟩
  have heq : (seq N).1 = (seq (N + 1)).1 := hN (N + 1) (Nat.le_succ N)
  have hmem : next (seq N).1 (seq N).2.1 (seq N).2.2 ∈ (seq (N + 1)).1 :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  rw [← heq] at hmem
  exact hnextNot (seq N).1 (seq N).2.1 (seq N).2.2 hmem

private lemma wellFoundedGT_of_forall_group_fg {G : Type*} [Group G]
    (h : ∀ H : Subgroup G, Group.FG H) : WellFoundedGT (Subgroup G) := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let Hinf : Subgroup G := ⨆ n : ℕ, a n
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff Hinf).mp ((Group.fg_iff_subgroup_fg Hinf).mp (h Hinf))
  have hdirected : Directed (· ≤ ·) a := a.monotone.directed_le
  have hmem : ∀ s ∈ S, ∃ n : ℕ, s ∈ a n := fun s hs ↦ by
    have hsInf : s ∈ (Hinf : Set G) := hS ▸ Subgroup.subset_closure hs
    rw [Subgroup.coe_iSup_of_directed hdirected] at hsInf
    exact Set.mem_iUnion.mp hsInf
  choose idx hidx using hmem
  classical
  let F : Finset G := hSfin.toFinset
  let N : ℕ := F.sup fun x ↦ if hx : x ∈ S then idx x hx else 0
  refine ⟨N, fun m hm ↦ le_antisymm (a.monotone hm) ?_⟩
  have hHinf : Hinf ≤ a N := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    have hsF : s ∈ F := hSfin.mem_toFinset.mpr hs
    have hle : idx s hs ≤ N := by
      have := Finset.le_sup (f := fun x ↦ if hx : x ∈ S then idx x hx else 0) hsF
      simpa [hs] using this
    exact a.monotone hle (hidx s hs)
  exact (le_iSup a m).trans hHinf

end Group

/-! ### Noetherian Group Ring Implies Noetherian Group (Passman) -/

namespace MonoidAlgebra

section NoetherianGroupDescent

variable {R G : Type*} [Ring R] [Nontrivial R] [Group G]

/-- **Passman's subgroup-lattice descent**: over any nontrivial ring `R`, if `MonoidAlgebra R G` is
left Noetherian, then `G` satisfies the ascending chain condition on subgroups
(`WellFoundedGT (Subgroup G)`). -/
theorem wellFoundedGT_subgroup_of_isNoetherianRing [IsNoetherianRing (MonoidAlgebra R G)] :
    WellFoundedGT (Subgroup G) :=
  (leftSubgroupAugIdealOrderEmbedding R G).wellFoundedGT

/-- Right Noetherian version of Passman's subgroup-lattice descent: over any nontrivial ring `R`,
if `(MonoidAlgebra R G)ᵐᵒᵖ` is left Noetherian, then `WellFoundedGT (Subgroup G)`. -/
theorem wellFoundedGT_subgroup_of_isNoetherianRing_mulOpposite
    [IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ] : WellFoundedGT (Subgroup G) := by
  have : IsNoetherianRing (MonoidAlgebra Rᵐᵒᵖ G) :=
    isNoetherianRing_mulOpposite_iff.mp inferInstance
  exact wellFoundedGT_subgroup_of_isNoetherianRing (R := Rᵐᵒᵖ)

/-- Over any nontrivial ring `R`, if `MonoidAlgebra R G` is left Noetherian, then `G` is finitely
generated (`Group.FG G`). -/
theorem fg_of_isNoetherianRing [IsNoetherianRing (MonoidAlgebra R G)] : Group.FG G := by
  have _ : WellFoundedGT (Subgroup G) := wellFoundedGT_subgroup_of_isNoetherianRing (R := R)
  exact Group.fg_def.mpr (Group.subgroup_fg_of_wellFoundedGT (⊤ : Subgroup G))

/-- Over any nontrivial ring `R`, if `MonoidAlgebra R G` is left Noetherian, then `G` is
countable (`Countable G`). -/
theorem countable_of_isNoetherianRing [IsNoetherianRing (MonoidAlgebra R G)] : Countable G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff (⊤ : Subgroup G)).mp
    (Group.fg_def.mp (fg_of_isNoetherianRing (R := R) (G := G)))
  have _ : Finite S := hSfin.to_subtype
  let φ : List (S × Bool) → G := fun l ↦ FreeGroup.lift (Subtype.val : S → G) (FreeGroup.mk l)
  have hsurj : Function.Surjective φ := by
    intro g
    have hmem : g ∈ (FreeGroup.lift (Subtype.val : S → G)).range := by
      rw [FreeGroup.range_lift_eq_closure, Subtype.range_coe_subtype]
      change g ∈ Subgroup.closure S
      rw [hS]
      exact Subgroup.mem_top g
    obtain ⟨w, rfl⟩ := hmem
    obtain ⟨l, rfl⟩ := Quot.exists_rep w
    exact ⟨l, rfl⟩
  exact hsurj.countable

end NoetherianGroupDescent

end MonoidAlgebra

/-! ### Noetherian Solvable and Virtually Solvable Groups -/

namespace Group

section SolvableNoetherian

open scoped commutatorElement

variable {G : Type*} [Group G]

private lemma wellFoundedGT_subgroup_of_subgroup [WellFoundedGT (Subgroup G)] (H : Subgroup G) :
    WellFoundedGT (Subgroup H) := by
  let emb : Subgroup H ↪o Subgroup G :=
    OrderEmbedding.ofMapLEIff (Subgroup.map H.subtype) fun K₁ K₂ ↦ by
      refine ⟨fun hle x hx ↦ ?_, fun hle ↦ Subgroup.map_mono hle⟩
      obtain ⟨y, hy, hyx⟩ := hle ⟨x, hx, rfl⟩
      exact (H.subtype_injective hyx) ▸ hy
  exact emb.wellFoundedGT

/-- **Robinson's characterization of Noetherian solvable groups**: a solvable group `G` is
polycyclic if and only if its subgroup lattice satisfies the ascending chain condition
(`WellFoundedGT (Subgroup G)`). -/
theorem isPolycyclic_iff_wellFoundedGT_of_isSolvable [Group.IsSolvable G] :
    Group.IsPolycyclic G ↔ WellFoundedGT (Subgroup G) := by
  refine ⟨fun _ ↦ wellFoundedGT_of_forall_group_fg fun _ ↦ inferInstance, fun hwf ↦ ?_⟩
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have haux : ∀ (m k : ℕ), Subgroup.derivedSeries G (k + m) = ⊥ →
      Group.IsPolycyclic ↥(Subgroup.derivedSeries G k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [Nat.add_zero] at hk
      have : Subsingleton ↥(Subgroup.derivedSeries G k) :=
        (MulEquiv.subgroupCongr hk).toEquiv.subsingleton
      infer_instance
    | succ m ih =>
      intro k hk
      have hnext : Group.IsPolycyclic ↥(Subgroup.derivedSeries G (k + 1)) :=
        ih (k + 1) (by rwa [Nat.add_right_comm])
      set H : Subgroup G := Subgroup.derivedSeries G k
      set H' : Subgroup G := Subgroup.derivedSeries G (k + 1)
      have hle : H' ≤ H := Subgroup.derivedSeries_antitone G (Nat.le_succ k)
      let K : Subgroup ↥H := H'.subgroupOf H
      have : K.Normal := (Subgroup.derivedSeries_normal G (k + 1)).subgroupOf H
      have : Group.IsPolycyclic ↥K :=
        (Group.isPolycyclic_congr (Subgroup.subgroupOfEquivOfLe hle)).mpr hnext
      have _ : Group.FG ↥H :=
        (Group.fg_iff_subgroup_fg H).mpr (subgroup_fg_of_wellFoundedGT H)
      let _ : CommGroup (↥H ⧸ K) :=
        { (inferInstance : Group (↥H ⧸ K)) with
          mul_comm := fun a b ↦ by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
            obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
            change ((x * y : ↥H) : ↥H ⧸ K) = ((y * x : ↥H) : ↥H ⧸ K)
            rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
            change ((x : G) * (y : G))⁻¹ * ((y : G) * (x : G)) ∈ H'
            have hcomm : ((x : G) * (y : G))⁻¹ * ((y : G) * (x : G)) = ⁅(y : G)⁻¹, (x : G)⁻¹⁆ := by
              rw [commutatorElement_def]
              group
            rw [hcomm]
            exact Subgroup.commutator_mem_commutator (H.inv_mem y.property) (H.inv_mem x.property) }
      have : Group.FG (↥H ⧸ K) :=
        Group.fg_of_surjective (QuotientGroup.mk'_surjective K)
      have : Group.IsPolycyclic (↥H ⧸ K) := Group.IsPolycyclic.of_commGroup_fg
      exact Group.IsPolycyclic.of_normal_of_quotient K
  exact (Group.isPolycyclic_congr
    ((MulEquiv.subgroupCongr (Subgroup.derivedSeries_zero G)).trans Subgroup.topEquiv)).mp
    (haux n 0 (by simpa using hn))

/-- **Characterization of Noetherian virtually solvable groups**: a virtually solvable group `G` is
virtually polycyclic if and only if its subgroup lattice satisfies the ascending chain condition
(`WellFoundedGT (Subgroup G)`). -/
theorem isVirtuallyPolycyclic_iff_wellFoundedGT_of_isVirtuallySolvable
    [Group.IsVirtuallySolvable G] :
    Group.IsVirtuallyPolycyclic G ↔ WellFoundedGT (Subgroup G) := by
  refine ⟨fun _ ↦ wellFoundedGT_of_forall_group_fg fun H ↦ ?_, fun hwf ↦ ?_⟩
  · obtain ⟨P, _, _⟩ := Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := H)
    exact (Group.fg_iff_fg_of_finiteIndex P).mpr inferInstance
  · obtain ⟨H, hFI, hSolv⟩ := Group.IsVirtuallySolvable.exists_finiteIndex_isSolvable (G := G)
    have hwfH : WellFoundedGT (Subgroup H) := wellFoundedGT_subgroup_of_subgroup H
    have hPolyH : Group.IsPolycyclic H :=
      (isPolycyclic_iff_wellFoundedGT_of_isSolvable (G := H)).mpr hwfH
    exact ⟨⟨H, hFI, hPolyH⟩⟩

end SolvableNoetherian

end Group

namespace MonoidAlgebra

section SolvableGroupRingEquiv

variable {R G : Type*} [Ring R] [Nontrivial R] [IsNoetherianRing R] [Group G]

/-- Over a nontrivial left Noetherian ring `R`, the group ring `MonoidAlgebra R G` of a solvable
group `G` is left Noetherian if and only if `G` is polycyclic. -/
theorem isNoetherianRing_iff_isPolycyclic_of_isSolvable [Group.IsSolvable G] :
    IsNoetherianRing (MonoidAlgebra R G) ↔ Group.IsPolycyclic G :=
  ⟨fun _ ↦ Group.isPolycyclic_iff_wellFoundedGT_of_isSolvable.mpr
      (wellFoundedGT_subgroup_of_isNoetherianRing (R := R)),
    fun _ ↦ isNoetherianRing_of_isPolycyclic⟩

/-- Over a nontrivial left Noetherian ring `R`, the group ring `MonoidAlgebra R G` of a virtually
solvable group `G` is left Noetherian if and only if `G` is virtually polycyclic. -/
theorem isNoetherianRing_iff_isVirtuallyPolycyclic_of_isVirtuallySolvable
    [Group.IsVirtuallySolvable G] :
    IsNoetherianRing (MonoidAlgebra R G) ↔ Group.IsVirtuallyPolycyclic G :=
  ⟨fun _ ↦ Group.isVirtuallyPolycyclic_iff_wellFoundedGT_of_isVirtuallySolvable.mpr
      (wellFoundedGT_subgroup_of_isNoetherianRing (R := R)),
    fun _ ↦ isNoetherianRing_of_isVirtuallyPolycyclic⟩

end SolvableGroupRingEquiv

end MonoidAlgebra

/-! ### Concrete Positive and Negative Examples -/

section Examples

private def shiftPerm : Equiv.Perm (ℤ × Bool) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def flipZeroPerm : Equiv.Perm (ℤ × Bool) where
  toFun p := if p.1 = 0 then (0, !p.2) else p
  invFun p := if p.1 = 0 then (0, !p.2) else p
  left_inv p := by
    rcases p with ⟨k, b⟩
    by_cases hk : k = 0 <;> simp [hk]
  right_inv p := by
    rcases p with ⟨k, b⟩
    by_cases hk : k = 0 <;> simp [hk]

private lemma shiftPerm_pow_apply (m : ℕ) (k : ℤ) (b : Bool) :
    (shiftPerm ^ m) (k, b) = (k + m, b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (k + m + 1, b) = (k + ↑(m + 1), b)
    push_cast
    ring_nf

private lemma shiftPerm_pow_inv_apply (m : ℕ) (k : ℤ) (b : Bool) :
    (shiftPerm ^ m)⁻¹ (k, b) = (k - m, b) := by
  apply (shiftPerm ^ m).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, shiftPerm_pow_apply, sub_add_cancel]

/-- The nonabelian free group `FreeGroup (Fin 2)` does not have a Noetherian subgroup lattice
(`¬ WellFoundedGT (Subgroup (FreeGroup (Fin 2)))`), witnessed by the strictly ascending chain of
subgroups generated by `{a^m b a^{-m} | m < n}` separated via the lamplighter permutation action
on `ℤ × Bool`. -/
theorem Group.not_wellFoundedGT_subgroup_freeGroup_fin_two :
    ¬ WellFoundedGT (Subgroup (FreeGroup (Fin 2))) := by
  intro hwf
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let gen : ℕ → FreeGroup (Fin 2) := fun m ↦ a ^ m * b * (a ^ m)⁻¹
  let H : ℕ → Subgroup (FreeGroup (Fin 2)) := fun n ↦ Subgroup.closure {g | ∃ m < n, g = gen m}
  let f : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × Bool) := FreeGroup.lift ![shiftPerm, flipZeroPerm]
  have hf_gen : ∀ (m : ℕ) (k : ℤ) (c : Bool),
      f (gen m) (k, c) = if k = m then (k, !c) else (k, c) := by
    intro m k c
    have hfa : f a = shiftPerm := by simp [f, a]
    have hfb : f b = flipZeroPerm := by simp [f, b]
    rw [map_mul, map_mul, map_inv, map_pow, hfa, hfb]
    simp only [Equiv.Perm.mul_apply, shiftPerm_pow_inv_apply]
    change (shiftPerm ^ m) (if k - m = 0 then (0, !c) else (k - m, c)) = _
    by_cases hkm : k = m
    · subst hkm
      simp [shiftPerm_pow_apply]
    · have hsub : k - m ≠ 0 := sub_ne_zero.mpr hkm
      simp [hkm, hsub, shiftPerm_pow_apply]
  have hfix : ∀ (n : ℕ) (g : FreeGroup (Fin 2)), g ∈ H n →
      f g ((n : ℤ), false) = ((n : ℤ), false) := by
    intro n g hg
    refine Subgroup.closure_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_mul, Equiv.Perm.mul_apply, hy, hx])
      (fun x _ hx ↦ by
        rw [map_inv]
        apply (f x).injective
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hx]) hg
    rintro _ ⟨m, hm, rfl⟩
    have hne : (n : ℤ) ≠ (m : ℤ) := by omega
    rw [hf_gen m (n : ℤ) false, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hmono : Monotone H := fun n₁ n₂ hle ↦
    Subgroup.closure_mono fun _ ⟨m, hm, hgm⟩ ↦ ⟨m, lt_of_lt_of_le hm hle, hgm⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨H, hmono⟩
  have hHN : H N = H (N + 1) := hN (N + 1) (Nat.le_succ N)
  have hmem : gen N ∈ H N := by
    rw [hHN]
    exact Subgroup.subset_closure ⟨N, Nat.lt_succ_self N, rfl⟩
  have h1 := hfix N (gen N) hmem
  rw [hf_gen N (N : ℤ) false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
  have h2 := congrArg Prod.snd h1
  simp at h2

/-- The rational group algebra `MonoidAlgebra ℚ (DihedralGroup 0)` of the infinite nonabelian
polycyclic group `DihedralGroup 0` is left Noetherian. -/
theorem MonoidAlgebra.isNoetherianRing_rat_dihedralGroup_zero :
    IsNoetherianRing (MonoidAlgebra ℚ (DihedralGroup 0)) :=
  MonoidAlgebra.isNoetherianRing_of_isPolycyclic

/-- The rational group algebra `MonoidAlgebra ℚ (DihedralGroup 0)` is right Noetherian. -/
theorem MonoidAlgebra.isNoetherianRing_mulOpposite_rat_dihedralGroup_zero :
    IsNoetherianRing (MonoidAlgebra ℚ (DihedralGroup 0))ᵐᵒᵖ :=
  MonoidAlgebra.isNoetherianRing_iff_mulOpposite.mp
    MonoidAlgebra.isNoetherianRing_rat_dihedralGroup_zero

/-- The rational group algebra `MonoidAlgebra ℚ (Multiplicative ℚ)` is not left Noetherian, since
`Multiplicative ℚ` is not finitely generated. -/
theorem MonoidAlgebra.not_isNoetherianRing_rat_multiplicative_rat :
    ¬ IsNoetherianRing (MonoidAlgebra ℚ (Multiplicative ℚ)) := fun _ ↦
  Group.not_fg_multiplicative_rat
    (MonoidAlgebra.fg_of_isNoetherianRing (R := ℚ))

/-- The rational group algebra `MonoidAlgebra ℚ (FreeGroup (Fin 2))` is not left Noetherian, since
`FreeGroup (Fin 2)` fails the ascending chain condition on subgroups. -/
theorem MonoidAlgebra.not_isNoetherianRing_rat_freeGroup_fin_two :
    ¬ IsNoetherianRing (MonoidAlgebra ℚ (FreeGroup (Fin 2))) := fun _ ↦
  Group.not_wellFoundedGT_subgroup_freeGroup_fin_two
    (MonoidAlgebra.wellFoundedGT_subgroup_of_isNoetherianRing (R := ℚ))

end Examples

end
