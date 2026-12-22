module

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import TauCeti.Data.ZMod.MulCastHom

/-!
# Split Cyclic-by-Cyclic Metacyclic Groups and Modular Maximal-Cyclic $p$-Groups

This module constructs split cyclic-by-cyclic metacyclic groups and modular maximal-cyclic
$p$-groups and establishes their lower central series, abelianizations, nilpotency classes, and
centers:

1. **Split cyclic-by-cyclic metacyclic groups (`SplitMetacyclicGroup m d u hu`)**: for arbitrary
   $m, d \in \mathbb{N}$ and $u \in (\mathbb{Z}/m\mathbb{Z})^\times$ satisfying $u^d = 1$, the
   external semidirect product
   $(\mathbb{Z}/m\mathbb{Z}) \rtimes_{\sigma_u} (\mathbb{Z}/d\mathbb{Z})$,
   its normal cyclic base subgroup, quotient isomorphism, metacyclicity, solvability, explicit
   commutator and lower central series $\gamma_r(G) = \langle ((u - 1)^r, 0) \rangle$, and
   commutativity criterion $u = 1$.
2. **Modular maximal-cyclic groups (`ModularMaximalCyclicGroup p k`)**: for $p, k \in \mathbb{N}$,
   the unit $u_{p, k} = 1 + p^{k+1} \in (\mathbb{Z}/p^{k+2}\mathbb{Z})^\times$ satisfying
   $u_{p, k}^p = 1$, and for prime $p$ its order $p^{k+3}$, non-commutativity, nilpotency class $2$,
   order-$p$ derived subgroup $\langle (p^{k+1}, 0) \rangle$, abelianization
   $(\mathbb{Z}/p^{k+1}\mathbb{Z}) \times (\mathbb{Z}/p\mathbb{Z})$, order-$p^{k+1}$ center
   $\langle (p, 0) \rangle$, and maximal-class dichotomy ($k = 0$ vs. $k + 1 \ge 1$).

## Main declarations

* `SplitMetacyclicGroup.action`, `SplitMetacyclicGroup`, `SplitMetacyclicGroup.a`,
  `SplitMetacyclicGroup.s`, `SplitMetacyclicGroup.baseSubgroup`,
  `SplitMetacyclicGroup.nat_card`, `SplitMetacyclicGroup.quotientBaseMulEquiv`,
  `SplitMetacyclicGroup.instIsMetacyclic`,
  `SplitMetacyclicGroup.inv_mul_inv_mul_s_inv`,
  `SplitMetacyclicGroup.commutator_eq_zpowers`,
  `SplitMetacyclicGroup.lowerCentralSeries_top_eq_zpowers`,
  `SplitMetacyclicGroup.isMulCommutative_iff`: split cyclic-by-cyclic metacyclic groups and their
  lower central calculus.
* `ModularMaximalCyclicGroup.scaleUnit`, `ModularMaximalCyclicGroup.scaleUnit_pow`,
  `ModularMaximalCyclicGroup`, `ModularMaximalCyclicGroup.nat_card`,
  `ModularMaximalCyclicGroup.not_isMulCommutative`,
  `ModularMaximalCyclicGroup.nilpotencyClass_eq_two`,
  `ModularMaximalCyclicGroup.commutator_eq_zpowers`,
  `ModularMaximalCyclicGroup.natCard_commutator`,
  `ModularMaximalCyclicGroup.abelianizationMulEquiv`,
  `ModularMaximalCyclicGroup.center_eq_zpowers`,
  `ModularMaximalCyclicGroup.natCard_center`: modular maximal-cyclic $p$-groups.
-/

public section

open Subgroup
open scoped commutatorElement

private lemma natCard_zpowers_prime_pow_zmod {p n r : ℕ} (hp : p.Prime) (hr : r ≤ n)
    {G : Type*} [Group G] (φ : Multiplicative (ZMod (p ^ n)) →* G) (hφ : Function.Injective φ) :
    Nat.card (Subgroup.zpowers (φ (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ r)))) =
      p ^ (n - r) := by
  have hp_ne : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have : NeZero (p ^ n) := ⟨hp_ne⟩
  rw [Nat.card_zpowers, orderOf_injective φ hφ]
  change addOrderOf ((p : ZMod (p ^ n)) ^ r) = p ^ (n - r)
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe (p ^ r) hp_ne,
    Nat.gcd_eq_right (Nat.pow_dvd_pow p hr), Nat.pow_div hr hp.pos]

/-! ### 1. Split Cyclic-by-Cyclic Metacyclic Groups -/

namespace SplitMetacyclicGroup

/-- Action $\sigma_u : \mathbb{Z}/d\mathbb{Z} \to \mathrm{Aut}(\mathbb{Z}/m\mathbb{Z})$ induced by a
unit $u \in (\mathbb{Z}/m\mathbb{Z})^\times$ satisfying $u^d = 1$. -/
@[expose] def action (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    Multiplicative (ZMod d) →* MulAut (Multiplicative (ZMod m)) :=
  (TauCeti.affineAction (ZMod m)).comp
    (ZMod.lift d ⟨zmultiplesHom (Additive (ZMod m)ˣ) (Additive.ofMul u), by
      simpa using congrArg Additive.ofMul hu⟩).toMultiplicativeLeft

/-- Unfolding equation for `SplitMetacyclicGroup.action`. -/
theorem action_def (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    action m d u hu = (TauCeti.affineAction (ZMod m)).comp
      (ZMod.lift d ⟨zmultiplesHom (Additive (ZMod m)ˣ) (Additive.ofMul u), by
        simpa using congrArg Additive.ofMul hu⟩).toMultiplicativeLeft := rfl

/-- Evaluation of `SplitMetacyclicGroup.action` at an integer residue `z : ZMod d`. -/
theorem action_ofAdd_intCast {m d : ℕ} {u : (ZMod m)ˣ} (hu : u ^ d = 1) (z : ℤ) (i : ZMod m) :
    action m d u hu (Multiplicative.ofAdd (z : ZMod d)) (Multiplicative.ofAdd i) =
      Multiplicative.ofAdd (((u ^ z : (ZMod m)ˣ) : ZMod m) * i) := by
  let p : {f : ℤ →+ Additive (ZMod m)ˣ // f (d : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive (ZMod m)ˣ) (Additive.ofMul u), by
      simpa using congrArg Additive.ofMul hu⟩
  have h := congrArg Additive.toMul (ZMod.lift_coe d p z)
  have hu_eq :
      (ZMod.lift d p).toMultiplicativeLeft (Multiplicative.ofAdd (z : ZMod d)) = u ^ z := by
    simpa only [p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
      zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using h
  apply Multiplicative.toAdd.injective
  change (TauCeti.affineAction (ZMod m)
      ((ZMod.lift d p).toMultiplicativeLeft (Multiplicative.ofAdd (z : ZMod d)))
      (Multiplicative.ofAdd i)).toAdd = _
  rw [hu_eq, TauCeti.affineAction_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd]

/-- Evaluation of `SplitMetacyclicGroup.action` on `ofAdd j` and `ofAdd i`. -/
@[simp, grind =]
theorem action_ofAdd {m d : ℕ} {u : (ZMod m)ˣ} (hu : u ^ d = 1) (j : ZMod d) (i : ZMod m) :
    action m d u hu (Multiplicative.ofAdd j) (Multiplicative.ofAdd i) =
      Multiplicative.ofAdd (((u ^ (ZMod.cast j : ℤ) : (ZMod m)ˣ) : ZMod m) * i) := by
  simpa only [ZMod.intCast_zmod_cast] using action_ofAdd_intCast hu (ZMod.cast j : ℤ) i

/-- Additive coordinate formula for `SplitMetacyclicGroup.action`. -/
@[simp, grind =]
theorem action_apply_toAdd {m d : ℕ} {u : (ZMod m)ˣ} (hu : u ^ d = 1)
    (y : Multiplicative (ZMod d)) (x : Multiplicative (ZMod m)) :
    Multiplicative.toAdd (action m d u hu y x) =
      ((u ^ (ZMod.cast (Multiplicative.toAdd y) : ℤ) : (ZMod m)ˣ) : ZMod m) *
        Multiplicative.toAdd x := by
  have hy : y = Multiplicative.ofAdd ((ZMod.cast (Multiplicative.toAdd y) : ℤ) : ZMod d) := by
    rw [ZMod.intCast_zmod_cast, ofAdd_toAdd]
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
  conv_lhs => rw [hy, hx]
  rw [action_ofAdd_intCast, toAdd_ofAdd]

/-- Evaluating `action m d u hu` at the generator `ofAdd 1` multiplies by `u`. -/
theorem action_ofAdd_one {m d : ℕ} {u : (ZMod m)ˣ} (hu : u ^ d = 1) (i : ZMod m) :
    action m d u hu (Multiplicative.ofAdd 1) (Multiplicative.ofAdd i) =
      Multiplicative.ofAdd ((u : ZMod m) * i) := by
  simpa using action_ofAdd_intCast hu 1 i

end SplitMetacyclicGroup

/-- **Split cyclic-by-cyclic metacyclic group**
$M(m, d, u) = (\mathbb{Z}/m\mathbb{Z}) \rtimes_{\sigma_u} (\mathbb{Z}/d\mathbb{Z})$ for
$m, d \in \mathbb{N}$ and $u \in (\mathbb{Z}/m\mathbb{Z})^\times$ satisfying $u^d = 1$. -/
abbrev SplitMetacyclicGroup (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) : Type :=
  Multiplicative (ZMod m) ⋊[SplitMetacyclicGroup.action m d u hu] Multiplicative (ZMod d)

namespace SplitMetacyclicGroup

section Basic

variable {m d : ℕ} {u : (ZMod m)ˣ} {hu : u ^ d = 1}

/-- Canonical base generator $a = (1, 0)$ of `SplitMetacyclicGroup m d u hu`. -/
@[expose] def a (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) : SplitMetacyclicGroup m d u hu :=
  SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- Unfolding equation for the base generator `SplitMetacyclicGroup.a`. -/
theorem a_def (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    a m d u hu = SemidirectProduct.inl (Multiplicative.ofAdd 1) := rfl

/-- Left coordinate of the base generator `SplitMetacyclicGroup.a`. -/
@[simp, grind =] theorem left_a (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    (a m d u hu).left = Multiplicative.ofAdd (1 : ZMod m) := rfl

/-- Right coordinate of the base generator `SplitMetacyclicGroup.a`. -/
@[simp, grind =] theorem right_a (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    (a m d u hu).right = 1 := rfl

/-- Canonical acting generator $s = (0, 1)$ of `SplitMetacyclicGroup m d u hu`. -/
@[expose] def s (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) : SplitMetacyclicGroup m d u hu :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Unfolding equation for the acting generator `SplitMetacyclicGroup.s`. -/
theorem s_def (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    s m d u hu = SemidirectProduct.inr (Multiplicative.ofAdd 1) := rfl

/-- Left coordinate of the acting generator `SplitMetacyclicGroup.s`. -/
@[simp, grind =] theorem left_s (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    (s m d u hu).left = 1 := rfl

/-- Right coordinate of the acting generator `SplitMetacyclicGroup.s`. -/
@[simp, grind =] theorem right_s (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    (s m d u hu).right = Multiplicative.ofAdd (1 : ZMod d) := rfl

/-- Conjugating `(i, 0)` by `s` multiplies `i` by `u` in `ZMod m`. -/
theorem conj_s_inl (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) (i : ZMod m) :
    s m d u hu * SemidirectProduct.inl (Multiplicative.ofAdd i) * (s m d u hu)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((u : ZMod m) * i)) := by
  rw [s_def, ← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, action_ofAdd_one]

/-- Normal cyclic base subgroup $B = \{(i, 0) \mid i \in \mathbb{Z}/m\mathbb{Z}\}$ of
`SplitMetacyclicGroup m d u hu`, defined as the kernel of `SemidirectProduct.rightHom`. -/
@[expose] def baseSubgroup (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    Subgroup (SplitMetacyclicGroup m d u hu) :=
  SemidirectProduct.rightHom.ker

/-- Unfolding equation for `SplitMetacyclicGroup.baseSubgroup`. -/
theorem baseSubgroup_def (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    baseSubgroup m d u hu = SemidirectProduct.rightHom.ker := rfl

/-- Membership criterion for `SplitMetacyclicGroup.baseSubgroup`. -/
@[simp, grind =]
theorem mem_baseSubgroup_iff (g : SplitMetacyclicGroup m d u hu) :
    g ∈ baseSubgroup m d u hu ↔ g.right = 1 := Iff.rfl

/-- `SplitMetacyclicGroup.baseSubgroup` equals the range of `SemidirectProduct.inl`. -/
theorem baseSubgroup_eq_range_inl (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    baseSubgroup m d u hu = SemidirectProduct.inl.range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

/-- `SplitMetacyclicGroup.baseSubgroup` is normal in `SplitMetacyclicGroup m d u hu`. -/
instance normal_baseSubgroup (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    (baseSubgroup m d u hu).Normal := by
  rw [baseSubgroup_def]; infer_instance

/-- Explicit isomorphism identifying `baseSubgroup m d u hu` with `Multiplicative (ZMod m)`. -/
@[expose] def baseSubgroupMulEquiv (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    baseSubgroup m d u hu ≃* Multiplicative (ZMod m) where
  toFun x := x.val.left
  invFun i := ⟨SemidirectProduct.inl i, rfl⟩
  left_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
  right_inv _ := rfl
  map_mul' x y := by
    have hx : x.val.right = 1 := x.property
    change (x.val * y.val).left = x.val.left * y.val.left
    rw [SemidirectProduct.mul_left, hx, map_one, MulAut.one_apply]

/-- Forward evaluation of `SplitMetacyclicGroup.baseSubgroupMulEquiv`. -/
@[simp, grind =]
theorem baseSubgroupMulEquiv_apply (x : baseSubgroup m d u hu) :
    baseSubgroupMulEquiv m d u hu x = x.val.left := rfl

/-- Inverse evaluation of `SplitMetacyclicGroup.baseSubgroupMulEquiv`. -/
@[simp, grind =]
theorem baseSubgroupMulEquiv_symm_apply (i : Multiplicative (ZMod m)) :
    ((baseSubgroupMulEquiv m d u hu).symm i : SplitMetacyclicGroup m d u hu) =
      SemidirectProduct.inl i := rfl

/-- Quotient isomorphism identifying `SplitMetacyclicGroup m d u hu ⧸ baseSubgroup m d u hu` with
`Multiplicative (ZMod d)`. -/
@[expose] def quotientBaseMulEquiv (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    SplitMetacyclicGroup m d u hu ⧸ baseSubgroup m d u hu ≃* Multiplicative (ZMod d) :=
  QuotientGroup.quotientKerEquivOfRightInverse SemidirectProduct.rightHom
    SemidirectProduct.inr SemidirectProduct.rightHom_inr

/-- Forward evaluation of `SplitMetacyclicGroup.quotientBaseMulEquiv` on a coset. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_mk (g : SplitMetacyclicGroup m d u hu) :
    quotientBaseMulEquiv m d u hu (QuotientGroup.mk g) = g.right := rfl

/-- Inverse evaluation of `SplitMetacyclicGroup.quotientBaseMulEquiv`. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_symm_apply (j : Multiplicative (ZMod d)) :
    (quotientBaseMulEquiv m d u hu).symm j = QuotientGroup.mk (SemidirectProduct.inr j) := rfl

/-- Natural-number cardinality of `SplitMetacyclicGroup m d u hu`: $|M(m, d, u)| = m d$ across all
$m, d \in \mathbb{N}$ (including $m = 0$ and $d = 0$). -/
theorem nat_card (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    Nat.card (SplitMetacyclicGroup m d u hu) = m * d := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

/-- The normal base subgroup `baseSubgroup m d u hu` is cyclic. -/
instance isCyclic_baseSubgroup (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    IsCyclic (baseSubgroup m d u hu) :=
  isCyclic_of_surjective _ (baseSubgroupMulEquiv m d u hu).symm.surjective

/-- The base subgroup `baseSubgroup m d u hu` has index $d$ in `SplitMetacyclicGroup m d u hu`. -/
theorem index_baseSubgroup (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    (baseSubgroup m d u hu).index = d := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientBaseMulEquiv m d u hu).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Every split cyclic-by-cyclic group `SplitMetacyclicGroup m d u hu` is metacyclic. -/
instance instIsMetacyclic (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    Group.IsMetacyclic (SplitMetacyclicGroup m d u hu) :=
  Group.IsMetacyclic.of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.range_inl_eq_ker_rightHom.ge

/-- Explicit classical commutator $[s^{-1}, (-i, 0)] = ((u - 1) i, 0)$ in
`SplitMetacyclicGroup m d u hu`. -/
theorem inv_mul_inv_mul_s_inv (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) (i : ZMod m) :
    let x := SemidirectProduct.inl (φ := action m d u hu) (Multiplicative.ofAdd (-i))
    ((s m d u hu)⁻¹)⁻¹ * x⁻¹ * (s m d u hu)⁻¹ * x =
      SemidirectProduct.inl (Multiplicative.ofAdd (((u : ZMod m) - 1) * i)) := by
  intro x
  have hxinv : x⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd i) := by
    dsimp only [x]; rw [← map_inv, ← ofAdd_neg, neg_neg]
  rw [inv_inv, hxinv, conj_s_inl]
  dsimp only [x]
  rw [← map_mul, ← ofAdd_add]
  exact congrArg (fun t ↦ SemidirectProduct.inl (Multiplicative.ofAdd t)) (by ring)

/-- Mathlib bracket commutator `⁅s, (i, 0)⁆ = ((u - 1) i, 0)`. -/
theorem commutatorElement_s_inl (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) (i : ZMod m) :
    ⁅s m d u hu, SemidirectProduct.inl (φ := action m d u hu) (Multiplicative.ofAdd i)⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd (((u : ZMod m) - 1) * i)) := by
  rw [commutatorElement_def, conj_s_inl, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
  exact congrArg (fun t ↦ SemidirectProduct.inl (Multiplicative.ofAdd t)) (by ring)

/-- Characterization of the cyclic subgroup generated by `(w, 0)` inside
`SplitMetacyclicGroup m d u hu`:
$\langle (w, 0) \rangle = \{(w i, 0) \mid i \in \mathbb{Z}/m\mathbb{Z}\}$. -/
theorem mem_zpowers_inl_ofAdd_iff (w : ZMod m) (g : SplitMetacyclicGroup m d u hu) :
    g ∈ Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd w)) ↔
      ∃ i : ZMod m, g = SemidirectProduct.inl (Multiplicative.ofAdd (w * i)) := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ZMod m), ?_⟩
    rw [← map_zpow]; congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul, mul_comm]
  · rintro ⟨i, rfl⟩
    refine ⟨ZMod.cast i, ?_⟩
    rw [← map_zpow]; congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul, mul_comm]

private lemma unit_zpow_sub_one_mul {R : Type*} [CommRing R] (u : Rˣ) (z : ℤ) :
    ∃ q : R, ((u ^ z : Rˣ) : R) - 1 = ((u : R) - 1) * q := by
  cases z with
  | ofNat n =>
    simpa [Units.val_pow_eq_pow_val, dvd_def] using sub_dvd_pow_sub_pow (u : R) 1 n
  | negSucc n =>
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow ((u⁻¹ : Rˣ) : R) 1 (n + 1)
    simp only [one_pow] at hq
    refine ⟨-(((u⁻¹ : Rˣ) : R) * q), ?_⟩
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hq]
    have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
    linear_combination q * hu

private lemma commutatorElement_coords (x y : SplitMetacyclicGroup m d u hu) :
    ⁅x, y⁆.right = 1 ∧
      Multiplicative.toAdd ⁅x, y⁆.left =
        (((u ^ (ZMod.cast (Multiplicative.toAdd x.right) : ℤ) : (ZMod m)ˣ) : ZMod m) - 1) *
          Multiplicative.toAdd y.left -
        (((u ^ (ZMod.cast (Multiplicative.toAdd y.right) : ℤ) : (ZMod m)ˣ) : ZMod m) - 1) *
          Multiplicative.toAdd x.left := by
  have hxy : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by group
  have hright : ⁅x, y⁆.right = 1 := by
    rw [hxy, SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.mul_right,
      SemidirectProduct.mul_right, mul_comm y.right x.right, mul_inv_cancel]
  refine ⟨hright, ?_⟩
  have hmul : ⁅x, y⁆ * (y * x) = x * y := by rw [hxy, inv_mul_cancel_right]
  have hl := congrArg (fun z ↦ Multiplicative.toAdd z.left) hmul
  simp only [SemidirectProduct.mul_left, hright, map_one, MulAut.one_apply, toAdd_mul,
    action_apply_toAdd] at hl
  linear_combination hl

private lemma commutator_zpowers_inl_top (w : ZMod m) :
    ⁅Subgroup.zpowers (SemidirectProduct.inl (φ := action m d u hu) (Multiplicative.ofAdd w)),
      (⊤ : Subgroup (SplitMetacyclicGroup m d u hu))⁆ =
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (((u : ZMod m) - 1) * w))) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun x hx y _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨i, rfl⟩ := (mem_zpowers_inl_ofAdd_iff w x).mp hx
    obtain ⟨hright, hleft⟩ := commutatorElement_coords
      (SemidirectProduct.inl (φ := action m d u hu) (Multiplicative.ofAdd (w * i))) y
    obtain ⟨q, hq⟩ := unit_zpow_sub_one_mul u (ZMod.cast (Multiplicative.toAdd y.right))
    rw [mem_zpowers_inl_ofAdd_iff]
    refine ⟨-(q * i), SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hright⟩
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd, hleft, SemidirectProduct.right_inl,
      toAdd_one, ZMod.cast_zero, zpow_zero, Units.val_one, sub_self, zero_mul, zero_sub, hq]
    ring
  · have hcomm : ⁅SemidirectProduct.inl (φ := action m d u hu) (Multiplicative.ofAdd (-w)),
        s m d u hu⁆ = SemidirectProduct.inl (Multiplicative.ofAdd (((u : ZMod m) - 1) * w)) := by
      rw [← commutatorElement_inv, commutatorElement_s_inl, ← map_inv, ← ofAdd_neg]
      exact congrArg (fun t ↦ SemidirectProduct.inl (Multiplicative.ofAdd t)) (by ring)
    rw [← hcomm]
    refine Subgroup.commutator_mem_commutator ?_ (Subgroup.mem_top _)
    rw [ofAdd_neg, map_inv]
    exact inv_mem (Subgroup.mem_zpowers _)

/-- Derived subgroup of `SplitMetacyclicGroup m d u hu`:
$[M(m, d, u), M(m, d, u)] = \langle (u - 1, 0) \rangle$. -/
theorem commutator_eq_zpowers (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    commutator (SplitMetacyclicGroup m d u hu) =
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd ((u : ZMod m) - 1))) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun x _ y _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨hright, hleft⟩ := commutatorElement_coords x y
    obtain ⟨q₁, hq₁⟩ := unit_zpow_sub_one_mul u (ZMod.cast (Multiplicative.toAdd x.right))
    obtain ⟨q₂, hq₂⟩ := unit_zpow_sub_one_mul u (ZMod.cast (Multiplicative.toAdd y.right))
    rw [mem_zpowers_inl_ofAdd_iff]
    refine ⟨q₁ * Multiplicative.toAdd y.left - q₂ * Multiplicative.toAdd x.left,
      SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hright⟩
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd, hleft, hq₁, hq₂]
    ring
  · have h := commutatorElement_s_inl m d u hu 1
    rw [mul_one] at h
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For every $r \ge 1$, the $r$-th term of the lower central series of
`SplitMetacyclicGroup m d u hu` is generated by `((u - 1) ^ r, 0)`. -/
theorem lowerCentralSeries_top_eq_zpowers (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    lowerCentralSeries (⊤ : Subgroup (SplitMetacyclicGroup m d u hu)) r =
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (((u : ZMod m) - 1) ^ r))) := by
  refine Nat.le_induction ?_ (fun j _ ih ↦ ?_) r hr
  · rw [Subgroup.top_lowerCentralSeries_one, pow_one, commutator_eq_zpowers]
  · rw [Subgroup.lowerCentralSeries_succ, ih, pow_succ', commutator_zpowers_inl_top]

/-- `SplitMetacyclicGroup m d u hu` is commutative if and only if $u = 1$ in
$(\mathbb{Z}/m\mathbb{Z})^\times$. -/
theorem isMulCommutative_iff (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    IsMulCommutative (SplitMetacyclicGroup m d u hu) ↔ u = 1 := by
  rw [← commutator_eq_bot_iff, commutator_eq_zpowers, Subgroup.zpowers_eq_bot]
  constructor
  · intro h
    have hl := congrArg (fun z : SplitMetacyclicGroup m d u hu ↦ Multiplicative.toAdd z.left) h
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one,
      sub_eq_zero] at hl
    exact Units.ext hl
  · rintro rfl
    simp

end Basic

end SplitMetacyclicGroup

/-! ### 2. Modular Maximal-Cyclic $p$-Groups -/

namespace ModularMaximalCyclicGroup

private lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0)
    (j : ℕ) : (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx, mul_zero, add_zero]

private lemma p_pow_sq_eq_zero (p k : ℕ) : ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
  rcases eq_or_ne p 0 with rfl | _
  · simp [zero_pow (Nat.succ_ne_zero _)]
  · rw [← pow_mul]
    have hdvd : p ^ (k + 2) ∣ p ^ ((k + 1) * 2) := Nat.pow_dvd_pow p (by omega)
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

/-- Canonical scaling unit $u_{p, k} = 1 + p^{k+1} \in (\mathbb{Z}/p^{k+2}\mathbb{Z})^\times$
with inverse $1 - p^{k+1}$, defined across all $p, k \in \mathbb{N}$. -/
@[expose] def scaleUnit (p k : ℕ) : (ZMod (p ^ (k + 2)))ˣ where
  val := 1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1)
  inv := 1 - (p : ZMod (p ^ (k + 2))) ^ (k + 1)
  val_inv := by
    calc (1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * (1 - (p : ZMod (p ^ (k + 2))) ^ (k + 1))
        = 1 - ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
      _ = 1 := by rw [p_pow_sq_eq_zero, sub_zero]
  inv_val := by
    calc (1 - (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * (1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1))
        = 1 - ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
      _ = 1 := by rw [p_pow_sq_eq_zero, sub_zero]

/-- Underlying ring value of `ModularMaximalCyclicGroup.scaleUnit p k`. -/
@[simp, grind =]
theorem val_scaleUnit (p k : ℕ) :
    ((scaleUnit p k : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) =
      1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1) := rfl

/-- Underlying ring value of `(ModularMaximalCyclicGroup.scaleUnit p k)⁻¹`. -/
@[simp, grind =]
theorem val_inv_scaleUnit (p k : ℕ) :
    (((scaleUnit p k)⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) =
      1 - (p : ZMod (p ^ (k + 2))) ^ (k + 1) := rfl

/-- Binomial expansion of powers of `scaleUnit p k`:
$u_{p, k}^j = 1 + j p^{k+1}$ in $\mathbb{Z}/p^{k+2}\mathbb{Z}$. -/
theorem val_scaleUnit_pow (p k j : ℕ) :
    (((scaleUnit p k) ^ j : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) =
      1 + (j : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
  rw [Units.val_pow_eq_pow_val, val_scaleUnit]
  exact one_add_pow_of_sq_eq_zero (p_pow_sq_eq_zero p k) j

/-- For all $p, k \in \mathbb{N}$ (including $p = 0, 1$), $(u_{p, k})^p = 1$ in
$(\mathbb{Z}/p^{k+2}\mathbb{Z})^\times$. -/
theorem scaleUnit_pow (p k : ℕ) : (scaleUnit p k) ^ p = 1 := by
  ext
  rw [val_scaleUnit_pow, Units.val_one, mul_comm, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self,
    add_zero]

end ModularMaximalCyclicGroup

/-- **Modular maximal-cyclic group** $\mathrm{Mod}_{p, k} = M(p^{k+2}, p, 1 + p^{k+1})$ for
$p, k \in \mathbb{N}$. -/
abbrev ModularMaximalCyclicGroup (p k : ℕ) : Type :=
  SplitMetacyclicGroup (p ^ (k + 2)) p (ModularMaximalCyclicGroup.scaleUnit p k)
    (ModularMaximalCyclicGroup.scaleUnit_pow p k)

namespace ModularMaximalCyclicGroup

/-- For all $p, k \in \mathbb{N}$, $|\mathrm{Mod}_{p, k}| = p^{k+3}$ (taking $0 = 0^{k+3}$ at
$p = 0$). -/
theorem nat_card (p k : ℕ) : Nat.card (ModularMaximalCyclicGroup p k) = p ^ (k + 3) := by
  rw [SplitMetacyclicGroup.nat_card, ← pow_succ]

/-- For all $p, k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` is a $p$-group. -/
theorem isPGroup (p k : ℕ) : IsPGroup p (ModularMaximalCyclicGroup p k) :=
  IsPGroup.of_card (nat_card p k)

section Prime

variable {p : ℕ} (hp : p.Prime) (k : ℕ)

private lemma p_pow_k_add_one_ne_zero (hp : p.Prime) (k : ℕ) :
    ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ≠ 0 := by
  intro h0
  have hdvd : p ^ (k + 2) ∣ p ^ (k + 1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h0)
  have hle : k + 2 ≤ k + 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

include hp in
/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` is finite. -/
theorem finite : Finite (ModularMaximalCyclicGroup p k) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card]; exact pow_ne_zero _ hp.ne_zero)

include hp in
/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` is
non-commutative. -/
theorem not_isMulCommutative : ¬ IsMulCommutative (ModularMaximalCyclicGroup p k) := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  intro hu
  have hval := congrArg Units.val hu
  simp only [val_scaleUnit, Units.val_one, add_eq_left] at hval
  exact p_pow_k_add_one_ne_zero hp k hval

/-- Derived subgroup of `ModularMaximalCyclicGroup p k`:
$[\mathrm{Mod}_{p, k}, \mathrm{Mod}_{p, k}] = \langle (p^{k+1}, 0) \rangle$. -/
theorem commutator_eq_zpowers (p k : ℕ) :
    commutator (ModularMaximalCyclicGroup p k) =
      Subgroup.zpowers
        (SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) ^ (k + 1)))) := by
  rw [SplitMetacyclicGroup.commutator_eq_zpowers]
  simp

include hp in
/-- For every prime $p$ and $k \in \mathbb{N}$, the derived subgroup of
`ModularMaximalCyclicGroup p k` has cardinality $p$. -/
theorem natCard_commutator : Nat.card (commutator (ModularMaximalCyclicGroup p k)) = p := by
  rw [commutator_eq_zpowers,
    natCard_zpowers_prime_pow_zmod hp (by omega : k + 1 ≤ k + 2) SemidirectProduct.inl
      SemidirectProduct.inl_injective,
    show k + 2 - (k + 1) = 1 by omega, pow_one]

/-- Second lower central subgroup of `ModularMaximalCyclicGroup p k` is trivial. -/
theorem lowerCentralSeries_two_eq_bot (p k : ℕ) :
    lowerCentralSeries (⊤ : Subgroup (ModularMaximalCyclicGroup p k)) 2 = ⊥ := by
  rw [SplitMetacyclicGroup.lowerCentralSeries_top_eq_zpowers _ _ _ _ (by decide : 1 ≤ 2),
    Subgroup.zpowers_eq_bot]
  simp [p_pow_sq_eq_zero]

/-- `ModularMaximalCyclicGroup p k` is nilpotent for all $p, k \in \mathbb{N}$. -/
instance isNilpotent (p k : ℕ) : Group.IsNilpotent (ModularMaximalCyclicGroup p k) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_two_eq_bot p k⟩

include hp in
/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` has nilpotency
class $2$. -/
theorem nilpotencyClass_eq_two : Group.nilpotencyClass (ModularMaximalCyclicGroup p k) = 2 := by
  have hle : Group.nilpotencyClass (ModularMaximalCyclicGroup p k) ≤ 2 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (lowerCentralSeries_two_eq_bot p k)
  have hnle : ¬ Group.nilpotencyClass (ModularMaximalCyclicGroup p k) ≤ 1 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff]
    exact not_isMulCommutative hp k
  omega

/-- Surjective homomorphism $\mathrm{Mod}_{p, k} \to (\mathbb{Z}/p^{k+1}\mathbb{Z}) \times
(\mathbb{Z}/p\mathbb{Z})$ sending $(i, j) \mapsto (i \bmod p^{k+1},\, j)$. -/
@[expose] def abelianizationHom (p k : ℕ) :
    ModularMaximalCyclicGroup p k →*
      Multiplicative (ZMod (p ^ (k + 1))) × Multiplicative (ZMod p) where
  toFun g :=
    (Multiplicative.ofAdd
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
          (Multiplicative.toAdd g.left)),
      g.right)
  map_one' := Prod.ext (by simp) rfl
  map_mul' g₁ g₂ := by
    let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
    refine Prod.ext ?_ rfl
    change Multiplicative.ofAdd (π (Multiplicative.toAdd (g₁ * g₂).left)) =
      Multiplicative.ofAdd (π (Multiplicative.toAdd g₁.left)) *
        Multiplicative.ofAdd (π (Multiplicative.toAdd g₂.left))
    rw [← ofAdd_add]
    congr 1
    simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
      map_add, map_mul]
    have hu1 : π (((scaleUnit p k ^ (ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ) :
        (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) = 1 := by
      have hsub := SplitMetacyclicGroup.unit_zpow_sub_one_mul (scaleUnit p k)
        (ZMod.cast (Multiplicative.toAdd g₁.right))
      obtain ⟨q, hq⟩ := hsub
      have hπp : π ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) = 0 := by
        rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self]
      have hval : ((scaleUnit p k ^ (ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ) :
          (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) =
          1 + ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) * q := by
        have h1 : (scaleUnit p k : ZMod (p ^ (k + 2))) - 1 =
            (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by simp
        linear_combination hq + q * h1
      rw [hval, map_add, map_one, map_mul, hπp, zero_mul, add_zero]
    rw [hu1, one_mul]

/-- Evaluation formula for `ModularMaximalCyclicGroup.abelianizationHom p k`. -/
@[simp, grind =]
theorem abelianizationHom_apply (p k : ℕ) (g : ModularMaximalCyclicGroup p k) :
    abelianizationHom p k g =
      (Multiplicative.ofAdd
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
            (Multiplicative.toAdd g.left)),
        g.right) := rfl

private def abelianizationRightInv (p k : ℕ)
    (uv : Multiplicative (ZMod (p ^ (k + 1))) × Multiplicative (ZMod p)) :
    ModularMaximalCyclicGroup p k :=
  ⟨Multiplicative.ofAdd ((ZMod.cast (Multiplicative.toAdd uv.1) : ℤ) : ZMod (p ^ (k + 2))), uv.2⟩

private lemma abelianizationRightInv_spec (p k : ℕ) :
    Function.RightInverse (abelianizationRightInv p k) (abelianizationHom p k) := fun ⟨u, v⟩ ↦ by
  refine Prod.ext ?_ rfl
  simp [abelianizationRightInv, abelianizationHom_apply]

/-- Kernel of `ModularMaximalCyclicGroup.abelianizationHom p k` equals the derived subgroup for all
$p, k \in \mathbb{N}$. -/
theorem ker_abelianizationHom (p k : ℕ) :
    (abelianizationHom p k).ker = commutator (ModularMaximalCyclicGroup p k) := by
  rw [commutator_eq_zpowers]
  ext g
  rw [MonoidHom.mem_ker, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff, abelianizationHom_apply,
    Prod.mk_eq_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.exact_mulCastHom_castHom (p ^ (k + 1)) (pow_succ' p (k + 1)).symm, Set.mem_range,
    ZMod.intCast_surjective.exists]
  simp only [ZMod.mulCastHom_intCast, Nat.cast_pow]
  constructor
  · rintro ⟨⟨q, hq⟩, hr⟩
    refine ⟨q, SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hr⟩
    simpa [mul_comm] using hq.symm
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ZMod.cast i, by simp [mul_comm]⟩, rfl⟩

/-- **Abelianization isomorphism for modular maximal-cyclic groups**: for all $p, k \in \mathbb{N}$,
$\mathrm{Mod}_{p, k}^{\mathrm{ab}} \simeq* (\mathbb{Z}/p^{k+1}\mathbb{Z}) \times
(\mathbb{Z}/p\mathbb{Z})$. -/
def abelianizationMulEquiv (p k : ℕ) :
    Group.Abelianization (ModularMaximalCyclicGroup p k) ≃*
      Multiplicative (ZMod (p ^ (k + 1))) × Multiplicative (ZMod p) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_abelianizationHom p k).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (abelianizationHom p k)
      (abelianizationRightInv p k) (abelianizationRightInv_spec p k))

/-- Evaluation of `ModularMaximalCyclicGroup.abelianizationMulEquiv` on `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of (p k : ℕ) (g : ModularMaximalCyclicGroup p k) :
    abelianizationMulEquiv p k (Group.Abelianization.of g) = abelianizationHom p k g := by
  simp [abelianizationMulEquiv]; rfl

include hp in
/-- **Center of `ModularMaximalCyclicGroup p k`**: for prime $p$ and $k \in \mathbb{N}$,
$Z(\mathrm{Mod}_{p, k}) = \langle (p, 0) \rangle$. -/
theorem center_eq_zpowers :
    Subgroup.center (ModularMaximalCyclicGroup p k) =
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ (k + 2))))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  ext g
  rw [Subgroup.mem_center_iff, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  constructor
  · intro hg
    let j : ℕ := (Multiplicative.toAdd g.right).val
    have hj_lt : j < p := (Multiplicative.toAdd g.right).val_lt
    have hcomm_a := congrArg (fun z : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd z.left)
      (hg (SplitMetacyclicGroup.a _ _ _ _))
    simp only [SemidirectProduct.mul_left, SplitMetacyclicGroup.left_a,
      SplitMetacyclicGroup.right_a, map_one, MulAut.one_apply, toAdd_mul,
      SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, mul_one, ZMod.cast_eq_val] at hcomm_a
    have huj : (((scaleUnit p k) ^ j : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) = 1 := by
      have h1 : (((scaleUnit p k) ^ (j : ℤ) : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) = 1 :=
        by linear_combination -hcomm_a
      simpa only [zpow_natCast] using h1
    rw [val_scaleUnit_pow, add_eq_left] at huj
    have hdvd_jp : p ^ (k + 2) ∣ j * p ^ (k + 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact huj)
    have hpdvd_j : p ∣ j := by
      rw [pow_succ, mul_comm j (p ^ (k + 1))] at hdvd_jp
      exact (Nat.mul_dvd_mul_iff_left (pos_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))).mp hdvd_jp
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hpdvd_j hj_lt
    have hgright : g.right = 1 :=
      Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hj0)
    have hcomm_s := congrArg (fun z : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd z.left)
      (hg (SplitMetacyclicGroup.s _ _ _ _))
    simp only [SemidirectProduct.mul_left, SplitMetacyclicGroup.left_s,
      SplitMetacyclicGroup.right_s, hgright, map_one, toAdd_mul, toAdd_one, add_zero,
      zero_add] at hcomm_s
    have hact_s : Multiplicative.toAdd
        (SplitMetacyclicGroup.action _ _ _ (scaleUnit_pow p k) (Multiplicative.ofAdd 1) g.left) =
        (scaleUnit p k : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left := by
      have hl : g.left = Multiplicative.ofAdd (Multiplicative.toAdd g.left) :=
        (ofAdd_toAdd g.left).symm
      conv_lhs => rw [hl]
      rw [SplitMetacyclicGroup.action_ofAdd_one, toAdd_ofAdd]
    rw [hact_s, val_scaleUnit] at hcomm_s
    have hpk_mul : ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) * Multiplicative.toAdd g.left = 0 := by
      linear_combination hcomm_s
    let iv : ℕ := (Multiplicative.toAdd g.left).val
    have hiv_cast : (iv : ZMod (p ^ (k + 2))) = Multiplicative.toAdd g.left :=
      ZMod.natCast_zmod_val _
    have hdvd_iv : p ^ (k + 2) ∣ p ^ (k + 1) * iv := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast; rw [hiv_cast]; exact hpk_mul)
    have hpdvd_iv : p ∣ iv := by
      rw [pow_succ] at hdvd_iv
      exact (Nat.mul_dvd_mul_iff_left (pos_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))).mp hdvd_iv
    obtain ⟨q, hq⟩ := hpdvd_iv
    refine ⟨(q : ZMod (p ^ (k + 2))),
      SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hgright⟩
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left),
      show (Multiplicative.toAdd g.left).val = iv from rfl, hq]
    push_cast; rfl
  · rintro ⟨i, rfl⟩ y
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd,
      ZMod.cast_eq_val]
    have hy : (((scaleUnit p k) ^ ((Multiplicative.toAdd y.right).val : ℤ) :
        (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) * ((p : ZMod (p ^ (k + 2))) * i) =
        (p : ZMod (p ^ (k + 2))) * i := by
      rw [zpow_natCast, val_scaleUnit_pow]
      have hpzero : (p : ZMod (p ^ (k + 2))) ^ (k + 1) * (p : ZMod (p ^ (k + 2))) = 0 := by
        rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
      calc (1 + ((Multiplicative.toAdd y.right).val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * ((p : ZMod (p ^ (k + 2))) * i)
          = (p : ZMod (p ^ (k + 2))) * i +
              ((Multiplicative.toAdd y.right).val : ZMod (p ^ (k + 2))) *
                ((p : ZMod (p ^ (k + 2))) ^ (k + 1) * (p : ZMod (p ^ (k + 2)))) * i := by ring
        _ = (p : ZMod (p ^ (k + 2))) * i := by rw [hpzero, mul_zero, zero_mul, add_zero]
    rw [hy]
    exact add_comm _ _

include hp in
/-- For every prime $p$ and $k \in \mathbb{N}$, $|Z(\mathrm{Mod}_{p, k})| = p^{k+1}$. -/
theorem natCard_center : Nat.card (Subgroup.center (ModularMaximalCyclicGroup p k)) = p ^ (k + 1) :=
  by
    have h := natCard_zpowers_prime_pow_zmod hp (by omega : 1 ≤ k + 2)
      (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action _ _ _ (scaleUnit_pow p k)))
      SemidirectProduct.inl_injective
    rw [pow_one, show k + 2 - 1 = k + 1 by omega] at h
    rw [center_eq_zpowers hp k, h]

include hp in
/-- Positive witness at $k = 0$: `ModularMaximalCyclicGroup p 0` (of order $p^3$ and class $2$) has
maximal nilpotency class. -/
theorem isMaximalClassPGroup_zero : IsMaximalClassPGroup p (ModularMaximalCyclicGroup p 0) := by
  have : Fact p.Prime := ⟨hp⟩
  exact isMaximalClassPGroup_iff.mpr ⟨3, le_rfl, nat_card p 0, nilpotencyClass_eq_two hp 0⟩

include hp in
/-- Negative witness for $k + 1 \ge 1$: `ModularMaximalCyclicGroup p (k + 1)` (of order $p^{k+4}$
and nilpotency class $2 < k + 3$) does not have maximal nilpotency class. -/
theorem not_isMaximalClassPGroup_succ :
    ¬ IsMaximalClassPGroup p (ModularMaximalCyclicGroup p (k + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hmax
  have hcl := hmax.nilpotencyClass_eq_of_natCard_eq_pow (nat_card p (k + 1))
  rw [nilpotencyClass_eq_two hp (k + 1)] at hcl
  omega

end Prime

end ModularMaximalCyclicGroup


end
