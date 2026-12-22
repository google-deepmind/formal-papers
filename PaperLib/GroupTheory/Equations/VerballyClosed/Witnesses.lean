module

public import PaperLib.GroupTheory.Equations.VerballyClosed.Abelian
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Tactic.Group

/-!
# Separating Witnesses for Verbally Closed, Relatively Algebraically Closed, and Retract Subgroups

This module provides concrete, machine-checked separating counterexamples and positive witnesses
for every level of the subgroup closedness hierarchy:

1. **Finite cyclic / infinite cyclic / nonabelian elementary witnesses**:
   * `zpowersZModFour`: index-`2` subgroup of `Multiplicative (ZMod 4)` fails verbal closedness.
   * `not_isVerballyClosed_zpowers_two_int` and `not_isVerballyClosed_zmultiples_two_addInt`:
     `2ℤ ≤ ℤ` fails verbal closedness; `eq_bot_or_eq_top_of_isVerballyClosed_addInt` and
     `eq_bot_or_eq_top_of_isVerballyClosed_int` show `ℤ` has no nontrivial proper verbally closed
     subgroups; `isStronglyVerballyClosed_int` records `Multiplicative ℤ` as strongly verbally
     closed via Mazhuga's theorem.
   * `not_isVerballyClosed_alternatingGroup_finThree`: `A₃ ≤ S₃` fails verbal closedness.
   * `isRetract_zpowers_swap_finThree`: a transposition subgroup of `S₃` is a retract.
2. **`IsVerballyClosed` does not imply `IsRelAlgebraicallyClosed`**:
   * `quaternionCentralSubgroup`: `Q₈` inside the central product `(Q₈ × C₄) / ⟨(-1, 2)⟩` is
     verbally closed (`isVerballyClosed_quaternionCentralSubgroup`), yet neither relatively
     algebraically closed (`not_isRelAlgebraicallyClosed_quaternionCentralSubgroup`) nor a
     retract (`not_isRetract_quaternionCentralSubgroup`).
3. **`IsRelAlgebraicallyClosed` does not imply `IsInfAlgebraicallyClosed`**:
   * `Subgroup.finitelySupportedPi`: finitely supported sequences in `ℕ → S₃` are relatively
     algebraically closed (`isRelAlgebraicallyClosed_finitelySupportedPi`), yet not infinitely
     algebraically closed (`not_isInfAlgebraicallyClosed_finitelySupportedPi_permFinThree`) and not
     a retract.
4. **`IsInfAlgebraicallyClosed` does not imply `IsRetract` (sharpness of `[Group.FG G]`)**:
   * Finitely supported sequences in `∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1)))` are
     infinitely algebraically closed
     (`isInfAlgebraicallyClosed_finitelySupportedPi_zmodPowTwo`), yet fail to be a retract
     (`not_isRetract_finitelySupportedPi_zmodPowTwo`).

## Main declarations

* `Subgroup.zpowersZModFour`, `Subgroup.not_isVerballyClosed_zpowersZModFour`
* `Subgroup.not_isVerballyClosed_zpowers_two_int`,
  `AddSubgroup.not_isVerballyClosed_zmultiples_two_addInt`,
  `AddSubgroup.eq_bot_or_eq_top_of_isVerballyClosed_addInt`,
  `Subgroup.eq_bot_or_eq_top_of_isVerballyClosed_int`,
  `Group.isStronglyVerballyClosed_int`
* `Subgroup.not_isVerballyClosed_alternatingGroup_finThree`,
  `Subgroup.isRetract_zpowers_swap_finThree`
* `Subgroup.quaternionCentralKernel`, `Subgroup.quaternionCentralSubgroup`,
  `Subgroup.isVerballyClosed_quaternionCentralSubgroup`,
  `Subgroup.not_isRelAlgebraicallyClosed_quaternionCentralSubgroup`
* `Subgroup.isRelAlgebraicallyClosed_finitelySupportedPi`,
  `Subgroup.not_isInfAlgebraicallyClosed_finitelySupportedPi_permFinThree`,
  `Subgroup.not_isRetract_finitelySupportedPi_permFinThree`,
  `Subgroup.isInfAlgebraicallyClosed_finitelySupportedPi_zmodPowTwo`,
  `Subgroup.not_isRetract_finitelySupportedPi_zmodPowTwo`

## References

* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).
-/

open TauCeti TauCeti.GroupAlgGeom

/-! ### 1. Cyclic Groups (`ZMod 4` and `ℤ`) and Symmetric Group `S₃` -/

namespace Subgroup

/-- The index-`2` subgroup `⟨2⟩ ≤ Multiplicative (ZMod 4)`. -/
@[expose] public def zpowersZModFour : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

@[simp]
public theorem mem_zpowersZModFour {x : Multiplicative (ZMod 4)} :
    x ∈ zpowersZModFour ↔ x ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) :=
  Iff.rfl

/-- The index-`2` subgroup of `Multiplicative (ZMod 4)` is not verbally closed: `x² = 2` has a
solution `1` in `ZMod 4`, but every element of `⟨2⟩` squares to `0`. -/
public theorem not_isVerballyClosed_zpowersZModFour : ¬ zpowersZModFour.IsVerballyClosed := by
  intro hvc
  have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ zpowersZModFour := Subgroup.mem_zpowers _
  have h1sq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ (2 : ℕ) = Multiplicative.ofAdd 2 := by decide
  obtain ⟨g', hg'⟩ := hvc.exists_pow_eq 2 (h := ⟨Multiplicative.ofAdd 2, hmem⟩)
    (g := Multiplicative.ofAdd 1) h1sq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g'.property
  have hsq : ((g' : Multiplicative (ZMod 4)) ^ 2) = 1 := by
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have h2 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℕ) = 1 := by decide
    simp [h2]
  have h2eq : (g' : Multiplicative (ZMod 4)) ^ 2 = Multiplicative.ofAdd 2 :=
    congrArg Subtype.val hg'
  have hne : (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2 := by decide
  exact hne (hsq.symm.trans h2eq)

/-- Consequently, the index-`2` subgroup of `Multiplicative (ZMod 4)` is not a retract. -/
public theorem not_isRetract_zpowersZModFour : ¬ zpowersZModFour.IsRetract :=
  fun hr ↦ not_isVerballyClosed_zpowersZModFour hr.isVerballyClosed

/-- `2ℤ ≤ Multiplicative ℤ` is not verbally closed (`x² = 2` is solved by `1`, not in `2ℤ`). -/
public theorem not_isVerballyClosed_zpowers_two_int :
    ¬ (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).IsVerballyClosed := by
  intro hvc
  obtain ⟨g', hg'⟩ := hvc.exists_pow_eq 2
    (h := ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩)
    (g := Multiplicative.ofAdd 1) (by decide)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g'.property
  have hk2 : ((g' : Multiplicative ℤ) ^ 2) = Multiplicative.ofAdd (2 : ℤ) :=
    congrArg Subtype.val hg'
  rw [← hk] at hk2
  have hval : k * 2 + k * 2 = 2 := by
    have := congrArg Multiplicative.toAdd hk2
    simpa [pow_two, toAdd_zpow, zsmul_eq_mul] using this
  omega

/-- Every verbally closed subgroup of `Multiplicative ℤ` is trivial or the whole group. -/
public theorem eq_bot_or_eq_top_of_isVerballyClosed_int {H : Subgroup (Multiplicative ℤ)}
    (hH : H.IsVerballyClosed) : H = ⊥ ∨ H = ⊤ := by
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    intro x _
    have hex : ∃ y ∈ H, y ≠ 1 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr h)
    obtain ⟨y, hy, hy1⟩ := hex
    let n : ℤ := Multiplicative.toAdd y
    have hn0 : n ≠ 0 := fun h0 ↦ hy1 (by
      apply Multiplicative.toAdd.injective
      simpa [n] using h0)
    let m : ℕ := n.natAbs
    have hm0 : 0 < m := Int.natAbs_pos.mpr hn0
    have hm_mem : (Multiplicative.ofAdd (1 : ℤ)) ^ m ∈ H := by
      rcases Int.natAbs_eq n with hpos | hneg
      · have heq : (Multiplicative.ofAdd (1 : ℤ)) ^ m = y := by
          apply Multiplicative.toAdd.injective
          simp [m, ← hpos, n]
        simpa [heq] using hy
      · have heq : (Multiplicative.ofAdd (1 : ℤ)) ^ m = y⁻¹ := by
          apply Multiplicative.toAdd.injective
          simp [m, n]
          omega
        simpa [heq] using H.inv_mem hy
    obtain ⟨h, hhH, hhpow⟩ := hH.isPure m (Multiplicative.ofAdd (1 : ℤ)) hm_mem
    have hmul : (m : ℤ) * Multiplicative.toAdd h = m := by
      have := congrArg Multiplicative.toAdd hhpow
      simpa [nsmul_eq_mul, mul_one] using this
    have h1 : Multiplicative.toAdd h = 1 :=
      mul_left_cancel₀ (by exact_mod_cast hm0.ne') (hmul.trans (mul_one (m : ℤ)).symm)
    have hone_mem : Multiplicative.ofAdd (1 : ℤ) ∈ H := by
      have : h = Multiplicative.ofAdd (1 : ℤ) := Multiplicative.toAdd.injective (by simpa using h1)
      exact this ▸ hhH
    have heq : x = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x := by
      apply Multiplicative.toAdd.injective
      simp
    rw [heq]
    exact H.zpow_mem hone_mem _

/-- `A₃ ≤ S₃` (`alternatingGroup (Fin 3)`) is a normal subgroup that is not verbally closed. -/
public theorem not_isVerballyClosed_alternatingGroup_finThree :
    ¬ (alternatingGroup (Fin 3)).IsVerballyClosed := by
  intro hvc
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let c : Equiv.Perm (Fin 3) := a * b * a⁻¹ * b⁻¹
  have hc_mem : c ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    have hsa : Equiv.Perm.sign a = -1 := by decide
    have hsb : Equiv.Perm.sign b = -1 := by decide
    simp [c, map_mul, map_inv, hsa, hsb]
  have hc_ne : c ≠ 1 := by decide
  let w : FreeGroup (Fin 2) :=
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
  have hw_eval : FreeGroup.evalWord w (fun i : Fin 2 ↦ if i = 0 then a else b) = c := by
    simp [w, c]
  obtain ⟨g', hg'⟩ := hvc 2 w ⟨c, hc_mem⟩ ⟨fun i ↦ if i = 0 then a else b, hw_eval⟩
  have hcomm : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have h1 : FreeGroup.evalWord w g' = 1 := by
    simp only [w, FreeGroup.evalWord_mul, FreeGroup.evalWord_inv, FreeGroup.evalWord_of]
    rw [hcomm.is_comm.comm (g' 0) (g' 1)]
    group
  exact hc_ne (congrArg Subtype.val (hg'.symm.trans h1))

/-- The transposition subgroup `⟨(0 1)⟩ ≤ S₃` is a retract of `S₃` (and hence infinitely
algebraically closed and verbally closed). -/
public theorem isRetract_zpowers_swap_finThree :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsRetract := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let H := Subgroup.zpowers s
  let φ : ℤˣ →* H :=
    { toFun := fun u ↦ if u = 1 then 1 else ⟨s, Subgroup.mem_zpowers s⟩
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases Int.units_eq_one_or x with rfl | rfl <;>
          rcases Int.units_eq_one_or y with rfl | rfl
        · simp
        · simp
        · simp
        · have hs2 : s * s = 1 := by decide
          ext; simp [hs2] }
  refine ⟨φ.comp Equiv.Perm.sign, ?_⟩
  apply MonoidHom.ext
  rintro ⟨p, hp⟩
  apply Subtype.ext
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp
  have hs2 : s ^ (2 : ℤ) = 1 := by decide
  have hsign : Equiv.Perm.sign s = -1 := by decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : s ^ (m + m) = 1 := by
      rw [← two_mul, zpow_mul, hs2, one_zpow]
    change (φ (Equiv.Perm.sign (s ^ (m + m))) : Equiv.Perm (Fin 3)) = s ^ (m + m)
    rw [hpow, map_one, map_one, OneMemClass.coe_one]
  · have hpow : s ^ (2 * m + 1) = s := by
      rw [zpow_add, zpow_mul, hs2, one_zpow, one_mul, zpow_one]
    change (φ (Equiv.Perm.sign (s ^ (2 * m + 1))) : Equiv.Perm (Fin 3)) = s ^ (2 * m + 1)
    rw [hpow, hsign]
    simp [φ]

end Subgroup

namespace AddSubgroup

/-- `2ℤ ≤ ℤ` is not verbally closed. -/
public theorem not_isVerballyClosed_zmultiples_two_addInt :
    ¬ (AddSubgroup.zmultiples (2 : ℤ)).IsVerballyClosed := by
  intro hvc
  have hp := AddSubgroup.isVerballyClosed_iff_isPure.mp hvc
  obtain ⟨h, hh, hmul⟩ := hp 2 (1 : ℤ) ⟨1, by norm_num⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  change 2 * (k * 2) = 2 * 1 at hmul
  omega

/-- Every verbally closed additive subgroup of `ℤ` is `⊥` or `⊤`. -/
public theorem eq_bot_or_eq_top_of_isVerballyClosed_addInt {H : AddSubgroup ℤ}
    (hH : H.IsVerballyClosed) : H = ⊥ ∨ H = ⊤ := by
  rcases Subgroup.eq_bot_or_eq_top_of_isVerballyClosed_int
    (H := H.toSubgroup) (AddSubgroup.isVerballyClosed_iff.mp hH) with h | h
  · left; exact congrArg Subgroup.toAddSubgroup h
  · right; exact congrArg Subgroup.toAddSubgroup h

end AddSubgroup

namespace Group

/-- `Multiplicative ℤ` is strongly verbally closed (by Mazhuga's theorem). -/
public theorem isStronglyVerballyClosed_int :
    Group.IsStronglyVerballyClosed (Multiplicative ℤ) :=
  CommGroup.isStronglyVerballyClosed (Multiplicative ℤ)

end Group

/-! ### 2. Separating `IsVerballyClosed` from `IsRelAlgebraicallyClosed` (`Q₈` Central Product) -/

namespace Subgroup

/-- The cyclic central subgroup `⟨((-1 : Q₈), (2 : C₄))⟩` of order `2`. -/
@[expose] public def quaternionCentralKernel :
    Subgroup (QuaternionGroup 2 × Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (QuaternionGroup.a 2, Multiplicative.ofAdd 2)

@[simp]
public theorem mem_quaternionCentralKernel {x : QuaternionGroup 2 × Multiplicative (ZMod 4)} :
    x ∈ quaternionCentralKernel ↔
      x ∈ Subgroup.zpowers (QuaternionGroup.a 2, Multiplicative.ofAdd 2) :=
  Iff.rfl

private lemma quaternion_a2_comm (q : QuaternionGroup 2) :
    q * QuaternionGroup.a 2 = QuaternionGroup.a 2 * q := by
  rcases q with i | i <;> fin_cases i <;> decide

public instance instNormalQuaternionCentralKernel : quaternionCentralKernel.Normal := by
  refine Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ?_)
  rw [Subgroup.mem_center_iff]
  rintro ⟨q, m⟩
  exact Prod.ext (quaternion_a2_comm q) (mul_comm _ _)

/-- Canonical embedding of `Q₈` into the central product
`(Q₈ × C₄) ⧸ quaternionCentralKernel`. -/
@[expose] public def quaternionCentralIncl :
    QuaternionGroup 2 →*
      (QuaternionGroup 2 × Multiplicative (ZMod 4)) ⧸ quaternionCentralKernel :=
  (QuotientGroup.mk' quaternionCentralKernel).comp
    (MonoidHom.inl (QuaternionGroup 2) (Multiplicative (ZMod 4)))

@[simp]
public theorem quaternionCentralIncl_apply (q : QuaternionGroup 2) :
    quaternionCentralIncl q = QuotientGroup.mk' quaternionCentralKernel (q, 1) :=
  rfl

private lemma quaternionCentralIncl_injective : Function.Injective quaternionCentralIncl := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  rw [MonoidHom.mem_ker, quaternionCentralIncl_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hq
  have hsq : ((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
      QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ (2 : ℤ) = 1 := by
    ext <;> decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : ((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
        QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ (m + m) = 1 := by
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    rw [hpow] at hk
    exact (Prod.ext_iff.mp hk).1.symm
  · have hpow : ((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
        QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ (2 * m + 1) =
        (QuaternionGroup.a 2, Multiplicative.ofAdd 2) := by
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    rw [hpow] at hk
    have h2 := (Prod.ext_iff.mp hk).2
    have hne : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
    exact absurd h2 hne

/-- The canonical copy of `Q₈` inside `(Q₈ × C₄) ⧸ ⟨(-1, 2)⟩`. -/
@[expose] public def quaternionCentralSubgroup :
    Subgroup ((QuaternionGroup 2 × Multiplicative (ZMod 4)) ⧸ quaternionCentralKernel) :=
  quaternionCentralIncl.range

@[simp]
public theorem mem_quaternionCentralSubgroup
    {x : (QuaternionGroup 2 × Multiplicative (ZMod 4)) ⧸ quaternionCentralKernel} :
    x ∈ quaternionCentralSubgroup ↔ ∃ q : QuaternionGroup 2, quaternionCentralIncl q = x :=
  Iff.rfl

private lemma evalWord_mul_central {G : Type*} [Group G] {n : ℕ} (z : G)
    (hz : ∀ x : G, Commute z x) (w : FreeGroup (Fin n)) (a : Fin n → G) (c : Fin n → ℤ) :
    FreeGroup.evalWord w (fun r ↦ a r * z ^ c r) =
      FreeGroup.evalWord w a *
        z ^ (∑ r : Fin n, Multiplicative.toAdd (FreeGroup.exponentSum w) r * c r) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    simp only [FreeGroup.evalWord_of, FreeGroup.exponentSum_of, toAdd_ofAdd,
      Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | inv_of i =>
    simp only [FreeGroup.evalWord_inv, FreeGroup.evalWord_of, map_inv, FreeGroup.exponentSum_of,
      toAdd_inv, toAdd_ofAdd, FunLike.coe_neg, Pi.neg_apply, Finsupp.single_apply, neg_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_inv_rev, zpow_neg]
    exact (((hz (a i)⁻¹).zpow_left (c i)).inv_left).eq
  | mul u v hu hv =>
    simp only [FreeGroup.evalWord_mul, hu, hv, map_mul, toAdd_mul, FunLike.coe_add, Pi.add_apply]
    have hsum :
        (∑ r : Fin n,
          (Multiplicative.toAdd (FreeGroup.exponentSum u) r +
            Multiplicative.toAdd (FreeGroup.exponentSum v) r) * c r) =
        (∑ r : Fin n, Multiplicative.toAdd (FreeGroup.exponentSum u) r * c r) +
          (∑ r : Fin n, Multiplicative.toAdd (FreeGroup.exponentSum v) r * c r) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsum, zpow_add]
    have hc : Commute
        (z ^ ∑ r : Fin n, Multiplicative.toAdd (FreeGroup.exponentSum u) r * c r)
        (FreeGroup.evalWord v a) :=
      (hz _).zpow_left _
    rw [mul_assoc (FreeGroup.evalWord u a), ← mul_assoc (z ^ _), hc.eq,
      mul_assoc (FreeGroup.evalWord v a), ← mul_assoc (FreeGroup.evalWord u a), ← mul_assoc]

/-- `Q₈ ≤ (Q₈ × C₄) / ⟨(-1, 2)⟩` is **verbally closed**: every single word equation solvable in
`(Q₈ × C₄) / ⟨(-1, 2)⟩` is already solvable in `Q₈`. -/
public theorem isVerballyClosed_quaternionCentralSubgroup :
    quaternionCentralSubgroup.IsVerballyClosed := by
  let G := (QuaternionGroup 2 × Multiplicative (ZMod 4)) ⧸ quaternionCentralKernel
  let z : G := QuotientGroup.mk' quaternionCentralKernel (1, Multiplicative.ofAdd 1)
  have hz_comm : ∀ x : G, Commute z x := by
    intro x
    obtain ⟨⟨q, m⟩, rfl⟩ := QuotientGroup.mk'_surjective quaternionCentralKernel x
    change QuotientGroup.mk' quaternionCentralKernel ((1, Multiplicative.ofAdd 1) * (q, m)) =
      QuotientGroup.mk' quaternionCentralKernel ((q, m) * (1, Multiplicative.ofAdd 1))
    congr 1; exact Prod.ext (by simp) (mul_comm _ _)
  have hz_sq : z ^ (2 : ℕ) = quaternionCentralIncl (QuaternionGroup.a 2) := by
    rw [eq_comm, ← mul_inv_eq_one, quaternionCentralIncl_apply]
    change QuotientGroup.mk' quaternionCentralKernel
      ((QuaternionGroup.a 2, 1) * ((1, Multiplicative.ofAdd 1) ^ (2 : ℕ))⁻¹) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨1, ?_⟩
    simp only [zpow_one]
    ext <;> decide
  have hz_four : z ^ (4 : ℕ) = 1 := by
    change QuotientGroup.mk' quaternionCentralKernel ((1, Multiplicative.ofAdd 1) ^ (4 : ℕ)) = 1
    have h1 : ((1, Multiplicative.ofAdd 1) : QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ 4 =
        1 := by ext <;> decide
    rw [h1, map_one]
  have hz_not_mem : z ∉ quaternionCentralSubgroup := by
    have hval : ∀ q' : QuaternionGroup 2,
        ((q', (1 : Multiplicative (ZMod 4))) * (1, Multiplicative.ofAdd 1)⁻¹).2 =
          Multiplicative.ofAdd (3 : ZMod 4) := by decide
    rintro ⟨q, hq⟩
    rw [quaternionCentralIncl_apply, ← mul_inv_eq_one] at hq
    change QuotientGroup.mk' quaternionCentralKernel
      ((q, 1) * (1, Multiplicative.ofAdd 1)⁻¹) = 1 at hq
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hq
    have h2 : (((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
        QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ k).2 = Multiplicative.ofAdd (3 : ZMod 4) :=
      (Prod.ext_iff.mp hk).2.trans (hval q)
    have hsq : ((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
        QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ (2 : ℤ) = 1 := by ext <;> decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpow : ((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
          QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ (m + m) = 1 := by
        rw [← two_mul, zpow_mul, hsq, one_zpow]
      rw [hpow] at h2
      have hne : (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 3 := by decide
      exact hne h2
    · have hpow : ((QuaternionGroup.a 2, Multiplicative.ofAdd 2) :
          QuaternionGroup 2 × Multiplicative (ZMod 4)) ^ (2 * m + 1) =
          (QuaternionGroup.a 2, Multiplicative.ofAdd 2) := by
        rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
      rw [hpow] at h2
      have hne : Multiplicative.ofAdd (2 : ZMod 4) ≠ Multiplicative.ofAdd 3 := by decide
      exact hne h2
  have hdecomp : ∀ x : G, ∃ (q : QuaternionGroup 2) (c : ℤ),
      x = quaternionCentralIncl q * z ^ c := by
    intro x
    obtain ⟨⟨q, m⟩, rfl⟩ := QuotientGroup.mk'_surjective quaternionCentralKernel x
    refine ⟨q, (Multiplicative.toAdd m).val, ?_⟩
    change QuotientGroup.mk' quaternionCentralKernel (q, m) =
      QuotientGroup.mk' quaternionCentralKernel
        ((q, 1) * (1, Multiplicative.ofAdd 1) ^ ((Multiplicative.toAdd m).val : ℤ))
    apply congrArg (QuotientGroup.mk' quaternionCentralKernel)
    have hsnd : ∀ (k : ℕ) (a : QuaternionGroup 2) (b : Multiplicative (ZMod 4)),
        ((a, b) ^ k).2 = b ^ k := fun k a b ↦ by
      induction k with
      | zero => rfl
      | succ k _ => simp [pow_succ]
    apply Prod.ext
    · simp
    · simp only [Prod.snd_mul, one_mul]
      rw [zpow_natCast, hsnd, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]
  intro n w ⟨h, hh⟩ ⟨g, hg⟩
  choose q c hgc using fun r ↦ hdecomp (g r)
  have hge : (fun r ↦ quaternionCentralIncl (q r) * z ^ c r) = g := funext fun r ↦ (hgc r).symm
  rw [← hge, evalWord_mul_central z hz_comm] at hg
  let E : ℤ := ∑ r : Fin n, Multiplicative.toAdd (FreeGroup.exponentSum w) r * c r
  have hq_eval : FreeGroup.evalWord w (fun r ↦ quaternionCentralIncl (q r)) =
      quaternionCentralIncl (FreeGroup.evalWord w q) :=
    (FreeGroup.map_evalWord quaternionCentralIncl w q).symm
  rw [hq_eval] at hg
  have hz_sq_z : z ^ (2 : ℤ) = quaternionCentralIncl (QuaternionGroup.a 2) := by
    exact_mod_cast hz_sq
  have hzE_mem : z ^ E ∈ quaternionCentralSubgroup := by
    have hsub : z ^ E = (quaternionCentralIncl (FreeGroup.evalWord w q))⁻¹ * h := by
      change quaternionCentralIncl (FreeGroup.evalWord w q) * z ^ E = h at hg
      rw [← hg]; group
    rw [hsub]
    exact quaternionCentralSubgroup.mul_mem
      (quaternionCentralSubgroup.inv_mem ⟨FreeGroup.evalWord w q, rfl⟩) hh
  have hE_even : Even E := by
    by_contra hodd
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hodd
    have hzE : z ^ E = z * (quaternionCentralIncl (QuaternionGroup.a 2)) ^ k := by
      rw [hk, add_comm, zpow_add, zpow_one, zpow_mul, hz_sq_z]
    rw [hzE] at hzE_mem
    have hz_in : z ∈ quaternionCentralSubgroup := by
      have : z = (z * (quaternionCentralIncl (QuaternionGroup.a 2)) ^ k) *
          ((quaternionCentralIncl (QuaternionGroup.a 2)) ^ k)⁻¹ := by group
      rw [this]
      exact quaternionCentralSubgroup.mul_mem hzE_mem
        (quaternionCentralSubgroup.inv_mem (quaternionCentralSubgroup.zpow_mem ⟨_, rfl⟩ _))
    exact hz_not_mem hz_in
  obtain ⟨k, hk⟩ := hE_even
  have ha2_sq : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (2 : ℤ) = 1 := by decide
  have hzE_cases : z ^ E = 1 ∨ z ^ E = quaternionCentralIncl (QuaternionGroup.a 2) := by
    have hzE : z ^ E = quaternionCentralIncl ((QuaternionGroup.a 2) ^ k) := by
      rw [hk, ← two_mul, zpow_mul, hz_sq_z, map_zpow]
    rw [hzE]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have h1 : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (m + m) = 1 := by
        rw [← two_mul, zpow_mul, ha2_sq, one_zpow]
      rw [h1, map_one]
    · right
      have h1 : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (2 * m + 1) = QuaternionGroup.a 2 := by
        rw [zpow_add, zpow_mul, ha2_sq, one_zpow, one_mul, zpow_one]
      rw [h1]
  rcases hzE_cases with h1 | h2
  · rw [h1, mul_one] at hg
    refine ⟨fun r ↦ ⟨quaternionCentralIncl (q r), ⟨q r, rfl⟩⟩, Subtype.ext ?_⟩
    change quaternionCentralSubgroup.subtype
      (FreeGroup.evalWord w fun r ↦ ⟨quaternionCentralIncl (q r), ⟨q r, rfl⟩⟩) = h
    rw [FreeGroup.map_evalWord quaternionCentralSubgroup.subtype w
      (fun r ↦ ⟨quaternionCentralIncl (q r), ⟨q r, rfl⟩⟩)]
    change FreeGroup.evalWord w (fun r ↦ quaternionCentralIncl (q r)) = h
    rw [hq_eval]
    exact hg
  · by_cases hodd_exp : ∃ r₀ : Fin n, Odd (Multiplicative.toAdd (FreeGroup.exponentSum w) r₀)
    · obtain ⟨r₀, hr₀⟩ := hodd_exp
      let q' : Fin n → QuaternionGroup 2 :=
        fun r ↦ if r = r₀ then q r * QuaternionGroup.a 2 else q r
      have ha2_comm : ∀ x : QuaternionGroup 2, Commute (QuaternionGroup.a 2) x :=
        fun x ↦ (quaternion_a2_comm x).symm
      have heval_q' : FreeGroup.evalWord w q' = FreeGroup.evalWord w q * QuaternionGroup.a 2 := by
        have hq'eq : (fun r ↦ q r * (QuaternionGroup.a 2) ^ (if r = r₀ then (1 : ℤ) else 0)) =
            q' := by
          ext r; dsimp only [q']; split_ifs <;> simp
        rw [← hq'eq, evalWord_mul_central (QuaternionGroup.a 2) ha2_comm]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        obtain ⟨t, ht⟩ := hr₀
        have hpow : (QuaternionGroup.a 2 : QuaternionGroup 2) ^
            Multiplicative.toAdd (FreeGroup.exponentSum w) r₀ = QuaternionGroup.a 2 := by
          rw [ht, zpow_add, zpow_mul, ha2_sq, one_zpow, one_mul, zpow_one]
        rw [hpow]
      refine ⟨fun r ↦ ⟨quaternionCentralIncl (q' r), ⟨q' r, rfl⟩⟩, Subtype.ext ?_⟩
      change quaternionCentralSubgroup.subtype
        (FreeGroup.evalWord w fun r ↦ ⟨quaternionCentralIncl (q' r), ⟨q' r, rfl⟩⟩) = h
      rw [FreeGroup.map_evalWord quaternionCentralSubgroup.subtype w
        (fun r ↦ ⟨quaternionCentralIncl (q' r), ⟨q' r, rfl⟩⟩)]
      change FreeGroup.evalWord w (fun r ↦ quaternionCentralIncl (q' r)) = h
      rw [show (fun r ↦ quaternionCentralIncl (q' r)) = quaternionCentralIncl ∘ q' from rfl,
        ← FreeGroup.map_evalWord quaternionCentralIncl w q', heval_q', map_mul, ← h2]
      exact hg
    · have hall_even : ∀ r : Fin n, Even (Multiplicative.toAdd (FreeGroup.exponentSum w) r) := by
        intro r; by_contra ho
        exact hodd_exp ⟨r, Int.not_even_iff_odd.mp ho⟩
      let p : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      have hp_neg : ∀ x : ZMod 4, p (-x) = p x := fun x ↦ by fin_cases x <;> decide
      have hp_two : p 2 = 0 := by decide
      let πQ : QuaternionGroup 2 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
        { toFun := fun q ↦ match q with
            | QuaternionGroup.a i => (Multiplicative.ofAdd (p i), 1)
            | QuaternionGroup.xa i => (Multiplicative.ofAdd (p i), Multiplicative.ofAdd 1)
          map_one' := by change (Multiplicative.ofAdd (p 0), 1) = (1, 1); simp
          map_mul' := fun x y ↦ by
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rcases x with i | i <;> rcases y with j | j <;> apply Prod.ext <;>
              simp [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
                QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, sub_eq_add_neg,
                hp_neg, hp_two, add_comm, ← ofAdd_add, h11] }
      have hV4_sq : ∀ y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
          y ^ (2 : ℤ) = 1 := by
        rintro ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> decide
      have hker_πQ : ∀ x : QuaternionGroup 2, πQ x = 1 → x = 1 ∨ x = QuaternionGroup.a 2 := by
        intro x hx
        rcases x with i | i <;> fin_cases i
        · left; rfl
        · exact absurd (by simpa [πQ, p] using hx) (by decide)
        · right; rfl
        · exact absurd (by simpa [πQ, p] using hx) (by decide)
        · simp [πQ, p] at hx
        · simp [πQ, p] at hx
        · simp [πQ, p] at hx
        · simp [πQ, p] at hx
      have heval_πQ : ∀ u : Fin n → QuaternionGroup 2, FreeGroup.evalWord w (πQ ∘ u) = 1 := by
        intro u
        rw [FreeGroup.evalWord_eq_prod_zpow_exponentSum]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        obtain ⟨m, hm⟩ := hall_even r
        rw [hm, ← two_mul, zpow_mul, hV4_sq, one_zpow]
      have hπq : πQ (FreeGroup.evalWord w q) = 1 := by
        rw [FreeGroup.map_evalWord πQ w q]
        exact heval_πQ q
      rcases hker_πQ _ hπq with hq1 | hqa2
      · have hh_a2 : h = quaternionCentralIncl (QuaternionGroup.a 2) := by
          change (⟨h, hh⟩ : quaternionCentralSubgroup).val = _
          rw [← hg, hq1, map_one, one_mul, h2]
        have hnot_id : ∃ u : Fin n → QuaternionGroup 2, FreeGroup.evalWord w u ≠ 1 := by
          by_contra htriv
          push Not at htriv
          let u₀ : Fin n → QuaternionGroup 2 := fun r ↦ QuaternionGroup.a (c r : ZMod 4)
          have hu₀ : FreeGroup.evalWord w u₀ = 1 := htriv u₀
          let aEmbed : Multiplicative (ZMod 4) →* QuaternionGroup 2 :=
            { toFun := fun m ↦ QuaternionGroup.a (Multiplicative.toAdd m)
              map_one' := rfl
              map_mul' := fun x y ↦ rfl }
          have hu₀_eq : FreeGroup.evalWord w
              (fun r ↦ aEmbed (Multiplicative.ofAdd (c r : ZMod 4))) = 1 := hu₀
          change FreeGroup.evalWord w (aEmbed ∘ fun r ↦ Multiplicative.ofAdd (c r : ZMod 4)) = 1
            at hu₀_eq
          rw [← FreeGroup.map_evalWord aEmbed w,
            FreeGroup.evalWord_eq_prod_zpow_exponentSum] at hu₀_eq
          have hsum4 : ∏ r : Fin n, (Multiplicative.ofAdd (c r : ZMod 4)) ^
              Multiplicative.toAdd (FreeGroup.exponentSum w) r =
              Multiplicative.ofAdd (E : ZMod 4) := by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_prod, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, E, Int.cast_sum,
              Int.cast_mul]
          rw [hsum4] at hu₀_eq
          have hE4 : (E : ZMod 4) = 0 := by
            have h0 : (QuaternionGroup.a (E : ZMod 4) : QuaternionGroup 2) =
                QuaternionGroup.a 0 := by
              change aEmbed (Multiplicative.ofAdd (E : ZMod 4)) = 1
              exact hu₀_eq
            injection h0
          have h4dvd : (4 : ℤ) ∣ E := (ZMod.intCast_zmod_eq_zero_iff_dvd E 4).mp hE4
          obtain ⟨t, ht⟩ := h4dvd
          have hz_four_z : z ^ (4 : ℤ) = 1 := by exact_mod_cast hz_four
          have hzE1 : z ^ E = 1 := by
            rw [ht, zpow_mul, hz_four_z, one_zpow]
          have hne : (1 : G) ≠ quaternionCentralIncl (QuaternionGroup.a 2) := by
            intro h1
            have : (1 : QuaternionGroup 2) = QuaternionGroup.a 2 :=
              quaternionCentralIncl_injective ((map_one quaternionCentralIncl).trans h1)
            have : (1 : QuaternionGroup 2) ≠ QuaternionGroup.a 2 := by decide
            exact this ‹_›
          exact hne (hzE1.symm.trans h2)
        obtain ⟨u, hu⟩ := hnot_id
        have hπu : πQ (FreeGroup.evalWord w u) = 1 := by
          rw [FreeGroup.map_evalWord πQ w u]
          exact heval_πQ u
        rcases hker_πQ _ hπu with hu1 | hua2
        · exact absurd hu1 hu
        · refine ⟨fun r ↦ ⟨quaternionCentralIncl (u r), ⟨u r, rfl⟩⟩, Subtype.ext ?_⟩
          change quaternionCentralSubgroup.subtype
            (FreeGroup.evalWord w fun r ↦ ⟨quaternionCentralIncl (u r), ⟨u r, rfl⟩⟩) = h
          rw [FreeGroup.map_evalWord quaternionCentralSubgroup.subtype w
            (fun r ↦ ⟨quaternionCentralIncl (u r), ⟨u r, rfl⟩⟩)]
          change FreeGroup.evalWord w (fun r ↦ quaternionCentralIncl (u r)) = h
          rw [show (fun r ↦ quaternionCentralIncl (u r)) = quaternionCentralIncl ∘ u from rfl,
            ← FreeGroup.map_evalWord quaternionCentralIncl w u, hua2, ← hh_a2]
      · have hh1 : h = 1 := by
          have ha2_mul : QuaternionGroup.a 2 * QuaternionGroup.a 2 = (1 : QuaternionGroup 2) := by
            decide
          change (⟨h, hh⟩ : quaternionCentralSubgroup).val = 1
          rw [← hg, hqa2, h2, ← map_mul, ha2_mul, map_one]
        refine ⟨fun _ ↦ 1, Subtype.ext ?_⟩
        change quaternionCentralSubgroup.subtype
          (FreeGroup.evalWord w fun _ : Fin n ↦ (1 : quaternionCentralSubgroup)) = h
        rw [FreeGroup.map_evalWord quaternionCentralSubgroup.subtype w (fun _ ↦ 1)]
        change FreeGroup.evalWord w (fun _ : Fin n ↦ (1 : G)) = h
        have hone : ∀ x : FreeGroup (Fin n),
            FreeGroup.evalWord x (fun _ : Fin n ↦ (1 : G)) = 1 := fun x ↦ by
          induction x using FreeGroup.induction_on with
          | one => simp
          | of _ => simp
          | inv_of _ => simp
          | mul u v hu hv => simp [hu, hv]
        rw [hh1, hone w]

/-- `Q₈ ≤ (Q₈ × C₄) / ⟨(-1, 2)⟩` is **not relatively algebraically closed**: the 3-equation
system `x² = a 2`, `[x, a 1] = 1`, `[x, xa 0] = 1` is solved by the central element `z` in `G`,
but has no solution in `Q₈`. -/
public theorem not_isRelAlgebraicallyClosed_quaternionCentralSubgroup :
    ¬ quaternionCentralSubgroup.IsRelAlgebraicallyClosed := by
  intro hrac
  let G := (QuaternionGroup 2 × Multiplicative (ZMod 4)) ⧸ quaternionCentralKernel
  let H := quaternionCentralSubgroup
  let c₀ : H := ⟨quaternionCentralIncl (QuaternionGroup.a 2), QuaternionGroup.a 2, rfl⟩
  let c₁ : H := ⟨quaternionCentralIncl (QuaternionGroup.a 1), QuaternionGroup.a 1, rfl⟩
  let c₂ : H := ⟨quaternionCentralIncl (QuaternionGroup.xa 0), QuaternionGroup.xa 0, rfl⟩
  let eq1 : GX H (Fin 1) := Monoid.Coprod.inr (FreeGroup.of 0 ^ 2) * (Monoid.Coprod.inl c₀)⁻¹
  let eq2 : GX H (Fin 1) :=
    Monoid.Coprod.inr (FreeGroup.of 0) * Monoid.Coprod.inl c₁ *
      (Monoid.Coprod.inr (FreeGroup.of 0))⁻¹ * (Monoid.Coprod.inl c₁)⁻¹
  let eq3 : GX H (Fin 1) :=
    Monoid.Coprod.inr (FreeGroup.of 0) * Monoid.Coprod.inl c₂ *
      (Monoid.Coprod.inr (FreeGroup.of 0))⁻¹ * (Monoid.Coprod.inl c₂)⁻¹
  let S : Set (GX H (Fin 1)) := {eq1, eq2, eq3}
  have hS_fin : S.Finite := by simp [S]
  let z : G := QuotientGroup.mk' quaternionCentralKernel (1, Multiplicative.ofAdd 1)
  have hz_sol : (fun _ : Fin 1 ↦ z) ∈ V H.subtype S := by
    rw [mem_V]
    have hz_sq : z ^ (2 : ℕ) = quaternionCentralIncl (QuaternionGroup.a 2) := by
      rw [eq_comm, ← mul_inv_eq_one, quaternionCentralIncl_apply]
      change QuotientGroup.mk' quaternionCentralKernel
        ((QuaternionGroup.a 2, 1) * ((1, Multiplicative.ofAdd 1) ^ (2 : ℕ))⁻¹) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine ⟨1, ?_⟩
      simp only [zpow_one]; ext <;> decide
    have hz_comm : ∀ x : G, Commute z x := fun x ↦ by
      obtain ⟨⟨q, m⟩, rfl⟩ := QuotientGroup.mk'_surjective quaternionCentralKernel x
      change QuotientGroup.mk' quaternionCentralKernel ((1, Multiplicative.ofAdd 1) * (q, m)) =
        QuotientGroup.mk' quaternionCentralKernel ((q, m) * (1, Multiplicative.ofAdd 1))
      congr 1; ext <;> simp [mul_comm]
    rintro s (rfl | rfl | rfl)
    · simp [eq1, hz_sq, c₀]
    · simp only [eq2, map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of, eval_inl,
        Subgroup.coe_subtype]
      rw [(hz_comm _).eq]
      group
    · simp only [eq3, map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of, eval_inl,
        Subgroup.coe_subtype]
      rw [(hz_comm _).eq]
      group
  obtain ⟨v, hv⟩ := hrac 1 S hS_fin ⟨_, hz_sol⟩
  obtain ⟨q, hq⟩ := (v 0).property
  have h1 := mem_V.mp hv eq1 (by simp [S])
  have h2 := mem_V.mp hv eq2 (by simp [S])
  have h3 := mem_V.mp hv eq3 (by simp [S])
  have heq1 : q ^ (2 : ℕ) = QuaternionGroup.a 2 := by
    apply quaternionCentralIncl_injective
    have h1' : (v 0 : H) ^ (2 : ℕ) = c₀ := by
      simpa [eq1, mul_inv_eq_one, pow_two] using h1
    have h1'' : ((v 0 : H) : G) ^ (2 : ℕ) = (c₀ : G) := by
      simpa using congrArg Subtype.val h1'
    rw [← hq, ← map_pow] at h1''
    exact h1''
  have heq2 : q * QuaternionGroup.a 1 = QuaternionGroup.a 1 * q := by
    apply quaternionCentralIncl_injective
    have h2' : (v 0 : H) * c₁ * (v 0 : H)⁻¹ * c₁⁻¹ = 1 := by simpa [eq2] using h2
    have h2'' : (v 0 : H) * c₁ = c₁ * (v 0 : H) := by
      calc (v 0 : H) * c₁ = ((v 0 : H) * c₁ * (v 0 : H)⁻¹ * c₁⁻¹) * c₁ * (v 0 : H) := by group
        _ = 1 * c₁ * (v 0 : H) := by rw [h2']
        _ = c₁ * (v 0 : H) := by group
    have h2''' : ((v 0 : H) : G) * (c₁ : G) = (c₁ : G) * ((v 0 : H) : G) := by
      simpa using congrArg Subtype.val h2''
    rw [← hq, ← map_mul, ← map_mul] at h2'''
    exact h2'''
  have heq3 : q * QuaternionGroup.xa 0 = QuaternionGroup.xa 0 * q := by
    apply quaternionCentralIncl_injective
    have h3' : (v 0 : H) * c₂ * (v 0 : H)⁻¹ * c₂⁻¹ = 1 := by simpa [eq3] using h3
    have h3'' : (v 0 : H) * c₂ = c₂ * (v 0 : H) := by
      calc (v 0 : H) * c₂ = ((v 0 : H) * c₂ * (v 0 : H)⁻¹ * c₂⁻¹) * c₂ * (v 0 : H) := by group
        _ = 1 * c₂ * (v 0 : H) := by rw [h3']
        _ = c₂ * (v 0 : H) := by group
    have h3''' : ((v 0 : H) : G) * (c₂ : G) = (c₂ : G) * ((v 0 : H) : G) := by
      simpa using congrArg Subtype.val h3''
    rw [← hq, ← map_mul, ← map_mul] at h3'''
    exact h3'''
  have hno : ∀ q : QuaternionGroup 2,
      q * QuaternionGroup.a 1 = QuaternionGroup.a 1 * q →
      q * QuaternionGroup.xa 0 = QuaternionGroup.xa 0 * q →
      q ^ (2 : ℕ) ≠ QuaternionGroup.a 2 := by
    intro x
    rcases x with i | i <;> fin_cases i <;> decide
  exact hno q heq2 heq3 heq1

/-- Consequently, `Q₈ ≤ (Q₈ × C₄) / ⟨(-1, 2)⟩` is not a retract. -/
public theorem not_isRetract_quaternionCentralSubgroup :
    ¬ quaternionCentralSubgroup.IsRetract :=
  fun hr ↦ not_isRelAlgebraicallyClosed_quaternionCentralSubgroup hr.isRelAlgebraicallyClosed

/-! ### 3. Separating `IsRelAlgebraicallyClosed` from `IsInfAlgebraicallyClosed` and `IsRetract` -/

private lemma exists_finset_coeff_support_gx {A : ℕ → Type*} [∀ k, Group (A k)] {X : Type*}
    (s : GX (finitelySupportedPi A) X) :
    ∃ T : Finset ℕ, ∀ (v' : X → finitelySupportedPi A) (k : ℕ),
      k ∉ T → (∀ x, (v' x : ∀ j, A j) k = 1) →
      (eval (.id (finitelySupportedPi A)) v' s : ∀ j, A j) k = 1 := by
  classical
  induction s using Monoid.Coprod.induction_on with
  | inl h =>
    refine ⟨(Iff.mp mem_finitelySupportedPi_iff h.property).toFinset, fun v' k hk _ ↦ ?_⟩
    simpa [Set.Finite.mem_toFinset] using hk
  | inr w =>
    refine ⟨∅, fun v' k _ hvk ↦ ?_⟩
    simp only [eval_inr]
    induction w using FreeGroup.induction_on with
    | one => simp
    | of x => simpa using hvk x
    | inv_of x => simp [hvk x]
    | mul u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
  | mul s₁ s₂ hs₁ hs₂ =>
    obtain ⟨T₁, hT₁⟩ := hs₁
    obtain ⟨T₂, hT₂⟩ := hs₂
    refine ⟨T₁ ∪ T₂, fun v' k hk hvk ↦ ?_⟩
    have hk₁ : k ∉ T₁ := fun h ↦ hk (Finset.mem_union_left T₂ h)
    have hk₂ : k ∉ T₂ := fun h ↦ hk (Finset.mem_union_right T₁ h)
    simp only [map_mul, Subgroup.coe_mul, Pi.mul_apply]
    rw [hT₁ v' k hk₁ hvk, hT₂ v' k hk₂ hvk, one_mul]

private lemma eval_finitelySupportedPi_coord_eq {A : ℕ → Type*} [∀ k, Group (A k)] {X : Type*}
    (v : X → ∀ k, A k) (v' : X → finitelySupportedPi A) (k : ℕ)
    (hvk : ∀ x, (v' x : ∀ j, A j) k = v x k) (s : GX (finitelySupportedPi A) X) :
    (eval (.id (finitelySupportedPi A)) v' s : ∀ j, A j) k =
      eval (finitelySupportedPi A).subtype v s k := by
  let p : (∀ j, A j) →* A k := Pi.evalMonoidHom A k
  have h1 : p (eval (.id (finitelySupportedPi A)) v' s : ∀ j, A j) =
      eval (p.comp (finitelySupportedPi A).subtype) (fun x ↦ (v' x : ∀ j, A j) k) s := by
    have hcomp : (p.comp (finitelySupportedPi A).subtype).comp
          (eval (.id (finitelySupportedPi A)) v') =
        eval (p.comp (finitelySupportedPi A).subtype) (fun x ↦ (v' x : ∀ j, A j) k) := by
      rw [MonoidHom.comp_eval, MonoidHom.comp_id]
      rfl
    exact DFunLike.congr_fun hcomp s
  have h2 : p (eval (finitelySupportedPi A).subtype v s) =
      eval (p.comp (finitelySupportedPi A).subtype) (fun x ↦ v x k) s :=
    DFunLike.congr_fun (MonoidHom.comp_eval p (ι := (finitelySupportedPi A).subtype) (v := v)) s
  have hv_eq : (fun x ↦ (v' x : ∀ j, A j) k) = (fun x ↦ v x k) := funext hvk
  rw [hv_eq] at h1
  exact h1.trans h2.symm

/-- For every family of groups `A : ℕ → Type*`, the restricted direct product
`Subgroup.finitelySupportedPi A` is **relatively algebraically closed** in `∀ k, A k`. -/
public theorem isRelAlgebraicallyClosed_finitelySupportedPi
    (A : ℕ → Type*) [∀ k, Group (A k)] :
    (finitelySupportedPi A).IsRelAlgebraicallyClosed := by
  classical
  intro n S hS ⟨v, hv⟩
  choose T_of hT_of using fun s : GX (finitelySupportedPi A) (Fin n) ↦
    exists_finset_coeff_support_gx s
  let T : Finset ℕ := hS.toFinset.biUnion T_of
  let v' : Fin n → finitelySupportedPi A := fun i ↦
    ⟨fun k ↦ if k ∈ T then v i k else 1,
      (Iff.mpr (mem_finitelySupportedPi_iff (G := A)) (by
        refine Set.Finite.subset T.finite_toSet fun k hk ↦ ?_
        rw [Set.mem_ofPred_eq] at hk
        by_contra hkT
        simp only [Finset.mem_coe] at hkT
        exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hkT)))⟩
  refine ⟨v', mem_V.mpr fun s hs ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  by_cases hkT : k ∈ T
  · rw [eval_finitelySupportedPi_coord_eq v v' k (fun i ↦ by simp [v', hkT]) s]
    exact congrFun (mem_V.mp hv s hs) k
  · have hks : k ∉ T_of s := fun h ↦
      hkT (Finset.mem_biUnion.mpr ⟨s, hS.mem_toFinset.mpr hs, h⟩)
    exact hT_of s v' k hks (fun i ↦ by simp [v', hkT])

private def singleCoord {A : ℕ → Type*} [∀ k, Group (A k)] (k : ℕ) (a : A k) :
    finitelySupportedPi A :=
  ⟨fun j ↦ if h : j = k then h ▸ a else 1,
    (Iff.mpr (mem_finitelySupportedPi_iff (G := A)) (by
      refine (Set.finite_singleton k).subset fun j hj ↦ ?_
      rw [Set.mem_ofPred_eq] at hj
      by_contra hjk
      simp only [Set.mem_singleton_iff] at hjk
      exact hj (dite_eq_right_iff.mpr fun h ↦ absurd h hjk)))⟩

/-- The restricted direct product `Subgroup.finitelySupportedPi (fun _ ↦ S₃)` inside `ℕ → S₃` is
relatively algebraically closed yet **not infinitely algebraically closed** (and hence not a
retract). -/
public theorem not_isInfAlgebraicallyClosed_finitelySupportedPi_permFinThree :
    ¬ (finitelySupportedPi (fun _ : ℕ ↦ Equiv.Perm (Fin 3))).IsInfAlgebraicallyClosed := by
  intro hinf
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let c : Equiv.Perm (Fin 3) := τ * σ * τ⁻¹ * σ⁻¹
  have hc_ne : c ≠ 1 := by decide
  let eqOf : ℕ → GX (finitelySupportedPi (fun _ : ℕ ↦ Equiv.Perm (Fin 3))) (Fin 1) := fun k ↦
    Monoid.Coprod.inr (FreeGroup.of 0) * Monoid.Coprod.inl (singleCoord k σ) *
      (Monoid.Coprod.inr (FreeGroup.of 0))⁻¹ *
      (Monoid.Coprod.inl (singleCoord k σ))⁻¹ *
      (Monoid.Coprod.inl (singleCoord k c))⁻¹
  let S : Set (GX (finitelySupportedPi (fun _ : ℕ ↦ Equiv.Perm (Fin 3))) (Fin 1)) :=
    Set.range eqOf
  have hsol : (fun _ : Fin 1 ↦ (fun _ : ℕ ↦ τ)) ∈
      V (finitelySupportedPi (fun _ : ℕ ↦ Equiv.Perm (Fin 3))).subtype S := by
    rw [mem_V]
    rintro _ ⟨k, rfl⟩
    ext j
    simp only [eqOf, map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of, eval_inl,
      Subgroup.coe_subtype, Pi.mul_apply, Pi.inv_apply, Pi.one_apply, singleCoord]
    by_cases hjk : j = k
    · subst hjk
      simp [c]
    · simp [hjk]
  obtain ⟨v, hv⟩ := hinf 1 S ⟨_, hsol⟩
  obtain ⟨k, hk⟩ := (Iff.mp mem_finitelySupportedPi_iff (v 0).property).exists_notMem
  have hvk : (v 0 : ℕ → Equiv.Perm (Fin 3)) k = 1 := by
    by_contra hne
    exact hk hne
  have heq := congrArg
    (fun f : finitelySupportedPi (fun _ : ℕ ↦ Equiv.Perm (Fin 3)) ↦
      (f : ∀ _ : ℕ, Equiv.Perm (Fin 3)) k)
    (mem_V.mp hv (eqOf k) ⟨k, rfl⟩)
  simp only [eqOf, map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of, eval_inl,
    MonoidHom.id_apply, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
    Pi.one_apply, singleCoord, ↓reduceDIte, hvk, one_mul, inv_one, mul_one, mul_inv_cancel,
    OneMemClass.coe_one] at heq
  exact hc_ne (inv_eq_one.mp heq)

/-- Consequently, `Subgroup.finitelySupportedPi (fun _ ↦ S₃)` is not a retract of `ℕ → S₃`. -/
public theorem not_isRetract_finitelySupportedPi_permFinThree :
    ¬ (finitelySupportedPi (fun _ : ℕ ↦ Equiv.Perm (Fin 3))).IsRetract :=
  fun hr ↦
    not_isInfAlgebraicallyClosed_finitelySupportedPi_permFinThree hr.isInfAlgebraicallyClosed

/-- In `G := ∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1)))`, the finitely supported subgroup
`Subgroup.finitelySupportedPi` is **infinitely algebraically closed**. -/
public theorem isInfAlgebraicallyClosed_finitelySupportedPi_zmodPowTwo :
    (finitelySupportedPi
      (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1))))).IsInfAlgebraicallyClosed :=
  (isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_commGroup _).mp
    (isRelAlgebraicallyClosed_finitelySupportedPi _)

/-- Yet `Subgroup.finitelySupportedPi` is **not a retract** of
`∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1)))`, separating `IsInfAlgebraicallyClosed` from
`IsRetract` and showing `[Group.FG G]` in the splitting theorem is essential. -/
public theorem not_isRetract_finitelySupportedPi_zmodPowTwo :
    ¬ (finitelySupportedPi (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1))))).IsRetract := by
  rintro ⟨r, hr⟩
  let A : ℕ → Type := fun k ↦ Multiplicative (ZMod (2 ^ (k + 1)))
  let G := ∀ k : ℕ, A k
  let H := finitelySupportedPi A
  let w : G := fun k ↦ Multiplicative.ofAdd ((2 ^ (k / 2) : ℕ) : ZMod (2 ^ (k + 1)))
  have hw_fin : { k : ℕ | (r w : G) k ≠ 1 }.Finite :=
      Iff.mp mem_finitelySupportedPi_iff (r w).property
  let N : ℕ := hw_fin.toFinset.sup (fun k ↦ k + 1)
  have hrw_pow : (r w : G) ^ (2 ^ N) = 1 := by
    ext k
    simp only [Pi.pow_apply, Pi.one_apply]
    by_cases hk : k ∈ hw_fin.toFinset
    · have hkN : k + 1 ≤ N := Finset.le_sup (f := fun j ↦ j + 1) hk
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 hkN
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
      rw [← ZMod.natCast_eq_zero_iff] at hdvd
      have hdvd' : ((2 ^ N : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by simpa using hdvd
      rw [hdvd', zero_mul]
    · have hk1 : (r w : G) k = 1 := by
        by_contra hne
        exact hk (hw_fin.mem_toFinset.mpr hne)
      simp [hk1]
  let m : ℕ := N + 1
  let h : H :=
    ⟨fun k ↦ if k < 2 * m then w k else 1, Iff.mpr (mem_finitelySupportedPi_iff (G := A)) (by
      refine (Finset.range (2 * m)).finite_toSet.subset fun k hk ↦ ?_
      rw [Set.mem_ofPred_eq] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hk (by simp [hge]))⟩
  let u : G :=
    fun k ↦ if hk : k < 2 * m then 1
      else Multiplicative.ofAdd ((2 ^ (k / 2 - m) : ℕ) : ZMod (2 ^ (k + 1)))
  have hw_eq : w = (h : G) * u ^ (2 ^ m) := by
    ext k
    change w k = (h : G) k * (u k) ^ (2 ^ m)
    dsimp only [h, u]
    by_cases hk : k < 2 * m
    · simp [hk]
    · have hge : 2 * m ≤ k := Nat.le_of_not_lt hk
      have hm_le : m ≤ k / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hadd : m + (k / 2 - m) = k / 2 := Nat.add_sub_cancel' hm_le
      simp only [hk, ↓reduceIte, ↓reduceDIte, one_mul, w]
      rw [← ofAdd_nsmul, nsmul_eq_mul]
      congr 1
      norm_cast
      rw [← pow_add, hadd]
  have hrh : r (h : G) = h := DFunLike.congr_fun hr h
  have hr_eq : (r w : G) = (h : G) * (r u : G) ^ (2 ^ m) := by
    have h1 := congrArg (fun x : H ↦ (x : G)) (congrArg r hw_eq)
    simpa [map_mul, map_pow, hrh] using h1
  have hpow_eq : (r w : G) ^ (2 ^ N) = (h : G) ^ (2 ^ N) * (r u : G) ^ (2 ^ (2 * N + 1)) := by
    rw [hr_eq, mul_pow, ← pow_mul]
    have h2 : 2 ^ m * 2 ^ N = 2 ^ (2 * N + 1) := by
      rw [← pow_add]
      congr 1
      dsimp only [m]
      omega
    rw [h2]
  have hcoord := congrFun (hrw_pow.symm.trans hpow_eq) (2 * N)
  have hru_coord : ((r u : G) (2 * N)) ^ (2 ^ (2 * N + 1)) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
    have h0 : ((2 ^ (2 * N + 1) : ℕ) : ZMod (2 ^ (2 * N + 1))) = 0 := by simp
    rw [h0, zero_mul]
  have hk_lt : 2 * N < 2 * m := by dsimp only [m]; omega
  have hh_coord : ((h : G) (2 * N)) ^ (2 ^ N) =
      Multiplicative.ofAdd ((2 ^ (2 * N) : ℕ) : ZMod (2 ^ (2 * N + 1))) := by
    change ((h : G) (2 * N)) ^ (2 ^ N) = _
    dsimp only [h]
    simp only [hk_lt, ↓reduceIte, w]
    rw [← ofAdd_nsmul, nsmul_eq_mul]
    congr 1
    have hdiv : 2 * N / 2 = N := by omega
    rw [hdiv]
    norm_cast
    rw [← pow_add, two_mul]
  simp only [Pi.one_apply, Pi.mul_apply, Pi.pow_apply] at hcoord
  rw [hh_coord, hru_coord, mul_one] at hcoord
  have h0 : ((2 ^ (2 * N) : ℕ) : ZMod (2 ^ (2 * N + 1))) = 0 := by
    have := congrArg Multiplicative.toAdd hcoord.symm
    simpa using this
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hlt : 2 ^ (2 * N + 1) ≤ 2 ^ (2 * N) :=
    Nat.le_of_dvd (Nat.pow_pos (by omega)) h0
  have hpow_lt : 2 ^ (2 * N) < 2 ^ (2 * N + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  omega

end Subgroup

