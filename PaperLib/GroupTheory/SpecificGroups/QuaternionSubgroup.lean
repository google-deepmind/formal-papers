module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.Subgroup.Interval
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Classification and Cardinality of Subgroups of Finite Dicyclic Groups

For every positive integer $n > 0$, we classify all subgroups of the finite dicyclic (generalized
quaternion) group `QuaternionGroup n` (of order $4n$) into two disjoint families according to
whether a subgroup lies inside the cyclic rotation subgroup `TauCeti.quaternionRotations n` (of
order $2n$), deduce the exact subgroup-count formula $\sigma_1(n) + \sigma_0(2n)$, construct the
explicit isomorphism `dicyclicSubgroup n d j ≃* QuaternionGroup d`, and establish the
cyclic--dicyclic subgroup dichotomy across all $n \in \mathbb{N}$ (including $n = 0$):

1. **Rotation (cyclic) subgroups**: Every subgroup $K \le \mathrm{TauCeti.quaternionRotations}\ n$
   equals `Subgroup.zpowers (QuaternionGroup.a ((2 * n / d : ℕ) : ZMod (2 * n)))` for a unique
   divisor $d \mid 2n$, namely $d = |K|$. The number of subgroups contained in
   `TauCeti.quaternionRotations n` equals `ArithmeticFunction.sigma 0 (2 * n)`.
2. **Non-rotation (dicyclic and order-$4$ cyclic) subgroups**: Every subgroup $H \le Q_n$ with
   $H \not\le \mathrm{TauCeti.quaternionRotations}\ n$ contains some `xa j`, hence contains the
   unique involution `a n = (xa j) ^ 2` of order $2$. Consequently $2 \mid |H \cap A_n|$ and
   $|H \cap A_n| = 2d$ for a unique divisor $d \mid n$ ($1 \le d$), and $H$ equals
   `dicyclicSubgroup n d j = Subgroup.closure {a ((n / d : ℕ) : ZMod (2 * n)), xa j}` (which at
   $d = 1$ specializes to the cyclic subgroup `Subgroup.zpowers (xa j)` of order $4$). Its exact
   elements are `a i` with $(n / d) \mid i$ and `xa k` with $k \equiv j \pmod{n / d}$, yielding an
   explicit bijection `QuaternionGroup.nonRotationSubgroupEquiv` with
   `(d : n.divisors) × ZMod (n / d.1)` of cardinality `ArithmeticFunction.sigma 1 n`.
3. **Total subgroup count and concrete evaluations**: Combining both families gives
   `QuaternionGroup.card_subgroups`, namely
   `Nat.card (Subgroup (QuaternionGroup n)) =`
   `ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 (2 * n)`,
   together with concrete evaluations at $n = 1, 2, 3$ ($3$, $6$, and $8$ subgroups).
4. **Dicyclic subgroup isomorphism and cyclic--dicyclic dichotomy**: For $0 < n$ and $d \mid n$,
   `QuaternionGroup.dicyclicSubgroupMulEquiv` identifies `dicyclicSubgroup n d j` with
   `QuaternionGroup d`. No subgroup isomorphic to `QuaternionGroup d` ($d \ge 2$) lies in
   `TauCeti.quaternionRotations n` (`QuaternionGroup.not_le_rotations_of_mulEquiv_quaternionGroup`),
   every subgroup of `QuaternionGroup n` ($0 < n$) is cyclic or isomorphic to `QuaternionGroup d`
   for some $2 \le d \mid n$ (`QuaternionGroup.isCyclic_or_exists_dvd_mulEquiv_quaternionGroup`),
   and unconditionally for all $n \in \mathbb{N}$ every subgroup of `QuaternionGroup n` is cyclic or
   isomorphic to `QuaternionGroup d` for some $d \in \mathbb{N}$
   (`QuaternionGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup`).

## Main declarations

* `QuaternionGroup.subgroup_eq_zpowers_a_of_le_rotations`,
  `QuaternionGroup.natCard_rotationSubgroups`: classification and count $\sigma_0(2n)$ of rotation
  subgroups of `QuaternionGroup n` ($0 < n$).
* `QuaternionGroup.dicyclicSubgroup`, `QuaternionGroup.dicyclicSubgroup_def`,
  `QuaternionGroup.mem_dicyclicSubgroup_a_iff`, `QuaternionGroup.mem_dicyclicSubgroup_xa_iff`,
  `QuaternionGroup.dicyclicSubgroup_inf_rotations`,
  `QuaternionGroup.natCard_dicyclicSubgroup_inf_rotations`,
  `QuaternionGroup.dicyclicSubgroup_one_eq_zpowers_xa`,
  `QuaternionGroup.isCyclic_dicyclicSubgroup_one`,
  `QuaternionGroup.natCard_dicyclicSubgroup_one`: explicit generator presentation, membership
  criteria, and $d = 1$ cyclic order-$4$ specialization.
* `QuaternionGroup.dicyclicSubgroupMulEquiv`, `QuaternionGroup.natCard_dicyclicSubgroup`,
  `QuaternionGroup.subgroup_closure_a_xa`, `QuaternionGroup.nonRotationSubgroupEquiv`,
  `QuaternionGroup.nonRotationSubgroupEquiv_symm_apply`,
  `QuaternionGroup.natCard_nonRotationSubgroups`: isomorphism with `QuaternionGroup d`,
  classification of non-rotation subgroups, and count $\sigma_1(n)$.
* `QuaternionGroup.card_subgroups`, `QuaternionGroup.card_subgroups_one`,
  `QuaternionGroup.card_subgroups_two`, `QuaternionGroup.card_subgroups_three`: total subgroup
  count $\sigma_1(n) + \sigma_0(2n)$ for $0 < n$ and concrete evaluations at $n = 1, 2, 3$.
* `QuaternionGroup.not_le_rotations_of_mulEquiv_quaternionGroup`,
  `QuaternionGroup.isCyclic_or_exists_dvd_mulEquiv_quaternionGroup`,
  `QuaternionGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup`: intrinsic recognition of
  non-rotation dicyclic subgroups and cyclic--dicyclic dichotomy across all $n \in \mathbb{N}$.

## References

* Joseph E. Marrow, *Strong Gelfand Pairs of the Dihedral and Dicyclic Groups*, arXiv:2508.10756
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuaternionGroup

/-! ### 1. Rotation Subgroups and Divisibility in `ZMod (2 * n)` -/

section RotationSubgroups

private lemma a_pow_nat {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (a i : QuaternionGroup n) ^ k = a (i * (k : ZMod (2 * n))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma inv_a_eq {n : ℕ} (i : ZMod (2 * n)) : (a i : QuaternionGroup n)⁻¹ = a (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [a_mul_a, add_neg_cancel, a_zero])

private lemma inv_xa_eq {n : ℕ} (i : ZMod (2 * n)) :
    (xa i : QuaternionGroup n)⁻¹ = xa ((n : ZMod (2 * n)) + i) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [xa_mul_xa, show (n : ZMod (2 * n)) + (n + i) - i = (2 * n : ℕ) by push_cast; ring,
    ZMod.natCast_self, a_zero]

private lemma a_zpow_int {n : ℕ} (i : ZMod (2 * n)) (k : ℤ) :
    (a i : QuaternionGroup n) ^ k = a (i * (k : ZMod (2 * n))) := by
  cases k with
  | ofNat m => simp [a_pow_nat]
  | negSucc m =>
    rw [zpow_negSucc, a_pow_nat, inv_a_eq]
    congr 1
    push_cast
    ring

private lemma castHom_eq_zero_iff_mem_zpowers_a {n m : ℕ} (hn : 0 < n) (hm : m ∣ 2 * n)
    (i : ZMod (2 * n)) :
    ZMod.castHom hm (ZMod m) i = 0 ↔ a i ∈ Subgroup.zpowers (a (m : ZMod (2 * n))) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hcast : ZMod.castHom hm (ZMod m) i = ((i.val : ℕ) : ZMod m) := by
    rw [← map_natCast (ZMod.castHom hm (ZMod m)), ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [a_zpow_int, Int.cast_natCast, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨k, hk⟩
    rw [a_zpow_int] at hk
    have hkeq : (m : ZMod (2 * n)) * (k : ZMod (2 * n)) = i := a.inj hk
    have h0 : ZMod.castHom hm (ZMod m) i = 0 := by
      rw [← hkeq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [hcast, ZMod.natCast_eq_zero_iff] at h0
    exact h0

private lemma orderOf_a_two_mul_div {n k : ℕ} (hn : 0 < n) (hk : k ∣ 2 * n) :
    orderOf (a ((2 * n / k : ℕ) : ZMod (2 * n))) = k := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← a_one_pow, orderOf_pow, orderOf_a_one, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk),
    Nat.div_div_self hk (by omega)]

private lemma natCard_zpowers_a_two_mul_div {n k : ℕ} (hn : 0 < n) (hk : k ∣ 2 * n) :
    Nat.card (Subgroup.zpowers (a ((2 * n / k : ℕ) : ZMod (2 * n)))) = k := by
  rw [Nat.card_zpowers, orderOf_a_two_mul_div hn hk]

/-- Every subgroup $K \le \mathrm{TauCeti.quaternionRotations}\ n$ of `QuaternionGroup n` ($0 < n$)
equals `Subgroup.zpowers (a ((2 * n / d : ℕ) : ZMod (2 * n)))` for
$d = \mathrm{Nat.card}\ K \mid 2n$. -/
theorem subgroup_eq_zpowers_a_of_le_rotations {n : ℕ} (hn : 0 < n)
    {K : Subgroup (QuaternionGroup n)} (hK : K ≤ TauCeti.quaternionRotations n) :
    Nat.card K ∣ 2 * n ∧ K = Subgroup.zpowers (a ((2 * n / Nat.card K : ℕ) : ZMod (2 * n))) := by
  have : NeZero n := ⟨hn.ne'⟩
  let R := TauCeti.quaternionRotations n
  have hdvd : Nat.card K ∣ 2 * n := by
    have hcard_le : Nat.card (K.subgroupOf R) = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv
    have hd := (K.subgroupOf R).card_subgroup_dvd_card
    rwa [hcard_le, card_quaternionRotations] at hd
  refine ⟨hdvd, ?_⟩
  let Z : Subgroup (QuaternionGroup n) :=
    Subgroup.zpowers (a ((2 * n / Nat.card K : ℕ) : ZMod (2 * n)))
  have hZ : Z ≤ R := Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)
  have hcardZ : Nat.card (Z.subgroupOf R) = Nat.card K := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ).toEquiv]
    exact natCard_zpowers_a_two_mul_div hn hdvd
  have hcardK : Nat.card (K.subgroupOf R) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv
  have hsubEq : K.subgroupOf R = Z.subgroupOf R :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hcardK.trans hcardZ.symm)
  calc
    K = (K.subgroupOf R).map R.subtype := (Subgroup.map_subgroupOf_eq_of_le hK).symm
    _ = (Z.subgroupOf R).map R.subtype := congrArg (Subgroup.map R.subtype) hsubEq
    _ = Z := Subgroup.map_subgroupOf_eq_of_le hZ

/-- For $0 < n$, the number of subgroups of `QuaternionGroup n` contained in the rotation subgroup
`TauCeti.quaternionRotations n` equals `ArithmeticFunction.sigma 0 (2 * n)`. -/
theorem natCard_rotationSubgroups {n : ℕ} (hn : 0 < n) :
    Nat.card (Set.Iic (TauCeti.quaternionRotations n)) = ArithmeticFunction.sigma 0 (2 * n) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Subgroup.natCard_setIic_eq_natCard_subgroup, TauCeti.card_subgroups_eq_card_divisors,
    card_quaternionRotations, ArithmeticFunction.sigma_zero_apply]

end RotationSubgroups

/-! ### 2. Non-Rotation (Dicyclic and Order-4 Cyclic) Subgroups -/

section NonRotationSubgroups

/-- The non-rotation subgroup of `QuaternionGroup n` generated by the rotation
`a ((n / d : ℕ) : ZMod (2 * n))` and the element `xa j`. When $0 < n$ and $d \mid n$, its rotation
part is `zpowers (a ((n / d : ℕ) : ZMod (2 * n)))` of cardinality $2d$, it has cardinality $4d$
(isomorphic to `QuaternionGroup d`), and it depends on $j$ only through $j \bmod (n / d)$. -/
def dicyclicSubgroup (n d : ℕ) (j : ZMod (2 * n)) : Subgroup (QuaternionGroup n) :=
  Subgroup.closure {a ((n / d : ℕ) : ZMod (2 * n)), xa j}

/-- Unfolding equation for `QuaternionGroup.dicyclicSubgroup`. -/
theorem dicyclicSubgroup_def (n d : ℕ) (j : ZMod (2 * n)) :
    dicyclicSubgroup n d j = Subgroup.closure {a ((n / d : ℕ) : ZMod (2 * n)), xa j} :=
  rfl

/-- The generating rotation `a ((n / d : ℕ) : ZMod (2 * n))` lies in `dicyclicSubgroup n d j`. -/
@[simp]
theorem a_div_mem_dicyclicSubgroup (n d : ℕ) (j : ZMod (2 * n)) :
    a ((n / d : ℕ) : ZMod (2 * n)) ∈ dicyclicSubgroup n d j :=
  Subgroup.subset_closure (by simp)

/-- The generating non-rotation `xa j` lies in `dicyclicSubgroup n d j`. -/
@[simp]
theorem xa_mem_dicyclicSubgroup (n d : ℕ) (j : ZMod (2 * n)) :
    xa j ∈ dicyclicSubgroup n d j :=
  Subgroup.subset_closure (by simp)

/-- No `dicyclicSubgroup n d j` is contained in `TauCeti.quaternionRotations n`. -/
@[simp]
theorem dicyclicSubgroup_not_le_rotations (n d : ℕ) (j : ZMod (2 * n)) :
    ¬ dicyclicSubgroup n d j ≤ TauCeti.quaternionRotations n := fun hle ↦
  TauCeti.xa_notMem_quaternionRotations j (hle (xa_mem_dicyclicSubgroup n d j))

private def dicyclicSubgroupAux (n d : ℕ) (hd : d ∣ n) (j : ZMod (2 * n)) :
    Subgroup (QuaternionGroup n) where
  carrier := {g |
    match g with
    | a i =>
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) i = 0
    | xa k =>
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) k =
          ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) j}
  one_mem' := map_zero _
  mul_mem' := by
    let π := ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d))
    have hπn : π (n : ZMod (2 * n)) = 0 := by
      conv_lhs => rw [show (n : ZMod (2 * n)) = (((n / d) * d : ℕ) : ZMod (2 * n)) by
        rw [Nat.div_mul_cancel hd]]
      rw [Nat.cast_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rintro (x | x) (y | y) hx hy
    · change π (x + y) = 0
      rw [map_add, hx, hy, add_zero]
    · change π (y - x) = π j
      rw [map_sub, hx, hy, sub_zero]
    · change π (x + y) = π j
      rw [map_add, hx, hy, add_zero]
    · change π ((n : ZMod (2 * n)) + y - x) = 0
      rw [map_sub, map_add, hπn, zero_add, hx, hy, sub_self]
  inv_mem' := by
    let π := ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d))
    have hπn : π (n : ZMod (2 * n)) = 0 := by
      conv_lhs => rw [show (n : ZMod (2 * n)) = (((n / d) * d : ℕ) : ZMod (2 * n)) by
        rw [Nat.div_mul_cancel hd]]
      rw [Nat.cast_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rintro (x | x) hx
    · rw [inv_a_eq]
      change π (-x) = 0
      rw [map_neg, hx, neg_zero]
    · rw [inv_xa_eq]
      change π ((n : ZMod (2 * n)) + x) = π j
      rw [map_add, hπn, zero_add, hx]

private lemma dicyclicSubgroup_eq_aux {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n)) :
    dicyclicSubgroup n d j = dicyclicSubgroupAux n d hd j := by
  have hm : n / d ∣ 2 * n := dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2
  refine le_antisymm ?_ ?_
  · rw [dicyclicSubgroup, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · change ZMod.castHom hm (ZMod (n / d)) ((n / d : ℕ) : ZMod (2 * n)) = 0
      rw [map_natCast, ZMod.natCast_self]
    · exact rfl
  · rintro (i | k) hg
    · have hi : a i ∈ Subgroup.zpowers (a ((n / d : ℕ) : ZMod (2 * n))) :=
        (castHom_eq_zero_iff_mem_zpowers_a hn hm i).mp hg
      exact Subgroup.zpowers_le.mpr (a_div_mem_dicyclicSubgroup n d j) hi
    · have hsub : ZMod.castHom hm (ZMod (n / d)) (k - j) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hg
      have hrot : a (k - j) ∈ dicyclicSubgroup n d j :=
        Subgroup.zpowers_le.mpr (a_div_mem_dicyclicSubgroup n d j)
          ((castHom_eq_zero_iff_mem_zpowers_a hn hm (k - j)).mp hsub)
      have hmul : xa j * a (k - j) = xa k := by rw [xa_mul_a, add_sub_cancel]
      exact hmul ▸ mul_mem (xa_mem_dicyclicSubgroup n d j) hrot

/-- For $0 < n$ and $d \mid n$, a rotation `a i` lies in `dicyclicSubgroup n d j` if and only if
$i$ maps to $0$ modulo $n / d$. -/
@[simp, grind =]
theorem mem_dicyclicSubgroup_a_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j i : ZMod (2 * n)) :
    a i ∈ dicyclicSubgroup n d j ↔
      ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) i = 0 := by
  rw [dicyclicSubgroup_eq_aux hn hd j]
  rfl

/-- For $0 < n$ and $d \mid n$, an element `xa k` lies in `dicyclicSubgroup n d j` if and only if
$k$ and $j$ have the same image modulo $n / d$. -/
@[simp, grind =]
theorem mem_dicyclicSubgroup_xa_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j k : ZMod (2 * n)) :
    xa k ∈ dicyclicSubgroup n d j ↔
      ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) k =
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) j := by
  rw [dicyclicSubgroup_eq_aux hn hd j]
  rfl

/-- For $0 < n$ and $d \mid n$, the rotation part of `dicyclicSubgroup n d j` is
`Subgroup.zpowers (a ((n / d : ℕ) : ZMod (2 * n)))`. -/
@[simp]
theorem dicyclicSubgroup_inf_rotations {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n)) :
    dicyclicSubgroup n d j ⊓ TauCeti.quaternionRotations n =
      Subgroup.zpowers (a ((n / d : ℕ) : ZMod (2 * n))) := by
  have hm : n / d ∣ 2 * n := dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2
  ext g
  rcases g with i | k
  · rw [Subgroup.mem_inf, mem_dicyclicSubgroup_a_iff hn hd,
      castHom_eq_zero_iff_mem_zpowers_a hn hm]
    exact and_iff_left (TauCeti.a_mem_quaternionRotations i)
  · refine iff_of_false (fun h ↦ TauCeti.xa_notMem_quaternionRotations k h.2) (fun h ↦ ?_)
    exact TauCeti.xa_notMem_quaternionRotations k
      (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _) h)

/-- For $0 < n$ and $d \mid n$, the intersection of `dicyclicSubgroup n d j` with the rotation
subgroup has cardinality $2d$. -/
theorem natCard_dicyclicSubgroup_inf_rotations {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (j : ZMod (2 * n)) :
    Nat.card ↥(dicyclicSubgroup n d j ⊓ TauCeti.quaternionRotations n) = 2 * d := by
  have h2d : 2 * d ∣ 2 * n := mul_dvd_mul_left 2 hd
  have hdiv : 2 * n / (2 * d) = n / d := Nat.mul_div_mul_left n d two_pos
  rw [dicyclicSubgroup_inf_rotations hn hd j, ← hdiv, natCard_zpowers_a_two_mul_div hn h2d]

/-- At $d = 1$, `dicyclicSubgroup n 1 j` reduces to the cyclic subgroup generated by `xa j`
(since `(xa j) ^ 2 = a n`). -/
theorem dicyclicSubgroup_one_eq_zpowers_xa (n : ℕ) (j : ZMod (2 * n)) :
    dicyclicSubgroup n 1 j = Subgroup.zpowers (xa j) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (xa_mem_dicyclicSubgroup n 1 j))
  rw [dicyclicSubgroup_def, Nat.div_one, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [← xa_sq j]
    exact pow_mem (Subgroup.mem_zpowers (xa j)) 2
  · exact Subgroup.mem_zpowers (xa j)

/-- At $d = 1$, `dicyclicSubgroup n 1 j` is cyclic. -/
instance isCyclic_dicyclicSubgroup_one (n : ℕ) (j : ZMod (2 * n)) :
    IsCyclic (dicyclicSubgroup n 1 j) := by
  rw [dicyclicSubgroup_one_eq_zpowers_xa]
  infer_instance

/-- For $0 < n$, `dicyclicSubgroup n 1 j` has cardinality $4$. -/
theorem natCard_dicyclicSubgroup_one {n : ℕ} (hn : 0 < n) (j : ZMod (2 * n)) :
    Nat.card ↥(dicyclicSubgroup n 1 j) = 4 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [dicyclicSubgroup_one_eq_zpowers_xa, Nat.card_zpowers, orderOf_xa]

/-- For $0 < n$, $d \mid n$, and $k \in \mathbb{Z}/(2d)\mathbb{Z}$, the scaled rotation
`a (((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n)))` belongs to
`dicyclicSubgroup n d j`. -/
theorem mem_dicyclicSubgroup_a_mul_cast {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n))
    (k : ZMod (2 * d)) :
    a (((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))) ∈ dicyclicSubgroup n d j := by
  rw [mem_dicyclicSubgroup_a_iff hn hd, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- For $0 < n$, $d \mid n$, and $k \in \mathbb{Z}/(2d)\mathbb{Z}$, the shifted element
`xa (j + ((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n)))` belongs to
`dicyclicSubgroup n d j`. -/
theorem mem_dicyclicSubgroup_xa_add_mul_cast {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n))
    (k : ZMod (2 * d)) :
    xa (j + ((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))) ∈
      dicyclicSubgroup n d j := by
  rw [mem_dicyclicSubgroup_xa_iff hn hd, map_add, map_mul, map_natCast, ZMod.natCast_self,
    zero_mul, add_zero]

private lemma val_mul_cast_div_two {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (k : ZMod (2 * d)) :
    ((((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))).val / (n / d) :
      ZMod (2 * d)) = k := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero (2 * d) := ⟨by omega⟩
  rw [ZMod.cast_eq_val, ← Nat.cast_mul, ZMod.val_natCast_of_lt, Nat.mul_div_right _ hm_pos,
    ZMod.natCast_zmod_val]
  calc (n / d) * k.val < (n / d) * (2 * d) := Nat.mul_lt_mul_of_pos_left k.val_lt hm_pos
    _ = 2 * ((n / d) * d) := by ring
    _ = 2 * n := by rw [Nat.div_mul_cancel hd]

private lemma mul_cast_div_eq_of_castHom_eq_zero_two {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    {x : ZMod (2 * n)}
    (hx : ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) x = 0) :
    ((n / d : ℕ) : ZMod (2 * n)) *
      (ZMod.cast ((x.val / (n / d) : ℕ) : ZMod (2 * d)) : ZMod (2 * n)) = x := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero (2 * d) := ⟨by omega⟩
  have hm_dvd_val : n / d ∣ x.val := by
    have hcast :
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) x =
          ((x.val : ℕ) : ZMod (n / d)) := by
      rw [← map_natCast
        (ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d))),
        ZMod.natCast_zmod_val]
    rw [hcast, ZMod.natCast_eq_zero_iff] at hx
    exact hx
  have hlt : x.val / (n / d) < 2 * d := by
    refine Nat.div_lt_of_lt_mul ?_
    calc x.val < 2 * n := x.val_lt
      _ = 2 * ((n / d) * d) := by rw [Nat.div_mul_cancel hd]
      _ = (n / d) * (2 * d) := by ring
  rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul,
    Nat.mul_div_cancel' hm_dvd_val, ZMod.natCast_zmod_val]

/-- Explicit group isomorphism `dicyclicSubgroup n d j ≃* QuaternionGroup d` for $0 < n$ and
$d \mid n$. Its inverse sends `a k` to
`a (((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n)))` and `xa k` to
`xa (j + ((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n)))`. -/
def dicyclicSubgroupMulEquiv {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n)) :
    dicyclicSubgroup n d j ≃* QuaternionGroup d :=
  MulEquiv.symm
    { toFun := fun x ↦
        match x with
        | a k => ⟨a (((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))),
            mem_dicyclicSubgroup_a_mul_cast hn hd j k⟩
        | xa k => ⟨xa (j + ((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))),
            mem_dicyclicSubgroup_xa_add_mul_cast hn hd j k⟩
      invFun := fun g ↦
        match g.val with
        | a i => a ((i.val / (n / d) : ℕ) : ZMod (2 * d))
        | xa i => xa (((i - j).val / (n / d) : ℕ) : ZMod (2 * d))
      left_inv := by
        rintro (k | k) <;> dsimp only
        · exact congrArg a (val_mul_cast_div_two hn hd k)
        · rw [add_sub_cancel_left]
          exact congrArg xa (val_mul_cast_div_two hn hd k)
      right_inv := by
        rintro ⟨i | i, hg⟩ <;> apply Subtype.ext <;> dsimp only
        · exact congrArg a (mul_cast_div_eq_of_castHom_eq_zero_two hn hd
            ((mem_dicyclicSubgroup_a_iff hn hd j i).mp hg))
        · have hsub :
              ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2)
                (ZMod (n / d)) (i - j) = 0 := by
            rw [map_sub]
            exact sub_eq_zero.mpr ((mem_dicyclicSubgroup_xa_iff hn hd j i).mp hg)
          exact congrArg xa
            ((congrArg (j + ·) (mul_cast_div_eq_of_castHom_eq_zero_two hn hd hsub)).trans
              (add_sub_cancel j i))
      map_mul' := by
        have h2n : (2 * d) * (n / d) = 2 * n := by rw [mul_assoc, Nat.mul_div_cancel' hd]
        let φ : ZMod (2 * d) →+ ZMod (2 * n) := ZMod.mulCastHom (n / d) h2n
        have hφ (k : ZMod (2 * d)) :
            ((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n)) = φ k := by
          rw [ZMod.mulCastHom_apply]
          exact mul_comm _ _
        have hφd : φ (d : ZMod (2 * d)) = (n : ZMod (2 * n)) := by
          rw [← Int.cast_natCast d, ZMod.mulCastHom_intCast, Int.cast_natCast, ← Nat.cast_mul,
            Nat.mul_div_cancel' hd]
        rintro (k₁ | k₁) (k₂ | k₂) <;> apply Subtype.ext <;>
          simp only [Subgroup.coe_mul, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, hφ]
        · rw [map_add]
        · rw [map_sub, add_sub_assoc]
        · rw [map_add, add_assoc]
        · rw [map_sub, map_add, hφd]
          congr 1
          ring }

@[simp, grind =]
theorem dicyclicSubgroupMulEquiv_symm_a {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n))
    (k : ZMod (2 * d)) :
    (dicyclicSubgroupMulEquiv hn hd j).symm (a k) =
      ⟨a (((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))),
        mem_dicyclicSubgroup_a_mul_cast hn hd j k⟩ :=
  rfl

@[simp, grind =]
theorem dicyclicSubgroupMulEquiv_symm_xa {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n))
    (k : ZMod (2 * d)) :
    (dicyclicSubgroupMulEquiv hn hd j).symm (xa k) =
      ⟨xa (j + ((n / d : ℕ) : ZMod (2 * n)) * (ZMod.cast k : ZMod (2 * n))),
        mem_dicyclicSubgroup_xa_add_mul_cast hn hd j k⟩ :=
  rfl

@[simp, grind =]
theorem dicyclicSubgroupMulEquiv_a_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n)) :
    dicyclicSubgroupMulEquiv hn hd j
        ⟨a ((n / d : ℕ) : ZMod (2 * n)), a_div_mem_dicyclicSubgroup n d j⟩ =
      a 1 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have : NeZero (2 * d) := ⟨by omega⟩
  have : Fact (1 < 2 * d) := ⟨by omega⟩
  apply (dicyclicSubgroupMulEquiv hn hd j).symm.injective
  rw [MulEquiv.symm_apply_apply, dicyclicSubgroupMulEquiv_symm_a]
  apply Subtype.ext
  dsimp only
  rw [a.injEq, ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one, mul_one]

@[simp, grind =]
theorem dicyclicSubgroupMulEquiv_xa {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n)) :
    dicyclicSubgroupMulEquiv hn hd j ⟨xa j, xa_mem_dicyclicSubgroup n d j⟩ = xa 0 := by
  apply (dicyclicSubgroupMulEquiv hn hd j).symm.injective
  rw [MulEquiv.symm_apply_apply, dicyclicSubgroupMulEquiv_symm_xa]
  apply Subtype.ext
  simp

/-- For $0 < n$ and $d \mid n$, `dicyclicSubgroup n d j` has cardinality $4d$. -/
theorem natCard_dicyclicSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod (2 * n)) :
    Nat.card ↥(dicyclicSubgroup n d j) = 4 * d := by
  rw [Nat.card_congr (dicyclicSubgroupMulEquiv hn hd j).toEquiv, nat_card]

/-- Every non-rotation subgroup $H \le \mathrm{QuaternionGroup}\ n$ ($0 < n$,
$H \not\le \mathrm{TauCeti.quaternionRotations}\ n$) has even rotation-part cardinality
$|H \cap \mathrm{TauCeti.quaternionRotations}\ n| = 2d$ with $1 \le d \mid n$, contains some `xa j`,
and equals `dicyclicSubgroup n d j`. -/
theorem subgroup_closure_a_xa {n : ℕ} (hn : 0 < n) {H : Subgroup (QuaternionGroup n)}
    (hH : ¬ H ≤ TauCeti.quaternionRotations n) :
    let d := Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) / 2
    1 ≤ d ∧ d ∣ n ∧ Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) = 2 * d ∧
      ∃ j : ZMod (2 * n), xa j ∈ H ∧ H = dicyclicSubgroup n d j := by
  intro d
  have : NeZero n := ⟨hn.ne'⟩
  set K := H ⊓ TauCeti.quaternionRotations n
  have hrot := subgroup_eq_zpowers_a_of_le_rotations hn
    (inf_le_right : K ≤ TauCeti.quaternionRotations n)
  have hxa : ∃ j : ZMod (2 * n), xa j ∈ H := by
    by_contra hno
    push Not at hno
    refine hH fun g hg ↦ ?_
    rcases g with i | j
    · exact TauCeti.a_mem_quaternionRotations i
    · exact absurd hg (hno j)
  obtain ⟨j, hj⟩ := hxa
  have han_mem : (a n : QuaternionGroup n) ∈ K :=
    ⟨xa_sq j ▸ pow_mem hj 2, TauCeti.a_mem_quaternionRotations n⟩
  have h2_dvd : 2 ∣ Nat.card K := by
    let x : K := ⟨a n, han_mem⟩
    have hord : orderOf x = 2 := by
      rw [← Subgroup.orderOf_coe x]
      exact (orderOf_eq_two_iff hn.ne').mpr rfl
    exact hord ▸ orderOf_dvd_natCard x
  have hcardK : Nat.card K = 2 * d := (Nat.mul_div_cancel' h2_dvd).symm
  have hd_dvd : d ∣ n := (mul_dvd_mul_iff_left two_ne_zero).mp (hcardK ▸ hrot.1)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn
  have hdiv_eq : 2 * n / Nat.card K = n / d := by
    rw [hcardK]
    exact Nat.mul_div_mul_left n d two_pos
  have hinf : K = Subgroup.zpowers (a ((n / d : ℕ) : ZMod (2 * n))) :=
    hrot.2.trans (congrArg (fun m : ℕ ↦ Subgroup.zpowers (a (m : ZMod (2 * n)))) hdiv_eq)
  refine ⟨hd_pos, hd_dvd, hcardK, j, hj, le_antisymm ?_ ?_⟩
  · intro g hg
    rcases g with i | k
    · have hi : a i ∈ Subgroup.zpowers (a ((n / d : ℕ) : ZMod (2 * n))) :=
        hinf ▸ ⟨hg, TauCeti.a_mem_quaternionRotations i⟩
      exact Subgroup.zpowers_le.mpr (a_div_mem_dicyclicSubgroup n d j) hi
    · have hmul : xa j * a (k - j) = xa k := by rw [xa_mul_a, add_sub_cancel]
      have hdiff_eq : a (k - j) = (xa j)⁻¹ * xa k := eq_inv_mul_of_mul_eq hmul
      have hdiffK : a (k - j) ∈ K :=
        ⟨hdiff_eq ▸ H.mul_mem (H.inv_mem hj) hg, TauCeti.a_mem_quaternionRotations _⟩
      rw [hinf] at hdiffK
      have hsub : a (k - j) ∈ dicyclicSubgroup n d j :=
        Subgroup.zpowers_le.mpr (a_div_mem_dicyclicSubgroup n d j) hdiffK
      exact hmul ▸ mul_mem (xa_mem_dicyclicSubgroup n d j) hsub
  · rw [dicyclicSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · have ha : a ((n / d : ℕ) : ZMod (2 * n)) ∈ K := hinf.symm ▸ Subgroup.mem_zpowers _
      exact ha.1
    · exact hj

/-- For $0 < n$, explicit bijection between non-rotation subgroups
`{ H : Subgroup (QuaternionGroup n) // ¬ H ≤ TauCeti.quaternionRotations n }` and the sigma type
`(d : n.divisors) × ZMod (n / d.1)`. The inverse sends `⟨d, j₀⟩` to
`dicyclicSubgroup n d.1 (j₀.val : ZMod (2 * n))`. -/
noncomputable def nonRotationSubgroupEquiv {n : ℕ} (hn : 0 < n) :
    { H : Subgroup (QuaternionGroup n) // ¬ H ≤ TauCeti.quaternionRotations n } ≃
      (d : n.divisors) × ZMod (n / d.val) where
  toFun H :=
    let hspec := subgroup_closure_a_xa hn H.property
    let d : n.divisors := ⟨Nat.card ↥(H.val ⊓ TauCeti.quaternionRotations n) / 2,
      Nat.mem_divisors.mpr ⟨hspec.2.1, hn.ne'⟩⟩
    ⟨d, ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hspec.2.1) 2) (ZMod (n / d.val))
      hspec.2.2.2.choose⟩
  invFun p :=
    ⟨dicyclicSubgroup n p.1.val (p.2.val : ZMod (2 * n)),
      dicyclicSubgroup_not_le_rotations n p.1.val (p.2.val : ZMod (2 * n))⟩
  left_inv := by
    rintro ⟨H, hH⟩
    apply Subtype.ext
    dsimp only
    let hspec := subgroup_closure_a_xa hn hH
    set d := Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) / 2
    have hd : d ∣ n := hspec.2.1
    have hHeq : H = dicyclicSubgroup n d hspec.2.2.2.choose := hspec.2.2.2.choose_spec.2
    have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero (n / d) := ⟨hpos_div.ne'⟩
    let r₀ : ZMod (n / d) :=
      ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d))
        hspec.2.2.2.choose
    have hcast_eq :
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d))
          (r₀.val : ZMod (2 * n)) = r₀ := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    change dicyclicSubgroup n d (r₀.val : ZMod (2 * n)) = H
    rw [hHeq]
    ext g
    rcases g with i | k
    · simp [mem_dicyclicSubgroup_a_iff hn hd]
    · rw [mem_dicyclicSubgroup_xa_iff hn hd, mem_dicyclicSubgroup_xa_iff hn hd, hcast_eq]
  right_inv := by
    rintro ⟨⟨d, hd_mem⟩, j₀⟩
    have hd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
    have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero (n / d) := ⟨hpos_div.ne'⟩
    dsimp only
    let H := dicyclicSubgroup n d (j₀.val : ZMod (2 * n))
    have hcard_div : Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) / 2 = d := by
      rw [natCard_dicyclicSubgroup_inf_rotations hn hd (j₀.val : ZMod (2 * n)),
        Nat.mul_div_right d two_pos]
    have hspec := subgroup_closure_a_xa hn
      (dicyclicSubgroup_not_le_rotations n d (j₀.val : ZMod (2 * n)))
    have hj_mem : xa hspec.2.2.2.choose ∈ H := hspec.2.2.2.choose_spec.1
    have hcast_j :
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d))
          hspec.2.2.2.choose = j₀ := by
      have hmem :=
        (mem_dicyclicSubgroup_xa_iff hn hd (j₀.val : ZMod (2 * n)) hspec.2.2.2.choose).mp hj_mem
      rwa [map_natCast, ZMod.natCast_zmod_val] at hmem
    refine Sigma.ext (Subtype.ext hcard_div) ?_
    change HEq
      (ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hspec.2.1) 2)
        (ZMod (n / (Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) / 2))) hspec.2.2.2.choose) j₀
    have hcast_heq : ∀ {d₁ d₂ : ℕ} (h₁ : d₁ ∣ n) (h₂ : d₂ ∣ n) (heq : d₁ = d₂)
        (x : ZMod (2 * n)),
        HEq (ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd h₁) 2) (ZMod (n / d₁)) x)
          (ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd h₂) 2) (ZMod (n / d₂)) x) := by
      rintro d₁ _ _ _ rfl _
      exact HEq.rfl
    exact (hcast_heq hspec.2.1 hd hcard_div hspec.2.2.2.choose).trans (heq_of_eq hcast_j)

/-- Inverse evaluation of `QuaternionGroup.nonRotationSubgroupEquiv`: the pair `⟨d, j₀⟩` maps to
`dicyclicSubgroup n d.1 (j₀.val : ZMod (2 * n))`. -/
@[simp]
theorem nonRotationSubgroupEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (p : (d : n.divisors) × ZMod (n / d.val)) :
    ((nonRotationSubgroupEquiv hn).symm p : Subgroup (QuaternionGroup n)) =
      dicyclicSubgroup n p.1.val (p.2.val : ZMod (2 * n)) :=
  rfl

/-- Evaluating `QuaternionGroup.nonRotationSubgroupEquiv` on `dicyclicSubgroup n d j` recovers
`(d, j mod (n / d))`. -/
@[simp]
theorem nonRotationSubgroupEquiv_dicyclicSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (j : ZMod (2 * n)) :
    nonRotationSubgroupEquiv hn
        ⟨dicyclicSubgroup n d j, dicyclicSubgroup_not_le_rotations n d j⟩ =
      ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩,
        ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hd) 2) (ZMod (n / d)) j⟩ := by
  have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have : NeZero (n / d) := ⟨hpos_div.ne'⟩
  apply (nonRotationSubgroupEquiv hn).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [nonRotationSubgroupEquiv_symm_apply]
  ext g
  rcases g with i | k
  · simp [mem_dicyclicSubgroup_a_iff hn hd]
  · rw [mem_dicyclicSubgroup_xa_iff hn hd, mem_dicyclicSubgroup_xa_iff hn hd,
      map_natCast, ZMod.natCast_zmod_val]

/-- For $0 < n$, the number of non-rotation subgroups of `QuaternionGroup n` equals the divisor sum
`ArithmeticFunction.sigma 1 n`. -/
theorem natCard_nonRotationSubgroups {n : ℕ} (hn : 0 < n) :
    Nat.card { H : Subgroup (QuaternionGroup n) // ¬ H ≤ TauCeti.quaternionRotations n } =
      ArithmeticFunction.sigma 1 n := by
  have hfin : ∀ d : n.divisors, Finite (ZMod (n / d.val)) := fun d ↦ by
    have hd : d.val ∣ n := (Nat.mem_divisors.mp d.property).1
    have hpos : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero (n / d.val) := ⟨hpos.ne'⟩
    infer_instance
  rw [Nat.card_congr (nonRotationSubgroupEquiv hn), Nat.card_sigma]
  simp only [Nat.card_zmod]
  rw [Finset.sum_coe_sort n.divisors (fun d ↦ n / d), ArithmeticFunction.sigma_eq_sum_div 1 n]
  simp only [pow_one]

end NonRotationSubgroups

/-! ### 3. Total Subgroup Count and Concrete Evaluations -/

section SubgroupCount

/-- **Subgroup count of finite dicyclic / generalized quaternion groups**: for every $0 < n$, the
number of subgroups of `QuaternionGroup n` (of order $4n$) equals $\sigma_1(n) + \sigma_0(2n)$. -/
theorem card_subgroups {n : ℕ} (hn : 0 < n) :
    Nat.card (Subgroup (QuaternionGroup n)) =
      ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 (2 * n) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hfinSub : Finite (Subgroup (QuaternionGroup n)) :=
    Finite.of_injective (fun H : Subgroup (QuaternionGroup n) ↦ (H : Set (QuaternionGroup n)))
      SetLike.coe_injective
  let e : { H : Subgroup (QuaternionGroup n) // H ≤ TauCeti.quaternionRotations n } ⊕
      { H : Subgroup (QuaternionGroup n) // ¬ H ≤ TauCeti.quaternionRotations n } ≃
      Subgroup (QuaternionGroup n) :=
    Equiv.sumCompl (fun H : Subgroup (QuaternionGroup n) ↦ H ≤ TauCeti.quaternionRotations n)
  rw [← Nat.card_congr e, Nat.card_sum, natCard_nonRotationSubgroups hn, add_comm]
  congr 1
  exact natCard_rotationSubgroups hn

/-- Concrete evaluation: `QuaternionGroup 1` (cyclic of order $4$) has $3$ subgroups. -/
theorem card_subgroups_one : Nat.card (Subgroup (QuaternionGroup 1)) = 3 := by
  rw [card_subgroups (by decide)]
  decide

/-- Concrete evaluation: `QuaternionGroup 2` (classical quaternion group of order $8$) has $6$
subgroups. -/
theorem card_subgroups_two : Nat.card (Subgroup (QuaternionGroup 2)) = 6 := by
  rw [card_subgroups (by decide)]
  decide

/-- Concrete evaluation: `QuaternionGroup 3` (dicyclic group $\mathrm{Dic}_3$ of order $12$) has
$8$ subgroups. -/
theorem card_subgroups_three : Nat.card (Subgroup (QuaternionGroup 3)) = 8 := by
  rw [card_subgroups (by decide)]
  decide

end SubgroupCount

/-! ### 4. Intrinsic Recognition and Cyclic--Dicyclic Subgroup Dichotomy -/

section SubgroupDichotomy

/-- For every $d \ge 2$ and any $n \in \mathbb{N}$, no subgroup $H \le \mathrm{QuaternionGroup}\ n$
isomorphic to `QuaternionGroup d` is contained in the cyclic rotation subgroup
`TauCeti.quaternionRotations n`. -/
theorem not_le_rotations_of_mulEquiv_quaternionGroup {n d : ℕ} (hd : 2 ≤ d)
    {H : Subgroup (QuaternionGroup n)} (he : Nonempty (H ≃* QuaternionGroup d)) :
    ¬ H ≤ TauCeti.quaternionRotations n := by
  rintro hle
  obtain ⟨e⟩ := he
  have hcycH : IsCyclic H :=
    isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective
  have hcycQ : IsCyclic (QuaternionGroup d) := isCyclic_of_surjective _ e.surjective
  have hd1 : d = 1 := isCyclic_iff.mp hcycQ
  omega

/-- **Subgroup dichotomy for finite dicyclic groups**: for $0 < n$, every subgroup $H$ of
`QuaternionGroup n` is either cyclic or isomorphic to `QuaternionGroup d` for some divisor
$d \mid n$ with $2 \le d$. -/
theorem isCyclic_or_exists_dvd_mulEquiv_quaternionGroup {n : ℕ} (hn : 0 < n)
    (H : Subgroup (QuaternionGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, 2 ≤ d ∧ d ∣ n ∧ Nonempty (H ≃* QuaternionGroup d) := by
  by_cases hle : H ≤ TauCeti.quaternionRotations n
  · exact Or.inl (isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective)
  · have hspec := subgroup_closure_a_xa hn hle
    set d := Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) / 2
    have hd1 : 1 ≤ d := hspec.1
    have hd : d ∣ n := hspec.2.1
    obtain ⟨j, _, hHeq⟩ := hspec.2.2.2
    have e : H ≃* QuaternionGroup d :=
      (MulEquiv.subgroupCongr hHeq).trans (dicyclicSubgroupMulEquiv hn hd j)
    rcases eq_or_lt_of_le hd1 with hd_eq | hd2
    · have : IsCyclic (QuaternionGroup d) := isCyclic_iff.mpr hd_eq.symm
      exact Or.inl (isCyclic_of_surjective _ e.symm.surjective)
    · exact Or.inr ⟨d, hd2, hd, ⟨e⟩⟩

/-- **Unconditional subgroup dichotomy for dicyclic groups**: for every $n \in \mathbb{N}$
(including $n = 0$ via `quaternionGroupZeroEquivDihedralGroupZero`), every subgroup $H$ of
`QuaternionGroup n` is either cyclic or isomorphic to `QuaternionGroup d` for some
$d \in \mathbb{N}$. -/
theorem isCyclic_or_nonempty_mulEquiv_quaternionGroup (n : ℕ)
    (H : Subgroup (QuaternionGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, Nonempty (H ≃* QuaternionGroup d) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · let e₀ := quaternionGroupZeroEquivDihedralGroupZero
    let H' : Subgroup (DihedralGroup 0) := H.map (e₀ : QuaternionGroup 0 →* DihedralGroup 0)
    let eH : H ≃* H' := e₀.subgroupMap H
    rcases DihedralGroup.isCyclic_or_nonempty_mulEquiv_dihedralGroup_zero H' with hcyc | heD
    · exact Or.inl (isCyclic_of_surjective _ eH.symm.surjective)
    · obtain ⟨eD⟩ := heD
      exact Or.inr ⟨0, ⟨eH.trans (eD.trans e₀.symm)⟩⟩
  · rcases isCyclic_or_exists_dvd_mulEquiv_quaternionGroup hn H with hcyc | ⟨d, _, _, he⟩
    · exact Or.inl hcyc
    · exact Or.inr ⟨d, he⟩

end SubgroupDichotomy

end QuaternionGroup

end
