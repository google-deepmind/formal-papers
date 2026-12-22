module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.GroupTheory.Subgroup.Interval
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Classification and Cardinality of Subgroups of Finite Dihedral Groups

For every positive integer $n > 0$, we classify all subgroups of the finite dihedral group
`DihedralGroup n` (of order $2n$) into two disjoint families according to whether a subgroup lies
inside the cyclic rotation subgroup `TauCeti.dihedralRotations n`, deduce the exact subgroup-count
formula $\sigma_1(n) + \sigma_0(n)$, construct `dihedralSubgroup n d j ≃* DihedralGroup d`, and
prove the cyclic--dihedral subgroup dichotomy across all $n \in \mathbb{N}$ (including $n = 0$):

1. **Rotation (cyclic) subgroups**: Every subgroup $H \le \mathrm{TauCeti.dihedralRotations}\ n$
   equals `Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n))` for a unique divisor
   $d \mid n$, namely $d = |H|$. Reusing `Subgroup.MapSubtype.orderIso`,
   `TauCeti.isCyclic_dihedralRotations`, and `TauCeti.card_subgroups_eq_card_divisors`, the
   number of subgroups contained in `TauCeti.dihedralRotations n` equals
   `ArithmeticFunction.sigma 0 n = n.divisors.card`.
2. **Non-rotation (dihedral) subgroups**: Every subgroup $H \le D_n$ with
   $H \not\le \mathrm{TauCeti.dihedralRotations}\ n$ contains a reflection `sr j`, meets the
   rotation subgroup in `Subgroup.zpowers (r ((n / d : ℕ) : ZMod n))` where
   $d = |H \cap R_n| \mid n$, and satisfies
   `H = Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j}`. Its exact elements are the rotations
   $r_i$ with $(n / d) \mid i$ and the reflections $sr_k$ with $k \equiv j \pmod{n / d}$. This
   yields an explicit bijection `DihedralGroup.nonRotationSubgroupEquiv` between
   `{ H : Subgroup (DihedralGroup n) // ¬ H ≤ TauCeti.dihedralRotations n }` and
   `(d : n.divisors) × ZMod (n / d.1)`, of cardinality `ArithmeticFunction.sigma 1 n`.
3. **Total subgroup count and concrete evaluations**: Combining both families gives
   `DihedralGroup.card_subgroups`, namely
   `Nat.card (Subgroup (DihedralGroup n)) =`
   `ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 n`,
   together with concrete evaluations at $n = 2, 3, 4$ ($5$, $6$, and $10$ subgroups).
4. **Subgroup isomorphism and cyclic--dihedral dichotomy**: For $0 < n$ and $d \mid n$,
   `DihedralGroup.dihedralSubgroupMulEquiv` identifies `dihedralSubgroup n d j` with
   `DihedralGroup d`. Since `DihedralGroup d` is non-cyclic for $d \ge 2$
   (`DihedralGroup.not_isCyclic_of_two_le`), no subgroup isomorphic to `DihedralGroup d` ($d \ge 2$)
   lies in `TauCeti.dihedralRotations n`
   (`DihedralGroup.not_le_rotations_of_mulEquiv_dihedralGroup`), every subgroup of
   `DihedralGroup n` ($0 < n$) is cyclic or isomorphic to `DihedralGroup d` for some
   $2 \le d \mid n$ (`DihedralGroup.isCyclic_or_exists_dvd_mulEquiv_dihedralGroup`), and
   unconditionally for all $n \in \mathbb{N}$ every subgroup of `DihedralGroup n` is cyclic or
   isomorphic to `DihedralGroup d` for some $d \in \mathbb{N}$
   (`DihedralGroup.isCyclic_or_nonempty_mulEquiv_dihedralGroup`).

## Main declarations

* `DihedralGroup.dihedralSubgroup`, `DihedralGroup.dihedralSubgroup_def`,
  `DihedralGroup.mem_dihedralSubgroup_r_iff`, `DihedralGroup.mem_dihedralSubgroup_sr_iff`,
  `DihedralGroup.dihedralSubgroup_inf_rotations`, `DihedralGroup.dihedralSubgroup_not_le_rotations`:
  explicit generator presentation `Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j}` and exact
  membership criteria for non-rotation subgroups.
* `DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations`,
  `DihedralGroup.subgroup_closure_r_sr`,
  `DihedralGroup.natCard_rotationSubgroups`,
  `DihedralGroup.nonRotationSubgroupEquiv`,
  `DihedralGroup.nonRotationSubgroupEquiv_symm_apply`,
  `DihedralGroup.natCard_nonRotationSubgroups`: classification of rotation and non-rotation
  subgroups of `DihedralGroup n` ($0 < n$) and their cardinalities $\sigma_0(n)$ and $\sigma_1(n)$.
* `DihedralGroup.card_subgroups`, `DihedralGroup.card_subgroups_two`,
  `DihedralGroup.card_subgroups_three`, `DihedralGroup.card_subgroups_four`: exact total
  subgroup count $\sigma_1(n) + \sigma_0(n)$ for $0 < n$ and concrete evaluations at $n = 2, 3, 4$.
* `DihedralGroup.dihedralSubgroupMulEquiv`, `DihedralGroup.natCard_dihedralSubgroup`,
  `DihedralGroup.not_isCyclic_of_two_le`,
  `DihedralGroup.not_le_rotations_of_mulEquiv_dihedralGroup`,
  `DihedralGroup.isCyclic_or_exists_dvd_mulEquiv_dihedralGroup`,
  `DihedralGroup.isCyclic_or_nonempty_mulEquiv_dihedralGroup_zero`,
  `DihedralGroup.isCyclic_or_nonempty_mulEquiv_dihedralGroup`: explicit group isomorphism on
  `dihedralSubgroup n d j` and cyclic--dihedral subgroup dichotomy for finite and infinite dihedral
  groups.

## References

* Sunday Adesina Adebisi, Mike. Ogiugo, Michael Enioluwafe, *The fuzzy subgroups results
  involving multiple sums*, arXiv:2212.09484 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DihedralGroup

/-! ### 1. Rotation Subgroups and Divisibility in `ZMod n` -/

section RotationSubgroups

private lemma castHom_eq_zero_iff_mem_zpowers {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ZMod n) :
    ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) i = 0 ↔
      r i ∈ Subgroup.zpowers (r ((n / d : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hm_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd
  have hcast : ZMod.castHom hm_dvd (ZMod (n / d)) i = ((i.val : ℕ) : ZMod (n / d)) := by
    rw [← map_natCast (ZMod.castHom hm_dvd (ZMod (n / d))), ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [r_zpow, Int.cast_natCast, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨k, hk⟩
    rw [r_zpow] at hk
    have hkeq : ((n / d : ℕ) : ZMod n) * (k : ZMod n) = i := r.inj hk
    have h0 : ZMod.castHom hm_dvd (ZMod (n / d)) i = 0 := by
      rw [← hkeq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [hcast, ZMod.natCast_eq_zero_iff] at h0
    exact h0

private lemma orderOf_r_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    orderOf (r ((n / d : ℕ) : ZMod n)) = d := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← r_one_pow, orderOf_pow, orderOf_r_one, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hn.ne']

private lemma natCard_zpowers_r_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    Nat.card (Subgroup.zpowers (r ((n / d : ℕ) : ZMod n))) = d := by
  rw [Nat.card_zpowers, orderOf_r_div hn hd]

/-- Every subgroup $K \le \mathrm{TauCeti.dihedralRotations}\ n$ of `DihedralGroup n` ($0 < n$)
equals `Subgroup.zpowers (r ((n / d : ℕ) : ZMod n))` for $d = \mathrm{Nat.card}\ K \mid n$. -/
theorem subgroup_eq_zpowers_r_of_le_rotations {n : ℕ} (hn : 0 < n)
    {K : Subgroup (DihedralGroup n)} (hK : K ≤ TauCeti.dihedralRotations n) :
    Nat.card K ∣ n ∧ K = Subgroup.zpowers (r ((n / Nat.card K : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  let R := TauCeti.dihedralRotations n
  have hdvd : Nat.card K ∣ n := by
    have hcard_le : Nat.card (K.subgroupOf R) = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv
    have hd := (K.subgroupOf R).card_subgroup_dvd_card
    rwa [hcard_le, TauCeti.card_dihedralRotations] at hd
  refine ⟨hdvd, ?_⟩
  let Z : Subgroup (DihedralGroup n) := Subgroup.zpowers (r ((n / Nat.card K : ℕ) : ZMod n))
  have hZ : Z ≤ R := Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)
  have hcardZ : Nat.card (Z.subgroupOf R) = Nat.card K := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ).toEquiv]
    exact natCard_zpowers_r_div hn hdvd
  have hcardK : Nat.card (K.subgroupOf R) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv
  have hsubEq : K.subgroupOf R = Z.subgroupOf R :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hcardK.trans hcardZ.symm)
  calc
    K = (K.subgroupOf R).map R.subtype := (Subgroup.map_subgroupOf_eq_of_le hK).symm
    _ = (Z.subgroupOf R).map R.subtype := congrArg (Subgroup.map R.subtype) hsubEq
    _ = Z := Subgroup.map_subgroupOf_eq_of_le hZ

/-- For $0 < n$, the number of subgroups of `DihedralGroup n` contained in the rotation subgroup
`TauCeti.dihedralRotations n` equals `ArithmeticFunction.sigma 0 n`. -/
theorem natCard_rotationSubgroups {n : ℕ} (hn : 0 < n) :
    Nat.card (Set.Iic (TauCeti.dihedralRotations n)) = ArithmeticFunction.sigma 0 n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Subgroup.natCard_setIic_eq_natCard_subgroup, TauCeti.card_subgroups_eq_card_divisors,
    TauCeti.card_dihedralRotations, ArithmeticFunction.sigma_zero_apply]

end RotationSubgroups

/-! ### 2. Non-Rotation (Dihedral) Subgroups -/

section NonRotationSubgroups

/-- The dihedral subgroup of `DihedralGroup n` generated by the rotation
`r ((n / d : ℕ) : ZMod n)` and the reflection `sr j`. When $0 < n$ and $d \mid n$, this subgroup
has rotation part `zpowers (r ((n / d : ℕ) : ZMod n))` of cardinality $d$ and depends on $j$ only
through $j \bmod (n / d)$. -/
def dihedralSubgroup (n d : ℕ) (j : ZMod n) : Subgroup (DihedralGroup n) :=
  Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j}

/-- Unfolding equation for `DihedralGroup.dihedralSubgroup`. -/
theorem dihedralSubgroup_def (n d : ℕ) (j : ZMod n) :
    dihedralSubgroup n d j = Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j} :=
  rfl

/-- The generating rotation `r ((n / d : ℕ) : ZMod n)` lies in `dihedralSubgroup n d j`. -/
@[simp]
theorem r_div_mem_dihedralSubgroup (n d : ℕ) (j : ZMod n) :
    r ((n / d : ℕ) : ZMod n) ∈ dihedralSubgroup n d j :=
  Subgroup.subset_closure (by simp)

/-- The generating reflection `sr j` lies in `dihedralSubgroup n d j`. -/
@[simp]
theorem sr_mem_dihedralSubgroup (n d : ℕ) (j : ZMod n) :
    sr j ∈ dihedralSubgroup n d j :=
  Subgroup.subset_closure (by simp)

/-- No `dihedralSubgroup n d j` is contained in the rotation subgroup
`TauCeti.dihedralRotations n`. -/
@[simp]
theorem dihedralSubgroup_not_le_rotations (n d : ℕ) (j : ZMod n) :
    ¬ dihedralSubgroup n d j ≤ TauCeti.dihedralRotations n := fun hle ↦
  TauCeti.sr_notMem_dihedralRotations j (hle (sr_mem_dihedralSubgroup n d j))

private def dihedralSubgroupAux (n d : ℕ) (hd : d ∣ n) (j : ZMod n) :
    Subgroup (DihedralGroup n) where
  carrier := {g |
    match g with
    | r i => ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) i = 0
    | sr k => ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) k =
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) j}
  one_mem' := map_zero _
  mul_mem' := by
    let π := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d))
    rintro (a | a) (b | b) ha hb
    · change π (a + b) = 0
      rw [map_add, ha, hb, add_zero]
    · change π (b - a) = π j
      rw [map_sub, ha, hb, sub_zero]
    · change π (a + b) = π j
      rw [map_add, ha, hb, add_zero]
    · change π (b - a) = 0
      rw [map_sub, ha, hb, sub_self]
  inv_mem' := by
    let π := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d))
    rintro (a | a) ha
    · change π (-a) = 0
      rw [map_neg, ha, neg_zero]
    · exact ha

private lemma dihedralSubgroup_eq_aux {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    dihedralSubgroup n d j = dihedralSubgroupAux n d hd j := by
  refine le_antisymm ?_ ?_
  · rw [dihedralSubgroup, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · change ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) ((n / d : ℕ) : ZMod n) = 0
      rw [map_natCast, ZMod.natCast_self]
    · exact rfl
  · rintro (i | k) hg
    · have hi : r i ∈ Subgroup.zpowers (r ((n / d : ℕ) : ZMod n)) :=
        (castHom_eq_zero_iff_mem_zpowers hn hd i).mp hg
      exact Subgroup.zpowers_le.mpr (r_div_mem_dihedralSubgroup n d j) hi
    · have hsub : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) (k - j) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hg
      have hrot : r (k - j) ∈ dihedralSubgroup n d j :=
        Subgroup.zpowers_le.mpr (r_div_mem_dihedralSubgroup n d j)
          ((castHom_eq_zero_iff_mem_zpowers hn hd (k - j)).mp hsub)
      have hmul : sr j * r (k - j) = sr k := by
        rw [sr_mul_r, add_sub_cancel]
      exact hmul ▸ mul_mem (sr_mem_dihedralSubgroup n d j) hrot

/-- For $0 < n$ and $d \mid n$, a rotation `r i` lies in `dihedralSubgroup n d j` if and only if
$i$ maps to $0$ modulo $n / d$. -/
@[simp, grind =]
theorem mem_dihedralSubgroup_r_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j i : ZMod n) :
    r i ∈ dihedralSubgroup n d j ↔
      ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) i = 0 := by
  rw [dihedralSubgroup_eq_aux hn hd j]
  rfl

/-- For $0 < n$ and $d \mid n$, a reflection `sr k` lies in `dihedralSubgroup n d j` if and only
if $k$ and $j$ have the same image modulo $n / d$. -/
@[simp, grind =]
theorem mem_dihedralSubgroup_sr_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j k : ZMod n) :
    sr k ∈ dihedralSubgroup n d j ↔
      ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) k =
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) j := by
  rw [dihedralSubgroup_eq_aux hn hd j]
  rfl

/-- For $0 < n$ and $d \mid n$, the rotation part of `dihedralSubgroup n d j` is
`Subgroup.zpowers (r ((n / d : ℕ) : ZMod n))`. -/
@[simp]
theorem dihedralSubgroup_inf_rotations {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    dihedralSubgroup n d j ⊓ TauCeti.dihedralRotations n =
      Subgroup.zpowers (r ((n / d : ℕ) : ZMod n)) := by
  ext g
  rcases g with i | k
  · rw [Subgroup.mem_inf, mem_dihedralSubgroup_r_iff hn hd,
      castHom_eq_zero_iff_mem_zpowers hn hd]
    exact and_iff_left (TauCeti.r_mem_dihedralRotations i)
  · refine iff_of_false (fun h ↦ TauCeti.sr_notMem_dihedralRotations k h.2) (fun h ↦ ?_)
    exact TauCeti.sr_notMem_dihedralRotations k
      (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _) h)

/-- For $0 < n$ and $d \mid n$, the intersection of `dihedralSubgroup n d j` with the rotation
subgroup has cardinality $d$. -/
theorem natCard_dihedralSubgroup_inf_rotations {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    Nat.card ↥(dihedralSubgroup n d j ⊓ TauCeti.dihedralRotations n) = d := by
  rw [dihedralSubgroup_inf_rotations hn hd j, natCard_zpowers_r_div hn hd]

/-- Every non-rotation subgroup $H \le \mathrm{DihedralGroup}\ n$ ($0 < n$,
$H \not\le \mathrm{TauCeti.dihedralRotations}\ n$) contains a reflection `sr j`, satisfies
$d \coloneqq |H \cap \mathrm{TauCeti.dihedralRotations}\ n| \mid n$, and equals
`Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j}` (i.e., `dihedralSubgroup n d j`). -/
theorem subgroup_closure_r_sr {n : ℕ} (hn : 0 < n) {H : Subgroup (DihedralGroup n)}
    (hH : ¬ H ≤ TauCeti.dihedralRotations n) :
    let d := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
    d ∣ n ∧ ∃ j : ZMod n, sr j ∈ H ∧ H = Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j} := by
  intro d
  have hrot := subgroup_eq_zpowers_r_of_le_rotations hn
    (inf_le_right : H ⊓ TauCeti.dihedralRotations n ≤ TauCeti.dihedralRotations n)
  have hd : d ∣ n := hrot.1
  have hinf : H ⊓ TauCeti.dihedralRotations n = Subgroup.zpowers (r ((n / d : ℕ) : ZMod n)) :=
    hrot.2
  have hsr : ∃ j : ZMod n, sr j ∈ H := by
    by_contra hno
    push Not at hno
    refine hH fun g hg ↦ ?_
    rcases g with i | j
    · exact TauCeti.r_mem_dihedralRotations i
    · exact absurd hg (hno j)
  obtain ⟨j, hj⟩ := hsr
  refine ⟨hd, j, hj, le_antisymm ?_ ?_⟩
  · intro g hg
    rcases g with i | k
    · have hi : r i ∈ Subgroup.zpowers (r ((n / d : ℕ) : ZMod n)) :=
        hinf ▸ ⟨hg, TauCeti.r_mem_dihedralRotations i⟩
      exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) hi
    · have hprod : sr j * sr k ∈ H ⊓ TauCeti.dihedralRotations n :=
        ⟨mul_mem hj hg, by rw [sr_mul_sr]; exact TauCeti.r_mem_dihedralRotations _⟩
      rw [sr_mul_sr, hinf] at hprod
      have hsub : r (k - j) ∈ Subgroup.closure {r ((n / d : ℕ) : ZMod n), sr j} :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) hprod
      have hmul : sr j * r (k - j) = sr k := by rw [sr_mul_r, add_sub_cancel]
      exact hmul ▸ mul_mem (Subgroup.subset_closure (by simp)) hsub
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · have hr : r ((n / d : ℕ) : ZMod n) ∈ H ⊓ TauCeti.dihedralRotations n :=
        hinf.symm ▸ Subgroup.mem_zpowers _
      exact hr.1
    · exact hj

/-- For $0 < n$, explicit bijection between non-rotation subgroups
`{ H : Subgroup (DihedralGroup n) // ¬ H ≤ TauCeti.dihedralRotations n }` and the sigma type
`(d : n.divisors) × ZMod (n / d.1)`. The inverse sends `⟨d, j₀⟩` to
`dihedralSubgroup n d.1 (j₀.val : ZMod n)`. -/
noncomputable def nonRotationSubgroupEquiv {n : ℕ} (hn : 0 < n) :
    { H : Subgroup (DihedralGroup n) // ¬ H ≤ TauCeti.dihedralRotations n } ≃
      (d : n.divisors) × ZMod (n / d.val) where
  toFun H :=
    let hspec := subgroup_closure_r_sr hn H.property
    let d : n.divisors := ⟨Nat.card ↥(H.val ⊓ TauCeti.dihedralRotations n),
      Nat.mem_divisors.mpr ⟨hspec.1, hn.ne'⟩⟩
    ⟨d, ZMod.castHom (Nat.div_dvd_of_dvd hspec.1) (ZMod (n / d.val)) hspec.2.choose⟩
  invFun p :=
    ⟨dihedralSubgroup n p.1.val (p.2.val : ZMod n),
      dihedralSubgroup_not_le_rotations n p.1.val (p.2.val : ZMod n)⟩
  left_inv := by
    rintro ⟨H, hH⟩
    apply Subtype.ext
    dsimp only
    let hspec := subgroup_closure_r_sr hn hH
    set d := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
    have hd : d ∣ n := hspec.1
    have hHeq : H = dihedralSubgroup n d hspec.2.choose := hspec.2.choose_spec.2
    have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero (n / d) := ⟨hpos_div.ne'⟩
    let r₀ : ZMod (n / d) :=
      ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) hspec.2.choose
    have hcast_eq : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) (r₀.val : ZMod n) =
        r₀ := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    change dihedralSubgroup n d (r₀.val : ZMod n) = H
    rw [hHeq]
    ext g
    rcases g with i | k
    · simp [mem_dihedralSubgroup_r_iff hn hd]
    · rw [mem_dihedralSubgroup_sr_iff hn hd, mem_dihedralSubgroup_sr_iff hn hd, hcast_eq]
  right_inv := by
    rintro ⟨⟨d, hd_mem⟩, j₀⟩
    have hd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
    have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero (n / d) := ⟨hpos_div.ne'⟩
    dsimp only
    let H := dihedralSubgroup n d (j₀.val : ZMod n)
    have hcard : Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) = d :=
      natCard_dihedralSubgroup_inf_rotations hn hd (j₀.val : ZMod n)
    have hspec := subgroup_closure_r_sr hn (dihedralSubgroup_not_le_rotations n d (j₀.val : ZMod n))
    have hj_mem : sr hspec.2.choose ∈ H := hspec.2.choose_spec.1
    have hcast_j : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) hspec.2.choose = j₀ := by
      have hmem := (mem_dihedralSubgroup_sr_iff hn hd (j₀.val : ZMod n) hspec.2.choose).mp hj_mem
      rwa [map_natCast, ZMod.natCast_zmod_val] at hmem
    refine Sigma.ext (Subtype.ext hcard) ?_
    change HEq
      (ZMod.castHom (Nat.div_dvd_of_dvd hspec.1)
        (ZMod (n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n))) hspec.2.choose) j₀
    have hcast_heq : ∀ {d₁ d₂ : ℕ} (h₁ : d₁ ∣ n) (h₂ : d₂ ∣ n) (heq : d₁ = d₂) (x : ZMod n),
        HEq (ZMod.castHom (Nat.div_dvd_of_dvd h₁) (ZMod (n / d₁)) x)
          (ZMod.castHom (Nat.div_dvd_of_dvd h₂) (ZMod (n / d₂)) x) := by
      rintro d₁ _ _ _ rfl _
      exact HEq.rfl
    exact (hcast_heq hspec.1 hd hcard hspec.2.choose).trans (heq_of_eq hcast_j)

/-- Inverse evaluation of `DihedralGroup.nonRotationSubgroupEquiv`: the pair `⟨d, j₀⟩` maps to
`dihedralSubgroup n d.1 (j₀.val : ZMod n)`. -/
@[simp]
theorem nonRotationSubgroupEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (p : (d : n.divisors) × ZMod (n / d.val)) :
    ((nonRotationSubgroupEquiv hn).symm p : Subgroup (DihedralGroup n)) =
      dihedralSubgroup n p.1.val (p.2.val : ZMod n) :=
  rfl

/-- Evaluating `DihedralGroup.nonRotationSubgroupEquiv` on `dihedralSubgroup n d j` recovers
`(d, j mod (n / d))`. -/
@[simp]
theorem nonRotationSubgroupEquiv_dihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (j : ZMod n) :
    nonRotationSubgroupEquiv hn
        ⟨dihedralSubgroup n d j, dihedralSubgroup_not_le_rotations n d j⟩ =
      ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩,
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) j⟩ := by
  have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have : NeZero (n / d) := ⟨hpos_div.ne'⟩
  apply (nonRotationSubgroupEquiv hn).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [nonRotationSubgroupEquiv_symm_apply]
  ext g
  rcases g with i | k
  · simp [mem_dihedralSubgroup_r_iff hn hd]
  · rw [mem_dihedralSubgroup_sr_iff hn hd, mem_dihedralSubgroup_sr_iff hn hd,
      map_natCast, ZMod.natCast_zmod_val]

/-- For $0 < n$, the number of non-rotation subgroups of `DihedralGroup n` equals the divisor sum
`ArithmeticFunction.sigma 1 n`. -/
theorem natCard_nonRotationSubgroups {n : ℕ} (hn : 0 < n) :
    Nat.card { H : Subgroup (DihedralGroup n) // ¬ H ≤ TauCeti.dihedralRotations n } =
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

/-- **Subgroup count of finite dihedral groups**: for every $0 < n$, the number of subgroups of
`DihedralGroup n` (of order $2n$) equals $\sigma_1(n) + \sigma_0(n)$, the sum of the divisors of
$n$ plus the number of divisors of $n$. -/
theorem card_subgroups {n : ℕ} (hn : 0 < n) :
    Nat.card (Subgroup (DihedralGroup n)) =
      ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hfinSub : Finite (Subgroup (DihedralGroup n)) :=
    Finite.of_injective (fun H : Subgroup (DihedralGroup n) ↦ (H : Set (DihedralGroup n)))
      SetLike.coe_injective
  let e : { H : Subgroup (DihedralGroup n) // H ≤ TauCeti.dihedralRotations n } ⊕
      { H : Subgroup (DihedralGroup n) // ¬ H ≤ TauCeti.dihedralRotations n } ≃
      Subgroup (DihedralGroup n) :=
    Equiv.sumCompl (fun H : Subgroup (DihedralGroup n) ↦ H ≤ TauCeti.dihedralRotations n)
  rw [← Nat.card_congr e, Nat.card_sum, natCard_nonRotationSubgroups hn,
    add_comm]
  congr 1
  exact natCard_rotationSubgroups hn

/-- Concrete evaluation: `DihedralGroup 2` (Klein four-group, $|D_2| = 4$) has exactly $5$
subgroups. -/
theorem card_subgroups_two : Nat.card (Subgroup (DihedralGroup 2)) = 5 := by
  rw [card_subgroups (by decide)]
  decide

/-- Concrete evaluation: `DihedralGroup 3` ($S_3$, $|D_3| = 6$) has exactly $6$ subgroups. -/
theorem card_subgroups_three : Nat.card (Subgroup (DihedralGroup 3)) = 6 := by
  rw [card_subgroups (by decide)]
  decide

/-- Concrete evaluation: `DihedralGroup 4` ($|D_4| = 8$) has exactly $10$ subgroups. -/
theorem card_subgroups_four : Nat.card (Subgroup (DihedralGroup 4)) = 10 := by
  rw [card_subgroups (by decide)]
  decide

end SubgroupCount

/-! ### 4. Subgroup Isomorphism and Cyclic--Dihedral Dichotomy -/

section SubgroupDichotomy

/-- For $0 < n$, $d \mid n$, and $k \in \mathbb{Z}/d\mathbb{Z}$, the scaled rotation
`r (((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n))` belongs to `dihedralSubgroup n d j`. -/
theorem mem_dihedralSubgroup_r_mul_cast {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n)
    (k : ZMod d) :
    r (((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)) ∈ dihedralSubgroup n d j := by
  rw [mem_dihedralSubgroup_r_iff hn hd, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- For $0 < n$, $d \mid n$, and $k \in \mathbb{Z}/d\mathbb{Z}$, the shifted reflection
`sr (j + ((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n))` belongs to `dihedralSubgroup n d j`. -/
theorem mem_dihedralSubgroup_sr_add_mul_cast {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n)
    (k : ZMod d) :
    sr (j + ((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)) ∈ dihedralSubgroup n d j := by
  rw [mem_dihedralSubgroup_sr_iff hn hd, map_add, map_mul, map_natCast, ZMod.natCast_self,
    zero_mul, add_zero]

private lemma val_mul_cast_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (k : ZMod d) :
    ((((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)).val / (n / d) : ZMod d) = k := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero d := ⟨hd_pos.ne'⟩
  rw [ZMod.cast_eq_val, ← Nat.cast_mul, ZMod.val_natCast_of_lt, Nat.mul_div_right _ hm_pos,
    ZMod.natCast_zmod_val]
  calc (n / d) * k.val < (n / d) * d := Nat.mul_lt_mul_of_pos_left k.val_lt hm_pos
    _ = n := Nat.div_mul_cancel hd

private lemma mul_cast_div_eq_of_castHom_eq_zero {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) {x : ZMod n}
    (hx : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) x = 0) :
    ((n / d : ℕ) : ZMod n) * (ZMod.cast ((x.val / (n / d) : ℕ) : ZMod d) : ZMod n) = x := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hm_dvd_val : n / d ∣ x.val := by
    have hcast :
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) x = ((x.val : ℕ) : ZMod (n / d)) := by
      rw [← map_natCast (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d))),
        ZMod.natCast_zmod_val]
    rw [hcast, ZMod.natCast_eq_zero_iff] at hx
    exact hx
  have hlt : x.val / (n / d) < d :=
    Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hd]; exact x.val_lt)
  rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul,
    Nat.mul_div_cancel' hm_dvd_val, ZMod.natCast_zmod_val]

/-- Explicit group isomorphism `dihedralSubgroup n d j ≃* DihedralGroup d` for $0 < n$ and
$d \mid n$. Its inverse sends `r k` to `r (((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n))` and
`sr k` to `sr (j + ((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n))`. -/
def dihedralSubgroupMulEquiv {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    dihedralSubgroup n d j ≃* DihedralGroup d :=
  MulEquiv.symm
    { toFun := fun x ↦
        match x with
        | r k => ⟨r (((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)),
            mem_dihedralSubgroup_r_mul_cast hn hd j k⟩
        | sr k => ⟨sr (j + ((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)),
            mem_dihedralSubgroup_sr_add_mul_cast hn hd j k⟩
      invFun := fun g ↦
        match g.val with
        | r i => r ((i.val / (n / d) : ℕ) : ZMod d)
        | sr i => sr (((i - j).val / (n / d) : ℕ) : ZMod d)
      left_inv := by
        rintro (k | k) <;> dsimp only
        · exact congrArg r (val_mul_cast_div hn hd k)
        · rw [add_sub_cancel_left]
          exact congrArg sr (val_mul_cast_div hn hd k)
      right_inv := by
        rintro ⟨i | i, hg⟩ <;> apply Subtype.ext <;> dsimp only
        · exact congrArg r (mul_cast_div_eq_of_castHom_eq_zero hn hd
            ((mem_dihedralSubgroup_r_iff hn hd j i).mp hg))
        · have hsub : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) (i - j) = 0 := by
            rw [map_sub]
            exact sub_eq_zero.mpr ((mem_dihedralSubgroup_sr_iff hn hd j i).mp hg)
          exact congrArg sr
            ((congrArg (j + ·) (mul_cast_div_eq_of_castHom_eq_zero hn hd hsub)).trans
              (add_sub_cancel j i))
      map_mul' := by
        let φ : ZMod d →+ ZMod n := ZMod.mulCastHom (n / d) (Nat.mul_div_cancel' hd)
        have hφ (k : ZMod d) : ((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n) = φ k := by
          rw [ZMod.mulCastHom_apply, mul_comm]
        rintro (k₁ | k₁) (k₂ | k₂) <;> apply Subtype.ext <;>
          simp only [Subgroup.coe_mul, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, hφ]
        · rw [map_add]
        · rw [map_sub, add_sub_assoc]
        · rw [map_add, add_assoc]
        · rw [map_sub, add_sub_add_left_eq_sub] }

@[simp, grind =]
theorem dihedralSubgroupMulEquiv_symm_r {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n)
    (k : ZMod d) :
    (dihedralSubgroupMulEquiv hn hd j).symm (r k) =
      ⟨r (((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)),
        mem_dihedralSubgroup_r_mul_cast hn hd j k⟩ :=
  rfl

@[simp, grind =]
theorem dihedralSubgroupMulEquiv_symm_sr {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n)
    (k : ZMod d) :
    (dihedralSubgroupMulEquiv hn hd j).symm (sr k) =
      ⟨sr (j + ((n / d : ℕ) : ZMod n) * (ZMod.cast k : ZMod n)),
        mem_dihedralSubgroup_sr_add_mul_cast hn hd j k⟩ :=
  rfl

@[simp, grind =]
theorem dihedralSubgroupMulEquiv_r_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    dihedralSubgroupMulEquiv hn hd j
        ⟨r ((n / d : ℕ) : ZMod n), r_div_mem_dihedralSubgroup n d j⟩ =
      r 1 := by
  apply (dihedralSubgroupMulEquiv hn hd j).symm.injective
  rw [MulEquiv.symm_apply_apply, dihedralSubgroupMulEquiv_symm_r]
  apply Subtype.ext
  dsimp only
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
  rcases eq_or_lt_of_le hd1 with hd_eq | hd2
  · subst hd_eq
    simp
  · have : NeZero d := ⟨by omega⟩
    have : Fact (1 < d) := ⟨hd2⟩
    rw [r.injEq, ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one, mul_one]

@[simp, grind =]
theorem dihedralSubgroupMulEquiv_sr {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    dihedralSubgroupMulEquiv hn hd j ⟨sr j, sr_mem_dihedralSubgroup n d j⟩ = sr 0 := by
  apply (dihedralSubgroupMulEquiv hn hd j).symm.injective
  rw [MulEquiv.symm_apply_apply, dihedralSubgroupMulEquiv_symm_sr]
  apply Subtype.ext
  simp

/-- For $0 < n$ and $d \mid n$, `dihedralSubgroup n d j` has cardinality $2d$. -/
theorem natCard_dihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    Nat.card ↥(dihedralSubgroup n d j) = 2 * d := by
  rw [Nat.card_congr (dihedralSubgroupMulEquiv hn hd j).toEquiv, nat_card]

/-- For every $d \ge 2$, `DihedralGroup d` is not cyclic. -/
theorem not_isCyclic_of_two_le {d : ℕ} (hd : 2 ≤ d) : ¬ IsCyclic (DihedralGroup d) :=
  not_isCyclic (by omega)

/-- For every $d \ge 2$ and any $n \in \mathbb{N}$, no subgroup $H \le \mathrm{DihedralGroup}\ n$
isomorphic to `DihedralGroup d` is contained in the cyclic rotation subgroup
`TauCeti.dihedralRotations n`. -/
theorem not_le_rotations_of_mulEquiv_dihedralGroup {n d : ℕ} (hd : 2 ≤ d)
    {H : Subgroup (DihedralGroup n)} (he : Nonempty (H ≃* DihedralGroup d)) :
    ¬ H ≤ TauCeti.dihedralRotations n := by
  rintro hle
  obtain ⟨e⟩ := he
  have hcycH : IsCyclic H :=
    isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective
  exact not_isCyclic_of_two_le hd (isCyclic_of_surjective _ e.surjective)

/-- **Subgroup dichotomy for finite dihedral groups**: for $0 < n$, every subgroup $H$ of
`DihedralGroup n` is either cyclic or isomorphic to `DihedralGroup d` for some divisor $d \mid n$
with $2 \le d$. -/
theorem isCyclic_or_exists_dvd_mulEquiv_dihedralGroup {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, 2 ≤ d ∧ d ∣ n ∧ Nonempty (H ≃* DihedralGroup d) := by
  by_cases hle : H ≤ TauCeti.dihedralRotations n
  · exact Or.inl (isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective)
  · have hspec := subgroup_closure_r_sr hn hle
    set d := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
    have hd : d ∣ n := hspec.1
    obtain ⟨j, _, hHeq⟩ := hspec.2
    have e : H ≃* DihedralGroup d :=
      (MulEquiv.subgroupCongr hHeq).trans (dihedralSubgroupMulEquiv hn hd j)
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
    rcases eq_or_lt_of_le hd1 with hd_eq | hd2
    · have : IsCyclic (DihedralGroup d) := isCyclic_iff.mpr hd_eq.symm
      exact Or.inl (isCyclic_of_surjective _ e.symm.surjective)
    · exact Or.inr ⟨d, hd2, hd, ⟨e⟩⟩

/-- **Subgroup dichotomy for the infinite dihedral group `DihedralGroup 0`**: every subgroup of
`DihedralGroup 0` is either cyclic or isomorphic to `DihedralGroup 0`. -/
theorem isCyclic_or_nonempty_mulEquiv_dihedralGroup_zero (H : Subgroup (DihedralGroup 0)) :
    IsCyclic H ∨ Nonempty (H ≃* DihedralGroup 0) := by
  by_cases hle : H ≤ TauCeti.dihedralRotations 0
  · exact Or.inl (isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective)
  · have hsr : ∃ j : ZMod 0, sr j ∈ H := by
      by_contra hno
      push Not at hno
      refine hle fun g hg ↦ ?_
      rcases g with i | j
      · exact TauCeti.r_mem_dihedralRotations i
      · exact absurd hg (hno j)
    obtain ⟨j, hj⟩ := hsr
    let K := H ⊓ TauCeti.dihedralRotations 0
    have hcycK : IsCyclic K :=
      isCyclic_of_surjective _
        (Subgroup.subgroupOfEquivOfLe (inf_le_right : K ≤ TauCeti.dihedralRotations 0)).surjective
    obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycK
    have hK_zpow : K = Subgroup.zpowers (g₀ : DihedralGroup 0) := by
      calc K = (⊤ : Subgroup K).map K.subtype := by ext x; simp
        _ = (Subgroup.zpowers g₀).map K.subtype := by rw [← hg₀]
        _ = Subgroup.zpowers (g₀ : DihedralGroup 0) := MonoidHom.map_zpowers K.subtype g₀
    obtain ⟨z, hz⟩ := TauCeti.mem_dihedralRotations_iff.mp g₀.property.2
    rw [hz] at hK_zpow
    let zInt : ℤ := z
    let m : ℕ := zInt.natAbs
    have hK_m : K = Subgroup.zpowers (r (m : ZMod 0)) := by
      rw [hK_zpow]
      rcases Int.natAbs_eq zInt with hEq | hEq
      · have hm_eq : (z : ZMod 0) = (m : ZMod 0) := hEq
        rw [hm_eq]
      · have hm_eq : (z : ZMod 0) = -(m : ZMod 0) := hEq
        rw [hm_eq, ← inv_r, Subgroup.zpowers_inv]
    rcases m.eq_zero_or_pos with hm0 | hm_pos
    · left
      have hK_bot : K = ⊥ := by rw [hK_m, hm0]; simp
      have hH_zpow : H = Subgroup.zpowers (sr j) := by
        refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hj)
        rcases x with i | k
        · have hi : r i ∈ K := ⟨hx, TauCeti.r_mem_dihedralRotations i⟩
          rw [hK_bot, Subgroup.mem_bot] at hi
          rw [hi]
          exact one_mem _
        · have hprod : sr j * sr k ∈ K :=
            ⟨mul_mem hj hx, by rw [sr_mul_sr]; exact TauCeti.r_mem_dihedralRotations _⟩
          rw [sr_mul_sr, hK_bot, Subgroup.mem_bot, one_def, r.injEq, sub_eq_zero] at hprod
          rw [hprod]
          exact Subgroup.mem_zpowers _
      rw [hH_zpow]
      infer_instance
    · right
      have hr_mem (k : ZMod 0) : r ((m : ZMod 0) * k) ∈ H := by
        have hmemK : r ((m : ZMod 0) * k) ∈ K := by
          rw [hK_m, Subgroup.mem_zpowers_iff]
          exact ⟨k, r_zpow (m : ZMod 0) k⟩
        exact hmemK.1
      have hsr_mem (k : ZMod 0) : sr (j + (m : ZMod 0) * k) ∈ H := by
        rw [← sr_mul_r]
        exact mul_mem hj (hr_mem k)
      let φ : DihedralGroup 0 →* H :=
        { toFun := fun x ↦
            match x with
            | r k => ⟨r ((m : ZMod 0) * k), hr_mem k⟩
            | sr k => ⟨sr (j + (m : ZMod 0) * k), hsr_mem k⟩
          map_one' := Subtype.ext (by rw [one_def]; simp)
          map_mul' := by
            rintro (k₁ | k₁) (k₂ | k₂) <;> apply Subtype.ext <;>
              simp only [Subgroup.coe_mul, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr,
                r.injEq, sr.injEq] <;> ring }
      have hbij : Function.Bijective φ := by
        refine ⟨?_, ?_⟩
        · rw [injective_iff_map_eq_one]
          rintro (k | k) hk
          · apply Subtype.ext_iff.mp at hk
            change r ((m : ZMod 0) * k) = r 0 at hk
            let kInt : ℤ := k
            have hmul : (m : ℤ) * kInt = 0 := r.inj hk
            have hk0 : (k : ZMod 0) = 0 :=
              (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
            rw [hk0, r_zero]
          · apply Subtype.ext_iff.mp at hk
            change sr (j + (m : ZMod 0) * k) = r 0 at hk
            nomatch hk
        · rintro ⟨i | i, hi⟩
          · have hiK : r i ∈ K := ⟨hi, TauCeti.r_mem_dihedralRotations i⟩
            rw [hK_m, Subgroup.mem_zpowers_iff] at hiK
            obtain ⟨k, hk⟩ := hiK
            rw [r_zpow] at hk
            exact ⟨r (Int.cast k), Subtype.ext hk⟩
          · have hprod : sr j * sr i ∈ K :=
              ⟨mul_mem hj hi, by rw [sr_mul_sr]; exact TauCeti.r_mem_dihedralRotations _⟩
            rw [sr_mul_sr, hK_m, Subgroup.mem_zpowers_iff] at hprod
            obtain ⟨k, hk⟩ := hprod
            rw [r_zpow] at hk
            have hsub : (m : ZMod 0) * Int.cast k = i - j := r.inj hk
            exact ⟨sr (Int.cast k), Subtype.ext (congrArg sr (by rw [hsub, add_sub_cancel]))⟩
      exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

/-- **Unconditional subgroup dichotomy for dihedral groups**: for every $n \in \mathbb{N}$
(including the infinite dihedral group at $n = 0$), every subgroup $H$ of `DihedralGroup n` is
either cyclic or isomorphic to `DihedralGroup d` for some $d \in \mathbb{N}$. -/
theorem isCyclic_or_nonempty_mulEquiv_dihedralGroup (n : ℕ) (H : Subgroup (DihedralGroup n)) :
    IsCyclic H ∨ ∃ d : ℕ, Nonempty (H ≃* DihedralGroup d) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases isCyclic_or_nonempty_mulEquiv_dihedralGroup_zero H with hcyc | he
    · exact Or.inl hcyc
    · exact Or.inr ⟨0, he⟩
  · rcases isCyclic_or_exists_dvd_mulEquiv_dihedralGroup hn H with hcyc | ⟨d, _, _, he⟩
    · exact Or.inl hcyc
    · exact Or.inr ⟨d, he⟩

end SubgroupDichotomy

end DihedralGroup

end
