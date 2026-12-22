module

public import PaperLib.Algebra.Quandle.CycleProfile
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Subquandle Generation, LCM Obstructions, and `(1, 1, ℓ)` Quandles

This module establishes Rehman's subquandle generation and least-common-multiple divisibility
obstructions for finite connected quandles, together with the Lages--Lopes classification of
`(1, 1, ℓ)` connected quandles (`ℓ = 4`).

## Main declarations

- `Rack.zpowFixedPointsSubrack`: the fixed-point subrack `{y : R | (rightTrans x ^ p) y = y}`
  for any `x : R` and `p : ℤ`.
- `Subquandle.compl_rightFold_eq_univ`: every element of a finite connected quandle `Q` is a
  right-nested product of elements outside a proper subquandle `Y`.
- `Subquandle.eq_top_or_eq_top_of_union_eq`: a finite connected quandle cannot be covered by two
  proper subquandles.
- `Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd`,
  `Equiv.Perm.exists_pow_lt_of_mem_permOrbit`,
  `Equiv.Perm.exists_card_permOrbit_eq_of_mem_cycleLengths`: cycle-orbit power periodicity and
  realization lemmas for finite permutations.
- `Quandle.lcm_dvd_or_dvd_of_union_eq_profile`: if `P ∪ S` covers the profile of a finite
  connected quandle, then `P.lcm id ∣ S.lcm id` or `S.lcm id ∣ P.lcm id`.
- `Quandle.lcm_not_dvd_max_dvd_or_dvd`: for `ℓ = lcm {ℓ_i | ℓ_i ∤ ℓ_c}`, either `ℓ ∣ ℓ_c` or
  `ℓ_c ∣ ℓ`.
- `Quandle.length_eq_four_of_profile_eq_one_one`: any finite connected quandle with profile
  `[1, 1, ℓ]` and `3 ≤ ℓ` satisfies `ℓ = 4`.

## Formalization notes

None.

## References

* António Lages, Pedro Lopes, *On a Conjecture by Hayashi on Finite Connected Quandles*,
  arXiv:2405.11660 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles Finset

/-! ### Fixed-Point Subracks and Rehman's Generation and LCM Obstructions -/

namespace Rack

private lemma innerAut_zpow_apply {R : Type*} [Rack R] (x : R) (p : ℤ) (w : R) :
    (innerAut x ^ p) w = (rightTrans x ^ p) w := by
  induction p using Int.induction_on generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, ShelfEquiv.mul_apply, ih, innerAut_apply, zpow_add_one,
      Equiv.Perm.mul_apply, rightTrans_apply]
  | pred n ih =>
    rw [zpow_sub_one, ShelfEquiv.mul_apply, ShelfEquiv.inv_apply, ih, innerAut_symm_apply,
      zpow_sub_one, Equiv.Perm.mul_apply, rightTrans_inv_apply]

/-- The fixed-point subrack `{y : R | (rightTrans x ^ p) y = y}` for any `x : R` and `p : ℤ`. -/
def zpowFixedPointsSubrack {R : Type*} [Rack R] (x : R) (p : ℤ) : Subrack R where
  carrier := {y : R | (rightTrans x ^ p) y = y}
  act_mem' {y z} hy hz := by
    change (rightTrans x ^ p) (y ◃ z) = y ◃ z
    rw [← innerAut_zpow_apply, (innerAut x ^ p).map_act, innerAut_zpow_apply,
      innerAut_zpow_apply, hy, hz]
  invAct_mem' {y z} hy hz := by
    change (rightTrans x ^ p) (y ◃⁻¹ z) = y ◃⁻¹ z
    rw [← innerAut_zpow_apply, (innerAut x ^ p).map_invAct, innerAut_zpow_apply,
      innerAut_zpow_apply, hy, hz]

/-- Membership in `Rack.zpowFixedPointsSubrack x p`. -/
@[simp, grind =] theorem mem_zpowFixedPointsSubrack {R : Type*} [Rack R]
    {x y : R} {p : ℤ} :
    y ∈ zpowFixedPointsSubrack x p ↔ (rightTrans x ^ p) y = y :=
  Iff.rfl

/-- Natural-power membership in `Rack.zpowFixedPointsSubrack x (m : ℤ)`. -/
theorem mem_zpowFixedPointsSubrack_natCast {R : Type*} [Rack R]
    {x y : R} {m : ℕ} :
    y ∈ zpowFixedPointsSubrack x (m : ℤ) ↔ (rightTrans x ^ m) y = y := by
  simp [mem_zpowFixedPointsSubrack]

end Rack

namespace Subquandle

/-- **Rehman's Generation Lemma**: if `Y` is a proper subquandle of a finite connected quandle `Q`,
then every element of `Q` can be written as a right-nested product
`((…(y_n * y_{n-1}) * …) * y_2) * y_1` (`ys.foldr (· ◃ ·) y`) with `y ∉ Y` and all entries
of `ys` outside `Y`. -/
theorem compl_rightFold_eq_univ {Q : Type*} [Quandle Q] [Finite Q]
    (hconn : Rack.IsConnected Q) (Y : Subquandle Q) (hY : Y ≠ ⊤) :
    {x : Q | ∃ (y : Q) (ys : List Q),
      y ∉ Y ∧ (∀ z ∈ ys, z ∉ Y) ∧ x = ys.foldr (· ◃ ·) y} = Set.univ := by
  let Z : Set Q := {x : Q | ∃ (y : Q) (ys : List Q),
    y ∉ Y ∧ (∀ z ∈ ys, z ∉ Y) ∧ x = ys.foldr (· ◃ ·) y}
  have hZ_act : ∀ (w : Q) {x : Q}, x ∈ Z → w ◃ x ∈ Z := by
    rintro w x ⟨y, ys, hy, hys, rfl⟩
    by_cases hw : w ∈ Y
    · refine ⟨w ◃ y, ys.map (w ◃ ·), ?_, ?_, ?_⟩
      · intro hwy
        have hmem := Y.invAct_mem hw hwy
        rw [Rack.invAct_act_eq] at hmem
        exact hy hmem
      · intro u hu
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
        intro hwz
        have hmem := Y.invAct_mem hw hwz
        rw [Rack.invAct_act_eq] at hmem
        exact hys z hz hmem
      · induction ys with
        | nil => rfl
        | cons z zs ih =>
          rw [List.map_cons, List.foldr_cons, List.foldr_cons, Shelf.self_distrib,
            ih (fun u hu ↦ hys u (List.mem_cons_of_mem z hu))]
    · exact ⟨y, w :: ys, hy, fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hw
        · exact hys z hzs, rfl⟩
  have hZ_invAct : ∀ (w : Q) {x : Q}, x ∈ Z → w ◃⁻¹ x ∈ Z := by
    intro w x hx
    let _ := Fintype.ofFinite Q
    classical
    let Zfin : Finset Q := Finset.univ.filter (· ∈ Z)
    have hmap_sub : Zfin.image (w ◃ ·) ⊆ Zfin := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_act w (Finset.mem_filter.mp hv).2⟩
    have himg_eq : Zfin.image (w ◃ ·) = Zfin :=
      Finset.eq_of_subset_of_card_le hmap_sub
        (le_of_eq (Finset.card_image_of_injective Zfin fun _ _ h ↦ (Rack.left_cancel w).mp h).symm)
    have hx_mem : x ∈ Zfin.image (w ◃ ·) := by
      rw [himg_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx_mem
    have hv_eq : w ◃⁻¹ x = v := (Rack.left_cancel w).mp (by rw [Rack.act_invAct_eq, hvx])
    rw [hv_eq]
    exact (Finset.mem_filter.mp hv).2
  have hZ_inner : ∀ g ∈ Rack.innerAutSubgroup Q,
      (∀ z ∈ Z, g z ∈ Z) ∧ (∀ z ∈ Z, g⁻¹ z ∈ Z) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨w, rfl⟩ := hu
      exact ⟨fun z hz ↦ hZ_act w hz, fun z hz ↦ hZ_invAct w hz⟩
    | one => exact ⟨fun _ hz ↦ hz, fun _ hz ↦ hz⟩
    | mul u v _ _ ihu ihv =>
      exact ⟨fun z hz ↦ ihu.1 _ (ihv.1 z hz), fun z hz ↦ ihv.2 _ (ihu.2 z hz)⟩
    | inv u _ ihu => exact ⟨ihu.2, ihu.1⟩
  have hne : Z.Nonempty := by
    have hnot : ¬ ∀ x : Q, x ∈ Y := fun h ↦ hY (Subrack.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    exact ⟨y, y, [], hy, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨⟨g, hg⟩, rfl⟩ := (Rack.isConnected_iff.mp hconn).2 y₀ x
  exact (hZ_inner g hg).1 y₀ hy₀

/-- If a finite connected quandle `Q` is the union of two subquandles `Y` and `Z`, then either
`Y = ⊤` or `Z = ⊤`. -/
theorem eq_top_or_eq_top_of_union_eq {Q : Type*} [Quandle Q] [Finite Q]
    (hconn : Rack.IsConnected Q) (Y Z : Subquandle Q) (hYZ : (Y : Set Q) ∪ Z = Set.univ) :
    Y = ⊤ ∨ Z = ⊤ := by
  by_cases hY : Y = ⊤
  · exact Or.inl hY
  · right
    have hxZ : ∀ x : Q, x ∈ Z := by
      intro x
      have hx := (Set.ext_iff.mp (compl_rightFold_eq_univ hconn Y hY) x).mpr trivial
      obtain ⟨y, ys, hy, hys, rfl⟩ := hx
      have hmem_Z : ∀ w : Q, w ∉ Y → w ∈ Z := fun w hw ↦ by
        have hu : w ∈ (Y : Set Q) ∪ Z := hYZ ▸ Set.mem_univ w
        rcases hu with hwY | hwZ
        · exact False.elim (hw hwY)
        · exact hwZ
      induction ys with
      | nil => exact hmem_Z y hy
      | cons z zs ih =>
        exact Z.act_mem (hmem_Z z (hys z List.mem_cons_self))
          (ih (fun u hu ↦ hys u (List.mem_cons_of_mem z hu)))
    exact eq_top_iff.mpr fun x _ ↦ hxZ x

end Subquandle

namespace Equiv.Perm

private lemma fix_perm_pow {α : Type*} {σ : Perm α} {z : α} (hz : σ z = z) :
    ∀ m : ℕ, (σ ^ m) z = z
  | 0 => rfl
  | m + 1 => by rw [pow_succ, mul_apply, hz, fix_perm_pow hz m]

private lemma permOrbit_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {x y : α} (hy : y ∈ σ.permOrbit x) :
    σ.permOrbit y = σ.permOrbit x := by
  obtain ⟨i, rfl⟩ := mem_permOrbit.mp hy
  ext z
  simp only [mem_permOrbit]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + i, by rw [zpow_add, mul_apply]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - i, by rw [← mul_apply, ← zpow_add, sub_add_cancel]⟩

section OrbitPower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a permutation `σ` on a finite type, `(σ ^ m) x = x` iff `(σ.permOrbit x).card ∣ m`. -/
theorem pow_apply_eq_self_iff_card_permOrbit_dvd (σ : Perm α) (x : α) (m : ℕ) :
    (σ ^ m) x = x ↔ (σ.permOrbit x).card ∣ m := by
  by_cases hx : x ∈ σ.supportFinset
  · rw [permOrbit_eq_support_cycleOf hx]
    set τ := σ.cycleOf x
    have hcyc : τ.IsCycle := isCycle_cycleOf _ (mem_supportFinset_iff.mp hx)
    rw [← hcyc.orderOf]
    constructor
    · intro hm
      rw [← cycleOf_pow_apply_self] at hm
      rw [orderOf_dvd_iff_pow_eq_one]
      ext z
      rw [coe_one, id_eq]
      by_cases hz : z ∈ τ.supportFinset
      · have hxτ : x ∈ τ.supportFinset :=
          (mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hx)).mpr SameCycle.rfl
        obtain ⟨k, hk⟩ :=
            hcyc.sameCycle (mem_supportFinset_iff.mp hxτ) (mem_supportFinset_iff.mp hz)
        have hcomm : τ ^ m * τ ^ k = τ ^ k * τ ^ m := by
          rw [← zpow_natCast τ m, ← zpow_add, add_comm, zpow_add]
        have hcm := DFunLike.congr_fun hcomm x
        simp only [mul_apply] at hcm
        rw [← hk, hcm, hm]
      · exact fix_perm_pow (notMem_supportFinset_iff.mp hz) m
    · intro hdvd
      rw [← cycleOf_pow_apply_self, orderOf_dvd_iff_pow_eq_one.mp hdvd, coe_one, id_eq]
  · rw [permOrbit_eq_singleton_of_notMem_support hx, Finset.card_singleton]
    exact ⟨fun _ ↦ one_dvd m, fun _ ↦ fix_perm_pow (notMem_supportFinset_iff.mp hx) m⟩

/-- If `y ∈ σ.permOrbit x`, then `y = (σ ^ k) x` for some `k < (σ.permOrbit x).card`. -/
theorem exists_pow_lt_of_mem_permOrbit {σ : Perm α} {x y : α} (hy : y ∈ σ.permOrbit x) :
    ∃ k : ℕ, k < (σ.permOrbit x).card ∧ (σ ^ k) x = y := by
  obtain ⟨z, rfl⟩ := mem_permOrbit.mp hy
  have hpos : 0 < orderOf σ := orderOf_pos σ
  have hle_mul : z.natAbs ≤ z.natAbs * orderOf σ :=
    Nat.le_mul_of_pos_right z.natAbs hpos
  have hnonneg : 0 ≤ z + ((z.natAbs * orderOf σ : ℕ) : ℤ) := by
    rcases Int.natAbs_eq z with hz | hz <;> omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnonneg
  have hn_eq : (σ ^ z) x = (σ ^ n) x := by
    have hz1 : (σ ^ z) x = (σ ^ (z + ((z.natAbs * orderOf σ : ℕ) : ℤ))) x := by
      rw [zpow_add, mul_apply, zpow_natCast, mul_comm z.natAbs, pow_mul, pow_orderOf_eq_one,
        one_pow, coe_one, id_eq]
    rw [hz1, hn, zpow_natCast]
  set c := (σ.permOrbit x).card
  have hc_pos : 0 < c := card_permOrbit_pos σ x
  refine ⟨n % c, Nat.mod_lt n hc_pos, ?_⟩
  rw [hn_eq]
  conv_rhs =>
    rw [← Nat.div_add_mod n c, add_comm (c * (n / c)), pow_add, mul_apply,
      (pow_apply_eq_self_iff_card_permOrbit_dvd σ x (c * (n / c))).mpr (dvd_mul_right c _)]

/-- Every length `b ∈ σ.cycleLengths` is realized as `(σ.permOrbit y).card` for some `y : α`. -/
theorem exists_card_permOrbit_eq_of_mem_cycleLengths {σ : Perm α} {b : ℕ}
    (hb : b ∈ σ.cycleLengths) : ∃ y : α, (σ.permOrbit y).card = b := by
  rw [mem_cycleLengths, ← orbitsFinset_card_multiset_eq_parts, Multiset.mem_map] at hb
  obtain ⟨O, hO, rfl⟩ := hb
  obtain ⟨y, rfl⟩ := mem_orbitsFinset.mp (Finset.mem_def.mpr hO)
  exact ⟨y, rfl⟩

end OrbitPower

end Equiv.Perm

namespace Quandle

section LCMObstruction

/-- **Rehman's LCM Obstruction Theorem**: if `P` and `S` are subsets of the cycle-length profile
of a finite connected quandle `Q` whose union equals the profile, then `P.lcm id ∣ S.lcm id` or
`S.lcm id ∣ P.lcm id`. -/
theorem lcm_dvd_or_dvd_of_union_eq_profile {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (P S : Finset ℕ)
    (hPS : P ∪ S = (profile Q hconn).toFinset) :
    P.lcm id ∣ S.lcm id ∨ S.lcm id ∣ P.lcm id := by
  obtain ⟨x⟩ := hconn.1
  set p := P.lcm id
  set q := S.lcm id
  let Y : Subquandle Q := Rack.zpowFixedPointsSubrack x (p : ℤ)
  let Z : Subquandle Q := Rack.zpowFixedPointsSubrack x (q : ℤ)
  have huniv : (Y : Set Q) ∪ (Z : Set Q) = Set.univ := by
    ext y
    simp only [Set.mem_union, SetLike.mem_coe, Rack.mem_zpowFixedPointsSubrack_natCast,
      Set.mem_univ, iff_true, Y, Z]
    have hm : ((Rack.rightTrans x).permOrbit y).card ∈ (profile Q hconn).toFinset := by
      rw [List.mem_toFinset, ← pointCycleLengths_eq_profile hconn x, pointCycleLengths_def]
      exact Equiv.Perm.card_permOrbit_mem_cycleLengths _ y
    rw [← hPS, Finset.mem_union] at hm
    rcases hm with hmP | hmS
    · left
      exact (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ y p).mpr
        (Finset.dvd_lcm hmP)
    · right
      exact (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ y q).mpr
        (Finset.dvd_lcm hmS)
  rcases Subquandle.eq_top_or_eq_top_of_union_eq hconn Y Z huniv with hY | hZ
  · right
    refine Finset.lcm_dvd fun b hb ↦ ?_
    have hb' : b ∈ (Rack.rightTrans x).cycleLengths := by
      rw [← pointCycleLengths_def, pointCycleLengths_eq_profile hconn x, ← List.mem_toFinset, ← hPS]
      exact Finset.mem_union_right P hb
    obtain ⟨y, rfl⟩ := Equiv.Perm.exists_card_permOrbit_eq_of_mem_cycleLengths hb'
    have hyY : y ∈ Y := hY ▸ Subrack.mem_top y
    rw [Rack.mem_zpowFixedPointsSubrack_natCast] at hyY
    exact (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ y p).mp hyY
  · left
    refine Finset.lcm_dvd fun a ha ↦ ?_
    have ha' : a ∈ (Rack.rightTrans x).cycleLengths := by
      rw [← pointCycleLengths_def, pointCycleLengths_eq_profile hconn x, ← List.mem_toFinset, ← hPS]
      exact Finset.mem_union_left S ha
    obtain ⟨y, rfl⟩ := Equiv.Perm.exists_card_permOrbit_eq_of_mem_cycleLengths ha'
    have hyZ : y ∈ Z := hZ ▸ Subrack.mem_top y
    rw [Rack.mem_zpowFixedPointsSubrack_natCast] at hyZ
    exact (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ y q).mp hyZ

/-- In any finite connected quandle `Q` with maximum cycle length `ℓ_c`, if
`ℓ = lcm {ℓ_i | ℓ_i ∤ ℓ_c}`, then either `ℓ ∣ ℓ_c` or `ℓ_c ∣ ℓ`. -/
theorem lcm_not_dvd_max_dvd_or_dvd {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) :
    let ℓc := (profile Q hconn).getLast (profile_ne_nil hconn)
    let ℓ := ((profile Q hconn).toFinset.filter (fun m ↦ ¬ m ∣ ℓc)).lcm id
    ℓ ∣ ℓc ∨ ℓc ∣ ℓ := by
  intro ℓc ℓ
  set P := (profile Q hconn).toFinset.filter (fun m ↦ m ∣ ℓc)
  set S := (profile Q hconn).toFinset.filter (fun m ↦ ¬ m ∣ ℓc)
  have hPS : P ∪ S = (profile Q hconn).toFinset :=
    Finset.filter_union_filter_not_eq (fun m ↦ m ∣ ℓc) _
  have hP_dvd : P.lcm id ∣ ℓc :=
    Finset.lcm_dvd fun m hm ↦ (Finset.mem_filter.mp hm).2
  have hℓc_dvd : ℓc ∣ P.lcm id := by
    refine Finset.dvd_lcm (Finset.mem_filter.mpr ⟨?_, dvd_rfl⟩)
    exact List.mem_toFinset.mpr (List.getLast_mem (profile_ne_nil hconn))
  rcases lcm_dvd_or_dvd_of_union_eq_profile hconn P S hPS with h1 | h2
  · exact Or.inr (hℓc_dvd.trans h1)
  · exact Or.inl (h2.trans hP_dvd)

end LCMObstruction

section OneOneLength

private lemma rightTrans_pow_act {Q : Type*} [Quandle Q] (x y : Q) (k : ℕ) :
    Rack.rightTrans ((Rack.rightTrans x ^ k) y) =
      (Rack.rightTrans x ^ k) * Rack.rightTrans y * (Rack.rightTrans x ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Rack.rightTrans_apply, Rack.rightTrans_act, ih]
    simp only [mul_inv_rev, mul_assoc]

private lemma rightTrans_pow_apply_act {Q : Type*} [Quandle Q] (x y : Q) (k : ℕ) :
    ((Rack.rightTrans x ^ k) y) ◃ x = (Rack.rightTrans x ^ k) (y ◃ x) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Rack.rightTrans_apply]
    conv_lhs => arg 2; rw [← Quandle.fix (x := x)]
    rw [← Shelf.self_distrib, ih]
    rfl

/-- Any finite connected quandle `Q` with profile `[1, 1, ℓ]` and `3 ≤ ℓ` satisfies `ℓ = 4`
(Lages--Lopes). -/
theorem length_eq_four_of_profile_eq_one_one {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) {ℓ : ℕ} (hprof : profile Q hconn = [1, 1, ℓ]) (h3 : 3 ≤ ℓ) :
    ℓ = 4 := by
  have hcard_Q : Fintype.card Q = 2 + ℓ := by
    rw [← sum_profile hconn, hprof]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  have hfix_card : ∀ x : Q, (Finset.univ.filter (fun y : Q ↦ x ◃ y = y)).card = 2 := by
    intro x
    have hcnt : (Rack.rightTrans x).cycleLengths.count 1 = 2 := by
      rw [← pointCycleLengths_def, pointCycleLengths_eq_profile hconn x, hprof]
      have hne : ℓ ≠ 1 := by omega
      simp [hne]
    rw [Equiv.Perm.count_one_cycleLengths] at hcnt
    have hfeq : Fintype.card (Function.fixedPoints (Rack.rightTrans x)) =
        (Finset.univ.filter (fun y : Q ↦ x ◃ y = y)).card := by
      refine Fintype.card_of_subtype (Finset.univ.filter (fun y : Q ↦ x ◃ y = y)) fun y ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.mem_fixedPoints_iff]
      rfl
    omega
  have horb_card_mem : ∀ x y : Q,
      ((Rack.rightTrans x).permOrbit y).card = 1 ∨
        ((Rack.rightTrans x).permOrbit y).card = ℓ := by
    intro x y
    have hm := Equiv.Perm.card_permOrbit_mem_cycleLengths (Rack.rightTrans x) y
    rw [← pointCycleLengths_def, pointCycleLengths_eq_profile hconn x, hprof] at hm
    simpa using hm
  have horb_one_iff : ∀ x y : Q,
      ((Rack.rightTrans x).permOrbit y).card = 1 ↔ x ◃ y = y := by
    intro x y
    constructor
    · intro h1
      have hy0 : y ∈ (Rack.rightTrans x).permOrbit y :=
        Equiv.Perm.self_mem_permOrbit _ y
      have hy1 : x ◃ y ∈ (Rack.rightTrans x).permOrbit y :=
        Equiv.Perm.mem_permOrbit.mpr ⟨1, by simp⟩
      exact Finset.card_le_one.mp (le_of_eq h1) (x ◃ y) hy1 y hy0
    · intro hy
      have hfix : Function.IsFixedPt (Rack.rightTrans x) y := hy
      have heq : (Rack.rightTrans x).permOrbit y = {y} := by
        ext z
        simp only [Equiv.Perm.mem_permOrbit, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩
          exact hfix.perm_zpow k
        · rintro rfl
          exact ⟨0, rfl⟩
      rw [heq, Finset.card_singleton]
  have hpartner : ∀ x : Q, ∃! x' : Q, x' ≠ x ∧ x ◃ x' = x' := by
    intro x
    set F := Finset.univ.filter (fun y : Q ↦ x ◃ y = y)
    set G := Finset.univ.filter (fun y : Q ↦ y ≠ x ∧ x ◃ y = y)
    have hFG : F = insert x G := by
      ext y
      simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rcases eq_or_ne y x with rfl | hne
      · simp
      · simp [hne]
    have hxG : x ∉ G := by simp [G]
    have hG1 : G.card = 1 := by
      have hFc := hfix_card x
      change F.card = 2 at hFc
      rw [hFG, Finset.card_insert_of_notMem hxG] at hFc
      omega
    obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hG1
    refine ⟨x', ?_, fun y hy ↦ ?_⟩
    · have hx'G : x' ∈ G := hx' ▸ Finset.mem_singleton_self x'
      simpa [G] using hx'G
    · have hyG : y ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hx', Finset.mem_singleton] at hyG
      exact hyG
  let φ : Q → Q := fun x ↦ Classical.choose (hpartner x).exists
  have hφ_spec : ∀ x : Q, φ x ≠ x ∧ x ◃ φ x = φ x :=
    fun x ↦ Classical.choose_spec (hpartner x).exists
  have hφ_ne : ∀ x : Q, φ x ≠ x := fun x ↦ (hφ_spec x).1
  have hφ_fix : ∀ x : Q, x ◃ φ x = φ x := fun x ↦ (hφ_spec x).2
  have hφ_uniq : ∀ x y : Q, y ≠ x → x ◃ y = y → y = φ x :=
    fun x y h1 h2 ↦ (hpartner x).unique ⟨h1, h2⟩ (hφ_spec x)
  have hφ_act : ∀ u x : Q, φ (u ◃ x) = u ◃ φ x := by
    intro u x
    symm
    apply hφ_uniq
    · exact (Rack.left_cancel u).ne.mpr (hφ_ne x)
    · rw [← Shelf.self_distrib, hφ_fix x]
  have hφ_comm_pow : ∀ (u : Q) (k : ℕ) (x : Q),
      (Rack.rightTrans u ^ k) (φ x) = φ ((Rack.rightTrans u ^ k) x) := by
    intro u k x
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Rack.rightTrans_apply,
        Rack.rightTrans_apply, ← hφ_act]
  have hφ_symm : ∀ x : Q, φ x ◃ x = x ∧ φ (φ x) = x := by
    intro x
    have hcomm := Rack.commute_rightTrans_of_fixed (hφ_fix x)
    have hcm := DFunLike.congr_fun hcomm x
    simp only [Equiv.Perm.mul_apply, Rack.rightTrans_apply, Quandle.fix] at hcm
    have hfix_or : φ x ◃ x = x ∨ φ x ◃ x = φ x := by
      have hor := horb_card_mem x (φ x ◃ x)
      rcases hor with h1 | hℓ
      · rw [horb_one_iff] at h1
        by_cases hne : φ x ◃ x = x
        · exact Or.inl hne
        · exact Or.inr (hφ_uniq x (φ x ◃ x) hne h1)
      · have h1 := (horb_one_iff x (φ x ◃ x)).mpr hcm.symm
        omega
    rcases hfix_or with hxx | hbad
    · exact ⟨hxx, (hφ_uniq (φ x) x (hφ_ne x).symm hxx).symm⟩
    · have hbad2 : φ x ◃ x = φ x ◃ φ x := hbad.trans (Quandle.fix (x := φ x)).symm
      exact False.elim ((hφ_ne x).symm ((Rack.left_cancel (φ x)).mp hbad2))
  have hact_ne : ∀ x y : Q, y ≠ x → y ≠ φ x → y ◃ x ≠ x ∧ y ◃ x ≠ φ x := by
    intro x y hy1 hy2
    constructor
    · intro hfix
      have hmem : x = φ y := hφ_uniq y x hy1.symm hfix
      have hφy : φ x = y := by rw [hmem, (hφ_symm y).2]
      exact hy2 hφy.symm
    · intro hswap
      have hswap2 : y ◃ φ x = x := by
        rw [← hφ_act y x, hswap, (hφ_symm x).2]
      have hpow2 : (Rack.rightTrans y ^ 2) x = x := by
        rw [pow_two, Equiv.Perm.mul_apply, Rack.rightTrans_apply, Rack.rightTrans_apply,
          hswap, hswap2]
      have hdvd : ((Rack.rightTrans y).permOrbit x).card ∣ 2 :=
        (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ x 2).mp hpow2
      have hne1 : ((Rack.rightTrans y).permOrbit x).card ≠ 1 := fun h1 ↦
        hy2 (by rw [hφ_uniq y x hy1.symm ((horb_one_iff y x).mp h1), (hφ_symm y).2])
      have hcardℓ : ((Rack.rightTrans y).permOrbit x).card = ℓ := by
        rcases horb_card_mem y x with h1 | hℓ
        · exact False.elim (hne1 h1)
        · exact hℓ
      rw [hcardℓ] at hdvd
      have hle2 : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  have horb_eq_filter : ∀ w z : Q, z ≠ w → z ≠ φ w →
      (Rack.rightTrans w).permOrbit z = Finset.univ.filter (fun u : Q ↦ u ≠ w ∧ u ≠ φ w) := by
    intro w z hzw1 hzw2
    set S := Finset.univ.filter (fun u : Q ↦ u ≠ w ∧ u ≠ φ w)
    have hsub : (Rack.rightTrans w).permOrbit z ⊆ S := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      have hcard_u : ((Rack.rightTrans w).permOrbit u).card = ℓ := by
        rw [Equiv.Perm.permOrbit_eq_of_mem hu]
        rcases horb_card_mem w z with h1 | hℓ
        · rw [horb_one_iff] at h1
          exact False.elim (hzw2 (hφ_uniq w z hzw1 h1))
        · exact hℓ
      have hne_fix : w ◃ u ≠ u := by
        intro hfix
        rw [← horb_one_iff] at hfix
        omega
      exact ⟨fun heq ↦ hne_fix (heq ▸ Quandle.fix), fun heq ↦ hne_fix (heq ▸ hφ_fix w)⟩
    have hcard_orb : ((Rack.rightTrans w).permOrbit z).card = ℓ := by
      rcases horb_card_mem w z with h1 | hℓ
      · rw [horb_one_iff] at h1
        exact False.elim (hzw2 (hφ_uniq w z hzw1 h1))
      · exact hℓ
    have hcard_S : S.card = ℓ := by
      have huniv : Finset.univ = insert w (insert (φ w) S) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, S]
        tauto
      have hw1 : w ∉ insert (φ w) S := by simp [S, (hφ_ne w).symm]
      have hw2 : φ w ∉ S := by simp [S]
      have hcu := congrArg Finset.card huniv
      rw [Finset.card_univ, Finset.card_insert_of_notMem hw1,
        Finset.card_insert_of_notMem hw2, hcard_Q] at hcu
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_orb, hcard_S])
  have hhalf_cycle : ∀ w z : Q, z ≠ w → z ≠ φ w →
      ∃ m : ℕ, ℓ = 2 * m ∧ 2 ≤ m ∧
        ∀ u : Q, u ≠ w → u ≠ φ w → (Rack.rightTrans w ^ m) u = φ u := by
    intro w z hzw1 hzw2
    have hφz1 : φ z ≠ w := fun heq ↦ hzw2 (by rw [← heq, (hφ_symm z).2])
    have hφz2 : φ z ≠ φ w := fun heq ↦ hzw1 (by rw [← (hφ_symm z).2, heq, (hφ_symm w).2])
    have hmem : φ z ∈ (Rack.rightTrans w).permOrbit z := by
      rw [horb_eq_filter w z hzw1 hzw2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφz1, hφz2⟩
    have hcard_orb : ((Rack.rightTrans w).permOrbit z).card = ℓ := by
      rcases horb_card_mem w z with h1 | hℓ
      · rw [horb_one_iff] at h1
        exact False.elim (hzw2 (hφ_uniq w z hzw1 h1))
      · exact hℓ
    obtain ⟨m, hm_lt, hm_eq⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hmem
    have hm_lt' : m < ℓ := hcard_orb ▸ hm_lt
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      subst hm0'
      exact hφ_ne z hm_eq.symm
    have hm_φ : (Rack.rightTrans w ^ m) (φ z) = z := by
      rw [hφ_comm_pow, hm_eq, (hφ_symm z).2]
    have h2m : (Rack.rightTrans w ^ (2 * m)) z = z := by
      rw [two_mul, pow_add, Equiv.Perm.mul_apply, hm_eq, hm_φ]
    have hdvd : ℓ ∣ 2 * m := by
      rw [← hcard_orb]
      exact (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ z (2 * m)).mp h2m
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      rcases q with _ | _ | q
      · rw [mul_zero] at hq
        omega
      · rfl
      · have hle : 2 * ℓ ≤ ℓ * (q + 2) := by
          rw [mul_comm 2 ℓ]
          exact Nat.mul_le_mul_left ℓ (by omega)
        have hle2 : 2 * ℓ ≤ 2 * m := hq ▸ hle
        omega
    rw [hq1, mul_one] at hq
    have hℓ_eq : ℓ = 2 * m := hq.symm
    have hm2 : 2 ≤ m := by omega
    refine ⟨m, hℓ_eq, hm2, fun u hu1 hu2 ↦ ?_⟩
    have hu_mem : u ∈ (Rack.rightTrans w).permOrbit z := by
      rw [horb_eq_filter w z hzw1 hzw2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hu2⟩
    obtain ⟨r, _, hr_eq⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hu_mem
    have hcomm : Rack.rightTrans w ^ m * Rack.rightTrans w ^ r =
        Rack.rightTrans w ^ r * Rack.rightTrans w ^ m := by
      rw [← pow_add, add_comm, pow_add]
    have hcm := DFunLike.congr_fun hcomm z
    simp only [Equiv.Perm.mul_apply] at hcm
    rw [← hr_eq, hcm, hm_eq, hφ_comm_pow]
  obtain ⟨x₀⟩ := hconn.1
  have hS0_pos : 0 < (Finset.univ.filter (fun u : Q ↦ u ≠ x₀ ∧ u ≠ φ x₀)).card := by
    have huniv : Finset.univ =
        insert x₀ (insert (φ x₀) (Finset.univ.filter (fun u : Q ↦ u ≠ x₀ ∧ u ≠ φ x₀))) := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
      tauto
    have hw1 : x₀ ∉ insert (φ x₀) (Finset.univ.filter (fun u : Q ↦ u ≠ x₀ ∧ u ≠ φ x₀)) := by
      simp [(hφ_ne x₀).symm]
    have hw2 : φ x₀ ∉ Finset.univ.filter (fun u : Q ↦ u ≠ x₀ ∧ u ≠ φ x₀) := by simp
    have hcu := congrArg Finset.card huniv
    rw [Finset.card_univ, Finset.card_insert_of_notMem hw1,
      Finset.card_insert_of_notMem hw2, hcard_Q] at hcu
    omega
  obtain ⟨y₀, hy₀_mem⟩ := Finset.card_pos.mp hS0_pos
  obtain ⟨_, hy₀1, hy₀2⟩ := Finset.mem_filter.mp hy₀_mem
  have hx₀1 : x₀ ≠ y₀ := hy₀1.symm
  have hx₀2 : x₀ ≠ φ y₀ := fun heq ↦ hy₀2 (by rw [heq, (hφ_symm y₀).2])
  obtain ⟨m, hℓ_eq, hm2, hm_y₀⟩ := hhalf_cycle y₀ x₀ hx₀1 hx₀2
  obtain ⟨m', hℓ_eq', _, hm_x₀⟩ := hhalf_cycle x₀ y₀ hy₀1 hy₀2
  have hmm' : m' = m := by omega
  subst m'
  have hyx_ne : y₀ ◃ x₀ ≠ x₀ ∧ y₀ ◃ x₀ ≠ φ x₀ := hact_ne x₀ y₀ hy₀1 hy₀2
  have hyx_ne_y : y₀ ◃ x₀ ≠ y₀ ∧ y₀ ◃ x₀ ≠ φ y₀ := by
    refine ⟨fun heq ↦ hx₀1 ((Rack.left_cancel y₀).mp (heq.trans (Quandle.fix (x := y₀)).symm)),
      fun heq ↦ hyx_ne.1 ?_⟩
    have h2 : y₀ ◃ (y₀ ◃ x₀) = y₀ ◃ x₀ := by
      rw [heq, hφ_fix y₀]
    exact (Rack.left_cancel y₀).mp h2
  have hφ_yx : φ y₀ ◃ x₀ = φ (y₀ ◃ x₀) := by
    have hyx_orb : y₀ ◃ x₀ ∈ (Rack.rightTrans x₀).permOrbit y₀ := by
      rw [horb_eq_filter x₀ y₀ hy₀1 hy₀2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx_ne⟩
    have hφy_orb : φ y₀ ∈ (Rack.rightTrans x₀).permOrbit y₀ := by
      rw [horb_eq_filter x₀ y₀ hy₀1 hy₀2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact fun heq ↦ hy₀2 (by rw [← heq, (hφ_symm y₀).2])
      · exact fun heq ↦ hy₀1 (by rw [← (hφ_symm y₀).2, heq, (hφ_symm x₀).2])
    obtain ⟨k, _, hk⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hyx_orb
    obtain ⟨p, _, hp⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hφy_orb
    have hcomm : Rack.rightTrans x₀ ^ p * Rack.rightTrans x₀ ^ k =
        Rack.rightTrans x₀ ^ k * Rack.rightTrans x₀ ^ p := by
      rw [← pow_add, add_comm, pow_add]
    have hcm := DFunLike.congr_fun hcomm y₀
    simp only [Equiv.Perm.mul_apply] at hcm
    conv_lhs => arg 1; rw [← hp]
    rw [rightTrans_pow_apply_act, ← hk, hcm, hp, hφ_comm_pow, hk]
  have hrt_φy : Rack.rightTrans (φ y₀) = Rack.rightTrans y₀ ^ (m + 1) := by
    have hcomm_φy : Rack.rightTrans (φ y₀) * Rack.rightTrans y₀ =
        Rack.rightTrans y₀ * Rack.rightTrans (φ y₀) :=
      Rack.commute_rightTrans_of_fixed (hφ_fix y₀)
    have hx₀_eq : (Rack.rightTrans (φ y₀)) x₀ = (Rack.rightTrans y₀ ^ (m + 1)) x₀ := by
      rw [Rack.rightTrans_apply, hφ_yx, ← hm_y₀ (y₀ ◃ x₀) hyx_ne_y.1 hyx_ne_y.2]
      change (Rack.rightTrans y₀ ^ m) (Rack.rightTrans y₀ x₀) = (Rack.rightTrans y₀ ^ (m + 1)) x₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ]
    ext z
    rcases eq_or_ne y₀ z with rfl | hz1
    · rw [Rack.rightTrans_apply, (hφ_symm y₀).1]
      exact (Equiv.Perm.fix_perm_pow (Quandle.fix (x := y₀)) (m + 1)).symm
    · rcases eq_or_ne (φ y₀) z with rfl | hz2
      · rw [Rack.rightTrans_apply, Quandle.fix]
        exact (Equiv.Perm.fix_perm_pow (hφ_fix y₀) (m + 1)).symm
      · have hz_orb : z ∈ (Rack.rightTrans y₀).permOrbit x₀ := by
          rw [horb_eq_filter y₀ x₀ hx₀1 hx₀2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1.symm, hz2.symm⟩
        obtain ⟨r, _, hr⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hz_orb
        have hcomm_r : Rack.rightTrans (φ y₀) * Rack.rightTrans y₀ ^ r =
            Rack.rightTrans y₀ ^ r * Rack.rightTrans (φ y₀) :=
          Commute.pow_right hcomm_φy r
        have hcomm_m1 : Rack.rightTrans y₀ ^ (m + 1) * Rack.rightTrans y₀ ^ r =
            Rack.rightTrans y₀ ^ r * Rack.rightTrans y₀ ^ (m + 1) := by
          rw [← pow_add, add_comm, pow_add]
        have hcr1 := DFunLike.congr_fun hcomm_r x₀
        have hcr2 := DFunLike.congr_fun hcomm_m1 x₀
        simp only [Equiv.Perm.mul_apply] at hcr1 hcr2
        rw [← hr, hcr1, hx₀_eq, ← hcr2]
  have hpow_2m_id : ∀ w : Q, Rack.rightTrans w ^ (2 * m) = 1 := by
    intro w
    ext u
    rw [Equiv.Perm.coe_one, id_eq, Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd]
    rcases horb_card_mem w u with h1 | hℓ
    · rw [h1]
      exact one_dvd _
    · rw [hℓ, hℓ_eq]
  have hconj_eq : Rack.rightTrans x₀ ^ m * Rack.rightTrans y₀ * Rack.rightTrans x₀ ^ m =
      Rack.rightTrans y₀ ^ (m + 1) := by
    have hφy_pow : φ y₀ = (Rack.rightTrans x₀ ^ m) y₀ := (hm_x₀ y₀ hy₀1 hy₀2).symm
    have hinv_eq : (Rack.rightTrans x₀ ^ m)⁻¹ = Rack.rightTrans x₀ ^ m := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, hpow_2m_id x₀]
    rw [← hrt_φy, hφy_pow, rightTrans_pow_act, hinv_eq]
  by_contra hne4
  have hm3 : 3 ≤ m := by omega
  set u := (Rack.rightTrans y₀ ^ (m + 2)) x₀
  have hu1 : u ≠ x₀ := by
    intro hux
    have hdvd : ((Rack.rightTrans y₀).permOrbit x₀).card ∣ m + 2 :=
      (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ x₀ (m + 2)).mp hux
    have hcard_x₀ : ((Rack.rightTrans y₀).permOrbit x₀).card = 2 * m := by
      rcases horb_card_mem y₀ x₀ with h1 | hℓ
      · rw [horb_one_iff] at h1
        exact False.elim (hx₀2 (hφ_uniq y₀ x₀ hx₀1 h1))
      · exact hℓ.trans hℓ_eq
    rw [hcard_x₀] at hdvd
    have hle : 2 * m ≤ m + 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hu2 : u ≠ φ x₀ := by
    intro huφ
    have hφx₀ : φ x₀ = (Rack.rightTrans y₀ ^ m) x₀ := (hm_y₀ x₀ hx₀1 hx₀2).symm
    have hu_eq : (Rack.rightTrans y₀ ^ m) ((Rack.rightTrans y₀ ^ 2) x₀) =
        (Rack.rightTrans y₀ ^ m) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      exact huφ.trans hφx₀
    have hx2 : (Rack.rightTrans y₀ ^ 2) x₀ = x₀ := (Rack.rightTrans y₀ ^ m).injective hu_eq
    have hdvd : ((Rack.rightTrans y₀).permOrbit x₀).card ∣ 2 :=
      (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd _ x₀ 2).mp hx2
    have hcard_x₀ : ((Rack.rightTrans y₀).permOrbit x₀).card = 2 * m := by
      rcases horb_card_mem y₀ x₀ with h1 | hℓ
      · rw [horb_one_iff] at h1
        exact False.elim (hx₀2 (hφ_uniq y₀ x₀ hx₀1 h1))
      · exact hℓ.trans hℓ_eq
    rw [hcard_x₀] at hdvd
    have hle : 2 * m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hu_y : u ≠ y₀ ∧ u ≠ φ y₀ := by
    have hu_orb : u ∈ (Rack.rightTrans y₀).permOrbit x₀ :=
      Equiv.Perm.mem_permOrbit.mpr ⟨m + 2, rfl⟩
    rw [horb_eq_filter y₀ x₀ hx₀1 hx₀2, Finset.mem_filter] at hu_orb
    exact hu_orb.2
  have hcm := DFunLike.congr_fun hconj_eq (y₀ ◃ x₀)
  simp only [Equiv.Perm.mul_apply] at hcm
  have hstep1 : (Rack.rightTrans x₀ ^ m) (y₀ ◃ x₀) = (Rack.rightTrans y₀ ^ (m + 1)) x₀ := by
    rw [hm_x₀ _ hyx_ne.1 hyx_ne.2, ← hm_y₀ (y₀ ◃ x₀) hyx_ne_y.1 hyx_ne_y.2]
    change (Rack.rightTrans y₀ ^ m) (Rack.rightTrans y₀ x₀) = (Rack.rightTrans y₀ ^ (m + 1)) x₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
  have hstep2 : Rack.rightTrans y₀ ((Rack.rightTrans y₀ ^ (m + 1)) x₀) = u := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hstep3 : (Rack.rightTrans x₀ ^ m) u = (Rack.rightTrans y₀ ^ 2) x₀ := by
    rw [hm_x₀ u hu1 hu2, ← hm_y₀ u hu_y.1 hu_y.2]
    change (Rack.rightTrans y₀ ^ m) ((Rack.rightTrans y₀ ^ (m + 2)) x₀) =
      (Rack.rightTrans y₀ ^ 2) x₀
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hexp : m + (m + 2) = 2 * m + 2 := by omega
    rw [hexp, pow_add, Equiv.Perm.mul_apply, hpow_2m_id y₀, Equiv.Perm.coe_one, id_eq]
  have hrhs : (Rack.rightTrans y₀ ^ (m + 1)) (y₀ ◃ x₀) = u := by
    change (Rack.rightTrans y₀ ^ (m + 1)) (Rack.rightTrans y₀ x₀) = u
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
  rw [hstep1, hstep2, hstep3, hrhs] at hcm
  have hfinal : (Rack.rightTrans y₀ ^ 2) x₀ = (Rack.rightTrans y₀ ^ 2) (φ x₀) := by
    have hφx₀ : φ x₀ = (Rack.rightTrans y₀ ^ m) x₀ := (hm_y₀ x₀ hx₀1 hx₀2).symm
    rw [hcm, hφx₀, ← Equiv.Perm.mul_apply, ← pow_add, add_comm 2 m]
  exact (hφ_ne x₀).symm ((Rack.rightTrans y₀ ^ 2).injective hfinal)

end OneOneLength

end Quandle
