module

public import PaperLib.Combinatorics.Additive.CoordCompression
public import PaperLib.Combinatorics.Additive.DiscreteBrunnMinkowski
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Down-Set Discrete Brunn–Minkowski Inequalities and Box-Preserving Compression

This module develops box-preserving properties of coordinate compression and down-set discrete
Brunn–Minkowski lower bounds for finite subsets of integer lattices `ι → ℤ`, following the
down-set slicing method of Green and Tao (2006).

## Main results

* `PaperLib.Combinatorics.Additive.coordCompress_mem_box`,
  `PaperLib.Combinatorics.Additive.compressAlong_mem_box`,
  `PaperLib.Combinatorics.Additive.fullCoordCompress_mem_box`:
  coordinate compression preserves containment in any nonnegative integer box
  `∏ j, [0, L j]`.
* `PaperLib.Combinatorics.Additive.card_add_negBoolCube_le_of_isDownSet`:
  for a down-set `U ⊆ ι → ℤ`, the thickened set `U + {-1, 0}^ι` exceeds `#U` by at most
  `2 ^ |ι|` times the sum of its coordinate-hyperplane boundary sizes.
* `PaperLib.Combinatorics.Additive.two_pow_mul_card_le_card_add_self_of_isDownSet`:
  for any down-set `D ⊆ ι → ℤ` with nonempty index type `ι`,
  `2 ^ |ι| * #D ≤ #(D + D) + 2 ^ |ι| * ∑ i, #((D + D).filter (fun x ↦ x i = 0))`.
* `PaperLib.Combinatorics.Additive.two_pow_mul_card_le_card_add_self_add_box_slice_error`:
  fiberwise slicing along any nonempty coordinate subset `S ⊆ ι` yields
  `2 ^ #S * #B ≤ #(B + B) + 2 ^ (2 * #S) * (∏ j, (L j + 1)) * ∑ i ∈ S, (L i + 1)⁻¹`
  for every down-set `B` contained in `∏ j, [0, L j]`.

## References

* B. Green and T. Tao, *Compressions, convex geometry and the Freiman–Bilu theorem*,
  Q. J. Math. **57** (2006), no. 4, 495–504.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics **105**,
  Cambridge University Press, 2006.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

open scoped Pointwise
open Finset

namespace PaperLib.Combinatorics.Additive

public section

/-! ### Box preservation under coordinate compression -/

/-- Coordinate compression along coordinate `i` preserves membership in any nonnegative integer
box `∏ j, [0, L j]`. -/
theorem coordCompress_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {A : Finset (ι → ℤ)} {L : ι → ℕ}
    (hA : ∀ x ∈ A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) :
    ∀ x ∈ Finset.coordCompress i A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ) := by
  intro x hx j
  obtain ⟨t, ht, hxi⟩ := Finset.mem_coordCompress.mp hx
  have hfib_ne : (Finset.coordFiber i x A).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le t) ht)
  obtain ⟨a, ha⟩ := hfib_ne
  have hupd_mem : Function.update x i a ∈ A := (Finset.mem_coordFiber).mp ha
  by_cases hji : j = i
  · subst hji
    refine ⟨?_, ?_⟩
    · rw [hxi]
      exact Nat.cast_nonneg t
    · have hsub : Finset.coordFiber j x A ⊆ Finset.Icc (0 : ℤ) (L j : ℤ) := by
        intro r hr
        have hrmem : Function.update x j r ∈ A := (Finset.mem_coordFiber).mp hr
        have hb := hA _ hrmem j
        rw [Function.update_self] at hb
        exact Finset.mem_Icc.mpr hb
      have hcard : #(Finset.coordFiber j x A) ≤ L j + 1 := by
        have hle := Finset.card_le_card hsub
        rw [Int.card_Icc] at hle
        have heq : ((L j : ℤ) + 1 - 0).toNat = L j + 1 := by omega
        omega
      have ht_le : t ≤ L j := Nat.lt_succ_iff.mp (lt_of_lt_of_le ht hcard)
      rw [hxi]
      exact_mod_cast ht_le
  · have hb := hA _ hupd_mem j
    rwa [Function.update_of_ne hji] at hb

/-- Sequential coordinate compression along a list of coordinates preserves membership in any
nonnegative integer box `∏ j, [0, L j]`. -/
theorem compressAlong_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι)
    {A : Finset (ι → ℤ)} {L : ι → ℕ}
    (hA : ∀ x ∈ A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) :
    ∀ x ∈ Finset.compressAlong l A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ) := by
  induction l with
  | nil =>
      simpa [Finset.compressAlong_nil] using hA
  | cons i l ih =>
      rw [Finset.compressAlong_cons]
      exact coordCompress_mem_box i ih

/-- Full coordinate compression on `Fin r → ℤ` preserves membership in any nonnegative integer
box `∏ j, [0, L j]`. -/
theorem fullCoordCompress_mem_box {r : ℕ} {A : Finset (Fin r → ℤ)} {L : Fin r → ℕ}
    (hA : ∀ x ∈ A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) :
    ∀ x ∈ Finset.fullCoordCompress r A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ) := by
  rw [Finset.fullCoordCompress_def]
  exact compressAlong_mem_box (List.finRange r) hA

/-! ### Down-set discrete Brunn–Minkowski inequality -/

private def posPart {ι : Type*} (z : ι → ℤ) : ι → ℤ :=
  fun j ↦ max (z j) 0

/-- Adding the negative Boolean cube `{-1, 0}^ι` to a down-set `U ⊆ ι → ℤ` increases its
cardinality by at most `2 ^ |ι|` times the sum of its coordinate-hyperplane boundary sizes. -/
theorem card_add_negBoolCube_le_of_isDownSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Finset (ι → ℤ)} (hU : Finset.IsDownSet U) :
    #(U + Finset.negBoolCube ι) ≤
      #U + 2 ^ Fintype.card ι * ∑ i : ι, #(U.filter fun x ↦ x i = 0) := by
  have hdown := (Finset.isDownSet_iff_natCast (A := U)).mp hU
  let X : Finset (ι → ℤ) := (U + Finset.negBoolCube ι) \ U
  let B : Finset (ι → ℤ) := Finset.univ.biUnion fun i : ι ↦ U.filter fun x ↦ x i = 0
  have hsplit : #(U + Finset.negBoolCube ι) ≤ #U + #X := by
    have h1 : #X + #((U + Finset.negBoolCube ι) ∩ U) = #(U + Finset.negBoolCube ι) :=
      Finset.card_sdiff_add_card_inter (U + Finset.negBoolCube ι) U
    have h2 : #((U + Finset.negBoolCube ι) ∩ U) ≤ #U :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hmaps : ∀ z ∈ X, posPart z ∈ B := by
    intro z hz
    obtain ⟨hzadd, hznot⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_add.mp hzadd
    have he' := (Finset.mem_negBoolCube).mp he
    obtain ⟨un, hun⟩ := hdown.1 u hu
    have hu_nonneg : ∀ j, 0 ≤ u j := by
      intro j
      rw [hun]
      exact Nat.cast_nonneg (un j)
    have hpos_mem : posPart (u + e) ∈ U := by
      refine hdown.2 u hu (posPart (u + e)) ?_ ?_
      · refine ⟨fun j ↦ (posPart (u + e) j).toNat, ?_⟩
        funext j
        have hnn : 0 ≤ posPart (u + e) j := le_max_right _ _
        exact (Int.toNat_of_nonneg hnn).symm
      · intro j
        have hej : e j ≤ 0 := by rcases he' j with h | h <;> omega
        dsimp [posPart]
        exact max_le (by change u j + e j ≤ u j; omega) (hu_nonneg j)
    have hex_neg : ∃ i : ι, (u + e) i < 0 := by
      by_contra hno
      push Not at hno
      have heq : posPart (u + e) = u + e := by
        funext j
        exact max_eq_left (hno j)
      exact hznot (heq ▸ hpos_mem)
    obtain ⟨i, hi⟩ := hex_neg
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hpos_mem, ?_⟩⟩
    exact max_eq_right (le_of_lt hi)
  have hfib : ∀ w ∈ B, #(X.filter fun z ↦ posPart z = w) ≤ 2 ^ Fintype.card ι := by
    intro w _
    have hsub :
        (X.filter fun z ↦ posPart z = w) ⊆
          Fintype.piFinset fun j : ι ↦ ({-1, w j} : Finset ℤ) := by
      intro z hz
      obtain ⟨hzX, hzw⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzadd, _⟩ := Finset.mem_sdiff.mp hzX
      obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_add.mp hzadd
      have he' := (Finset.mem_negBoolCube).mp he
      obtain ⟨un, hun⟩ := hdown.1 u hu
      refine Fintype.mem_piFinset.mpr fun j ↦ ?_
      have hzj_ge : -1 ≤ (u + e) j := by
        have huj : 0 ≤ u j := by rw [hun]; exact Nat.cast_nonneg (un j)
        have hej : -1 ≤ e j := by rcases he' j with h | h <;> omega
        change -1 ≤ u j + e j
        omega
      have hmax : max ((u + e) j) 0 = w j := congrFun hzw j
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : 0 ≤ (u + e) j
      · right
        rw [max_eq_left h0] at hmax
        exact hmax
      · left
        omega
    calc
      #(X.filter fun z ↦ posPart z = w)
          ≤ #(Fintype.piFinset fun j : ι ↦ ({-1, w j} : Finset ℤ)) :=
            Finset.card_le_card hsub
      _ = ∏ j : ι, #({-1, w j} : Finset ℤ) := Fintype.card_piFinset _
      _ ≤ ∏ _j : ι, 2 := Finset.prod_le_prod fun _ _ ↦ Finset.card_le_two
      _ = 2 ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  have hX_le : #X ≤ 2 ^ Fintype.card ι * #B := by
    calc
      #X = ∑ w ∈ B, #(X.filter fun z ↦ posPart z = w) :=
            Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _w ∈ B, 2 ^ Fintype.card ι := Finset.sum_le_sum hfib
      _ = #B * 2 ^ Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ Fintype.card ι * #B := mul_comm _ _
  have hB_le : #B ≤ ∑ i : ι, #(U.filter fun x ↦ x i = 0) := Finset.card_biUnion_le
  calc
    #(U + Finset.negBoolCube ι) ≤ #U + #X := hsplit
    _ ≤ #U + 2 ^ Fintype.card ι * #B := Nat.add_le_add_left hX_le #U
    _ ≤ #U + 2 ^ Fintype.card ι * ∑ i : ι, #(U.filter fun x ↦ x i = 0) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hB_le) #U

/-- Down-set discrete Brunn–Minkowski doubling inequality: for any down-set `D ⊆ ι → ℤ` with
nonempty index type `ι`, `2 ^ |ι| * #D` is bounded by `#(D + D)` plus `2 ^ |ι|` times the sum
of the coordinate-hyperplane boundary sizes of `D + D`. -/
theorem two_pow_mul_card_le_card_add_self_of_isDownSet {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {D : Finset (ι → ℤ)} (hD : Finset.IsDownSet D) :
    2 ^ Fintype.card ι * #D ≤
      #(D + D) + 2 ^ Fintype.card ι * ∑ i : ι, #((D + D).filter fun x ↦ x i = 0) := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  · calc
      2 ^ Fintype.card ι * #D
          ≤ #(D + D + Finset.boolCube ι) :=
            Finset.two_pow_mul_card_le_card_add_self_add_boolCube hDne
      _ = #(D + D + Finset.negBoolCube ι) :=
            (Finset.card_add_add_negBoolCube_eq D D).symm
      _ ≤ #(D + D) + 2 ^ Fintype.card ι * ∑ i : ι, #((D + D).filter fun x ↦ x i = 0) :=
            card_add_negBoolCube_le_of_isDownSet (hD.add hD)

/-! ### Fiberwise slicing down-set Brunn–Minkowski bound inside a box -/

private def piOut {ι : Type*} (S : Finset ι) (x : ι → ℤ) : {j : ι // j ∉ S} → ℤ :=
  fun j ↦ x j.val

private def piIn {ι : Type*} (S : Finset ι) (x : ι → ℤ) : {j : ι // j ∈ S} → ℤ :=
  fun j ↦ x j.val

private def slice {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (B : Finset (ι → ℤ))
    (y : {j : ι // j ∉ S} → ℤ) : Finset ({j : ι // j ∈ S} → ℤ) :=
  (B.filter fun x ↦ piOut S x = y).image (piIn S)

private def glue {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : {j : ι // j ∈ S} → ℤ) (v : {j : ι // j ∉ S} → ℤ) : ι → ℤ :=
  fun j ↦ if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, hj⟩

private lemma card_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (B : Finset (ι → ℤ)) (y : {j : ι // j ∉ S} → ℤ) :
    #(slice S B y) = #(B.filter fun x ↦ piOut S x = y) := by
  unfold slice
  refine Finset.card_image_of_injOn ?_
  intro x₁ hx₁ x₂ hx₂ hpi
  have h1 := (Finset.mem_filter.mp hx₁).2
  have h2 := (Finset.mem_filter.mp hx₂).2
  funext j
  by_cases hj : j ∈ S
  · exact congrFun hpi ⟨j, hj⟩
  · have h1j : x₁ j = y ⟨j, hj⟩ := congrFun h1 ⟨j, hj⟩
    have h2j : x₂ j = y ⟨j, hj⟩ := congrFun h2 ⟨j, hj⟩
    exact h1j.trans h2j.symm

private lemma sum_card_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (B : Finset (ι → ℤ)) :
    ∑ y ∈ B.image (piOut S), #(slice S B y) = #B := by
  have h1 :
      ∑ y ∈ B.image (piOut S), #(slice S B y) =
        ∑ y ∈ B.image (piOut S), #(B.filter fun x ↦ piOut S x = y) :=
    Finset.sum_congr rfl fun y _ ↦ card_slice S B y
  rw [h1]
  exact (Finset.card_eq_sum_card_image (piOut S) B).symm

private lemma isDownSet_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {B : Finset (ι → ℤ)} (hB : Finset.IsDownSet B)
    (y : {j : ι // j ∉ S} → ℤ) :
    Finset.IsDownSet (slice S B y) := by
  rw [Finset.isDownSet_iff]
  intro i
  rw [Finset.isCoordDownSet_iff]
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hxB, hxy⟩ := Finset.mem_filter.mp hx
  have hBi := (Finset.isCoordDownSet_iff).mp ((Finset.isDownSet_iff).mp hB i.val)
  obtain ⟨n, hxn, hupd⟩ := hBi x hxB
  refine ⟨n, hxn, fun m hm ↦ ?_⟩
  refine Finset.mem_image.mpr ⟨Function.update x i.val
      (m : ℤ), Finset.mem_filter.mpr ⟨hupd m hm, ?_⟩,
    ?_⟩
  · funext j
    have hne : j.val ≠ i.val := fun h ↦ j.property (h ▸ i.property)
    simpa [piOut, Function.update_of_ne hne] using congrFun hxy j
  · funext k
    by_cases hki : k = i
    · subst hki
      simp [piIn]
    · have hne : k.val ≠ i.val := fun h ↦ hki (Subtype.ext h)
      simp [piIn, Function.update_of_ne hne, Function.update_of_ne hki]

private lemma sum_card_slice_add_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (B : Finset (ι → ℤ)) :
    ∑ y ∈ B.image (piOut S), #(slice S B y + slice S B y) ≤ #(B + B) := by
  let Y := B.image (piOut S)
  let T : ({j : ι // j ∉ S} → ℤ) → Finset (ι → ℤ) :=
    fun y ↦ (slice S B y + slice S B y).image fun z ↦ glue S z (y + y)
  have hcard : ∀ y ∈ Y, #(T y) = #(slice S B y + slice S B y) := by
    intro y _
    refine Finset.card_image_of_injOn ?_
    intro z₁ _ z₂ _ hglue
    funext k
    have hk := congrFun hglue k.val
    simpa [glue, k.property] using hk
  have hsub : Y.biUnion T ⊆ B + B := by
    intro w hw
    obtain ⟨y, _, hwT⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwT
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
    obtain ⟨hx₁B, hx₁y⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂B, hx₂y⟩ := Finset.mem_filter.mp hx₂
    have heq : glue S (piIn S x₁ + piIn S x₂) (y + y) = x₁ + x₂ := by
      funext j
      by_cases hj : j ∈ S
      · simp [glue, hj, piIn]
      · have h1 : x₁ j = y ⟨j, hj⟩ := congrFun hx₁y ⟨j, hj⟩
        have h2 : x₂ j = y ⟨j, hj⟩ := congrFun hx₂y ⟨j, hj⟩
        dsimp [glue]
        split_ifs
        change y ⟨j, hj⟩ + y ⟨j, hj⟩ = x₁ j + x₂ j
        rw [h1, h2]
    rw [heq]
    exact Finset.add_mem_add hx₁B hx₂B
  have hdisj : Set.PairwiseDisjoint (Y : Set ({j : ι // j ∉ S} → ℤ)) T := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨z₂, _, hglue⟩ := Finset.mem_image.mp hw₂
    funext j
    have hj := congrFun hglue j.val
    dsimp [glue] at hj
    split_ifs at hj with h
    · exact absurd h j.property
    · change y₂ j + y₂ j = y₁ j + y₁ j at hj
      omega
  calc
    ∑ y ∈ Y, #(slice S B y + slice S B y)
        = ∑ y ∈ Y, #(T y) := Finset.sum_congr rfl fun y hy ↦ (hcard y hy).symm
    _ = #(Y.biUnion T) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(B + B) := Finset.card_le_card hsub

private lemma card_slice_add_self_filter_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {B : Finset (ι → ℤ)} {L : ι → ℕ}
    (hBox : ∀ x ∈ B, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ))
    (y : {j : ι // j ∉ S} → ℤ) (i : {j : ι // j ∈ S}) :
    #((slice S B y + slice S B y).filter fun z ↦ z i = 0) ≤
      ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1) := by
  have hbox_slice : ∀ u ∈ slice S B y, ∀ k : {j : ι // j ∈ S}, 0 ≤ u k ∧ u k ≤ (L k.val : ℤ) := by
    intro u hu k
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact hBox x (Finset.mem_filter.mp hx).1 k.val
  let F : {j : ι // j ∈ S} → Finset ℤ :=
    fun k ↦ if k = i then ({0} : Finset ℤ) else Finset.Icc (0 : ℤ) (2 * (L k.val : ℤ))
  have hsub : ((slice S B y + slice S B y).filter fun z ↦ z i = 0) ⊆ Fintype.piFinset F := by
    intro z hz
    obtain ⟨hzadd, hzi⟩ := Finset.mem_filter.mp hz
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hzadd
    refine Fintype.mem_piFinset.mpr fun k ↦ ?_
    dsimp [F]
    split_ifs with hki
    · subst hki
      exact Finset.mem_singleton.mpr hzi
    · have h1 := hbox_slice u₁ hu₁ k
      have h2 := hbox_slice u₂ hu₂ k
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · change 0 ≤ u₁ k + u₂ k; omega
      · change u₁ k + u₂ k ≤ 2 * (L k.val : ℤ); omega
  calc
    #((slice S B y + slice S B y).filter fun z ↦ z i = 0)
        ≤ #(Fintype.piFinset F) := Finset.card_le_card hsub
    _ = ∏ k : {j : ι // j ∈ S}, #(F k) := Fintype.card_piFinset F
    _ = #(F i) * ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, #(F k) :=
        (Finset.mul_prod_erase Finset.univ (fun k ↦ #(F k)) (Finset.mem_univ i)).symm
    _ = ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1) := by
        have hFi : #(F i) = 1 := by simp [F]
        rw [hFi, one_mul]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hFk : F k = Finset.Icc (0 : ℤ) (2 * (L k.val : ℤ)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hki
        rw [hFk, Int.card_Icc]
        omega

private lemma card_image_piOut_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {B : Finset (ι → ℤ)} {L : ι → ℕ}
    (hBox : ∀ x ∈ B, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) :
    #(B.image (piOut S)) ≤ ∏ j : {j : ι // j ∉ S}, (L j.val + 1) := by
  let G : {j : ι // j ∉ S} → Finset ℤ := fun j ↦ Finset.Icc (0 : ℤ) (L j.val : ℤ)
  have hsub : B.image (piOut S) ⊆ Fintype.piFinset G := by
    intro y hy
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (hBox x hxB j.val)
  calc
    #(B.image (piOut S)) ≤ #(Fintype.piFinset G) := Finset.card_le_card hsub
    _ = ∏ j : {j : ι // j ∉ S}, #(G j) := Fintype.card_piFinset G
    _ = ∏ j : {j : ι // j ∉ S}, (L j.val + 1) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [G, Int.card_Icc]
        omega

private lemma prod_box_slice_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → ℕ) (S : Finset ι) (i : {j : ι // j ∈ S}) :
    (L i.val + 1) *
        ((∏ j : {j : ι // j ∉ S}, (L j.val + 1)) *
          (∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1))) ≤
      2 ^ #S * ∏ j : ι, (L j + 1) := by
  have hstep1 :
      ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1) ≤
        2 ^ #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) *
          ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (L k.val + 1) := by
    calc
      ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1)
          ≤ ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * (L k.val + 1)) :=
            Finset.prod_le_prod fun _ _ ↦ by omega
      _ = (∏ _k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, 2) *
            ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (L k.val + 1) :=
            Finset.prod_mul_distrib
      _ = 2 ^ #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) *
            ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (L k.val + 1) := by
            rw [Finset.prod_const]
  have hpow : 2 ^ #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) ≤ 2 ^ #S := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) ≤
        #(Finset.univ : Finset {j : ι // j ∈ S}) :=
      Finset.card_le_card (Finset.erase_subset _ _)
    simp only [Finset.card_univ, Fintype.card_coe] at h1
    exact h1
  have hprod_S :
      (L i.val + 1) * ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (L k.val + 1) =
        ∏ j ∈ S, (L j + 1) := by
    rw [Finset.mul_prod_erase Finset.univ (fun k : {j : ι // j ∈ S} ↦ L k.val + 1)
      (Finset.mem_univ i)]
    exact Finset.prod_coe_sort S (fun j ↦ L j + 1)
  have hprod_Sc :
      ∏ j : {j : ι // j ∉ S}, (L j.val + 1) = ∏ j ∈ Sᶜ, (L j + 1) := by
    have heq :
        ∏ j : {j : ι // j ∉ S}, (L j.val + 1) = ∏ j : {j : ι // j ∈ Sᶜ}, (L j.val + 1) :=
      Fintype.prod_equiv (Equiv.subtypeEquivRight fun j ↦ (Finset.mem_compl).symm) _ _ fun _ ↦ rfl
    rw [heq]
    exact Finset.prod_coe_sort Sᶜ (fun j ↦ L j + 1)
  have hprod_all :
      (∏ j ∈ Sᶜ, (L j + 1)) * (∏ j ∈ S, (L j + 1)) = ∏ j : ι, (L j + 1) :=
    Finset.prod_compl_mul_prod S (fun j ↦ L j + 1)
  calc
    (L i.val + 1) *
        ((∏ j : {j : ι // j ∉ S}, (L j.val + 1)) *
          (∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1)))
        ≤ (L i.val + 1) *
            ((∏ j : {j : ι // j ∉ S}, (L j.val + 1)) *
              (2 ^ #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) *
                ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (L k.val + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep1)
    _ = 2 ^ #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) *
          ((∏ j : {j : ι // j ∉ S}, (L j.val + 1)) *
            ((L i.val + 1) *
              ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (L k.val + 1))) := by ring
    _ = 2 ^ #((Finset.univ : Finset {j : ι // j ∈ S}).erase i) * ∏ j : ι, (L j + 1) := by
          rw [hprod_S, hprod_Sc, hprod_all]
    _ ≤ 2 ^ #S * ∏ j : ι, (L j + 1) := Nat.mul_le_mul_right _ hpow

/-- Fiberwise slicing down-set Brunn–Minkowski inequality inside a nonnegative integer box
`∏ j, [0, L j]`: for any nonempty coordinate subset `S ⊆ ι`, the doubling of a down-set `B`
satisfies `2 ^ #S * #B ≤ #(B + B) + 2 ^ (2 * #S) * (∏ j, (L j + 1)) * ∑ i ∈ S, (L i + 1)⁻¹`. -/
theorem two_pow_mul_card_le_card_add_self_add_box_slice_error {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Finset (ι → ℤ)} {L : ι → ℕ} (hB : Finset.IsDownSet B)
    (hBox : ∀ x ∈ B, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) {S : Finset ι} (hS : S.Nonempty) :
    (2 : ℝ) ^ #S * (#B : ℝ) ≤
      (#(B + B) : ℝ) +
        (2 : ℝ) ^ (2 * #S) * (∏ j : ι, ((L j : ℝ) + 1)) * ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ := by
  have : Nonempty {j : ι // j ∈ S} := hS.to_subtype
  let Y := B.image (piOut S)
  have hslice_bm :
      ∀ y ∈ Y,
        2 ^ #S * #(slice S B y) ≤
          #(slice S B y + slice S B y) +
            2 ^ #S * ∑ i : {j : ι // j ∈ S},
              #((slice S B y + slice S B y).filter fun z ↦ z i = 0) := by
    intro y _
    have h := two_pow_mul_card_le_card_add_self_of_isDownSet (isDownSet_slice hB y)
    simpa [Fintype.card_coe] using h
  have hnat_sum :
      2 ^ #S * #B ≤
        #(B + B) +
          2 ^ #S * ∑ i : {j : ι // j ∈ S},
            ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0) := by
    calc
      2 ^ #S * #B
          = 2 ^ #S * ∑ y ∈ Y, #(slice S B y) := by rw [sum_card_slice S B]
      _ = ∑ y ∈ Y, (2 ^ #S * #(slice S B y)) := Finset.mul_sum _ _ _
      _ ≤ ∑ y ∈ Y,
            (#(slice S B y + slice S B y) +
              2 ^ #S * ∑ i : {j : ι // j ∈ S},
                #((slice S B y + slice S B y).filter fun z ↦ z i = 0)) :=
            Finset.sum_le_sum hslice_bm
      _ = (∑ y ∈ Y, #(slice S B y + slice S B y)) +
            2 ^ #S * ∑ y ∈ Y, ∑ i : {j : ι // j ∈ S},
              #((slice S B y + slice S B y).filter fun z ↦ z i = 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ y ∈ Y, #(slice S B y + slice S B y)) +
            2 ^ #S * ∑ i : {j : ι // j ∈ S},
              ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0) := by
            rw [Finset.sum_comm]
      _ ≤ #(B + B) +
            2 ^ #S * ∑ i : {j : ι // j ∈ S},
              ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0) :=
            Nat.add_le_add_right (sum_card_slice_add_self_le S B) _
  have hreal_sum :
      (2 : ℝ) ^ #S * (#B : ℝ) ≤
        (#(B + B) : ℝ) +
          (2 : ℝ) ^ #S * ∑ i : {j : ι // j ∈ S},
            (∑ y ∈ Y, (#((slice S B y + slice S B y).filter fun z ↦ z i = 0) : ℝ)) := by
    exact_mod_cast hnat_sum
  have hterm :
      ∀ i : {j : ι // j ∈ S},
        (∑ y ∈ Y, (#((slice S B y + slice S B y).filter fun z ↦ z i = 0) : ℝ)) ≤
          (2 : ℝ) ^ #S * (∏ j : ι, ((L j : ℝ) + 1)) * ((L i.val : ℝ) + 1)⁻¹ := by
    intro i
    have hnat_i :
        (L i.val + 1) * ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0) ≤
          2 ^ #S * ∏ j : ι, (L j + 1) := by
      have h1 :
          ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0) ≤
            #Y * ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1) := by
        calc
          ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0)
              ≤ ∑ _y ∈ Y,
                  ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1) :=
                Finset.sum_le_sum fun y _ ↦ card_slice_add_self_filter_zero_le hBox y i
          _ = #Y * ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1) := by
                rw [Finset.sum_const, smul_eq_mul]
      calc
        (L i.val + 1) * ∑ y ∈ Y, #((slice S B y + slice S B y).filter fun z ↦ z i = 0)
            ≤ (L i.val + 1) *
                (#Y * ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1)) :=
              Nat.mul_le_mul_left _ h1
        _ ≤ (L i.val + 1) *
              ((∏ j : {j : ι // j ∉ S}, (L j.val + 1)) *
                ∏ k ∈ (Finset.univ : Finset {j : ι // j ∈ S}).erase i, (2 * L k.val + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_image_piOut_le hBox))
        _ ≤ 2 ^ #S * ∏ j : ι, (L j + 1) := prod_box_slice_bound L S i
    have hreal_i :
        ((L i.val : ℝ) + 1) *
            (∑ y ∈ Y, (#((slice S B y + slice S B y).filter fun z ↦ z i = 0) : ℝ)) ≤
          (2 : ℝ) ^ #S * ∏ j : ι, ((L j : ℝ) + 1) := by
      exact_mod_cast hnat_i
    have hpos : (0 : ℝ) < (L i.val : ℝ) + 1 := by positivity
    have hdiv := (le_div_iff₀' hpos).mpr hreal_i
    simpa [div_eq_mul_inv] using hdiv
  have hsum_err :
      (2 : ℝ) ^ #S * ∑ i : {j : ι // j ∈ S},
          (∑ y ∈ Y, (#((slice S B y + slice S B y).filter fun z ↦ z i = 0) : ℝ)) ≤
        (2 : ℝ) ^ (2 * #S) * (∏ j : ι, ((L j : ℝ) + 1)) * ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ := by
    have hpow2 : (2 : ℝ) ^ #S * (2 : ℝ) ^ #S = (2 : ℝ) ^ (2 * #S) := by
      rw [← pow_add, two_mul]
    calc
      (2 : ℝ) ^ #S * ∑ i : {j : ι // j ∈ S},
            (∑ y ∈ Y, (#((slice S B y + slice S B y).filter fun z ↦ z i = 0) : ℝ))
          ≤ (2 : ℝ) ^ #S * ∑ i : {j : ι // j ∈ S},
              ((2 : ℝ) ^ #S * (∏ j : ι, ((L j : ℝ) + 1)) * ((L i.val : ℝ) + 1)⁻¹) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = (2 : ℝ) ^ #S *
            (((2 : ℝ) ^ #S * (∏ j : ι, ((L j : ℝ) + 1))) *
              ∑ i : {j : ι // j ∈ S}, ((L i.val : ℝ) + 1)⁻¹) := by
            rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (2 * #S) * (∏ j : ι, ((L j : ℝ) + 1)) *
            ∑ i : {j : ι // j ∈ S}, ((L i.val : ℝ) + 1)⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, hpow2]
      _ = (2 : ℝ) ^ (2 * #S) * (∏ j : ι, ((L j : ℝ) + 1)) * ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ := by
            rw [Finset.sum_coe_sort S (fun i ↦ ((L i : ℝ) + 1)⁻¹)]
  linarith

/-! ### Non-vacuity and concrete witnesses -/

/-- Concrete witness in `Fin 2 → ℤ` showing that the down-set Brunn–Minkowski inequality and its
box-slicing form apply to the nontrivial `3 × 2` down-set `{0, 1, 2} × {0, 1}`. -/
theorem downSetBrunnMinkowski_fin2_witness :
    let B : Finset (Fin 2 → ℤ) :=
      Fintype.piFinset ![Finset.Icc (0 : ℤ) 2, Finset.Icc (0 : ℤ) 1]
    let L : Fin 2 → ℕ := ![2, 1]
    Finset.IsDownSet B ∧
      #B = 6 ∧
      (∀ x ∈ B, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) ∧
      2 ^ Fintype.card (Fin 2) * #B ≤
        #(B + B) +
          2 ^ Fintype.card (Fin 2) * ∑ i : Fin 2, #((B + B).filter fun x ↦ x i = 0) ∧
      (2 : ℝ) ^ #(Finset.univ : Finset (Fin 2)) * (#B : ℝ) ≤
        (#(B + B) : ℝ) +
          (2 : ℝ) ^ (2 * #(Finset.univ : Finset (Fin 2))) *
            (∏ j : Fin 2, ((L j : ℝ) + 1)) *
            ∑ i ∈ (Finset.univ : Finset (Fin 2)), ((L i : ℝ) + 1)⁻¹ := by
  intro B L
  have hB_box : ∀ x ∈ B, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ) := by
    intro x hx j
    have hj := Fintype.mem_piFinset.mp hx j
    fin_cases j <;> simpa [L] using Finset.mem_Icc.mp hj
  have hB_down : Finset.IsDownSet B := by
    rw [Finset.isDownSet_iff]
    intro i
    rw [Finset.isCoordDownSet_iff]
    intro x hx
    have hxi := hB_box x hx i
    refine ⟨(x i).toNat, (Int.toNat_of_nonneg hxi.1).symm, fun m hm ↦ ?_⟩
    refine Fintype.mem_piFinset.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hm_le : (m : ℤ) ≤ (L j : ℤ) := by omega
      fin_cases j <;> exact Finset.mem_Icc.mpr ⟨Nat.cast_nonneg m, hm_le⟩
    · rw [Function.update_of_ne hji]
      exact Fintype.mem_piFinset.mp hx j
  have hcard : #B = 6 := by
    dsimp [B]
    rw [Fintype.card_piFinset]
    simp [Fin.prod_univ_two]
  refine ⟨hB_down, hcard, hB_box, ?_, ?_⟩
  · exact two_pow_mul_card_le_card_add_self_of_isDownSet hB_down
  · exact two_pow_mul_card_le_card_add_self_add_box_slice_error hB_down hB_box
      Finset.univ_nonempty

/-- Concrete witness in `Fin 2 → ℤ` verifying box preservation under full coordinate compression
for a nontrivial shifted finite subset of `{0, 1, 2, 3} × {0, 1, 2}`. -/
theorem fullCoordCompress_mem_box_fin2_witness :
    let A : Finset (Fin 2 → ℤ) := {![1, 2], ![3, 2], ![3, 0], ![2, 1]}
    let L : Fin 2 → ℕ := ![3, 2]
    #A = 4 ∧
      (∀ x ∈ A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) ∧
      (∀ x ∈ Finset.fullCoordCompress 2 A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ)) := by
  intro A L
  have hA_box : ∀ x ∈ A, ∀ j, 0 ≤ x j ∧ x j ≤ (L j : ℤ) := by
    intro x hx j
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [L]
  have hcard : #A = 4 := by decide
  exact ⟨hcard, hA_box, fullCoordCompress_mem_box hA_box⟩

end

end PaperLib.Combinatorics.Additive
