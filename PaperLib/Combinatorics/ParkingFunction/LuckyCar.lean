module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.ParkingFunction.SequentialOutcome
public import PaperLib.Combinatorics.ParkingFunction.UnitInterval
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Classical Lucky Cars and the Gessel–Seo Generating Function

This module develops the theory of classically lucky cars under sequential linear probing
(`Combinatorics.classicalOutcome`) on arbitrary rectangular preference tuples `x : Fin m → Fin n`
and proves the Gessel–Seo lucky-car generating function for classical parking functions via
Pollak's circular parking bijection on `ZMod (n + 1)`.

## Main declarations

* `Combinatorics.IsClassicalLuckyCar`, `Combinatorics.isClassicalLuckyCar_def`,
  `Combinatorics.instDecidableIsClassicalLuckyCar`,
  `Combinatorics.isClassicalLuckyCar_iff_notMem`, `Combinatorics.isClassicalLuckyCar_zero`,
  `Combinatorics.classicalOutcome_eq_some_parkingOutcome`,
  `Combinatorics.isClassicalLuckyCar_iff_isLuckyCar`:
  classically lucky cars on rectangular tuples and equivalence with `Combinatorics.IsLuckyCar` on
  square parking functions.
* `Combinatorics.classicalLuckyCars`, `Combinatorics.classicalLuckyCars_def`,
  `Combinatorics.mem_classicalLuckyCars`, `Combinatorics.classicalLuckyCount`,
  `Combinatorics.classicalLuckyCount_def`, `Combinatorics.one_le_classicalLuckyCount`,
  `Combinatorics.classicalOccupiedPrefix_eq_image_of_forall_lt_lucky`,
  `Combinatorics.injOn_classicalLuckyCars`, `Combinatorics.classicalLuckyCount_le_card_image`,
  `Combinatorics.classicalLuckyCount_eq_iff_injective`, `Combinatorics.classicalLuckyCount_perm`:
  lucky-car finsets, counts, and permutation characterization.
* `Combinatorics.gesselSeo_lucky_generating_function`,
  `Combinatorics.sum_pow_classicalLuckyCount`,
  `Combinatorics.gesselSeo_lucky_generating_function_one`,
  `Combinatorics.gesselSeo_lucky_generating_function_two`,
  `Combinatorics.not_gesselSeo_lucky_generating_function_zero`:
  Gessel–Seo generating function via circular linear probing on `ZMod (n + 1)`, polynomial
  evaluation, small-`n` specializations, and sharpness at `n = 0`.

## References

* Pamela E. Harris, Jan Kretschmann, J. Carlos Martínez Mori, *Lucky Cars and the Quicksort
  Algorithm*, arXiv:2306.13065 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

private lemma classicalOccupiedPrefix_zero {m n : ℕ} (x : Fin m → Fin n) :
    classicalOccupiedPrefix x 0 = ∅ := by
  rfl

private lemma classicalOccupiedPrefix_succ_of_lt {m n : ℕ} (x : Fin m → Fin n) {t : ℕ}
    (ht : t < m) :
    classicalOccupiedPrefix x (t + 1) =
      classicalOccupiedPrefix x t ∪ (classicalOutcome x ⟨t, ht⟩).elim ∅ singleton := by
  rw [classicalOutcome_eq_firstAvailableSpot, classicalOccupiedBefore_def]
  change (if ht' : t < m then
      classicalOccupiedPrefix x t ∪
        (firstAvailableSpot (classicalOccupiedPrefix x t) (x ⟨t, ht'⟩)).elim ∅ singleton
    else classicalOccupiedPrefix x t) = _
  rw [dite_eq_left_of_eq_true (eq_true ht)]

/-! ### Classical lucky cars and bridge to square parking outcomes -/

section ClassicalLuckyCars

/-- Car `i : Fin m` is *classically lucky* for a preference tuple `x : Fin m → Fin n` if it
parks directly at its preferred spot `x i` under sequential linear probing
(`Combinatorics.classicalOutcome`). -/
def IsClassicalLuckyCar {m n : ℕ} (x : Fin m → Fin n) (i : Fin m) : Prop :=
  classicalOutcome x i = some (x i)

/-- Definitional unfolding of `Combinatorics.IsClassicalLuckyCar`. -/
theorem isClassicalLuckyCar_def {m n : ℕ} (x : Fin m → Fin n) (i : Fin m) :
    IsClassicalLuckyCar x i ↔ classicalOutcome x i = some (x i) :=
  Iff.rfl

/-- Decidability instance for `Combinatorics.IsClassicalLuckyCar`. -/
instance instDecidableIsClassicalLuckyCar {m n : ℕ} (x : Fin m → Fin n) (i : Fin m) :
    Decidable (IsClassicalLuckyCar x i) :=
  inferInstanceAs (Decidable (classicalOutcome x i = some (x i)))

/-- Car `i` is classically lucky for `x` if and only if its preferred spot `x i` is unoccupied
before car `i` arrives. -/
@[simp, grind =]
theorem isClassicalLuckyCar_iff_notMem {m n : ℕ} (x : Fin m → Fin n) (i : Fin m) :
    IsClassicalLuckyCar x i ↔ x i ∉ classicalOccupiedBefore x i := by
  rw [isClassicalLuckyCar_def, classicalOutcome_eq_some_iff]
  exact ⟨fun h ↦ h.2.1, fun hnot ↦ ⟨le_rfl, hnot, fun t hle hlt ↦ absurd hle (not_le_of_gt hlt)⟩⟩

/-- When `0 < m`, car `0` always parks at its preferred spot and is classically lucky. -/
theorem isClassicalLuckyCar_zero {m n : ℕ} (x : Fin m → Fin n) (hm : 0 < m) :
    IsClassicalLuckyCar x ⟨0, hm⟩ :=
  (isClassicalLuckyCar_iff_notMem x ⟨0, hm⟩).mpr (by simp)

/-- On a square parking function `x : Fin n → Fin n`, `classicalOutcome x i` agrees with
`some (parkingOutcome hx i)`. -/
theorem classicalOutcome_eq_some_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    classicalOutcome x i = some (parkingOutcome hx i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [classicalOutcome_eq_some_iff]
    have hleast := isLeast_parkingOutcome hx i
    refine ⟨hleast.1.1, fun hmem ↦ ?_, fun s hxs hslt ↦ ?_⟩
    · obtain ⟨k, hki, hkp⟩ := mem_classicalOccupiedBefore.mp hmem
      have hk_lt : k < i := Fin.lt_def.mpr hki
      rw [ih k hk_lt, Option.some.injEq] at hkp
      exact hleast.1.2 k hk_lt hkp
    · let k : Fin n := (parkingOutcome hx).symm s
      have hk_lt : k < i := parkingOutcome_symm_lt_of_lt hx hxs hslt
      refine mem_classicalOccupiedBefore.mpr ⟨k, Fin.lt_def.mp hk_lt, ?_⟩
      rw [ih k hk_lt, (parkingOutcome hx).apply_symm_apply s]

/-- On a square parking function `x : Fin n → Fin n`, `Combinatorics.IsClassicalLuckyCar x i`
coincides with `Combinatorics.IsLuckyCar hx i`. -/
theorem isClassicalLuckyCar_iff_isLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsClassicalLuckyCar x i ↔ IsLuckyCar hx i := by
  rw [isClassicalLuckyCar_def, classicalOutcome_eq_some_parkingOutcome hx i, Option.some.injEq,
    isLuckyCar_iff_parkingOutcome_eq]

/-- The finset of classically lucky cars for a preference tuple `x : Fin m → Fin n`. -/
def classicalLuckyCars {m n : ℕ} (x : Fin m → Fin n) : Finset (Fin m) :=
  Finset.univ.filter (IsClassicalLuckyCar x)

/-- Definitional unfolding of `Combinatorics.classicalLuckyCars`. -/
theorem classicalLuckyCars_def {m n : ℕ} (x : Fin m → Fin n) :
    classicalLuckyCars x = Finset.univ.filter (IsClassicalLuckyCar x) := by
  rfl

/-- Membership characterization for `Combinatorics.classicalLuckyCars`. -/
@[simp, grind =]
theorem mem_classicalLuckyCars {m n : ℕ} {x : Fin m → Fin n} {i : Fin m} :
    i ∈ classicalLuckyCars x ↔ IsClassicalLuckyCar x i := by
  simp [classicalLuckyCars_def]

/-- The number of classically lucky cars in a preference tuple `x : Fin m → Fin n`. -/
def classicalLuckyCount {m n : ℕ} (x : Fin m → Fin n) : ℕ :=
  (classicalLuckyCars x).card

/-- Definitional unfolding of `Combinatorics.classicalLuckyCount`. -/
theorem classicalLuckyCount_def {m n : ℕ} (x : Fin m → Fin n) :
    classicalLuckyCount x = (classicalLuckyCars x).card := by
  rfl

/-- Every preference tuple with `0 < m` has at least one classically lucky car. -/
theorem one_le_classicalLuckyCount {m n : ℕ} (x : Fin m → Fin n) (hm : 0 < m) :
    1 ≤ classicalLuckyCount x := by
  rw [classicalLuckyCount_def]
  exact Finset.card_pos.mpr ⟨⟨0, hm⟩, mem_classicalLuckyCars.mpr (isClassicalLuckyCar_zero x hm)⟩

/-- If every car `< k` (`k ≤ m`) is classically lucky for `x`, then the occupied spots after `k`
cars are precisely the preferred spots of cars `< k`. -/
theorem classicalOccupiedPrefix_eq_image_of_forall_lt_lucky {m n : ℕ} (x : Fin m → Fin n)
    {k : ℕ} (hk : k ≤ m) (hl : ∀ i : Fin m, i.val < k → IsClassicalLuckyCar x i) :
    classicalOccupiedPrefix x k = (Finset.univ.filter fun i : Fin m ↦ i.val < k).image x := by
  induction k with
  | zero =>
    simp [classicalOccupiedPrefix_zero]
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    have ih' := ih (le_of_lt hkm) fun i hi ↦ hl i (Nat.lt_succ_of_lt hi)
    have hstep := classicalOccupiedPrefix_succ_of_lt x hkm
    have hk_lucky : classicalOutcome x ⟨k, hkm⟩ = some (x ⟨k, hkm⟩) :=
      (isClassicalLuckyCar_def x ⟨k, hkm⟩).mp (hl ⟨k, hkm⟩ (Nat.lt_succ_self k))
    have hfilt :
        (Finset.univ.filter fun i : Fin m ↦ i.val < k + 1) =
          insert ⟨k, hkm⟩ (Finset.univ.filter fun i : Fin m ↦ i.val < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt hlt
    rw [hstep, hk_lucky, Option.elim_some, ih', hfilt, Finset.image_insert, Finset.union_singleton]

/-- Distinct classically lucky cars must prefer distinct spots. -/
theorem injOn_classicalLuckyCars {m n : ℕ} (x : Fin m → Fin n) :
    Set.InjOn x (classicalLuckyCars x : Set (Fin m)) := by
  intro i hi j hj heq
  have hi' : classicalOutcome x i = some (x i) :=
    (isClassicalLuckyCar_def x i).mp (mem_classicalLuckyCars.mp hi)
  have hj' : classicalOutcome x j = some (x j) :=
    (isClassicalLuckyCar_def x j).mp (mem_classicalLuckyCars.mp hj)
  exact classicalOutcome_injective_of_eq_some hi' (heq ▸ hj')

/-- The number of classically lucky cars is at most the number of distinct preferred spots. -/
theorem classicalLuckyCount_le_card_image {m n : ℕ} (x : Fin m → Fin n) :
    classicalLuckyCount x ≤ (Finset.univ.image x).card := by
  rw [classicalLuckyCount_def]
  exact Finset.card_le_card_of_injOn x
    (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)) (injOn_classicalLuckyCars x)

/-- All `m` cars are classically lucky if and only if `x : Fin m → Fin n` is injective. -/
theorem classicalLuckyCount_eq_iff_injective {m n : ℕ} (x : Fin m → Fin n) :
    classicalLuckyCount x = m ↔ Function.Injective x := by
  constructor
  · intro hcount
    have huniv : classicalLuckyCars x = Finset.univ :=
      Finset.eq_univ_of_card (classicalLuckyCars x)
        (by simpa [classicalLuckyCount_def, Fintype.card_fin] using hcount)
    intro i j heq
    exact injOn_classicalLuckyCars x (huniv ▸ Finset.mem_univ i)
      (huniv ▸ Finset.mem_univ j) heq
  · intro hinj
    have hall : ∀ i : Fin m, IsClassicalLuckyCar x i := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have hocc :=
          classicalOccupiedPrefix_eq_image_of_forall_lt_lucky x i.isLt.le fun j hj ↦ ih j hj
        rw [isClassicalLuckyCar_iff_notMem, classicalOccupiedBefore_def, hocc, Finset.mem_image]
        rintro ⟨j, hj, heq⟩
        exact Nat.ne_of_lt (Finset.mem_filter.mp hj).2 (congrArg Fin.val (hinj heq))
    have huniv : classicalLuckyCars x = Finset.univ := by
      ext i
      simp only [mem_classicalLuckyCars, Finset.mem_univ, iff_true]
      exact hall i
    rw [classicalLuckyCount_def, huniv, Finset.card_univ, Fintype.card_fin]

/-- Every permutation `σ : Equiv.Perm (Fin n)` has `n` classically lucky cars. -/
theorem classicalLuckyCount_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    classicalLuckyCount σ = n :=
  (classicalLuckyCount_eq_iff_injective (σ : Fin n → Fin n)).mpr σ.injective

end ClassicalLuckyCars

/-! ### Gessel–Seo generating function via Pollak circular parking -/

section GesselSeo

private def toZMod {n : ℕ} (s : Fin n) : ZMod (n + 1) :=
  (s.val : ZMod (n + 1))

private theorem toZMod_injective {n : ℕ} : Function.Injective (@toZMod n) := by
  intro s₁ s₂ h
  have hv := congrArg ZMod.val h
  rw [toZMod, toZMod, ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt s₁.isLt),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt s₂.isLt)] at hv
  exact Fin.ext hv

private theorem toZMod_ne_natCast {n : ℕ} (s : Fin n) :
    toZMod s ≠ (n : ZMod (n + 1)) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [toZMod, ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt s.isLt),
    ZMod.val_natCast_of_lt (Nat.lt_succ_self n)] at hv
  exact Nat.ne_of_lt s.isLt hv

private theorem val_lt_of_ne_natCast {n : ℕ} {x : ZMod (n + 1)} (hx : x ≠ (n : ZMod (n + 1))) :
    x.val < n := by
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (ZMod.val_lt x)) with h | heq
  · exact h
  · exact absurd (by rw [← ZMod.natCast_zmod_val x, heq]) hx

private def circParkSpot {n : ℕ} (occ : Finset (ZMod (n + 1))) (pref : ZMod (n + 1)) :
    ZMod (n + 1) :=
  match (List.finRange (n + 1)).find? fun d : Fin (n + 1) ↦
      decide (pref + (d.val : ZMod (n + 1)) ∉ occ) with
  | some d => pref + (d.val : ZMod (n + 1))
  | none => pref

private theorem circParkSpot_add {n : ℕ} (occ : Finset (ZMod (n + 1))) (pref c : ZMod (n + 1)) :
    circParkSpot (occ.image (· + c)) (pref + c) = circParkSpot occ pref + c := by
  have hpred :
      (fun d : Fin (n + 1) ↦ decide ((pref + c) + (d.val : ZMod (n + 1)) ∉ occ.image (· + c))) =
        (fun d : Fin (n + 1) ↦ decide (pref + (d.val : ZMod (n + 1)) ∉ occ)) := by
    funext d
    have heq : (pref + c) + (d.val : ZMod (n + 1)) = (pref + (d.val : ZMod (n + 1))) + c := by ring
    simp only [heq, Finset.mem_image, decide_eq_decide]
    exact ⟨fun hnot hm ↦ hnot ⟨_, hm, rfl⟩,
      fun hnot ⟨_, hx, hxc⟩ ↦ hnot ((add_left_injective c hxc) ▸ hx)⟩
  simp only [circParkSpot, hpred]
  cases (List.finRange (n + 1)).find?
      fun d : Fin (n + 1) ↦ decide (pref + (d.val : ZMod (n + 1)) ∉ occ) with
  | none => rfl
  | some d => dsimp only; ring

private theorem exists_notMem_of_card_lt {n : ℕ} {occ : Finset (ZMod (n + 1))}
    (hocc : occ.card < n + 1) :
    ∃ s : ZMod (n + 1), s ∉ occ := by
  have hne : occ ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, ZMod.card] at hocc
    exact Nat.lt_irrefl _ hocc
  by_contra h
  simp only [not_exists, not_not] at h
  exact hne (Finset.eq_univ_iff_forall.mpr h)

private theorem circParkSpot_notMem {n : ℕ} {occ : Finset (ZMod (n + 1))}
    (hocc : occ.card < n + 1) (pref : ZMod (n + 1)) :
    circParkSpot occ pref ∉ occ := by
  obtain ⟨s, hs⟩ := exists_notMem_of_card_lt hocc
  let d₀ : Fin (n + 1) := ⟨(s - pref).val, ZMod.val_lt (s - pref)⟩
  have hd₀ : pref + (d₀.val : ZMod (n + 1)) ∉ occ := by
    have hval : ((s - pref).val : ZMod (n + 1)) = s - pref := ZMod.natCast_zmod_val (s - pref)
    change pref + ((s - pref).val : ZMod (n + 1)) ∉ occ
    rw [hval, add_sub_cancel]
    exact hs
  have hsome :
      ((List.finRange (n + 1)).find?
        fun d : Fin (n + 1) ↦ decide (pref + (d.val : ZMod (n + 1)) ∉ occ)).isSome :=
    List.find?_isSome.mpr ⟨d₀, List.mem_finRange d₀, decide_eq_true hd₀⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨d, hd⟩
  have hmem := List.find?_some hd
  simp only [decide_eq_true_eq] at hmem
  rw [circParkSpot, hd]
  exact hmem

private theorem circParkSpot_eq_self_iff {n : ℕ} {occ : Finset (ZMod (n + 1))}
    (hocc : occ.card < n + 1) (pref : ZMod (n + 1)) :
    circParkSpot occ pref = pref ↔ pref ∉ occ := by
  refine ⟨fun h ↦ h ▸ circParkSpot_notMem hocc pref, fun hnot ↦ ?_⟩
  have hfind :
      ((List.finRange (n + 1)).find?
        fun d : Fin (n + 1) ↦ decide (pref + (d.val : ZMod (n + 1)) ∉ occ)) = some 0 := by
    rw [List.find?_eq_some_iff_getElem]
    exact ⟨by simpa using hnot, 0, by simp, by simp, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  rw [circParkSpot, hfind]
  simp

private theorem circParkSpot_image_toZMod_of_some {n : ℕ} {occ : Finset (Fin n)} {p s : Fin n}
    (hs : firstAvailableSpot occ p = some s) :
    circParkSpot (occ.image toZMod) (toZMod p) = toZMod s := by
  obtain ⟨hps, hsnot, hprev⟩ := firstAvailableSpot_eq_some_iff.mp hs
  have hp_lt := p.isLt
  have hs_lt := s.isLt
  have hps_nat : p.val ≤ s.val := hps
  let d₀ : Fin (n + 1) := ⟨s.val - p.val, by omega⟩
  have hadd : p.val + (s.val - p.val) = s.val := by omega
  have hd₀_sum : toZMod p + (d₀.val : ZMod (n + 1)) = toZMod s := by
    rw [toZMod, toZMod]
    dsimp only [d₀]
    rw [← Nat.cast_add, hadd]
  have hfind :
      ((List.finRange (n + 1)).find?
        fun d : Fin (n + 1) ↦ decide (toZMod p + (d.val : ZMod (n + 1)) ∉ occ.image toZMod)) =
        some d₀ := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, d₀.val, by simp [d₀.isLt], by simp [d₀], fun j hj ↦ ?_⟩
    · simp only [decide_eq_true_eq, hd₀_sum, Finset.mem_image]
      rintro ⟨x, hx, heq⟩
      exact hsnot (toZMod_injective heq ▸ hx)
    · rw [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
        Finset.mem_image]
      have hjlt : p.val + j < s.val := by
        have : j < d₀.val := hj
        dsimp only [d₀] at this
        omega
      let t : Fin n := ⟨p.val + j, hjlt.trans hs_lt⟩
      refine ⟨t, hprev t (Fin.le_def.mpr (Nat.le_add_right _ _)) (Fin.lt_def.mpr hjlt), ?_⟩
      simp only [toZMod, Fin.val_cast]
      dsimp only [t]
      push_cast
      rfl
  rw [circParkSpot, hfind]
  exact hd₀_sum

private theorem circParkSpot_image_toZMod_of_none {n : ℕ} {occ : Finset (Fin n)} {p : Fin n}
    (hn : firstAvailableSpot occ p = none) :
    circParkSpot (occ.image toZMod) (toZMod p) = (n : ZMod (n + 1)) := by
  have hall := firstAvailableSpot_eq_none_iff.mp hn
  have hp_lt := p.isLt
  let d₀ : Fin (n + 1) := ⟨n - p.val, by omega⟩
  have hadd : p.val + (n - p.val) = n := by omega
  have hd₀_sum : toZMod p + (d₀.val : ZMod (n + 1)) = (n : ZMod (n + 1)) := by
    rw [toZMod]
    dsimp only [d₀]
    rw [← Nat.cast_add, hadd]
  have hfind :
      ((List.finRange (n + 1)).find?
        fun d : Fin (n + 1) ↦ decide (toZMod p + (d.val : ZMod (n + 1)) ∉ occ.image toZMod)) =
        some d₀ := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, d₀.val, by simp [d₀.isLt], by simp [d₀], fun j hj ↦ ?_⟩
    · simp only [decide_eq_true_eq, hd₀_sum, Finset.mem_image]
      rintro ⟨x, _, heq⟩
      exact toZMod_ne_natCast x heq
    · rw [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
        Finset.mem_image]
      have hjlt : p.val + j < n := by
        have : j < d₀.val := hj
        dsimp only [d₀] at this
        omega
      let t : Fin n := ⟨p.val + j, hjlt⟩
      refine ⟨t, hall t (Fin.le_def.mpr (Nat.le_add_right _ _)), ?_⟩
      simp only [toZMod, Fin.val_cast]
      dsimp only [t]
      push_cast
      rfl
  rw [circParkSpot, hfind]
  exact hd₀_sum

private def circOcc {n : ℕ} : ∀ {k : ℕ}, (Fin k → ZMod (n + 1)) → Finset (ZMod (n + 1))
  | 0, _ => ∅
  | _ + 1, γ =>
    let occ := circOcc (Fin.init γ)
    insert (circParkSpot occ (γ (Fin.last _))) occ

private def circLucky {n : ℕ} : ∀ {k : ℕ}, (Fin k → ZMod (n + 1)) → ℕ
  | 0, _ => 0
  | _ + 1, γ =>
    circLucky (Fin.init γ) + if γ (Fin.last _) ∉ circOcc (Fin.init γ) then 1 else 0

private theorem card_circOcc {n k : ℕ} (hk : k ≤ n) (γ : Fin k → ZMod (n + 1)) :
    (circOcc γ).card = k := by
  induction k with
  | zero => simp [circOcc]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk) (Fin.init γ)
    have hnot := circParkSpot_notMem (occ := circOcc (Fin.init γ)) (by omega) (γ (Fin.last k))
    rw [circOcc, Finset.card_insert_of_notMem hnot, ih']

private theorem circOcc_add {n k : ℕ} (γ : Fin k → ZMod (n + 1)) (c : ZMod (n + 1)) :
    circOcc (fun i ↦ γ i + c) = (circOcc γ).image (· + c) := by
  induction k with
  | zero => simp [circOcc]
  | succ k ih =>
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ γ i + c) = fun i : Fin k ↦ Fin.init γ i + c :=
      rfl
    conv_lhs => rw [circOcc, hinit, ih (Fin.init γ)]; dsimp only
    conv_rhs => rw [circOcc, Finset.image_insert]
    rw [circParkSpot_add]

private theorem circLucky_add {n k : ℕ} (γ : Fin k → ZMod (n + 1)) (c : ZMod (n + 1)) :
    circLucky (fun i ↦ γ i + c) = circLucky γ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ γ i + c) = fun i : Fin k ↦ Fin.init γ i + c :=
      rfl
    conv_lhs => rw [circLucky, hinit, ih (Fin.init γ), circOcc_add]
    conv_rhs => rw [circLucky]
    simp only [(add_left_injective c).mem_finset_image]

private theorem sum_pow_circLucky {n k : ℕ} (hk : k ≤ n) :
    (∑ γ : Fin k → ZMod (n + 1), (Polynomial.X : Polynomial ℕ) ^ circLucky γ) =
      ∏ j ∈ Finset.range k, (Polynomial.C j + Polynomial.C (n - j + 1) * Polynomial.X) := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp [circLucky]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let e : (Fin k → ZMod (n + 1)) × ZMod (n + 1) ≃ (Fin (k + 1) → ZMod (n + 1)) :=
      { toFun := fun ⟨γ, p⟩ ↦ Fin.snoc γ p
        invFun := fun γ ↦ (Fin.init γ, γ (Fin.last k))
        left_inv := fun ⟨γ, p⟩ ↦
          Prod.ext (funext fun i ↦ by simp [Fin.init]) (by simp)
        right_inv := fun γ ↦ funext (Fin.lastCases (Fin.snoc_last _ _) fun i ↦ by
          change Fin.snoc (Fin.init γ) (γ (Fin.last k)) i.castSucc = γ i.castSucc
          rw [Fin.snoc_castSucc]
          rfl) }
    rw [← Equiv.sum_comp e (fun γ ↦ (Polynomial.X : Polynomial ℕ) ^ circLucky γ),
      Fintype.sum_prod_type]
    have hstep :
        ∀ (γ₀ : Fin k → ZMod (n + 1)) (p : ZMod (n + 1)),
          circLucky (e (γ₀, p)) = circLucky γ₀ + if p ∉ circOcc γ₀ then 1 else 0 :=
      fun γ₀ p ↦ by
        change circLucky (Fin.snoc γ₀ p) = _
        rw [circLucky, Fin.init_snoc, Fin.snoc_last]
    have hinner :
        ∀ γ₀ : Fin k → ZMod (n + 1),
          (∑ p : ZMod (n + 1),
            (Polynomial.X : Polynomial ℕ) ^ (if p ∉ circOcc γ₀ then 1 else 0)) =
            Polynomial.C k + Polynomial.C (n - k + 1) * Polynomial.X := fun γ₀ ↦ by
      have hite :
          (∑ p : ZMod (n + 1),
            (Polynomial.X : Polynomial ℕ) ^ (if p ∉ circOcc γ₀ then 1 else 0)) =
            ∑ p : ZMod (n + 1), if p ∉ circOcc γ₀ then (Polynomial.X : Polynomial ℕ) else 1 :=
        Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      have hc2 : (Finset.univ.filter fun p : ZMod (n + 1) ↦ ¬ p ∉ circOcc γ₀).card = k := by
        have hfeq :
            (Finset.univ.filter fun p : ZMod (n + 1) ↦ ¬ p ∉ circOcc γ₀) = circOcc γ₀ := by
          ext p; simp
        rw [hfeq, card_circOcc hk' γ₀]
      have hc1 :
          (Finset.univ.filter fun p : ZMod (n + 1) ↦ p ∉ circOcc γ₀).card = n - k + 1 := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod (n + 1)))) (p := fun p ↦ p ∉ circOcc γ₀)
        rw [Finset.card_univ, ZMod.card, hc2] at hpart
        omega
      have hC : ∀ m : ℕ, (m : Polynomial ℕ) = Polynomial.C m := fun m ↦
        (Polynomial.C_eq_natCast m).symm
      rw [hite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, hC, hC, add_comm]
    simp_rw [hstep, pow_add, ← Finset.mul_sum, hinner, ← Finset.sum_mul, ih hk',
      Finset.prod_range_succ]

private def takePrefix {n k : ℕ} (hk : k ≤ n) (β : Fin n → ZMod (n + 1)) :
    Fin k → ZMod (n + 1) :=
  fun j ↦ β ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

private theorem circOcc_takePrefix_mono {n : ℕ} (β : Fin n → ZMod (n + 1)) {j k : ℕ}
    {hj : j ≤ n} {hk : k ≤ n} (hjk : j ≤ k) :
    circOcc (takePrefix hj β) ⊆ circOcc (takePrefix hk β) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hinit : Fin.init (takePrefix hk β) = takePrefix hk' β := rfl
      rw [circOcc, hinit]
      exact (ih (hk := hk') (Nat.lt_succ_iff.mp hlt)).trans (Finset.subset_insert _ _)

private theorem circOcc_takePrefix_of_some {n : ℕ} (α : Fin n → Fin n) {k : ℕ} (hk : k ≤ n)
    (hsome : ∀ i : Fin n, i.val < k → (classicalOutcome α i).isSome) :
    circOcc (takePrefix hk (toZMod ∘ α)) = (classicalOccupiedPrefix α k).image toZMod ∧
      circLucky (takePrefix hk (toZMod ∘ α)) =
        (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ IsClassicalLuckyCar α i).card := by
  induction k with
  | zero => simp [circOcc, circLucky, classicalOccupiedPrefix_zero]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨ih_occ, ih_luc⟩ := ih hk' fun i hi ↦ hsome i (Nat.lt_succ_of_lt hi)
    have hinit : Fin.init (takePrefix hk (toZMod ∘ α)) = takePrefix hk' (toZMod ∘ α) := rfl
    have hlast : (takePrefix hk (toZMod ∘ α)) (Fin.last k) = toZMod (α ⟨k, hk⟩) := rfl
    rcases Option.isSome_iff_exists.mp (hsome ⟨k, hk⟩ (Nat.lt_succ_self k)) with ⟨s, hs⟩
    have hspot : firstAvailableSpot (classicalOccupiedPrefix α k) (α ⟨k, hk⟩) = some s := by
      rwa [classicalOutcome_eq_firstAvailableSpot, classicalOccupiedBefore_def] at hs
    have hstep : classicalOccupiedPrefix α (k + 1) =
        insert s (classicalOccupiedPrefix α k) := by
      rw [classicalOccupiedPrefix_succ_of_lt α hk, hs, Option.elim_some, Finset.union_singleton]
    refine ⟨?_, ?_⟩
    · rw [circOcc, hinit, hlast, ih_occ]
      dsimp only
      rw [circParkSpot_image_toZMod_of_some hspot, hstep, Finset.image_insert]
    · rw [circLucky, hinit, hlast, ih_occ, ih_luc]
      have hmem :
          toZMod (α ⟨k, hk⟩) ∉ (classicalOccupiedPrefix α k).image toZMod ↔
            IsClassicalLuckyCar α ⟨k, hk⟩ := by
        rw [isClassicalLuckyCar_iff_notMem, classicalOccupiedBefore_def, Finset.mem_image]
        exact ⟨fun hnot hm ↦ hnot ⟨_, hm, rfl⟩,
          fun hnot ⟨_, ht, heq⟩ ↦ hnot (toZMod_injective heq ▸ ht)⟩
      by_cases hl : IsClassicalLuckyCar α ⟨k, hk⟩
      · have hnot : toZMod (α ⟨k, hk⟩) ∉ (classicalOccupiedPrefix α k).image toZMod := hmem.mpr hl
        have hsplit :
            (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ IsClassicalLuckyCar α i) =
              insert ⟨k, hk⟩
                (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ IsClassicalLuckyCar α i) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hi, hil⟩ ↦ ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact Or.inr ⟨hlt, hil⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hlt, hil⟩)
            · exact ⟨Nat.lt_succ_self k, hl⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hil⟩
        rw [hsplit, Finset.card_insert_of_notMem (by simp)]
        simp [hnot]
      · have hin : toZMod (α ⟨k, hk⟩) ∈ (classicalOccupiedPrefix α k).image toZMod :=
          not_not.mp fun h ↦ hl (hmem.mp h)
        have hsplit :
            (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ IsClassicalLuckyCar α i) =
              Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ IsClassicalLuckyCar α i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hi, hil⟩ ↦ ?_, fun ⟨hlt, hil⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hil⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ⟨hlt, hil⟩
          · exact absurd ((Fin.ext heq : i = ⟨k, hk⟩) ▸ hil) hl
        rw [hsplit]
        simp [hin]

private theorem natCast_mem_circOcc_of_none {n : ℕ} (α : Fin n → Fin n) {k : ℕ} (hk : k ≤ n)
    (hnone : ∃ i : Fin n, i.val < k ∧ classicalOutcome α i = none) :
    (n : ZMod (n + 1)) ∈ circOcc (takePrefix hk (toZMod ∘ α)) := by
  induction k with
  | zero => obtain ⟨i, hi, _⟩ := hnone; exact absurd hi (Nat.not_lt_zero i.val)
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hinit : Fin.init (takePrefix hk (toZMod ∘ α)) = takePrefix hk' (toZMod ∘ α) := rfl
    have hlast : (takePrefix hk (toZMod ∘ α)) (Fin.last k) = toZMod (α ⟨k, hk⟩) := rfl
    by_cases hprev : ∃ i : Fin n, i.val < k ∧ classicalOutcome α i = none
    · rw [circOcc, hinit]
      exact Finset.mem_insert_of_mem (ih hk' hprev)
    · have hsome : ∀ i : Fin n, i.val < k → (classicalOutcome α i).isSome := fun i hi ↦ by
        by_contra hnot
        exact hprev ⟨i, hi, Option.not_isSome_iff_eq_none.mp hnot⟩
      have hk_none : classicalOutcome α ⟨k, hk⟩ = none := by
        obtain ⟨i, hi, hci⟩ := hnone
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact absurd ⟨i, hlt, hci⟩ hprev
        · exact (Fin.ext heq : i = ⟨k, hk⟩) ▸ hci
      have hspot : firstAvailableSpot (classicalOccupiedPrefix α k) (α ⟨k, hk⟩) = none := by
        rwa [classicalOutcome_eq_firstAvailableSpot, classicalOccupiedBefore_def] at hk_none
      rw [circOcc, hinit, hlast, (circOcc_takePrefix_of_some α hk' hsome).1]
      dsimp only
      rw [circParkSpot_image_toZMod_of_none hspot]
      exact Finset.mem_insert_self _ _

private theorem exists_notMem_circOcc {n : ℕ} (β : Fin n → ZMod (n + 1)) :
    ∃ s : ZMod (n + 1), s ∉ circOcc β :=
  exists_notMem_of_card_lt (by rw [card_circOcc le_rfl β]; exact Nat.lt_succ_self n)

private noncomputable def circEmpty {n : ℕ} (β : Fin n → ZMod (n + 1)) : ZMod (n + 1) :=
  Classical.choose (exists_notMem_circOcc β)

private theorem circEmpty_notMem {n : ℕ} (β : Fin n → ZMod (n + 1)) :
    circEmpty β ∉ circOcc β :=
  Classical.choose_spec (exists_notMem_circOcc β)

private theorem notMem_circOcc_iff {n : ℕ} (β : Fin n → ZMod (n + 1)) (s : ZMod (n + 1)) :
    s ∉ circOcc β ↔ s = circEmpty β := by
  constructor
  · intro hs
    have hdiff : (Finset.univ \ circOcc β).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, card_circOcc le_rfl β]
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
    have hs' := Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
    have hc' := Finset.mem_singleton.mp
      (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, circEmpty_notMem β⟩)
    exact hs'.trans hc'.symm
  · rintro rfl; exact circEmpty_notMem β

private theorem circEmpty_add {n : ℕ} (β : Fin n → ZMod (n + 1)) (c : ZMod (n + 1)) :
    circEmpty (fun i ↦ β i + c) = circEmpty β + c := by
  symm
  rw [← notMem_circOcc_iff, circOcc_add, Finset.mem_image]
  rintro ⟨_, hx, heq⟩
  exact circEmpty_notMem β (add_right_cancel heq ▸ hx)

private theorem circEmpty_toZMod_of_pf {n : ℕ} {α : Fin n → Fin n} (hx : IsParkingFunction α) :
    circEmpty (toZMod ∘ α) = (n : ZMod (n + 1)) ∧
      circLucky (toZMod ∘ α) = classicalLuckyCount α := by
  have hall := (forall_classicalOutcome_isSome_iff_isParkingFunction α).mpr hx
  have htake : takePrefix le_rfl (toZMod ∘ α) = toZMod ∘ α := rfl
  obtain ⟨hocc, hluc⟩ := circOcc_takePrefix_of_some α le_rfl fun i _ ↦ hall i
  rw [htake] at hocc hluc
  refine ⟨?_, ?_⟩
  · symm
    rw [← notMem_circOcc_iff, hocc, Finset.mem_image]
    rintro ⟨s, _, heq⟩; exact toZMod_ne_natCast s heq
  · rw [hluc, classicalLuckyCount_def, classicalLuckyCars_def]
    congr 1; ext i; simp

private theorem exists_pf_of_circEmpty_eq {n : ℕ} {β : Fin n → ZMod (n + 1)}
    (he : circEmpty β = (n : ZMod (n + 1))) :
    ∃ α : Fin n → Fin n, IsParkingFunction α ∧ β = toZMod ∘ α := by
  have hnot_n : (n : ZMod (n + 1)) ∉ circOcc β := he ▸ circEmpty_notMem β
  have htake_full : takePrefix le_rfl β = β := rfl
  have hne_n : ∀ i : Fin n, β i ≠ (n : ZMod (n + 1)) := fun i hi ↦ by
    have hsub1 : circOcc (takePrefix i.isLt.le β) ⊆ circOcc β := by
      rw [← htake_full]; exact circOcc_takePrefix_mono β i.isLt.le
    have hsub2 : circOcc (takePrefix (Nat.succ_le_of_lt i.isLt) β) ⊆ circOcc β := by
      rw [← htake_full]; exact circOcc_takePrefix_mono β (Nat.succ_le_of_lt i.isLt)
    by_cases hmem : (n : ZMod (n + 1)) ∈ circOcc (takePrefix i.isLt.le β)
    · exact hnot_n (hsub1 hmem)
    · have hcard : (circOcc (takePrefix i.isLt.le β)).card < n + 1 := by
        rw [card_circOcc i.isLt.le (takePrefix i.isLt.le β)]; omega
      have hself := (circParkSpot_eq_self_iff hcard (β i)).mpr (hi ▸ hmem)
      have hinit : Fin.init (takePrefix (Nat.succ_le_of_lt i.isLt) β) =
          takePrefix i.isLt.le β := rfl
      have hlast : (takePrefix (Nat.succ_le_of_lt i.isLt) β) (Fin.last i.val) = β i := rfl
      have hmem2 : (n : ZMod (n + 1)) ∈ circOcc (takePrefix (Nat.succ_le_of_lt i.isLt) β) := by
        rw [circOcc, hinit, hlast]
        dsimp only
        rw [hself, hi]
        exact Finset.mem_insert_self _ _
      exact hnot_n (hsub2 hmem2)
  let α : Fin n → Fin n := fun i ↦ ⟨(β i).val, val_lt_of_ne_natCast (hne_n i)⟩
  have hβ_eq : β = toZMod ∘ α := by funext i; simp [α, toZMod]
  have hpf : IsParkingFunction α := by
    rw [← forall_classicalOutcome_isSome_iff_isParkingFunction]
    intro i
    by_contra hnot
    have hmem := natCast_mem_circOcc_of_none α le_rfl
      ⟨i, i.isLt, Option.not_isSome_iff_eq_none.mp hnot⟩
    rw [← hβ_eq, htake_full] at hmem
    exact hnot_n hmem
  exact ⟨α, hpf, hβ_eq⟩

private noncomputable def unshiftPF {n : ℕ} (β : Fin n → ZMod (n + 1)) : Fin n → Fin n :=
  Classical.choose <|
    exists_pf_of_circEmpty_eq (β := fun i ↦ β i + -(circEmpty β - (n : ZMod (n + 1)))) (by
      rw [circEmpty_add]; ring)

private theorem unshiftPF_spec {n : ℕ} (β : Fin n → ZMod (n + 1)) :
    IsParkingFunction (unshiftPF β) ∧
      (fun i ↦ β i + -(circEmpty β - (n : ZMod (n + 1)))) = toZMod ∘ unshiftPF β :=
  Classical.choose_spec <|
    exists_pf_of_circEmpty_eq (β := fun i ↦ β i + -(circEmpty β - (n : ZMod (n + 1)))) (by
      rw [circEmpty_add]; ring)

/-- **Gessel–Seo generating function for lucky cars**: for every `n ≥ 1` and every commutative
semiring `R`,
`∑ α ∈ parkingFunctions n, X ^ classicalLuckyCount α` equals
`X * ∏ i ∈ Icc 1 (n - 1), (i + (n - i + 1) * X)`. -/
theorem gesselSeo_lucky_generating_function {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    (∑ α ∈ parkingFunctions n, (Polynomial.X : Polynomial R) ^ classicalLuckyCount α) =
      Polynomial.X * ∏ i ∈ Finset.Icc 1 (n - 1),
        (Polynomial.C (i : R) + Polynomial.C ((n - i + 1 : ℕ) : R) * Polynomial.X) := by
  have hnat :
      (∑ α ∈ parkingFunctions n, (Polynomial.X : Polynomial ℕ) ^ classicalLuckyCount α) =
        Polynomial.X * ∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.C i + Polynomial.C (n - i + 1) * Polynomial.X) := by
    let F :
        {α : Fin n → Fin n // α ∈ parkingFunctions n} × ZMod (n + 1) ≃
          (Fin n → ZMod (n + 1)) :=
      { toFun := fun ⟨⟨α, _⟩, c⟩ i ↦ toZMod (α i) + c
        invFun := fun β ↦
          (⟨unshiftPF β, mem_parkingFunctions.mpr (unshiftPF_spec β).1⟩,
            circEmpty β - (n : ZMod (n + 1)))
        left_inv := by
          rintro ⟨⟨α, hα⟩, c⟩
          have hx := mem_parkingFunctions.mp hα
          have hc_eq : circEmpty (fun i ↦ toZMod (α i) + c) - (n : ZMod (n + 1)) = c := by
            rw [circEmpty_add]
            change circEmpty (toZMod ∘ α) + c - (n : ZMod (n + 1)) = c
            rw [(circEmpty_toZMod_of_pf hx).1]; ring
          refine Prod.ext (Subtype.ext (funext fun i ↦ toZMod_injective ?_)) hc_eq
          have hi := congrFun (unshiftPF_spec (fun j ↦ toZMod (α j) + c)).2 i
          dsimp only [Function.comp_apply] at hi
          rw [hc_eq] at hi
          calc toZMod (unshiftPF (fun j ↦ toZMod (α j) + c) i)
              = toZMod (α i) + c + -c := hi.symm
            _ = toZMod (α i) := by ring
        right_inv := fun β ↦ by
          funext i
          have hi := congrFun (unshiftPF_spec β).2 i
          dsimp only [Function.comp_apply] at hi
          calc toZMod (unshiftPF β i) + (circEmpty β - (n : ZMod (n + 1)))
              = β i + -(circEmpty β - (n : ZMod (n + 1))) + (circEmpty β - (n : ZMod (n + 1))) :=
                congrArg (· + (circEmpty β - (n : ZMod (n + 1)))) hi.symm
            _ = β i := by ring }
    have hsum_eq :
        (∑ β : Fin n → ZMod (n + 1), (Polynomial.X : Polynomial ℕ) ^ circLucky β) =
          Polynomial.C (n + 1) *
            ∑ α ∈ parkingFunctions n, (Polynomial.X : Polynomial ℕ) ^ classicalLuckyCount α := by
      rw [← Equiv.sum_comp F (fun β ↦ (Polynomial.X : Polynomial ℕ) ^ circLucky β),
        Fintype.sum_prod_type]
      have hterm :
          ∀ α : {α : Fin n → Fin n // α ∈ parkingFunctions n},
            (∑ c : ZMod (n + 1), (Polynomial.X : Polynomial ℕ) ^ circLucky (F (α, c))) =
              Polynomial.C (n + 1) * (Polynomial.X : Polynomial ℕ) ^ classicalLuckyCount α.val := by
        rintro ⟨α, hα⟩
        have hluc : ∀ c : ZMod (n + 1),
            circLucky (F (⟨α, hα⟩, c)) = classicalLuckyCount α := fun c ↦ by
          change circLucky (fun i ↦ toZMod (α i) + c) = classicalLuckyCount α
          rw [circLucky_add]
          exact (circEmpty_toZMod_of_pf (mem_parkingFunctions.mp hα)).2
        have hC : ∀ m : ℕ, (m : Polynomial ℕ) = Polynomial.C m := fun m ↦
          (Polynomial.C_eq_natCast m).symm
        simp only [hluc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hC]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact (Finset.sum_subtype (parkingFunctions n)
        (fun _ ↦ Iff.rfl) (fun α ↦ (Polynomial.X : Polynomial ℕ) ^ classicalLuckyCount α)).symm
    have hprod_eq :
        (∑ β : Fin n → ZMod (n + 1), (Polynomial.X : Polynomial ℕ) ^ circLucky β) =
          Polynomial.C (n + 1) * (Polynomial.X * ∏ i ∈ Finset.Icc 1 (n - 1),
            (Polynomial.C i + Polynomial.C (n - i + 1) * Polynomial.X)) := by
      rw [sum_pow_circLucky (n := n) le_rfl]
      have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have h0 : Polynomial.C (0 : ℕ) + Polynomial.C (n - 0 + 1) * Polynomial.X =
          Polynomial.C (n + 1) * Polynomial.X := by simp
      rw [h0, mul_assoc]
    ext k
    have hck := congrArg (fun p : Polynomial ℕ ↦ p.coeff k) (hsum_eq.symm.trans hprod_eq)
    simp only [Polynomial.coeff_C_mul] at hck
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hck
  have hmap := congrArg (Polynomial.map (Nat.castRingHom R)) hnat
  simp only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hmap
  exact hmap

/-- Evaluating the Gessel–Seo generating function at `q : R`: for every `n ≥ 1` and every
element `q` of a commutative semiring `R`,
`∑ α ∈ parkingFunctions n, q ^ classicalLuckyCount α` equals
`q * ∏ i ∈ Icc 1 (n - 1), (i + (n - i + 1) * q)`. -/
theorem sum_pow_classicalLuckyCount {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) (q : R) :
    (∑ α ∈ parkingFunctions n, q ^ classicalLuckyCount α) =
      q * ∏ i ∈ Finset.Icc 1 (n - 1), ((i : R) + ((n - i + 1 : ℕ) : R) * q) := by
  have hev := congrArg (Polynomial.evalRingHom q)
    (gesselSeo_lucky_generating_function (R := R) hn)
  simpa only [Polynomial.coe_evalRingHom, map_sum, map_prod, map_mul, map_add, map_pow,
    Polynomial.eval_X, Polynomial.eval_C] using hev

/-- At `n = 1`, the Gessel–Seo lucky generating function reduces to `X`. -/
theorem gesselSeo_lucky_generating_function_one {R : Type*} [CommSemiring R] :
    (∑ α ∈ parkingFunctions 1, (Polynomial.X : Polynomial R) ^ classicalLuckyCount α) =
      Polynomial.X := by
  have h := gesselSeo_lucky_generating_function (R := R) (n := 1) le_rfl
  simpa using h

/-- At `n = 2`, the Gessel–Seo lucky generating function equals `X * (1 + 2 * X)`. -/
theorem gesselSeo_lucky_generating_function_two {R : Type*} [CommSemiring R] :
    (∑ α ∈ parkingFunctions 2, (Polynomial.X : Polynomial R) ^ classicalLuckyCount α) =
      Polynomial.X * (1 + Polynomial.C (2 : R) * Polynomial.X) := by
  have h := gesselSeo_lucky_generating_function (R := R) (n := 2) (by decide)
  rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.prod_singleton] at h
  simpa only [Nat.cast_one, map_one, show (2 : ℕ) - 1 + 1 = 2 by rfl, Nat.cast_ofNat] using h

/-- Sharpness of `hn : 1 ≤ n`: at `n = 0` over any nontrivial commutative semiring `R`, the
Gessel–Seo generating-function formula fails (`1 ≠ X`). -/
theorem not_gesselSeo_lucky_generating_function_zero
    {R : Type*} [CommSemiring R] [Nontrivial R] :
    (∑ α ∈ parkingFunctions 0, (Polynomial.X : Polynomial R) ^ classicalLuckyCount α) ≠
      Polynomial.X * ∏ i ∈ Finset.Icc (1 : ℕ) (0 - 1),
        (Polynomial.C (i : R) + Polynomial.C ((0 - i + 1 : ℕ) : R) * Polynomial.X) := by
  have hlhs :
      (∑ α ∈ parkingFunctions 0, (Polynomial.X : Polynomial R) ^ classicalLuckyCount α) = 1 := by
    have hpf : parkingFunctions 0 = Finset.univ := by
      ext α
      simp only [mem_parkingFunctions, Finset.mem_univ, iff_true, isParkingFunction_iff]
      intro j
      exact Fin.elim0 j
    have hluck : ∀ α : Fin 0 → Fin 0, classicalLuckyCount α = 0 := fun α ↦ by
      rw [classicalLuckyCount_def, Finset.card_eq_zero]
      ext i
      exact Fin.elim0 i
    rw [hpf, Fintype.sum_unique]
    simp [hluck]
  have hrhs :
      Polynomial.X * ∏ i ∈ Finset.Icc (1 : ℕ) (0 - 1),
        (Polynomial.C (i : R) + Polynomial.C ((0 - i + 1 : ℕ) : R) * Polynomial.X) =
        Polynomial.X := by
    simp
  rw [hlhs, hrhs]
  intro heq
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff 0) heq
  simp only [(AddMonoidAlgebra.coeff_one_zero (M := ℕ)), Polynomial.coeff_X_zero] at hc
  exact one_ne_zero hc

end GesselSeo

end Combinatorics
