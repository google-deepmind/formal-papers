module

public import Mathlib.Data.Finset.Sort
public import TauCeti.GroupTheory.Coxeter.ChainProperty
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic

import Mathlib.Algebra.BigOperators.Intervals
import PaperLib.GroupTheory.Perm.BruhatTableau.Basic

/-!
# Type-A Bruhat Covering Relations, Root Heights, and Parabolic Longest-Element Covers

Reusable Coxeter-combinatorial infrastructure on `Equiv.Perm (Fin n)` with
`TauCeti.permCoxeterSystem n` and `TauCeti.DynkinType.typeASimplyConnectedRootDatum m`:
reflections and Björner–Brenti Bruhat covering criteria, Type-$A_m$ root/coroot height bridge,
parabolic minimal coset representatives and break sequences, maximal element `parabolicLongestPerm`
of $W^\Theta$, exact classification of all $k$ covers of $w_\Theta$ in $W^\Theta$, and parity.

## Main declarations

- `PaperLib.GroupTheory.Perm.isReflection_permCoxeterSystem_iff`,
  `PaperLib.GroupTheory.Perm.eq_of_mul_swap_eq_mul_swap`,
  `PaperLib.GroupTheory.Perm.permCoxeterSystem_length_mul_swap_of_lt`,
  `PaperLib.GroupTheory.Perm.permCoxeterSystem_bruhatCover_iff`,
  `PaperLib.GroupTheory.Perm.permCoxeterSystem_minimalCosetRepCovBy_iff`,
  `PaperLib.GroupTheory.Perm.permCoxeterSystem_minimalCosetRepCovBy_empty_iff`,
  `PaperLib.GroupTheory.Perm.permCoxeterSystem_bruhatCover_right_iff`.
- `PaperLib.GroupTheory.Perm.DynkinType.height_typeASimplyConnectedBase_typeAIndexEquiv`,
  `PaperLib.GroupTheory.Perm.DynkinType.height_flip_typeASimplyConnectedBase_typeAIndexEquiv`,
  `PaperLib.GroupTheory.Perm.DynkinType.typeAWeylGroupEquiv_swap_height_bridge`.
- `PaperLib.GroupTheory.Perm.isMinimalCosetRep_permCoxeterSystem_iff`,
  `PaperLib.GroupTheory.Perm.isLongest_revPerm_permCoxeterSystem`,
  `PaperLib.GroupTheory.Perm.parabolicSetOfBreaks`, `PaperLib.GroupTheory.Perm.breaksOfParabolic`,
  `PaperLib.GroupTheory.Perm.parabolicLongestPerm`,
  `PaperLib.GroupTheory.Perm.bruhatLE_parabolicLongestPerm_of_isMinimalCosetRep`,
  `PaperLib.GroupTheory.Perm.length_le_parabolicLongestPerm_of_isMinimalCosetRep`,
  `PaperLib.GroupTheory.Perm.minimalCosetRepCovBy_parabolicLongestPerm_iff`,
  `PaperLib.GroupTheory.Perm.existsUnique_minimalCosetRepCovBy_parabolicLongestPerm`,
  `PaperLib.GroupTheory.Perm.forall_cover_parabolicLongestPerm_odd_dist_iff_same_parity`.
-/

public section

open TauCeti

namespace PaperLib.GroupTheory.Perm

/-! ### Reflections and Björner–Brenti Bruhat covering criterion in `Equiv.Perm (Fin n)` -/

section BruhatCoverSwap

variable {n : ℕ}

/-- Reflections of `TauCeti.permCoxeterSystem n` are transpositions `Equiv.swap i j` (`i < j`). -/
theorem isReflection_permCoxeterSystem_iff {t : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).IsReflection t ↔ ∃ i j : Fin n, i < j ∧ t = Equiv.swap i j :=
  Equiv.Perm.isReflection_permCoxeterSystem_iff

/-- Ordered transpositions `Equiv.swap i j` (`i < j`) uniquely determine their endpoints. -/
theorem swap_eq_swap_iff_of_lt {i j i' j' : Fin n} (hij : i < j) (hij' : i' < j') :
    Equiv.swap i j = Equiv.swap i' j' ↔ i = i' ∧ j = j' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hm {x y : Fin n} (hne : x ≠ y) (heq : Equiv.swap i' j' x = y) : x = i' ∨ x = j' :=
    by_contra fun hnot ↦ by
      push Not at hnot; exact hne (by rwa [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2] at heq)
  rcases hm hij.ne (by rw [← h, Equiv.swap_apply_left]) with rfl | rfl <;>
    rcases hm hij.ne.symm (by rw [← h, Equiv.swap_apply_right]) with h1 | h2
  · exact absurd h1 hij.ne.symm
  · exact ⟨rfl, h2⟩
  · rw [h1] at hij; exact absurd (hij.trans hij') (lt_irrefl _)
  · exact absurd h2 hij.ne.symm

/-- Uniqueness of the ordered transposition `(i, j)` (`i < j`) in `w' * Equiv.swap i j`. -/
theorem eq_of_mul_swap_eq_mul_swap {w' : Equiv.Perm (Fin n)} {i j i' j' : Fin n}
    (hij : i < j) (hij' : i' < j') (h : w' * Equiv.swap i j = w' * Equiv.swap i' j') :
    i = i' ∧ j = j' :=
  (swap_eq_swap_iff_of_lt hij hij').mp (mul_left_cancel h)

/-- **Exact transposition length-shift formula in `Equiv.Perm (Fin n)`**: for `i < j` with
`w' i < w' j`, `ℓ(w' * swap i j) = ℓ(w') + 1 + 2 * #{k | i < k < j ∧ w' i < w' k < w' j}`. -/
theorem permCoxeterSystem_length_mul_swap_of_lt (w' : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hw : w' i < w' j) :
    (permCoxeterSystem n).length (w' * Equiv.swap i j) =
      (permCoxeterSystem n).length w' + 1 +
        2 * (Finset.univ.filter fun k : Fin n ↦
          i < k ∧ k < j ∧ w' i < w' k ∧ w' k < w' j).card := by
  rw [← Equiv.Perm.rightBetweennessSet_def]
  exact Equiv.Perm.length_mul_swap_eq w' hij hw

/-- If `i < j` and `w' j < w' i`, right multiplication by `Equiv.swap i j` shortens `w'`. -/
theorem permCoxeterSystem_length_mul_swap_lt_of_gt (w' : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hw : w' j < w' i) :
    (permCoxeterSystem n).length (w' * Equiv.swap i j) < (permCoxeterSystem n).length w' := by
  have h := permCoxeterSystem_length_mul_swap_of_lt (w' * Equiv.swap i j) hij (by simpa)
  simp only [mul_assoc, Equiv.swap_mul_self, mul_one] at h; omega

/-- Right multiplication by `Equiv.swap i j` (`i < j`) lengthens `w'` iff `w' i < w' j`. -/
theorem permCoxeterSystem_length_lt_mul_swap_iff (w' : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) :
    (permCoxeterSystem n).length w' < (permCoxeterSystem n).length (w' * Equiv.swap i j) ↔
      w' i < w' j :=
  ⟨fun hlt ↦ (lt_or_gt_of_ne (w'.injective.ne hij.ne)).resolve_right fun h ↦
    lt_irrefl _ (hlt.trans (permCoxeterSystem_length_mul_swap_lt_of_gt w' hij h)),
   fun hw ↦ by have := permCoxeterSystem_length_mul_swap_of_lt w' hij hw; omega⟩

/-- Right multiplication by `Equiv.swap i j` (`i < j`) shortens `w'` iff `w' j < w' i`. -/
theorem permCoxeterSystem_length_mul_swap_lt_iff (w' : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) :
    (permCoxeterSystem n).length (w' * Equiv.swap i j) < (permCoxeterSystem n).length w' ↔
      w' j < w' i := by
  simpa [mul_assoc] using permCoxeterSystem_length_lt_mul_swap_iff (w' * Equiv.swap i j) hij

/-- **Björner–Brenti characterization of Bruhat covers in `Equiv.Perm (Fin n)`**. -/
theorem permCoxeterSystem_bruhatCover_iff {w' w : Equiv.Perm (Fin n)} :
    ((permCoxeterSystem n).BruhatLE w' w ∧
      (permCoxeterSystem n).length w' + 1 = (permCoxeterSystem n).length w) ↔
      ∃ i j : Fin n, i < j ∧ w = w' * Equiv.swap i j ∧ w' i < w' j ∧
        ∀ k : Fin n, i < k → k < j → ¬ (w' i < w' k ∧ w' k < w' j) := by
  refine ⟨fun ⟨hle, hlen⟩ ↦ ?_, fun ⟨i, j, hij, hEq, hw'lt, hnobet⟩ ↦ ?_⟩
  · obtain ⟨z, hw'z, hzw, _⟩ := hle.exists_bruhatStep_of_ne (fun h ↦ by subst h; omega)
    have : w' = z := by by_contra hne; have := hw'z.length_lt_of_ne hne; omega
    subst this
    obtain ⟨i, j, hij, hw'lt, rfl⟩ := Equiv.Perm.bruhatStep_iff_exists_mul_swap.mp hzw
    have hshift := Equiv.Perm.length_mul_swap_eq w' hij hw'lt
    have hc : (Equiv.Perm.rightBetweennessSet w' i j).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hc
    exact ⟨i, j, hij, rfl, hw'lt, fun k hik hkj h ↦
      hc k (Equiv.Perm.mem_rightBetweennessSet.mpr ⟨hik, hkj, h.1, h.2⟩)⟩
  · subst hEq
    have hc : (Equiv.Perm.rightBetweennessSet w' i j).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
        rcases Equiv.Perm.mem_rightBetweennessSet.mp hk with ⟨h1, h2, h3, h4⟩
        exact hnobet k h1 h2 ⟨h3, h4⟩)
    have hshift := Equiv.Perm.length_mul_swap_eq w' hij hw'lt
    rw [hc, mul_zero, add_zero] at hshift
    exact ⟨((Equiv.Perm.bruhatStep_mul_swap_iff w' hij).mpr hw'lt).bruhatLE, hshift.symm⟩

/-- Björner–Brenti covering characterization in a standard parabolic quotient `W^Θ`. -/
theorem permCoxeterSystem_minimalCosetRepCovBy_iff {Θ : Set (Fin (n - 1))}
    {w' w : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).MinimalCosetRepCovBy Θ w' w ↔
      (permCoxeterSystem n).IsMinimalCosetRep Θ w' ∧
      (permCoxeterSystem n).IsMinimalCosetRep Θ w ∧
      ∃ i j : Fin n, i < j ∧ w = w' * Equiv.swap i j ∧ w' i < w' j ∧
        ∀ k : Fin n, i < k → k < j → ¬ (w' i < w' k ∧ w' k < w' j) := by
  rw [CoxeterSystem.minimalCosetRepCovBy_iff, permCoxeterSystem_bruhatCover_iff]

/-- Björner–Brenti covering characterization phrased via `MinimalCosetRepCovBy ∅`. -/
theorem permCoxeterSystem_minimalCosetRepCovBy_empty_iff {w' w : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).MinimalCosetRepCovBy ∅ w' w ↔
      ∃ i j : Fin n, i < j ∧ w = w' * Equiv.swap i j ∧ w' i < w' j ∧
        ∀ k : Fin n, i < k → k < j → ¬ (w' i < w' k ∧ w' k < w' j) := by
  simp [permCoxeterSystem_minimalCosetRepCovBy_iff, CoxeterSystem.isMinimalCosetRep_iff]

/-- Dual Björner–Brenti covering criterion expressing `w'` from the upper element `w`. -/
theorem permCoxeterSystem_bruhatCover_right_iff {w' w : Equiv.Perm (Fin n)} :
    ((permCoxeterSystem n).BruhatLE w' w ∧
      (permCoxeterSystem n).length w' + 1 = (permCoxeterSystem n).length w) ↔
      ∃ i j : Fin n, i < j ∧ w' = w * Equiv.swap i j ∧ w j < w i ∧
        ∀ k : Fin n, i < k → k < j → ¬ (w j < w k ∧ w k < w i) := by
  rw [permCoxeterSystem_bruhatCover_iff]
  constructor <;> rintro ⟨i, j, hij, rfl, hlt, hnobet⟩ <;>
    refine ⟨i, j, hij, by simp [mul_assoc], by simpa using hlt, fun k hik hkj hbet ↦ ?_⟩ <;>
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hik.ne' hkj.ne] at hbet; exact hnobet k hik hkj hbet

end BruhatCoverSwap

/-! ### Type-`Aₘ` root-height and coroot-height bridge -/

namespace DynkinType

open TauCeti.DynkinType

section TypeAHeight

variable {m : ℕ}

private theorem sum_typeASimpleSupport {α : Type*} [AddCommMonoid α]
    (f : Fin (m * (m + 1)) → α) :
    ∑ r ∈ (typeASimplyConnectedBase m).support, f r = ∑ r : Fin m, f (typeASimpleIndex m r) :=
  Finset.sum_bij (fun r hr ↦ ⟨r.val, mem_typeASimplyConnectedBase_support.mp hr⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun r _ ↦ ⟨typeASimpleIndex m r,
      mem_typeASimplyConnectedBase_support.mpr (by simp [r.isLt]), Fin.ext (by simp)⟩)
    (fun _ _ ↦ congrArg f (Fin.ext (by simp)))

private theorem sum_filter_fin_eq_Ico {α : Type*} [AddCommMonoid α] {i j : Fin (m + 1)}
    (f : ℕ → α) :
    (∑ r : Fin m, if i.val ≤ r.val ∧ r.val < j.val then f r.val else 0) =
      ∑ r ∈ Finset.Ico i.val j.val, f r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ ↦ r.val)
    (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun a ha ↦ ⟨⟨a, by have := (Finset.mem_Ico.mp ha).2; have := j.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ha⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Expansion of the positive root `eᵢ - eⱼ` (`i < j`) in Bourbaki simple roots. -/
theorem root_typeAIndexEquiv_eq_sum_simple {i j : Fin (m + 1)} (hij : i < j) :
    (typeASimplyConnectedRootDatum m).root (typeAIndexEquiv m ⟨(i, j), hij.ne⟩) =
      ∑ r ∈ (typeASimplyConnectedBase m).support,
        (if i.val ≤ r.val ∧ r.val < j.val then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum m).root r := by
  rw [sum_typeASimpleSupport]; funext k; rw [Finset.sum_apply, root_typeAIndexEquiv]
  let w : ℕ → ℤ := fun a ↦ (if a = k.val then 1 else 0) - (if a = k.val + 1 then 1 else 0)
  have hterm : ∀ r : Fin m,
      ((if i.val ≤ (typeASimpleIndex m r).val ∧ (typeASimpleIndex m r).val < j.val
          then (1 : ℤ) else 0) •
        (typeASimplyConnectedRootDatum m).root (typeASimpleIndex m r)) k =
      if i.val ≤ r.val ∧ r.val < j.val then w r.val - w (r.val + 1) else 0 := fun r ↦ by
    have hidx : typeAIndexEquiv m ⟨(r.castSucc, r.succ), by simp [Fin.ext_iff]⟩ =
        typeASimpleIndex m r := (typeAIndexEquiv m).symm.injective (by
      rw [Equiv.symm_apply_apply, typeAIndexEquiv_symm_typeASimpleIndex]; rfl)
    rw [Pi.smul_apply, smul_eq_mul, typeASimpleIndex_val, ← hidx, root_typeAIndexEquiv]
    by_cases h : i.val ≤ r.val ∧ r.val < j.val <;>
      simp [h, w, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  simp_rw [hterm]
  rw [sum_filter_fin_eq_Ico (fun r ↦ w r - w (r + 1)), Finset.sum_Ico_eq_sum_range]
  have hsub : i.val + (j.val - i.val) = j.val := by have : i.val < j.val := hij; omega
  rw [show (∑ t ∈ Finset.range (j.val - i.val), (w (i.val + t) - w (i.val + t + 1))) =
      w i.val - w j.val by simpa [Nat.add_zero, Nat.add_assoc, hsub] using
        Finset.sum_range_sub' (fun t ↦ w (i.val + t)) (j.val - i.val)]
  simp [w, Fin.ext_iff]

/-- Expansion of the positive coroot `(eᵢ - eⱼ)^∨` (`i < j`) in Bourbaki simple coroots. -/
theorem coroot_typeAIndexEquiv_eq_sum_simple {i j : Fin (m + 1)} (hij : i < j) :
    (typeASimplyConnectedRootDatum m).coroot (typeAIndexEquiv m ⟨(i, j), hij.ne⟩) =
      ∑ r ∈ (typeASimplyConnectedBase m).support,
        (if i.val ≤ r.val ∧ r.val < j.val then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum m).coroot r := by
  rw [sum_typeASimpleSupport]; funext k; rw [Finset.sum_apply, coroot_typeAIndexEquiv]
  have hterm (r : Fin m) :
      ((if i.val ≤ (typeASimpleIndex m r).val ∧ (typeASimpleIndex m r).val < j.val
          then (1 : ℤ) else 0) •
        (typeASimplyConnectedRootDatum m).coroot (typeASimpleIndex m r)) k =
      if k = r then (if i.val ≤ r.val ∧ r.val < j.val then (1 : ℤ) else 0) else 0 := by
    rw [Pi.smul_apply, smul_eq_mul, typeASimpleIndex_val, coroot_typeASimpleIndex, Pi.single_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Fin.le_def, Fin.val_castSucc]; split_ifs <;> omega

private theorem sum_indicator_typeASimpleSupport {i j : Fin (m + 1)} (hij : i < j) :
    (∑ r ∈ (typeASimplyConnectedBase m).support,
      if i.val ≤ r.val ∧ r.val < j.val then (1 : ℤ) else 0) =
      (j.val : ℤ) - (i.val : ℤ) := by
  rw [sum_typeASimpleSupport]; simp_rw [typeASimpleIndex_val]
  rw [sum_filter_fin_eq_Ico (fun _ ↦ (1 : ℤ)), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    mul_one]; have : i.val ≤ j.val := hij.le; omega

/-- Height of `eₐ - e_b` w.r.t. `typeASimplyConnectedBase m` equals `(b : ℤ) - (a : ℤ)`. -/
@[simp] theorem height_typeASimplyConnectedBase_typeAIndexEquiv (p : TypeAIndex m) :
    (typeASimplyConnectedBase m).height (typeAIndexEquiv m p) =
      (p.val.2 : ℤ) - (p.val.1 : ℤ) := by
  rcases p with ⟨⟨i, j⟩, hij⟩; rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [(typeASimplyConnectedBase m).height_eq_sum (root_typeAIndexEquiv_eq_sum_simple hlt),
      sum_indicator_typeASimpleSupport hlt]
  · rw [(typeASimplyConnectedBase m).height_eq_sum (f := fun r ↦
        -(if j.val ≤ r.val ∧ r.val < i.val then (1 : ℤ) else 0)) (by
      simp_rw [neg_smul, Finset.sum_neg_distrib, ← root_typeAIndexEquiv_eq_sum_simple hgt]
      funext k; simp [root_typeAIndexEquiv]),
      Finset.sum_neg_distrib, sum_indicator_typeASimpleSupport hgt]; ring

/-- Coroot height of `(eₐ - e_b)^∨` w.r.t. `(typeASimplyConnectedBase m).flip` is `b - a`. -/
@[simp] theorem height_flip_typeASimplyConnectedBase_typeAIndexEquiv (p : TypeAIndex m) :
    (typeASimplyConnectedBase m).flip.height (typeAIndexEquiv m p) =
      (p.val.2 : ℤ) - (p.val.1 : ℤ) := by
  rcases p with ⟨⟨i, j⟩, hij⟩; rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [(typeASimplyConnectedBase m).flip.height_eq_sum (coroot_typeAIndexEquiv_eq_sum_simple hlt)]
    exact sum_indicator_typeASimpleSupport hlt
  · rw [(typeASimplyConnectedBase m).flip.height_eq_sum (f := fun r ↦
        -(if j.val ≤ r.val ∧ r.val < i.val then (1 : ℤ) else 0)) (by
      change (typeASimplyConnectedRootDatum m).coroot _ =
        ∑ r ∈ (typeASimplyConnectedBase m).support,
          (-(if j.val ≤ r.val ∧ r.val < i.val then (1 : ℤ) else 0)) •
            (typeASimplyConnectedRootDatum m).coroot r
      simp_rw [neg_smul, Finset.sum_neg_distrib, ← coroot_typeAIndexEquiv_eq_sum_simple hgt]
      funext k; simp only [Pi.neg_apply, coroot_typeAIndexEquiv]; split_ifs <;> omega)]
    change ∑ r ∈ (typeASimplyConnectedBase m).support, _ = _
    rw [Finset.sum_neg_distrib, sum_indicator_typeASimpleSupport hgt]; ring

/-- Type-`Aₘ` root `eₐ - e_b` is positive w.r.t. `typeASimplyConnectedBase m` iff `a < b`. -/
@[simp] theorem isPos_typeASimplyConnectedBase_typeAIndexEquiv_iff (p : TypeAIndex m) :
    (typeASimplyConnectedBase m).IsPos (typeAIndexEquiv m p) ↔ p.val.1 < p.val.2 := by
  rw [RootPairing.Base.isPos_iff, height_typeASimplyConnectedBase_typeAIndexEquiv, sub_pos,
    Nat.cast_lt]; exact Iff.rfl

/-- **Type-`Aₘ` reflection and height bridge**: for `i < j : Fin (m + 1)`, the root
`α := typeAIndexEquiv m ⟨(i, j), hij.ne⟩` is positive, reflects to `Equiv.swap i j` under
`typeAWeylGroupEquiv m`, and has both root and coroot height `(j.val : ℤ) - (i.val : ℤ)`. -/
theorem typeAWeylGroupEquiv_swap_height_bridge {i j : Fin (m + 1)} (hij : i < j) :
    let α := typeAIndexEquiv m ⟨(i, j), hij.ne⟩
    typeAWeylGroupEquiv m (RootPairing.weylGroup.ofIdx (typeASimplyConnectedRootDatum m) α) =
        Equiv.swap i j ∧
      (typeASimplyConnectedBase m).IsPos α ∧
      (typeASimplyConnectedBase m).height α = (j.val : ℤ) - (i.val : ℤ) ∧
      (typeASimplyConnectedBase m).flip.height α = (j.val : ℤ) - (i.val : ℤ) :=
  ⟨typeAWeylGroupEquiv_ofIdx_typeAIndexEquiv m ⟨(i, j), hij.ne⟩,
    (isPos_typeASimplyConnectedBase_typeAIndexEquiv_iff ⟨(i, j), hij.ne⟩).mpr hij,
    height_typeASimplyConnectedBase_typeAIndexEquiv ⟨(i, j), hij.ne⟩,
    height_flip_typeASimplyConnectedBase_typeAIndexEquiv ⟨(i, j), hij.ne⟩⟩

end TypeAHeight

end DynkinType

/-! ### Parabolic minimal coset representatives and maximal element `w_Θ` of `W^Θ` -/

/-- Minimal coset representatives for `Θ` in `TauCeti.permCoxeterSystem n` are the permutations
strictly increasing on every adjacent pair `(i, i + 1)` with `i ∈ Θ`. -/
theorem isMinimalCosetRep_permCoxeterSystem_iff {n : ℕ} {Θ : Set (Fin (n - 1))}
    {w : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).IsMinimalCosetRep Θ w ↔
      ∀ i : Fin (n - 1), i ∈ Θ → w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ := by
  rw [CoxeterSystem.isMinimalCosetRep_iff]; refine forall₂_congr fun i _ ↦ ?_
  rw [isRightDescent_permCoxeterSystem_iff,
    show BraidGroup.strand i = ⟨i.val, by omega⟩ from Fin.ext (BraidGroup.val_strand i),
    show BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ from
      Fin.ext (BraidGroup.val_strandSucc i)]
  have hne : w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ :=
    w.injective.ne (by simp [Fin.ext_iff])
  exact ⟨fun hnot ↦ lt_of_le_of_ne (not_lt.mp hnot) hne, lt_asymm⟩

/-- `Fin.revPerm` is the longest element of `TauCeti.permCoxeterSystem n`. -/
theorem isLongest_revPerm_permCoxeterSystem (n : ℕ) :
    (permCoxeterSystem n).IsLongest (Fin.revPerm : Equiv.Perm (Fin n)) :=
  Equiv.Perm.isLongest_permCoxeterSystem_revPerm n

/-- Standard parabolic index set `Θ ⊆ Fin (n - 1)` determined by a block-boundary sequence
`d : Fin (k + 2) → ℕ`: `i ∈ Θ` when `i + 1` is not an interior break `d (r + 1)`. -/
def parabolicSetOfBreaks (n : ℕ) {k : ℕ} (d : Fin (k + 2) → ℕ) : Set (Fin (n - 1)) :=
  {i | ∀ r : Fin k, i.val + 1 ≠ d r.succ.castSucc}

theorem parabolicSetOfBreaks_def (n : ℕ) {k : ℕ} (d : Fin (k + 2) → ℕ) :
    parabolicSetOfBreaks n d = {i | ∀ r : Fin k, i.val + 1 ≠ d r.succ.castSucc} := (rfl)

@[grind =] theorem mem_parabolicSetOfBreaks_iff {n k : ℕ} {d : Fin (k + 2) → ℕ}
    {i : Fin (n - 1)} :
    i ∈ parabolicSetOfBreaks n d ↔ ∀ r : Fin k, i.val + 1 ≠ d r.succ.castSucc := Iff.rfl

/-- Canonical block-boundary sequence `0 = d₀ < d₁ < ⋯ < dₖ < n = d_{k+1}` associated to
`Θ : Finset (Fin (n - 1))`, where `k = (Finset.univ \ Θ).card`. -/
def breaksOfParabolic (n : ℕ) (Θ : Finset (Fin (n - 1))) :
    Fin ((Finset.univ \ Θ).card + 2) → ℕ := fun r ↦
  if h0 : r.val = 0 then 0 else if hlast : r.val = (Finset.univ \ Θ).card + 1 then n
  else ((Finset.univ \ Θ).orderEmbOfFin rfl ⟨r.val - 1, by omega⟩).val + 1

theorem breaksOfParabolic_def (n : ℕ) (Θ : Finset (Fin (n - 1)))
    (r : Fin ((Finset.univ \ Θ).card + 2)) :
    breaksOfParabolic n Θ r = if h0 : r.val = 0 then 0
      else if hlast : r.val = (Finset.univ \ Θ).card + 1 then n
      else ((Finset.univ \ Θ).orderEmbOfFin rfl ⟨r.val - 1, by omega⟩).val + 1 := (rfl)

@[simp, grind =] theorem breaksOfParabolic_zero (n : ℕ) (Θ : Finset (Fin (n - 1))) :
    breaksOfParabolic n Θ 0 = 0 := by simp [breaksOfParabolic]

@[simp, grind =] theorem breaksOfParabolic_last (n : ℕ) (Θ : Finset (Fin (n - 1))) :
    breaksOfParabolic n Θ (Fin.last ((Finset.univ \ Θ).card + 1)) = n := by
  simp [breaksOfParabolic]

@[simp, grind =] theorem breaksOfParabolic_castSucc_succ (n : ℕ) (Θ : Finset (Fin (n - 1)))
    (r : Fin (Finset.univ \ Θ).card) :
    breaksOfParabolic n Θ r.castSucc.succ = ((Finset.univ \ Θ).orderEmbOfFin rfl r).val + 1 := by
  simp [breaksOfParabolic, r.isLt.ne]

theorem breaksOfParabolic_succ_castSucc (n : ℕ) (Θ : Finset (Fin (n - 1)))
    (r : Fin (Finset.univ \ Θ).card) :
    breaksOfParabolic n Θ r.succ.castSucc = ((Finset.univ \ Θ).orderEmbOfFin rfl r).val + 1 := by
  simpa only [Fin.castSucc_succ] using breaksOfParabolic_castSucc_succ n Θ r

/-- For `0 < n`, `breaksOfParabolic n Θ` is strictly increasing. -/
theorem strictMono_breaksOfParabolic {n : ℕ} (hn : 0 < n) (Θ : Finset (Fin (n - 1))) :
    StrictMono (breaksOfParabolic n Θ) := fun r₁ r₂ hlt ↦ by
  have : r₁.val < r₂.val := hlt; simp only [breaksOfParabolic]; split_ifs
  all_goals first
    | omega
    | (have := ((Finset.univ \ Θ).orderEmbOfFin rfl ⟨r₁.val - 1, by omega⟩).isLt; omega)
    | (have : ((Finset.univ \ Θ).orderEmbOfFin rfl ⟨r₁.val - 1, by omega⟩).val <
          ((Finset.univ \ Θ).orderEmbOfFin rfl ⟨r₂.val - 1, by omega⟩).val :=
        ((Finset.univ \ Θ).orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def]; omega); omega)

/-- Every finite parabolic set `Θ : Finset (Fin (n - 1))` arises from `breaksOfParabolic n Θ`. -/
@[simp, grind =] theorem parabolicSetOfBreaks_breaksOfParabolic (n : ℕ)
    (Θ : Finset (Fin (n - 1))) :
    parabolicSetOfBreaks n (breaksOfParabolic n Θ) = (Θ : Set (Fin (n - 1))) := by
  ext i; simp only [mem_parabolicSetOfBreaks_iff, Finset.mem_coe, breaksOfParabolic_succ_castSucc,
    ne_eq, Nat.add_right_cancel_iff]
  refine ⟨fun h ↦ by_contra fun hi ↦ ?_, fun hi r heq ↦ ?_⟩
  · have hm : i ∈ Set.range ((Finset.univ \ Θ).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨by simp, hi⟩)
    obtain ⟨r, hr⟩ := Set.mem_range.mp hm; exact h r (congrArg Fin.val hr.symm)
  · have hm := Finset.orderEmbOfFin_mem (Finset.univ \ Θ) rfl r
    rw [← show i = (Finset.univ \ Θ).orderEmbOfFin rfl r from Fin.ext heq] at hm
    exact (Finset.mem_sdiff.mp hm).2 hi

/-- The block index `r : Fin (k + 1)` of `x : Fin n` for a break sequence `d` with `d 0 = 0`. -/
def parabolicBlockIdx {n k : ℕ} (d : Fin (k + 2) → ℕ) (hd0 : d 0 = 0) (x : Fin n) :
    Fin (k + 1) :=
  (Finset.univ.filter fun r : Fin (k + 1) ↦ d r.castSucc ≤ x.val).max' ⟨0, by simp [hd0]⟩

theorem parabolicBlockIdx_def {n k : ℕ} (d : Fin (k + 2) → ℕ) (hd0 : d 0 = 0) (x : Fin n) :
    parabolicBlockIdx d hd0 x =
      (Finset.univ.filter fun r : Fin (k + 1) ↦ d r.castSucc ≤ x.val).max'
        ⟨0, by simp [hd0]⟩ := (rfl)

/-- Lower boundary of the block containing `x` is at most `x`. -/
theorem le_val_parabolicBlockIdx {n k : ℕ} {d : Fin (k + 2) → ℕ} (hd0 : d 0 = 0) (x : Fin n) :
    d (parabolicBlockIdx d hd0 x).castSucc ≤ x.val :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter fun r : Fin (k + 1) ↦ d r.castSucc ≤ x.val) ⟨0, by simp [hd0]⟩)).2

/-- Upper boundary of the block containing `x` strictly exceeds `x`. -/
theorem val_lt_parabolicBlockIdx {n k : ℕ} {d : Fin (k + 2) → ℕ} (hd0 : d 0 = 0)
    (hdn : d (Fin.last (k + 1)) = n) (x : Fin n) : x.val < d (parabolicBlockIdx d hd0 x).succ := by
  set r := parabolicBlockIdx d hd0 x
  by_cases hlast : r.val = k
  · rw [show r.succ = Fin.last (k + 1) from Fin.ext (by simp [hlast]), hdn]; exact x.isLt
  · let r' : Fin (k + 1) := ⟨r.val + 1, by omega⟩
    have hnot : ¬ d r'.castSucc ≤ x.val := fun hle ↦
      (show r < r' by simp [Fin.lt_def, r']).not_ge (Finset.le_max'
        (Finset.univ.filter fun s : Fin (k + 1) ↦ d s.castSucc ≤ x.val) r'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    exact lt_of_not_ge (show ¬ d r.succ ≤ x.val from hnot)

private theorem d_le_n {n k : ℕ} {d : Fin (k + 2) → ℕ} (hd : StrictMono d)
    (hdn : d (Fin.last (k + 1)) = n) (r : Fin (k + 2)) : d r ≤ n :=
  (hd.monotone (Fin.le_last r)).trans_eq hdn

private def parabolicLongestFun {n k : ℕ} (d : Fin (k + 2) → ℕ) (hd : StrictMono d)
    (hd0 : d 0 = 0) (hdn : d (Fin.last (k + 1)) = n) (x : Fin n) : Fin n :=
  ⟨n - d (parabolicBlockIdx d hd0 x).succ + (x.val - d (parabolicBlockIdx d hd0 x).castSucc), by
    have := le_val_parabolicBlockIdx hd0 x; have := val_lt_parabolicBlockIdx hd0 hdn x
    have := d_le_n hd hdn (parabolicBlockIdx d hd0 x).succ; omega⟩

section ParabolicBlockProps

variable {n k : ℕ} {d : Fin (k + 2) → ℕ} (hd : StrictMono d) (hd0 : d 0 = 0)
  (hdn : d (Fin.last (k + 1)) = n)
include hd hd0 hdn

/-- Unique interval characterization of `parabolicBlockIdx`. -/
theorem parabolicBlockIdx_eq_iff {x : Fin n} {r : Fin (k + 1)} :
    parabolicBlockIdx d hd0 x = r ↔ d r.castSucc ≤ x.val ∧ x.val < d r.succ := by
  have h1 := le_val_parabolicBlockIdx hd0 x; have h2 := val_lt_parabolicBlockIdx hd0 hdn x
  refine ⟨by rintro rfl; exact ⟨h1, h2⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
  rcases lt_trichotomy (parabolicBlockIdx d hd0 x) r with h | h | h
  · have := hd.monotone (Fin.succ_le_castSucc_iff.mpr h); omega
  · exact h
  · have := hd.monotone (Fin.succ_le_castSucc_iff.mpr h); omega

/-- `parabolicBlockIdx` is monotone in `x : Fin n`. -/
theorem parabolicBlockIdx_mono {x y : Fin n} (hxy : x ≤ y) :
    parabolicBlockIdx d hd0 x ≤ parabolicBlockIdx d hd0 y := by
  by_contra hnot
  have := hd.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hnot))
  have := le_val_parabolicBlockIdx hd0 x; have := val_lt_parabolicBlockIdx hd0 hdn y
  have : x.val ≤ y.val := hxy; omega

/-- Adjacent indices `i` and `i + 1` lie in the same block iff `i ∈ parabolicSetOfBreaks n d`. -/
theorem mem_parabolicSetOfBreaks_iff_blockIdx_eq (i : Fin (n - 1)) :
    i ∈ parabolicSetOfBreaks n d ↔
      parabolicBlockIdx d hd0 (⟨i.val, by omega⟩ : Fin n) =
        parabolicBlockIdx d hd0 (⟨i.val + 1, by omega⟩ : Fin n) := by
  let x : Fin n := ⟨i.val, by omega⟩; let y : Fin n := ⟨i.val + 1, by omega⟩
  refine ⟨fun hi ↦ ?_, fun hblk r heq ↦ ?_⟩
  · set r := parabolicBlockIdx d hd0 x; symm; rw [parabolicBlockIdx_eq_iff hd hd0 hdn]
    have hxlo : d r.castSucc ≤ i.val := le_val_parabolicBlockIdx hd0 x
    have hxhi : i.val < d r.succ := val_lt_parabolicBlockIdx hd0 hdn x
    refine ⟨by change d r.castSucc ≤ i.val + 1; omega, by_contra fun hnot ↦ ?_⟩
    have heq : i.val + 1 = d r.succ := by change ¬ i.val + 1 < d r.succ at hnot; omega
    by_cases hlast : r.val = k
    · rw [show r.succ = Fin.last (k + 1) from Fin.ext (by simp [hlast]), hdn] at heq
      have := i.isLt; omega
    · exact hi ⟨r.val, by omega⟩ (by
        rwa [show r.succ = (⟨r.val, by omega⟩ : Fin k).succ.castSucc from Fin.ext rfl] at heq)
  · have h1 : parabolicBlockIdx d hd0 x = r.castSucc := (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr
      ⟨by have := hd (show r.castSucc.castSucc < r.succ.castSucc by simp [Fin.lt_def])
          change _ ≤ i.val; omega,
       by rw [show r.castSucc.succ = r.succ.castSucc from Fin.ext rfl]; change i.val < _; omega⟩
    have h2 : parabolicBlockIdx d hd0 y = r.succ := (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr
      ⟨by change _ ≤ i.val + 1; omega,
       by have := hd (show r.succ.castSucc < r.succ.succ by simp [Fin.lt_def])
          change i.val + 1 < _; omega⟩
    exact (Fin.castSucc_lt_succ (i := r)).ne (h1.symm.trans (hblk.trans h2))

private theorem parabolicLongestFun_lt_of_same_block {x y : Fin n}
    (hblock : parabolicBlockIdx d hd0 x = parabolicBlockIdx d hd0 y) (hxy : x < y) :
    parabolicLongestFun d hd hd0 hdn x < parabolicLongestFun d hd hd0 hdn y := by
  simp only [Fin.lt_def, parabolicLongestFun, hblock]
  have hlo := le_val_parabolicBlockIdx hd0 x; rw [hblock] at hlo; have : x.val < y.val := hxy; omega

private theorem parabolicLongestFun_gt_of_blockIdx_lt {x y : Fin n}
    (hblock : parabolicBlockIdx d hd0 x < parabolicBlockIdx d hd0 y) :
    parabolicLongestFun d hd hd0 hdn y < parabolicLongestFun d hd hd0 hdn x := by
  simp only [Fin.lt_def, parabolicLongestFun]
  have := hd.monotone (Fin.succ_le_castSucc_iff.mpr hblock)
  have := val_lt_parabolicBlockIdx hd0 hdn y; have := le_val_parabolicBlockIdx hd0 x
  have := le_val_parabolicBlockIdx hd0 y; have := d_le_n hd hdn (parabolicBlockIdx d hd0 x).succ
  have := d_le_n hd hdn (parabolicBlockIdx d hd0 y).succ; omega

private theorem parabolicLongestFun_injective :
    Function.Injective (parabolicLongestFun d hd hd0 hdn) := fun x y hxy ↦ by
  have hne : ∀ {a b : Fin n}, a < b →
      parabolicLongestFun d hd hd0 hdn a ≠ parabolicLongestFun d hd hd0 hdn b := fun hab ↦
    (parabolicBlockIdx_mono hd hd0 hdn hab.le).lt_or_eq.elim
      (fun h ↦ (parabolicLongestFun_gt_of_blockIdx_lt hd hd0 hdn h).ne')
      (fun h ↦ (parabolicLongestFun_lt_of_same_block hd hd0 hdn h hab).ne)
  rcases lt_trichotomy x y with h | rfl | h
  exacts [absurd hxy (hne h), rfl, absurd hxy.symm (hne h)]

end ParabolicBlockProps

/-- The **maximal minimal coset representative** `w_Θ` of `W^Θ` in `Equiv.Perm (Fin n)` for
`Θ = parabolicSetOfBreaks n d`: maps each block `[d r, d (r + 1))` strictly increasingly onto
`[n - d (r + 1), n - d r)`, reversing the order of blocks. -/
noncomputable def parabolicLongestPerm {n k : ℕ} (d : Fin (k + 2) → ℕ) (hd : StrictMono d)
    (hd0 : d 0 = 0) (hdn : d (Fin.last (k + 1)) = n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (parabolicLongestFun d hd hd0 hdn)
    (Finite.injective_iff_bijective.mp (parabolicLongestFun_injective hd hd0 hdn))

/-- Lower endpoint `d j` (first index of block `j`) for the `j`-th cover of `w_Θ`. -/
def parabolicCoverLowIdx {n k : ℕ} (d : Fin (k + 2) → ℕ) (hd : StrictMono d)
    (hdn : d (Fin.last (k + 1)) = n) (j : Fin k) : Fin n :=
  ⟨d j.castSucc.castSucc, (hd (by simp [Fin.lt_def])).trans_eq hdn⟩

/-- Upper endpoint `d (j + 2) - 1` (last index of block `j + 1`) for the `j`-th cover of `w_Θ`. -/
def parabolicCoverHighIdx {n k : ℕ} (d : Fin (k + 2) → ℕ) (hd : StrictMono d)
    (hdn : d (Fin.last (k + 1)) = n) (j : Fin k) : Fin n :=
  ⟨d j.succ.succ - 1, by
    have : 0 < d j.succ.succ := (Nat.zero_le (d 0)).trans_lt (hd (by simp [Fin.lt_def]))
    have : d j.succ.succ ≤ n := (hd.monotone (Fin.le_last _)).trans_eq hdn; omega⟩

section ParabolicCoverIndices

variable {n k : ℕ} {d : Fin (k + 2) → ℕ} (hd : StrictMono d) (hdn : d (Fin.last (k + 1)) = n)
include hd hdn

@[grind =] theorem parabolicCoverLowIdx_def (j : Fin k) :
    (parabolicCoverLowIdx d hd hdn j).val = d j.castSucc.castSucc := (rfl)

@[grind =] theorem parabolicCoverHighIdx_def (j : Fin k) :
    (parabolicCoverHighIdx d hd hdn j).val = d j.succ.succ - 1 := (rfl)

theorem parabolicCoverLowIdx_lt_highIdx (j : Fin k) :
    parabolicCoverLowIdx d hd hdn j < parabolicCoverHighIdx d hd hdn j := by
  rw [Fin.lt_def, parabolicCoverLowIdx_def, parabolicCoverHighIdx_def]
  have := hd (show j.castSucc.castSucc < j.succ.castSucc by simp [Fin.lt_def])
  have := hd (show j.succ.castSucc < j.succ.succ by simp [Fin.lt_def]); omega

/-- The transposition distance `(highIdx j) - (lowIdx j)` equals `d (j + 2) - d j - 1`. -/
theorem val_parabolicCoverHighIdx_sub_lowIdx (j : Fin k) :
    (parabolicCoverHighIdx d hd hdn j).val - (parabolicCoverLowIdx d hd hdn j).val =
      d j.succ.succ - d j.castSucc.castSucc - 1 := by
  rw [parabolicCoverHighIdx_def, parabolicCoverLowIdx_def]; omega

/-- All `k` canonical covers of `w_Θ` have odd swap distance iff all block lengths have the same
parity. -/
theorem forall_odd_parabolicCover_dist_iff_same_parity :
    (∀ j : Fin k, Odd ((parabolicCoverHighIdx d hd hdn j).val -
        (parabolicCoverLowIdx d hd hdn j).val)) ↔
      ∀ r₁ r₂ : Fin (k + 1),
        (d r₁.succ - d r₁.castSucc) % 2 = (d r₂.succ - d r₂.castSucc) % 2 := by
  have hadj : ∀ j : Fin k,
      Odd ((parabolicCoverHighIdx d hd hdn j).val - (parabolicCoverLowIdx d hd hdn j).val) ↔
        (d j.castSucc.succ - d j.castSucc.castSucc) % 2 =
          (d j.succ.succ - d j.succ.castSucc) % 2 := fun j ↦ by
    rw [val_parabolicCoverHighIdx_sub_lowIdx hd hdn j, Nat.odd_iff,
      show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
    have := hd (show j.castSucc.castSucc < j.succ.castSucc by simp [Fin.lt_def])
    have := hd (show j.succ.castSucc < j.succ.succ by simp [Fin.lt_def]); omega
  simp_rw [hadj]; refine ⟨fun h r₁ r₂ ↦ ?_, fun h j ↦ h j.castSucc j.succ⟩
  have hbase : ∀ (m : ℕ) (r : Fin (k + 1)), r.val = m → (d r.succ - d r.castSucc) % 2 =
      (d (0 : Fin (k + 1)).succ - d (0 : Fin (k + 1)).castSucc) % 2 := fun m ↦ by
    induction m with
    | zero => intro r hm; rw [show r = 0 from Fin.ext hm]
    | succ m ih =>
      intro r hm; let j : Fin k := ⟨m, by omega⟩
      rw [show r = j.succ from Fin.ext (by simp [j, hm]), ← h j]; exact ih j.castSucc rfl
  rw [hbase r₁.val r₁ rfl, hbase r₂.val r₂ rfl]

end ParabolicCoverIndices

section ParabolicLongestAPI

variable {n k : ℕ} {d : Fin (k + 2) → ℕ} (hd : StrictMono d) (hd0 : d 0 = 0)
  (hdn : d (Fin.last (k + 1)) = n)
include hd hd0 hdn

@[grind =] theorem parabolicLongestPerm_def (x : Fin n) :
    (parabolicLongestPerm d hd hd0 hdn x).val =
      n - d (parabolicBlockIdx d hd0 x).succ + (x.val - d (parabolicBlockIdx d hd0 x).castSucc) :=
  (rfl)

/-- Value of `parabolicLongestPerm` on an index `x` lying in block `r`. -/
theorem parabolicLongestPerm_apply_val_of_mem_block {x : Fin n} {r : Fin (k + 1)}
    (hlo : d r.castSucc ≤ x.val) (hhi : x.val < d r.succ) :
    (parabolicLongestPerm d hd hd0 hdn x).val = n - d r.succ + (x.val - d r.castSucc) := by
  rw [parabolicLongestPerm_def, (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr ⟨hlo, hhi⟩]

/-- For `x < y`, `parabolicLongestPerm` inverts `(x, y)` iff `x` and `y` lie in distinct blocks. -/
theorem parabolicLongestPerm_gt_iff_of_lt {x y : Fin n} (hxy : x < y) :
    parabolicLongestPerm d hd hd0 hdn y < parabolicLongestPerm d hd hd0 hdn x ↔
      parabolicBlockIdx d hd0 x < parabolicBlockIdx d hd0 y :=
  ⟨fun hgt ↦ (parabolicBlockIdx_mono hd hd0 hdn hxy.le).lt_or_eq.resolve_right fun heq ↦
    lt_asymm hgt (parabolicLongestFun_lt_of_same_block hd hd0 hdn heq hxy),
   parabolicLongestFun_gt_of_blockIdx_lt hd hd0 hdn⟩

/-- `parabolicLongestPerm` is a minimal coset representative for `parabolicSetOfBreaks n d`. -/
theorem isMinimalCosetRep_parabolicLongestPerm :
    (permCoxeterSystem n).IsMinimalCosetRep (parabolicSetOfBreaks n d)
      (parabolicLongestPerm d hd hd0 hdn) :=
  isMinimalCosetRep_permCoxeterSystem_iff.mpr fun i hi ↦
    parabolicLongestFun_lt_of_same_block hd hd0 hdn
      ((mem_parabolicSetOfBreaks_iff_blockIdx_eq hd hd0 hdn i).mp hi) (by simp [Fin.lt_def])

private theorem lt_of_isMinimalCosetRep_same_block {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (parabolicSetOfBreaks n d) w)
    {x y : Fin n} (hblock : parabolicBlockIdx d hd0 x = parabolicBlockIdx d hd0 y)
    (hxy : x < y) : w x < w y := by
  have hle : ∀ m : ℕ, ∀ a b : Fin n, b.val = a.val + m →
      parabolicBlockIdx d hd0 a = parabolicBlockIdx d hd0 b → w a ≤ w b := fun m ↦ by
    induction m with
    | zero => intro a b hab _; exact (congrArg w (Fin.ext (by omega))).le
    | succ m ih =>
      intro a b hab hblk; let i : Fin (n - 1) := ⟨a.val + m, by have := b.isLt; omega⟩
      let c : Fin n := ⟨i.val, by omega⟩
      have hb : (⟨i.val + 1, by omega⟩ : Fin n) = b := Fin.ext (by simp [i]; omega)
      have hc : parabolicBlockIdx d hd0 a = parabolicBlockIdx d hd0 c :=
        le_antisymm (parabolicBlockIdx_mono hd hd0 hdn (by simp [Fin.le_def, c, i]))
          (hblk ▸ parabolicBlockIdx_mono hd hd0 hdn (by simp [Fin.le_def, c, i]; omega))
      exact (ih a c rfl hc).trans (le_of_lt (by
        simpa [c, hb] using (isMinimalCosetRep_permCoxeterSystem_iff.mp hw i
          ((mem_parabolicSetOfBreaks_iff_blockIdx_eq hd hd0 hdn i).mpr
            (by rw [hb, ← hblk]; exact hc.symm)))))
  exact lt_of_le_of_ne (hle (y.val - x.val) x y (by have : x.val < y.val := hxy; omega) hblock)
    (w.injective.ne hxy.ne)

private theorem mem_parabolic_of_blockIdx_eq {p : Equiv.Perm (Fin n)}
    (hp : ∀ x : Fin n, parabolicBlockIdx d hd0 (p x) = parabolicBlockIdx d hd0 x) :
    p ∈ (permCoxeterSystem n).parabolic (parabolicSetOfBreaks n d) := by
  obtain ⟨m, hm⟩ : ∃ m, (permCoxeterSystem n).length p = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    rcases eq_or_ne p 1 with rfl | hne; · exact one_mem _
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one hne
    have hs1 : BraidGroup.strand i = ⟨i.val, by omega⟩ := Fin.ext (BraidGroup.val_strand i)
    have hs2 : BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (BraidGroup.val_strandSucc i)
    have hblk : parabolicBlockIdx d hd0 (⟨i.val, by omega⟩ : Fin n) =
        parabolicBlockIdx d hd0 (⟨i.val + 1, by omega⟩ : Fin n) := le_antisymm
      (parabolicBlockIdx_mono hd hd0 hdn (by simp [Fin.le_def]))
      (by simpa [hp, hs1, hs2] using
        parabolicBlockIdx_mono hd hd0 hdn (isRightDescent_permCoxeterSystem_iff.mp hi).le)
    have hps : ∀ x : Fin n, parabolicBlockIdx d hd0 ((p * (permCoxeterSystem n).simple i) x) =
        parabolicBlockIdx d hd0 x := fun x ↦ by
      rw [Equiv.Perm.mul_apply, hp, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
        hs1, hs2, Equiv.swap_apply_def]; split_ifs <;> simp_all
    simpa [mul_assoc] using mul_mem
      (ih _ (by have := (permCoxeterSystem n).isRightDescent_iff.mp hi; omega) hps rfl)
      ((permCoxeterSystem n).simple_mem_parabolic
        ((mem_parabolicSetOfBreaks_iff_blockIdx_eq hd hd0 hdn i).mpr hblk))

/-- `parabolicLongestPerm` equals `minimalCosetRep (parabolicSetOfBreaks n d) Fin.revPerm`. -/
theorem parabolicLongestPerm_eq_minimalCosetRep_revPerm :
    parabolicLongestPerm d hd hd0 hdn =
      (permCoxeterSystem n).minimalCosetRep (parabolicSetOfBreaks n d) Fin.revPerm := by
  rw [CoxeterSystem.eq_minimalCosetRep_iff]
  refine ⟨isMinimalCosetRep_parabolicLongestPerm hd hd0 hdn,
    mem_parabolic_of_blockIdx_eq hd hd0 hdn fun x ↦
      (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr ?_⟩
  rw [Equiv.Perm.mul_apply, show (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm by
    ext a; simp [Fin.revPerm], Fin.revPerm_apply, Fin.val_rev, parabolicLongestPerm_def]
  have := le_val_parabolicBlockIdx hd0 x; have := val_lt_parabolicBlockIdx hd0 hdn x
  have := d_le_n hd hdn (parabolicBlockIdx d hd0 x).succ; omega

/-- `parabolicLongestPerm` is the Bruhat-greatest element of `W^Θ`. -/
theorem bruhatLE_parabolicLongestPerm_of_isMinimalCosetRep {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (parabolicSetOfBreaks n d) w) :
    (permCoxeterSystem n).BruhatLE w (parabolicLongestPerm d hd hd0 hdn) := by
  rw [parabolicLongestPerm_eq_minimalCosetRep_revPerm hd hd0 hdn,
    ← hw.minimalCosetRep_eq (permCoxeterSystem n)]
  exact ((isLongest_revPerm_permCoxeterSystem n).bruhatLE w).minimalCosetRep _

/-- `parabolicLongestPerm` maximizes Coxeter length over `W^Θ`. -/
theorem length_le_parabolicLongestPerm_of_isMinimalCosetRep {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (parabolicSetOfBreaks n d) w) :
    (permCoxeterSystem n).length w ≤
      (permCoxeterSystem n).length (parabolicLongestPerm d hd hd0 hdn) :=
  (bruhatLE_parabolicLongestPerm_of_isMinimalCosetRep hd hd0 hdn hw).length_le

/-! ### Exact classification of all covers of `parabolicLongestPerm` in `W^Θ` -/

private theorem parabolicBlockIdx_parabolicCoverLowIdx (j : Fin k) :
    parabolicBlockIdx d hd0 (parabolicCoverLowIdx d hd hdn j) = j.castSucc :=
  (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr ⟨le_rfl, hd (by simp [Fin.lt_def])⟩

private theorem parabolicBlockIdx_parabolicCoverHighIdx (j : Fin k) :
    parabolicBlockIdx d hd0 (parabolicCoverHighIdx d hd hdn j) = j.succ := by
  rw [parabolicBlockIdx_eq_iff hd hd0 hdn, parabolicCoverHighIdx_def]
  have := hd (show j.succ.castSucc < j.succ.succ by simp [Fin.lt_def]); omega

private theorem parabolicLongestPerm_highIdx_add_one_eq_lowIdx (j : Fin k) :
    (parabolicLongestPerm d hd hd0 hdn (parabolicCoverHighIdx d hd hdn j)).val + 1 =
      (parabolicLongestPerm d hd hd0 hdn (parabolicCoverLowIdx d hd hdn j)).val := by
  rw [parabolicLongestPerm_def, parabolicBlockIdx_parabolicCoverHighIdx hd hd0 hdn j,
    parabolicCoverHighIdx_def, parabolicLongestPerm_def,
    parabolicBlockIdx_parabolicCoverLowIdx hd hd0 hdn j, parabolicCoverLowIdx_def,
    show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
  have := hd (show j.succ.castSucc < j.succ.succ by simp [Fin.lt_def])
  have := d_le_n hd hdn j.succ.succ; omega

/-- Swapping `lowIdx j` and `highIdx j` in `parabolicLongestPerm` stays inside `W^Θ`. -/
theorem isMinimalCosetRep_parabolicLongestPerm_mul_swap (j : Fin k) :
    (permCoxeterSystem n).IsMinimalCosetRep (parabolicSetOfBreaks n d)
      (parabolicLongestPerm d hd hd0 hdn *
        Equiv.swap (parabolicCoverLowIdx d hd hdn j) (parabolicCoverHighIdx d hd hdn j)) := by
  rw [isMinimalCosetRep_permCoxeterSystem_iff]; intro i hi
  set wΘ := parabolicLongestPerm d hd hd0 hdn
  set a := parabolicCoverLowIdx d hd hdn j; set b := parabolicCoverHighIdx d hd hdn j
  let x : Fin n := ⟨i.val, by omega⟩; let y : Fin n := ⟨i.val + 1, by omega⟩
  have hxy : x < y := by simp [Fin.lt_def, x, y]
  have hblk : parabolicBlockIdx d hd0 x = parabolicBlockIdx d hd0 y :=
    (mem_parabolicSetOfBreaks_iff_blockIdx_eq hd hd0 hdn i).mp hi
  have hya : y ≠ a := fun h ↦ by
    have h1 := le_val_parabolicBlockIdx hd0 x
    rw [hblk, h, parabolicBlockIdx_parabolicCoverLowIdx hd hd0 hdn j] at h1
    have : y.val = d j.castSucc.castSucc := congrArg Fin.val h; have : x.val < y.val := hxy; omega
  have hxb : x ≠ b := fun h ↦ by
    have h1 := val_lt_parabolicBlockIdx hd0 hdn y
    rw [← hblk, h, parabolicBlockIdx_parabolicCoverHighIdx hd hd0 hdn j] at h1
    have : x.val = d j.succ.succ - 1 := congrArg Fin.val h; have : x.val < y.val := hxy; omega
  have hba : wΘ b < wΘ a := by
    rw [Fin.lt_def]
    have : (wΘ b).val + 1 = (wΘ a).val :=
      parabolicLongestPerm_highIdx_add_one_eq_lowIdx hd hd0 hdn j; omega
  have hlt : wΘ x < wΘ y := parabolicLongestFun_lt_of_same_block hd hd0 hdn hblk hxy
  change wΘ (Equiv.swap a b x) < wΘ (Equiv.swap a b y)
  by_cases hxa : x = a
  · have hyb : y ≠ b := fun h ↦ (Fin.castSucc_lt_succ (i := j)).ne <| by
      rwa [hxa, h, parabolicBlockIdx_parabolicCoverLowIdx hd hd0 hdn j,
        parabolicBlockIdx_parabolicCoverHighIdx hd hd0 hdn j] at hblk
    rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
    exact hba.trans (hxa ▸ hlt)
  · by_cases hyb : y = b
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hyb, Equiv.swap_apply_right]
      exact (hyb ▸ hlt).trans hba
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hlt

/-- For every `j : Fin k`, `w_Θ * Equiv.swap (lowIdx j) (highIdx j)` is covered by `w_Θ` in
`W^Θ`. -/
theorem minimalCosetRepCovBy_parabolicLongestPerm_swap (j : Fin k) :
    (permCoxeterSystem n).MinimalCosetRepCovBy (parabolicSetOfBreaks n d)
      (parabolicLongestPerm d hd hd0 hdn *
        Equiv.swap (parabolicCoverLowIdx d hd hdn j) (parabolicCoverHighIdx d hd hdn j))
      (parabolicLongestPerm d hd hd0 hdn) := by
  have h1 := parabolicLongestPerm_highIdx_add_one_eq_lowIdx hd hd0 hdn j
  refine permCoxeterSystem_minimalCosetRepCovBy_iff.mpr
    ⟨isMinimalCosetRep_parabolicLongestPerm_mul_swap hd hd0 hdn j,
     isMinimalCosetRep_parabolicLongestPerm hd hd0 hdn,
     parabolicCoverLowIdx d hd hdn j, parabolicCoverHighIdx d hd hdn j,
     parabolicCoverLowIdx_lt_highIdx hd hdn j, by simp [mul_assoc],
     by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def]
        omega,
     fun c _ _ ⟨ha, hb⟩ ↦ by
       simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
         Fin.lt_def] at ha hb; omega⟩

/-- **Exact characterization of covers of `parabolicLongestPerm` in `W^Θ`**: `w'` is covered by
`w_Θ` in `W^Θ` iff `w' = w_Θ * Equiv.swap (lowIdx j) (highIdx j)` for some `j : Fin k`. -/
theorem minimalCosetRepCovBy_parabolicLongestPerm_iff {w' : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).MinimalCosetRepCovBy (parabolicSetOfBreaks n d) w'
        (parabolicLongestPerm d hd hd0 hdn) ↔
      ∃ j : Fin k, w' = parabolicLongestPerm d hd hd0 hdn *
        Equiv.swap (parabolicCoverLowIdx d hd hdn j) (parabolicCoverHighIdx d hd hdn j) := by
  refine ⟨fun hcov ↦ ?_,
    fun ⟨j, hj⟩ ↦ hj ▸ minimalCosetRepCovBy_parabolicLongestPerm_swap hd hd0 hdn j⟩
  set wΘ := parabolicLongestPerm d hd hd0 hdn; have hw' := hcov.isMinimalCosetRep_left
  obtain ⟨a, b, hab, rfl, hlt, hnobet⟩ :=
    permCoxeterSystem_bruhatCover_right_iff.mp ⟨hcov.bruhatLE, hcov.length_add_one_eq⟩
  set ra := parabolicBlockIdx d hd0 a; set rb := parabolicBlockIdx d hd0 b
  have hrarb : ra < rb := (parabolicLongestPerm_gt_iff_of_lt hd hd0 hdn hab).mp hlt
  have ha_lo : d ra.castSucc ≤ a.val := le_val_parabolicBlockIdx hd0 a
  have hb_lo : d rb.castSucc ≤ b.val := le_val_parabolicBlockIdx hd0 b
  have hb_hi : b.val < d rb.succ := val_lt_parabolicBlockIdx hd0 hdn b
  have hblk_at (r : Fin (k + 1)) (h : d r.castSucc < n) :
      parabolicBlockIdx d hd0 ⟨d r.castSucc, h⟩ = r :=
    (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr ⟨le_rfl, hd (by simp [Fin.lt_def])⟩
  have ha_first : a.val = d ra.castSucc := by
    by_contra hne; let a' : Fin n := ⟨d ra.castSucc, lt_of_le_of_lt ha_lo a.isLt⟩
    have ha'lt : a' < a := by simp only [Fin.lt_def, a']; omega
    have ha'b : parabolicBlockIdx d hd0 a' = ra := hblk_at ra _
    have hm := lt_of_isMinimalCosetRep_same_block hd hd0 hdn hw' ha'b ha'lt
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha'lt.ne (ha'lt.trans hab).ne,
      Equiv.swap_apply_left] at hm
    exact lt_asymm hm (parabolicLongestFun_gt_of_blockIdx_lt hd hd0 hdn (ha'b.symm ▸ hrarb))
  have hb_last : b.val = d rb.succ - 1 := by
    by_contra hne; have hle := d_le_n hd hdn rb.succ
    let b' : Fin n := ⟨d rb.succ - 1, by omega⟩
    have hblt : b < b' := by simp only [Fin.lt_def, b']; omega
    have hb'b : parabolicBlockIdx d hd0 b' = rb := (parabolicBlockIdx_eq_iff hd hd0 hdn).mpr
      (by change d rb.castSucc ≤ d rb.succ - 1 ∧ d rb.succ - 1 < d rb.succ; omega)
    have hm := lt_of_isMinimalCosetRep_same_block hd hd0 hdn hw' hb'b.symm hblt
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (hab.trans hblt).ne' hblt.ne'] at hm
    exact lt_asymm hm (parabolicLongestFun_gt_of_blockIdx_lt hd hd0 hdn (hb'b.symm ▸ hrarb))
  have hradj : rb.val = ra.val + 1 := by
    have : ra.val + 1 ≤ rb.val := hrarb; by_contra hne
    let rc : Fin (k + 1) := ⟨ra.val + 1, by omega⟩
    let c : Fin n := ⟨d rc.castSucc, (hd (by simp [Fin.lt_def, rc]; omega)).trans_eq hdn⟩
    have hcb' : parabolicBlockIdx d hd0 c = rc := hblk_at rc _
    have h1 : rc < rb := by simp [Fin.lt_def, rc]; omega
    have h2 : ra < rc := by simp [Fin.lt_def, rc]
    exact hnobet c (by rw [Fin.lt_def, ha_first]; exact hd (by simp [Fin.lt_def, rc]))
      (by rw [Fin.lt_def]; have := hd (show rc.castSucc < rb.castSucc from h1)
          change d rc.castSucc < b.val; omega)
      ⟨parabolicLongestFun_gt_of_blockIdx_lt hd hd0 hdn (hcb'.symm ▸ h1),
       parabolicLongestFun_gt_of_blockIdx_lt hd hd0 hdn (hcb'.symm ▸ h2)⟩
  let j : Fin k := ⟨ra.val, by omega⟩
  exact ⟨j, by rw [show a = parabolicCoverLowIdx d hd hdn j from Fin.ext (by rw [ha_first]; rfl),
    show b = parabolicCoverHighIdx d hd hdn j from Fin.ext (by
      rw [hb_last, parabolicCoverHighIdx_def]; congr 2; exact Fin.ext (by simp [j]; omega))]⟩

/-- Every cover of `parabolicLongestPerm` in `W^Θ` corresponds to a unique `j : Fin k`. -/
theorem existsUnique_minimalCosetRepCovBy_parabolicLongestPerm {w' : Equiv.Perm (Fin n)}
    (hcov : (permCoxeterSystem n).MinimalCosetRepCovBy (parabolicSetOfBreaks n d) w'
      (parabolicLongestPerm d hd hd0 hdn)) :
    ∃! j : Fin k, w' = parabolicLongestPerm d hd hd0 hdn *
      Equiv.swap (parabolicCoverLowIdx d hd hdn j) (parabolicCoverHighIdx d hd hdn j) := by
  obtain ⟨j, hj⟩ := (minimalCosetRepCovBy_parabolicLongestPerm_iff hd hd0 hdn).mp hcov
  refine ⟨j, hj, fun j' hj' ↦ Fin.ext (by
    simpa [Fin.ext_iff] using hd.injective (congrArg Fin.val
      (eq_of_mul_swap_eq_mul_swap (parabolicCoverLowIdx_lt_highIdx hd hdn j')
        (parabolicCoverLowIdx_lt_highIdx hd hdn j) (hj'.symm.trans hj)).1))⟩

/-- Every cover `w' ⋖ w_Θ` in `W^Θ` has odd right-transposition distance `j - i` iff all block
lengths `d (r + 1) - d r` share the same parity. -/
theorem forall_cover_parabolicLongestPerm_odd_dist_iff_same_parity :
    (∀ w' : Equiv.Perm (Fin n),
        (permCoxeterSystem n).MinimalCosetRepCovBy (parabolicSetOfBreaks n d) w'
          (parabolicLongestPerm d hd hd0 hdn) →
        ∀ i j : Fin n, i < j →
          parabolicLongestPerm d hd hd0 hdn = w' * Equiv.swap i j → Odd (j.val - i.val)) ↔
      ∀ r₁ r₂ : Fin (k + 1),
        (d r₁.succ - d r₁.castSucc) % 2 = (d r₂.succ - d r₂.castSucc) % 2 := by
  rw [← forall_odd_parabolicCover_dist_iff_same_parity hd hdn]
  refine ⟨fun h j ↦ h _ (minimalCosetRepCovBy_parabolicLongestPerm_swap hd hd0 hdn j) _ _
    (parabolicCoverLowIdx_lt_highIdx hd hdn j) (by simp [mul_assoc]),
    fun h w' hcov a b hab hswap ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (minimalCosetRepCovBy_parabolicLongestPerm_iff hd hd0 hdn).mp hcov
  have hsw := (swap_eq_swap_iff_of_lt hab (parabolicCoverLowIdx_lt_highIdx hd hdn j)).mp
    (by simpa [mul_assoc] using congrArg (· * Equiv.swap a b) hswap)
  rcases hsw with ⟨rfl, rfl⟩; exact h j

end ParabolicLongestAPI

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Positive and negative Bruhat cover witnesses on `S₃`. -/
private theorem minimalCosetRepCovBy_empty_fin_three_witness :
    (permCoxeterSystem 3).MinimalCosetRepCovBy ∅ (Equiv.swap (0 : Fin 3) 1)
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) ∧
      ¬ (permCoxeterSystem 3).MinimalCosetRepCovBy ∅ (1 : Equiv.Perm (Fin 3))
        (Equiv.swap (0 : Fin 3) 2) := by
  refine ⟨permCoxeterSystem_minimalCosetRepCovBy_empty_iff.mpr
      ⟨0, 2, by decide, rfl, by decide, fun k _ _ ↦ by fin_cases k <;> decide⟩, ?_⟩
  rw [permCoxeterSystem_minimalCosetRepCovBy_empty_iff]; rintro ⟨i, j, hij, hswap, -, hnobet⟩
  rcases (swap_eq_swap_iff_of_lt hij (show (0 : Fin 3) < 2 by decide)).mp
    (by simpa using hswap.symm) with ⟨rfl, rfl⟩
  exact hnobet 1 (by decide) (by decide) ⟨by decide, by decide⟩

/-- Type-`A₂` root-height and coroot-height witness for `Equiv.swap (0 : Fin 3) 2`. -/
theorem DynkinType.height_typeA_two_swap_zero_two :
    let α := TauCeti.DynkinType.typeAIndexEquiv 2 ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩
    TauCeti.DynkinType.typeAWeylGroupEquiv 2
        (RootPairing.weylGroup.ofIdx (TauCeti.DynkinType.typeASimplyConnectedRootDatum 2) α) =
        Equiv.swap (0 : Fin 3) 2 ∧
      (TauCeti.DynkinType.typeASimplyConnectedBase 2).height α = 2 ∧
      (TauCeti.DynkinType.typeASimplyConnectedBase 2).flip.height α = 2 := by
  have h := DynkinType.typeAWeylGroupEquiv_swap_height_bridge (m := 2)
    (show (0 : Fin 3) < 2 by decide)
  exact ⟨h.1, by simpa using h.2.2.1, by simpa using h.2.2.2⟩

/-- Opposite-parity witness on `Fin 3` (`d = ![0, 1, 3]`, block lengths `1, 2`). -/
private theorem parabolicLongestPerm_fin_three_opposite_parity_witness :
    let d : Fin 3 → ℕ := ![0, 1, 3]
    have hd : StrictMono d := Fin.strictMono_iff_lt_succ.mpr (by decide)
    have hdn : d (Fin.last 2) = 3 := rfl
    (parabolicCoverHighIdx d hd hdn 0).val - (parabolicCoverLowIdx d hd hdn 0).val = 2 ∧
      ¬ (∀ r₁ r₂ : Fin 2,
        (d r₁.succ - d r₁.castSucc) % 2 = (d r₂.succ - d r₂.castSucc) % 2) := by
  intro d hd hdn
  exact ⟨by rw [val_parabolicCoverHighIdx_sub_lowIdx hd hdn 0]; decide, fun h ↦ by
    have := h 0 1; simp [d] at this⟩

/-- Same-parity and mixed-parity witnesses on `Fin 4`: `d = ![0, 2, 4]` (lengths `2, 2`) has all
covers of odd swap distance `3`; `d = ![0, 1, 2, 4]` (lengths `1, 1, 2`) has swap distances `1` and
`2`, refuting uniform odd swap distance. -/
private theorem parabolicLongestPerm_fin_four_parity_witness :
    (let d : Fin 3 → ℕ := ![0, 2, 4]
      have hd : StrictMono d := Fin.strictMono_iff_lt_succ.mpr (by decide)
      have hd0 : d 0 = 0 := rfl; have hdn : d (Fin.last 2) = 4 := rfl
      (parabolicCoverHighIdx d hd hdn 0).val - (parabolicCoverLowIdx d hd hdn 0).val = 3 ∧
        ∀ w' : Equiv.Perm (Fin 4), (permCoxeterSystem 4).MinimalCosetRepCovBy
          (parabolicSetOfBreaks 4 d) w' (parabolicLongestPerm d hd hd0 hdn) →
          ∀ i j : Fin 4, i < j → parabolicLongestPerm d hd hd0 hdn = w' * Equiv.swap i j →
            Odd (j.val - i.val)) ∧
    (let d : Fin 4 → ℕ := ![0, 1, 2, 4]
      have hd : StrictMono d := Fin.strictMono_iff_lt_succ.mpr (by decide)
      have hd0 : d 0 = 0 := rfl; have hdn : d (Fin.last 3) = 4 := rfl
      (parabolicCoverHighIdx d hd hdn 0).val - (parabolicCoverLowIdx d hd hdn 0).val = 1 ∧
        (parabolicCoverHighIdx d hd hdn 1).val - (parabolicCoverLowIdx d hd hdn 1).val = 2 ∧
        ¬ (∀ w' : Equiv.Perm (Fin 4), (permCoxeterSystem 4).MinimalCosetRepCovBy
            (parabolicSetOfBreaks 4 d) w' (parabolicLongestPerm d hd hd0 hdn) →
            ∀ i j : Fin 4, i < j → parabolicLongestPerm d hd hd0 hdn = w' * Equiv.swap i j →
              Odd (j.val - i.val))) := by
  constructor
  · intro d hd hd0 hdn
    refine ⟨by rw [val_parabolicCoverHighIdx_sub_lowIdx hd hdn 0]; decide, ?_⟩
    rw [forall_cover_parabolicLongestPerm_odd_dist_iff_same_parity hd hd0 hdn]
    intro r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> decide
  · intro d hd hd0 hdn
    refine ⟨by rw [val_parabolicCoverHighIdx_sub_lowIdx hd hdn 0]; decide,
      by rw [val_parabolicCoverHighIdx_sub_lowIdx hd hdn 1]; decide, ?_⟩
    rw [forall_cover_parabolicLongestPerm_odd_dist_iff_same_parity hd hd0 hdn]
    intro h; have := h 0 2; simp [d] at this

end Witnesses

end PaperLib.GroupTheory.Perm
