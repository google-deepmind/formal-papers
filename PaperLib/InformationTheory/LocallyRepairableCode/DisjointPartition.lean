module

public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import PaperLib.InformationTheory.LocallyRepairableCode.InfoLocality
public import Mathlib.Algebra.IsPrimePow

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Disjoint Repair-Group Partitions for Optimal All-Symbol $(r, \delta)_a$ Codes

This module defines `InformationTheory.smallestPrimePowerAbove` (the smallest prime power $\ge x$),
bridges Singleton-optimal $(r, 2)_a$ all-symbol locality with `TauCeti.IsOptimalLRC`, provides
zero-extension and local-subcode dimension helpers, and proves that any optimal $(r, \delta)_a$
linear code with $r \ge 1$, $\delta \ge 2$, $n = m(r + \delta - 1)$, $k = u r$, $u \ge 2$, and
$m \ge u + 1$ admits a partition of its coordinates into $m$ pairwise disjoint
$(r, \delta)$-local repair groups of cardinality $r + \delta - 1$.

## Main declarations

* `InformationTheory.smallestPrimePowerAbove`,
  `InformationTheory.isPrimePow_smallestPrimePowerAbove`,
  `InformationTheory.le_smallestPrimePowerAbove`,
  `InformationTheory.smallestPrimePowerAbove_le_iff`,
  `InformationTheory.smallestPrimePowerAbove_mono`,
  `InformationTheory.isPrimePow_card_finiteField`: smallest prime power above a real threshold and
  its order-theoretic characterization.
* `InformationTheory.hasBoundedLocality_of_hasAllSymbolLocality`,
  `InformationTheory.isOptimalLRC_iff_isOptimalAllSymbolLocalCode`: equivalence between
  Singleton-optimal single-erasure LRCs and optimal $(r, 2)_a$ all-symbol local codes.
* `InformationTheory.extendZero`, `InformationTheory.mem_map_extendZero_puncture_iff`,
  `InformationTheory.finrank_iSup_of_pairwiseDisjoint_support`: zero-extension of punctured subcodes
  and direct-sum dimension of support-disjoint local parity subcodes.
* `InformationTheory.exists_disjoint_repair_partition_of_isOptimalAllSymbolLocalCode`: disjoint
  repair-group partition for divisible-parameter optimal $(r, \delta)_a$ codes.

## References

* Yuan Gao, Siman Yang, *Some results on locally repairable codes with minimum distance $7$ and
  locality $2$*, arXiv:2207.02994 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace InformationTheory

/-! ### 1. Smallest Prime Power Above a Real Threshold -/

section PrimePowerAbove

/-- Existence of a prime power at least `x : ℝ`. -/
theorem exists_isPrimePow_ge (x : ℝ) :
    ∃ N : ℕ, IsPrimePow N ∧ x ≤ (N : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ⌈x⌉₊
  exact ⟨p, hp_prime.isPrimePow, (Nat.le_ceil x).trans (by exact_mod_cast hp_ge)⟩

/-- The smallest prime power `N : ℕ` (`IsPrimePow N`) satisfying `x ≤ (N : ℝ)`. -/
noncomputable def smallestPrimePowerAbove (x : ℝ) : ℕ :=
  Nat.find (exists_isPrimePow_ge x)

/-- Definitional unfolding of `InformationTheory.smallestPrimePowerAbove`. -/
theorem smallestPrimePowerAbove_def (x : ℝ) :
    smallestPrimePowerAbove x = Nat.find (exists_isPrimePow_ge x) := by
  unfold smallestPrimePowerAbove
  rfl

/-- `smallestPrimePowerAbove x` is a prime power for every `x : ℝ`. -/
theorem isPrimePow_smallestPrimePowerAbove (x : ℝ) :
    IsPrimePow (smallestPrimePowerAbove x) := by
  rw [smallestPrimePowerAbove_def]
  exact (Nat.find_spec (exists_isPrimePow_ge x)).1

/-- `smallestPrimePowerAbove x` is at least `x`. -/
theorem le_smallestPrimePowerAbove (x : ℝ) :
    x ≤ (smallestPrimePowerAbove x : ℝ) := by
  rw [smallestPrimePowerAbove_def]
  exact (Nat.find_spec (exists_isPrimePow_ge x)).2

/-- For any prime power `q`, `smallestPrimePowerAbove x ≤ q` if and only if `x ≤ (q : ℝ)`. -/
theorem smallestPrimePowerAbove_le_iff {x : ℝ} {q : ℕ} (hq : IsPrimePow q) :
    smallestPrimePowerAbove x ≤ q ↔ x ≤ (q : ℝ) := by
  rw [smallestPrimePowerAbove_def]
  constructor
  · intro hle
    exact (Nat.find_spec (exists_isPrimePow_ge x)).2.trans (Nat.cast_le.mpr hle)
  · intro hx
    exact Nat.find_min' (exists_isPrimePow_ge x) ⟨hq, hx⟩

/-- Monotonicity of `smallestPrimePowerAbove`. -/
theorem smallestPrimePowerAbove_mono {x y : ℝ} (hxy : x ≤ y) :
    smallestPrimePowerAbove x ≤ smallestPrimePowerAbove y :=
  (smallestPrimePowerAbove_le_iff (isPrimePow_smallestPrimePowerAbove y)).mpr
    (hxy.trans (le_smallestPrimePowerAbove y))

/-- The cardinality `Fintype.card F` of any finite field `F` is a prime power. -/
theorem isPrimePow_card_finiteField (F : Type*) [Field F] [Fintype F] :
    IsPrimePow (Fintype.card F) := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
  rw [hcard]
  exact hp.isPrimePow.pow n.pos.ne'

end PrimePowerAbove

/-! ### 2. Equivalence Between Optimal $(r, 2)_a$ Codes and `IsOptimalLRC` -/

section OptimalTwoBridge

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

omit [Fintype ι] in
/-- Every code with all-symbol locality `(r, 2)` has bounded dual-check locality `r`. -/
theorem hasBoundedLocality_of_hasAllSymbolLocality [Finite ι] {C : LinearCode F ι} {r : ℕ}
    (h : HasAllSymbolLocality C r 2) :
    HasBoundedLocality C r := by
  let _ := Fintype.ofFinite ι
  rw [hasBoundedLocality_iff]
  intro i
  obtain ⟨S, hiS, hcard, hdist⟩ := (hasCoordLocality_iff).mp ((hasAllSymbolLocality_iff).mp h i)
  have hsupp : subcodeSupport (localParitySubcode C (S : Set ι)) = (S : Set ι) :=
    subcodeSupport_localParitySubcode_eq (by decide : 2 ≤ 2) hdist
  have hi_supp : i ∈ subcodeSupport (localParitySubcode C (S : Set ι)) := by
    rw [hsupp]
    exact hiS
  obtain ⟨w, hw_loc, hwi⟩ := mem_subcodeSupport.mp hi_supp
  obtain ⟨hw_dual, hw0⟩ := mem_localParitySubcode.mp hw_loc
  have hsub : wordSupport w ⊆ S := fun j hj ↦ by
    by_contra hjS
    exact (mem_wordSupport.mp hj) (hw0 j hjS)
  have hwt : hammingNorm w ≤ r + 1 := by
    rw [← card_wordSupport]
    exact (Finset.card_le_card hsub).trans (by omega)
  exact ⟨w, hw_dual, hwt, hwi⟩

omit [Fintype ι] in
private lemma hasAllSymbolLocality_two_of_hasBoundedLocality_of_forall_ne_zero [Finite ι]
    {C : LinearCode F ι} {r : ℕ} (hbd : HasBoundedLocality C r)
    (hnz : ∀ i : ι, ∃ c ∈ C, c i ≠ 0) :
    HasAllSymbolLocality C r 2 := by
  let _ := Fintype.ofFinite ι
  rw [hasAllSymbolLocality_iff]
  rw [hasBoundedLocality_iff] at hbd
  intro i
  obtain ⟨w, hw_dual, hwt, hwi⟩ := hbd i
  let S : Finset ι := wordSupport w
  have hiS : i ∈ S := mem_wordSupport.mpr hwi
  have hScard : S.card ≤ r + 2 - 1 := by
    rw [card_wordSupport]
    omega
  rw [hasCoordLocality_iff]
  refine ⟨S, hiS, hScard, ?_⟩
  obtain ⟨c₀, hc₀C, hc₀i⟩ := hnz i
  have hpunc_ne : puncture C (S : Set ι) ≠ ⊥ := by
    intro hbot
    have hmem : (S : Set ι).domRestrict c₀ ∈ puncture C (S : Set ι) :=
      mem_puncture.mpr ⟨c₀, hc₀C, fun _ ↦ rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hc₀i (congrFun hmem ⟨i, hiS⟩)
  have hpunc_nt : (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).Nontrivial := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpunc_ne
    exact ⟨0, (puncture C (S : Set ι)).zero_mem, y, hy, hy0.symm⟩
  have hpos : 1 ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr hpunc_nt
  by_contra hlt2
  have hdist1 : (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist = 1 := by omega
  obtain ⟨y, hyP, hy0, hywt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist
      (E := (puncture C (S : Set ι)).toAddSubgroup)
      (fun h ↦ hpunc_ne (Submodule.toAddSubgroup_injective h))
  have hywt' : hammingNorm y =
      (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist := hywt
  rw [hdist1] at hywt'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ↥(S : Set ι), y j₀ ≠ 0 := Function.ne_iff.mp hy0
  have hsupp1 : wordSupport y = {j₀} := by
    have hsub : {j₀} ⊆ wordSupport y := Finset.singleton_subset_iff.mpr (mem_wordSupport.mpr hj₀)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_wordSupport, hywt']; simp)).symm
  obtain ⟨c, hcC, hcy⟩ := mem_puncture.mp hyP
  have hdot : c ⬝ᵥ w = 0 := (Submodule.mem_euclideanDual.mp hw_dual) c hcC
  have hsum : ∑ u : ι, c u * w u = ∑ j : ↥(S : Set ι), y j * w j.val := by
    have hsub : S ⊆ Finset.univ := Finset.subset_univ _
    have hs1 : ∑ u : ι, c u * w u = ∑ u ∈ S, c u * w u := by
      refine (Finset.sum_subset hsub fun u _ huS ↦ ?_).symm
      have huw : w u = 0 := by
        by_contra hne
        exact huS (mem_wordSupport.mpr hne)
      rw [huw, mul_zero]
    rw [hs1, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcy j]
  have hsingle : ∑ j : ↥(S : Set ι), y j * w j.val = y j₀ * w j₀.val := by
    refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j₀) hj)
    have hj_not : j ∉ wordSupport y := by rw [hsupp1]; exact Finset.notMem_singleton.mpr hj
    have hyj : y j = 0 := by
      by_contra hne
      exact hj_not (mem_wordSupport.mpr hne)
    rw [hyj, zero_mul]
  change ∑ u : ι, c u * w u = 0 at hdot
  rw [hsum, hsingle] at hdot
  have hwj₀ : w j₀.val ≠ 0 := mem_wordSupport.mp j₀.property
  exact hj₀ ((mul_eq_zero.mp hdot).resolve_right hwj₀)

private lemma puncture_compl_singleton_isOptimalLRC {C : LinearCode F ι} {r : ℕ}
    (hopt : IsOptimalLRC C r) {i₀ : ι} (hz : ∀ c ∈ C, c i₀ = 0) :
    False := by
  classical
  rcases (isOptimalLRC_def C r).mp hopt with ⟨hC, hr1, hloc, heq⟩
  have hbd : HasBoundedLocality C r := (C.hasBoundedLocality_iff_hasLocality r).mpr hloc
  let S : Set ι := {i₀}ᶜ
  let C' : LinearCode F S := puncture C S
  have hC'_ne : C' ≠ ⊥ := by
    intro hbot
    apply hC
    rw [eq_bot_iff]
    intro c hc
    ext i
    by_cases hi : i = i₀
    · subst hi; exact hz c hc
    · have hmem : S.domRestrict c ∈ C' := mem_puncture.mpr ⟨c, hc, fun _ ↦ rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact congrFun hmem ⟨i, hi⟩
  have hinj : ∀ c ∈ C, S.domRestrict c = 0 → c = 0 := by
    intro c hc h0
    ext i
    by_cases hi : i = i₀
    · subst hi; exact hz c hc
    · exact congrFun h0 ⟨i, hi⟩
  have hdim_eq : Module.finrank F C' = Module.finrank F C :=
    finrank_puncture_eq C S (fun c hc h0 ↦ hinj c hc (funext h0))
  have hdist_le : (C : Set (ι → F)).hammingMinDist ≤ (C' : Set (S → F)).hammingMinDist := by
    have hnt : (C' : Set (S → F)).Nontrivial := by
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC'_ne
      exact ⟨0, C'.zero_mem, y, hy, hy0.symm⟩
    obtain ⟨y, hyC', hy0, hywt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := C'.toAddSubgroup)
        (fun h ↦ hC'_ne (Submodule.toAddSubgroup_injective h))
    obtain ⟨c, hcC, hcy⟩ := mem_puncture.mp hyC'
    have hy_eq : y = S.domRestrict c := funext fun j ↦ (hcy j).symm
    subst hy_eq
    have hc0 : c ≠ 0 := fun h ↦ hy0 (by ext j; simp [h])
    have hnorm_eq : hammingNorm (S.domRestrict c) = hammingNorm c := by
      simp only [hammingNorm, Set.domRestrict_apply]
      have hcard : (Finset.univ.filter fun j : S ↦ c j.val ≠ 0).card =
          (Finset.univ.filter fun i : ι ↦ c i ≠ 0).card := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ?_)
        have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiS : i ∈ S := fun hEq ↦ hci (by rw [Set.mem_singleton_iff.mp hEq]; exact hz c hcC)
        exact ⟨⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, rfl⟩
      exact hcard
    change hammingNorm (S.domRestrict c) = (C' : Set (S → F)).hammingMinDist at hywt
    rw [← hywt, hnorm_eq]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hc0
  have hbd' : HasBoundedLocality C' r := by
    rw [hasBoundedLocality_iff] at hbd ⊢
    rintro ⟨i, hiS⟩
    obtain ⟨w, hw_dual, hwt, hwi⟩ := hbd i
    refine ⟨S.domRestrict w, ?_, ?_, hwi⟩
    · rw [Submodule.mem_euclideanDual]
      rintro y hyP
      obtain ⟨c, hcC, hcy⟩ := mem_puncture.mp hyP
      have hdot : c ⬝ᵥ w = 0 := (Submodule.mem_euclideanDual.mp hw_dual) c hcC
      have hsum : ∑ u : ι, c u * w u = ∑ j : S, y j * w j.val := by
        have hs1 : ∑ u : ι, c u * w u = ∑ u ∈ Finset.univ.erase i₀, c u * w u := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
          have hui : u = i₀ := by
            by_contra hne
            exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          subst hui
          rw [hz c hcC, zero_mul]
        rw [hs1]
        refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
          (fun u hu ↦ by simp [hcy ⟨u, (Finset.mem_erase.mp hu).1⟩])
      change ∑ j : S, y j * w j.val = 0
      rw [← hsum]
      exact hdot
    · refine le_trans ?_ hwt
      simp only [hammingNorm, Set.domRestrict_apply]
      refine Finset.card_le_card_of_injOn Subtype.val
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
  have hntC' : Nontrivial C' := Submodule.nontrivial_iff_ne_bot.mpr hC'_ne
  have hk' : 1 ≤ Module.finrank F C' := Module.finrank_pos
  have hbound' := hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality hk' hr1 hbd'
  have hcard_S : Fintype.card S + 1 = Fintype.card ι := by
    let eS : S ≃ Finset.univ.erase i₀ :=
      { toFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        invFun := fun u ↦ ⟨u.val, (Finset.mem_erase.mp u.property).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eS, Fintype.card_coe,
      Finset.card_erase_add_one (Finset.mem_univ i₀), Finset.card_univ]
  have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hceil_eq : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ =
      (Module.finrank F C + r - 1) / r :=
    ceil_rat_div_eq (Module.finrank F C) hr1
  rw [hceil_eq] at heq
  rw [hdim_eq] at hbound'
  omega

/-- **Equivalence between `IsOptimalLRC C r` and `IsOptimalAllSymbolLocalCode C r 2`**: a linear
code is a Singleton-optimal LRC of locality `r` if and only if it is an optimal `(r, 2)_a`
all-symbol local code. -/
theorem isOptimalLRC_iff_isOptimalAllSymbolLocalCode (C : LinearCode F ι) (r : ℕ) :
    IsOptimalLRC C r ↔ IsOptimalAllSymbolLocalCode C r 2 := by
  constructor
  · intro hopt
    have hnz : ∀ i : ι, ∃ c ∈ C, c i ≠ 0 := fun i ↦ by
      by_contra hno
      push Not at hno
      exact puncture_compl_singleton_isOptimalLRC hopt hno
    rcases (isOptimalLRC_def C r).mp hopt with ⟨hC, hr1, hloc, heq⟩
    have hbd : HasBoundedLocality C r := (C.hasBoundedLocality_iff_hasLocality r).mpr hloc
    have hall : HasAllSymbolLocality C r 2 :=
      hasAllSymbolLocality_two_of_hasBoundedLocality_of_forall_ne_zero hbd hnz
    refine (isOptimalAllSymbolLocalCode_iff).mpr ⟨hC, hall, ?_⟩
    have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
    have hmain := hammingMinDist_le_localityBound_of_hasInfoLocality hC hr1 (by decide)
      hall.hasInfoLocality
    have hk_le_n : Module.finrank F C ≤ Fintype.card ι := by
      simpa using Submodule.finrank_le (C : Submodule F (ι → F))
    have hd_pos : 1 ≤ (C : Set (ι → F)).hammingMinDist := by
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      exact Set.hammingMinDist_pos_iff.mpr ⟨0, C.zero_mem, y, hy, hy0.symm⟩
    have hm1 : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1 ≤
        Fintype.card ι - Module.finrank F C := by
      simpa using hmain.1
    rw [localityBound_two_eq _ _ _ hk1 hr1 hm1] at hmain ⊢
    have hmain_le := hmain.2
    omega
  · intro hopt2
    rcases (isOptimalAllSymbolLocalCode_iff).mp hopt2 with ⟨hC, hall, hd_eq⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      subst hr_eq
      obtain ⟨y, hyC, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
      obtain ⟨S, hiS, hScard, hdist⟩ :=
        (hasCoordLocality_iff).mp ((hasAllSymbolLocality_iff).mp hall i)
      have hS1 : S = {i} := by
        have hsub : {i} ⊆ S := Finset.singleton_subset_iff.mpr hiS
        simp only [zero_add] at hScard
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)).symm
      have hpunc_ne : puncture C (S : Set ι) ≠ ⊥ := by
        intro hbot
        have hmem : (S : Set ι).domRestrict y ∈ puncture C (S : Set ι) :=
          mem_puncture.mpr ⟨y, hyC, fun _ ↦ rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hi (congrFun hmem ⟨i, hiS⟩)
      have hle_card := finrank_add_hammingMinDist_le_card_add_one hpunc_ne
      have hcard_S : Fintype.card ↥(S : Set ι) = 1 := by simp [hS1]
      have hntP : Nontrivial (puncture C (S : Set ι)) :=
        Submodule.nontrivial_iff_ne_bot.mpr hpunc_ne
      have hpunc_pos : 1 ≤ Module.finrank F (puncture C (S : Set ι)) := Module.finrank_pos
      omega
    have hbd : HasBoundedLocality C r := hasBoundedLocality_of_hasAllSymbolLocality hall
    have hloc : HasLocality (C : Set (ι → F)) r := (C.hasBoundedLocality_iff_hasLocality r).mp hbd
    have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
    have hk_le_n : Module.finrank F C ≤ Fintype.card ι := by
      simpa using Submodule.finrank_le (C : Submodule F (ι → F))
    have hd_pos : 1 ≤ (C : Set (ι → F)).hammingMinDist := by
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      exact Set.hammingMinDist_pos_iff.mpr ⟨0, C.zero_mem, y, hy, hy0.symm⟩
    have hmain := hammingMinDist_le_localityBound_of_hasInfoLocality hC hr1 (by decide)
      hall.hasInfoLocality
    have hm1 : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1 ≤
        Fintype.card ι - Module.finrank F C := by
      simpa using hmain.1
    rw [localityBound_two_eq _ _ _ hk1 hr1 hm1] at hd_eq
    refine (isOptimalLRC_def C r).mpr ⟨hC, hr1, hloc, ?_⟩
    omega

end OptimalTwoBridge

/-! ### 3. Zero-Extension and Support-Disjoint Subcode Helpers -/

section SubcodeHelpers

section ExtendZeroBasic

variable {F ι : Type*} [Field F]

/-- Linear zero-extension map from a coordinate subset `S : Set ι` to `ι → F`. -/
noncomputable def extendZero (S : Set ι) : (S → F) →ₗ[F] (ι → F) where
  toFun y i :=
    let _ := Classical.propDecidable (i ∈ S)
    if h : i ∈ S then y ⟨i, h⟩ else 0
  map_add' y₁ y₂ := by
    classical
    ext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' c y := by
    classical
    ext i
    by_cases h : i ∈ S <;> simp [h]

/-- Definitional unfolding of `InformationTheory.extendZero`. -/
theorem extendZero_def (S : Set ι) :
    extendZero (F := F) S =
      { toFun := fun y i ↦
          let _ := Classical.propDecidable (i ∈ S)
          if h : i ∈ S then y ⟨i, h⟩ else 0
        map_add' := fun y₁ y₂ ↦ by classical ext i; by_cases h : i ∈ S <;> simp [h]
        map_smul' := fun c y ↦ by classical ext i; by_cases h : i ∈ S <;> simp [h] } := by
  rfl

/-- Coordinate evaluation of `extendZero`. -/
theorem extendZero_apply (S : Set ι) (y : S → F) (i : ι) :
    extendZero S y i =
      (let _ := Classical.propDecidable (i ∈ S); if h : i ∈ S then y ⟨i, h⟩ else 0) := by
  rfl

/-- Coordinate evaluation of `extendZero` on a coordinate in `S`. -/
@[simp]
theorem extendZero_apply_of_mem {S : Set ι} (y : S → F) {i : ι} (hi : i ∈ S) :
    extendZero S y i = y ⟨i, hi⟩ := by
  rw [extendZero_apply]
  split_ifs
  rfl

/-- Coordinate evaluation of `extendZero` outside `S`. -/
@[simp]
theorem extendZero_apply_of_notMem {S : Set ι} (y : S → F) {i : ι} (hi : i ∉ S) :
    extendZero S y i = 0 := by
  rw [extendZero_apply]
  split_ifs
  rfl

/-- Injectivity of `extendZero S`. -/
theorem extendZero_injective (S : Set ι) : Function.Injective (extendZero (F := F) S) := by
  intro y₁ y₂ h
  ext ⟨i, hi⟩
  have h1 := congrFun h i
  rwa [extendZero_apply_of_mem y₁ hi, extendZero_apply_of_mem y₂ hi] at h1

end ExtendZeroBasic

section ExtendZeroPuncture

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma extendZero_mem_localParitySubcode {C : LinearCode F ι} {S : Set ι}
    [Fintype S] {w : S → F} (hw : w ∈ Submodule.euclideanDual (puncture C S)) :
    extendZero S w ∈ localParitySubcode C S := by
  rw [mem_localParitySubcode]
  refine ⟨?_, fun j hj ↦ extendZero_apply_of_notMem w hj⟩
  rw [Submodule.mem_euclideanDual]
  intro c hc
  have hdot : (S.domRestrict c) ⬝ᵥ w = 0 :=
    (Submodule.mem_euclideanDual.mp hw) (S.domRestrict c) (mem_puncture.mpr ⟨c, hc, fun _ ↦ rfl⟩)
  let _ := Classical.propDecidable
  let Sfin : Finset ι := Finset.univ.filter (· ∈ S)
  have hsum : c ⬝ᵥ extendZero S w = (S.domRestrict c) ⬝ᵥ w := by
    simp only [dotProduct, Set.domRestrict_apply]
    have hs1 : ∑ i : ι, c i * extendZero S w i = ∑ i ∈ Sfin, c i * extendZero S w i := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
      have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [extendZero_apply_of_notMem w hiS, mul_zero]
    rw [hs1, ← Finset.sum_coe_sort Sfin]
    refine Fintype.sum_equiv
      ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
        fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun x ↦ ?_
    have hxS : x.val ∈ S := (Finset.mem_filter.mp x.property).2
    rw [extendZero_apply_of_mem w hxS]
    rfl
  change c ⬝ᵥ extendZero S w = 0
  rw [hsum, hdot]

/-- Characterization of `(puncture C S).map (extendZero S)` via support vanishing outside `S` and
orthogonality against `localParitySubcode C S`. -/
theorem mem_map_extendZero_puncture_iff {C : LinearCode F ι} {S : Set ι} {z : ι → F} :
    z ∈ (puncture C S).map (extendZero S) ↔
      (∀ i ∉ S, z i = 0) ∧ ∀ h ∈ localParitySubcode C S, z ⬝ᵥ h = 0 := by
  classical
  constructor
  · rintro ⟨y, hyP, rfl⟩
    obtain ⟨c, hcC, hcy⟩ := mem_puncture.mp hyP
    refine ⟨fun i hi ↦ extendZero_apply_of_notMem y hi, fun h hh ↦ ?_⟩
    rcases mem_localParitySubcode.mp hh with ⟨hh_dual, hh0⟩
    have hdot : c ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hh_dual) c hcC
    have hsum : extendZero S y ⬝ᵥ h = c ⬝ᵥ h := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · rw [extendZero_apply_of_mem y hi, hcy ⟨i, hi⟩]
      · rw [extendZero_apply_of_notMem y hi, hh0 i hi, zero_mul, mul_zero]
    change extendZero S y ⬝ᵥ h = 0
    rw [hsum, hdot]
  · rintro ⟨hz0, hz_orth⟩
    obtain ⟨_⟩ := nonempty_fintype S
    refine ⟨S.domRestrict z, ?_, ?_⟩
    · rw [← Submodule.euclideanDual_euclideanDual (puncture C S), SetLike.mem_coe,
        Submodule.mem_euclideanDual]
      intro w hw
      have hw_loc : extendZero S w ∈ localParitySubcode C S := extendZero_mem_localParitySubcode hw
      have hdot := hz_orth (extendZero S w) hw_loc
      let Sfin : Finset ι := Finset.univ.filter (· ∈ S)
      have hsum : w ⬝ᵥ S.domRestrict z = z ⬝ᵥ extendZero S w := by
        rw [dotProduct_comm]
        simp only [dotProduct, Set.domRestrict_apply]
        have hs1 : ∑ i : ι, z i * extendZero S w i = ∑ i ∈ Sfin, z i * extendZero S w i := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
          have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [extendZero_apply_of_notMem w hiS, mul_zero]
        rw [hs1, ← Finset.sum_coe_sort Sfin]
        refine (Fintype.sum_equiv
          ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
            fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun x ↦ ?_).symm
        have hxS : x.val ∈ S := (Finset.mem_filter.mp x.property).2
        rw [extendZero_apply_of_mem w hxS]
        rfl
      change w ⬝ᵥ S.domRestrict z = 0
      rw [hsum, hdot]
    · ext i
      by_cases hi : i ∈ S
      · rw [extendZero_apply_of_mem _ hi]
        rfl
      · rw [extendZero_apply_of_notMem _ hi, hz0 i hi]

end ExtendZeroPuncture

section SubcodeDim

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- Dimension of the zero-extended punctured subcode on `G` and of its subcode vanishing on an
`s`-element subset `Csub ⊆ G`. -/
theorem finrank_sub_block_subcode {C : LinearCode F ι} {G Csub : Finset ι} {r δ s : ℕ}
    (hδ1 : 1 ≤ δ) (hG_card : G.card = r + δ - 1)
    (hdist : δ ≤ (puncture C (G : Set ι) : Set (↥(G : Set ι) → F)).hammingMinDist)
    (hV_dim : Module.finrank F (localParitySubcode C (G : Set ι)) = δ - 1)
    (hCsub : Csub ⊆ G) (hCsub_card : Csub.card = s) (hsr : s ≤ r) :
    let K : Submodule F (ι → F) := (puncture C (G : Set ι)).map (extendZero (G : Set ι))
    let Ksub : Submodule F (ι → F) :=
      { carrier := {z ∈ K | ∀ i ∈ Csub, z i = 0}
        zero_mem' := ⟨K.zero_mem, fun _ _ ↦ rfl⟩
        add_mem' := fun ha hb ↦ ⟨K.add_mem ha.1 hb.1, fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
        smul_mem' := fun c _ ha ↦ ⟨K.smul_mem c ha.1, fun i hi ↦ by simp [ha.2 i hi]⟩ }
    Module.finrank F K = r ∧ Module.finrank F Ksub = r - s := by
  classical
  intro K Ksub
  have hpunc_dim : Module.finrank F (puncture C (G : Set ι)) = r := by
    have hdual := Submodule.finrank_add_finrank_euclideanDual (puncture C (G : Set ι))
    rw [euclideanDual_puncture (G : Set ι) C, ← finrank_localParitySubcode, hV_dim] at hdual
    have hcard_G : Fintype.card ↥(G : Set ι) = G.card := Fintype.card_coe G
    rw [hcard_G, hG_card] at hdual
    omega
  have hK_dim : Module.finrank F K = r := by
    have hK_eq : K =
        LinearMap.range ((extendZero (G : Set ι)).comp (puncture C (G : Set ι)).subtype) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    have hinj : Function.Injective
        ((extendZero (G : Set ι)).comp (puncture C (G : Set ι)).subtype) :=
      (extendZero_injective (G : Set ι)).comp Subtype.val_injective
    rw [hK_eq, LinearMap.finrank_range_of_inj hinj, hpunc_dim]
  refine ⟨hK_dim, ?_⟩
  let φ : K →ₗ[F] (Csub → F) :=
    { toFun := fun z i ↦ z.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_eq : Ksub = (LinearMap.ker φ).map K.subtype := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨hzK, hz0⟩
      refine ⟨z, hzK, ?_, rfl⟩
      ext i
      exact hz0 i.val i.property
    · rintro ⟨w, hwK, hw0, rfl⟩
      exact ⟨hwK, fun i hi ↦ congrFun hw0 ⟨i, hi⟩⟩
  have hge : r - s ≤ Module.finrank F Ksub := by
    rw [hker_eq, Submodule.finrank_map_subtype_eq]
    have hrn := φ.finrank_range_add_finrank_ker
    have hle : Module.finrank F (LinearMap.range φ) ≤ s := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hCsub_card]
    rw [hK_dim] at hrn
    omega
  have hrem_card : (G \ Csub).card = r + δ - 1 - s := by
    rw [Finset.card_sdiff_of_subset hCsub, hG_card, hCsub_card]
  have hr_sub_le : r - s ≤ (G \ Csub).card := by omega
  obtain ⟨Esub, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hr_sub_le
  let ψ : Ksub →ₗ[F] (Esub → F) :=
    { toFun := fun z i ↦ z.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz_ker
    rw [Submodule.mem_bot]
    apply Subtype.ext
    rcases z.property with ⟨hzK, hz_Csub⟩
    obtain ⟨y, hyP, hy_eq⟩ := hzK
    have hy_zero_on : ∀ j : ↥(G : Set ι), j.val ∈ Csub ∪ Esub → y j = 0 := by
      rintro ⟨jval, hjmem⟩ hj
      rcases Finset.mem_union.mp hj with hjC | hjE
      · have h1 := hz_Csub jval hjC
        rw [← hy_eq, extendZero_apply_of_mem y hjmem] at h1
        exact h1
      · have h1 := congrFun (LinearMap.mem_ker.mp hz_ker) ⟨jval, hjE⟩
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ← hy_eq,
          extendZero_apply_of_mem y hjmem] at h1
        exact h1
    have hy_supp : wordSupport y ⊆ Finset.univ.filter fun j : ↥(G : Set ι) ↦
        j.val ∉ Csub ∪ Esub := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun hmem ↦ (mem_wordSupport.mp hj) (hy_zero_on j hmem)⟩
    have hy_norm : hammingNorm y ≤ δ - 1 := by
      rw [← card_wordSupport]
      refine (Finset.card_le_card hy_supp).trans ?_
      have hdisj_CE : Disjoint Csub Esub :=
        Finset.disjoint_of_subset_right hE_sub Finset.sdiff_disjoint.symm
      have hCE_sub : Csub ∪ Esub ⊆ G := Finset.union_subset hCsub (hE_sub.trans Finset.sdiff_subset)
      have hCE_card : (Csub ∪ Esub).card = r := by
        rw [Finset.card_union_of_disjoint hdisj_CE, hCsub_card, hE_card]
        omega
      have hbij : (Finset.univ.filter fun j : ↥(G : Set ι) ↦ j.val ∉ Csub ∪ Esub).card =
          (G \ (Csub ∪ Esub)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ Finset.mem_sdiff.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_sdiff.mp hi).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩, rfl⟩)
      rw [hbij, Finset.card_sdiff_of_subset hCE_sub, hG_card, hCE_card]
      omega
    have hy0 : y = 0 := by
      by_contra hne
      have hmin := Set.hammingMinDist_le_hammingNorm (puncture C (G : Set ι)).zero_mem hyP hne
      omega
    rw [← hy_eq, hy0, map_zero]
    rfl
  have hle : Module.finrank F Ksub ≤ r - s := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hE_card] at h1
    exact h1
  omega

end SubcodeDim

section SupDimension

variable {F ι : Type*} [Field F] [Finite ι]

/-- Dimension of a finite supremum of subcodes with pairwise disjoint `subcodeSupport`s. -/
theorem finrank_iSup_of_pairwiseDisjoint_support {α : Type*} (A : Finset α)
    (V : α → LinearCode F ι)
    (hdisj : (A : Set α).PairwiseDisjoint fun a ↦ subcodeSupport (V a)) :
    Module.finrank F ↥(A.sup V) = ∑ a ∈ A, Module.finrank F (V a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty]
    exact finrank_bot F (ι → F)
  | @insert x s hx ih =>
    have hs_disj : (s : Set α).PairwiseDisjoint fun a ↦ subcodeSupport (V a) :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert x s))
    have hinf : V x ⊓ s.sup V = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨hyx, hys⟩
      ext i
      by_cases hix : i ∈ subcodeSupport (V x)
      · have his : i ∉ subcodeSupport (s.sup V) := by
          rw [subcodeSupport_finsetSup, Set.mem_iUnion₂]
          rintro ⟨a, ha, hia⟩
          have hne : x ≠ a := fun hEq ↦ hx (hEq ▸ ha)
          exact Set.disjoint_left.mp (hdisj (Finset.mem_insert_self x s)
            (Finset.mem_insert_of_mem ha) hne) hix hia
        by_contra hyi
        exact his (mem_subcodeSupport.mpr ⟨y, hys, hyi⟩)
      · by_contra hyi
        exact hix (mem_subcodeSupport.mpr ⟨y, hyx, hyi⟩)
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq (V x : Submodule F (ι → F)) (s.sup V)
    have hsup_eq : (insert x s).sup V = V x ⊔ s.sup V := by convert Finset.sup_insert
    rw [hsup_eq, Finset.sum_insert hx, ← ih hs_disj]
    rw [hinf, finrank_bot, add_zero] at hsi
    exact hsi

end SupDimension

end SubcodeHelpers

/-! ### 4. Disjoint Repair-Group Partition for Optimal $(r, \delta)_a$ Codes -/

section DisjointPartition

section PigeonholeHelper

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma card_add_finrank_le_max_ncard_support_gapNumber {C D : LinearCode F ι}
    (hD : D ≤ Submodule.euclideanDual C) :
    Module.finrank F C + Module.finrank F D ≤
      max ((subcodeSupport D).ncard)
        (gapNumber (Submodule.euclideanDual C) (Module.finrank F C)) := by
  classical
  let m : ℕ := Module.finrank F D
  let M : ℕ :=
    max ((subcodeSupport D).ncard) (gapNumber (Submodule.euclideanDual C) (Module.finrank F C))
  have hk_dual_eq :
      Module.finrank F C = Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hm_dual : m ≤ Module.finrank F (Submodule.euclideanDual C) := Submodule.finrank_mono hD
  let G : Finset ℕ := gapFinset (Submodule.euclideanDual C)
  let H : Finset ℕ := (Finset.Icc 1 m).image (generalizedHammingWeight (Submodule.euclideanDual C))
  have hG_sub : G ⊆ Finset.Icc 1 M := by
    intro g hg
    have hg1 : 1 ≤ g := (mem_gapFinset.mp hg).1
    dsimp only [G] at hg
    rw [← image_gapNumber_eq_gapFinset] at hg
    rcases Finset.mem_image.mp hg with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hj_le : gapNumber (Submodule.euclideanDual C) j ≤
        gapNumber (Submodule.euclideanDual C) (Module.finrank F C) := by
      rcases eq_or_lt_of_le (hj.2.trans hk_dual_eq.symm.le) with hjk | hlt
      · rw [hjk]
      · exact (gapNumber_strictMonoOn (Submodule.euclideanDual C) hj.1 hlt hk_dual_eq.le).le
    exact Finset.mem_Icc.mpr ⟨hg1, hj_le.trans (le_max_right _ _)⟩
  have hH_sub : H ⊆ Finset.Icc 1 M := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hd1 : 1 ≤ generalizedHammingWeight (Submodule.euclideanDual C) j :=
      one_le_generalizedHammingWeight (Submodule.euclideanDual C) hj.1 (hj.2.trans hm_dual)
    have hdm : generalizedHammingWeight (Submodule.euclideanDual C) j ≤
        generalizedHammingWeight (Submodule.euclideanDual C) m := by
      rcases eq_or_lt_of_le hj.2 with rfl | hlt
      · exact le_rfl
      · exact (generalizedHammingWeight_strictMonoOn (Submodule.euclideanDual C)
          hlt hm_dual).le
    have hm_supp : generalizedHammingWeight (Submodule.euclideanDual C) m ≤
        (subcodeSupport D).ncard :=
      generalizedHammingWeight_le_ncard_subcodeSupport hD rfl
    exact Finset.mem_Icc.mpr ⟨hd1, (hdm.trans hm_supp).trans (le_max_left _ _)⟩
  have hdisj : Disjoint G H := by
    rw [Finset.disjoint_left]
    intro x hxG hxH
    have hx_not := (mem_gapFinset.mp hxG).2.2
    rcases Finset.mem_image.mp hxH with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact hx_not (mem_ghwFinset.mpr ⟨j, hj.1, hj.2.trans hm_dual, rfl⟩)
  have hG_card : G.card = Module.finrank F C := by
    rw [card_gapFinset]
    exact hk_dual_eq.symm
  have hH_card : H.card = m := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (generalizedHammingWeight_strictMonoOn (Submodule.euclideanDual C)
          hlt (hj.2.trans hm_dual)).ne
      · rfl
      · exact absurd hij (generalizedHammingWeight_strictMonoOn (Submodule.euclideanDual C)
          hgt (hi.2.trans hm_dual)).ne'
  have hunion := Finset.card_le_card (Finset.union_subset hG_sub hH_sub)
  rw [Finset.card_union_of_disjoint hdisj, hG_card, hH_card, Nat.card_Icc] at hunion
  dsimp only [m, M] at hunion
  omega

end PigeonholeHelper

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- **Disjoint repair-group partition for optimal $(r, \delta)_a$ codes**: if `C : LinearCode F ι`
is an optimal `(r, δ)_a` code with `1 ≤ r`, `2 ≤ δ`, `Fintype.card ι = m * (r + δ - 1)`,
`Module.finrank F C = u * r`, `2 ≤ u`, and `u + 1 ≤ m`, then `ι` partitions into `m` pairwise
disjoint local repair groups `G : Fin m → Finset ι`, each of cardinality `r + δ - 1` with
`δ ≤ (puncture C (G t)).hammingMinDist` and `finrank F (localParitySubcode C (G t)) = δ - 1`. -/
theorem exists_disjoint_repair_partition_of_isOptimalAllSymbolLocalCode
    {C : LinearCode F ι} {r δ m u : ℕ} (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ)
    (hopt : IsOptimalAllSymbolLocalCode C r δ)
    (hn : Fintype.card ι = m * (r + δ - 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) (hm : u + 1 ≤ m) :
    ∃ G : Fin m → Finset ι,
      (∀ t : Fin m, (G t).card = r + δ - 1 ∧
        δ ≤ (puncture C (G t : Set ι) : Set (↥(G t : Set ι) → F)).hammingMinDist ∧
        Module.finrank F (localParitySubcode C (G t : Set ι)) = δ - 1) ∧
      (Set.univ : Set (Fin m)).PairwiseDisjoint G ∧
      ∀ i : ι, ∃ t : Fin m, i ∈ G t := by
  classical
  have hC : C ≠ ⊥ := hopt.ne_bot
  have hall : HasAllSymbolLocality C r δ := hopt.hasAllSymbolLocality
  have hd_eq : (C : Set (ι → F)).hammingMinDist =
      localityBound (Fintype.card ι) (Module.finrank F C) r δ := hopt.hammingMinDist_eq
  have hceil_u : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = u := by
    rw [hk, ceil_rat_div_eq (u * r) hr1]
    have h1 : u * r + r - 1 = r * u + (r - 1) := by ring_nf; omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hrδ : r + δ - 1 = r + (δ - 1) := by omega
  have hu_δ : u * (δ - 1) = (u - 1) * (δ - 1) + (δ - 1) := by
    calc
      u * (δ - 1) = (u - 1 + 1) * (δ - 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (u - 1) * (δ - 1) + (δ - 1) := by ring
  have hu_sum : u * r + u * (δ - 1) = u * (r + δ - 1) := by
    rw [hrδ, mul_add]
  have hgap_k : gapNumber (Submodule.euclideanDual C) (Module.finrank F C) =
      u * (r + δ - 1) - (δ - 1) := by
    have hgap := hammingMinDist_add_largest_gapNumber_euclideanDual hC
    rw [hd_eq, localityBound_def, hceil_u, hn, hk] at hgap
    have hmul_u : u * (r + δ - 1) = u * r + (u - 1) * (δ - 1) + (δ - 1) := by
      rw [hrδ, mul_add, hu_δ]
      ring
    have hle_m : u * (r + δ - 1) ≤ m * (r + δ - 1) := Nat.mul_le_mul_right _ (by omega)
    have hle1 : u * r ≤ m * (r + δ - 1) := by
      calc
        u * r ≤ u * r + (u - 1) * (δ - 1) := Nat.le_add_right _ _
        _ ≤ u * r + (u - 1) * (δ - 1) + (δ - 1) := Nat.le_add_right _ _
        _ = u * (r + δ - 1) := hmul_u.symm
        _ ≤ m * (r + δ - 1) := hle_m
    have hle2 : (u - 1) * (δ - 1) ≤ m * (r + δ - 1) - u * r + 1 := by
      zify [hle1] at hle_m ⊢
      linarith
    have hle3 : δ - 1 ≤ u * (r + δ - 1) := by
      rw [hmul_u]
      exact Nat.le_add_left _ _
    rw [hk]
    zify [hle1, hle2, hle3] at hgap ⊢
    linarith
  have hS_ex : ∀ i : ι, ∃ S : Finset ι, i ∈ S ∧ S.card ≤ r + δ - 1 ∧
      δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist :=
    fun i ↦ (hasCoordLocality_iff).mp ((hasAllSymbolLocality_iff).mp hall i)
  choose S hS using hS_ex
  let V : ι → LinearCode F ι := fun i ↦ localParitySubcode C (S i : Set ι)
  obtain ⟨I, _, hI⟩ := exists_isInformationSet C
  let K : Finset ι := I.toFinset
  have hKI : (K : Set ι) = I := Set.coe_toFinset I
  have hKcard : K.card = Module.finrank F C := by simpa [← hKI] using hI.ncard_eq_finrank
  have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hKcard, hk]; nlinarith)
  have hV_ge : ∀ i ∈ K, δ - 1 ≤ Module.finrank F (V i) := fun i hi ↦
    sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) (hS i).2.2
  obtain ⟨A, _, hA_indep, hA_card⟩ :=
    exists_isIndepLocalFamily_card_eq_maxIndepLocalCount hKne hV_ge
  have hu_le_A : u ≤ A.card := by
    rw [← hceil_u, hA_card]
    exact ceil_div_le_maxIndepLocalCount hI hKI (by rw [hk]; nlinarith) hr1 hδ2
      (fun i _ ↦ hS i)
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hu_le_A
  have hB_indep : IsIndepLocalFamily V δ B :=
    (isIndepLocalFamily_subset_and_card_mul_le hA_indep hBA).1
  have hB_dim : u * (δ - 1) ≤ Module.finrank F ↥(B.sup V) := by
    rw [← hBcard]
    exact (isIndepLocalFamily_subset_and_card_mul_le hA_indep hBA).2
  have hB_dual : B.sup V ≤ Submodule.euclideanDual C :=
    Finset.sup_le fun j _ ↦ localParitySubcode_le_euclideanDual C (S j : Set ι)
  have hpig_B := card_add_finrank_le_max_ncard_support_gapNumber hB_dual
  rw [hgap_k, hk] at hpig_B
  have hδ_le_u : δ - 1 ≤ u * (r + δ - 1) := by
    have hexp : u * (r + δ - 1) = u * r + (u - 1) * (δ - 1) + (δ - 1) := by
      rw [hrδ, mul_add, hu_δ]
      ring
    omega
  have hB_supp_eq : (B.biUnion S).card = u * (r + δ - 1) := by
    have hsub : subcodeSupport (B.sup V) = ((B.biUnion S : Finset ι) : Set ι) := by
      rw [subcodeSupport_finsetSup]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, exists_prop]
      exact exists_congr fun j ↦ and_congr_right fun _ ↦
        Set.ext_iff.mp (subcodeSupport_localParitySubcode_eq hδ2 (hS j).2.2) x
    rw [hsub, Set.ncard_coe_finset] at hpig_B
    have hcard_le : (B.biUnion S).card ≤ u * (r + δ - 1) := by
      calc
        (B.biUnion S).card ≤ ∑ j ∈ B, (S j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ B, (r + δ - 1) := Finset.sum_le_sum fun j _ ↦ (hS j).2.1
        _ = u * (r + δ - 1) := by simp [hBcard]
    rcases le_max_iff.mp hpig_B with hp1 | hp2 <;> omega
  have hB_disj : (B : Set ι).PairwiseDisjoint S := by
    have hsum_eq : (B.biUnion S).card = ∑ j ∈ B, (S j).card := by
      have h1 : ∑ j ∈ B, (S j).card ≤ u * (r + δ - 1) := by
        calc
          ∑ j ∈ B, (S j).card ≤ ∑ _j ∈ B, (r + δ - 1) :=
            Finset.sum_le_sum fun j _ ↦ (hS j).2.1
          _ = u * (r + δ - 1) := by simp [hBcard]
      have h2 : (B.biUnion S).card ≤ ∑ j ∈ B, (S j).card := Finset.card_biUnion_le
      omega
    have hdisj_fn : ∀ (s : Finset ι), (s.biUnion S).card = ∑ j ∈ s, (S j).card →
        (s : Set ι).PairwiseDisjoint S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s' hx ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hx]
        intro hcard_eq
        have hle1 : (S x ∪ s'.biUnion S).card ≤ (S x).card + (s'.biUnion S).card :=
          Finset.card_union_le _ _
        have hle2 : (s'.biUnion S).card ≤ ∑ j ∈ s', (S j).card := Finset.card_biUnion_le
        have hdisj_x : Disjoint (S x) (s'.biUnion S) := by
          have hinter : (S x ∩ s'.biUnion S).card = 0 := by
            have hci := Finset.card_union_add_card_inter (S x) (s'.biUnion S)
            omega
          exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨ih (by omega), fun y hy _ ↦ ?_⟩
        exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem S hy) hdisj_x
    exact hdisj_fn B hsum_eq
  have hB_card_each : ∀ j ∈ B, (S j).card = r + δ - 1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨j₀, hj₀B, hj₀_ne⟩
    have hj₀_lt : (S j₀).card < r + δ - 1 := lt_of_le_of_ne (hS j₀).2.1 hj₀_ne
    have hsum_lt : ∑ j ∈ B, (S j).card < ∑ _j ∈ B, (r + δ - 1) :=
      Finset.sum_lt_sum (fun j _ ↦ (hS j).2.1) ⟨j₀, hj₀B, hj₀_lt⟩
    rw [← Finset.card_biUnion hB_disj, Finset.sum_const, smul_eq_mul, hBcard] at hsum_lt
    omega
  obtain ⟨j₁, hj₁B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  let B₀ : Finset ι := B.erase j₁
  have hB₀_card : B₀.card = u - 1 := by rw [Finset.card_erase_of_mem hj₁B, hBcard]
  have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
  let ℱ₀ : Finset (Finset ι) := B₀.image S
  have hℱ₀_card : ℱ₀.card = u - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact hB₀_card
    · intro x hx y hy hxy
      by_contra hne
      have hdisj :=
        (hB_disj.subset (Finset.coe_subset.mpr (Finset.erase_subset j₁ B))) hx hy hne
      have hx_mem : x ∈ S x := (hS x).1
      exact Finset.disjoint_left.mp hdisj hx_mem (hxy ▸ hx_mem)
  have hℱ₀_good : ∀ g ∈ ℱ₀, g.card = r + δ - 1 ∧
      δ ≤ (puncture C (g : Set ι) : Set (↥(g : Set ι) → F)).hammingMinDist := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨j, hj, rfl⟩
    exact ⟨hB_card_each j (Finset.erase_subset j₁ B hj), (hS j).2.2⟩
  have hℱ₀_disj : (ℱ₀ : Set (Finset ι)).PairwiseDisjoint id := by
    intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_image.mp hg₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨x₂, hx₂, rfl⟩
    have hx12 : x₁ ≠ x₂ := fun hEq ↦ hne (congrArg S hEq)
    exact (hB_disj.subset (Finset.coe_subset.mpr (Finset.erase_subset j₁ B))) hx₁ hx₂ hx12
  have hu_rd : (u - 1) * (r + δ - 1) + (r + δ - 1) = u * (r + δ - 1) := by
    calc
      (u - 1) * (r + δ - 1) + (r + δ - 1) = (u - 1 + 1) * (r + δ - 1) := by ring
      _ = u * (r + δ - 1) := by rw [Nat.sub_add_cancel (by omega)]
  have hstep_disj : ∀ (𝒢 : Finset (Finset ι)), 𝒢.card = u - 1 →
      (∀ g ∈ 𝒢, g.card = r + δ - 1 ∧
        δ ≤ (puncture C (g : Set ι) : Set (↥(g : Set ι) → F)).hammingMinDist) →
      (𝒢 : Set (Finset ι)).PairwiseDisjoint id →
      ∀ y : ι, y ∉ 𝒢.biUnion id →
        Disjoint (S y) (𝒢.biUnion id) ∧ (S y).card = r + δ - 1 := by
    intro 𝒢 h𝒢_card h𝒢_good h𝒢_disj y hy_not
    let U𝒢 : Finset ι := 𝒢.biUnion id
    let W𝒢 : LinearCode F ι := 𝒢.sup fun g ↦ localParitySubcode C (g : Set ι)
    have hW𝒢_dual : W𝒢 ≤ Submodule.euclideanDual C :=
      Finset.sup_le fun g _ ↦ localParitySubcode_le_euclideanDual C (g : Set ι)
    have hW𝒢_supp : subcodeSupport W𝒢 = (U𝒢 : Set ι) := by
      rw [subcodeSupport_finsetSup]
      ext z
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, id_eq, exists_prop, U𝒢]
      exact exists_congr fun g ↦ and_congr_right fun hg ↦
        Set.ext_iff.mp (subcodeSupport_localParitySubcode_eq hδ2 (h𝒢_good g hg).2) z
    have hW𝒢_dim : (u - 1) * (δ - 1) ≤ Module.finrank F W𝒢 := by
      rw [finrank_iSup_of_pairwiseDisjoint_support]
      · calc
          (u - 1) * (δ - 1) = ∑ _g ∈ 𝒢, (δ - 1) := by simp [h𝒢_card]
          _ ≤ ∑ g ∈ 𝒢, Module.finrank F (localParitySubcode C (g : Set ι)) :=
            Finset.sum_le_sum fun g hg ↦
              sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) (h𝒢_good g hg).2
      · intro g₁ hg₁ g₂ hg₂ hne
        dsimp only [Function.onFun]
        rw [subcodeSupport_localParitySubcode_eq hδ2 (h𝒢_good g₁ hg₁).2,
          subcodeSupport_localParitySubcode_eq hδ2 (h𝒢_good g₂ hg₂).2]
        exact Finset.disjoint_coe.mpr (h𝒢_disj hg₁ hg₂ hne)
    have hU𝒢_card : U𝒢.card = (u - 1) * (r + δ - 1) := by
      rw [Finset.card_biUnion h𝒢_disj]
      have hcongr : ∑ g ∈ 𝒢, (id g).card = ∑ _g ∈ 𝒢, (r + δ - 1) :=
        Finset.sum_congr rfl fun g hg ↦ (h𝒢_good g hg).1
      rw [hcongr, Finset.sum_const, smul_eq_mul, h𝒢_card]
    let D : LinearCode F ι := W𝒢 ⊔ V y
    have hD_dual : D ≤ Submodule.euclideanDual C :=
      sup_le hW𝒢_dual (localParitySubcode_le_euclideanDual C (S y : Set ι))
    have hD_supp : subcodeSupport D = ((U𝒢 ∪ S y : Finset ι) : Set ι) := by
      rw [subcodeSupport_sup, hW𝒢_supp, subcodeSupport_localParitySubcode_eq hδ2 (hS y).2.2]
      ext z
      simp
    have hD_supp_card : (subcodeSupport D).ncard = (U𝒢 ∪ S y).card := by
      rw [hD_supp, Set.ncard_coe_finset]
    have hpig_D := card_add_finrank_le_max_ncard_support_gapNumber hD_dual
    rw [hgap_k, hk, hD_supp_card] at hpig_D
    have hW𝒢_le_D : Module.finrank F W𝒢 ≤ Module.finrank F D := Submodule.finrank_mono le_sup_left
    by_cases hinc : Module.finrank F D - Module.finrank F W𝒢 ≤ δ - 2
    · have hdiff : ((S y : Set ι) \ (U𝒢 : Set ι)).ncard ≤
          Module.finrank F D - Module.finrank F W𝒢 := by
        have h1 := ncard_diff_subcodeSupport_le_finrank_sup_sub hδ2 (hS y).2.2 W𝒢 hinc
        rwa [hW𝒢_supp] at h1
      have hy_diff : y ∈ S y \ U𝒢 := Finset.mem_sdiff.mpr ⟨(hS y).1, hy_not⟩
      have hdiff_pos : 1 ≤ (S y \ U𝒢).card := Finset.card_pos.mpr ⟨y, hy_diff⟩
      have hdiff_ncard : ((S y : Set ι) \ (U𝒢 : Set ι)).ncard = (S y \ U𝒢).card := by
        rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
      have hunion_le : (U𝒢 ∪ S y).card ≤ U𝒢.card + (S y \ U𝒢).card := by
        rw [← Finset.union_sdiff_self_eq_union]
        exact Finset.card_union_le U𝒢 (S y \ U𝒢)
      have hsub_le : (S y \ U𝒢).card ≤ (S y).card := Finset.card_le_card Finset.sdiff_subset
      rcases le_max_iff.mp hpig_D with hp1 | hp2 <;> omega
    · have hD_dim : u * (δ - 1) ≤ Module.finrank F D := by
        have : u * (δ - 1) = (u - 1) * (δ - 1) + (δ - 1) := hu_δ
        omega
      have hunion_le : (U𝒢 ∪ S y).card ≤ u * (r + δ - 1) := by
        calc
          (U𝒢 ∪ S y).card ≤ U𝒢.card + (S y).card := Finset.card_union_le _ _
          _ ≤ (u - 1) * (r + δ - 1) + (r + δ - 1) := Nat.add_le_add hU𝒢_card.le (hS y).2.1
          _ = u * (r + δ - 1) := hu_rd
      have hunion_ge : u * (r + δ - 1) ≤ (U𝒢 ∪ S y).card := by
        rcases le_max_iff.mp hpig_D with hp1 | hp2
        · have h1 : u * (r + δ - 1) ≤ u * r + Module.finrank F D := by
            rw [← hu_sum]
            exact Nat.add_le_add_left hD_dim _
          exact h1.trans hp1
        · have hmul_u : u * (r + δ - 1) = u * r + (u - 1) * (δ - 1) + (δ - 1) := by
            rw [hrδ, mul_add, hu_δ]
            ring
          omega
      have hunion_eq : (U𝒢 ∪ S y).card = U𝒢.card + (S y).card := by
        have h1 : (U𝒢 ∪ S y).card = u * (r + δ - 1) := le_antisymm hunion_le hunion_ge
        have h2 : U𝒢.card + (S y).card ≤ u * (r + δ - 1) := by
          calc
            U𝒢.card + (S y).card ≤ (u - 1) * (r + δ - 1) + (r + δ - 1) :=
              Nat.add_le_add hU𝒢_card.le (hS y).2.1
            _ = u * (r + δ - 1) := hu_rd
        have h3 : (U𝒢 ∪ S y).card ≤ U𝒢.card + (S y).card := Finset.card_union_le _ _
        omega
      have hdisj_y : Disjoint U𝒢 (S y) := by
        have hinter : (U𝒢 ∩ S y).card = 0 := by
          have hci := Finset.card_union_add_card_inter U𝒢 (S y)
          omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
      have hcard_y : (S y).card = r + δ - 1 := by
        have h1 : (U𝒢 ∪ S y).card = u * (r + δ - 1) := le_antisymm hunion_le hunion_ge
        omega
      exact ⟨hdisj_y.symm, hcard_y⟩
  let allFam : Finset (Finset (Finset ι)) :=
    (Finset.univ : Finset ι).powerset.powerset.filter fun ℱ ↦
      ℱ₀ ⊆ ℱ ∧
      (∀ g ∈ ℱ, g.card = r + δ - 1 ∧
        δ ≤ (puncture C (g : Set ι) : Set (↥(g : Set ι) → F)).hammingMinDist) ∧
      (ℱ : Set (Finset ι)).PairwiseDisjoint id
  have hℱ₀_mem : ℱ₀ ∈ allFam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun g _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ g)),
      Finset.Subset.refl ℱ₀, hℱ₀_good, hℱ₀_disj⟩
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_mem_eq_sup allFam ⟨ℱ₀, hℱ₀_mem⟩ Finset.card
  rcases Finset.mem_filter.mp hℱ_mem with ⟨_, hℱ₀_sub, hℱ_good, hℱ_disj⟩
  have hcov_all : ℱ.biUnion id = Finset.univ := by
    by_contra hne_univ
    have hnot_sub : ¬ (Finset.univ ⊆ ℱ.biUnion id) := fun hsub ↦
      hne_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    obtain ⟨y, _, hy_not⟩ := Finset.not_subset.mp hnot_sub
    have hy_card : (S y).card = r + δ - 1 := by
      have hy_not0 : y ∉ ℱ₀.biUnion id := fun hy0 ↦
        hy_not (Finset.biUnion_subset_biUnion_of_subset_left id hℱ₀_sub hy0)
      exact (hstep_disj ℱ₀ hℱ₀_card hℱ₀_good hℱ₀_disj y hy_not0).2
    have hy_disj_all : ∀ g ∈ ℱ, Disjoint (S y) g := by
      intro g hg
      by_cases hg0 : g ∈ ℱ₀
      · have hy_not0 : y ∉ ℱ₀.biUnion id := fun hy0 ↦
          hy_not (Finset.biUnion_subset_biUnion_of_subset_left id hℱ₀_sub hy0)
        have hdisj0 := (hstep_disj ℱ₀ hℱ₀_card hℱ₀_good hℱ₀_disj y hy_not0).1
        exact Finset.disjoint_of_subset_right
          (Finset.subset_biUnion_of_mem id hg0) hdisj0
      · obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < ℱ₀.card)
        let ℱ₁ : Finset (Finset ι) := insert g (ℱ₀.erase g₀)
        have hg_not_er : g ∉ ℱ₀.erase g₀ := fun hmem ↦ hg0 (Finset.erase_subset g₀ ℱ₀ hmem)
        have hℱ₁_card : ℱ₁.card = u - 1 := by
          rw [Finset.card_insert_of_notMem hg_not_er, Finset.card_erase_of_mem hg₀, hℱ₀_card]
          omega
        have hℱ₁_good : ∀ g' ∈ ℱ₁, g'.card = r + δ - 1 ∧
            δ ≤ (puncture C (g' : Set ι) : Set (↥(g' : Set ι) → F)).hammingMinDist := by
          intro g' hg'
          rcases Finset.mem_insert.mp hg' with hEq | hg'
          · rw [hEq]; exact hℱ_good g hg
          · exact hℱ₀_good g' (Finset.erase_subset g₀ ℱ₀ hg')
        have hℱ₁_disj : (ℱ₁ : Set (Finset ι)).PairwiseDisjoint id := by
          have hsub1 : ℱ₁ ⊆ ℱ := Finset.insert_subset hg
            ((Finset.erase_subset g₀ ℱ₀).trans hℱ₀_sub)
          exact hℱ_disj.subset (Finset.coe_subset.mpr hsub1)
        have hy_not1 : y ∉ ℱ₁.biUnion id := by
          have hsub1 : ℱ₁ ⊆ ℱ := Finset.insert_subset hg
            ((Finset.erase_subset g₀ ℱ₀).trans hℱ₀_sub)
          exact fun hy1 ↦ hy_not (Finset.biUnion_subset_biUnion_of_subset_left id hsub1 hy1)
        have hdisj1 := (hstep_disj ℱ₁ hℱ₁_card hℱ₁_good hℱ₁_disj y hy_not1).1
        exact Finset.disjoint_of_subset_right
          (Finset.subset_biUnion_of_mem id (Finset.mem_insert_self g _)) hdisj1
    have hy_not_mem : S y ∉ ℱ := by
      intro hmem
      have hdisj_self := hy_disj_all (S y) hmem
      exact Finset.disjoint_left.mp hdisj_self (hS y).1 (hS y).1
    let ℱ' : Finset (Finset ι) := insert (S y) ℱ
    have hℱ'_mem : ℱ' ∈ allFam := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun g _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ g)),
          hℱ₀_sub.trans (Finset.subset_insert (S y) ℱ), ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ⟨hy_card, (hS y).2.2⟩
        · exact hℱ_good g hg
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hℱ_disj, fun g hg _ ↦ hy_disj_all g hg⟩
    have hle_sup := Finset.le_sup (f := Finset.card) hℱ'_mem
    rw [hℱ_max, Finset.card_insert_of_notMem hy_not_mem] at hle_sup
    omega
  have hcard_ℱ : ℱ.card = m := by
    have htot : (ℱ.biUnion id).card = ℱ.card * (r + δ - 1) := by
      rw [Finset.card_biUnion hℱ_disj]
      have hcongr : ∑ g ∈ ℱ, (id g).card = ∑ _g ∈ ℱ, (r + δ - 1) :=
        Finset.sum_congr rfl fun g hg ↦ (hℱ_good g hg).1
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hcov_all, Finset.card_univ, hn] at htot
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r + δ - 1) htot.symm
  let eℱ : Fin m ≃ ℱ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_ℱ])).symm
  let G : Fin m → Finset ι := fun t ↦ (eℱ t).val
  have hG_disj' : (Set.univ : Set (Fin m)).PairwiseDisjoint G := by
    intro t₁ _ t₂ _ hne
    have hg_ne : G t₁ ≠ G t₂ := fun hEq ↦ hne (eℱ.injective (Subtype.ext hEq))
    exact hℱ_disj (eℱ t₁).property (eℱ t₂).property hg_ne
  refine ⟨G, fun t ↦ ?_, hG_disj', fun i ↦ ?_⟩
  · obtain ⟨hcard, hdist⟩ := hℱ_good (G t) (eℱ t).property
    refine ⟨hcard, hdist, ?_⟩
    have hle := sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) hdist
    have hge : Module.finrank F (localParitySubcode C (G t : Set ι)) ≤ δ - 1 := by
      have herase_card : u - 1 ≤ (Finset.univ.erase t).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq herase_card
      have htT : t ∉ T := fun hmem ↦ (Finset.mem_erase.mp (hT_sub hmem)).1 rfl
      let T' : Finset (Fin m) := insert t T
      have hT'_card : T'.card = u := by
        rw [Finset.card_insert_of_notMem htT, hT_card]
        omega
      let W : Fin m → LinearCode F ι := fun s ↦ localParitySubcode C (G s : Set ι)
      let D : LinearCode F ι := T'.sup W
      have hD_dual : D ≤ Submodule.euclideanDual C :=
        Finset.sup_le fun s _ ↦ localParitySubcode_le_euclideanDual C (G s : Set ι)
      have hD_supp : (subcodeSupport D).ncard = u * (r + δ - 1) := by
        have hsub : subcodeSupport D = ((T'.biUnion G : Finset ι) : Set ι) := by
          rw [subcodeSupport_finsetSup]
          ext x
          simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, exists_prop, W]
          exact exists_congr fun s ↦ and_congr_right fun _ ↦
            Set.ext_iff.mp (subcodeSupport_localParitySubcode_eq hδ2
              (hℱ_good (G s) (eℱ s).property).2) x
        rw [hsub, Set.ncard_coe_finset, Finset.card_biUnion (hG_disj'.subset (Set.subset_univ _))]
        have hcongr : ∑ s ∈ T', (G s).card = ∑ _s ∈ T', (r + δ - 1) :=
          Finset.sum_congr rfl fun s _ ↦ (hℱ_good (G s) (eℱ s).property).1
        rw [hcongr, Finset.sum_const, smul_eq_mul, hT'_card]
      have hD_dim : Module.finrank F (W t) + (u - 1) * (δ - 1) ≤ Module.finrank F D := by
        rw [finrank_iSup_of_pairwiseDisjoint_support]
        · rw [Finset.sum_insert htT]
          have hT_sum : (u - 1) * (δ - 1) ≤ ∑ s ∈ T, Module.finrank F (W s) := by
            calc
              (u - 1) * (δ - 1) = ∑ _s ∈ T, (δ - 1) := by simp [hT_card]
              _ ≤ ∑ s ∈ T, Module.finrank F (W s) :=
                Finset.sum_le_sum fun s _ ↦
                  sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ)
                    (hℱ_good (G s) (eℱ s).property).2
          omega
        · intro s₁ _ s₂ _ hne
          dsimp only [Function.onFun, W]
          rw [subcodeSupport_localParitySubcode_eq hδ2 (hℱ_good (G s₁) (eℱ s₁).property).2,
            subcodeSupport_localParitySubcode_eq hδ2 (hℱ_good (G s₂) (eℱ s₂).property).2]
          exact Finset.disjoint_coe.mpr (hG_disj' (Set.mem_univ s₁) (Set.mem_univ s₂) hne)
      have hpig_D := card_add_finrank_le_max_ncard_support_gapNumber hD_dual
      rw [hgap_k, hk, hD_supp] at hpig_D
      have hmax_le : max (u * (r + δ - 1)) (u * (r + δ - 1) - (δ - 1)) ≤ u * (r + δ - 1) := by
        omega
      have hmul_u : u * (r + δ - 1) = u * r + (u - 1) * (δ - 1) + (δ - 1) := by
        rw [hrδ, mul_add, hu_δ]
        ring
      have htot_le : u * r + (Module.finrank F (W t) + (u - 1) * (δ - 1)) ≤
          u * r + (u - 1) * (δ - 1) + (δ - 1) := by
        calc
          u * r + (Module.finrank F (W t) + (u - 1) * (δ - 1)) ≤
              u * r + Module.finrank F D := Nat.add_le_add_left hD_dim _
          _ ≤ max (u * (r + δ - 1)) (u * (r + δ - 1) - (δ - 1)) := hpig_D
          _ ≤ u * (r + δ - 1) := hmax_le
          _ = u * r + (u - 1) * (δ - 1) + (δ - 1) := hmul_u
      have hge' : Module.finrank F (W t) ≤ δ - 1 := by linarith
      exact hge'
    exact le_antisymm hge hle
  · have hi_univ : i ∈ ℱ.biUnion id := hcov_all ▸ Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi_univ with ⟨g, hg, hig⟩
    refine ⟨eℱ.symm ⟨g, hg⟩, ?_⟩
    change i ∈ (eℱ (eℱ.symm ⟨g, hg⟩)).val
    rw [eℱ.apply_symm_apply]
    exact hig

end DisjointPartition

end InformationTheory
