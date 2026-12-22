module

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.LocallyRepairableCode.BlockLocality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH

/-!
# Dual-Check Locality, Linear Locality Equivalence, and Disjoint Repair Groups

This module develops exact-weight $(r + 1)$ dual parity-check locality
(`TauCeti.IsLocallyRepairable`), factors `TauCeti.HasBoundedLocality` and
`TauCeti.IsSingletonOptimalLRC` onto `TauCeti.HasLocality` and `TauCeti.IsOptimalLRC` from
`BlockLocality`, establishes the bounded-weight $\le r + 1$ dual-check characterization of
coordinate locality, defines pairwise-disjoint repair groups (`TauCeti.HasDisjointRepairGroups`),
and derives the bounded-locality Gopalan Singleton bound and consecutive-root BCH bound from
`BlockLocality` and `CyclicBCH`.

## Main declarations

* `TauCeti.IsLocallyRepairable`, `TauCeti.HasBoundedLocality`,
  `TauCeti.IsSingletonOptimalLRC`, `TauCeti.HasDisjointRepairGroups`: exact-weight $(r + 1)$
  dual-check locality, `HasLocality`-factored bounded locality, `IsOptimalLRC`-factored
  Singleton-optimal LRCs, and pairwise-disjoint repair-group partitions.
* `TauCeti.LinearCode.hasBoundedLocality_iff_hasLocality`,
  `TauCeti.isSingletonOptimalLRC_iff_isOptimalLRC`, `TauCeti.hasBoundedLocality_iff`: exact
  bridges between dual-check characterizations and coordinate-recovery locality / `IsOptimalLRC` on
  linear codes.
* `TauCeti.hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality`,
  `TauCeti.hammingMinDist_le_singleton_lrc_bound`: the LRC Singleton-type bound
  $d + k + \lceil k / r \rceil \le n + 2$.
* `TauCeti.consecutive_roots_le_hammingMinDist_cyclicCodeOfGenPoly`: BCH consecutive-root bound on
  `TauCeti.cyclicCodeOfGenPoly` for natural-number starting exponents.
-/

public section

open Polynomial
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace TauCeti

/-! ### 1. Dual-Check Locality Predicates and Linear-Code Equivalence Bridge -/

section BoundedLocalityDef

variable {F ι : Type*} [Field F]

/-- A linear code `C : LinearCode F ι` has **bounded locality `r`** if it satisfies coordinate
repair locality `TauCeti.HasLocality (C : Set (ι → F)) r` (equivalently, every coordinate `i : ι`
lies in the support of a dual codeword `h ∈ C.euclideanDual` of Hamming weight at most `r + 1`). -/
@[expose]
def HasBoundedLocality (C : LinearCode F ι) (r : ℕ) : Prop :=
  HasLocality (C : Set (ι → F)) r

/-- **Linear-code equivalence between bounded dual-check locality and coordinate locality**:
a linear code `C : LinearCode F ι` satisfies `HasBoundedLocality C r` if and only if it satisfies
`HasLocality (C : Set (ι → F)) r`. -/
theorem LinearCode.hasBoundedLocality_iff_hasLocality (C : LinearCode F ι) (r : ℕ) :
    HasBoundedLocality C r ↔ HasLocality (C : Set (ι → F)) r :=
  Iff.rfl

/-- Monotonicity of `HasBoundedLocality` in the locality parameter `r`. -/
theorem HasBoundedLocality.mono {C : LinearCode F ι} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hC : HasBoundedLocality C r₁) :
    HasBoundedLocality C r₂ :=
  HasLocality.mono hC hr

end BoundedLocalityDef

section LocalityDefs

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- A linear code `C : LinearCode F ι` is **locally repairable of locality `r`** if every
coordinate `i : ι` lies in the support of a dual codeword `h ∈ C.euclideanDual` of exact Hamming
weight `r + 1`. -/
@[expose]
def IsLocallyRepairable (C : LinearCode F ι) (r : ℕ) : Prop :=
  ∀ i : ι, ∃ h ∈ Submodule.euclideanDual C, hammingNorm h = r + 1 ∧ h i ≠ 0

/-- Definitional expansion of `TauCeti.IsLocallyRepairable`. -/
theorem isLocallyRepairable_def (C : LinearCode F ι) (r : ℕ) :
    IsLocallyRepairable C r =
      ∀ i : ι, ∃ h ∈ Submodule.euclideanDual C, hammingNorm h = r + 1 ∧ h i ≠ 0 :=
  rfl

/-- Logical characterization of `IsLocallyRepairable`. -/
@[grind =]
theorem isLocallyRepairable_iff {C : LinearCode F ι} {r : ℕ} :
    IsLocallyRepairable C r ↔
      ∀ i : ι, ∃ h ∈ Submodule.euclideanDual C, hammingNorm h = r + 1 ∧ h i ≠ 0 :=
  Iff.rfl

/-- Subcodes inherit `IsLocallyRepairable` via dual antitonicity. -/
theorem IsLocallyRepairable.anti {C₁ C₂ : LinearCode F ι} {r : ℕ} (hle : C₁ ≤ C₂)
    (hC₂ : IsLocallyRepairable C₂ r) :
    IsLocallyRepairable C₁ r := fun i ↦ by
  obtain ⟨h, hh, hwt, hi⟩ := hC₂ i
  exact ⟨h, Submodule.euclideanDual_antitone hle hh, hwt, hi⟩

/-- Dual parity-check characterization of `HasBoundedLocality` (and `HasLocality` on linear
codes). -/
@[grind =]
theorem hasBoundedLocality_iff {C : LinearCode F ι} {r : ℕ} :
    HasBoundedLocality C r ↔
      ∀ i : ι, ∃ h ∈ Submodule.euclideanDual C, hammingNorm h ≤ r + 1 ∧ h i ≠ 0 := by
  classical
  change HasLocality (C : Set (ι → F)) r ↔ _
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨I, hiI, hcardI, hzero⟩
    let S_I : Submodule F (ι → F) :=
      Submodule.span F ((fun j : ι ↦ Pi.single j (1 : F)) '' (I : Set ι))
    have hmem_dual_SI : ∀ x : ι → F, x ∈ Submodule.euclideanDual S_I ↔ ∀ j ∈ I, x j = 0 := by
      intro x
      rw [Submodule.mem_euclideanDual_span]
      simp
    have hmem_dual_i : ∀ x : ι → F,
        x ∈ Submodule.euclideanDual (Submodule.span F {Pi.single i (1 : F)}) ↔ x i = 0 := by
      intro x
      rw [Submodule.mem_euclideanDual_span]
      simp
    have hle : C ⊓ Submodule.euclideanDual S_I ≤
        Submodule.euclideanDual (Submodule.span F {Pi.single i (1 : F)}) := by
      intro x hx
      exact (hmem_dual_i x).mpr (hzero x hx.1 ((hmem_dual_SI x).mp hx.2))
    have hmem_sup : Pi.single i (1 : F) ∈ Submodule.euclideanDual C ⊔ S_I := by
      have hdual := Submodule.euclideanDual_antitone hle
      rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_inf,
        Submodule.euclideanDual_euclideanDual, Submodule.span_singleton_le_iff_mem] at hdual
      exact hdual
    obtain ⟨h, hhC, w, hwS, hhw⟩ := Submodule.mem_sup.mp hmem_sup
    have hw_supp : ∀ k : ι, k ∉ I → w k = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hwS
      · rintro _ ⟨j, hjI, rfl⟩ k hkI
        have hkj : k ≠ j := fun hEq ↦ hkI (hEq ▸ hjI)
        exact Pi.single_eq_of_ne hkj 1
      · intro _ _; rfl
      · intro u v _ _ hu hv k hkI
        simp [hu k hkI, hv k hkI]
      · intro a u _ hu k hkI
        simp [hu k hkI]
    have hhi : h i ≠ 0 := by
      have h1 := congrFun hhw i
      rw [Pi.add_apply, hw_supp i hiI, add_zero, Pi.single_eq_same] at h1
      rw [h1]
      exact one_ne_zero
    have hh_sub : wordSupport h ⊆ insert i I := by
      intro k hk
      have hhk : h k ≠ 0 := mem_wordSupport.mp hk
      by_cases hki : k = i
      · exact Finset.mem_insert.mpr (.inl hki)
      · refine Finset.mem_insert.mpr (.inr ?_)
        by_contra hkI
        have h0 := congrFun hhw k
        rw [Pi.add_apply, hw_supp k hkI, add_zero, Pi.single_eq_of_ne hki] at h0
        exact hhk h0
    have hwt : hammingNorm h ≤ r + 1 := by
      rw [← card_wordSupport]
      calc
        (wordSupport h).card ≤ (insert i I).card := Finset.card_le_card hh_sub
        _ = I.card + 1 := Finset.card_insert_of_notMem hiI
        _ ≤ r + 1 := Nat.add_le_add_right hcardI 1
    exact ⟨h, hhC, hwt, hhi⟩
  · rintro ⟨h, hh, hwt, hi⟩
    let I : Finset ι := (wordSupport h).erase i
    have hi_supp : i ∈ wordSupport h := mem_wordSupport.mpr hi
    have hcardI : I.card ≤ r := by
      have hc : I.card + 1 = hammingNorm h := by
        rw [← card_wordSupport, ← Finset.card_erase_add_one hi_supp]
      omega
    refine ⟨I, Finset.notMem_erase i _, hcardI, fun x hxC hxI ↦ ?_⟩
    have hdot : x ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hh) x hxC
    have hsplit : ∑ u : ι, x u * h u = x i * h i + ∑ u ∈ Finset.univ.erase i, x u * h u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ u ∈ Finset.univ.erase i, x u * h u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hui : u ≠ i := (Finset.mem_erase.mp hu).1
      by_cases hu0 : h u = 0
      · simp [hu0]
      · have huI : u ∈ I := Finset.mem_erase.mpr ⟨hui, mem_wordSupport.mpr hu0⟩
        rw [hxI u huI, zero_mul]
    change ∑ u : ι, x u * h u = 0 at hdot
    rw [hsplit, hrest, add_zero] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right hi

/-- Equality characterization of `TauCeti.HasBoundedLocality` via dual parity checks. -/
theorem hasBoundedLocality_def (C : LinearCode F ι) (r : ℕ) :
    HasBoundedLocality C r =
      ∀ i : ι, ∃ h ∈ Submodule.euclideanDual C, hammingNorm h ≤ r + 1 ∧ h i ≠ 0 :=
  iff_iff_eq.mp hasBoundedLocality_iff

/-- Exact-weight `(r + 1)` local repairability implies bounded locality `≤ r + 1`. -/
theorem IsLocallyRepairable.hasBoundedLocality {C : LinearCode F ι} {r : ℕ}
    (hC : IsLocallyRepairable C r) :
    HasBoundedLocality C r :=
  hasBoundedLocality_iff.mpr fun i ↦
    let ⟨h, hh, hwt, hi⟩ := hC i
    ⟨h, hh, hwt.le, hi⟩

/-- A linear code `C : LinearCode F ι` is a **Singleton-optimal LRC** of locality `r` if it
satisfies `TauCeti.IsOptimalLRC C r` (equivalently, `1 ≤ dim C`, `1 ≤ r`, `HasBoundedLocality C r`,
and `d + k + (k + r - 1) / r = |ι| + 2`). -/
@[expose]
def IsSingletonOptimalLRC (C : LinearCode F ι) (r : ℕ) : Prop :=
  IsOptimalLRC C r

/-- **Equivalence between `IsSingletonOptimalLRC` and `IsOptimalLRC` on linear codes**. -/
theorem isSingletonOptimalLRC_iff_isOptimalLRC (C : LinearCode F ι) (r : ℕ) :
    IsSingletonOptimalLRC C r ↔ IsOptimalLRC C r :=
  Iff.rfl

private lemma nat_ceil_div_eq_add_sub_one_div {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ⌈(k : ℚ) / (r : ℚ)⌉₊ = (k + r - 1) / r := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by positivity
  have h1 : (k + r - 1) / r = (k - 1) / r + 1 := by
    have heq : k + r - 1 = (k - 1) + r := by omega
    rw [heq, Nat.add_div_right _ hr]
  rw [h1]
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hrQ]
    have hdiv : k - 1 < ((k - 1) / r + 1) * r := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ (k - 1) hr
    have hk_le : k ≤ ((k - 1) / r + 1) * r := by omega
    exact_mod_cast hk_le
  · rw [Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ hrQ]
    have hle : (k - 1) / r * r ≤ k - 1 := by
      rw [mul_comm]
      exact Nat.mul_div_le (k - 1) r
    have hlt : (k - 1) / r * r < k := by omega
    exact_mod_cast hlt

/-- Logical characterization of `IsSingletonOptimalLRC`. -/
@[grind =]
theorem isSingletonOptimalLRC_iff {C : LinearCode F ι} {r : ℕ} :
    IsSingletonOptimalLRC C r ↔
      1 ≤ Module.finrank F C ∧ 1 ≤ r ∧ HasBoundedLocality C r ∧
        (C : Set (ι → F)).hammingMinDist + Module.finrank F C +
          (Module.finrank F C + r - 1) / r = Fintype.card ι + 2 := by
  rw [isSingletonOptimalLRC_iff_isOptimalLRC, isOptimalLRC_def,
    ← C.hasBoundedLocality_iff_hasLocality]
  have hbot : 1 ≤ Module.finrank F C ↔ C ≠ ⊥ := by
    constructor
    · intro hk hEq
      subst hEq
      simp at hk
    · intro hne
      exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  rw [hbot]
  refine ⟨fun ⟨hne, hr, hloc, heq⟩ ↦ ⟨hne, hr, hloc, ?_⟩,
    fun ⟨hne, hr, hloc, heq⟩ ↦ ⟨hne, hr, hloc, ?_⟩⟩
  · rw [nat_ceil_div_eq_add_sub_one_div (hbot.mpr hne) hr] at heq
    omega
  · rw [nat_ceil_div_eq_add_sub_one_div (hbot.mpr hne) hr]
    omega

/-- Equality characterization of `TauCeti.IsSingletonOptimalLRC`. -/
theorem isSingletonOptimalLRC_def (C : LinearCode F ι) (r : ℕ) :
    IsSingletonOptimalLRC C r =
      (1 ≤ Module.finrank F C ∧ 1 ≤ r ∧ HasBoundedLocality C r ∧
        (C : Set (ι → F)).hammingMinDist + Module.finrank F C +
          (Module.finrank F C + r - 1) / r = Fintype.card ι + 2) :=
  iff_iff_eq.mp isSingletonOptimalLRC_iff

/-- A linear code `C : LinearCode F ι` has **disjoint repair groups** of locality `r` if there
exists a finite set `S` of weight-`(r + 1)` dual checks in `C.euclideanDual` whose supports are
pairwise disjoint and cover `ι`. -/
@[expose]
def HasDisjointRepairGroups (C : LinearCode F ι) (r : ℕ) : Prop :=
  ∃ S : Finset (ι → F),
    (∀ h ∈ S, h ∈ Submodule.euclideanDual C ∧ hammingNorm h = r + 1) ∧
    (S : Set (ι → F)).PairwiseDisjoint wordSupport ∧
    ∀ i : ι, ∃ h ∈ S, h i ≠ 0

/-- Definitional expansion of `TauCeti.HasDisjointRepairGroups`. -/
theorem hasDisjointRepairGroups_def (C : LinearCode F ι) (r : ℕ) :
    HasDisjointRepairGroups C r =
      ∃ S : Finset (ι → F),
        (∀ h ∈ S, h ∈ Submodule.euclideanDual C ∧ hammingNorm h = r + 1) ∧
        (S : Set (ι → F)).PairwiseDisjoint wordSupport ∧
        ∀ i : ι, ∃ h ∈ S, h i ≠ 0 :=
  rfl

/-- Logical characterization of `HasDisjointRepairGroups`. -/
@[grind =]
theorem hasDisjointRepairGroups_iff {C : LinearCode F ι} {r : ℕ} :
    HasDisjointRepairGroups C r ↔
      ∃ S : Finset (ι → F),
        (∀ h ∈ S, h ∈ Submodule.euclideanDual C ∧ hammingNorm h = r + 1) ∧
        (S : Set (ι → F)).PairwiseDisjoint wordSupport ∧
        ∀ i : ι, ∃ h ∈ S, h i ≠ 0 :=
  Iff.rfl

/-- Subcodes inherit `HasDisjointRepairGroups` via dual antitonicity. -/
theorem HasDisjointRepairGroups.anti {C₁ C₂ : LinearCode F ι} {r : ℕ} (hle : C₁ ≤ C₂)
    (hC₂ : HasDisjointRepairGroups C₂ r) :
    HasDisjointRepairGroups C₁ r := by
  obtain ⟨S, hS, hdisj, hcov⟩ := hC₂
  exact ⟨S, fun h hh ↦ ⟨Submodule.euclideanDual_antitone hle (hS h hh).1, (hS h hh).2⟩,
    hdisj, hcov⟩

/-- Having disjoint repair groups of locality `r` implies `IsLocallyRepairable C r`. -/
theorem HasDisjointRepairGroups.isLocallyRepairable {C : LinearCode F ι} {r : ℕ}
    (hC : HasDisjointRepairGroups C r) :
    IsLocallyRepairable C r := fun i ↦ by
  obtain ⟨S, hS, _, hcov⟩ := hC
  obtain ⟨h, hhS, hi⟩ := hcov i
  exact ⟨h, (hS h hhS).1, (hS h hhS).2, hi⟩

/-- If `C` has disjoint repair groups of locality `r`, then `(r + 1)` divides `Fintype.card ι`. -/
theorem HasDisjointRepairGroups.add_one_dvd_card {C : LinearCode F ι} {r : ℕ}
    (hC : HasDisjointRepairGroups C r) :
    r + 1 ∣ Fintype.card ι := by
  classical
  obtain ⟨S, hS, hdisj, hcov⟩ := hC
  have hbi : S.biUnion wordSupport = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, mem_wordSupport, Finset.mem_univ, iff_true]
    exact hcov i
  have hcard : (S.biUnion wordSupport).card = S.card * (r + 1) := by
    rw [Finset.card_biUnion hdisj]
    have hcongr : ∑ h ∈ S, (wordSupport h).card = ∑ _h ∈ S, (r + 1) :=
      Finset.sum_congr rfl fun h hh ↦ by rw [card_wordSupport, (hS h hh).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  rw [hbi, Finset.card_univ] at hcard
  exact ⟨S.card, by linarith⟩

end LocalityDefs

/-! ### 2. The Gopalan–Huang–Simitci–Yekhanin Singleton-Type Bound -/

section SingletonLRCBound

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- **Gopalan–Huang–Simitci–Yekhanin Singleton-type bound** (additive form): for any linear code
`C : LinearCode F ι` of positive dimension `k = Module.finrank F C ≥ 1` with `1 ≤ r` and
`HasBoundedLocality C r`,
`d + k + ⌈k / r⌉ ≤ |ι| + 2`, where `⌈k / r⌉ = (k + r - 1) / r`. -/
theorem hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality {C : LinearCode F ι} {r : ℕ}
    (hk : 1 ≤ Module.finrank F C) (hr : 1 ≤ r) (hloc : HasBoundedLocality C r) :
    (C : Set (ι → F)).hammingMinDist + Module.finrank F C +
      (Module.finrank F C + r - 1) / r ≤ Fintype.card ι + 2 := by
  have hC : C ≠ ⊥ := by
    intro hEq
    subst hEq
    simp at hk
  have hloc' : HasLocality (C : Set (ι → F)) r :=
    (C.hasBoundedLocality_iff_hasLocality r).mp hloc
  have hmain := hammingMinDist_add_finrank_add_ceil_le hC hr hloc'
  rw [nat_ceil_div_eq_add_sub_one_div hk hr] at hmain
  exact hmain

/-- Subtracted form of the LRC Singleton bound:
`d ≤ n + 2 - k - ⌈k / r⌉`. -/
theorem hammingMinDist_le_singleton_lrc_bound {C : LinearCode F ι} {r : ℕ}
    (hk : 1 ≤ Module.finrank F C) (hr : 1 ≤ r) (hloc : HasBoundedLocality C r) :
    (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι + 2 - Module.finrank F C - (Module.finrank F C + r - 1) / r := by
  have h := hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality hk hr hloc
  omega

/-- Matched `[Nontrivial]` positive and negative witnesses for `HasBoundedLocality · 1` on
`Fin 3 → ZMod 2`. -/
theorem exists_nontrivial_hasBoundedLocality_and_not :
    (∃ C : LinearCode (ZMod 2) (Fin 3), HasBoundedLocality C 1) ∧
    (∃ C : LinearCode (ZMod 2) (Fin 3), ¬ HasBoundedLocality C 1) := by
  refine ⟨⟨⊥, ?_⟩, ⟨⊤, not_hasLocality_top 1⟩⟩
  change HasLocality ((⊥ : LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) 1
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  intro i
  exact ⟨∅, Finset.notMem_empty i, by simp, fun x hx _ ↦ by
    simp only [Submodule.mem_bot] at hx; simp [hx]⟩

end SingletonLRCBound

/-! ### 3. Natural-Exponent BCH Consecutive-Root Corollary -/

section BCHBound

/-- **BCH bound for generator-polynomial cyclic codes**: if `z : K` is a primitive `n`-th root of
unity over an extension field `K` of `F`, and `g : F[X]` vanishes at `δ - 1` consecutive powers
`z ^ b, z ^ (b + 1), …, z ^ (b + δ - 2)`, then every nonzero cyclic code
`cyclicCodeOfGenPoly n g` has minimum Hamming distance at least `δ`. -/
theorem consecutive_roots_le_hammingMinDist_cyclicCodeOfGenPoly {F K : Type*} [Field F] [Field K]
    [Algebra F K] [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {z : K}
    (hz : IsPrimitiveRoot z n) (b δ : ℕ)
    (hroots : ∀ t : ℕ, t + 1 < δ → aeval (z ^ (b + t)) g = 0)
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · exact Nat.zero_le _
  · refine bch_le_hammingMinDist_cyclicCodeOfGenPoly hne hz (b : ℤ) (Nat.pos_of_ne_zero hδ0)
      fun j hj ↦ ?_
    have hzpow : z ^ ((b : ℤ) + (j : ℤ)) = z ^ (b + j) := by
      rw [← Nat.cast_add, zpow_natCast]
    rw [hzpow]
    exact hroots j (by omega)

end BCHBound

end TauCeti
