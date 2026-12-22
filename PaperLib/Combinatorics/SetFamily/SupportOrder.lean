module

public import PaperLib.Combinatorics.SetFamily.Sperner
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.ZMod.Basic

/-!
# Support-Blowup Antichains and Weighted LYM Rigidity

This module develops support-blowup antichains in finite-dimensional vector spaces `ι → α` over a
carrier with zero, proves the weighted Lubell--Yamamoto--Meshalkin (LYM) inequality and its exact
equality characterization via `PaperLib.Combinatorics.SetFamily.Sperner`, and establishes sharp
uniform-shell upper bounds with equality rigidity:

1. **Support-blowup antichains (`Finset.IsSupportBlowupAntichain`)**: forbids strict support
   containment `Function.support x ⊂ Function.support y`, proved equivalent to
   `IsAntichain (· ⊆ ·)` on the support image, with subset monotonicity and constant-weight /
   strictly-monotone-statistic criteria.
2. **Support fibers and weight shells**: exact fiber size `(Fintype.card α - 1) ^ #S`, saturation
   equivalences, and weight-shell size `(Fintype.card ι).choose j * (Fintype.card α - 1) ^ j`.
3. **Weighted LYM inequality and equality rigidity**: over any finite alphabet with
   `2 ≤ Fintype.card α` and strictly ordered semifield `𝕜`,
   $\sum_{j=0}^{|\iota|} |\{x \in A \mid w(x)=j\}| / (\binom{|\iota|}{j}(|\alpha|-1)^j) \le 1$,
   with equality iff `A = Finset.univ.filter (fun x ↦ hammingNorm x = j)` for some `j ≤ |ι|`.
4. **Uniform-shell bounds and equality rigidity**: exact threshold `q * (n - j) ≤ n` for strict
   decrease of `j ↦ n.choose j * (q - 1) ^ j`, giving `A.card ≤ n.choose m * (q - 1) ^ m` and
   equality iff `A` is the full weight-`m` shell under minimum weight `≥ m` and shell dominance.

## Main declarations

- `Finset.IsSupportBlowupAntichain`, `Finset.isSupportBlowupAntichain_def`,
  `Finset.isSupportBlowupAntichain_iff`, `Finset.isSupportBlowupAntichain_iff_filter`,
  `Finset.isSupportBlowupAntichain_iff_isAntichain_image`,
  `Finset.isSupportBlowupAntichain_empty`, `Finset.isSupportBlowupAntichain_singleton`,
  `Finset.IsSupportBlowupAntichain.mono`,
  `Finset.IsSupportBlowupAntichain.of_constant_hammingNorm`,
  `Finset.IsSupportBlowupAntichain.of_strictMono_support`.
- `Finset.card_filter_support_eq`, `Finset.card_filter_support_eq_le`,
  `Finset.card_filter_support_eq_eq_iff`, `Finset.card_filter_hammingNorm_eq`.
- `Finset.IsSupportBlowupAntichain.sum_card_weightSlice_div_le_one`,
  `Finset.IsSupportBlowupAntichain.sum_card_weightSlice_div_eq_one_iff`.
- `Finset.choose_mul_pow_succ_lt_iff`, `Finset.choose_mul_pow_strictAntiOn`,
  `Finset.IsSupportBlowupAntichain.card_le_choose_mul_pow`,
  `Finset.IsSupportBlowupAntichain.card_eq_choose_mul_pow_iff`,
  `Finset.IsSupportBlowupAntichain.card_le_choose_mul_pow_of_mul_sub_le`,
  `Finset.IsSupportBlowupAntichain.card_eq_choose_mul_pow_iff_of_mul_sub_le`.
- `Finset.exists_isSupportBlowupAntichain_and_not_zmod_three`,
  `Finset.isSupportBlowupAntichain_weight_two_witness_zmod_three`.
-/

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Finset

/-! ### Support-blowup antichains -/

section SupportBlowupDef

variable {ι α : Type*} [Zero α]

/-- A finite family `A : Finset (ι → α)` is a *support-blowup antichain* if no two vectors
`x, y ∈ A` satisfy strict support containment `Function.support x ⊂ Function.support y`. -/
def IsSupportBlowupAntichain (A : Finset (ι → α)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Function.support x ⊂ Function.support y → False

/-- Definitional unfolding of `Finset.IsSupportBlowupAntichain`. -/
theorem isSupportBlowupAntichain_def (A : Finset (ι → α)) :
    IsSupportBlowupAntichain A =
      ∀ x ∈ A, ∀ y ∈ A, Function.support x ⊂ Function.support y → False :=
  rfl

/-- Logical characterization of `Finset.IsSupportBlowupAntichain`. -/
@[simp, grind =]
theorem isSupportBlowupAntichain_iff {A : Finset (ι → α)} :
    IsSupportBlowupAntichain A ↔
      ∀ x ∈ A, ∀ y ∈ A, ¬ Function.support x ⊂ Function.support y :=
  Iff.rfl

/-- Empty families are trivially support-blowup antichains. -/
theorem isSupportBlowupAntichain_empty : IsSupportBlowupAntichain (∅ : Finset (ι → α)) := by simp

/-- Singleton families are trivially support-blowup antichains. -/
theorem isSupportBlowupAntichain_singleton (x : ι → α) :
    IsSupportBlowupAntichain ({x} : Finset (ι → α)) := by simp

/-- Contravariance of `Finset.IsSupportBlowupAntichain` under subset inclusion. -/
theorem IsSupportBlowupAntichain.mono {A B : Finset (ι → α)} (hAB : A ⊆ B)
    (hB : IsSupportBlowupAntichain B) : IsSupportBlowupAntichain A :=
  fun _ hx _ hy hss ↦ hB _ (hAB hx) _ (hAB hy) hss

/-- Any family on which a statistic `w : (ι → α) → β` is constant and strictly increases under
strict support containment is a support-blowup antichain. -/
theorem IsSupportBlowupAntichain.of_strictMono_support {β : Type*} [Preorder β]
    {A : Finset (ι → α)} (w : (ι → α) → β) (hconst : ∀ x ∈ A, ∀ y ∈ A, w x = w y)
    (hstrict : ∀ x ∈ A, ∀ y ∈ A, Function.support x ⊂ Function.support y → w x < w y) :
    IsSupportBlowupAntichain A :=
  fun x hx y hy hss ↦ (hstrict x hx y hy hss).ne (hconst x hx y hy)

private lemma support_ssubset_iff_filter_ssubset [Fintype ι] [DecidableEq α] (x y : ι → α) :
    Function.support x ⊂ Function.support y ↔
      (Finset.univ.filter fun i ↦ x i ≠ 0) ⊂ (Finset.univ.filter fun i ↦ y i ≠ 0) := by
  have hsub : ∀ u v : ι → α, Function.support u ⊆ Function.support v ↔
      (Finset.univ.filter fun i ↦ u i ≠ 0) ⊆ (Finset.univ.filter fun i ↦ v i ≠ 0) := fun _ _ ↦ by
    simp [Set.subset_def, Finset.subset_iff, Function.mem_support]
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset, hsub, hsub]

/-- Characterization of `Finset.IsSupportBlowupAntichain` via finset supports
`Finset.univ.filter (fun i ↦ x i ≠ 0)`. -/
theorem isSupportBlowupAntichain_iff_filter [Fintype ι] [DecidableEq α] {A : Finset (ι → α)} :
    IsSupportBlowupAntichain A ↔
      ∀ x ∈ A, ∀ y ∈ A,
        ¬ (Finset.univ.filter fun i ↦ x i ≠ 0) ⊂ (Finset.univ.filter fun i ↦ y i ≠ 0) := by
  simp only [isSupportBlowupAntichain_iff, support_ssubset_iff_filter_ssubset]

/-- A finite vector family `A : Finset (ι → α)` is a support-blowup antichain if and only if its
image under the support map `x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)` is an antichain under
subset inclusion. -/
theorem isSupportBlowupAntichain_iff_isAntichain_image [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {A : Finset (ι → α)} :
    IsSupportBlowupAntichain A ↔
      IsAntichain (· ⊆ ·)
        ((A.image fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0) : Set (Finset ι)) := by
  rw [isSupportBlowupAntichain_iff_filter]
  refine ⟨fun hA S hS T hT hne hsub ↦ ?_, fun hanti x hx y hy hss ↦
    hanti (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) hss.ne hss.subset⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
  exact hA x hx y hy (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

/-- Any family of vectors of constant Hamming weight is a support-blowup antichain. -/
theorem IsSupportBlowupAntichain.of_constant_hammingNorm [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} {k : ℕ} (hk : ∀ x ∈ A, hammingNorm x = k) :
    IsSupportBlowupAntichain A :=
  of_strictMono_support hammingNorm (fun x hx y hy ↦ (hk x hx).trans (hk y hy).symm)
    fun x _ y _ hss ↦ Finset.card_lt_card ((support_ssubset_iff_filter_ssubset x y).mp hss)

end SupportBlowupDef

/-! ### Support fibers and Hamming weight shells -/

section SupportFibers

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Zero α] [DecidableEq α]

/-- Exact cardinality of the support fiber `{x : ι → α | supp x = S}`: it equals
`(Fintype.card α - 1) ^ S.card`. -/
theorem card_filter_support_eq (S : Finset ι) :
    (Finset.univ.filter fun x : ι → α ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S).card =
      (Fintype.card α - 1) ^ S.card := by
  let nz : Finset α := Finset.univ.filter fun a : α ↦ a ≠ 0
  have hnz : nz.card = Fintype.card α - 1 := by
    have hEq : nz = (Finset.univ : Finset α).erase 0 := by ext a; simp [nz]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hpi : (Fintype.piFinset fun _ : S ↦ nz).card = (Fintype.card α - 1) ^ S.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hnz]
  rw [← hpi]
  refine Finset.card_nbij' (fun x (i : S) ↦ x i.val) (fun f i ↦ if h : i ∈ S then f ⟨i, h⟩ else 0)
    ?_ ?_ ?_ fun _ _ ↦ funext fun i ↦ by simp [i.property]
  · intro x hx
    have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0) = S := (Finset.mem_filter.mp hx).2
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp
          (hsupp.symm ▸ i.property : i.val ∈ Finset.univ.filter fun j ↦ x j ≠ 0)).2⟩
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun i ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte, iff_true]
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf ⟨i, hi⟩)).2
    · simp [hi]
  · intro x hx
    have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0) = S := (Finset.mem_filter.mp hx).2
    funext i; by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      by_contra hne
      exact hi (hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne h.symm⟩)

/-- Every support fiber of `A : Finset (ι → α)` over `S : Finset ι` has size at most
`(Fintype.card α - 1) ^ S.card`. -/
theorem card_filter_support_eq_le (A : Finset (ι → α)) (S : Finset ι) :
    (A.filter fun x ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S).card ≤
      (Fintype.card α - 1) ^ S.card :=
  card_filter_support_eq (α := α) S ▸
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))

/-- A support fiber of `A : Finset (ι → α)` over `S : Finset ι` attains the maximum size
`(Fintype.card α - 1) ^ S.card` if and only if every vector with support `S` belongs to `A`. -/
theorem card_filter_support_eq_eq_iff (A : Finset (ι → α)) (S : Finset ι) :
    (A.filter fun x ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S).card =
        (Fintype.card α - 1) ^ S.card ↔
      ∀ x : ι → α, (Finset.univ.filter fun i ↦ x i ≠ 0) = S → x ∈ A := by
  let F := Finset.univ.filter fun x : ι → α ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S
  have hsub : A.filter (fun x ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S) ⊆ F :=
    Finset.filter_subset_filter _ (Finset.subset_univ A)
  rw [← card_filter_support_eq (α := α) S]
  refine ⟨fun hcard x hx ↦ ?_, fun hall ↦ congrArg Finset.card (Finset.Subset.antisymm hsub
    fun x hx ↦ Finset.mem_filter.mpr ⟨hall x (Finset.mem_filter.mp hx).2,
      (Finset.mem_filter.mp hx).2⟩)⟩
  have hEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact (Finset.mem_filter.mp (hEq.symm ▸ hxF)).1

/-- Exact cardinality of the weight-`j` Hamming shell `{x : ι → α | hammingNorm x = j}`: it equals
`(Fintype.card ι).choose j * (Fintype.card α - 1) ^ j`. -/
theorem card_filter_hammingNorm_eq (j : ℕ) :
    (Finset.univ.filter fun x : ι → α ↦ hammingNorm x = j).card =
      (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : ι → α ↦ hammingNorm x = j),
      (Finset.univ.filter fun i ↦ x i ≠ 0) ∈ Finset.powersetCard j (Finset.univ : Finset ι) :=
    fun _ hx ↦ Finset.mem_powersetCard_univ.mpr (Finset.mem_filter.mp hx).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset ι),
      ((Finset.univ.filter fun x : ι → α ↦ hammingNorm x = j).filter
          fun x ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S).card =
        (Fintype.card α - 1) ^ j := fun S hS ↦ by
    have hScard : S.card = j := Finset.mem_powersetCard_univ.mp hS
    have hEq : (Finset.univ.filter fun x : ι → α ↦ hammingNorm x = j).filter
          (fun x ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S) =
        Finset.univ.filter fun x : ι → α ↦ (Finset.univ.filter fun i ↦ x i ≠ 0) = S := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun hx ↦ ⟨by change (Finset.univ.filter fun i ↦ x i ≠ 0).card = j
                                     rw [hx, hScard], hx⟩⟩
    rw [hEq, card_filter_support_eq, hScard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ]

end SupportFibers

/-! ### Support-blowup LYM inequality and equality rigidity -/

section SupportBlowupLYM

variable {𝕜 ι α : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]

private lemma card_weightSlice_le_slice_mul [DecidableEq ι] (A : Finset (ι → α)) (j : ℕ) :
    (A.filter fun x ↦ hammingNorm x = j).card ≤
      ((A.image fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0) # j).card *
        (Fintype.card α - 1) ^ j := by
  let supp : (ι → α) → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
  let 𝒜 : Finset (Finset ι) := A.image supp
  have hmaps : ∀ x ∈ A.filter (fun x ↦ hammingNorm x = j), supp x ∈ 𝒜 # j := fun _ hx ↦
    Finset.mem_slice.mpr ⟨Finset.mem_image_of_mem supp (Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hx).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ S ∈ 𝒜 # j, ((A.filter fun x ↦ hammingNorm x = j).filter fun x ↦ supp x = S).card
        ≤ ∑ _S ∈ 𝒜 # j, (Fintype.card α - 1) ^ j := Finset.sum_le_sum fun S hS ↦
          (Finset.card_le_card fun _ hx ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
              (Finset.mem_filter.mp hx).2⟩).trans
            ((Finset.mem_slice.mp hS).2 ▸ card_filter_support_eq_le A S)
    _ = (𝒜 # j).card * (Fintype.card α - 1) ^ j := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_weightSlice_eq_slice_mul_iff [DecidableEq ι] (A : Finset (ι → α)) (j : ℕ) :
    (A.filter fun x ↦ hammingNorm x = j).card =
        ((A.image fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0) # j).card *
          (Fintype.card α - 1) ^ j ↔
      ∀ S ∈ (A.image fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0) # j,
        ∀ x : ι → α, (Finset.univ.filter fun i ↦ x i ≠ 0) = S → x ∈ A := by
  let supp : (ι → α) → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
  let 𝒜 : Finset (Finset ι) := A.image supp
  have hmaps : ∀ x ∈ A.filter (fun x ↦ hammingNorm x = j), supp x ∈ 𝒜 # j := fun _ hx ↦
    Finset.mem_slice.mpr ⟨Finset.mem_image_of_mem supp (Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hx).2⟩
  have hfib_eq : ∀ S ∈ 𝒜 # j,
      (A.filter fun x ↦ hammingNorm x = j).filter (fun x ↦ supp x = S) =
        A.filter fun x ↦ supp x = S := fun S hS ↦ by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hxA, _⟩, hxS⟩ ↦ ⟨hxA, hxS⟩, fun ⟨hxA, hxS⟩ ↦
      ⟨⟨hxA, by change (supp x).card = j; rw [hxS, (Finset.mem_slice.mp hS).2]⟩, hxS⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const,
    Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card (hfib_eq S hS)]
  refine ⟨fun heq S hS ↦ ?_, fun hall ↦ Finset.sum_congr rfl fun S hS ↦
    (Finset.mem_slice.mp hS).2 ▸ (card_filter_support_eq_eq_iff A S).mpr (hall S hS)⟩
  have hle : ∀ T ∈ 𝒜 # j, (A.filter fun x ↦ supp x = T).card ≤ (Fintype.card α - 1) ^ j :=
    fun T hT ↦ (Finset.mem_slice.mp hT).2 ▸ card_filter_support_eq_le A T
  have hEqS : (A.filter fun x ↦ supp x = S).card = (Fintype.card α - 1) ^ S.card := by
    rw [(Finset.mem_slice.mp hS).2]
    by_contra hne
    exact (Finset.sum_lt_sum hle ⟨S, hS, lt_of_le_of_ne (hle S hS) hne⟩).ne heq
  exact (card_filter_support_eq_eq_iff A S).mp hEqS

private lemma weightSlice_div_le_slice_div [DecidableEq ι] (A : Finset (ι → α))
    (hq : 2 ≤ Fintype.card α) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ((A.filter fun x ↦ hammingNorm x = j).card : 𝕜) /
        (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : 𝕜) ≤
      (((A.image fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0) # j).card : 𝕜) /
        ((Fintype.card ι).choose j : 𝕜) := by
  have hq_pos : (0 : 𝕜) < (((Fintype.card α - 1) ^ j : ℕ) : 𝕜) :=
    Nat.cast_pos.mpr (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega))
  have hch_pos : (0 : 𝕜) < ((Fintype.card ι).choose j : 𝕜) :=
    Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hch_pos hq_pos) hch_pos,
    mul_comm ((Fintype.card ι).choose j : 𝕜), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_weightSlice_le_slice_mul A j) hch_pos.le

/-- **Support-blowup LYM inequality**: over any finite alphabet `α` with `2 ≤ Fintype.card α` and
any strictly ordered semifield `𝕜`, every support-blowup antichain `A : Finset (ι → α)` satisfies
$$\sum_{j = 0}^{|\iota|} \frac{|\{x \in A \mid w(x) = j\}|}{\binom{|\iota|}{j}(|\alpha| - 1)^j}
  \le 1.$$ -/
theorem IsSupportBlowupAntichain.sum_card_weightSlice_div_le_one {A : Finset (ι → α)}
    (hA : IsSupportBlowupAntichain A) (hq : 2 ≤ Fintype.card α) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((A.filter fun x ↦ hammingNorm x = j).card : 𝕜) /
          (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : 𝕜) ≤ 1 := by
  classical
  have h𝒜 := isSupportBlowupAntichain_iff_isAntichain_image.mp hA
  exact (Finset.sum_le_sum fun _ hj ↦
    weightSlice_div_le_slice_div (𝕜 := 𝕜) A hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
    (Finset.sum_card_slice_div_choose_le_one (𝕜 := 𝕜) h𝒜)

/-- **Support-blowup LYM equality rigidity**: over any finite alphabet `α` with
`2 ≤ Fintype.card α` and any strictly ordered semifield `𝕜`, a support-blowup antichain
`A : Finset (ι → α)` achieves equality `= 1` in the weighted LYM inequality if and only if
`A = Finset.univ.filter (fun x ↦ hammingNorm x = j)` for some `j ≤ Fintype.card ι`. -/
theorem IsSupportBlowupAntichain.sum_card_weightSlice_div_eq_one_iff [DecidableEq ι]
    {A : Finset (ι → α)} (hA : IsSupportBlowupAntichain A) (hq : 2 ≤ Fintype.card α) :
    (∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((A.filter fun x ↦ hammingNorm x = j).card : 𝕜) /
          (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : 𝕜)) = 1 ↔
      ∃ j ≤ Fintype.card ι, A = Finset.univ.filter fun x ↦ hammingNorm x = j := by
  let supp : (ι → α) → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
  let 𝒜 : Finset (Finset ι) := A.image supp
  have h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset ι)) :=
    isSupportBlowupAntichain_iff_isAntichain_image.mp hA
  constructor
  · intro hsum
    have hstep : ∀ j ∈ Finset.range (Fintype.card ι + 1),
        ((A.filter fun x ↦ hammingNorm x = j).card : 𝕜) /
            (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : 𝕜) ≤
          ((𝒜 # j).card : 𝕜) / ((Fintype.card ι).choose j : 𝕜) := fun _ hj ↦
      weightSlice_div_le_slice_div (𝕜 := 𝕜) A hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hlym_eq : (∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((𝒜 # j).card : 𝕜) / ((Fintype.card ι).choose j : 𝕜)) = 1 :=
      le_antisymm (Finset.sum_card_slice_div_choose_le_one (𝕜 := 𝕜) h𝒜)
        (hsum ▸ Finset.sum_le_sum hstep)
    obtain ⟨j, hj_le, h𝒜_eq⟩ := (Finset.sum_card_slice_div_choose_eq_one_iff (𝕜 := 𝕜) h𝒜).mp hlym_eq
    have hj_mem : j ∈ Finset.range (Fintype.card ι + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
    have hterm_eq :
        ((A.filter fun x ↦ hammingNorm x = j).card : 𝕜) /
            (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : 𝕜) =
          ((𝒜 # j).card : 𝕜) / ((Fintype.card ι).choose j : 𝕜) := by
      by_contra hne
      exact (Finset.sum_lt_sum hstep ⟨j, hj_mem, lt_of_le_of_ne (hstep j hj_mem) hne⟩).ne
        (hsum.trans hlym_eq.symm)
    have hq_pos : (0 : 𝕜) < (((Fintype.card α - 1) ^ j : ℕ) : 𝕜) :=
      Nat.cast_pos.mpr (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega))
    have hch_pos : (0 : 𝕜) < ((Fintype.card ι).choose j : 𝕜) :=
      Nat.cast_pos.mpr (Nat.choose_pos hj_le)
    rw [Nat.cast_mul, div_eq_div_iff (mul_pos hch_pos hq_pos).ne' hch_pos.ne'] at hterm_eq
    have hcard_eq : (A.filter fun x ↦ hammingNorm x = j).card =
        (𝒜 # j).card * (Fintype.card α - 1) ^ j := Nat.cast_injective <|
      mul_right_cancel₀ hch_pos.ne' (by
        rw [Nat.cast_mul, hterm_eq, mul_assoc, mul_comm (((Fintype.card α - 1) ^ j : ℕ) : 𝕜)])
    have hsat := (card_weightSlice_eq_slice_mul_iff A j).mp hcard_eq
    refine ⟨j, hj_le, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hxA ↦ Finset.mem_powersetCard_univ.mp (h𝒜_eq ▸ Finset.mem_image_of_mem supp hxA),
      fun hxj ↦ hsat (supp x) (show supp x ∈ 𝒜 # j by
        rw [Finset.mem_slice, h𝒜_eq, Finset.mem_powersetCard_univ]; exact ⟨hxj, hxj⟩) x rfl⟩
  · rintro ⟨j, hj_le, hA_eq⟩
    rw [hA_eq]
    have hterm : ∀ r ∈ Finset.range (Fintype.card ι + 1),
        (((Finset.univ.filter fun x : ι → α ↦ hammingNorm x = j).filter
            fun x ↦ hammingNorm x = r).card : 𝕜) /
            (((Fintype.card ι).choose r * (Fintype.card α - 1) ^ r : ℕ) : 𝕜) =
          if r = j then 1 else 0 := fun r _ ↦ by
      split_ifs with hrj
      · subst hrj
        have hEq : (Finset.univ.filter fun x : ι → α ↦ hammingNorm x = r).filter
            (fun x ↦ hammingNorm x = r) =
            Finset.univ.filter fun x : ι → α ↦ hammingNorm x = r := by ext x; simp
        have hden_pos :
            (0 : 𝕜) < (((Fintype.card ι).choose r * (Fintype.card α - 1) ^ r : ℕ) : 𝕜) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hj_le)
            (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega)))
        rw [hEq, card_filter_hammingNorm_eq, div_self hden_pos.ne']
      · have hEmpty : (Finset.univ.filter fun x : ι → α ↦ hammingNorm x = j).filter
            (fun x ↦ hammingNorm x = r) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          exact fun hjx hrx ↦ hrj (hrx.symm.trans hjx)
        simp [hEmpty]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Nat.lt_succ_of_le hj_le]

end SupportBlowupLYM

/-! ### Shell-volume monotonicity and uniform-shell extremal rigidity -/

section UniformShellRigidity

/-- Exact threshold for strict one-step decrease of the Hamming shell volume
`j ↦ n.choose j * (q - 1) ^ j`: for `2 ≤ q` and `j < n`,
`n.choose (j + 1) * (q - 1) ^ (j + 1) < n.choose j * (q - 1) ^ j` holds if and only if
`q * (n - j) ≤ n`. -/
theorem choose_mul_pow_succ_lt_iff {n q j : ℕ} (hq : 2 ≤ q) (hj : j < n) :
    n.choose (j + 1) * (q - 1) ^ (j + 1) < n.choose j * (q - 1) ^ j ↔ q * (n - j) ≤ n := by
  have hmul : n.choose (j + 1) * (q - 1) ^ (j + 1) * (j + 1) =
      (n.choose j * (q - 1) ^ j) * ((n - j) * (q - 1)) := by
    calc
      n.choose (j + 1) * (q - 1) ^ (j + 1) * (j + 1)
          = (n.choose (j + 1) * (j + 1)) * ((q - 1) ^ j * (q - 1)) := by rw [pow_succ]; ring
      _ = (n.choose j * (n - j)) * ((q - 1) ^ j * (q - 1)) := by rw [Nat.choose_succ_right_eq]
      _ = (n.choose j * (q - 1) ^ j) * ((n - j) * (q - 1)) := by ring
  have hdist : (n - j) * q = (n - j) * (q - 1) + (n - j) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hstep : (n - j) * (q - 1) < j + 1 := Nat.lt_of_mul_lt_mul_left
      (hmul ▸ Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos j))
    rw [mul_comm]; omega
  · have hstep : (n - j) * (q - 1) < j + 1 := by rw [mul_comm] at hle; omega
    exact Nat.lt_of_mul_lt_mul_right (hmul.symm ▸ Nat.mul_lt_mul_of_pos_left hstep
      (Nat.mul_pos (Nat.choose_pos hj.le) (Nat.pow_pos (by omega))))

/-- Whenever `2 ≤ q` and `q * (n - m) ≤ n`, the Hamming shell volume
`j ↦ n.choose j * (q - 1) ^ j` is strictly decreasing on `[m, n]`. -/
theorem choose_mul_pow_strictAntiOn {n q m : ℕ} (hq : 2 ≤ q) (hm : q * (n - m) ≤ n) :
    StrictAntiOn (fun j ↦ n.choose j * (q - 1) ^ j) (Set.Icc m n) := by
  intro a ha b hb hab
  have hstep : ∀ d, 1 ≤ d → a + d ≤ n →
      n.choose (a + d) * (q - 1) ^ (a + d) < n.choose a * (q - 1) ^ a := by
    intro d; induction d with
    | zero => intro hd _; omega
    | succ d ih =>
      intro _ hle
      have hthresh : q * (n - (a + d)) ≤ n :=
        (Nat.mul_le_mul_left q (Nat.sub_le_sub_left (by have := ha.1; omega) n)).trans hm
      have h1 := (choose_mul_pow_succ_lt_iff hq (by omega : a + d < n)).mpr hthresh
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simpa using h1
      · exact h1.trans (ih hd (by omega))
  have h := hstep (b - a) (by omega) (by have := hb.2; omega)
  rwa [Nat.add_sub_cancel' hab.le] at h

variable {ι α : Type*} [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]

private lemma card_div_choose_mul_pow_le_sum_weightSlice {A : Finset (ι → α)} {m : ℕ}
    (hq : 2 ≤ Fintype.card α) (hmin : ∀ x ∈ A, m ≤ hammingNorm x)
    (hdom : ∀ j, m < j → j ≤ Fintype.card ι →
      (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j <
        (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m) :
    (A.card : ℚ) / (((Fintype.card ι).choose m * (Fintype.card α - 1) ^ m : ℕ) : ℚ) ≤
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((A.filter fun x ↦ hammingNorm x = j).card : ℚ) /
          (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : ℚ) := by
  have hpart : A.card =
      ∑ j ∈ Finset.range (Fintype.card ι + 1), (A.filter fun x ↦ hammingNorm x = j).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le hammingNorm_le_card_fintype)
  rw [hpart, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [← div_eq_mul_inv]
  have hj_le : j ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · have hEmpty : A.filter (fun x ↦ hammingNorm x = j) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have := hmin x (Finset.mem_filter.mp hx).1; have := (Finset.mem_filter.mp hx).2; omega
    simp [hEmpty]
  · exact le_rfl
  · have hden_pos :
        (0 : ℚ) < (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hj_le)
        (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega)))
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
      (Nat.cast_le.mpr (hdom j hgt hj_le).le)

/-- **Uniform-shell upper bound for support-blowup antichains**: if `A : Finset (ι → α)` is a
support-blowup antichain over `2 ≤ Fintype.card α` whose members all have Hamming weight `≥ m`,
and the weight-`m` shell strictly dominates every higher shell `m < j ≤ Fintype.card ι`, then
`A.card ≤ (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m`. -/
theorem IsSupportBlowupAntichain.card_le_choose_mul_pow {A : Finset (ι → α)} {m : ℕ}
    (hA : IsSupportBlowupAntichain A) (hq : 2 ≤ Fintype.card α)
    (hmin : ∀ x ∈ A, m ≤ hammingNorm x)
    (hdom : ∀ j, m < j → j ≤ Fintype.card ι →
      (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j <
        (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m) :
    A.card ≤ (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m := by
  rcases lt_or_ge (Fintype.card ι) m with hgt | hm_le
  · have hEmpty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have := hmin x hx; have := hammingNorm_le_card_fintype (x := x); omega
    rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
  · have hM_pos :
        (0 : ℚ) < (((Fintype.card ι).choose m * (Fintype.card α - 1) ^ m : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hm_le)
        (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega)))
    exact_mod_cast (div_le_one hM_pos).mp
      ((card_div_choose_mul_pow_le_sum_weightSlice hq hmin hdom).trans
        (hA.sum_card_weightSlice_div_le_one (𝕜 := ℚ) hq))

/-- **Uniform-shell equality rigidity for support-blowup antichains**: under the hypotheses of
`IsSupportBlowupAntichain.card_le_choose_mul_pow`, equality
`A.card = (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m` holds if and only if
`A = Finset.univ.filter (fun x ↦ hammingNorm x = m)`. -/
theorem IsSupportBlowupAntichain.card_eq_choose_mul_pow_iff [DecidableEq ι]
    {A : Finset (ι → α)} {m : ℕ} (hA : IsSupportBlowupAntichain A) (hq : 2 ≤ Fintype.card α)
    (hmin : ∀ x ∈ A, m ≤ hammingNorm x)
    (hdom : ∀ j, m < j → j ≤ Fintype.card ι →
      (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j <
        (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m) :
    A.card = (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m ↔
      A = Finset.univ.filter fun x ↦ hammingNorm x = m := by
  refine ⟨fun hcard ↦ ?_, fun hEq ↦ hEq ▸ card_filter_hammingNorm_eq m⟩
  rcases lt_or_ge (Fintype.card ι) m with hgt | hm_le
  · have hA_empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have := hmin x hx; have := hammingNorm_le_card_fintype (x := x); omega
    have hU_empty : (Finset.univ.filter fun x : ι → α ↦ hammingNorm x = m) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have := (Finset.mem_filter.mp hx).2; have := hammingNorm_le_card_fintype (x := x); omega
    rw [hA_empty, hU_empty]
  · have hM_pos :
        (0 : ℚ) < (((Fintype.card ι).choose m * (Fintype.card α - 1) ^ m : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hm_le)
        (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega)))
    have h1 : (A.card : ℚ) /
        (((Fintype.card ι).choose m * (Fintype.card α - 1) ^ m : ℕ) : ℚ) = 1 := by
      rw [hcard, div_self hM_pos.ne']
    have hlym_eq : (∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((A.filter fun x ↦ hammingNorm x = j).card : ℚ) /
          (((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : ℚ)) = 1 :=
      le_antisymm (hA.sum_card_weightSlice_div_le_one (𝕜 := ℚ) hq)
        (h1 ▸ card_div_choose_mul_pow_le_sum_weightSlice hq hmin hdom)
    obtain ⟨j, hj_le, hA_eq⟩ :=
      (hA.sum_card_weightSlice_div_eq_one_iff (𝕜 := ℚ) hq).mp hlym_eq
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · exfalso
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.mul_pos (Nat.choose_pos hm_le)
        (Nat.pow_pos (show 0 < Fintype.card α - 1 by omega)))
      have hx1 := hmin x hx
      have hx2 : hammingNorm x = j :=
        (Finset.mem_filter.mp (hA_eq ▸ hx : x ∈ Finset.univ.filter fun z ↦ hammingNorm z = j)).2
      omega
    · exact hA_eq
    · exact False.elim <| (hdom j hgt hj_le).ne
        ((hA_eq ▸ card_filter_hammingNorm_eq (ι := ι) (α := α) j).symm.trans hcard)

/-- Arithmetic-threshold specialization of `IsSupportBlowupAntichain.card_le_choose_mul_pow`:
when `2 ≤ Fintype.card α` and `Fintype.card α * (Fintype.card ι - m) ≤ Fintype.card ι`, every
support-blowup antichain `A : Finset (ι → α)` of minimum weight `≥ m` has cardinality at most
`(Fintype.card ι).choose m * (Fintype.card α - 1) ^ m`. -/
theorem IsSupportBlowupAntichain.card_le_choose_mul_pow_of_mul_sub_le {A : Finset (ι → α)} {m : ℕ}
    (hA : IsSupportBlowupAntichain A) (hq : 2 ≤ Fintype.card α)
    (hm : Fintype.card α * (Fintype.card ι - m) ≤ Fintype.card ι)
    (hmin : ∀ x ∈ A, m ≤ hammingNorm x) :
    A.card ≤ (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m :=
  hA.card_le_choose_mul_pow hq hmin fun _ hmj hj_le ↦
    choose_mul_pow_strictAntiOn hq hm ⟨le_rfl, hmj.le.trans hj_le⟩ ⟨hmj.le, hj_le⟩ hmj

/-- Arithmetic-threshold specialization of `IsSupportBlowupAntichain.card_eq_choose_mul_pow_iff`:
when `2 ≤ Fintype.card α` and `Fintype.card α * (Fintype.card ι - m) ≤ Fintype.card ι`, a
support-blowup antichain `A : Finset (ι → α)` of minimum weight `≥ m` attains cardinality
`(Fintype.card ι).choose m * (Fintype.card α - 1) ^ m` if and only if
`A = Finset.univ.filter (fun x ↦ hammingNorm x = m)`. -/
theorem IsSupportBlowupAntichain.card_eq_choose_mul_pow_iff_of_mul_sub_le [DecidableEq ι]
    {A : Finset (ι → α)} {m : ℕ}
    (hA : IsSupportBlowupAntichain A) (hq : 2 ≤ Fintype.card α)
    (hm : Fintype.card α * (Fintype.card ι - m) ≤ Fintype.card ι)
    (hmin : ∀ x ∈ A, m ≤ hammingNorm x) :
    A.card = (Fintype.card ι).choose m * (Fintype.card α - 1) ^ m ↔
      A = Finset.univ.filter fun x ↦ hammingNorm x = m :=
  hA.card_eq_choose_mul_pow_iff hq hmin fun _ hmj hj_le ↦
    choose_mul_pow_strictAntiOn hq hm ⟨le_rfl, hmj.le.trans hj_le⟩ ⟨hmj.le, hj_le⟩ hmj

end UniformShellRigidity

/-! ### Nontrivial witnesses on `Fin 2 → ZMod 3` -/

section Witnesses

/-- Nontrivial positive and negative witnesses on `Fin 2 → ZMod 3`: the pair `{![1, 0], ![0, 1]}`
is a support-blowup antichain, whereas `{![1, 0], ![1, 2]}` is not because
`supp ![1, 0] = {0} ⊂ {0, 1} = supp ![1, 2]`. -/
theorem exists_isSupportBlowupAntichain_and_not_zmod_three :
    (∃ A : Finset (Fin 2 → ZMod 3), A.Nonempty ∧ IsSupportBlowupAntichain A) ∧
      ∃ B : Finset (Fin 2 → ZMod 3), ¬ IsSupportBlowupAntichain B := by
  let x₀ : Fin 2 → ZMod 3 := ![1, 0]
  let x₁ : Fin 2 → ZMod 3 := ![0, 1]
  let y : Fin 2 → ZMod 3 := ![1, 2]
  refine ⟨⟨{x₀, x₁}, ⟨x₀, by simp⟩, ?_⟩, ⟨{x₀, y}, ?_⟩⟩
  · refine IsSupportBlowupAntichain.of_constant_hammingNorm (k := 1) fun v hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  · intro hB
    have hss : Function.support x₀ ⊂ Function.support y := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun hEq ↦ ?_⟩
      · fin_cases i
        · simp [y]
        · simp [x₀] at hi
      · have hmem : (1 : Fin 2) ∈ Function.support y := by rw [Function.mem_support]; decide
        rw [← hEq] at hmem; simp [x₀] at hmem
    exact hB x₀ (by simp) y (by simp) hss

/-- Active equality witness on `Fin 2 → ZMod 3` at `m = 2`: the full weight-`2` shell is a
support-blowup antichain satisfying `3 * (2 - 2) ≤ 2` and attains exact cardinality
`2.choose 2 * (3 - 1) ^ 2 = 4`. -/
theorem isSupportBlowupAntichain_weight_two_witness_zmod_three :
    let A : Finset (Fin 2 → ZMod 3) := Finset.univ.filter fun x ↦ hammingNorm x = 2
    IsSupportBlowupAntichain A ∧
      2 ≤ Fintype.card (ZMod 3) ∧
      Fintype.card (ZMod 3) * (Fintype.card (Fin 2) - 2) ≤ Fintype.card (Fin 2) ∧
      (∀ x ∈ A, 2 ≤ hammingNorm x) ∧
      A.card = (Fintype.card (Fin 2)).choose 2 * (Fintype.card (ZMod 3) - 1) ^ 2 ∧
      A.card = 4 := by
  dsimp only
  have hA : IsSupportBlowupAntichain
      (Finset.univ.filter fun x : Fin 2 → ZMod 3 ↦ hammingNorm x = 2) :=
    IsSupportBlowupAntichain.of_constant_hammingNorm fun _ hx ↦ (Finset.mem_filter.mp hx).2
  refine ⟨hA, by simp, by simp, fun _ hx ↦ (Finset.mem_filter.mp hx).2.ge,
    card_filter_hammingNorm_eq 2, by rw [card_filter_hammingNorm_eq]; simp⟩

end Witnesses

end Finset
