module

public import PaperLib.InformationTheory.Cryptography.AccessStructure.Basic

import Mathlib.Tactic.Linarith

/-!
# Compartmented Access Structures, Coalition Reconstruction, and Uniform Privacy

This module develops compartmented access structures with lower bounds (`LCAS`), contiguous
partition constructors indexed by compartment sizes, and coalition-level secret reconstruction,
uniform privacy, and perfect idealness predicates for `PaperLib.SecretSharing.SecretSharingScheme`.

## Main definitions

- `PaperLib.SecretSharing.CompartmentedAccessStructure`,
  `PaperLib.SecretSharing.CompartmentedAccessStructure.compartmentSize`,
  `PaperLib.SecretSharing.CompartmentedAccessStructure.compartmentOf`,
  `PaperLib.SecretSharing.CompartmentedAccessStructure.toAccessStructure`:
  monotone compartmented access structures with lower bounds (`LCAS`) on finite participant and
  compartment index types.
- `PaperLib.SecretSharing.cumulativeSize`, `PaperLib.SecretSharing.indexedParticipant`,
  `PaperLib.SecretSharing.CompartmentedAccessStructure.ofSizes`:
  canonical construction of a contiguous compartmented access structure from compartment sizes.
- `PaperLib.SecretSharing.SecretSharingScheme.CanReconstruct`,
  `PaperLib.SecretSharing.SecretSharingScheme.BlocksUnauthorizedReconstruction`,
  `PaperLib.SecretSharing.SecretSharingScheme.HasUniformPrivacy`,
  `PaperLib.SecretSharing.SecretSharingScheme.IsPerfectIdeal`:
  coalition reconstruction, unauthorized reconstruction blocking, information-theoretic uniform
  privacy, and perfect idealness (`HasUniformPrivacy ∧ IsIdeal`).
- `PaperLib.SecretSharing.additiveTwoPartyScheme`,
  `PaperLib.SecretSharing.compartmentedOfSizesExample`:
  concrete non-vacuity and sharpness witnesses.

## Main results

- `PaperLib.SecretSharing.CompartmentedAccessStructure.sum_compartmentSize`,
  `PaperLib.SecretSharing.CompartmentedAccessStructure.toAccessStructure_unique_eq_threshold`,
  `PaperLib.SecretSharing.CompartmentedAccessStructure.globalThreshold_eq_and_eq_singleton_univ`:
  structural cardinality identities, single-compartment reduction to a threshold access structure,
  and boundary characterization `Γ_L = {P}` when `t_u = n_u` for all `u`.
- `PaperLib.SecretSharing.CompartmentedAccessStructure.notMem_toAccessStructure_singleton_of_two_le`
  excludes singleton coalitions when there are at least two compartments.
- `PaperLib.SecretSharing.SecretSharingScheme.canReconstruct_iff_recover_unique`,
  `PaperLib.SecretSharing.SecretSharingScheme.HasUniformPrivacy.isNoDiscarding`,
  `PaperLib.SecretSharing.additiveTwoPartyScheme_hasUniformPrivacy`,
  `PaperLib.SecretSharing.additiveTwoPartyScheme_isPerfectIdeal`,
  `PaperLib.SecretSharing.compartmentedOfSizesExample_props`:
  reconstruction equivalence, privacy-to-no-discarding implication, and verified witness properties.

## References

- D. R. Stinson, "An explication of secret sharing schemes", *Designs, Codes and Cryptography*
  **2** (1992), 357–390, doi:10.1007/bf00125203.
- X. Wang, C. Xiang, and F.-W. Fu, "Secret sharing schemes for compartmented access structures",
  *Cryptography and Communications* **8** (2016), 379–390, doi:10.1007/s12095-016-0205-6.
- Q. Chen, C. Tang, and Z. Lin, "Efficient explicit constructions of compartmented secret sharing
  schemes", *Designs, Codes and Cryptography* **87** (2019), 2553–2573,
  doi:10.1007/s10623-019-00657-2.
* Jian Ding, Zhiyuan Guo, Hongju Li, Yuying Man, *Cryptanalysis of a Class of Ideal Secret
  Sharing Schemes Based on the CRT for Polynomial Rings*, arXiv:2610.06312 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SecretSharing

open Finset

/-! ### Compartmented Access Structures with Lower Bounds (LCAS) -/

/-- A compartmented access structure with lower bounds (`LCAS`) on a finite participant set `P`
partitioned into compartments indexed by `ι`, with positive compartment thresholds `t_i ≤ |γ_i|`
and a global threshold `t` satisfying `∑ i, t_i ≤ t ≤ |P|`. -/
@[ext]
structure CompartmentedAccessStructure (P ι : Type*) [Fintype P] [Fintype ι] [DecidableEq P] where
  /-- The compartments `γ_i ⊆ P` partitioning the participant set. -/
  compartment : ι → Finset P
  /-- The compartment lower-bound thresholds `t_i`. -/
  compartmentThreshold : ι → ℕ
  /-- The global threshold `t`. -/
  globalThreshold : ℕ
  /-- Distinct compartments are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (compartment i) (compartment j))
  /-- The compartments cover all participants `P`. -/
  biUnion_compartment : univ.biUnion compartment = univ
  /-- Every compartment threshold is strictly positive: `0 < t_i`. -/
  compartmentThreshold_pos : ∀ i : ι, 0 < compartmentThreshold i
  /-- Every compartment threshold is at most the compartment size: `t_i ≤ |γ_i|`. -/
  compartmentThreshold_le : ∀ i : ι, compartmentThreshold i ≤ (compartment i).card
  /-- The global threshold is at least the sum of compartment thresholds: `∑ i, t_i ≤ t`. -/
  sum_compartmentThreshold_le : ∑ i : ι, compartmentThreshold i ≤ globalThreshold
  /-- The global threshold is at most the total number of participants: `t ≤ |P|`. -/
  globalThreshold_le : globalThreshold ≤ Fintype.card P

namespace CompartmentedAccessStructure

section Basic

variable {P ι : Type*} [Fintype P] [Fintype ι] [DecidableEq P]
  (cs : CompartmentedAccessStructure P ι)

/-- The cardinality `n_i = |γ_i|` of compartment `i`. -/
@[expose] def compartmentSize (i : ι) : ℕ :=
  (cs.compartment i).card

/-- Definitional unfolding of `CompartmentedAccessStructure.compartmentSize`. -/
theorem compartmentSize_def (i : ι) :
    cs.compartmentSize i = (cs.compartment i).card :=
  rfl

/-- Evaluation of `CompartmentedAccessStructure.compartmentSize`. -/
@[simp, grind =]
theorem compartmentSize_eq_card (i : ι) :
    cs.compartmentSize i = (cs.compartment i).card :=
  rfl

/-- Every compartment has strictly positive cardinality `0 < n_i`. -/
theorem compartmentSize_pos (i : ι) : 0 < cs.compartmentSize i :=
  (cs.compartmentThreshold_pos i).trans_le (cs.compartmentThreshold_le i)

/-- The sum of the compartment sizes equals `Fintype.card P`. -/
theorem sum_compartmentSize : ∑ i : ι, cs.compartmentSize i = Fintype.card P := by
  simp_rw [compartmentSize_def]
  rw [← card_biUnion (fun i _ j _ hij ↦ cs.pairwise_disjoint hij),
    cs.biUnion_compartment, card_univ]

/-- Every compartment size is bounded above by `Fintype.card P`. -/
theorem compartmentSize_le (u : ι) : cs.compartmentSize u ≤ Fintype.card P := by
  rw [compartmentSize_def, ← card_univ]
  exact card_le_card (subset_univ _)

/-- Every compartment threshold is bounded above by the global threshold: `t_u ≤ t`. -/
theorem compartmentThreshold_le_globalThreshold (u : ι) :
    cs.compartmentThreshold u ≤ cs.globalThreshold :=
  (single_le_sum (fun i _ ↦ Nat.zero_le (cs.compartmentThreshold i)) (mem_univ u)).trans
    cs.sum_compartmentThreshold_le

/-- The complement `P \ γ_u` has cardinality `|P| - n_u`. -/
theorem card_compl_compartment (u : ι) :
    (univ \ cs.compartment u).card = Fintype.card P - cs.compartmentSize u := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, compartmentSize_def]

/-- Whenever there are at least two compartments (`2 ≤ Fintype.card ι`), every compartment `u`
admits a distinct compartment `w ≠ u`. -/
theorem exists_ne_compartment (h2 : 2 ≤ Fintype.card ι) (u : ι) :
    ∃ w : ι, w ≠ u := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne u

/-- Every participant `p : P` belongs to a unique compartment `γ_u`. -/
theorem existsUnique_mem_compartment (p : P) : ∃! u : ι, p ∈ cs.compartment u := by
  have hmem : p ∈ univ.biUnion cs.compartment := by
    rw [cs.biUnion_compartment]
    exact mem_univ p
  obtain ⟨u, _, hu⟩ := mem_biUnion.mp hmem
  refine ⟨u, hu, fun w hw ↦ ?_⟩
  by_contra hwu
  exact Finset.disjoint_left.mp (cs.pairwise_disjoint hwu) hw hu

/-- The unique compartment index `u : ι` containing participant `p : P`. -/
noncomputable def compartmentOf (p : P) : ι :=
  Classical.choose (cs.existsUnique_mem_compartment p).exists

/-- Every participant `p` belongs to its assigned compartment `cs.compartmentOf p`. -/
@[simp]
theorem mem_compartment_compartmentOf (p : P) :
    p ∈ cs.compartment (cs.compartmentOf p) :=
  Classical.choose_spec (cs.existsUnique_mem_compartment p).exists

/-- A participant `p` belongs to `γ_u` if and only if `cs.compartmentOf p = u`. -/
@[simp]
theorem compartmentOf_eq_iff (p : P) (u : ι) :
    cs.compartmentOf p = u ↔ p ∈ cs.compartment u := by
  obtain ⟨u₀, _, huniq⟩ := cs.existsUnique_mem_compartment p
  constructor
  · rintro rfl
    exact cs.mem_compartment_compartmentOf p
  · intro hpu
    exact (huniq _ (cs.mem_compartment_compartmentOf p)).trans (huniq _ hpu).symm

/-- The monotone `PaperLib.SecretSharing.AccessStructure P` associated with a compartmented access
structure with lower bounds (`LCAS`): `A` is authorized iff `t_i ≤ |A ∩ γ_i|` for all `i` and
`t ≤ |A|`. -/
@[expose] def toAccessStructure : AccessStructure P where
  authorized :=
    {A : Finset P |
      (∀ i : ι, cs.compartmentThreshold i ≤ (A ∩ cs.compartment i).card) ∧
        cs.globalThreshold ≤ A.card}
  mono' _ _ hAB hA :=
    ⟨fun i ↦ le_trans (hA.1 i) (card_le_card (inter_subset_inter hAB Subset.rfl)),
      le_trans hA.2 (card_le_card hAB)⟩

/-- Membership in `cs.toAccessStructure` coincides with satisfying all compartment thresholds and
the global threshold. -/
theorem mem_toAccessStructure_iff {A : Finset P} :
    A ∈ cs.toAccessStructure ↔
      (∀ i : ι, cs.compartmentThreshold i ≤ (A ∩ cs.compartment i).card) ∧
        cs.globalThreshold ≤ A.card :=
  Iff.rfl

/-- The full participant set `univ : Finset P` is always authorized in `cs.toAccessStructure`. -/
theorem univ_mem_toAccessStructure :
    (univ : Finset P) ∈ cs.toAccessStructure := by
  rw [mem_toAccessStructure_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [univ_inter]
    exact cs.compartmentThreshold_le i
  · rw [card_univ]
    exact cs.globalThreshold_le

/-- When there is a single compartment (`Unique ι`), the compartmented access structure reduces to
the `(t, n)`-threshold access structure `AccessStructure.threshold P cs.globalThreshold`. -/
theorem toAccessStructure_unique_eq_threshold [Unique ι] :
    cs.toAccessStructure = AccessStructure.threshold P cs.globalThreshold := by
  ext A
  change A ∈ cs.toAccessStructure ↔ A ∈ AccessStructure.threshold P cs.globalThreshold
  rw [mem_toAccessStructure_iff, AccessStructure.mem_threshold]
  constructor
  · exact And.right
  · intro hA
    refine ⟨fun i ↦ ?_, hA⟩
    have hsub : cs.compartment default = univ := by
      have hbi := cs.biUnion_compartment
      simpa [Finset.univ_unique] using hbi
    have hi : i = default := Unique.eq_default i
    rw [hi, hsub, inter_univ]
    exact (cs.compartmentThreshold_le_globalThreshold default).trans hA

/-- Whenever there are at least two compartments (`2 ≤ Fintype.card ι`), no singleton `{p}` is
authorized in `cs.toAccessStructure`. -/
theorem notMem_toAccessStructure_singleton_of_two_le
    (h2 : 2 ≤ Fintype.card ι) (p : P) :
    ({p} : Finset P) ∉ cs.toAccessStructure := by
  intro hmem
  have hglob : cs.globalThreshold ≤ ({p} : Finset P).card :=
    (cs.mem_toAccessStructure_iff.mp hmem).2
  have hsum : 2 ≤ ∑ i : ι, cs.compartmentThreshold i := by
    calc
      2 ≤ Fintype.card ι := h2
      _ = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i : ι, cs.compartmentThreshold i :=
        sum_le_sum fun i _ ↦ cs.compartmentThreshold_pos i
  have := hsum.trans cs.sum_compartmentThreshold_le
  rw [card_singleton] at hglob
  omega

/-- If every compartment satisfies `t_u = n_u`, then `t = |P|` and the only authorized coalition in
`cs.toAccessStructure` is the full participant set `univ`. -/
theorem globalThreshold_eq_and_eq_singleton_univ
    (hall : ∀ u : ι, cs.compartmentThreshold u = cs.compartmentSize u) :
    cs.globalThreshold = Fintype.card P ∧
      cs.toAccessStructure.authorized = {(univ : Finset P)} := by
  have hsum : ∑ u : ι, cs.compartmentThreshold u = Fintype.card P := by
    simp_rw [hall]
    exact cs.sum_compartmentSize
  have hle1 := cs.sum_compartmentThreshold_le
  have hle2 := cs.globalThreshold_le
  have ht : cs.globalThreshold = Fintype.card P := by omega
  refine ⟨ht, Set.ext fun A ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  change A ∈ cs.toAccessStructure ↔ A = univ
  constructor
  · intro hA
    have hA_le : A.card ≤ Fintype.card P := card_le_univ A
    have hA_ge : cs.globalThreshold ≤ A.card := (cs.mem_toAccessStructure_iff.mp hA).2
    exact eq_univ_of_card A (by omega)
  · rintro rfl
    exact cs.univ_mem_toAccessStructure

end Basic

end CompartmentedAccessStructure

/-! ### Contiguous Compartment Partition from Sizes -/

/-- Cumulative compartment size `N_j = ∑_{i < j} n_i` for a sequence of compartment sizes
`sizes : Fin q → ℕ`. -/
@[expose] def cumulativeSize {q : ℕ} (sizes : Fin q → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin q ↦ i.val < j), sizes i

/-- Definitional unfolding of `PaperLib.SecretSharing.cumulativeSize`. -/
theorem cumulativeSize_def {q : ℕ} (sizes : Fin q → ℕ) (j : ℕ) :
    cumulativeSize sizes j =
      ∑ i ∈ univ.filter (fun i : Fin q ↦ i.val < j), sizes i :=
  rfl

/-- At `j = 0`, the cumulative compartment size is `0`. -/
@[simp]
theorem cumulativeSize_zero {q : ℕ} (sizes : Fin q → ℕ) :
    cumulativeSize sizes 0 = 0 := by
  simp [cumulativeSize_def]

/-- At `j = q`, the cumulative compartment size equals the total number of participants
`∑ i, sizes i`. -/
@[simp]
theorem cumulativeSize_q {q : ℕ} (sizes : Fin q → ℕ) :
    cumulativeSize sizes q = ∑ i : Fin q, sizes i := by
  have hfilter : univ.filter (fun i : Fin q ↦ i.val < q) = univ :=
    filter_true_of_mem fun i _ ↦ i.isLt
  rw [cumulativeSize_def, hfilter]

/-- Stepping `cumulativeSize` from `u.1` to `u.1 + 1` adds `sizes u`. -/
theorem cumulativeSize_succ {q : ℕ} (sizes : Fin q → ℕ) (u : Fin q) :
    cumulativeSize sizes (u.val + 1) = cumulativeSize sizes u.val + sizes u := by
  have hdisj : Disjoint (univ.filter (fun i : Fin q ↦ i.val < u.val)) {u} := by
    rw [disjoint_singleton_right, mem_filter]
    intro h
    exact Nat.lt_irrefl u.val h.2
  have hunion :
      univ.filter (fun i : Fin q ↦ i.val < u.val + 1) =
        univ.filter (fun i : Fin q ↦ i.val < u.val) ∪ {u} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq)
    · rintro (hlt | rfl)
      · exact Nat.lt_succ_of_lt hlt
      · exact Nat.lt_succ_self _
  rw [cumulativeSize_def, hunion, sum_union hdisj, sum_singleton, ← cumulativeSize_def]

/-- Monotonicity of `cumulativeSize`. -/
theorem cumulativeSize_mono {q : ℕ} (sizes : Fin q → ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    cumulativeSize sizes j₁ ≤ cumulativeSize sizes j₂ := by
  apply sum_le_sum_of_subset
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le h⟩

/-- The cumulative compartment bound `N_u + n_u ≤ ∑ i, n_i`. -/
theorem cumulativeSize_add_le_total {q : ℕ} (sizes : Fin q → ℕ) (u : Fin q) :
    cumulativeSize sizes u.val + sizes u ≤ ∑ i : Fin q, sizes i := by
  rw [← cumulativeSize_succ, ← cumulativeSize_q]
  exact cumulativeSize_mono sizes u.isLt

/-- The global participant index `P_{u, v} = P_{N_u + v}` for the `v`-th participant of
compartment `u` under contiguous compartment sizes `sizes : Fin q → ℕ`. -/
@[expose] def indexedParticipant {q : ℕ} (sizes : Fin q → ℕ) (u : Fin q) (v : Fin (sizes u)) :
    Fin (∑ i : Fin q, sizes i) :=
  ⟨cumulativeSize sizes u.val + v.val,
    (Nat.add_lt_add_left v.isLt _).trans_le (cumulativeSize_add_le_total sizes u)⟩

/-- Coordinate formula for `indexedParticipant`: its underlying index is `N_u + v`. -/
@[simp, grind =]
theorem indexedParticipant_val {q : ℕ} (sizes : Fin q → ℕ) (u : Fin q) (v : Fin (sizes u)) :
    (indexedParticipant sizes u v).val = cumulativeSize sizes u.val + v.val :=
  rfl

/-- `indexedParticipant` is injective in `(u, v)`. -/
theorem indexedParticipant_injective {q : ℕ} (sizes : Fin q → ℕ) :
    Function.Injective (fun p : (u : Fin q) × Fin (sizes u) ↦
      indexedParticipant sizes p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hval : cumulativeSize sizes u₁.val + v₁.val = cumulativeSize sizes u₂.val + v₂.val :=
    congrArg Fin.val heq
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · have hstep : u₁.val + 1 ≤ u₂.val := Nat.succ_le_of_lt hlt
    have hle :
        cumulativeSize sizes u₁.val + sizes u₁ ≤ cumulativeSize sizes u₂.val := by
      rw [← cumulativeSize_succ]
      exact cumulativeSize_mono sizes hstep
    have := v₁.isLt
    omega
  · have hv : v₁ = v₂ := Fin.ext (by omega)
    subst hv
    rfl
  · have hstep : u₂.val + 1 ≤ u₁.val := Nat.succ_le_of_lt hgt
    have hle :
        cumulativeSize sizes u₂.val + sizes u₂ ≤ cumulativeSize sizes u₁.val := by
      rw [← cumulativeSize_succ]
      exact cumulativeSize_mono sizes hstep
    have := v₂.isLt
    omega

namespace CompartmentedAccessStructure

private theorem card_contiguousCompartment {q : ℕ} (sizes : Fin q → ℕ) (u : Fin q) :
    (univ.filter fun θ : Fin (∑ i : Fin q, sizes i) ↦
      cumulativeSize sizes u.val ≤ θ.val ∧
        θ.val < cumulativeSize sizes u.val + sizes u).card = sizes u := by
  have hbij :
      (univ.filter fun θ : Fin (∑ i : Fin q, sizes i) ↦
        cumulativeSize sizes u.val ≤ θ.val ∧
          θ.val < cumulativeSize sizes u.val + sizes u).card =
        (univ : Finset (Fin (sizes u))).card := by
    symm
    refine card_bij (fun v _ ↦ indexedParticipant sizes u v) ?_ ?_ ?_
    · intro v _
      rw [mem_filter]
      exact ⟨mem_univ _, Nat.le_add_right _ _, Nat.add_lt_add_left v.isLt _⟩
    · intro v₁ _ v₂ _ heq
      have h := @indexedParticipant_injective _ sizes ⟨u, v₁⟩ ⟨u, v₂⟩ heq
      exact eq_of_heq (Sigma.ext_iff.mp h).2
    · intro θ hθ
      rcases (mem_filter.mp hθ).2 with ⟨hle, hlt⟩
      refine ⟨⟨θ.val - cumulativeSize sizes u.val, by omega⟩, mem_univ _, ?_⟩
      apply Fin.ext
      dsimp [indexedParticipant]
      omega
  rw [hbij, card_fin]

/-- Construct a contiguous `CompartmentedAccessStructure` on `Fin (∑ i, sizes i)` with
`q` compartments `γ_u = {θ | N_u ≤ θ < N_u + n_u}` of prescribed sizes `n_u = sizes u`,
compartment thresholds `t_u = thresh u`, and global threshold `t`. -/
@[expose] def ofSizes {q : ℕ} (sizes thresh : Fin q → ℕ) (t : ℕ)
    (ht_pos : ∀ i : Fin q, 0 < thresh i)
    (ht_le : ∀ i : Fin q, thresh i ≤ sizes i)
    (hsum_le : ∑ i : Fin q, thresh i ≤ t)
    (ht_total : t ≤ ∑ i : Fin q, sizes i) :
    CompartmentedAccessStructure (Fin (∑ i : Fin q, sizes i)) (Fin q) where
  compartment u :=
    univ.filter fun θ : Fin (∑ i : Fin q, sizes i) ↦
      cumulativeSize sizes u.val ≤ θ.val ∧ θ.val < cumulativeSize sizes u.val + sizes u
  compartmentThreshold := thresh
  globalThreshold := t
  pairwise_disjoint := by
    intro i j hij
    rw [disjoint_filter]
    intro θ _ hi hj
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have := cumulativeSize_mono sizes (Nat.succ_le_of_lt hlt)
      rw [cumulativeSize_succ] at this
      omega
    · have := cumulativeSize_mono sizes (Nat.succ_le_of_lt hlt)
      rw [cumulativeSize_succ] at this
      omega
  biUnion_compartment := by
    ext θ
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, iff_true]
    have hex_nat :
        ∃ k : ℕ, ∃ _ : k < q, θ.val < cumulativeSize sizes (k + 1) := by
      by_contra hnone
      push Not at hnone
      rcases eq_or_ne q 0 with rfl | hq
      · exact Fin.elim0 (Fin.cast (by simp) θ)
      · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
        have hlt_q : q - 1 < q := Nat.sub_lt hq_pos Nat.one_pos
        have h1 := hnone (q - 1) hlt_q
        rw [Nat.sub_add_cancel hq_pos, cumulativeSize_q] at h1
        exact not_lt_of_ge h1 θ.isLt
    classical
    let umin : ℕ := Nat.find hex_nat
    obtain ⟨humin_lt, humin_upper⟩ := Nat.find_spec hex_nat
    let u : Fin q := ⟨umin, humin_lt⟩
    refine ⟨u, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos umin with hu0 | hu_pos
      · have : u.val = 0 := hu0
        rw [this, cumulativeSize_zero]
        exact Nat.zero_le _
      · have hprev : umin - 1 < umin := Nat.sub_lt hu_pos Nat.one_pos
        have hqm1 : umin - 1 < q := hprev.trans humin_lt
        by_contra hlt_θ
        have hlt_cum : θ.val < cumulativeSize sizes ((umin - 1) + 1) := by
          have heq : umin - 1 + 1 = u.val := Nat.sub_add_cancel hu_pos
          rw [heq]
          exact not_le.mp hlt_θ
        exact Nat.find_min hex_nat hprev ⟨hqm1, hlt_cum⟩
    · rw [← cumulativeSize_succ]
      exact humin_upper
  compartmentThreshold_pos := ht_pos
  compartmentThreshold_le u := by
    rw [card_contiguousCompartment sizes u]
    exact ht_le u
  sum_compartmentThreshold_le := hsum_le
  globalThreshold_le := by
    rwa [Fintype.card_fin]

/-- Membership characterization in a compartment of `CompartmentedAccessStructure.ofSizes`. -/
@[simp]
theorem mem_ofSizes_compartment_iff {q : ℕ} {sizes thresh : Fin q → ℕ} {t : ℕ}
    {ht_pos : ∀ i : Fin q, 0 < thresh i}
    {ht_le : ∀ i : Fin q, thresh i ≤ sizes i}
    {hsum_le : ∑ i : Fin q, thresh i ≤ t}
    {ht_total : t ≤ ∑ i : Fin q, sizes i}
    (u : Fin q) (θ : Fin (∑ i : Fin q, sizes i)) :
    θ ∈ (ofSizes sizes thresh t ht_pos ht_le hsum_le ht_total).compartment u ↔
      cumulativeSize sizes u.val ≤ θ.val ∧ θ.val < cumulativeSize sizes u.val + sizes u := by
  simp [ofSizes]

/-- The cardinality of compartment `u` in `ofSizes sizes thresh t ...` equals `sizes u`. -/
@[simp]
theorem card_ofSizes_compartment {q : ℕ} {sizes thresh : Fin q → ℕ} {t : ℕ}
    {ht_pos : ∀ i : Fin q, 0 < thresh i}
    {ht_le : ∀ i : Fin q, thresh i ≤ sizes i}
    {hsum_le : ∑ i : Fin q, thresh i ≤ t}
    {ht_total : t ≤ ∑ i : Fin q, sizes i} (u : Fin q) :
    ((ofSizes sizes thresh t ht_pos ht_le hsum_le ht_total).compartment u).card = sizes u := by
  have hbij :
      ((ofSizes sizes thresh t ht_pos ht_le hsum_le ht_total).compartment u).card =
        (univ : Finset (Fin (sizes u))).card := by
    symm
    refine card_bij (fun v _ ↦ indexedParticipant sizes u v) ?_ ?_ ?_
    · intro v _
      rw [mem_ofSizes_compartment_iff]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left v.isLt _⟩
    · intro v₁ _ v₂ _ heq
      have h := @indexedParticipant_injective _ sizes ⟨u, v₁⟩ ⟨u, v₂⟩ heq
      exact eq_of_heq (Sigma.ext_iff.mp h).2
    · intro θ hθ
      rw [mem_ofSizes_compartment_iff] at hθ
      refine ⟨⟨θ.val - cumulativeSize sizes u.val, by omega⟩, mem_univ _, ?_⟩
      apply Fin.ext
      dsimp [indexedParticipant]
      omega
  rw [hbij, card_fin]

/-- The `compartmentSize` of `ofSizes sizes thresh t ...` at compartment `u` equals `sizes u`. -/
theorem ofSizes_compartmentSize {q : ℕ} {sizes thresh : Fin q → ℕ} {t : ℕ}
    {ht_pos : ∀ i : Fin q, 0 < thresh i}
    {ht_le : ∀ i : Fin q, thresh i ≤ sizes i}
    {hsum_le : ∑ i : Fin q, thresh i ≤ t}
    {ht_total : t ≤ ∑ i : Fin q, sizes i} (u : Fin q) :
    (ofSizes sizes thresh t ht_pos ht_le hsum_le ht_total).compartmentSize u = sizes u :=
  card_ofSizes_compartment u

/-- Every `indexedParticipant sizes u v` belongs to compartment `u` of `ofSizes`. -/
theorem indexedParticipant_mem_ofSizes_compartment {q : ℕ} {sizes thresh : Fin q → ℕ} {t : ℕ}
    {ht_pos : ∀ i : Fin q, 0 < thresh i}
    {ht_le : ∀ i : Fin q, thresh i ≤ sizes i}
    {hsum_le : ∑ i : Fin q, thresh i ≤ t}
    {ht_total : t ≤ ∑ i : Fin q, sizes i} (u : Fin q) (v : Fin (sizes u)) :
    indexedParticipant sizes u v ∈
      (ofSizes sizes thresh t ht_pos ht_le hsum_le ht_total).compartment u := by
  rw [mem_ofSizes_compartment_iff]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left v.isLt _⟩

end CompartmentedAccessStructure

/-! ### Coalition Reconstruction, Uniform Privacy, and Perfect Idealness -/

namespace SecretSharingScheme

variable {P S Rand : Type*} {Share : P → Type*}

/-- A coalition `A : Finset P` *can reconstruct the secret* in `ℛ` if there exists a
reconstruction function `reco : ((i : A) → Share i.1) → S` recovering every admissible secret
`s ∈ ℛ.secrets` across all randomness values `r : Rand`. -/
@[expose] def CanReconstruct (ℛ : SecretSharingScheme P S Rand Share) (A : Finset P) : Prop :=
  ∃ reco : ((i : A) → Share i.val) → S,
    ∀ s ∈ ℛ.secrets, ∀ r : Rand, reco (fun i ↦ ℛ.share s r i.val) = s

/-- Definitional unfolding of `SecretSharingScheme.CanReconstruct`. -/
theorem canReconstruct_def (ℛ : SecretSharingScheme P S Rand Share) (A : Finset P) :
    ℛ.CanReconstruct A =
      (∃ reco : ((i : A) → Share i.val) → S,
        ∀ s ∈ ℛ.secrets, ∀ r : Rand, reco (fun i ↦ ℛ.share s r i.val) = s) :=
  rfl

/-- Equivalence characterization of `SecretSharingScheme.CanReconstruct`. -/
@[grind =]
theorem canReconstruct_iff {ℛ : SecretSharingScheme P S Rand Share} {A : Finset P} :
    ℛ.CanReconstruct A ↔
      ∃ reco : ((i : A) → Share i.val) → S,
        ∀ s ∈ ℛ.secrets, ∀ r : Rand, reco (fun i ↦ ℛ.share s r i.val) = s :=
  Iff.rfl

/-- Reconstructibility is monotone with respect to coalition inclusion `A ⊆ B`. -/
theorem CanReconstruct.mono {ℛ : SecretSharingScheme P S Rand Share} {A B : Finset P}
    (hAB : A ⊆ B) (hA : ℛ.CanReconstruct A) : ℛ.CanReconstruct B := by
  obtain ⟨reco, hreco⟩ := hA
  exact ⟨fun sh ↦ reco (fun i ↦ sh ⟨i.val, hAB i.property⟩), fun s hs r ↦ hreco s hs r⟩

/-- A coalition `A` can reconstruct the secret in `ℛ` if and only if the restricted shares on `A`
uniquely determine every admissible secret `s ∈ ℛ.secrets`. -/
theorem canReconstruct_iff_recover_unique (ℛ : SecretSharingScheme P S Rand Share)
    (A : Finset P) :
    ℛ.CanReconstruct A ↔
      ∀ s₁ ∈ ℛ.secrets, ∀ s₂ ∈ ℛ.secrets, ∀ r₁ r₂ : Rand,
        (∀ i ∈ A, ℛ.share s₁ r₁ i = ℛ.share s₂ r₂ i) → s₁ = s₂ := by
  constructor
  · rintro ⟨reco, hreco⟩ s₁ hs₁ s₂ hs₂ r₁ r₂ hsh
    have hfun : (fun i : A ↦ ℛ.share s₁ r₁ i.val) = (fun i : A ↦ ℛ.share s₂ r₂ i.val) := by
      ext i
      exact hsh i.val i.property
    rw [← hreco s₁ hs₁ r₁, ← hreco s₂ hs₂ r₂, hfun]
  · intro huniq
    classical
    obtain ⟨s₀, _⟩ := ℛ.secrets_nonempty
    have : Nonempty S := ⟨s₀⟩
    let reco : ((i : A) → Share i.val) → S := fun y ↦
      Classical.epsilon fun s' ↦
        s' ∈ ℛ.secrets ∧ ∃ r : Rand, (fun i : A ↦ ℛ.share s' r i.val) = y
    refine ⟨reco, fun s hs r ↦ ?_⟩
    have hex : ∃ s' : S,
        s' ∈ ℛ.secrets ∧ ∃ r' : Rand,
          (fun i : A ↦ ℛ.share s' r' i.val) = (fun i : A ↦ ℛ.share s r i.val) :=
      ⟨s, hs, r, rfl⟩
    obtain ⟨hs', r', hsh⟩ := Classical.epsilon_spec hex
    exact huniq _ hs' s hs r' r fun i hi ↦ congrFun hsh ⟨i, hi⟩

/-- Every authorized coalition `A ∈ ℛ.access` can reconstruct the secret in `ℛ`. -/
theorem isCorrectOn_access (ℛ : SecretSharingScheme P S Rand Share) :
    ∀ A ∈ ℛ.access, ℛ.CanReconstruct A := by
  intro A hA
  rw [canReconstruct_iff_recover_unique]
  exact ℛ.recover_unique A hA

/-- Security against unauthorized reconstruction: no coalition `B ∉ ℛ.access` can reconstruct
the secret in `ℛ`. -/
@[expose] def BlocksUnauthorizedReconstruction
    (ℛ : SecretSharingScheme P S Rand Share) : Prop :=
  ∀ B ∉ ℛ.access, ¬ ℛ.CanReconstruct B

/-- Definitional unfolding of `BlocksUnauthorizedReconstruction`. -/
theorem blocksUnauthorizedReconstruction_def (ℛ : SecretSharingScheme P S Rand Share) :
    ℛ.BlocksUnauthorizedReconstruction = (∀ B ∉ ℛ.access, ¬ ℛ.CanReconstruct B) :=
  rfl

/-- Equivalence characterization of `BlocksUnauthorizedReconstruction`. -/
@[grind =]
theorem blocksUnauthorizedReconstruction_iff {ℛ : SecretSharingScheme P S Rand Share} :
    ℛ.BlocksUnauthorizedReconstruction ↔ ∀ B ∉ ℛ.access, ¬ ℛ.CanReconstruct B :=
  Iff.rfl

/-- Combinatorial no-discarding implies unauthorized reconstruction is impossible whenever
`2 ≤ ℛ.secrets.card` and `Rand` is nonempty. -/
theorem IsNoDiscarding.blocksUnauthorizedReconstruction
    {ℛ : SecretSharingScheme P S Rand Share}
    (hsec : 2 ≤ ℛ.secrets.card) [Nonempty Rand] (hnd : ℛ.IsNoDiscarding) :
    ℛ.BlocksUnauthorizedReconstruction := by
  intro B hB hrec
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := one_lt_card.mp (by omega : 1 < ℛ.secrets.card)
  obtain ⟨r₁⟩ := ‹Nonempty Rand›
  obtain ⟨r₂, hr₂⟩ := hnd B hB s₁ hs₁ r₁ s₂ hs₂
  rw [canReconstruct_iff_recover_unique] at hrec
  exact hne (hrec s₁ hs₁ s₂ hs₂ r₁ r₂ fun i hi ↦ (hr₂ i hi).symm)

/-- Contrapositive: if an unauthorized coalition `B ∉ ℛ.access` can reconstruct the secret when
`2 ≤ ℛ.secrets.card` and `Rand` is nonempty, then `ℛ` fails `IsNoDiscarding`. -/
theorem CanReconstruct.not_isNoDiscarding
    {ℛ : SecretSharingScheme P S Rand Share} {B : Finset P}
    (hsec : 2 ≤ ℛ.secrets.card) [Nonempty Rand]
    (hB : B ∉ ℛ.access) (hrec : ℛ.CanReconstruct B) :
    ¬ ℛ.IsNoDiscarding :=
  fun hnd ↦ hnd.blocksUnauthorizedReconstruction hsec B hB hrec

/-- Information-theoretic uniform perfect privacy for finite randomness: for every unauthorized
coalition `B ∉ ℛ.access`, every view `v : (i : B) → Share i.1` occurs with equal multiplicity
over `r : Rand` under all pairs of admissible secrets `s₁, s₂ ∈ ℛ.secrets`. -/
@[expose] def HasUniformPrivacy (ℛ : SecretSharingScheme P S Rand Share)
    [Fintype Rand] [∀ i, DecidableEq (Share i)] : Prop :=
  ∀ B ∉ ℛ.access, ∀ (v : (i : B) → Share i.val),
    ∀ s₁ ∈ ℛ.secrets, ∀ s₂ ∈ ℛ.secrets,
      ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₁ r i.val) = v).card =
        ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₂ r i.val) = v).card

/-- Definitional unfolding of `HasUniformPrivacy`. -/
theorem hasUniformPrivacy_def (ℛ : SecretSharingScheme P S Rand Share)
    [Fintype Rand] [∀ i, DecidableEq (Share i)] :
    ℛ.HasUniformPrivacy =
      (∀ B ∉ ℛ.access, ∀ (v : (i : B) → Share i.val),
        ∀ s₁ ∈ ℛ.secrets, ∀ s₂ ∈ ℛ.secrets,
          ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₁ r i.val) = v).card =
            ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₂ r i.val) = v).card) :=
  rfl

/-- Equivalence characterization of `HasUniformPrivacy`. -/
@[grind =]
theorem hasUniformPrivacy_iff {ℛ : SecretSharingScheme P S Rand Share}
    [Fintype Rand] [∀ i, DecidableEq (Share i)] :
    ℛ.HasUniformPrivacy ↔
      ∀ B ∉ ℛ.access, ∀ (v : (i : B) → Share i.val),
        ∀ s₁ ∈ ℛ.secrets, ∀ s₂ ∈ ℛ.secrets,
          ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₁ r i.val) = v).card =
            ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₂ r i.val) = v).card :=
  Iff.rfl

/-- Uniform perfect privacy implies the combinatorial no-discarding condition. -/
theorem HasUniformPrivacy.isNoDiscarding
    {ℛ : SecretSharingScheme P S Rand Share} [Fintype Rand] [∀ i, DecidableEq (Share i)]
    (hpriv : ℛ.HasUniformPrivacy) :
    ℛ.IsNoDiscarding := by
  intro B hB s₀ hs₀ r₀ s' hs'
  let v : (i : B) → Share i.val := fun i ↦ ℛ.share s₀ r₀ i.val
  have hr₀_mem : r₀ ∈ (univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s₀ r i.val) = v :=
    mem_filter.mpr ⟨mem_univ r₀, rfl⟩
  have hpos :
      0 < ((univ : Finset Rand).filter fun r ↦ (fun i : B ↦ ℛ.share s' r i.val) = v).card := by
    rw [← hpriv B hB v s₀ hs₀ s' hs']
    exact card_pos.mpr ⟨r₀, hr₀_mem⟩
  obtain ⟨r', hr'⟩ := card_pos.mp hpos
  have hr'_eq : (fun i : B ↦ ℛ.share s' r' i.val) = v := (mem_filter.mp hr').2
  exact ⟨r', fun j hj ↦ congrFun hr'_eq ⟨j, hj⟩⟩

/-- Uniform perfect privacy implies unauthorized reconstruction is impossible whenever
`2 ≤ ℛ.secrets.card` and `Rand` is nonempty. -/
theorem HasUniformPrivacy.blocksUnauthorizedReconstruction
    {ℛ : SecretSharingScheme P S Rand Share} [Fintype Rand] [Nonempty Rand]
    [∀ i, DecidableEq (Share i)]
    (hsec : 2 ≤ ℛ.secrets.card) (hpriv : ℛ.HasUniformPrivacy) :
    ℛ.BlocksUnauthorizedReconstruction :=
  hpriv.isNoDiscarding.blocksUnauthorizedReconstruction hsec

/-- Contrapositive: if an unauthorized coalition `B ∉ ℛ.access` can reconstruct the secret when
`2 ≤ ℛ.secrets.card` and `Rand` is nonempty, then `ℛ` fails `HasUniformPrivacy`. -/
theorem CanReconstruct.not_hasUniformPrivacy
    {ℛ : SecretSharingScheme P S Rand Share} {B : Finset P} [Fintype Rand] [Nonempty Rand]
    [∀ i, DecidableEq (Share i)]
    (hsec : 2 ≤ ℛ.secrets.card) (hB : B ∉ ℛ.access) (hrec : ℛ.CanReconstruct B) :
    ¬ ℛ.HasUniformPrivacy :=
  fun hpriv ↦ hpriv.blocksUnauthorizedReconstruction hsec B hB hrec

/-- A secret sharing scheme is *perfect and ideal* if it has both uniform perfect privacy and
information rate `1`. -/
@[expose] def IsPerfectIdeal [Fintype P] [Nonempty P] [Fintype Rand] [∀ i, DecidableEq (Share i)]
    (ℛ : SecretSharingScheme P S Rand Share) : Prop :=
  ℛ.HasUniformPrivacy ∧ ℛ.IsIdeal

/-- Definitional unfolding of `IsPerfectIdeal`. -/
theorem isPerfectIdeal_def [Fintype P] [Nonempty P] [Fintype Rand] [∀ i, DecidableEq (Share i)]
    (ℛ : SecretSharingScheme P S Rand Share) :
    ℛ.IsPerfectIdeal = (ℛ.HasUniformPrivacy ∧ ℛ.IsIdeal) :=
  rfl

/-- Equivalence characterization of `IsPerfectIdeal`. -/
@[simp, grind =]
theorem isPerfectIdeal_iff [Fintype P] [Nonempty P] [Fintype Rand]
    [∀ i, DecidableEq (Share i)] {ℛ : SecretSharingScheme P S Rand Share} :
    ℛ.IsPerfectIdeal ↔ ℛ.HasUniformPrivacy ∧ ℛ.IsIdeal :=
  Iff.rfl

/-- Any scheme admitting an unauthorized reconstructing coalition when `2 ≤ ℛ.secrets.card` and
`Rand` is nonempty is not perfect-ideal. -/
theorem CanReconstruct.not_isPerfectIdeal
    {ℛ : SecretSharingScheme P S Rand Share} {B : Finset P}
    [Fintype P] [Nonempty P] [Fintype Rand] [Nonempty Rand] [∀ i, DecidableEq (Share i)]
    (hsec : 2 ≤ ℛ.secrets.card) (hB : B ∉ ℛ.access) (hrec : ℛ.CanReconstruct B) :
    ¬ ℛ.IsPerfectIdeal :=
  fun hpi ↦ hrec.not_hasUniformPrivacy hsec hB hpi.1

end SecretSharingScheme

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- The `(2, 2)` additive secret sharing scheme over a finite additive group `G`, assigning random
mask `r` to participant `0` and `s - r` to participant `1`. -/
@[expose] def additiveTwoPartyScheme (G : Type*) [AddCommGroup G] [Fintype G] :
    SecretSharingScheme (Fin 2) G G (fun _ ↦ G) where
  secrets := univ
  secrets_nonempty := univ_nonempty
  share s r i := if i = 0 then r else s - r
  access := AccessStructure.threshold (Fin 2) 2
  recover_unique A hA s₁ _ s₂ _ r₁ r₂ hshares := by
    rw [AccessStructure.mem_threshold] at hA
    have hA_univ : A = univ := eq_univ_of_card A (le_antisymm (card_le_univ A) hA)
    have h0 : r₁ = r₂ := by
      simpa using hshares 0 (hA_univ ▸ mem_univ 0)
    have h1 : s₁ - r₁ = s₂ - r₂ := by
      simpa using hshares 1 (hA_univ ▸ mem_univ 1)
    rw [h0] at h1
    exact sub_left_inj.mp h1

/-- The admissible secret set of `additiveTwoPartyScheme G` is all of `G`. -/
@[simp]
theorem additiveTwoPartyScheme_secrets (G : Type*) [AddCommGroup G] [Fintype G] :
    (additiveTwoPartyScheme G).secrets = univ := rfl

/-- The access structure of `additiveTwoPartyScheme G` is the `(2, 2)` threshold access
structure. -/
@[simp]
theorem additiveTwoPartyScheme_access (G : Type*) [AddCommGroup G] [Fintype G] :
    (additiveTwoPartyScheme G).access = AccessStructure.threshold (Fin 2) 2 := rfl

/-- Share formula for `additiveTwoPartyScheme G`. -/
@[simp]
theorem additiveTwoPartyScheme_share (G : Type*) [AddCommGroup G] [Fintype G]
    (s r : G) (i : Fin 2) :
    (additiveTwoPartyScheme G).share s r i = if i = 0 then r else s - r := rfl

/-- The `(2, 2)` additive secret sharing scheme over any finite additive group `G` satisfies
uniform perfect privacy. -/
theorem additiveTwoPartyScheme_hasUniformPrivacy
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (additiveTwoPartyScheme G).HasUniformPrivacy := by
  intro B hB v s₁ _ s₂ _
  rw [additiveTwoPartyScheme_access, AccessStructure.mem_threshold, not_le] at hB
  by_cases h0 : (0 : Fin 2) ∈ B
  · have h1 : (1 : Fin 2) ∉ B := by
      intro h1
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ B := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := card_le_card hsub
      have h01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      omega
    have hEq :
        ((univ : Finset G).filter fun r ↦
          (fun i : B ↦ (additiveTwoPartyScheme G).share s₁ r i.val) = v) =
        ((univ : Finset G).filter fun r ↦
          (fun i : B ↦ (additiveTwoPartyScheme G).share s₂ r i.val) = v) := by
      ext r
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩ <;> ext i <;>
        by_cases hi : i.val = 0
      · have := congrFun hr i
        simpa [additiveTwoPartyScheme_share, hi] using this
      · have hi1 : i.val = 1 := Fin.ext (by omega)
        exact False.elim (h1 (hi1 ▸ i.property))
      · have := congrFun hr i
        simpa [additiveTwoPartyScheme_share, hi] using this
      · have hi1 : i.val = 1 := Fin.ext (by omega)
        exact False.elim (h1 (hi1 ▸ i.property))
    rw [hEq]
  · refine card_bij (fun r _ ↦ s₂ - (s₁ - r)) ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      ext i
      have hi1 : i.val = 1 := by
        by_contra hne
        have hi0 : i.val = 0 := Fin.ext (by omega)
        exact h0 (hi0 ▸ i.property)
      have := congrFun hr i
      have hne0 : i.val ≠ 0 := by omega
      simpa [additiveTwoPartyScheme_share, hne0] using this
    · intro r₁ _ r₂ _ hEq
      have : s₁ - r₁ = s₁ - r₂ := by
        calc
          s₁ - r₁ = s₂ - (s₂ - (s₁ - r₁)) := by abel
          _ = s₂ - (s₂ - (s₁ - r₂)) := by rw [hEq]
          _ = s₁ - r₂ := by abel
      exact sub_right_inj.mp this
    · intro r' hr'
      simp only [mem_filter, mem_univ, true_and] at hr' ⊢
      refine ⟨s₁ - (s₂ - r'), ?_, by abel⟩
      ext i
      have hi1 : i.val = 1 := by
        by_contra hne
        have hi0 : i.val = 0 := Fin.ext (by omega)
        exact h0 (hi0 ▸ i.property)
      have := congrFun hr' i
      have hne0 : i.val ≠ 0 := by omega
      simpa [additiveTwoPartyScheme_share, hne0, sub_sub_cancel] using this

/-- Every participant's share set in `additiveTwoPartyScheme G` equals `univ` when `G` is
nonempty (in fact automatically since `0 : G`). -/
theorem additiveTwoPartyScheme_shareSet_eq_univ
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (i : Fin 2) :
    (additiveTwoPartyScheme G).shareSet i = univ := by
  ext y
  simp only [SecretSharingScheme.mem_shareSet, additiveTwoPartyScheme_secrets, mem_univ,
    true_and, iff_true]
  fin_cases i
  · exact ⟨0, y, by simp⟩
  · exact ⟨y, 0, by simp⟩

/-- The `(2, 2)` additive secret sharing scheme over any finite additive group `G` of cardinality
at least `2` is ideal (`informationRate = 1`). -/
theorem additiveTwoPartyScheme_isIdeal
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : 2 ≤ Fintype.card G) :
    (additiveTwoPartyScheme G).IsIdeal := by
  refine (additiveTwoPartyScheme G).isIdeal_of_forall_card_shareSet_eq ?_ (fun i ↦ ?_)
  · simpa using hG
  · rw [additiveTwoPartyScheme_shareSet_eq_univ G i, additiveTwoPartyScheme_secrets]

/-- The `(2, 2)` additive secret sharing scheme over any finite additive group `G` of cardinality
at least `2` (in particular `ZMod 5`) is perfect-ideal. -/
theorem additiveTwoPartyScheme_isPerfectIdeal
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : 2 ≤ Fintype.card G) :
    (additiveTwoPartyScheme G).IsPerfectIdeal :=
  ⟨additiveTwoPartyScheme_hasUniformPrivacy G, additiveTwoPartyScheme_isIdeal G hG⟩

/-- A concrete 4-participant, 2-compartment access structure constructed from compartment sizes
`(2, 2)`, thresholds `(1, 1)`, and global threshold `3`. -/
@[expose] def compartmentedOfSizesExample :
    CompartmentedAccessStructure (Fin (∑ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i)) (Fin 2) :=
  CompartmentedAccessStructure.ofSizes ![2, 2] ![1, 1] 3
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (by decide)
    (by decide)

/-- In `compartmentedOfSizesExample`, each singleton participant coalition is unauthorized whereas
the global coalition `{0, 1, 2}` of size `3` is authorized. -/
theorem compartmentedOfSizesExample_props :
    compartmentedOfSizesExample.compartmentSize 0 = 2 ∧
      compartmentedOfSizesExample.compartmentSize 1 = 2 ∧
      ({(⟨0, by decide⟩ : Fin (∑ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i))} ∉
        compartmentedOfSizesExample.toAccessStructure) ∧
      ({(⟨0, by decide⟩ : Fin (∑ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i)),
        ⟨1, by decide⟩, ⟨2, by decide⟩} ∈
        compartmentedOfSizesExample.toAccessStructure) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [compartmentedOfSizesExample]
  · simp [compartmentedOfSizesExample]
  · exact compartmentedOfSizesExample.notMem_toAccessStructure_singleton_of_two_le (by decide) _
  · rw [CompartmentedAccessStructure.mem_toAccessStructure_iff]
    refine ⟨fun i ↦ ?_, by decide⟩
    fin_cases i <;> decide

end PaperLib.SecretSharing
