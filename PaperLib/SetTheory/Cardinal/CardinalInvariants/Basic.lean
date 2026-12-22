/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.BaireCompactBox
public import PaperLib.SetTheory.Descriptive.PrunedTree

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Baire-Space Cardinal Invariants

This module develops the three fundamental Baire-space cardinal invariants on $\mathbb{N} \to
\mathbb{N}$ under standard Lean axioms:

1. **Covering number of the meagre ideal (`PaperLib.Cardinal.Baire.covMeager`,
   $\mathrm{cov}(\mathcal{M})$)**:
   the least cardinality of a family of meagre subsets covering $\mathbb{N} \to \mathbb{N}$,
   characterized equivalently via families of closed nowhere-dense sets
   (`PaperLib.Cardinal.Baire.covMeager_eq_sInf_closed_isNowhereDense`), together with the Baire
   non-covering principle for smaller indexed families
   (`PaperLib.Cardinal.Baire.iUnion_ne_univ_of_isClosed_isNowhereDense_of_mk_lt_covMeager`) and
   the bounds $\aleph_1 \le \mathrm{cov}(\mathcal{M}) \le \mathfrak{c}$.
2. **Dominating number (`PaperLib.Cardinal.Baire.dominatingNumber`, $\mathfrak{d}$)**:
   the least cardinality of a family $\mathcal{D} \subseteq (\mathbb{N} \to \mathbb{N})$ cofinal
   under eventual dominance $\le^*$ (`Filter.EventuallyLE Filter.atTop`), proved equal to the
   minimal cardinality of a cover of $\mathbb{N} \to \mathbb{N}$ by compact subsets
   (`PaperLib.Cardinal.Baire.dominatingNumber_eq_sInf_isCompact_cover`), together with the
   finitely-branching pruned tree characterization of compact subsets of Baire space
   (`PaperLib.Cardinal.Baire.isCompact_iff_exists_finitelyBranching_body`), non-covering below
   $\mathfrak{d}$
   (`PaperLib.Cardinal.Baire.iUnion_ne_univ_of_isCompact_of_mk_lt_dominatingNumber`), the
   Cichoń-type inequality $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$, and
   $\aleph_1 \le \mathfrak{d} \le \mathfrak{c}$.
3. **Compact partition number (`PaperLib.Cardinal.Baire.compactPartitionNumber`,
   $\mathfrak{a}_T$)**:
   the least cardinality of a partition of $\mathbb{N} \to \mathbb{N}$ into nonempty compact
   subsets, its invariance across arbitrary topological spaces homeomorphic to Baire space
   (`PaperLib.Cardinal.Baire.exists_compact_partition_homeomorph`,
   `PaperLib.Cardinal.Baire.compactPartitionNumber_eq_sInf_homeomorph`), and the ZFC inequality
   chain $\aleph_1 \le \mathrm{cov}(\mathcal{M}) \le \mathfrak{d} \le \mathfrak{a}_T \le
   \mathfrak{c}$.
4. **Domain-authentic positive and negative witnesses**:
   uncountable Cantor-cube compact nowhere-dense sets in $\mathbb{N} \to \mathbb{N}$, countable
   unions of compact boxes failing to cover Baire space, strictly monotone dominating families
   contrasted with linear non-dominating families, a continuum-sized partition into Cantor sets
   versus a countable clopen partition into non-compact pieces (proving sharpness of compactness),
   and a compact partition witness on $\mathbb{N} \to \mathbb{Z}$.

## Main definitions

- `PaperLib.Cardinal.Baire.covMeager`: covering number $\mathrm{cov}(\mathcal{M})$ of the meagre
  ideal on Baire space $\mathbb{N} \to \mathbb{N}$.
- `PaperLib.Cardinal.Baire.dominatingNumber`: dominating number $\mathfrak{d}$ on Baire space
  $\mathbb{N} \to \mathbb{N}$.
- `PaperLib.Cardinal.Baire.compactPartitionNumber`: compact partition number $\mathfrak{a}_T$ of
  Baire space $\mathbb{N} \to \mathbb{N}$.

## Main results

- `PaperLib.Cardinal.Baire.covMeager_def`,
  `PaperLib.Cardinal.Baire.covMeager_le_of_cover`,
  `PaperLib.Cardinal.Baire.covMeager_le_mk_of_iUnion`,
  `PaperLib.Cardinal.Baire.exists_cover_isMeagre_mk_eq_covMeager`,
  `PaperLib.Cardinal.Baire.covMeager_eq_sInf_closed_isNowhereDense`,
  `PaperLib.Cardinal.Baire.iUnion_ne_univ_of_isMeagre_of_mk_lt_covMeager`,
  `PaperLib.Cardinal.Baire.iUnion_ne_univ_of_isClosed_isNowhereDense_of_mk_lt_covMeager`,
  `PaperLib.Cardinal.Baire.aleph_one_le_covMeager`,
  `PaperLib.Cardinal.Baire.covMeager_le_continuum`: characterizations and ZFC bounds for
  $\mathrm{cov}(\mathcal{M})$.
- `PaperLib.Cardinal.Baire.dominatingNumber_def`,
  `PaperLib.Cardinal.Baire.dominatingNumber_le_of_dominating`,
  `PaperLib.Cardinal.Baire.dominatingNumber_le_mk_of_dominating`,
  `PaperLib.Cardinal.Baire.exists_dominating_mk_eq_dominatingNumber`,
  `PaperLib.Cardinal.Baire.dominatingNumber_eq_sInf_isCompact_cover`,
  `PaperLib.Cardinal.Baire.dominatingNumber_le_of_isCompact_cover`,
  `PaperLib.Cardinal.Baire.iUnion_ne_univ_of_isCompact_of_mk_lt_dominatingNumber`,
  `PaperLib.Cardinal.Baire.aleph_one_le_dominatingNumber`,
  `PaperLib.Cardinal.Baire.dominatingNumber_le_continuum`,
  `PaperLib.Cardinal.Baire.isNowhereDense_of_isCompact_baire`,
  `PaperLib.Cardinal.Baire.covMeager_le_dominatingNumber`,
  `PaperLib.Cardinal.Baire.isCompact_iff_exists_finitelyBranching_body`: dominating number, compact
  cover and finitely-branching tree characterizations, and $\mathrm{cov}(\mathcal{M}) \le
  \mathfrak{d}$.
- `PaperLib.Cardinal.Baire.compactPartitionNumber_def`,
  `PaperLib.Cardinal.Baire.compactPartitionNumber_le_of_partition`,
  `PaperLib.Cardinal.Baire.exists_compact_partition_mk_eq_compactPartitionNumber`,
  `PaperLib.Cardinal.Baire.exists_compact_partition_homeomorph`,
  `PaperLib.Cardinal.Baire.compactPartitionNumber_eq_sInf_homeomorph`,
  `PaperLib.Cardinal.Baire.dominatingNumber_le_compactPartitionNumber`,
  `PaperLib.Cardinal.Baire.aleph_one_le_compactPartitionNumber`,
  `PaperLib.Cardinal.Baire.compactPartitionNumber_le_continuum`: compact partition number
  $\mathfrak{a}_T$, homeomorphism invariance, and $\mathfrak{d} \le \mathfrak{a}_T \le
  \mathfrak{c}$.
- `PaperLib.Cardinal.Baire.isCompact_and_isNowhereDense_baireCompactBox_one`,
  `PaperLib.Cardinal.Baire.not_countable_baireCompactBox_one`,
  `PaperLib.Cardinal.Baire.iUnion_baireCompactBox_succ_ne_univ`,
  `PaperLib.Cardinal.Baire.not_isMeagre_univ_baire`,
  `PaperLib.Cardinal.Baire.not_isCompact_univ_baire`,
  `PaperLib.Cardinal.Baire.not_isNowhereDense_wordCylinder_singleton`,
  `PaperLib.Cardinal.Baire.forall_exists_strictMono_eventuallyLE`,
  `PaperLib.Cardinal.Baire.not_dominating_linear_family`,
  `PaperLib.Cardinal.Baire.iUnion_linear_baireCompactBox_ne_univ`,
  `PaperLib.Cardinal.Baire.exists_cantor_compact_partition_baire`,
  `PaperLib.Cardinal.Baire.exists_countable_clopen_partition_not_isCompact_baire`,
  `PaperLib.Cardinal.Baire.exists_compact_partition_pi_int`: positive and negative domain
  witnesses.

## References

- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line* (1995),
  A K Peters, Wellesley, MA, DOI `10.1201/9781439863466`, ISBN `1-56881-044-X`.
- A. S. Kechris, *Classical Descriptive Set Theory* (1995), Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
- E. K. van Douwen, *The Integers and Topology* (1984), in *Handbook of Set-Theoretic Topology*,
  North-Holland, Amsterdam, DOI `10.1016/b978-0-444-86580-9.50006-9`.
- A. R. Blass, *Combinatorial Cardinal Characteristics of the Continuum* (2009/2010), in
  *Handbook of Set Theory*, Springer, Dordrecht, DOI `10.1007/978-1-4020-5764-9_7`.
* Renan Maneli Mezabarba, *Primeless proofs of the Menger and Rothberger games*,
  arXiv:2609.28780 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Cardinal Filter Set Topology
open scoped _root_.Cardinal

universe u

namespace PaperLib.Cardinal.Baire

section BaireHelpers

private lemma mk_baireSpace : #(ℕ → ℕ) = 𝔠 := by
  rw [_root_.Cardinal.mk_pi]
  simp

private lemma isNowhereDense_Iic_baire (b : ℕ → ℕ) :
    IsNowhereDense {g : ℕ → ℕ | g ≤ b} := by
  rw [(Descriptive.isClosed_Iic_baire b).isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_interior.mp hx
  obtain ⟨n, hcyl⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hUo hxU
  let y : ℕ → ℕ := PiNat.prependWord (Descriptive.seqPrefix x n) (fun _ ↦ b n + 1)
  have hy_cyl : y ∈ PiNat.wordCylinder (Descriptive.seqPrefix x n) :=
    PiNat.prependWord_mem_wordCylinder _ _
  have hy_le : y ≤ b := hUsub (hcyl hy_cyl)
  have hyn : y n = b n + 1 := by
    simpa [y, Descriptive.length_seqPrefix] using
      PiNat.prependWord_apply_length (Descriptive.seqPrefix x n) (fun _ ↦ b n + 1)
  have hle : b n + 1 ≤ b n := hyn ▸ hy_le n
  omega

/-- Every compact subset of Baire space $\mathbb{N} \to \mathbb{N}$ is nowhere dense. -/
theorem isNowhereDense_of_isCompact_baire {K : Set (ℕ → ℕ)} (hK : IsCompact K) :
    IsNowhereDense K := by
  obtain ⟨b, hb⟩ := Descriptive.exists_le_of_isCompact_baire hK
  exact (isNowhereDense_Iic_baire b).mono fun f hf ↦ hb f hf

private lemma singleton_isClosed_isNowhereDense_baire (f : ℕ → ℕ) :
    IsClosed ({f} : Set (ℕ → ℕ)) ∧ IsNowhereDense ({f} : Set (ℕ → ℕ)) :=
  ⟨isClosed_singleton, isNowhereDense_of_isCompact_baire isCompact_singleton⟩

private lemma singleton_cover_baire :
    let 𝒞 : Set (Set (ℕ → ℕ)) := Set.range (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ)))
    #𝒞 = 𝔠 ∧ (∀ F ∈ 𝒞, IsClosed F ∧ IsNowhereDense F) ∧ ⋃₀ 𝒞 = Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))) :=
      fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
    rw [_root_.Cardinal.mk_range_eq _ hinj, mk_baireSpace]
  · rintro _ ⟨f, rfl⟩
    exact singleton_isClosed_isNowhereDense_baire f
  · ext f
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨{f}, ⟨f, rfl⟩, rfl⟩⟩

end BaireHelpers

/-! ### Covering Number of the Meagre Ideal (`covMeager`) -/

section CovMeager

/-- The covering number $\mathrm{cov}(\mathcal{M})$ of the meagre ideal on Baire space
$\mathbb{N} \to \mathbb{N}$: the least cardinality of a family of meagre subsets covering
$\mathbb{N} \to \mathbb{N}$. -/
@[expose] noncomputable def covMeager : _root_.Cardinal.{0} :=
  sInf {κ : _root_.Cardinal.{0} |
    ∃ 𝒞 : Set (Set (ℕ → ℕ)), #𝒞 = κ ∧ (∀ M ∈ 𝒞, IsMeagre M) ∧ ⋃₀ 𝒞 = Set.univ}

/-- Definitional equality unfolding `PaperLib.Cardinal.Baire.covMeager`. -/
lemma covMeager_def :
    covMeager = sInf {κ : _root_.Cardinal.{0} |
      ∃ 𝒞 : Set (Set (ℕ → ℕ)), #𝒞 = κ ∧ (∀ M ∈ 𝒞, IsMeagre M) ∧ ⋃₀ 𝒞 = Set.univ} :=
  rfl

private lemma continuum_mem_covMeager_set :
    𝔠 ∈ {κ : _root_.Cardinal.{0} |
      ∃ 𝒞 : Set (Set (ℕ → ℕ)), #𝒞 = κ ∧ (∀ M ∈ 𝒞, IsMeagre M) ∧ ⋃₀ 𝒞 = Set.univ} := by
  obtain ⟨hcard, hcn, huniv⟩ := singleton_cover_baire
  exact ⟨Set.range (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))), hcard,
    fun M hM ↦ (hcn M hM).2.isMeagre, huniv⟩

/-- Any cover of Baire space $\mathbb{N} \to \mathbb{N}$ by meagre subsets has cardinality at least
`PaperLib.Cardinal.Baire.covMeager`. -/
theorem covMeager_le_of_cover {𝒞 : Set (Set (ℕ → ℕ))} (hM : ∀ M ∈ 𝒞, IsMeagre M)
    (hcov : ⋃₀ 𝒞 = Set.univ) : covMeager ≤ #𝒞 :=
  csInf_le' ⟨𝒞, rfl, hM, hcov⟩

/-- Any indexed cover of Baire space $\mathbb{N} \to \mathbb{N}$ by meagre subsets over an index
type `ι : Type u` has cardinality at least
`Cardinal.lift.{u, 0} PaperLib.Cardinal.Baire.covMeager`. -/
theorem covMeager_le_mk_of_iUnion {ι : Type u} {C : ι → Set (ℕ → ℕ)}
    (hM : ∀ i, IsMeagre (C i)) (hcov : ⋃ i, C i = Set.univ) :
    _root_.Cardinal.lift.{u, 0} covMeager ≤ #ι := by
  have hle : covMeager ≤ #(Set.range C) :=
    covMeager_le_of_cover (Set.forall_mem_range.mpr hM)
      (by simpa [Set.sUnion_range] using hcov)
  simpa using (_root_.Cardinal.lift_le.{u, 0}.mpr hle).trans
    (_root_.Cardinal.mk_range_le_lift (f := C))

/-- The infimum `PaperLib.Cardinal.Baire.covMeager` is attained by a cover of
$\mathbb{N} \to \mathbb{N}$ by meagre subsets. -/
theorem exists_cover_isMeagre_mk_eq_covMeager :
    ∃ 𝒞 : Set (Set (ℕ → ℕ)),
      #𝒞 = covMeager ∧ (∀ M ∈ 𝒞, IsMeagre M) ∧ ⋃₀ 𝒞 = Set.univ :=
  csInf_mem ⟨𝔠, continuum_mem_covMeager_set⟩

/-- Baire space $\mathbb{N} \to \mathbb{N}$ cannot be covered by countably many meagre sets, so
$\aleph_1 \le \mathrm{cov}(\mathcal{M})$. -/
theorem aleph_one_le_covMeager : ℵ₁ ≤ covMeager := by
  rw [_root_.Cardinal.aleph_one_le_iff, ← not_le]
  intro hle
  obtain ⟨𝒞, hcard, hM, hcov⟩ := exists_cover_isMeagre_mk_eq_covMeager
  have hcnt : 𝒞.Countable := _root_.Cardinal.le_aleph0_iff_set_countable.mp (hcard ▸ hle)
  have hmeagre_univ : IsMeagre (Set.univ : Set (ℕ → ℕ)) := by
    rw [← hcov, Set.sUnion_eq_biUnion]
    exact isMeagre_biUnion hcnt hM
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre_univ

@[simp]
theorem covMeager_pos : 0 < covMeager :=
  (_root_.Cardinal.aleph0_pos.trans _root_.Cardinal.aleph0_lt_aleph_one).trans_le
    aleph_one_le_covMeager

@[simp]
theorem covMeager_ne_zero : covMeager ≠ 0 :=
  covMeager_pos.ne'

@[simp]
theorem covMeager_add_aleph0 : covMeager + ℵ₀ = covMeager :=
  _root_.Cardinal.add_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_covMeager)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_covMeager)

@[simp]
theorem aleph0_add_covMeager : ℵ₀ + covMeager = covMeager :=
  (add_comm _ _).trans covMeager_add_aleph0

@[simp]
theorem covMeager_mul_aleph0 : covMeager * ℵ₀ = covMeager :=
  _root_.Cardinal.mul_eq_left (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_covMeager)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_covMeager)
    _root_.Cardinal.aleph0_ne_zero

@[simp]
theorem aleph0_mul_covMeager : ℵ₀ * covMeager = covMeager :=
  (mul_comm _ _).trans covMeager_mul_aleph0

/-- Characterization of `PaperLib.Cardinal.Baire.covMeager` via covers of
$\mathbb{N} \to \mathbb{N}$ by closed nowhere-dense subsets. -/
theorem covMeager_eq_sInf_closed_isNowhereDense :
    covMeager = sInf {κ : _root_.Cardinal.{0} |
      ∃ ℱ : Set (Set (ℕ → ℕ)), #ℱ = κ ∧
        (∀ F ∈ ℱ, IsClosed F ∧ IsNowhereDense F) ∧ ⋃₀ ℱ = Set.univ} := by
  have hSne : {κ : _root_.Cardinal.{0} | ∃ ℱ : Set (Set (ℕ → ℕ)), #ℱ = κ ∧
      (∀ F ∈ ℱ, IsClosed F ∧ IsNowhereDense F) ∧ ⋃₀ ℱ = Set.univ}.Nonempty := by
    obtain ⟨hcard, hcn, huniv⟩ := singleton_cover_baire
    exact ⟨𝔠, Set.range (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))), hcard, hcn, huniv⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro κ ⟨ℱ, rfl, hcn, huniv⟩
    exact covMeager_le_of_cover (fun F hF ↦ (hcn F hF).2.isMeagre) huniv
  · obtain ⟨𝒞, hcard, hM, hcov⟩ := exists_cover_isMeagre_mk_eq_covMeager
    have hsplit : ∀ M ∈ 𝒞, ∃ T : Set (Set (ℕ → ℕ)),
        T.Countable ∧ (∀ F ∈ T, IsClosed F ∧ IsNowhereDense F) ∧ M ⊆ ⋃₀ T := by
      intro M hM_mem
      obtain ⟨T₀, hT₀nd, hT₀cnt, hMsub⟩ :=
        isMeagre_iff_countable_union_isNowhereDense.mp (hM M hM_mem)
      refine ⟨closure '' T₀, hT₀cnt.image _, ?_, hMsub.trans (Set.sUnion_mono_subsets fun _ ↦
        subset_closure)⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨isClosed_closure, (hT₀nd t ht).closure⟩
    choose T hT_cnt hT_cn hT_sub using hsplit
    let ℱ : Set (Set (ℕ → ℕ)) := ⋃ M : 𝒞, T M.val M.property
    have hℱ_cn : ∀ F ∈ ℱ, IsClosed F ∧ IsNowhereDense F := by
      intro F hF
      rcases Set.mem_iUnion.mp hF with ⟨M, hFM⟩
      exact hT_cn M.val M.property F hFM
    have hℱ_cov : ⋃₀ ℱ = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      have hx : x ∈ ⋃₀ 𝒞 := hcov ▸ Set.mem_univ x
      rcases Set.mem_sUnion.mp hx with ⟨M, hM_mem, hxM⟩
      rcases Set.mem_sUnion.mp (hT_sub M hM_mem hxM) with ⟨F, hFT, hxF⟩
      exact Set.mem_sUnion.mpr ⟨F, Set.mem_iUnion.mpr ⟨⟨M, hM_mem⟩, hFT⟩, hxF⟩
    have hℱ_card : #ℱ ≤ covMeager := by
      calc
        #ℱ ≤ #(Σ M : 𝒞, T M.val M.property) := by
          refine _root_.Cardinal.mk_le_of_surjective
            (f := fun p : (Σ M : 𝒞, T M.val M.property) ↦
              ⟨p.2.val, Set.mem_iUnion.mpr ⟨p.1, p.2.property⟩⟩) ?_
          rintro ⟨F, hF⟩
          rcases Set.mem_iUnion.mp hF with ⟨M, hFM⟩
          exact ⟨⟨M, ⟨F, hFM⟩⟩, rfl⟩
        _ = _root_.Cardinal.sum (fun M : 𝒞 ↦ #(T M.val M.property)) :=
          _root_.Cardinal.mk_sigma (fun M : 𝒞 ↦ ↥(T M.val M.property))
        _ ≤ _root_.Cardinal.sum (fun _ : 𝒞 ↦ (ℵ₀ : _root_.Cardinal.{0})) :=
          _root_.Cardinal.sum_le_sum _ _ fun M ↦
            _root_.Cardinal.le_aleph0_iff_set_countable.mpr (hT_cnt M.val M.property)
        _ = #𝒞 * ℵ₀ := by simp [_root_.Cardinal.sum_const]
        _ = covMeager := by rw [hcard, covMeager_mul_aleph0]
    have hmem : #ℱ ∈ {κ : _root_.Cardinal.{0} |
        ∃ ℱ : Set (Set (ℕ → ℕ)), #ℱ = κ ∧
          (∀ F ∈ ℱ, IsClosed F ∧ IsNowhereDense F) ∧ ⋃₀ ℱ = Set.univ} :=
      ⟨ℱ, rfl, hℱ_cn, hℱ_cov⟩
    exact (csInf_le' hmem).trans hℱ_card

/-- No indexed family of fewer than `PaperLib.Cardinal.Baire.covMeager` meagre subsets can cover
Baire space $\mathbb{N} \to \mathbb{N}$. -/
theorem iUnion_ne_univ_of_isMeagre_of_mk_lt_covMeager {ι : Type u}
    {C : ι → Set (ℕ → ℕ)} (hM : ∀ i, IsMeagre (C i))
    (hlt : #ι < _root_.Cardinal.lift.{u, 0} covMeager) : ⋃ i, C i ≠ Set.univ :=
  fun hcov ↦ hlt.not_ge (covMeager_le_mk_of_iUnion hM hcov)

/-- No indexed family of fewer than `PaperLib.Cardinal.Baire.covMeager` closed nowhere-dense
subsets can cover Baire space $\mathbb{N} \to \mathbb{N}$. -/
theorem iUnion_ne_univ_of_isClosed_isNowhereDense_of_mk_lt_covMeager {ι : Type u}
    {C : ι → Set (ℕ → ℕ)} (hc : ∀ i, IsClosed (C i))
    (hnd : ∀ i, IsNowhereDense (C i))
    (hlt : #ι < _root_.Cardinal.lift.{u, 0} covMeager) : ⋃ i, C i ≠ Set.univ := by
  intro hcov
  have hle : covMeager ≤ #(Set.range C) := by
    rw [covMeager_eq_sInf_closed_isNowhereDense]
    exact csInf_le' ⟨Set.range C, rfl, Set.forall_mem_range.mpr fun i ↦ ⟨hc i, hnd i⟩,
      by simp [Set.sUnion_range, hcov]⟩
  have hlift : _root_.Cardinal.lift.{u, 0} covMeager ≤ #ι := by
    simpa using (_root_.Cardinal.lift_le.{u, 0}.mpr hle).trans
      (_root_.Cardinal.mk_range_le_lift (f := C))
  exact hlt.not_ge hlift

/-- The covering number of the meagre ideal is at most the continuum:
$\mathrm{cov}(\mathcal{M}) \le \mathfrak{c}$. -/
theorem covMeager_le_continuum : covMeager ≤ 𝔠 :=
  csInf_le' continuum_mem_covMeager_set

end CovMeager

/-! ### Dominating Number (`dominatingNumber`) -/

section DominatingNumber

/-- The dominating number $\mathfrak{d}$ on Baire space $\mathbb{N} \to \mathbb{N}$: the least
cardinality of a family $\mathcal{D} \subseteq (\mathbb{N} \to \mathbb{N})$ such that every
$g : \mathbb{N} \to \mathbb{N}$ is eventually dominated ($g \le^* f$) by some $f \in \mathcal{D}$.
-/
@[expose] noncomputable def dominatingNumber : _root_.Cardinal.{0} :=
  sInf {κ : _root_.Cardinal.{0} |
    ∃ 𝒟 : Set (ℕ → ℕ), #𝒟 = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ 𝒟, g ≤ᶠ[Filter.atTop] f}

/-- Definitional equality unfolding `PaperLib.Cardinal.Baire.dominatingNumber`. -/
lemma dominatingNumber_def :
    dominatingNumber = sInf {κ : _root_.Cardinal.{0} |
      ∃ 𝒟 : Set (ℕ → ℕ), #𝒟 = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ 𝒟, g ≤ᶠ[Filter.atTop] f} :=
  rfl

private lemma continuum_mem_dominatingNumber_set :
    𝔠 ∈ {κ : _root_.Cardinal.{0} |
      ∃ 𝒟 : Set (ℕ → ℕ), #𝒟 = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ 𝒟, g ≤ᶠ[Filter.atTop] f} :=
  ⟨Set.univ, by simp, fun g ↦ ⟨g, trivial, EventuallyLE.rfl⟩⟩

/-- Every dominating family $\mathcal{D} \subseteq (\mathbb{N} \to \mathbb{N})$ has cardinality at
least `PaperLib.Cardinal.Baire.dominatingNumber`. -/
theorem dominatingNumber_le_of_dominating {𝒟 : Set (ℕ → ℕ)}
    (h𝒟 : ∀ g : ℕ → ℕ, ∃ f ∈ 𝒟, g ≤ᶠ[Filter.atTop] f) : dominatingNumber ≤ #𝒟 :=
  csInf_le' ⟨𝒟, rfl, h𝒟⟩

/-- Every indexed dominating family $f : \iota \to (\mathbb{N} \to \mathbb{N})$ over `ι : Type u`
satisfies
`Cardinal.lift.{u, 0} PaperLib.Cardinal.Baire.dominatingNumber ≤ #ι`. -/
theorem dominatingNumber_le_mk_of_dominating {ι : Type u} {f : ι → (ℕ → ℕ)}
    (hf : ∀ g : ℕ → ℕ, ∃ i : ι, g ≤ᶠ[Filter.atTop] f i) :
    _root_.Cardinal.lift.{u, 0} dominatingNumber ≤ #ι := by
  have hle : dominatingNumber ≤ #(Set.range f) :=
    dominatingNumber_le_of_dominating fun g ↦
      let ⟨i, hi⟩ := hf g
      ⟨f i, ⟨i, rfl⟩, hi⟩
  simpa using (_root_.Cardinal.lift_le.{u, 0}.mpr hle).trans
    (_root_.Cardinal.mk_range_le_lift (f := f))

/-- The infimum `PaperLib.Cardinal.Baire.dominatingNumber` is attained by a dominating family
$\mathcal{D} \subseteq (\mathbb{N} \to \mathbb{N})$. -/
theorem exists_dominating_mk_eq_dominatingNumber :
    ∃ 𝒟 : Set (ℕ → ℕ),
      #𝒟 = dominatingNumber ∧ ∀ g : ℕ → ℕ, ∃ f ∈ 𝒟, g ≤ᶠ[Filter.atTop] f :=
  csInf_mem ⟨𝔠, continuum_mem_dominatingNumber_set⟩

private lemma exists_not_eventuallyLE_of_countable {𝒟 : Set (ℕ → ℕ)} (h𝒟 : 𝒟.Countable) :
    ∃ g : ℕ → ℕ, ∀ f ∈ 𝒟, ¬ (g ≤ᶠ[Filter.atTop] f) := by
  rcases 𝒟.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ hf ↦ False.elim hf⟩
  · obtain ⟨e, he⟩ := h𝒟.exists_eq_range hne
    refine ⟨fun n ↦ ((Finset.range (n + 1)).sup (fun k ↦ e k n)) + 1, fun f hf hle ↦ ?_⟩
    rw [he] at hf
    rcases hf with ⟨k, rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
    have hkn : k < max k N + 1 := Nat.lt_succ_of_le (le_max_left k N)
    have hsup : e k (max k N) ≤ (Finset.range (max k N + 1)).sup (fun i ↦ e i (max k N)) :=
      Finset.le_sup (f := fun i ↦ e i (max k N)) (Finset.mem_range.mpr hkn)
    have hdom := hN (max k N) (le_max_right k N)
    dsimp only at hdom
    omega

/-- No countable subset of $\mathbb{N} \to \mathbb{N}$ is dominating, so
$\aleph_1 \le \mathfrak{d}$. -/
theorem aleph_one_le_dominatingNumber : ℵ₁ ≤ dominatingNumber := by
  rw [_root_.Cardinal.aleph_one_le_iff, ← not_le]
  intro hle
  obtain ⟨𝒟, hcard, h𝒟⟩ := exists_dominating_mk_eq_dominatingNumber
  have hcnt : 𝒟.Countable := _root_.Cardinal.le_aleph0_iff_set_countable.mp (hcard ▸ hle)
  obtain ⟨g, hg⟩ := exists_not_eventuallyLE_of_countable hcnt
  obtain ⟨f, hf, hgf⟩ := h𝒟 g
  exact hg f hf hgf

@[simp]
theorem dominatingNumber_pos : 0 < dominatingNumber :=
  (_root_.Cardinal.aleph0_pos.trans _root_.Cardinal.aleph0_lt_aleph_one).trans_le
    aleph_one_le_dominatingNumber

@[simp]
theorem dominatingNumber_ne_zero : dominatingNumber ≠ 0 :=
  dominatingNumber_pos.ne'

@[simp]
theorem dominatingNumber_add_aleph0 : dominatingNumber + ℵ₀ = dominatingNumber :=
  _root_.Cardinal.add_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_dominatingNumber)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_dominatingNumber)

@[simp]
theorem aleph0_add_dominatingNumber : ℵ₀ + dominatingNumber = dominatingNumber :=
  (add_comm _ _).trans dominatingNumber_add_aleph0

@[simp]
theorem dominatingNumber_mul_aleph0 : dominatingNumber * ℵ₀ = dominatingNumber :=
  _root_.Cardinal.mul_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_dominatingNumber)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_dominatingNumber)
    _root_.Cardinal.aleph0_ne_zero

@[simp]
theorem aleph0_mul_dominatingNumber : ℵ₀ * dominatingNumber = dominatingNumber :=
  (mul_comm _ _).trans dominatingNumber_mul_aleph0

/-- Characterization of `PaperLib.Cardinal.Baire.dominatingNumber` via covers of Baire space
$\mathbb{N} \to \mathbb{N}$ by compact subsets. -/
theorem dominatingNumber_eq_sInf_isCompact_cover :
    dominatingNumber = sInf {κ : _root_.Cardinal.{0} |
      ∃ 𝒦 : Set (Set (ℕ → ℕ)), #𝒦 = κ ∧ (∀ K ∈ 𝒦, IsCompact K) ∧ ⋃₀ 𝒦 = Set.univ} := by
  have hSne : {κ : _root_.Cardinal.{0} | ∃ 𝒦 : Set (Set (ℕ → ℕ)), #𝒦 = κ ∧
      (∀ K ∈ 𝒦, IsCompact K) ∧ ⋃₀ 𝒦 = Set.univ}.Nonempty := by
    refine ⟨𝔠, Set.range (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))), ?_, ?_, ?_⟩
    · have hinj : Function.Injective (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))) :=
        fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
      rw [_root_.Cardinal.mk_range_eq _ hinj, mk_baireSpace]
    · rintro _ ⟨f, rfl⟩
      exact isCompact_singleton
    · ext f
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨{f}, ⟨f, rfl⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro κ ⟨𝒦, rfl, hKcomp, hKcov⟩
    choose b hb using fun K : 𝒦 ↦
      Descriptive.exists_le_of_isCompact_baire (hKcomp K.val K.property)
    refine (dominatingNumber_le_of_dominating (𝒟 := Set.range b) fun g ↦ ?_).trans
      _root_.Cardinal.mk_range_le
    have hg : g ∈ ⋃₀ 𝒦 := hKcov ▸ Set.mem_univ g
    rcases Set.mem_sUnion.mp hg with ⟨K, hKmem, hgK⟩
    exact ⟨b ⟨K, hKmem⟩, ⟨⟨K, hKmem⟩, rfl⟩, Eventually.of_forall (hb ⟨K, hKmem⟩ g hgK)⟩
  · obtain ⟨𝒟, hcard, h𝒟⟩ := exists_dominating_mk_eq_dominatingNumber
    let boxFun : 𝒟 × List ℕ → (ℕ → ℕ) := fun ⟨f, u⟩ n ↦
      if h : n < u.length then u[n] else f.val n
    let box : 𝒟 × List ℕ → Set (ℕ → ℕ) := fun p ↦ {g : ℕ → ℕ | g ≤ boxFun p}
    have hcomp : ∀ K ∈ Set.range box, IsCompact K := by
      rintro _ ⟨p, rfl⟩
      exact Descriptive.isCompact_Iic_baire (boxFun p)
    have hcov : ⋃₀ Set.range box = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
      obtain ⟨f, hf, hgf⟩ := h𝒟 g
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgf
      refine Set.mem_sUnion.mpr ⟨box (⟨f, hf⟩, Descriptive.seqPrefix g N),
        ⟨(⟨f, hf⟩, Descriptive.seqPrefix g N), rfl⟩, fun n ↦ ?_⟩
      dsimp only [boxFun]
      split_ifs with hn
      · rw [Descriptive.getElem_seqPrefix g N n hn]
      · rw [Descriptive.length_seqPrefix] at hn
        exact hN n (not_lt.mp hn)
    have hle : #(Set.range box) ≤ dominatingNumber := by
      calc
        #(Set.range box) ≤ #(𝒟 × List ℕ) := _root_.Cardinal.mk_range_le
        _ = #𝒟 * #(List ℕ) := by simp [_root_.Cardinal.mk_prod]
        _ ≤ dominatingNumber * ℵ₀ :=
          mul_le_mul' hcard.le _root_.Cardinal.mk_le_aleph0
        _ = dominatingNumber := dominatingNumber_mul_aleph0
    have hmem : #(Set.range box) ∈ {κ : _root_.Cardinal.{0} |
        ∃ 𝒦 : Set (Set (ℕ → ℕ)), #𝒦 = κ ∧ (∀ K ∈ 𝒦, IsCompact K) ∧ ⋃₀ 𝒦 = Set.univ} :=
      ⟨Set.range box, rfl, hcomp, hcov⟩
    exact (csInf_le' hmem).trans hle

/-- Every compact cover of Baire space $\mathbb{N} \to \mathbb{N}$ has cardinality at least
`PaperLib.Cardinal.Baire.dominatingNumber`. -/
theorem dominatingNumber_le_of_isCompact_cover {𝒦 : Set (Set (ℕ → ℕ))}
    (hK : ∀ K ∈ 𝒦, IsCompact K) (hcov : ⋃₀ 𝒦 = Set.univ) : dominatingNumber ≤ #𝒦 := by
  rw [dominatingNumber_eq_sInf_isCompact_cover]
  exact csInf_le' ⟨𝒦, rfl, hK, hcov⟩

/-- No indexed family of fewer than `PaperLib.Cardinal.Baire.dominatingNumber` compact subsets
can cover Baire space $\mathbb{N} \to \mathbb{N}$. -/
theorem iUnion_ne_univ_of_isCompact_of_mk_lt_dominatingNumber {ι : Type u}
    {K : ι → Set (ℕ → ℕ)} (hK : ∀ i, IsCompact (K i))
    (hlt : #ι < _root_.Cardinal.lift.{u, 0} dominatingNumber) : ⋃ i, K i ≠ Set.univ := by
  intro hcov
  have hle : dominatingNumber ≤ #(Set.range K) :=
    dominatingNumber_le_of_isCompact_cover (Set.forall_mem_range.mpr hK)
      (by simpa [Set.sUnion_range] using hcov)
  have hlift : _root_.Cardinal.lift.{u, 0} dominatingNumber ≤ #ι := by
    simpa using (_root_.Cardinal.lift_le.{u, 0}.mpr hle).trans
      (_root_.Cardinal.mk_range_le_lift (f := K))
  exact hlt.not_ge hlift

/-- The dominating number is at most the continuum: $\mathfrak{d} \le \mathfrak{c}$. -/
theorem dominatingNumber_le_continuum : dominatingNumber ≤ 𝔠 :=
  csInf_le' continuum_mem_dominatingNumber_set

/-- Every compact cover of $\mathbb{N} \to \mathbb{N}$ is a nowhere-dense (hence meagre) cover,
yielding $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$. -/
theorem covMeager_le_dominatingNumber : covMeager ≤ dominatingNumber := by
  rw [dominatingNumber_eq_sInf_isCompact_cover]
  refine le_csInf ?_ ?_
  · obtain ⟨hcard, _, huniv⟩ := singleton_cover_baire
    exact ⟨𝔠, Set.range (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))), hcard,
      fun F hF ↦ by
        rcases hF with ⟨f, rfl⟩
        exact isCompact_singleton, huniv⟩
  · rintro κ ⟨𝒦, rfl, hK, hcov⟩
    exact covMeager_le_of_cover
      (fun K hKmem ↦ (isNowhereDense_of_isCompact_baire (hK K hKmem)).isMeagre) hcov

/-- Characterization of compact subsets of Baire space $\mathbb{N} \to \mathbb{N}$ as bodies of
finitely branching pruned descriptive trees. -/
theorem isCompact_iff_exists_finitelyBranching_body {K : Set (ℕ → ℕ)} :
    IsCompact K ↔ ∃ T : Descriptive.tree ℕ, Descriptive.Tree.IsPruned T ∧
      (∀ u ∈ T, {a : ℕ | u ++ [a] ∈ T}.Finite) ∧ SetTheory.Descriptive.body T = K := by
  refine ⟨fun hK ↦ ?_, fun ⟨T, _, hfin, hbody⟩ ↦
    hbody ▸ Descriptive.Tree.isCompact_body_of_finitelyBranching hfin⟩
  obtain ⟨b, hb⟩ := Descriptive.exists_le_of_isCompact_baire hK
  refine ⟨Descriptive.Tree.prefixTree K, Descriptive.Tree.isPruned_prefixTree K, fun u _ ↦ ?_,
    Descriptive.Tree.body_prefixTree_eq_of_isClosed hK.isClosed⟩
  refine (Set.finite_le_nat (b u.length)).subset fun a ha ↦ ?_
  rw [Set.mem_ofPred_eq, Descriptive.Tree.mem_prefixTree_iff_length] at ha
  rcases ha with ⟨x, hxK, hlen⟩
  have hget : x u.length = a := by
    have h1 : x u.length = (u ++ [a])[u.length]'(by simp) :=
      Descriptive.seqPrefix_eq_iff.mp hlen u.length (by simp)
    simpa using h1
  exact hget ▸ hb x hxK u.length

end DominatingNumber

/-! ### Compact Partition Number (`compactPartitionNumber`, `𝔞_T`) -/

section CompactPartitionNumber

/-- The compact partition number $\mathfrak{a}_T$: the least cardinality of a partition of Baire
space $\mathbb{N} \to \mathbb{N}$ into nonempty compact subsets. -/
@[expose] noncomputable def compactPartitionNumber : _root_.Cardinal.{0} :=
  sInf {κ : _root_.Cardinal.{0} |
    ∃ 𝒦 : Set (Set (ℕ → ℕ)), #𝒦 = κ ∧ (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
      𝒦.PairwiseDisjoint id ∧ ⋃₀ 𝒦 = Set.univ}

/-- Definitional equality unfolding `PaperLib.Cardinal.Baire.compactPartitionNumber`. -/
lemma compactPartitionNumber_def :
    compactPartitionNumber = sInf {κ : _root_.Cardinal.{0} |
      ∃ 𝒦 : Set (Set (ℕ → ℕ)), #𝒦 = κ ∧ (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
        𝒦.PairwiseDisjoint id ∧ ⋃₀ 𝒦 = Set.univ} :=
  rfl

private lemma continuum_mem_compactPartitionNumber_set :
    𝔠 ∈ {κ : _root_.Cardinal.{0} |
      ∃ 𝒦 : Set (Set (ℕ → ℕ)), #𝒦 = κ ∧ (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
        𝒦.PairwiseDisjoint id ∧ ⋃₀ 𝒦 = Set.univ} := by
  let 𝒦 : Set (Set (ℕ → ℕ)) := Set.range (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ)))
  refine ⟨𝒦, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun f : ℕ → ℕ ↦ ({f} : Set (ℕ → ℕ))) :=
      fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
    rw [_root_.Cardinal.mk_range_eq _ hinj, mk_baireSpace]
  · rintro _ ⟨f, rfl⟩
    exact ⟨isCompact_singleton, Set.singleton_nonempty f⟩
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
    exact Set.disjoint_singleton.mpr fun hfg ↦ hne (congrArg _ hfg)
  · ext f
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨{f}, ⟨f, rfl⟩, rfl⟩⟩

/-- Every partition of Baire space $\mathbb{N} \to \mathbb{N}$ into nonempty compact subsets has
cardinality at least `PaperLib.Cardinal.Baire.compactPartitionNumber`. -/
theorem compactPartitionNumber_le_of_partition {𝒦 : Set (Set (ℕ → ℕ))}
    (hK : ∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) (hpd : 𝒦.PairwiseDisjoint id)
    (hcov : ⋃₀ 𝒦 = Set.univ) : compactPartitionNumber ≤ #𝒦 :=
  csInf_le' ⟨𝒦, rfl, hK, hpd, hcov⟩

/-- The infimum `PaperLib.Cardinal.Baire.compactPartitionNumber` is attained by a partition of
Baire space $\mathbb{N} \to \mathbb{N}$ into nonempty compact subsets. -/
theorem exists_compact_partition_mk_eq_compactPartitionNumber :
    ∃ 𝒦 : Set (Set (ℕ → ℕ)),
      #𝒦 = compactPartitionNumber ∧
      (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
      𝒦.PairwiseDisjoint id ∧
      ⋃₀ 𝒦 = Set.univ :=
  csInf_mem ⟨𝔠, continuum_mem_compactPartitionNumber_set⟩

/-- Every topological space $X$ homeomorphic to Baire space $\mathbb{N} \to \mathbb{N}$ admits a
partition into nonempty compact subsets of cardinality
`Cardinal.lift.{u, 0} PaperLib.Cardinal.Baire.compactPartitionNumber`. -/
theorem exists_compact_partition_homeomorph {X : Type u} [TopologicalSpace X]
    (e : X ≃ₜ (ℕ → ℕ)) :
    ∃ 𝒦 : Set (Set X),
      #𝒦 = _root_.Cardinal.lift.{u, 0} compactPartitionNumber ∧
      (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
      𝒦.PairwiseDisjoint id ∧
      ⋃₀ 𝒦 = Set.univ := by
  obtain ⟨𝒦₀, hcard, hK₀, hpd₀, hcov₀⟩ := exists_compact_partition_mk_eq_compactPartitionNumber
  let mapSet : Set (ℕ → ℕ) → Set X := fun K ↦ e ⁻¹' K
  have hmap_inj : Function.Injective mapSet := Set.preimage_injective.mpr e.surjective
  refine ⟨mapSet '' 𝒦₀, ?_, ?_, ?_, ?_⟩
  · have hmk := _root_.Cardinal.mk_image_eq_lift mapSet 𝒦₀ hmap_inj
    simpa [hcard] using hmk
  · rintro _ ⟨K, hKmem, rfl⟩
    obtain ⟨hc, hne⟩ := hK₀ K hKmem
    refine ⟨e.isCompact_preimage.mpr hc, ?_⟩
    obtain ⟨y, hy⟩ := hne
    exact ⟨e.symm y, by simpa [mapSet] using hy⟩
  · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩ hne
    have hK_ne : K₁ ≠ K₂ := fun h ↦ hne (congrArg mapSet h)
    exact (hpd₀ hK₁ hK₂ hK_ne).preimage e
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hex : e x ∈ ⋃₀ 𝒦₀ := hcov₀ ▸ Set.mem_univ (e x)
    rcases Set.mem_sUnion.mp hex with ⟨K, hKmem, hxK⟩
    exact Set.mem_sUnion.mpr ⟨mapSet K, ⟨K, hKmem, rfl⟩, hxK⟩

/-- For any topological space $X$ homeomorphic to Baire space $\mathbb{N} \to \mathbb{N}$, the
least cardinality of a partition of $X$ into nonempty compact subsets equals
`Cardinal.lift.{u, 0} PaperLib.Cardinal.Baire.compactPartitionNumber`. -/
theorem compactPartitionNumber_eq_sInf_homeomorph {X : Type u} [TopologicalSpace X]
    (e : X ≃ₜ (ℕ → ℕ)) :
    _root_.Cardinal.lift.{u, 0} compactPartitionNumber = sInf {κ : _root_.Cardinal.{u} |
      ∃ 𝒦 : Set (Set X), #𝒦 = κ ∧ (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
        𝒦.PairwiseDisjoint id ∧ ⋃₀ 𝒦 = Set.univ} := by
  have hSne : {κ : _root_.Cardinal.{u} | ∃ 𝒦 : Set (Set X), #𝒦 = κ ∧
      (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
      𝒦.PairwiseDisjoint id ∧ ⋃₀ 𝒦 = Set.univ}.Nonempty := by
    obtain ⟨𝒦, hcard, hK, hpd, hcov⟩ := exists_compact_partition_homeomorph e
    exact ⟨_, 𝒦, hcard, hK, hpd, hcov⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro κ ⟨𝒦, rfl, hK, hpd, hcov⟩
    let mapSet : Set X → Set (ℕ → ℕ) := fun K ↦ e '' K
    have hmap_inj : Function.Injective mapSet := Set.image_injective.mpr e.injective
    have hle : compactPartitionNumber ≤ #(mapSet '' 𝒦) := by
      refine compactPartitionNumber_le_of_partition ?_ ?_ ?_
      · rintro _ ⟨K, hKmem, rfl⟩
        exact ⟨(hK K hKmem).1.image e.continuous, (hK K hKmem).2.image e⟩
      · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩ hne
        have hK_ne : K₁ ≠ K₂ := fun h ↦ hne (congrArg mapSet h)
        change Disjoint (e '' K₁) (e '' K₂)
        rw [Set.disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx⟩
        exact Set.disjoint_left.mp (hpd hK₁ hK₂ hK_ne) hx₁ (e.injective hx ▸ hx₂)
      · refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
        have hey : e.symm y ∈ ⋃₀ 𝒦 := hcov ▸ Set.mem_univ (e.symm y)
        rcases Set.mem_sUnion.mp hey with ⟨K, hKmem, hyK⟩
        exact Set.mem_sUnion.mpr ⟨mapSet K, ⟨K, hKmem, rfl⟩, ⟨e.symm y, hyK, e.apply_symm_apply y⟩⟩
    have hmk := _root_.Cardinal.mk_image_eq_lift mapSet 𝒦 hmap_inj
    simpa using (_root_.Cardinal.lift_le.{u, 0}.mpr hle).trans_eq hmk
  · obtain ⟨𝒦, hcard, hK, hpd, hcov⟩ := exists_compact_partition_homeomorph e
    exact csInf_le' ⟨𝒦, hcard, hK, hpd, hcov⟩

/-- The dominating number is at most the compact partition number:
$\mathfrak{d} \le \mathfrak{a}_T$. -/
theorem dominatingNumber_le_compactPartitionNumber :
    dominatingNumber ≤ compactPartitionNumber := by
  obtain ⟨𝒦, hcard, hK, -, hcov⟩ := exists_compact_partition_mk_eq_compactPartitionNumber
  exact (dominatingNumber_le_of_isCompact_cover (fun K hKmem ↦ (hK K hKmem).1) hcov).trans_eq hcard

/-- Every partition of Baire space into nonempty compact subsets is uncountable:
$\aleph_1 \le \mathfrak{a}_T$. -/
theorem aleph_one_le_compactPartitionNumber : ℵ₁ ≤ compactPartitionNumber :=
  aleph_one_le_dominatingNumber.trans dominatingNumber_le_compactPartitionNumber

@[simp]
theorem compactPartitionNumber_pos : 0 < compactPartitionNumber :=
  (_root_.Cardinal.aleph0_pos.trans _root_.Cardinal.aleph0_lt_aleph_one).trans_le
    aleph_one_le_compactPartitionNumber

@[simp]
theorem compactPartitionNumber_ne_zero : compactPartitionNumber ≠ 0 :=
  compactPartitionNumber_pos.ne'

@[simp]
theorem compactPartitionNumber_add_aleph0 : compactPartitionNumber + ℵ₀ = compactPartitionNumber :=
  _root_.Cardinal.add_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_compactPartitionNumber)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_compactPartitionNumber)

@[simp]
theorem aleph0_add_compactPartitionNumber : ℵ₀ + compactPartitionNumber = compactPartitionNumber :=
  (add_comm _ _).trans compactPartitionNumber_add_aleph0

@[simp]
theorem compactPartitionNumber_mul_aleph0 : compactPartitionNumber * ℵ₀ = compactPartitionNumber :=
  _root_.Cardinal.mul_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_compactPartitionNumber)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_compactPartitionNumber)
    _root_.Cardinal.aleph0_ne_zero

@[simp]
theorem aleph0_mul_compactPartitionNumber : ℵ₀ * compactPartitionNumber = compactPartitionNumber :=
  (mul_comm _ _).trans compactPartitionNumber_mul_aleph0

/-- The compact partition number is at most the continuum:
$\mathfrak{a}_T \le \mathfrak{c}$. -/
theorem compactPartitionNumber_le_continuum : compactPartitionNumber ≤ 𝔠 :=
  csInf_le' continuum_mem_compactPartitionNumber_set

end CompactPartitionNumber

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the Cantor-cube bounding box
$B(\mathbf{1}) = \{f : \mathbb{N} \to \mathbb{N} \mid \forall n, f(n) \le 1\}$ in Baire space is
compact, closed, and nowhere dense. -/
theorem isCompact_and_isNowhereDense_baireCompactBox_one :
    IsCompact (Descriptive.baireCompactBox (fun _ ↦ 1) : Set (ℕ → ℕ)) ∧
    IsNowhereDense (Descriptive.baireCompactBox (fun _ ↦ 1) : Set (ℕ → ℕ)) :=
  ⟨(Descriptive.baireCompactBox (fun _ ↦ 1)).isCompact,
    isNowhereDense_of_isCompact_baire (Descriptive.baireCompactBox (fun _ ↦ 1)).isCompact⟩

/-- Positive witness: the compact nowhere-dense Cantor cube $B(\mathbf{1})$ in Baire space is
uncountable (embedding `ℕ → Bool`). -/
theorem not_countable_baireCompactBox_one :
    ¬ (Descriptive.baireCompactBox (fun _ ↦ 1) : Set (ℕ → ℕ)).Countable := by
  let ι : (ℕ → Bool) → (Descriptive.baireCompactBox (fun _ ↦ 1) : Set (ℕ → ℕ)) :=
    fun ω ↦ ⟨fun n ↦ if ω n then 1 else 0, by
      rw [Descriptive.coe_baireCompactBox]
      intro n
      cases h : ω n <;> simp [h]⟩
  have hinj : Function.Injective ι := by
    intro ω₁ ω₂ h
    ext n
    have hn : (ι ω₁).val n = (ι ω₂).val n := congrFun (congrArg Subtype.val h) n
    cases h₁ : ω₁ n <;> cases h₂ : ω₂ n <;> simp_all [ι]
  have hle : 𝔠 ≤ #(Descriptive.baireCompactBox (fun _ ↦ 1) : Set (ℕ → ℕ)) := by
    simpa [_root_.Cardinal.power_def] using _root_.Cardinal.mk_le_of_injective hinj
  intro hcnt
  exact (_root_.Cardinal.aleph0_lt_continuum.trans_le hle).not_ge
    (_root_.Cardinal.le_aleph0_iff_set_countable.mpr hcnt)

/-- Negative witness: the countable union of uncountable compact closed nowhere-dense boxes
$\bigcup_{k \in \mathbb{N}} \{f \mid \forall n, f(n) \le k + 1\}$ fails to cover
$\mathbb{N} \to \mathbb{N}$ (both by `iUnion_ne_univ_of_isClosed_isNowhereDense_of_mk_lt_covMeager`
and explicitly via `id`). -/
theorem iUnion_baireCompactBox_succ_ne_univ :
    (⋃ k : ℕ, (Descriptive.baireCompactBox (fun _ ↦ k + 1) : Set (ℕ → ℕ))) ≠ Set.univ ∧
    (id : ℕ → ℕ) ∉ ⋃ k : ℕ, (Descriptive.baireCompactBox (fun _ ↦ k + 1) : Set (ℕ → ℕ)) := by
  refine ⟨?_, ?_⟩
  · refine iUnion_ne_univ_of_isClosed_isNowhereDense_of_mk_lt_covMeager
      (fun k ↦ Descriptive.isClosed_Iic_baire _)
      (fun k ↦ isNowhereDense_of_isCompact_baire (Descriptive.baireCompactBox _).isCompact) ?_
    simpa using _root_.Cardinal.aleph0_lt_aleph_one.trans_le aleph_one_le_covMeager
  · intro hid
    rcases Set.mem_iUnion.mp hid with ⟨k, hk⟩
    have hle : k + 2 ≤ k + 1 := hk (k + 2)
    omega

/-- Negative witness: the whole Baire space $\mathbb{N} \to \mathbb{N}$ is neither meagre nor
compact. -/
theorem not_isMeagre_univ_baire : ¬ IsMeagre (Set.univ : Set (ℕ → ℕ)) :=
  not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

/-- Negative witness: the whole Baire space $\mathbb{N} \to \mathbb{N}$ is not compact. -/
theorem not_isCompact_univ_baire : ¬ IsCompact (Set.univ : Set (ℕ → ℕ)) :=
  fun h ↦ not_isMeagre_univ_baire (isNowhereDense_of_isCompact_baire h).isMeagre

/-- Negative witness: a basic clopen cylinder `PiNat.wordCylinder [0]` in
$\mathbb{N} \to \mathbb{N}$ is nonempty and open, hence not nowhere dense (and not meagre). -/
theorem not_isNowhereDense_wordCylinder_singleton :
    ¬ IsNowhereDense (PiNat.wordCylinder [0] : Set (ℕ → ℕ)) := by
  intro hnd
  have hmeagre : IsMeagre (PiNat.wordCylinder [0] : Set (ℕ → ℕ)) := hnd.isMeagre
  have hne : (PiNat.wordCylinder [0] : Set (ℕ → ℕ)).Nonempty :=
    ⟨PiNat.prependWord [0] 0, PiNat.prependWord_mem_wordCylinder _ _⟩
  exact not_isMeagre_of_isOpen (PiNat.isOpen_wordCylinder [0]) hne hmeagre

/-- Positive witness for `dominatingNumber`: the proper subset $\{f : \mathbb{N} \to \mathbb{N} \mid
\mathrm{StrictMono}\; f\}$ is a dominating family in Baire space. -/
theorem forall_exists_strictMono_eventuallyLE :
    (∀ g : ℕ → ℕ, ∃ f ∈ {h : ℕ → ℕ | StrictMono h}, g ≤ᶠ[Filter.atTop] f) ∧
    {h : ℕ → ℕ | StrictMono h} ≠ Set.univ := by
  refine ⟨fun g ↦ ?_, fun heq ↦ ?_⟩
  · let f : ℕ → ℕ := Nat.rec (g 0) fun n fn ↦ max (fn + 1) (g (n + 1))
    have hf_step : ∀ n, f n < f (n + 1) := fun n ↦ by
      change f n < max (f n + 1) (g (n + 1))
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (f n)) (le_max_left _ _)
    have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_step
    have hgf : g ≤ f := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_right _ _
    exact ⟨f, hf_mono, Eventually.of_forall hgf⟩
  · have hmem : (0 : ℕ → ℕ) ∈ {h : ℕ → ℕ | StrictMono h} := by
      rw [heq]
      exact Set.mem_univ _
    exact (lt_irrefl 0) (hmem Nat.zero_lt_one)

/-- Negative witness for `dominatingNumber`: the countable family of linear sequences
$n \mapsto k n + k$ ($k \in \mathbb{N}$) fails to eventually dominate $n \mapsto n^2$. -/
theorem not_dominating_linear_family :
    ¬ (∀ g : ℕ → ℕ, ∃ f ∈ Set.range (fun k n : ℕ ↦ k * n + k), g ≤ᶠ[Filter.atTop] f) := by
  intro h
  obtain ⟨_, ⟨k, rfl⟩, hdom⟩ := h (fun n ↦ n ^ 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
  let m := max N (k + 2)
  have hm : m ^ 2 ≤ k * m + k := hN m (le_max_left N (k + 2))
  have hmk : k + 2 ≤ m := le_max_right N (k + 2)
  have hsq : k * m + k < m ^ 2 := by nlinarith
  exact (Nat.not_lt.mpr hm) hsq

/-- Negative witness via `iUnion_ne_univ_of_isCompact_of_mk_lt_dominatingNumber`: the countable
union of compact boxes $\bigcup_{k \in \mathbb{N}} \{f \mid \forall n, f(n) \le k n + k\}$ does
not cover $\mathbb{N} \to \mathbb{N}$. -/
theorem iUnion_linear_baireCompactBox_ne_univ :
    (⋃ k : ℕ, (Descriptive.baireCompactBox (fun n ↦ k * n + k) : Set (ℕ → ℕ))) ≠ Set.univ := by
  refine iUnion_ne_univ_of_isCompact_of_mk_lt_dominatingNumber
    (fun k ↦ (Descriptive.baireCompactBox _).isCompact) ?_
  simpa using _root_.Cardinal.aleph0_lt_aleph_one.trans_le aleph_one_le_dominatingNumber

/-- Positive nontrivial witness for `compactPartitionNumber`: partitioning Baire space
$\mathbb{N} \to \mathbb{N}$ into the fibers $K_g = \{f \mid \forall n, f(n)/2 = g(n)\}$ produces
a partition of cardinality $\mathfrak{c}$ into pairwise disjoint, nonempty, uncountable compact
Cantor sets. -/
theorem exists_cantor_compact_partition_baire :
    ∃ 𝒦 : Set (Set (ℕ → ℕ)),
      #𝒦 = 𝔠 ∧
      (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty ∧ ¬ K.Countable) ∧
      𝒦.PairwiseDisjoint id ∧
      ⋃₀ 𝒦 = Set.univ := by
  let piece : (ℕ → ℕ) → Set (ℕ → ℕ) := fun g ↦ {f | ∀ n, f n / 2 = g n}
  have hinj : Function.Injective piece := by
    intro g₁ g₂ h
    ext n
    have hmem : (fun m ↦ 2 * g₁ m) ∈ piece g₂ := by
      rw [← h]
      intro m
      dsimp only
      omega
    have hn := hmem n
    dsimp only at hn
    omega
  refine ⟨Set.range piece, ?_, ?_, ?_, ?_⟩
  · rw [_root_.Cardinal.mk_range_eq _ hinj, mk_baireSpace]
  · rintro _ ⟨g, rfl⟩
    have hsub : piece g ⊆ (Descriptive.baireCompactBox (fun n ↦ 2 * g n + 1) : Set (ℕ → ℕ)) := by
      intro f hf n
      have hfn := hf n
      dsimp only
      omega
    have hclosed : IsClosed (piece g) := by
      have heq : piece g = ⋂ n : ℕ, (fun f : ℕ → ℕ ↦ f n / 2) ⁻¹' {g n} := by
        ext f
        simp [piece]
      rw [heq]
      exact isClosed_iInter fun n ↦
        (isClosed_discrete {g n}).preimage
          ((continuous_of_discreteTopology (f := fun x : ℕ ↦ x / 2)).comp (continuous_apply n))
    have hcomp : IsCompact (piece g) :=
      (Descriptive.baireCompactBox (fun n ↦ 2 * g n + 1)).isCompact.of_isClosed_subset hclosed hsub
    have hne : (piece g).Nonempty := ⟨fun n ↦ 2 * g n, fun n ↦ by dsimp only; omega⟩
    have hunc : ¬ (piece g).Countable := by
      let emb : (ℕ → Bool) → piece g := fun ω ↦
        ⟨fun n ↦ 2 * g n + if ω n then 1 else 0, fun n ↦ by
          dsimp only
          split_ifs <;> omega⟩
      have hemb_inj : Function.Injective emb := by
        intro ω₁ ω₂ h
        ext n
        have hn : (emb ω₁).val n = (emb ω₂).val n := congrFun (congrArg Subtype.val h) n
        cases h₁ : ω₁ n <;> cases h₂ : ω₂ n <;> simp_all [emb]
      have hle : 𝔠 ≤ #(piece g) := by
        simpa [_root_.Cardinal.power_def] using _root_.Cardinal.mk_le_of_injective hemb_inj
      intro hcnt
      exact (_root_.Cardinal.aleph0_lt_continuum.trans_le hle).not_ge
        (_root_.Cardinal.le_aleph0_iff_set_countable.mpr hcnt)
    exact ⟨hcomp, hne, hunc⟩
  · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ hne
    change Disjoint (piece g₁) (piece g₂)
    rw [Set.disjoint_left]
    intro f hf₁ hf₂
    apply hne
    congr 1
    ext n
    exact (hf₁ n).symm.trans (hf₂ n)
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ ?_
    exact Set.mem_sUnion.mpr ⟨piece (fun n ↦ f n / 2), ⟨_, rfl⟩, fun _ ↦ rfl⟩

/-- Negative sharpness witness for `compactPartitionNumber`: Baire space $\mathbb{N} \to \mathbb{N}$
admits a countable partition into nonempty clopen subsets $\{f \mid f(0) = k\}$, none of which is
compact; thus compactness cannot be weakened to closedness or clopenness in $\mathfrak{a}_T$. -/
theorem exists_countable_clopen_partition_not_isCompact_baire :
    ∃ 𝒞 : Set (Set (ℕ → ℕ)),
      #𝒞 = ℵ₀ ∧
      (∀ C ∈ 𝒞, IsClopen C ∧ C.Nonempty ∧ ¬ IsCompact C) ∧
      𝒞.PairwiseDisjoint id ∧
      ⋃₀ 𝒞 = Set.univ := by
  let clopenSlice : ℕ → Set (ℕ → ℕ) := fun k ↦ {f | f 0 = k}
  have hinj : Function.Injective clopenSlice := by
    intro k₁ k₂ h
    have hmem : (fun _ : ℕ ↦ k₁) ∈ clopenSlice k₂ := h ▸ rfl
    exact hmem
  refine ⟨Set.range clopenSlice, ?_, ?_, ?_, ?_⟩
  · rw [_root_.Cardinal.mk_range_eq _ hinj, _root_.Cardinal.mk_nat]
  · rintro _ ⟨k, rfl⟩
    have hopen : IsOpen (clopenSlice k) := by
      change IsOpen ((fun f : ℕ → ℕ ↦ f 0) ⁻¹' {k})
      exact (isOpen_discrete {k}).preimage (continuous_apply 0)
    have hclosed : IsClosed (clopenSlice k) := by
      change IsClosed ((fun f : ℕ → ℕ ↦ f 0) ⁻¹' {k})
      exact (isClosed_discrete {k}).preimage (continuous_apply 0)
    have hne : (clopenSlice k).Nonempty := ⟨fun _ ↦ k, rfl⟩
    have hnc : ¬ IsCompact (clopenSlice k) := by
      intro hcomp
      obtain ⟨b, hb⟩ := Descriptive.exists_le_of_isCompact_baire hcomp
      let f : ℕ → ℕ := fun n ↦ if n = 0 then k else b 1 + 1
      have hmem : f ∈ clopenSlice k := rfl
      have hle : b 1 + 1 ≤ b 1 := hb f hmem 1
      omega
    exact ⟨⟨hclosed, hopen⟩, hne, hnc⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    change Disjoint (clopenSlice k₁) (clopenSlice k₂)
    rw [Set.disjoint_left]
    intro f hf₁ hf₂
    exact hne (congrArg clopenSlice (hf₁.symm.trans hf₂))
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ ?_
    exact Set.mem_sUnion.mpr ⟨clopenSlice (f 0), ⟨f 0, rfl⟩, rfl⟩

/-- Homeomorphism witness for `exists_compact_partition_homeomorph`: the integer sequence space
$\mathbb{N} \to \mathbb{Z}$ admits a partition into nonempty compact subsets of cardinality
`PaperLib.Cardinal.Baire.compactPartitionNumber`. -/
theorem exists_compact_partition_pi_int :
    ∃ 𝒦 : Set (Set (ℕ → ℤ)),
      #𝒦 = compactPartitionNumber ∧
      (∀ K ∈ 𝒦, IsCompact K ∧ K.Nonempty) ∧
      𝒦.PairwiseDisjoint id ∧
      ⋃₀ 𝒦 = Set.univ := by
  let e₀ : ℤ ≃ₜ ℕ :=
    { toEquiv := Equiv.intEquivNat
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let e : (ℕ → ℤ) ≃ₜ (ℕ → ℕ) := Homeomorph.piCongrRight fun _ ↦ e₀
  simpa using exists_compact_partition_homeomorph e

end Witnesses

end PaperLib.Cardinal.Baire
