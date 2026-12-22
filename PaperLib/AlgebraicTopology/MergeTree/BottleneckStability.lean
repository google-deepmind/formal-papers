module

public import PaperLib.AlgebraicTopology.MergeTree.ElderRule
public import PaperLib.AlgebraicTopology.MergeTree.Labeled

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

/-!
# Bottleneck Stability of Cellular Merge Trees

This module proves bottleneck stability of the Elder Rule persistence barcode for finite cellular
merge trees with respect to the interleaving distance under standard Lean axioms, together with
sharp leaf-count bounds, the one-leaf intrinsic subspace base case, and canonical open geodesic
conjectures on the merge tree moduli space `MT`.

Given any cophenetic matrix `M : Matrix (Fin n) (Fin n) ℝ` and index permutation
`σ : Equiv.Perm (Fin n)`, we define the matrix-level Elder Rule barcode `cophBarcodeWith M hM σ`
and prove that for any labeled merge tree `L : LabeledMergeTree V n` and any permutation `σ`
sorting the diagonal heights `p ↦ L.copheneticMatrix (σ p) (σ p)` in nondecreasing order, the
bottleneck distance between `cophBarcodeWith L.copheneticMatrix _ σ` and `L.tree.elderBarcode`
vanishes (`LabeledMergeTree.bottleneckDist_cophBarcodeWith_eq_zero`), since duplicate or non-leaf
labels contribute only zero-length diagonal intervals.

Interpolating between two cophenetic matrices by convex combinations projected via the minimax
Floyd–Warshall closure `Matrix.subdominantUltrametric` preserves the affine diagonal heights while
remaining `1`-Lipschitz in the entrywise supremum norm. Partitioning `[0, 1]` at the finite set of
pairwise diagonal crossing times yields a single diagonal-monotone permutation on each subinterval,
establishing `LabeledMergeTree.bottleneckDist_le_labeledInterleavingDist` and hence bottleneck
stability (`MergeTree.bottleneckDist_le_interleavingDist`,
`MergeTree.bottleneckRealDist_le_interleavingDist`, `MT.bottleneckPseudoMetric_dist_le_dist`),
followed by leaf positivity, `MT.OptimalGeodesicLeafBoundConjecture`,
`MT.RestrictedIntrinsicGapConjecture`, `MT.not_exists_path_subspace_of_numLeaves_one_right`, and
`MT.subspace_one_intrinsicDist_eq`.

## Main declarations

- `AlgebraicTopology.cophDeath`, `AlgebraicTopology.diag_le_cophDeath`,
  `AlgebraicTopology.cophInterval`, `AlgebraicTopology.cophBarcodeWith`: cophenetic matrix Elder
  Rule barcode along an index permutation.
- `AlgebraicTopology.LabeledMergeTree.bottleneckDist_cophBarcodeWith_eq_zero`,
  `AlgebraicTopology.LabeledMergeTree.bottleneckDist_le_labeledInterleavingDist`,
  `AlgebraicTopology.MergeTree.bottleneckDist_le_interleavingDist`,
  `AlgebraicTopology.MergeTree.bottleneckRealDist_le_interleavingDist`,
  `AlgebraicTopology.MT.bottleneckPseudoMetric_dist_le_dist`: labeled bridge and bottleneck
  stability of the Elder Rule barcode.
- `AlgebraicTopology.MT.one_le_numLeaves`, `AlgebraicTopology.MT.subspace_zero_eq_empty`,
  `AlgebraicTopology.MT.not_exists_numLeaves_zero`,
  `AlgebraicTopology.MT.OptimalGeodesicLeafBoundConjecture`,
  `AlgebraicTopology.MT.RestrictedIntrinsicGapConjecture`,
  `AlgebraicTopology.MT.not_exists_path_subspace_of_numLeaves_one_right`,
  `AlgebraicTopology.MT.subspace_one_intrinsicDist_eq`: leaf bounds, open geodesic conjectures,
  and one-leaf intrinsic isometry.

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

open ExtendedPersistence

/-! ### 1. Cophenetic Matrix Elder Barcode -/

/-- Minimum cophenetic merge value of `σ p` with an earlier index `σ q` (`q < p`) when
`0 < p.val`. -/
noncomputable def cophDeath {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (p : Fin n) (hp : 0 < p.val) : ℝ :=
  (Finset.univ.filter (· < p)).inf'
    ⟨⟨0, lt_trans hp p.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    (fun q ↦ M (σ p) (σ q))

/-- Definitional unfolding of `AlgebraicTopology.cophDeath`. -/
lemma cophDeath_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (p : Fin n) (hp : 0 < p.val) :
    cophDeath M σ p hp = (Finset.univ.filter (· < p)).inf'
      ⟨⟨0, lt_trans hp p.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      (fun q ↦ M (σ p) (σ q)) := by rfl

/-- For a cophenetic matrix `M`, `M (σ p) (σ p)` does not exceed `cophDeath M σ p hp`. -/
theorem diag_le_cophDeath {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsCopheneticMatrix)
    (σ : Equiv.Perm (Fin n)) (p : Fin n) (hp : 0 < p.val) :
    M (σ p) (σ p) ≤ cophDeath M σ p hp := by
  rw [cophDeath_def]; exact Finset.le_inf' _ _ fun q _ ↦ hM.diag_le (σ p) (σ q)

/-- Extended persistence interval assigned to index `p : Fin n` of a cophenetic matrix `M` along a
permutation `σ`: `[M (σ p) (σ p), ∞)` when `p.val = 0`, and
`[M (σ p) (σ p), cophDeath M σ p hp)` when `0 < p.val`. -/
noncomputable def cophInterval {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) (p : Fin n) : BarcodeInterval :=
  if hp : 0 < p.val then
    BarcodeInterval.ofFinite (M (σ p) (σ p)) (cophDeath M σ p hp) (diag_le_cophDeath hM σ p hp)
  else BarcodeInterval.ofInfinite (M (σ p) (σ p))

/-- Definitional unfolding of `AlgebraicTopology.cophInterval`. -/
lemma cophInterval_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    cophInterval M hM σ p = if hp : 0 < p.val then
      BarcodeInterval.ofFinite (M (σ p) (σ p)) (cophDeath M σ p hp) (diag_le_cophDeath hM σ p hp)
    else BarcodeInterval.ofInfinite (M (σ p) (σ p)) := by rfl

/-- Evaluation of `cophInterval` at a positive index `0 < p.val`. -/
@[simp, grind =] lemma cophInterval_of_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) {p : Fin n} (hp : 0 < p.val) :
    cophInterval M hM σ p = BarcodeInterval.ofFinite (M (σ p) (σ p)) (cophDeath M σ p hp)
      (diag_le_cophDeath hM σ p hp) := by rw [cophInterval_def]; split_ifs; rfl

/-- Evaluation of `cophInterval` at the initial index `p.val = 0`. -/
@[simp, grind =] lemma cophInterval_of_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) {p : Fin n} (hp : p.val = 0) :
    cophInterval M hM σ p = BarcodeInterval.ofInfinite (M (σ p) (σ p)) := by
  rw [cophInterval_def]; split_ifs with h <;> [omega; rfl]

/-- Extended persistence barcode extracted directly from a cophenetic matrix `M` along `σ`. -/
noncomputable def cophBarcodeWith {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) : Barcode :=
  (Finset.univ : Finset (Fin n)).val.map (cophInterval M hM σ)

/-- Definitional unfolding of `AlgebraicTopology.cophBarcodeWith`. -/
lemma cophBarcodeWith_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) :
    cophBarcodeWith M hM σ = (Finset.univ : Finset (Fin n)).val.map (cophInterval M hM σ) := by rfl

private lemma cophBarcodeWith_congr {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.IsCopheneticMatrix) (hM₂ : M₂.IsCopheneticMatrix) (h : M₁ = M₂)
    (σ : Equiv.Perm (Fin n)) : cophBarcodeWith M₁ hM₁ σ = cophBarcodeWith M₂ hM₂ σ := by
  subst h; rfl

/-! ### 2. Bridge from `LabeledMergeTree` to `MergeTree.elderBarcode` -/

private lemma bottleneckDist_add_eq_zero_of_diagCost_eq_zero (B Z : Barcode)
    (hZ : ∀ I ∈ Z, I.diagCost = 0) :
    bottleneckDist (B + Z) B = 0 ∧ bottleneckDist B (B + Z) = 0 := by
  have hright : bottleneckDist B (B + Z) = 0 := by
    let pairs := B.map fun I ↦ (I, I)
    have hfst : pairs.map Prod.fst = B := by
      simp only [pairs, Multiset.map_map, Function.comp_def, Multiset.map_id']
    have hsnd : pairs.map Prod.snd = B := by
      simp only [pairs, Multiset.map_map, Function.comp_def, Multiset.map_id']
    let PM : PartialMatching B (B + Z) := ⟨pairs, hfst.le, hsnd.symm ▸ Multiset.le_add_right B Z⟩
    have hunL : PM.unmatchedLeft = 0 :=
      add_left_cancel ((hfst ▸ PM.fst_add_unmatchedLeft).trans (add_zero B).symm)
    have hunR : PM.unmatchedRight = Z := add_left_cancel (hsnd ▸ PM.snd_add_unmatchedRight)
    have hcost : PM.cost ≤ 0 := by
      rw [PM.cost_le_iff, hunL, hunR]
      refine ⟨fun p hp ↦ ?_, fun I hI ↦ False.elim (Multiset.notMem_zero I hI),
        fun J hJ ↦ (hZ J hJ).le⟩
      obtain ⟨I, _, rfl⟩ := Multiset.mem_map.mp (show p ∈ pairs from hp)
      simp [intervalDist_self]
    exact nonpos_iff_eq_zero.mp ((bottleneckDist_le_cost PM).trans hcost)
  exact ⟨(bottleneckDist_comm (B + Z) B).trans hright, hright⟩

/-- Evaluating `cophBarcodeWith` on the cophenetic matrix of a labeled merge tree `L` along any
permutation `σ` that orders the diagonal heights nondecreasingly yields a barcode at bottleneck
distance zero from `L.tree.elderBarcode`. -/
theorem LabeledMergeTree.bottleneckDist_cophBarcodeWith_eq_zero {V : Type*} [Fintype V]
    {n : ℕ} (L : LabeledMergeTree V n) (σ : Equiv.Perm (Fin n))
    (hσ : Monotone (fun p : Fin n ↦ L.copheneticMatrix (σ p) (σ p))) :
    bottleneckDist (cophBarcodeWith L.copheneticMatrix L.copheneticMatrix_isCopheneticMatrix σ)
      L.tree.elderBarcode = 0 := by
  classical
  let T := L.tree
  have _ : NeZero n := ⟨L.pos_n.ne'⟩
  have _ : NeZero T.leaves.card := ⟨by have := T.one_le_leaves_card; omega⟩
  let x : Fin n → T := fun p ↦ L.label (σ p)
  have hx_diag : ∀ p : Fin n, L.copheneticMatrix (σ p) (σ p) = T (x p) :=
    fun p ↦ L.copheneticMatrix_diag (σ p)
  have hx_apply : ∀ p q : Fin n, L.copheneticMatrix (σ p) (σ q) = T (T.lca (x p) (x q)) :=
    fun p q ↦ L.copheneticMatrix_apply (σ p) (σ q)
  have hx_mono : Monotone (fun p : Fin n ↦ T (x p)) := fun p q hpq ↦ by
    simpa only [hx_diag] using hσ hpq
  have hfib : ∀ l : T.leaves, (Finset.univ.filter (fun p : Fin n ↦ x p = l.val)).Nonempty :=
    fun l ↦ let ⟨i, hi⟩ := L.leaves_subset l.val l.property
      ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x, hi]⟩⟩
  let firstIdx : T.leaves → Fin n := fun l ↦
    (Finset.univ.filter (fun p : Fin n ↦ x p = l.val)).min' (hfib l)
  have hx_firstIdx : ∀ l : T.leaves, x (firstIdx l) = l.val := fun l ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hfib l))).2
  have firstIdx_le : ∀ {l : T.leaves} {p : Fin n}, x p = l.val → firstIdx l ≤ p := fun {l p} hp ↦
    Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
  have firstIdx_inj : Function.Injective firstIdx := fun l₁ l₂ h ↦
    Subtype.ext (by rw [← hx_firstIdx l₁, h, hx_firstIdx l₂])
  let S : Finset (Fin n) := T.leaves.attach.image firstIdx
  have hS_card : S.card = T.leaves.card := by
    rw [Finset.card_image_of_injective _ firstIdx_inj, Finset.card_attach]
  have hp₀_mem : (0 : Fin n) ∈ S := by
    obtain ⟨l₀, hl₀, hl₀_le⟩ := T.exists_leaf_le (x 0)
    have heq : x 0 = l₀ := by
      by_contra hne
      have hlt : T l₀ < T (x 0) := T.strictMono_of_le (lt_of_le_of_ne hl₀_le (Ne.symm hne))
      have hm : T (x 0) ≤ T (x (firstIdx ⟨l₀, hl₀⟩)) := hx_mono (Fin.zero_le _)
      rw [hx_firstIdx ⟨l₀, hl₀⟩] at hm; linarith
    exact Finset.mem_image.mpr ⟨⟨l₀, hl₀⟩, Finset.mem_attach _ _,
      le_antisymm (firstIdx_le heq) (Fin.zero_le _)⟩
  let ψ : Fin T.leaves.card ↪o Fin n := S.orderEmbOfFin hS_card
  have hψ_mem : ∀ k : Fin T.leaves.card, ψ k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S hS_card k
  have hψ_zero : ψ 0 = 0 := by
    have hmem : (0 : Fin n) ∈ Set.range ψ := by rwa [Finset.range_orderEmbOfFin S hS_card]
    obtain ⟨k, hk⟩ := hmem; exact le_antisymm (hk ▸ ψ.monotone (Fin.zero_le k)) (Fin.zero_le _)
  let ord : T.MonoLeafOrder :=
    { toFun := fun k ↦ x (ψ k)
      injective := fun k₁ k₂ (h : x (ψ k₁) = x (ψ k₂)) ↦ by
        obtain ⟨l₁, _, hl₁⟩ := Finset.mem_image.mp (hψ_mem k₁)
        obtain ⟨l₂, _, hl₂⟩ := Finset.mem_image.mp (hψ_mem k₂)
        have hl : l₁ = l₂ := Subtype.ext (by rw [← hx_firstIdx l₁, hl₁, h, ← hl₂, hx_firstIdx l₂])
        exact ψ.injective (hl₁.symm.trans (hl ▸ hl₂))
      mem_leaves := fun k ↦ by
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (hψ_mem k)
        rw [← hl, hx_firstIdx l]
        exact l.property
      monotone_height := fun _ _ hij ↦ hx_mono (ψ.monotone hij) }
  have hψ_indexOf : ∀ {l : T} (hl : l ∈ T.leaves), ψ (ord.indexOf hl) = firstIdx ⟨l, hl⟩ := by
    intro l hl; obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp (hψ_mem (ord.indexOf hl))
    have h1 : x (ψ (ord.indexOf hl)) = l := ord.apply_indexOf hl
    rw [← hl', hx_firstIdx l'] at h1
    exact hl'.symm.trans (congrArg firstIdx (Subtype.ext h1 : l' = ⟨l, hl⟩))
  have hcoph_on_S : ∀ k : Fin T.leaves.card,
      cophInterval L.copheneticMatrix L.copheneticMatrix_isCopheneticMatrix σ (ψ k) =
        T.elderInterval ord k := by
    intro k; by_cases hk : 0 < k.val
    · have hp : 0 < (ψ k).val := by have hlt : ψ 0 < ψ k := ψ.strictMono hk; rwa [hψ_zero] at hlt
      rw [cophInterval_of_pos _ _ _ hp, T.elderInterval_of_pos ord hk]
      have hdeath : cophDeath L.copheneticMatrix σ (ψ k) hp = T (T.elderDeath ord k hk) := by
        refine le_antisymm ?_ ?_
        · obtain ⟨j, hjk, hdeath_eq⟩ := T.exists_lt_elderDeath_eq_lca ord k hk
          have hψj : ψ j ∈ Finset.univ.filter (· < ψ k) :=
            (Finset.mem_filter (p := (· < ψ k))).mpr ⟨Finset.mem_univ _, ψ.strictMono hjk⟩
          calc cophDeath L.copheneticMatrix σ (ψ k) hp
              ≤ L.copheneticMatrix (σ (ψ k)) (σ (ψ j)) := Finset.inf'_le _ hψj
            _ = T (T.lca (ord k) (ord j)) := hx_apply (ψ k) (ψ j)
            _ = T (T.elderDeath ord k hk) := by rw [hdeath_eq]
        · rw [cophDeath_def]; refine Finset.le_inf' _ _ fun q hq ↦ ?_
          have hq_lt : q < ψ k := (Finset.mem_filter.mp hq).2
          obtain ⟨l, hl, hle⟩ := T.exists_leaf_le (x q)
          let j := ord.indexOf hl; have hψj_eq : ψ j = firstIdx ⟨l, hl⟩ := hψ_indexOf hl
          have hψj_lt : ψ j < ψ k := by
            by_cases hlq : x q = l
            · exact (hψj_eq ▸ firstIdx_le hlq).trans_lt hq_lt
            · have hlt_T : T (x (ψ j)) < T (x q) := by
                rw [hψj_eq, hx_firstIdx ⟨l, hl⟩]
                exact T.strictMono_of_le (lt_of_le_of_ne hle (Ne.symm hlq))
              exact (lt_of_not_ge fun hge ↦ not_le_of_gt hlt_T (hx_mono hge)).trans hq_lt
          rw [hx_apply]
          exact T.monotone_toFun (T.elderDeath_le_of_le ord k hk (T.le_lca_left _ _)
            (ψ.lt_iff_lt.mp hψj_lt) ((ord.apply_indexOf hl).symm ▸ hle.trans (T.le_lca_right _ _)))
      ext
      · simp only [BarcodeInterval.ofFinite_birth, L.copheneticMatrix_diag]; rfl
      · simp only [BarcodeInterval.ofFinite_death, hdeath]
    · have hk0 : k.val = 0 := by omega
      have hp0 : (ψ k).val = 0 := by rw [show k = 0 from Fin.ext hk0, hψ_zero, Fin.val_zero]
      rw [cophInterval_of_eq_zero _ _ _ hp0, T.elderInterval_of_eq_zero ord hk0, hx_diag]; rfl
  have hcoph_off_S : ∀ p ∈ Sᶜ,
      (cophInterval L.copheneticMatrix L.copheneticMatrix_isCopheneticMatrix σ p).diagCost = 0 := by
    intro p hp_compl; have hpS : p ∉ S := Finset.mem_compl.mp hp_compl
    have hp : 0 < p.val := by
      by_contra h0
      exact hpS ((Fin.ext (by rw [Fin.val_zero]; omega) : p = 0) ▸ hp₀_mem)
    have hdeath : cophDeath L.copheneticMatrix σ p hp = T (x p) := by
      refine le_antisymm ?_
        (hx_diag p ▸ diag_le_cophDeath L.copheneticMatrix_isCopheneticMatrix σ p hp)
      obtain ⟨l, hl, hle⟩ := T.exists_leaf_le (x p)
      let q := firstIdx ⟨l, hl⟩
      have hqS : q ∈ S := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      have hqp : q < p := by
        by_cases hlp : x p = l
        · exact lt_of_le_of_ne (firstIdx_le hlp) (fun h ↦ hpS (h ▸ hqS))
        · by_contra hge
          have hm : T (x p) ≤ T (x q) := hx_mono (not_lt.mp hge)
          rw [hx_firstIdx ⟨l, hl⟩] at hm
          exact not_lt_of_ge hm (T.strictMono_of_le (lt_of_le_of_ne hle (Ne.symm hlp)))
      have hlca : T.lca (x p) (x q) = x p := by
        rw [T.lca_comm, show x q = l from hx_firstIdx ⟨l, hl⟩]; exact T.lca_eq_self_of_le hle
      have hq_mem : q ∈ Finset.univ.filter (· < p) :=
        (Finset.mem_filter (p := (· < p))).mpr ⟨Finset.mem_univ q, hqp⟩
      calc cophDeath L.copheneticMatrix σ p hp
          ≤ L.copheneticMatrix (σ p) (σ q) := Finset.inf'_le _ hq_mem
        _ = T (T.lca (x p) (x q)) := hx_apply p q
        _ = T (x p) := by rw [hlca]
    rw [cophInterval_of_pos _ _ _ hp,
      BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _),
      BarcodeInterval.ofFinite_birth, hdeath, hx_diag p]; simp
  have hS_map : Finset.univ.map ψ.toEmbedding = S := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hp; exact hψ_mem k)
    (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hS_card])
  have huniv_val : (Finset.univ : Finset (Fin n)).val = S.val + Sᶜ.val := by
    have hunion : S.disjUnion Sᶜ disjoint_compl_right = Finset.univ := by
      simp [Finset.disjUnion_eq_union]
    rw [← hunion, Finset.disjUnion_val]
  have hbar_S :
      S.val.map (cophInterval L.copheneticMatrix L.copheneticMatrix_isCopheneticMatrix σ) =
        T.elderBarcode := by
    rw [← hS_map, Finset.map_val, Multiset.map_map, T.elderBarcode_eq_elderBarcodeWith ord,
      MergeTree.elderBarcodeWith_def]
    exact Multiset.map_congr rfl fun k _ ↦ hcoph_on_S k
  let Z : Barcode :=
    Sᶜ.val.map (cophInterval L.copheneticMatrix L.copheneticMatrix_isCopheneticMatrix σ)
  have hZ : ∀ I ∈ Z, I.diagCost = 0 := fun I hI ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hI; exact hcoph_off_S p hp
  rw [show cophBarcodeWith L.copheneticMatrix L.copheneticMatrix_isCopheneticMatrix σ =
      T.elderBarcode + Z by rw [cophBarcodeWith_def, huniv_val, Multiset.map_add, hbar_S]]
  exact (bottleneckDist_add_eq_zero_of_diagCost_eq_zero T.elderBarcode Z hZ).1

/-! ### 3. Piecewise-Linear Cophenetic Interpolation and Bottleneck Stability -/

private lemma abs_sub_cophDeath_le {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr : ∀ i j : Fin n, |M₁ i j - M₂ i j| ≤ r) (σ : Equiv.Perm (Fin n)) (p : Fin n)
    (hp : 0 < p.val) : |cophDeath M₁ σ p hp - cophDeath M₂ σ p hp| ≤ r := by
  have h1 : cophDeath M₁ σ p hp - r ≤ cophDeath M₂ σ p hp := by
    rw [cophDeath_def]; refine Finset.le_inf' _ _ fun q hq ↦ ?_
    linarith [Finset.inf'_le (f := fun q ↦ M₁ (σ p) (σ q)) hq,
      (abs_sub_le_iff.mp (hr (σ p) (σ q))).1]
  have h2 : cophDeath M₂ σ p hp - r ≤ cophDeath M₁ σ p hp := by
    rw [cophDeath_def]; refine Finset.le_inf' _ _ fun q hq ↦ ?_
    linarith [Finset.inf'_le (f := fun q ↦ M₂ (σ p) (σ q)) hq,
      (abs_sub_le_iff.mp (hr (σ p) (σ q))).2]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma bottleneckDist_cophBarcodeWith_le {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.IsCopheneticMatrix) (hM₂ : M₂.IsCopheneticMatrix) (σ : Equiv.Perm (Fin n)) {r : ℝ}
    (hr : ∀ i j : Fin n, |M₁ i j - M₂ i j| ≤ r) :
    bottleneckDist (cophBarcodeWith M₁ hM₁ σ) (cophBarcodeWith M₂ hM₂ σ) ≤ ENNReal.ofReal r := by
  let pairs := (Finset.univ : Finset (Fin n)).val.map fun p ↦
    (cophInterval M₁ hM₁ σ p, cophInterval M₂ hM₂ σ p)
  have hfst : pairs.map Prod.fst = cophBarcodeWith M₁ hM₁ σ := by
    rw [cophBarcodeWith_def, Multiset.map_map]; rfl
  have hsnd : pairs.map Prod.snd = cophBarcodeWith M₂ hM₂ σ := by
    rw [cophBarcodeWith_def, Multiset.map_map]; rfl
  let PM : PartialMatching (cophBarcodeWith M₁ hM₁ σ) (cophBarcodeWith M₂ hM₂ σ) :=
    ⟨pairs, hfst.le, hsnd.le⟩
  have hunL : PM.unmatchedLeft = 0 :=
    add_left_cancel ((hfst ▸ PM.fst_add_unmatchedLeft).trans (add_zero _).symm)
  have hunR : PM.unmatchedRight = 0 :=
    add_left_cancel ((hsnd ▸ PM.snd_add_unmatchedRight).trans (add_zero _).symm)
  refine (bottleneckDist_le_cost PM).trans ?_
  rw [PM.cost_le_iff, hunL, hunR]
  refine ⟨fun pq hpq ↦ ?_, fun I hI ↦ False.elim (Multiset.notMem_zero I hI),
    fun J hJ ↦ False.elim (Multiset.notMem_zero J hJ)⟩
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp (show pq ∈ pairs from hpq)
  by_cases hp : 0 < p.val
  · rw [cophInterval_of_pos M₁ hM₁ σ hp, cophInterval_of_pos M₂ hM₂ σ hp,
      intervalDist_coe_coe (BarcodeInterval.ofFinite_death _ _ _)
        (BarcodeInterval.ofFinite_death _ _ _)]
    refine ENNReal.ofReal_le_ofReal (max_le ?_ (abs_sub_cophDeath_le hr σ p hp))
    simpa only [BarcodeInterval.ofFinite_birth] using hr (σ p) (σ p)
  · have hp0 : p.val = 0 := by omega
    rw [cophInterval_of_eq_zero M₁ hM₁ σ hp0, cophInterval_of_eq_zero M₂ hM₂ σ hp0,
      intervalDist_top_top (BarcodeInterval.ofInfinite_death _)
        (BarcodeInterval.ofInfinite_death _)]
    simpa only [BarcodeInterval.ofInfinite_birth] using ENNReal.ofReal_le_ofReal (hr (σ p) (σ p))

private lemma subdominantUltrametric_diag_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i j : Fin n, A i i ≤ A i j) (i : Fin n) : A.subdominantUltrametric i i = A i i := by
  refine le_antisymm (A.subdominantUltrametric_le i i) ?_
  rw [Matrix.subdominantUltrametric_def]
  suffices h : ∀ (k : ℕ) (a b : Fin n), A a a ≤ Matrix.fw A k a b from h n i i
  intro k; induction k with
  | zero => intro a b; rw [Matrix.fw_zero]; exact hdiag a b
  | succ k ih =>
    intro a b; rw [Matrix.fw_succ, Matrix.fwStep_def]; split_ifs with hk
    · exact le_min (ih a b) ((ih a ⟨k, hk⟩).trans (le_max_left _ _))
    · exact ih a b

private lemma bottleneckDist_fin_chain_le {K : ℕ} (B : Fin (K + 1) → Barcode) :
    bottleneckDist (B 0) (B (Fin.last K)) ≤
      ∑ r : Fin K, bottleneckDist (B r.castSucc) (B r.succ) := by
  induction K with
  | zero => change bottleneckDist (B 0) (B 0) ≤ _; simp [bottleneckDist_self]
  | succ K ih =>
    have hih := ih (fun i ↦ B i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
    rw [Fin.sum_univ_castSucc, ← Fin.succ_last K]
    exact (bottleneckDist_triangle (B 0) (B (Fin.last K).castSucc)
      (B (Fin.last K).succ)).trans (add_le_add hih le_rfl)

private lemma sum_fin_sub_telescope {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∑ r : Fin K, (f r.succ - f r.castSucc) = f (Fin.last K) - f 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hih := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
    rw [Fin.sum_univ_castSucc, hih, Fin.succ_last]; ring

/-- For any two `n`-labeled merge trees `L₁` and `L₂`, the extended bottleneck distance between
their Elder Rule barcodes is bounded above by their labeled interleaving distance. -/
theorem LabeledMergeTree.bottleneckDist_le_labeledInterleavingDist {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {n : ℕ} (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n) :
    bottleneckDist L₁.tree.elderBarcode L₂.tree.elderBarcode ≤
      ENNReal.ofReal (L₁.labeledInterleavingDist L₂) := by
  classical
  let hn : 0 < n := L₁.pos_n
  have hM₁ := L₁.copheneticMatrix_isCopheneticMatrix
  have hM₂ := L₂.copheneticMatrix_isCopheneticMatrix
  let δ := L₁.labeledInterleavingDist L₂
  have hδ : 0 ≤ δ := L₁.labeledInterleavingDist_nonneg L₂
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ (1 - t) • L₁.copheneticMatrix + t • L₂.copheneticMatrix
  have hA_symm : ∀ t : ℝ, Matrix.transpose (A t) = A t := fun t ↦ by
    ext i j; simp only [A, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hM₁.apply_comm i j, hM₂.apply_comm i j]
  have hA_diag : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ i j : Fin n, A t i i ≤ A t i j :=
    fun ht0 ht1 i j ↦ by
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hM₁.diag_le i j) (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left (hM₂.diag_le i j) ht0)
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (A t).subdominantUltrametric
  have hM : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (M t).IsCopheneticMatrix :=
    fun ht0 ht1 ↦ Matrix.isCopheneticMatrix_subdominantUltrametric (hA_symm _) (hA_diag ht0 ht1)
  have hM_diag : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ i : Fin n,
      M t i i = (1 - t) * L₁.copheneticMatrix i i + t * L₂.copheneticMatrix i i :=
    fun ht0 ht1 i ↦ by
      dsimp only [M]; rw [subdominantUltrametric_diag_eq (hA_diag ht0 ht1) i]; simp [A, smul_eq_mul]
  have hM_lip : ∀ (s t : ℝ) (i j : Fin n), |M s i j - M t i j| ≤ |s - t| * δ := fun s t i j ↦ by
    refine Matrix.abs_sub_subdominantUltrametric_le (fun a b ↦ ?_) i j
    have hdiff : A s a b - A t a b =
        (t - s) * (L₁.copheneticMatrix a b - L₂.copheneticMatrix a b) := by
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hdiff, abs_mul, abs_sub_comm t s]
    exact mul_le_mul_of_nonneg_left (L₁.abs_sub_le_labeledInterleavingDist L₂ a b) (abs_nonneg _)
  let rawCrossings : Finset ℝ := (Finset.univ : Finset (Fin n × Fin n)).biUnion fun pq ↦
    let d₀ := L₁.copheneticMatrix pq.1 pq.1 - L₁.copheneticMatrix pq.2 pq.2
    let d₁ := L₂.copheneticMatrix pq.1 pq.1 - L₂.copheneticMatrix pq.2 pq.2
    if d₀ = d₁ then ∅ else {d₀ / (d₀ - d₁)}
  let crossings : Finset ℝ := ({0, 1} : Finset ℝ) ∪ rawCrossings.filter (fun t ↦ 0 ≤ t ∧ t ≤ 1)
  have h0_mem : (0 : ℝ) ∈ crossings := Finset.mem_union_left _ (by simp)
  have h1_mem : (1 : ℝ) ∈ crossings := Finset.mem_union_left _ (by simp)
  have hcross_bounds : ∀ t ∈ crossings, 0 ≤ t ∧ t ≤ 1 := fun t ht ↦ by
    rcases Finset.mem_union.mp ht with h01 | hraw
    · rcases Finset.mem_insert.mp h01 with rfl | h1
      · exact ⟨le_rfl, zero_le_one⟩
      · obtain rfl := Finset.mem_singleton.mp h1; exact ⟨zero_le_one, le_rfl⟩
    · exact (Finset.mem_filter.mp hraw).2
  have hcard_two : 2 ≤ crossings.card := by
    have hc : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    exact hc ▸ Finset.card_le_card Finset.subset_union_left
  let K : ℕ := crossings.card - 1
  have hK : crossings.card = K + 1 := by omega
  let e : Fin (K + 1) ≃o crossings := crossings.orderIsoOfFin hK
  have he0 : (e 0 : ℝ) = 0 := by
    have hle : (e 0 : ℝ) ≤ (e (e.symm ⟨0, h0_mem⟩) : ℝ) :=
      Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le _))
    rw [OrderIso.apply_symm_apply] at hle
    exact le_antisymm hle (hcross_bounds _ (e 0).property).1
  have he1 : (e (Fin.last K) : ℝ) = 1 := by
    have hge : (e (e.symm ⟨1, h1_mem⟩) : ℝ) ≤ (e (Fin.last K) : ℝ) :=
      Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last _))
    rw [OrderIso.apply_symm_apply] at hge
    exact le_antisymm (hcross_bounds _ (e (Fin.last K)).property).2 hge
  let Lgrid : ∀ s : Fin (K + 1), LabeledMergeTree (ClusterVertex (M (e s).val)) n := fun s ↦
    labeledOfCopheneticMatrix (M (e s).val) hn
      (hM (hcross_bounds _ (e s).property).1 (hcross_bounds _ (e s).property).2)
  have hstep : ∀ r : Fin K,
      bottleneckDist (Lgrid r.castSucc).tree.elderBarcode (Lgrid r.succ).tree.elderBarcode ≤
        ENNReal.ofReal (((e r.succ : ℝ) - (e r.castSucc : ℝ)) * δ) := by
    intro r
    set u : ℝ := (e r.castSucc).val; set v : ℝ := (e r.succ).val
    have huv : u < v := Subtype.coe_lt_coe.mpr (e.strictMono r.castSucc_lt_succ)
    have hu : 0 ≤ u ∧ u ≤ 1 := hcross_bounds u (e r.castSucc).property
    have hv : 0 ≤ v ∧ v ≤ 1 := hcross_bounds v (e r.succ).property
    set m : ℝ := (u + v) / 2 with hm_def
    have hm : 0 ≤ m ∧ m ≤ 1 := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ M m i i)
    have hσ_m : Monotone (fun p : Fin n ↦ M m (σ p) (σ p)) := Tuple.monotone_sort (fun i ↦ M m i i)
    have hσ_end : ∀ t : ℝ, u ≤ t → t ≤ v → Monotone (fun p : Fin n ↦ M t (σ p) (σ p)) := by
      intro t htu htv p q hpq; by_contra hnot
      have hgt : M t (σ q) (σ q) < M t (σ p) (σ p) := not_le.mp hnot
      let i := σ p; let j := σ q; have hm_le : M m i i ≤ M m j j := hσ_m hpq
      set d₀ := L₁.copheneticMatrix i i - L₁.copheneticMatrix j j
      set d₁ := L₂.copheneticMatrix i i - L₂.copheneticMatrix j j
      have ht_bounds : 0 ≤ t ∧ t ≤ 1 := ⟨hu.1.trans htu, htv.trans hv.2⟩
      have hgt' : 0 < d₀ - t * (d₀ - d₁) := by
        linarith [hM_diag ht_bounds.1 ht_bounds.2 i, hM_diag ht_bounds.1 ht_bounds.2 j]
      have hm_le' : d₀ - m * (d₀ - d₁) ≤ 0 := by
        linarith [hM_diag hm.1 hm.2 i, hM_diag hm.1 hm.2 j]
      have hd_ne : d₀ ≠ d₁ := fun heq ↦ by
        rw [heq, sub_self, mul_zero, sub_zero] at hgt' hm_le'; linarith
      set tstar : ℝ := d₀ / (d₀ - d₁)
      have hd_sub : d₀ - d₁ ≠ 0 := sub_ne_zero.mpr hd_ne
      have hd₀_eq : d₀ = tstar * (d₀ - d₁) := (div_mul_cancel₀ d₀ hd_sub).symm
      have hprod_t : 0 < (tstar - t) * (d₀ - d₁) := by linarith
      have hprod_m : (tstar - m) * (d₀ - d₁) ≤ 0 := by linarith
      have htstar_in : u < tstar ∧ tstar < v := by
        rcases lt_or_gt_of_ne hd_sub with hneg | hpos
        · exact ⟨by linarith [show m ≤ tstar by nlinarith, huv],
            by linarith [show tstar < t by nlinarith]⟩
        · exact ⟨by linarith [show t < tstar by nlinarith],
            by linarith [show tstar ≤ m by nlinarith, huv]⟩
      have htstar_mem : tstar ∈ crossings := by
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_,
          ⟨by linarith [hu.1, htstar_in.1], by linarith [hv.2, htstar_in.2]⟩⟩)
        refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
        dsimp only; split_ifs with h
        · exact absurd h hd_ne
        · exact Finset.mem_singleton_self _
      let idx := e.symm ⟨tstar, htstar_mem⟩
      have hidx_gt : r.val < idx.val := by
        change r.castSucc < idx
        rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]; exact Subtype.coe_lt_coe.mp htstar_in.1
      have hidx_lt : idx.val < r.val + 1 := by
        change idx < r.succ
        rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]; exact Subtype.coe_lt_coe.mp htstar_in.2
      omega
    have hMu := hM hu.1 hu.2; have hMv := hM hv.1 hv.2
    have hcoph_u : (Lgrid r.castSucc).copheneticMatrix = M u :=
      copheneticMatrix_labeledOfCopheneticMatrix (M u) hn hMu
    have hcoph_v : (Lgrid r.succ).copheneticMatrix = M v :=
      copheneticMatrix_labeledOfCopheneticMatrix (M v) hn hMv
    have hzero_u :
        bottleneckDist (Lgrid r.castSucc).tree.elderBarcode (cophBarcodeWith (M u) hMu σ) = 0 := by
      rw [bottleneckDist_comm, ← cophBarcodeWith_congr
        (Lgrid r.castSucc).copheneticMatrix_isCopheneticMatrix hMu hcoph_u σ]
      exact (Lgrid r.castSucc).bottleneckDist_cophBarcodeWith_eq_zero σ
        (by simpa only [hcoph_u] using hσ_end u le_rfl huv.le)
    have hzero_v :
        bottleneckDist (cophBarcodeWith (M v) hMv σ) (Lgrid r.succ).tree.elderBarcode = 0 := by
      rw [← cophBarcodeWith_congr (Lgrid r.succ).copheneticMatrix_isCopheneticMatrix hMv hcoph_v σ]
      exact (Lgrid r.succ).bottleneckDist_cophBarcodeWith_eq_zero σ
        (by simpa only [hcoph_v] using hσ_end v huv.le le_rfl)
    have hmid : bottleneckDist (cophBarcodeWith (M u) hMu σ) (cophBarcodeWith (M v) hMv σ) ≤
        ENNReal.ofReal ((v - u) * δ) :=
      bottleneckDist_cophBarcodeWith_le hMu hMv σ fun a b ↦ by
        have hle := hM_lip u v a b
        rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv.le)] at hle; exact hle
    calc bottleneckDist (Lgrid r.castSucc).tree.elderBarcode (Lgrid r.succ).tree.elderBarcode
        ≤ bottleneckDist (Lgrid r.castSucc).tree.elderBarcode (cophBarcodeWith (M u) hMu σ) +
            (bottleneckDist (cophBarcodeWith (M u) hMu σ) (cophBarcodeWith (M v) hMv σ) +
              bottleneckDist (cophBarcodeWith (M v) hMv σ) (Lgrid r.succ).tree.elderBarcode) :=
          (bottleneckDist_triangle _ (cophBarcodeWith (M u) hMu σ) _).trans
            (add_le_add le_rfl (bottleneckDist_triangle _ (cophBarcodeWith (M v) hMv σ) _))
      _ ≤ 0 + (ENNReal.ofReal ((v - u) * δ) + 0) := by
          rw [hzero_u, hzero_v]; exact add_le_add le_rfl (add_le_add hmid le_rfl)
      _ = ENNReal.ofReal ((v - u) * δ) := by simp
  have hbar0 : (Lgrid 0).tree.elderBarcode = L₁.tree.elderBarcode := by
    have hA0 : A (e 0).val = L₁.copheneticMatrix := by rw [he0]; ext a b; simp [A]
    have hc0 : (Lgrid 0).copheneticMatrix = L₁.copheneticMatrix :=
      (copheneticMatrix_labeledOfCopheneticMatrix _ hn _).trans
        (by simp only [M, hA0]; exact hM₁.subdominantUltrametric_eq)
    obtain ⟨φ₀⟩ := LabeledMergeTree.nonempty_iso_of_copheneticMatrix_eq hc0
    exact φ₀.elderBarcode_eq
  have hbar1 : (Lgrid (Fin.last K)).tree.elderBarcode = L₂.tree.elderBarcode := by
    have hA1 : A (e (Fin.last K)).val = L₂.copheneticMatrix := by rw [he1]; ext a b; simp [A]
    have hc1 : (Lgrid (Fin.last K)).copheneticMatrix = L₂.copheneticMatrix :=
      (copheneticMatrix_labeledOfCopheneticMatrix _ hn _).trans
        (by simp only [M, hA1]; exact hM₂.subdominantUltrametric_eq)
    obtain ⟨φ₁⟩ := LabeledMergeTree.nonempty_iso_of_copheneticMatrix_eq hc1
    exact φ₁.elderBarcode_eq
  rw [← hbar0, ← hbar1]
  calc bottleneckDist (Lgrid 0).tree.elderBarcode (Lgrid (Fin.last K)).tree.elderBarcode
      ≤ ∑ r : Fin K,
          bottleneckDist (Lgrid r.castSucc).tree.elderBarcode (Lgrid r.succ).tree.elderBarcode :=
        bottleneckDist_fin_chain_le (fun s ↦ (Lgrid s).tree.elderBarcode)
    _ ≤ ∑ r : Fin K, ENNReal.ofReal (((e r.succ : ℝ) - (e r.castSucc : ℝ)) * δ) :=
        Finset.sum_le_sum fun r _ ↦ hstep r
    _ = ENNReal.ofReal (∑ r : Fin K, ((e r.succ : ℝ) - (e r.castSucc : ℝ)) * δ) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg
          (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (e.monotone r.castSucc_le_succ))) hδ]
    _ = ENNReal.ofReal δ := by
        rw [← Finset.sum_mul, sum_fin_sub_telescope (fun s ↦ (e s : ℝ)), he0, he1]; simp

/-- Bottleneck stability of the Elder Rule persistence barcode on cellular merge trees: the
extended bottleneck distance is bounded above by the merge tree interleaving distance. -/
theorem MergeTree.bottleneckDist_le_interleavingDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    bottleneckDist T₁.elderBarcode T₂.elderBarcode ≤ ENNReal.ofReal (T₁.interleavingDist T₂) := by
  obtain ⟨L₁, L₂, hT₁, hT₂, hdist⟩ := T₁.exists_labeled_eq_interleavingDist T₂
  have h := L₁.bottleneckDist_le_labeledInterleavingDist L₂
  rwa [hT₁, hT₂, hdist] at h

/-- Real-valued bottleneck stability of the Elder Rule persistence barcode on cellular merge
trees. -/
theorem MergeTree.bottleneckRealDist_le_interleavingDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    bottleneckRealDist T₁.elderBarcode T₂.elderBarcode ≤ T₁.interleavingDist T₂ := by
  have h := T₁.bottleneckDist_le_interleavingDist T₂
  have hinf : T₁.elderBarcode.infiniteCount = T₂.elderBarcode.infiniteCount := by
    rw [T₁.elderBarcode_infiniteCount, T₂.elderBarcode_infiniteCount]
  rw [← ofReal_bottleneckRealDist hinf] at h
  exact (ENNReal.ofReal_le_ofReal_iff (T₁.interleavingDist_nonneg T₂)).mp h

private lemma exists_rep_MT (x : MT) : ∃ (k : ℕ) (T : MergeTree (Fin k)), T.toMT = x := by
  rcases Quotient.exists_rep x with ⟨⟨k, T⟩, h⟩
  refine ⟨k, T, ?_⟩; rw [MergeTree.toMT_def]
  have heq : Quotient.mk mtSetoid ⟨Fintype.card (Fin k), T.reindex (Fintype.equivFin (Fin k))⟩ =
      Quotient.mk mtSetoid ⟨k, T⟩ :=
    Quotient.sound ⟨(MergeTree.isoReindex (Fintype.equivFin (Fin k)) T).symm⟩
  exact heq.trans h

/-- On the merge tree moduli space `MT`, the Elder Rule bottleneck pseudometric is bounded above by
the interleaving metric. -/
theorem MT.bottleneckPseudoMetric_dist_le_dist (x y : MT) :
    MT.bottleneckPseudoMetric.dist x y ≤ Dist.dist x y := by
  obtain ⟨_, T₁, rfl⟩ := exists_rep_MT x; obtain ⟨_, T₂, rfl⟩ := exists_rep_MT y
  rw [MT.bottleneckPseudoMetric_dist, toMT_elderBarcode, toMT_elderBarcode, toMT_dist_eq]
  exact T₁.bottleneckRealDist_le_interleavingDist T₂

/-! ### 4. Leaf-Count Bounds, `MT.subspace 1` Base Case, and Geodesic Conjectures -/

/-- Every merge tree isomorphism class `x : MT` has at least one leaf. -/
theorem MT.one_le_numLeaves (x : MT) : 1 ≤ x.numLeaves := by
  obtain ⟨_, T, rfl⟩ := exists_rep_MT x; rw [toMT_numLeaves]; exact T.one_le_leaves_card

/-- The zero-leaf stratum `MT.subspace 0` of the merge tree moduli space is empty. -/
@[simp] theorem MT.subspace_zero_eq_empty : MT.subspace 0 = ∅ := by
  ext x; simp only [MT.mem_subspace_iff, Set.mem_empty_iff_false, iff_false]
  have hx := MT.one_le_numLeaves x; omega

/-- No cellular merge tree in `MT` has zero leaves. -/
theorem MT.not_exists_numLeaves_zero : ¬ ∃ x : MT, x.numLeaves = 0 := by
  rintro ⟨x, hx⟩; have h1 := MT.one_le_numLeaves x; omega

/-- Canonical open conjecture on optimal leaf-count bounds for simultaneous interleaving and
bottleneck geodesics on the merge tree moduli space `MT`: every pair `x, y : MT` is joined by a
path in `MT.subspace (x.numLeaves + y.numLeaves - 1)` whose `MT.bottleneckPseudoMetric` and
interleaving path lengths both equal `ENNReal.ofReal (dist x y)`, and for every `1 ≤ n` and
`1 ≤ m` there exist `x, y : MT` with `x.numLeaves = n` and `y.numLeaves = m` admitting no
interleaving geodesic confined to `MT.subspace (n + m - 2)`. -/
def MT.OptimalGeodesicLeafBoundConjecture : Prop :=
  (∀ x y : MT, ∃ γ : Path x y,
    (∀ t : unitInterval, γ t ∈ MT.subspace (x.numLeaves + y.numLeaves - 1)) ∧
    Metric.pathLength MT.bottleneckPseudoMetric γ = ENNReal.ofReal (Dist.dist x y) ∧
    Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ = ENNReal.ofReal (Dist.dist x y)) ∧
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∃ x y : MT,
    x.numLeaves = n ∧ y.numLeaves = m ∧ ¬ ∃ γ : Path x y,
      (∀ t : unitInterval, γ t ∈ MT.subspace (n + m - 2)) ∧
      Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ)

/-- Definitional unfolding of `AlgebraicTopology.MT.OptimalGeodesicLeafBoundConjecture`. -/
lemma MT.optimalGeodesicLeafBoundConjecture_def :
    MT.OptimalGeodesicLeafBoundConjecture =
      ((∀ x y : MT, ∃ γ : Path x y,
        (∀ t : unitInterval, γ t ∈ MT.subspace (x.numLeaves + y.numLeaves - 1)) ∧
        Metric.pathLength MT.bottleneckPseudoMetric γ = ENNReal.ofReal (Dist.dist x y) ∧
        Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ =
          ENNReal.ofReal (Dist.dist x y)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∃ x y : MT,
        x.numLeaves = n ∧ y.numLeaves = m ∧ ¬ ∃ γ : Path x y,
          (∀ t : unitInterval, γ t ∈ MT.subspace (n + m - 2)) ∧
          Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ)) := by rfl

/-- Logical characterization of `AlgebraicTopology.MT.OptimalGeodesicLeafBoundConjecture`. -/
@[simp] theorem MT.optimalGeodesicLeafBoundConjecture_iff :
    MT.OptimalGeodesicLeafBoundConjecture ↔
      (∀ x y : MT, ∃ γ : Path x y,
        (∀ t : unitInterval, γ t ∈ MT.subspace (x.numLeaves + y.numLeaves - 1)) ∧
        Metric.pathLength MT.bottleneckPseudoMetric γ = ENNReal.ofReal (Dist.dist x y) ∧
        Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ =
          ENNReal.ofReal (Dist.dist x y)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∃ x y : MT,
        x.numLeaves = n ∧ y.numLeaves = m ∧ ¬ ∃ γ : Path x y,
          (∀ t : unitInterval, γ t ∈ MT.subspace (n + m - 2)) ∧
          Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ) := Iff.rfl

/-- Canonical open conjecture on the strict gap between the ambient interleaving metric and the
restricted intrinsic metric on the leaf-bounded stratum `MT.subspace n` for every `1 < n`. -/
def MT.RestrictedIntrinsicGapConjecture : Prop :=
  ∀ n : ℕ, 1 < n → ∃ x : MT.subspace n, ∃ y : MT.subspace n,
    ENNReal.ofReal (Dist.dist x.val y.val) <
      Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y

/-- Definitional unfolding of `AlgebraicTopology.MT.RestrictedIntrinsicGapConjecture`. -/
lemma MT.restrictedIntrinsicGapConjecture_def :
    MT.RestrictedIntrinsicGapConjecture =
      (∀ n : ℕ, 1 < n → ∃ x : MT.subspace n, ∃ y : MT.subspace n,
        ENNReal.ofReal (Dist.dist x.val y.val) <
          Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y) :=
  by rfl

/-- Logical characterization of `AlgebraicTopology.MT.RestrictedIntrinsicGapConjecture`. -/
@[simp] theorem MT.restrictedIntrinsicGapConjecture_iff :
    MT.RestrictedIntrinsicGapConjecture ↔
      ∀ n : ℕ, 1 < n → ∃ x : MT.subspace n, ∃ y : MT.subspace n,
        ENNReal.ofReal (Dist.dist x.val y.val) <
          Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y :=
  Iff.rfl

/-- Sharpness obstruction at `y.numLeaves = 1`: no path from `x` to `y` can remain inside
`MT.subspace (x.numLeaves + y.numLeaves - 2)`, since `x` itself has more leaves than that bound. -/
theorem MT.not_exists_path_subspace_of_numLeaves_one_right {x y : MT} (hy : y.numLeaves = 1) :
    ¬ ∃ γ : Path x y, ∀ t : unitInterval, γ t ∈ MT.subspace (x.numLeaves + y.numLeaves - 2) := by
  rintro ⟨γ, hγ⟩
  have h0 : x ∈ MT.subspace (x.numLeaves + y.numLeaves - 2) := by simpa only [γ.source] using hγ 0
  rw [MT.mem_subspace_iff] at h0; have hx := MT.one_le_numLeaves x; omega

/-- On the one-leaf stratum `MT.subspace 1`, the restricted intrinsic distance equals the ambient
interleaving distance (confirming that `1 < n` is necessary in
`MT.RestrictedIntrinsicGapConjecture`). -/
theorem MT.subspace_one_intrinsicDist_eq (x y : MT.subspace 1) :
    Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y =
      ENNReal.ofReal (Dist.dist x.val y.val) := by
  refine le_antisymm ?_
    (Metric.edist_le_intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y)
  obtain ⟨k₁, T₁, hx⟩ := exists_rep_MT x.val; obtain ⟨k₂, T₂, hy⟩ := exists_rep_MT y.val
  have hcard₁ : T₁.leaves.card = 1 := le_antisymm
    (by
      have h := x.property
      rwa [← hx, MT.mem_subspace_iff, toMT_numLeaves] at h)
    T₁.one_le_leaves_card
  have hcard₂ : T₂.leaves.card = 1 := le_antisymm
    (by
      have h := y.property
      rwa [← hy, MT.mem_subspace_iff, toMT_numLeaves] at h)
    T₂.one_le_leaves_card
  obtain ⟨l₁, hl₁⟩ := Finset.card_eq_one.mp hcard₁; obtain ⟨l₂, hl₂⟩ := Finset.card_eq_one.mp hcard₂
  let L₁ : LabeledMergeTree (Fin k₁) 1 :=
    ⟨T₁, fun _ ↦ l₁, fun l hl ↦ ⟨0, (Finset.mem_singleton.mp (hl₁ ▸ hl)).symm⟩⟩
  let L₂ : LabeledMergeTree (Fin k₂) 1 :=
    ⟨T₂, fun _ ↦ l₂, fun l hl ↦ ⟨0, (Finset.mem_singleton.mp (hl₂ ▸ hl)).symm⟩⟩
  have hlab_le : L₁.labeledInterleavingDist L₂ ≤ T₁.interleavingDist T₂ := by
    obtain ⟨α, β, hI⟩ := T₁.exists_isInterleaving_of_interleavingDist T₂
    obtain ⟨l', hl', hle'⟩ := T₂.exists_leaf_le (α l₁)
    obtain ⟨l'', hl'', hle''⟩ := T₁.exists_leaf_le (β l₂)
    have hl'_eq : l' = l₂ := Finset.mem_singleton.mp (hl₂ ▸ hl')
    have hl''_eq : l'' = l₁ := Finset.mem_singleton.mp (hl₁ ▸ hl'')
    have h12 : T₂ l₂ ≤ T₁ l₁ + T₁.interleavingDist T₂ := by
      rw [← hI.map_toFun_fwd l₁, ← hl'_eq]; exact T₂.monotone_toFun hle'
    have h21 : T₁ l₁ ≤ T₂ l₂ + T₁.interleavingDist T₂ := by
      rw [← hI.map_toFun_bwd l₂, ← hl''_eq]; exact T₁.monotone_toFun hle''
    rw [L₁.labeledInterleavingDist_le_iff]; intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, L₁.copheneticMatrix_diag,
      L₂.copheneticMatrix_diag]
    change |T₁ l₁ - T₂ l₂| ≤ T₁.interleavingDist T₂
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨γ, _, hsub, hlen⟩ := L₁.exists_lip_path_toMT_subspace_of_labeled L₂
  let γSub : Path x y := ⟨⟨fun t ↦ ⟨γ t, hsub t⟩, γ.continuous.subtype_mk hsub⟩,
    Subtype.ext (γ.source.trans hx), Subtype.ext (γ.target.trans hy)⟩
  have hmap : γSub.map continuous_subtypeVal = γ.cast hx.symm hy.symm := by ext t; rfl
  calc Metric.intrinsicDist (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) x y
      ≤ Metric.pathLength (instMetricSpaceMT.toPseudoMetricSpace.induced Subtype.val) γSub :=
        Metric.intrinsicDist_le_pathLength _ γSub
    _ = Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace
          (γSub.map continuous_subtypeVal) :=
        (Metric.pathLength_map_induced instMetricSpaceMT.toPseudoMetricSpace
          continuous_subtypeVal γSub).symm
    _ = Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ := by
        rw [hmap, Metric.pathLength_cast]
    _ ≤ ENNReal.ofReal (L₁.labeledInterleavingDist L₂) := hlen
    _ ≤ ENNReal.ofReal (T₁.interleavingDist T₂) := ENNReal.ofReal_le_ofReal hlab_le
    _ = ENNReal.ofReal (Dist.dist x.val y.val) := by rw [← hx, ← hy, toMT_dist_eq]

end AlgebraicTopology
