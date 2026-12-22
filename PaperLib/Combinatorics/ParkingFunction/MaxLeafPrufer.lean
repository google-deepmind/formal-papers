module

public import PaperLib.Combinatorics.Graph.PruferCode
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Label-Permutation Invariance and Max-Leaf Prüfer Conjugation

This module develops vertex-permutation invariance of labeled tree spaces and the max-leaf
Prüfer encoding on `Fin (m + 2)` obtained by conjugating `SimpleGraph.pruferEquiv` by `Fin.revPerm`:

1. **Label-permutation symmetry (`SimpleGraph.permTreeEquiv`)**:
   any permutation `σ : Equiv.Perm V` acts on `{T : SimpleGraph V // T.IsTree}` via
   `SimpleGraph.map σ`, preserving `uniformOn Set.univ`. When `σ 0 = 0`, it commutes with the
   `0`-rooted child and parent relations (`SimpleGraph.isChild_permTreeEquiv_iff_of_apply_zero`,
   `SimpleGraph.treeParent_permTreeEquiv_of_apply_zero`).
2. **Max-leaf Prüfer conjugation (`SimpleGraph.maxLeafPruferEquiv`)**:
   conjugating `SimpleGraph.pruferEquiv` by `Fin.revPerm` repeatedly deletes the largest-label
   leaf (`SimpleGraph.maxLeafPruferLeafSeq`) and records its unique remaining neighbor
   (`SimpleGraph.maxLeafPruferCode`). Every deleted leaf is nonzero, every code entry equals the
   `0`-rooted parent of its deleted leaf (`SimpleGraph.maxLeafPruferCode_eq_treeParent`), the
   unique remaining nonzero vertex `SimpleGraph.maxLeafPruferLast` is a child of `0`
   (`SimpleGraph.treeParent_maxLeafPruferLast_eq_zero`), and `maxLeafPruferCode` pushes the
   uniform measure on trees forward to the uniform measure on `Fin m → Fin (m + 2)`
   (`SimpleGraph.map_maxLeafPruferCode_uniformOn`).

## Main declarations

* `SimpleGraph.permTreeEquiv`, `SimpleGraph.permTreeEquiv_def`,
  `SimpleGraph.permTreeEquiv_apply_coe`, `SimpleGraph.permTreeEquiv_symm_apply_coe`,
  `SimpleGraph.map_permTreeEquiv_uniformOn`,
  `SimpleGraph.isChild_permTreeEquiv_iff_of_apply_zero`,
  `SimpleGraph.treeParent_permTreeEquiv_of_apply_zero`.
* `SimpleGraph.maxLeafPruferLeafSeq`, `SimpleGraph.maxLeafPruferLeafSeq_def`,
  `SimpleGraph.maxLeafPruferLeafSeq_apply`, `SimpleGraph.maxLeafPruferLeafSeq_injective`,
  `SimpleGraph.maxLeafPruferLeafSeq_ne_zero`, `SimpleGraph.maxLeafPruferCode`,
  `SimpleGraph.maxLeafPruferCode_def`, `SimpleGraph.maxLeafPruferCode_apply`,
  `SimpleGraph.maxLeafPruferCode_eq_treeParent`, `SimpleGraph.maxLeafPruferLast`,
  `SimpleGraph.maxLeafPruferLast_ne_zero`, `SimpleGraph.maxLeafPruferLast_notMem_range`,
  `SimpleGraph.eq_maxLeafPruferLast_iff`, `SimpleGraph.treeParent_maxLeafPruferLast_eq_zero`,
  `SimpleGraph.ofMaxLeafPruferCode`, `SimpleGraph.ofMaxLeafPruferCode_def`,
  `SimpleGraph.isTree_ofMaxLeafPruferCode`, `SimpleGraph.maxLeafPruferEquiv`,
  `SimpleGraph.maxLeafPruferEquiv_def`, `SimpleGraph.maxLeafPruferEquiv_apply`,
  `SimpleGraph.maxLeafPruferEquiv_symm_apply_coe`, `SimpleGraph.map_maxLeafPruferCode_uniformOn`,
  `SimpleGraph.maxLeafPruferEquiv_witness_fin3`.

## References

* Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions*,
  arXiv:2108.08661 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Label-Permutation Invariance and Max-Leaf Prüfer Conjugation -/

section MaxLeafPrufer

/-- Equivalence on labeled trees `{T : SimpleGraph V // T.IsTree}` induced by relabeling vertices
via a permutation `σ : Equiv.Perm V`. -/
def permTreeEquiv {V : Type*} (σ : Equiv.Perm V) :
    {T : SimpleGraph V // T.IsTree} ≃ {T : SimpleGraph V // T.IsTree} where
  toFun T := ⟨T.val.map σ, (Iso.map σ T.val).isTree_iff.mp T.property⟩
  invFun T := ⟨T.val.map σ.symm, (Iso.map σ.symm T.val).isTree_iff.mp T.property⟩
  left_inv T := Subtype.ext (by simp)
  right_inv T := Subtype.ext (by simp)

/-- Definitional unfolding of `SimpleGraph.permTreeEquiv`. -/
theorem permTreeEquiv_def {V : Type*} (σ : Equiv.Perm V) :
    permTreeEquiv σ =
      { toFun := fun T ↦ ⟨T.val.map σ, (Iso.map σ T.val).isTree_iff.mp T.property⟩
        invFun := fun T ↦ ⟨T.val.map σ.symm, (Iso.map σ.symm T.val).isTree_iff.mp T.property⟩
        left_inv := fun T ↦ Subtype.ext (by simp)
        right_inv := fun T ↦ Subtype.ext (by simp) } := by rfl

@[simp, grind =] theorem permTreeEquiv_apply_coe {V : Type*} (σ : Equiv.Perm V)
    (T : {T : SimpleGraph V // T.IsTree}) : (permTreeEquiv σ T).val = T.val.map σ := by rfl

@[simp, grind =] theorem permTreeEquiv_symm_apply_coe {V : Type*} (σ : Equiv.Perm V)
    (T : {T : SimpleGraph V // T.IsTree}) : ((permTreeEquiv σ).symm T).val = T.val.map σ.symm := by
  rfl

/-- **Label-permutation invariance** of the uniform law on labeled trees `{T // T.IsTree}` under
any vertex permutation `σ : Equiv.Perm V`. -/
theorem map_permTreeEquiv_uniformOn {V : Type*} (σ : Equiv.Perm V) :
    let _ : MeasurableSpace {T : SimpleGraph V // T.IsTree} := ⊤
    (ProbabilityTheory.uniformOn (Set.univ : Set {T : SimpleGraph V // T.IsTree})).map
        (permTreeEquiv σ) =
      ProbabilityTheory.uniformOn (Set.univ : Set {T : SimpleGraph V // T.IsTree}) := by
  dsimp only
  let _ : MeasurableSpace {T : SimpleGraph V // T.IsTree} := ⊤
  exact (permTreeEquiv σ).map_uniformOn_univ

private lemma dist_map_perm {V : Type*} (σ : Equiv.Perm V) (T : SimpleGraph V) (u v : V) :
    (T.map σ).dist (σ u) (σ v) = T.dist u v := by
  simpa [SimpleGraph.dist] using congrArg ENat.toNat ((Iso.map σ T).edist_eq u v)

/-- Root-fixing permutation covariance of the child relation `IsTree.IsChild` when `σ 0 = 0`. -/
theorem isChild_permTreeEquiv_iff_of_apply_zero {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : σ 0 = 0) {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree) (u v : Fin (n + 1)) :
    (permTreeEquiv σ ⟨T, hT⟩).property.IsChild 0 (σ u) (σ v) ↔ hT.IsChild 0 u v := by
  rw [(permTreeEquiv σ ⟨T, hT⟩).property.isChild_iff_adj_and_dist_eq,
    hT.isChild_iff_adj_and_dist_eq, permTreeEquiv_apply_coe]
  have hadj : (T.map σ).Adj (σ u) (σ v) ↔ T.Adj u v := by
    simpa [Iso.map_apply] using (Iso.map σ T).map_rel_iff (a := u) (b := v)
  have hdu : (T.map σ).dist 0 (σ u) = T.dist 0 u := by
    nth_rw 1 [← hσ]; exact dist_map_perm σ T 0 u
  have hdv : (T.map σ).dist 0 (σ v) = T.dist 0 v := by
    nth_rw 1 [← hσ]; exact dist_map_perm σ T 0 v
  rw [hadj, hdu, hdv]

/-- Root-fixing permutation covariance of `IsTree.treeParent 0` when `σ 0 = 0`. -/
theorem treeParent_permTreeEquiv_of_apply_zero {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : σ 0 = 0) {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree) (v : Fin (n + 1)) :
    (permTreeEquiv σ ⟨T, hT⟩).property.treeParent 0 (σ v) = σ (hT.treeParent 0 v) := by
  by_cases hv : v = 0
  · subst hv; rw [hσ, (permTreeEquiv σ ⟨T, hT⟩).property.treeParent_root, hT.treeParent_root, hσ]
  · have hσv : σ v ≠ 0 := fun h0 ↦ hv (σ.injective (h0.trans hσ.symm))
    rw [(permTreeEquiv σ ⟨T, hT⟩).property.treeParent_eq_iff hσv,
      isChild_permTreeEquiv_iff_of_apply_zero hσ hT]
    exact hT.isChild_treeParent hv

private def revTree {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    {T' : SimpleGraph (Fin (m + 2)) // T'.IsTree} := permTreeEquiv Fin.revPerm ⟨T, hT⟩

/-- Max-leaf Prüfer deleted-leaf sequence, obtained by conjugating `SimpleGraph.pruferLeafSeq`
by `Fin.revPerm` on `Fin (m + 2)`. -/
noncomputable def maxLeafPruferLeafSeq {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    Fin m → Fin (m + 2) :=
  fun i ↦ Fin.rev (pruferLeafSeq (revTree T hT).val (revTree T hT).property i)

/-- Definitional unfolding of `SimpleGraph.maxLeafPruferLeafSeq`. -/
theorem maxLeafPruferLeafSeq_def {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    maxLeafPruferLeafSeq T hT =
      fun i ↦ Fin.rev (pruferLeafSeq (T.map Fin.revPerm)
        ((Iso.map Fin.revPerm T).isTree_iff.mp hT) i) := by rfl

/-- Coordinate evaluation of `SimpleGraph.maxLeafPruferLeafSeq`. -/
@[simp, grind =] theorem maxLeafPruferLeafSeq_apply {m : ℕ} (T : SimpleGraph (Fin (m + 2)))
    (hT : T.IsTree) (i : Fin m) :
    maxLeafPruferLeafSeq T hT i =
      Fin.rev (pruferLeafSeq (T.map Fin.revPerm)
        ((Iso.map Fin.revPerm T).isTree_iff.mp hT) i) := by rfl

/-- Max-leaf Prüfer code, obtained by conjugating `SimpleGraph.pruferCode` by `Fin.revPerm` on
`Fin (m + 2)`. -/
noncomputable def maxLeafPruferCode {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    Fin m → Fin (m + 2) :=
  fun i ↦ Fin.rev (pruferCode (revTree T hT).val (revTree T hT).property i)

/-- Definitional unfolding of `SimpleGraph.maxLeafPruferCode`. -/
theorem maxLeafPruferCode_def {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    maxLeafPruferCode T hT =
      fun i ↦ Fin.rev (pruferCode (T.map Fin.revPerm)
        ((Iso.map Fin.revPerm T).isTree_iff.mp hT) i) := by rfl

/-- Coordinate evaluation of `SimpleGraph.maxLeafPruferCode`. -/
@[simp, grind =] theorem maxLeafPruferCode_apply {m : ℕ} (T : SimpleGraph (Fin (m + 2)))
    (hT : T.IsTree) (i : Fin m) :
    maxLeafPruferCode T hT i =
      Fin.rev (pruferCode (T.map Fin.revPerm)
        ((Iso.map Fin.revPerm T).isTree_iff.mp hT) i) := by rfl

/-- The max-leaf Prüfer deleted-leaf sequence `SimpleGraph.maxLeafPruferLeafSeq` is injective. -/
theorem maxLeafPruferLeafSeq_injective {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    Function.Injective (maxLeafPruferLeafSeq T hT) :=
  Fin.rev_injective.comp (pruferLeafSeq_injective (revTree T hT).val (revTree T hT).property)

/-- Every vertex deleted by `SimpleGraph.maxLeafPruferLeafSeq` is nonzero (the root `0` is never
deleted). -/
theorem maxLeafPruferLeafSeq_ne_zero {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree)
    (i : Fin m) : maxLeafPruferLeafSeq T hT i ≠ 0 := by
  rw [← Fin.rev_last (m + 1)]
  exact Fin.rev_injective.ne (pruferLeafSeq_ne_last (revTree T hT).val (revTree T hT).property i)

private lemma maxLeafPrufer_adj_code {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree)
    (i : Fin m) : T.Adj (maxLeafPruferLeafSeq T hT i) (maxLeafPruferCode T hT i) := by
  have hadj := pruferLeafSeq_adj_pruferCode (revTree T hT).val (revTree T hT).property i
  have h1 : (Iso.map Fin.revPerm T) (maxLeafPruferLeafSeq T hT i) =
      pruferLeafSeq (revTree T hT).val (revTree T hT).property i := Fin.rev_rev _
  have h2 : (Iso.map Fin.revPerm T) (maxLeafPruferCode T hT i) =
      pruferCode (revTree T hT).val (revTree T hT).property i := Fin.rev_rev _
  rw [← h1, ← h2] at hadj; exact (Iso.map Fin.revPerm T).map_rel_iff.mp hadj

private lemma maxLeafPrufer_unique_neighbor {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree)
    (i : Fin m) (w : Fin (m + 2))
    (hw : ∀ j : Fin m, j < i → maxLeafPruferLeafSeq T hT j ≠ w)
    (hadj : T.Adj (maxLeafPruferLeafSeq T hT i) w) : w = maxLeafPruferCode T hT i := by
  have hrev_w : ∀ j : Fin m, j < i →
      pruferLeafSeq (revTree T hT).val (revTree T hT).property j ≠ Fin.rev w := fun j hj h ↦
    hw j hj (by simpa [maxLeafPruferLeafSeq] using congrArg Fin.rev h)
  have h1 : (Iso.map Fin.revPerm T) (maxLeafPruferLeafSeq T hT i) =
      pruferLeafSeq (revTree T hT).val (revTree T hT).property i := Fin.rev_rev _
  have h2 : (Iso.map Fin.revPerm T) w = Fin.rev w := rfl
  have hadj' : (revTree T hT).val.Adj
      (pruferLeafSeq (revTree T hT).val (revTree T hT).property i) (Fin.rev w) := by
    rw [← h1, ← h2]; exact (Iso.map Fin.revPerm T).map_rel_iff.mpr hadj
  have heq :=
    (pruferCode_def (revTree T hT).val (revTree T hT).property i (Fin.rev w)).mp ⟨hrev_w, hadj'⟩
  simpa [maxLeafPruferCode, Fin.rev_rev] using congrArg Fin.rev heq

private lemma uniquePath_avoids_maxLeafPruferLeafSeq {m : ℕ} (T : SimpleGraph (Fin (m + 2)))
    (hT : T.IsTree) :
    ∀ k : ℕ, k ≤ m → ∀ v : Fin (m + 2),
      (∀ j : Fin m, j.val < k → maxLeafPruferLeafSeq T hT j ≠ v) →
      ∀ u ∈ (hT.uniquePath 0 v).support, ∀ j : Fin m, j.val < k →
        maxLeafPruferLeafSeq T hT j ≠ u := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ k ih =>
    intro hk v hv u hu j hj
    have hle_k : k ≤ m := Nat.le_of_succ_le hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hjk
    · exact ih hle_k v (fun j' hj' ↦ hv j' (Nat.lt_succ_of_lt hj')) u hu j hj_lt
    · intro heq
      have hℓ_mem : maxLeafPruferLeafSeq T hT j ∈ (hT.uniquePath 0 v).support := heq.symm ▸ hu
      have hℓ_ne_v : v ≠ maxLeafPruferLeafSeq T hT j := (hv j (hjk ▸ Nat.lt_succ_self k)).symm
      obtain ⟨c, ⟨hc_child, hv_sec⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := 0) (u := maxLeafPruferLeafSeq T hT j)
          (v := v)).mp ⟨hℓ_mem, hℓ_ne_v⟩
      have hih_v := ih hle_k v (fun r hr ↦ hv r (Nat.lt_succ_of_lt hr))
      have hc_eq := maxLeafPrufer_unique_neighbor T hT j c
        (fun j' hj' ↦ hih_v c hv_sec j' (hjk ▸ hj')) hc_child.adj
      have hp_child := hT.isChild_treeParent (maxLeafPruferLeafSeq_ne_zero T hT j)
      have hp_eq := maxLeafPrufer_unique_neighbor T hT j
        (hT.treeParent 0 (maxLeafPruferLeafSeq T hT j))
        (fun j' hj' ↦ hih_v _ (hT.isAncestor_trans hp_child.isAncestor hℓ_mem) j' (hjk ▸ hj'))
        hp_child.adj.symm
      have hdp := hp_child.vertexLength_eq
      have hdc := hc_child.vertexLength_eq
      rw [hp_eq.trans hc_eq.symm] at hdp; omega

/-- **Parent-label formula for max-leaf Prüfer codes**: every entry `maxLeafPruferCode T hT i`
equals the `0`-rooted parent of the deleted leaf `maxLeafPruferLeafSeq T hT i`. -/
theorem maxLeafPruferCode_eq_treeParent {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree)
    (i : Fin m) : maxLeafPruferCode T hT i = hT.treeParent 0 (maxLeafPruferLeafSeq T hT i) := by
  rcases (hT.adj_iff_isChild_or_isChild (o := 0)).mp (maxLeafPrufer_adj_code T hT i) with
    hc_lp | hc_pl
  · exfalso
    have hci_avoids : ∀ j : Fin m, j < i →
        maxLeafPruferLeafSeq T hT j ≠ maxLeafPruferCode T hT i := fun j hj h ↦
      pruferCode_ne_pruferLeafSeq_of_le (revTree T hT).val (revTree T hT).property hj.le
        (by simpa [maxLeafPruferCode, maxLeafPruferLeafSeq] using congrArg Fin.rev h.symm)
    have hp_child := hT.isChild_treeParent (maxLeafPruferLeafSeq_ne_zero T hT i)
    have hp_supp : hT.treeParent 0 (maxLeafPruferLeafSeq T hT i) ∈
        (hT.uniquePath 0 (maxLeafPruferCode T hT i)).support :=
      hT.isAncestor_trans hp_child.isAncestor hc_lp.isAncestor
    have hp_eq := maxLeafPrufer_unique_neighbor T hT i
      (hT.treeParent 0 (maxLeafPruferLeafSeq T hT i))
      (fun j hj ↦ uniquePath_avoids_maxLeafPruferLeafSeq T hT i.val i.isLt.le
        (maxLeafPruferCode T hT i) hci_avoids _ hp_supp j hj)
      hp_child.adj.symm
    have hdp := hp_child.vertexLength_eq; have hdc := hc_lp.vertexLength_eq
    rw [hp_eq] at hdp; omega
  · exact (hT.isAncestor_treeParent_of_isChild hc_pl).symm

private lemma card_nonZeroUnpeeled {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    (Finset.univ.filter fun v : Fin (m + 2) ↦
      v ≠ 0 ∧ v ∉ Set.range (maxLeafPruferLeafSeq T hT)).card = 1 := by
  classical
  let img := Finset.univ.image (maxLeafPruferLeafSeq T hT)
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ (maxLeafPruferLeafSeq_injective T hT), Finset.card_univ,
      Fintype.card_fin]
  have h0_not : (0 : Fin (m + 2)) ∉ img := by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact maxLeafPruferLeafSeq_ne_zero T hT
  have heq : (Finset.univ.filter fun v : Fin (m + 2) ↦
      v ≠ 0 ∧ v ∉ Set.range (maxLeafPruferLeafSeq T hT)) = Finset.univ \ insert 0 img := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, img, Finset.mem_image, Set.mem_range, not_or, not_exists]
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem h0_not, himg_card]; omega

/-- The unique nonzero vertex of `Fin (m + 2)` omitted from
`Set.range (maxLeafPruferLeafSeq T hT)`. -/
noncomputable def maxLeafPruferLast {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    Fin (m + 2) := by
  classical
  exact (Finset.univ.filter fun v : Fin (m + 2) ↦
    v ≠ 0 ∧ v ∉ Set.range (maxLeafPruferLeafSeq T hT)).min'
    (Finset.card_pos.mp (by rw [card_nonZeroUnpeeled T hT]; exact Nat.one_pos))

/-- `SimpleGraph.maxLeafPruferLast T hT` is nonzero. -/
theorem maxLeafPruferLast_ne_zero {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    maxLeafPruferLast T hT ≠ 0 := by
  classical
  have hmem : maxLeafPruferLast T hT ∈ Finset.univ.filter (fun v : Fin (m + 2) ↦
      v ≠ 0 ∧ v ∉ Set.range (maxLeafPruferLeafSeq T hT)) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2.1

/-- `SimpleGraph.maxLeafPruferLast T hT` does not lie in `Set.range (maxLeafPruferLeafSeq T hT)`. -/
theorem maxLeafPruferLast_notMem_range {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree) :
    maxLeafPruferLast T hT ∉ Set.range (maxLeafPruferLeafSeq T hT) := by
  classical
  have hmem : maxLeafPruferLast T hT ∈ Finset.univ.filter (fun v : Fin (m + 2) ↦
      v ≠ 0 ∧ v ∉ Set.range (maxLeafPruferLeafSeq T hT)) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2.2

/-- Uniqueness characterization of `SimpleGraph.maxLeafPruferLast`. -/
theorem eq_maxLeafPruferLast_iff {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (hT : T.IsTree)
    (v : Fin (m + 2)) :
    v = maxLeafPruferLast T hT ↔ v ≠ 0 ∧ v ∉ Set.range (maxLeafPruferLeafSeq T hT) := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (card_nonZeroUnpeeled T hT)
  have hmin : maxLeafPruferLast T hT = u := Finset.mem_singleton.mp (hu ▸ Finset.min'_mem _ _)
  have hv_mem : v ∈ Finset.univ.filter (fun w : Fin (m + 2) ↦
      w ≠ 0 ∧ w ∉ Set.range (maxLeafPruferLeafSeq T hT)) ↔ v = u := by
    rw [hu, Finset.mem_singleton]
  simpa [hmin] using hv_mem.symm

/-- The unique remaining nonzero vertex `SimpleGraph.maxLeafPruferLast T hT` is always a child
of the root `0`. -/
theorem treeParent_maxLeafPruferLast_eq_zero {m : ℕ} (T : SimpleGraph (Fin (m + 2)))
    (hT : T.IsTree) : hT.treeParent 0 (maxLeafPruferLast T hT) = 0 := by
  let w := maxLeafPruferLast T hT
  have hw0 : w ≠ 0 := maxLeafPruferLast_ne_zero T hT
  have hw_not :
      Fin.rev w ∉ Set.range (pruferLeafSeq (revTree T hT).val (revTree T hT).property) := by
    rintro ⟨i, hi⟩
    exact maxLeafPruferLast_notMem_range T hT
      ⟨i, by simpa [maxLeafPruferLeafSeq] using congrArg Fin.rev hi⟩
  have hlast_not :
      Fin.last (m + 1) ∉ Set.range (pruferLeafSeq (revTree T hT).val (revTree T hT).property) := by
    rintro ⟨i, hi⟩; exact pruferLeafSeq_ne_last (revTree T hT).val (revTree T hT).property i hi
  have hne_last : Fin.rev w ≠ Fin.last (m + 1) := by
    rw [← Fin.rev_zero]; exact Fin.rev_injective.ne hw0
  have hadj_rev : (revTree T hT).val.Adj (Fin.rev w) (Fin.last (m + 1)) := by
    rw [← mem_edgeSet, (pruferLastEdge_def (revTree T hT).val (revTree T hT).property _ _).mpr
      ⟨hne_last, hw_not, hlast_not⟩]
    exact pruferLastEdge_mem_edgeSet (revTree T hT).val (revTree T hT).property
  have hadj : T.Adj 0 w := by
    change (T.map Fin.revPerm).Adj (Fin.revPerm w) (Fin.revPerm 0) at hadj_rev
    exact ((Iso.map Fin.revPerm T).map_rel_iff.mp hadj_rev).symm
  refine (hT.treeParent_eq_iff hw0).mpr ?_
  rw [hT.isChild_iff_adj_and_dist_eq]
  exact ⟨hadj, by rw [T.dist_eq_one_iff_adj.mpr hadj, T.dist_self]⟩

/-- Inverse decoding map for max-leaf Prüfer codes, conjugating `SimpleGraph.ofPruferCode` by
`Fin.revPerm`. -/
noncomputable def ofMaxLeafPruferCode {m : ℕ} (f : Fin m → Fin (m + 2)) :
    SimpleGraph (Fin (m + 2)) :=
  (ofPruferCode (Fin.rev ∘ f)).map Fin.revPerm

/-- Definitional unfolding of `SimpleGraph.ofMaxLeafPruferCode`. -/
theorem ofMaxLeafPruferCode_def {m : ℕ} (f : Fin m → Fin (m + 2)) :
    ofMaxLeafPruferCode f = (ofPruferCode (Fin.rev ∘ f)).map Fin.revPerm := by rfl

/-- Every decoded max-leaf Prüfer graph is a tree. -/
theorem isTree_ofMaxLeafPruferCode {m : ℕ} (f : Fin m → Fin (m + 2)) :
    (ofMaxLeafPruferCode f).IsTree :=
  (Iso.map Fin.revPerm (ofPruferCode (Fin.rev ∘ f))).isTree_iff.mp
    (isTree_ofPruferCode (Fin.rev ∘ f))

/-- **Max-leaf Prüfer bijection** conjugating `SimpleGraph.pruferEquiv` by `Fin.revPerm` on
`Fin (m + 2)`. -/
noncomputable def maxLeafPruferEquiv (m : ℕ) :
    {T : SimpleGraph (Fin (m + 2)) // T.IsTree} ≃ (Fin m → Fin (m + 2)) :=
  (permTreeEquiv Fin.revPerm).trans
    ((pruferEquiv m).trans (Equiv.arrowCongr (Equiv.refl (Fin m)) Fin.revPerm))

/-- Definitional unfolding of `SimpleGraph.maxLeafPruferEquiv`. -/
theorem maxLeafPruferEquiv_def (m : ℕ) :
    maxLeafPruferEquiv m =
      (permTreeEquiv Fin.revPerm).trans
        ((pruferEquiv m).trans (Equiv.arrowCongr (Equiv.refl (Fin m)) Fin.revPerm)) := by rfl

/-- Forward evaluation of `SimpleGraph.maxLeafPruferEquiv`. -/
@[simp, grind =] theorem maxLeafPruferEquiv_apply {m : ℕ}
    (T : {T : SimpleGraph (Fin (m + 2)) // T.IsTree}) :
    maxLeafPruferEquiv m T = maxLeafPruferCode T.val T.property := by
  simp [maxLeafPruferEquiv_def, pruferEquiv_apply]; rfl

/-- Inverse evaluation of `SimpleGraph.maxLeafPruferEquiv` on the underlying graph. -/
@[simp, grind =] theorem maxLeafPruferEquiv_symm_apply_coe {m : ℕ} (f : Fin m → Fin (m + 2)) :
    ((maxLeafPruferEquiv m).symm f).val = ofMaxLeafPruferCode f := by
  simp [maxLeafPruferEquiv_def, pruferEquiv_symm_apply]; rfl

/-- **Uniformity preservation** under max-leaf Prüfer encoding: the pushforward of `uniformOn univ`
on labeled trees `{T : SimpleGraph (Fin (m + 2)) // T.IsTree}` along `maxLeafPruferCode` is the
uniform measure on `Fin m → Fin (m + 2)`. -/
theorem map_maxLeafPruferCode_uniformOn (m : ℕ) :
    let _ : MeasurableSpace {T : SimpleGraph (Fin (m + 2)) // T.IsTree} := ⊤
    (ProbabilityTheory.uniformOn
        (Set.univ : Set {T : SimpleGraph (Fin (m + 2)) // T.IsTree})).map
        (fun T ↦ maxLeafPruferCode T.val T.property) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin m → Fin (m + 2))) := by
  dsimp only
  let _ : MeasurableSpace {T : SimpleGraph (Fin (m + 2)) // T.IsTree} := ⊤
  rw [show (fun T : {T : SimpleGraph (Fin (m + 2)) // T.IsTree} ↦
      maxLeafPruferCode T.val T.property) =
      maxLeafPruferEquiv m from funext fun T ↦ (maxLeafPruferEquiv_apply T).symm]
  exact (maxLeafPruferEquiv m).map_uniformOn_univ

/-- Nontrivial positive and negative witness on `Fin 3` (`m = 1`) for
`SimpleGraph.maxLeafPruferEquiv`: `pathGraph 3` (`0 — 1 — 2`) has max-leaf Prüfer leaf `2`, code
`1`, remaining nonzero vertex `1` (which is a child of `0`), and
`(maxLeafPruferEquiv 1).symm (fun _ ↦ 1)` recovers `pathGraph 3`, while `cycleGraph 3` is not a
tree. -/
theorem maxLeafPruferEquiv_witness_fin3 :
    maxLeafPruferLeafSeq (pathGraph 3) (isTree_pathGraph_add_one 2) = (fun _ ↦ 2) ∧
      maxLeafPruferCode (pathGraph 3) (isTree_pathGraph_add_one 2) = (fun _ ↦ 1) ∧
      maxLeafPruferLast (pathGraph 3) (isTree_pathGraph_add_one 2) = 1 ∧
      (isTree_pathGraph_add_one 2).treeParent 0 1 = 0 ∧
      ((maxLeafPruferEquiv 1).symm (fun _ ↦ 1)).val = pathGraph 3 ∧
      ¬ (cycleGraph 3).IsTree := by
  have hrev_path : (pathGraph 3).map Fin.revPerm = pathGraph 3 := by
    ext u v
    have h := (Iso.map Fin.revPerm (pathGraph 3)).map_rel_iff (a := Fin.rev u) (b := Fin.rev v)
    simp only [Iso.map_apply, Fin.revPerm_apply, Fin.rev_rev] at h
    rw [h]; fin_cases u <;> fin_cases v <;> decide
  have hleaf : maxLeafPruferLeafSeq (pathGraph 3) (isTree_pathGraph_add_one 2) = (fun _ ↦ 2) := by
    ext i; rw [maxLeafPruferLeafSeq_apply]
    have htree : (⟨(pathGraph 3).map Fin.revPerm,
        (Iso.map Fin.revPerm (pathGraph 3)).isTree_iff.mp (isTree_pathGraph_add_one 2)⟩ :
        {T : SimpleGraph (Fin 3) // T.IsTree}) =
        ⟨pathGraph 3, isTree_pathGraph_add_one 2⟩ := Subtype.ext hrev_path
    have hpl := congrArg
      (fun p : {T : SimpleGraph (Fin 3) // T.IsTree} ↦ pruferLeafSeq p.val p.property i) htree
    rw [hpl, show i = 0 from Subsingleton.elim i 0, pruferLeafSeq_pathGraph_three]; rfl
  have hcode : maxLeafPruferCode (pathGraph 3) (isTree_pathGraph_add_one 2) = (fun _ ↦ 1) := by
    ext i; rw [maxLeafPruferCode_apply]
    have htree : (⟨(pathGraph 3).map Fin.revPerm,
        (Iso.map Fin.revPerm (pathGraph 3)).isTree_iff.mp (isTree_pathGraph_add_one 2)⟩ :
        {T : SimpleGraph (Fin 3) // T.IsTree}) =
        ⟨pathGraph 3, isTree_pathGraph_add_one 2⟩ := Subtype.ext hrev_path
    have hpc := congrArg
      (fun p : {T : SimpleGraph (Fin 3) // T.IsTree} ↦ pruferCode p.val p.property i) htree
    rw [hpc, pruferCode_pathGraph_three]; rfl
  have hlast : maxLeafPruferLast (pathGraph 3) (isTree_pathGraph_add_one 2) = 1 := by
    symm; rw [eq_maxLeafPruferLast_iff]; refine ⟨by decide, ?_⟩
    rintro ⟨i, hi⟩; rw [hleaf] at hi; fin_cases i; revert hi; decide
  have hpar1 : (isTree_pathGraph_add_one 2).treeParent 0 1 = 0 := by
    have h := treeParent_maxLeafPruferLast_eq_zero (pathGraph 3) (isTree_pathGraph_add_one 2)
    rwa [hlast] at h
  have hsymm : ((maxLeafPruferEquiv 1).symm (fun _ ↦ 1)).val = pathGraph 3 := by
    have h1 : (⟨pathGraph 3, isTree_pathGraph_add_one 2⟩ :
        {T : SimpleGraph (Fin 3) // T.IsTree}) = (maxLeafPruferEquiv 1).symm (fun _ ↦ 1) :=
      (Equiv.eq_symm_apply (maxLeafPruferEquiv 1)).mpr (by rw [maxLeafPruferEquiv_apply, hcode])
    exact congrArg Subtype.val h1.symm
  exact ⟨hleaf, hcode, hlast, hpar1, hsymm, not_isTree_cycleGraph_three⟩

end MaxLeafPrufer

end SimpleGraph
