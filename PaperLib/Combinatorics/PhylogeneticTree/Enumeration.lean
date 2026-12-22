module

public import PaperLib.Combinatorics.PhylogeneticTree.StanleyCoding

/-!
# Stanley's Bijection and Double-Factorial Enumeration of Phylogenetic Trees

This module completes the proof of Stanley's bijection between canonical nonplanar rooted binary
phylogenetic trees `PhylogeneticTree n` on `n + 1` leaves `{1, ..., n + 1}` and pair partitions
`Finpartition.IccPairing n` of `{1, ..., 2 * n}`, yielding the closed-form enumeration
`Fintype.card (PhylogeneticTree n) = (2 * n - 1)‼`.

## Main declarations

- `BinaryTreeShape.stanleyRun_inj`: injectivity of `BinaryTreeShape.stanleyRun m k` on canonical
  duplicate-free binary tree shapes sharing the same leaf-label set below `m`.
- `BinaryTreeShape.exists_stanleyRun_eq`: surjectivity of `BinaryTreeShape.stanleyRun m k` onto
  valid pair partitions of `S ∪ [m, m + k - 1)`.
- `PhylogeneticTree.stanleyToPairing_injective`, `PhylogeneticTree.stanleyToPairing_surjective`,
  `PhylogeneticTree.stanleyToPairing_bijective`: bijectivity of `PhylogeneticTree.stanleyToPairing`.
- `PhylogeneticTree.stanleyEquiv`, `PhylogeneticTree.stanleyEquiv_apply`,
  `PhylogeneticTree.stanleyEquiv_symm_apply_stanleyToPairing`,
  `PhylogeneticTree.stanleyToPairing_stanleyEquiv_symm`: the canonical equivalence
  `PhylogeneticTree n ≃ Finpartition.IccPairing n` and its simp/evaluation API.
- `PhylogeneticTree.card_eq_doubleFactorial`, `PhylogeneticTree.card_succ`,
  `PhylogeneticTree.card_two`, `PhylogeneticTree.card_three`: exact double-factorial enumeration
  `(2 * n - 1)‼`, recurrence `(2 * n + 1) * card (PhylogeneticTree n)`, and concrete evaluations.

## References

* Mathias Weller, Norbert Zeh, *When Many Trees Go to War: On Sets of Phylogenetic Trees With
  Almost No Common Structure*, arXiv:2508.21749 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace BinaryTreeShape

private lemma card_toFinset_eq_numBranches_add_one {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    t.leafLabels.toFinset.card = t.numBranches + 1 := by
  rw [List.toFinset_card_of_nodup hd, length_leafLabels_eq_numBranches_add_one]

private lemma card_pair_iff_exists_lt {a b : ℕ} (hab : a ≠ b) :
    ∃ x y : ℕ, x < y ∧ ({a, b} : Finset ℕ) = {x, y} := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, Finset.pair_comm a b⟩

private lemma exists_lt_of_card_eq_two {B : Finset ℕ} (hB : B.card = 2) :
    ∃ a b : ℕ, a < b ∧ B = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
  exact card_pair_iff_exists_lt hxy

private lemma min_pair_of_lt {a b : ℕ} (hab : a < b) :
    ({a, b} : Finset ℕ).min = (a : WithTop ℕ) := by
  simp [Finset.min_insert, hab.le]

private lemma substLeaves_leafLabels_perm_of_forall_eq_leaf {t : BinaryTreeShape ℕ}
    {env : ℕ → BinaryTreeShape ℕ} (henv : ∀ x ∈ t.leafLabels, env x = .leaf x) :
    (t.substLeaves env).leafLabels.Perm t.leafLabels := by
  induction t with
  | leaf a => rw [substLeaves_leaf, henv a (by simp)]
  | branch l r ihl ihr =>
    have hperm := leafLabels_symmBranch_perm (l.substLeaves env) (r.substLeaves env)
    refine hperm.trans (List.Perm.append (ihl fun x hx ↦ henv x (by simp [hx]))
      (ihr fun x hx ↦ henv x (by simp [hx])))

private lemma substLeaves_leafLabels_perm_of_update_cherry {m a b : ℕ} {t : BinaryTreeShape ℕ}
    (hd : t.leafLabels.Nodup) (hm : m ∈ t.leafLabels) :
    (t.substLeaves
      (Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b)))).leafLabels.Perm
      (a :: b :: t.leafLabels.erase m) := by
  classical
  let env : ℕ → BinaryTreeShape ℕ :=
    Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b))
  induction t with
  | leaf x =>
    simp only [leafLabels_leaf, List.mem_singleton] at hm
    subst hm
    simp
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rw [leafLabels_branch, List.mem_append] at hm
    rcases hm with hml | hmr
    · have hmr_not : m ∉ r.leafLabels := fun h ↦ hdisj m hml m h rfl
      have hr_perm : (r.substLeaves env).leafLabels.Perm r.leafLabels :=
        substLeaves_leafLabels_perm_of_forall_eq_leaf fun x hx ↦
          Function.update_of_ne (fun (h : x = m) ↦ hmr_not (h ▸ hx)) _ _
      have hsymm := leafLabels_symmBranch_perm (l.substLeaves env) (r.substLeaves env)
      have happ := (ihl hdl hml).append hr_perm
      rw [leafLabels_branch, List.erase_append_left _ hml]
      exact hsymm.trans happ
    · have hml_not : m ∉ l.leafLabels := fun h ↦ hdisj m h m hmr rfl
      have hl_perm : (l.substLeaves env).leafLabels.Perm l.leafLabels :=
        substLeaves_leafLabels_perm_of_forall_eq_leaf fun x hx ↦
          Function.update_of_ne (fun (h : x = m) ↦ hml_not (h ▸ hx)) _ _
      have hsymm := leafLabels_symmBranch_perm (l.substLeaves env) (r.substLeaves env)
      have happ := hl_perm.append (ihr hdr hmr)
      have hmid : (l.leafLabels ++ (a :: b :: r.leafLabels.erase m)).Perm
          (a :: b :: (l.leafLabels ++ r.leafLabels.erase m)) := by
        simpa [List.cons_append] using
          (List.perm_append_comm (l₁ := l.leafLabels) (l₂ := a :: b :: r.leafLabels.erase m)).trans
            (List.Perm.cons a (List.Perm.cons b List.perm_append_comm))
      rw [leafLabels_branch, List.erase_append_right _ hml_not]
      exact hsymm.trans (happ.trans hmid)

private lemma isCanonical_substLeaves_update_cherry {m a b : ℕ} (hab : a < b)
    {t : BinaryTreeShape ℕ} (hc : t.IsCanonical) (hd : t.leafLabels.Nodup)
    (ha_not : a ∉ t.leafLabels) (hb_not : b ∉ t.leafLabels) :
    (t.substLeaves
      (Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b)))).IsCanonical := by
  classical
  let env : ℕ → BinaryTreeShape ℕ :=
    Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b))
  induction t with
  | leaf x =>
    dsimp only [substLeaves_leaf, env]
    by_cases hxm : x = m
    · subst hxm
      simp [hab]
    · simp [Function.update_of_ne hxm]
  | branch l r ihl ihr =>
    rcases (isCanonical_branch_iff l r).mp hc with ⟨_, hcl, hcr⟩
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rw [leafLabels_branch, List.mem_append, not_or] at ha_not hb_not
    refine isCanonical_symmBranch ?_ (ihl hcl hdl ha_not.1 hb_not.1)
      (ihr hcr hdr ha_not.2 hb_not.2)
    refine minLabel_substLeaves_ne_of_disjoint fun x hx y hy ↦ ?_
    have hxy : x ≠ y := hdisj x hx y hy
    by_cases hxm : x = m <;> by_cases hym : y = m
    · exact absurd (hxm.trans hym.symm) hxy
    · subst hxm
      rw [Function.update_self, Function.update_of_ne hym, minLabel_branch, minLabel_leaf,
        minLabel_leaf, minLabel_leaf]
      rcases min_choice a b with hmin | hmin <;> rw [hmin]
      · exact fun heq ↦ ha_not.2 (heq ▸ hy)
      · exact fun heq ↦ hb_not.2 (heq ▸ hy)
    · subst hym
      rw [Function.update_self, Function.update_of_ne hxm, minLabel_branch, minLabel_leaf,
        minLabel_leaf, minLabel_leaf]
      rcases min_choice a b with hmin | hmin <;> rw [hmin]
      · exact fun heq ↦ ha_not.1 (heq.symm ▸ hx)
      · exact fun heq ↦ hb_not.1 (heq.symm ▸ hx)
    · simp [Function.update_of_ne hxm, Function.update_of_ne hym, hxy]

/-- Injectivity of `stanleyRun m k` on canonical duplicate-free binary tree shapes sharing the same
leaf-label finset with all labels `< m`. -/
theorem stanleyRun_inj :
    ∀ k m : ℕ, ∀ {t₁ t₂ : BinaryTreeShape ℕ},
      t₁.IsCanonical → t₂.IsCanonical →
      t₁.leafLabels.Nodup → t₂.leafLabels.Nodup →
      t₁.numBranches = k → t₂.numBranches = k →
      t₁.leafLabels.toFinset = t₂.leafLabels.toFinset →
      (∀ x ∈ t₁.leafLabels, x < m) →
      (stanleyRun m k t₁).1 = (stanleyRun m k t₂).1 →
      t₁ = t₂ := by
  intro k
  induction k with
  | zero =>
    intro m t₁ t₂ _ _ _ _ hbr₁ hbr₂ hfin _ _
    obtain ⟨a₁, rfl⟩ := (numBranches_eq_zero_iff t₁).mp hbr₁
    obtain ⟨a₂, rfl⟩ := (numBranches_eq_zero_iff t₂).mp hbr₂
    simp only [leafLabels_leaf, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hfin
    have hmem : a₁ ∈ ({a₂} : Finset ℕ) := hfin ▸ Finset.mem_singleton_self a₁
    rw [Finset.mem_singleton] at hmem
    rw [hmem]
  | succ k ih =>
    intro m t₁ t₂ hc₁ hc₂ hd₁ hd₂ hbr₁ hbr₂ hfin hm hrun
    have hm₂ : ∀ x ∈ t₂.leafLabels, x < m := fun x hx ↦ by
      have hx' : x ∈ t₁.leafLabels :=
        List.mem_toFinset.mp (hfin.symm ▸ List.mem_toFinset.mpr hx)
      exact hm x hx'
    have ht₁_pos : 0 < t₁.numBranches := by omega
    have ht₂_pos : 0 < t₂.numBranches := by omega
    have hB₁_mem : (stanleyStep m t₁).1 ∈ (stanleyRun m (k + 1) t₁).1 := by
      rw [stanleyRun_succ]; exact Finset.mem_insert_self _ _
    have hB₂_mem : (stanleyStep m t₂).1 ∈ (stanleyRun m (k + 1) t₂).1 := by
      rw [stanleyRun_succ]; exact Finset.mem_insert_self _ _
    have hB₁_lt : ∀ x ∈ (stanleyStep m t₁).1, x < m := fun x hx ↦
      hm x (List.mem_toFinset.mp (fst_stanleyStep_subset m t₁ hx))
    have hB₂_lt : ∀ x ∈ (stanleyStep m t₂).1, x < m := fun x hx ↦
      hm₂ x (List.mem_toFinset.mp (fst_stanleyStep_subset m t₂ hx))
    have hB_eq : (stanleyStep m t₁).1 = (stanleyStep m t₂).1 := by
      by_contra hne
      have h12 : (stanleyStep m t₁).1.min < (stanleyStep m t₂).1.min :=
        min_fst_stanleyStep_lt_of_mem_fst_stanleyRun hbr₁ hd₁ (hrun ▸ hB₂_mem) hB₂_lt
          (Ne.symm hne)
      have h21 : (stanleyStep m t₂).1.min < (stanleyStep m t₁).1.min :=
        min_fst_stanleyStep_lt_of_mem_fst_stanleyRun hbr₂ hd₂ (hrun.symm ▸ hB₁_mem) hB₁_lt hne
      exact (lt_asymm h12 h21).elim
    have hnot₁ : (stanleyStep m t₁).1 ∉ (stanleyRun (m + 1) k (stanleyStep m t₁).2).1 :=
      notMem_fst_stanleyRun_of_stanleyStep hbr₁ hd₁ hm
    have hnot₂ : (stanleyStep m t₂).1 ∉ (stanleyRun (m + 1) k (stanleyStep m t₂).2).1 :=
      notMem_fst_stanleyRun_of_stanleyStep hbr₂ hd₂ hm₂
    have hrun' : (stanleyRun (m + 1) k (stanleyStep m t₁).2).1 =
        (stanleyRun (m + 1) k (stanleyStep m t₂).2).1 := by
      have h1 : (stanleyRun m (k + 1) t₁).1.erase (stanleyStep m t₁).1 =
          (stanleyRun (m + 1) k (stanleyStep m t₁).2).1 := by
        rw [stanleyRun_succ, Finset.erase_insert hnot₁]
      have h2 : (stanleyRun m (k + 1) t₂).1.erase (stanleyStep m t₂).1 =
          (stanleyRun (m + 1) k (stanleyStep m t₂).2).1 := by
        rw [stanleyRun_succ, Finset.erase_insert hnot₂]
      rw [← h1, ← h2, hrun, hB_eq]
    have hm₁_not : m ∉ t₁.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
    have hm₂_not : m ∉ t₂.leafLabels := fun h ↦ Nat.lt_irrefl m (hm₂ m h)
    have hsnd_eq : (stanleyStep m t₁).2 = (stanleyStep m t₂).2 :=
      ih (m + 1)
        (isCanonical_snd_stanleyStep ht₁_pos hc₁ hd₁ hm₁_not)
        (isCanonical_snd_stanleyStep ht₂_pos hc₂ hd₂ hm₂_not)
        (nodup_leafLabels_snd_stanleyStep ht₁_pos hd₁ hm₁_not)
        (nodup_leafLabels_snd_stanleyStep ht₂_pos hd₂ hm₂_not)
        (by rw [numBranches_snd_stanleyStep m ht₁_pos, hbr₁]; omega)
        (by rw [numBranches_snd_stanleyStep m ht₂_pos, hbr₂]; omega)
        (by
          rw [toFinset_leafLabels_snd_stanleyStep m ht₁_pos hd₁,
            toFinset_leafLabels_snd_stanleyStep m ht₂_pos hd₂, hfin, hB_eq])
        (fun x hx ↦ lt_succ_of_mem_leafLabels_snd_stanleyStep ht₁_pos hd₁ hm hx)
        hrun'
    have hcard : (stanleyStep m t₁).1.card = 2 := card_fst_stanleyStep m ht₁_pos hd₁
    obtain ⟨a, b, hab, hBab⟩ := exists_lt_of_card_eq_two hcard
    let s : BinaryTreeShape ℕ := symmBranch (.leaf a) (.leaf b)
    have hs_eq : ∀ x y : ℕ, ({x, y} : Finset ℕ) = {a, b} → x ≠ y →
        s = symmBranch (.leaf x) (.leaf y) := by
      intro x y hxy hne
      have hx : x ∈ ({a, b} : Finset ℕ) := hxy ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({a, b} : Finset ℕ) := hxy ▸ Finset.mem_insert_of_mem (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact symmBranch_comm (.leaf y) (.leaf x) (by simpa using hne.symm)
      · exact absurd rfl hne
    have hrec₁ : (stanleyStep m t₁).2.substLeaves (Function.update BinaryTreeShape.leaf m s) =
        t₁ := by
      have hsub := substLeaves_snd_stanleyStep (env := BinaryTreeShape.leaf) m ht₁_pos hd₁
        hm₁_not (fun x _ y _ hxy ↦ by simpa using hxy) fun x y hxy hne ↦
          hs_eq x y (hxy.symm.trans hBab) hne
      simpa [substLeaves_leaf_eq_self hc₁] using hsub
    have hrec₂ : (stanleyStep m t₂).2.substLeaves (Function.update BinaryTreeShape.leaf m s) =
        t₂ := by
      have hsub := substLeaves_snd_stanleyStep (env := BinaryTreeShape.leaf) m ht₂_pos hd₂
        hm₂_not (fun x _ y _ hxy ↦ by simpa using hxy) fun x y hxy hne ↦
          hs_eq x y (hxy.symm.trans (hB_eq.symm.trans hBab)) hne
      simpa [substLeaves_leaf_eq_self hc₂] using hsub
    rw [← hrec₁, ← hrec₂, hsnd_eq]

private lemma card_biUnion_eq_two_mul_of_pairwiseDisjoint {P : Finset (Finset ℕ)}
    (hcard : ∀ B ∈ P, B.card = 2) (hdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id) :
    (P.biUnion id).card = 2 * P.card := by
  rw [Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne ↦ hdisj hB₁ hB₂ hne)]
  calc
    ∑ B ∈ P, B.card = ∑ _B ∈ P, 2 := Finset.sum_congr rfl hcard
    _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_mem_filter_all_lt_of_card {P : Finset (Finset ℕ)} {S : Finset ℕ}
    {m k : ℕ} (hk : 1 ≤ k) (hS : S.card = k + 2) (hm : ∀ x ∈ S, x < m)
    (hcard : ∀ B ∈ P, B.card = 2) (hdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id)
    (hU : P.biUnion id = S ∪ Finset.Ico m (m + k)) :
    (P.filter fun B ↦ ∀ x ∈ B, x < m).Nonempty := by
  classical
  have hdisjSI : Disjoint S (Finset.Ico m (m + k)) :=
    Finset.disjoint_left.mpr fun x hxS hxI ↦
      Nat.not_le_of_lt (hm x hxS) (Finset.mem_Ico.mp hxI).1
  have hPcard : P.card = k + 1 := by
    have hbi := card_biUnion_eq_two_mul_of_pairwiseDisjoint hcard hdisj
    rw [hU, Finset.card_union_of_disjoint hdisjSI, hS, Nat.card_Ico] at hbi
    omega
  by_contra hQ
  rw [Finset.not_nonempty_iff_eq_empty] at hQ
  have hex : ∀ B : P, ∃ x : Finset.Ico m (m + k), x.val ∈ B.val := by
    intro ⟨B, hBP⟩
    have hnot : ¬ (∀ x ∈ B, x < m) := fun h ↦ by
      have hmem : B ∈ P.filter (fun B ↦ ∀ x ∈ B, x < m) := Finset.mem_filter.mpr ⟨hBP, h⟩
      rw [hQ] at hmem
      exact Finset.notMem_empty _ hmem
    push Not at hnot
    rcases hnot with ⟨x, hxB, hxm⟩
    have hxU : x ∈ S ∪ Finset.Ico m (m + k) := hU ▸ Finset.mem_biUnion.mpr ⟨B, hBP, hxB⟩
    rcases Finset.mem_union.mp hxU with hxS | hxI
    · exact (Nat.not_le_of_lt (hm x hxS) hxm).elim
    · exact ⟨⟨x, hxI⟩, hxB⟩
  let f : P → Finset.Ico m (m + k) := fun B ↦ (hex B).choose
  have hf_inj : Function.Injective f := by
    intro B₁ B₂ heq
    by_contra hne
    have hne' : B₁.val ≠ B₂.val := fun h ↦ hne (Subtype.ext h)
    have h1 : (f B₁).val ∈ B₁.val := (hex B₁).choose_spec
    have h2 : (f B₂).val ∈ B₂.val := (hex B₂).choose_spec
    rw [← heq] at h2
    exact Finset.disjoint_left.mp (hdisj B₁.property B₂.property hne') h1 h2
  have hle : Fintype.card P ≤ Fintype.card (Finset.Ico m (m + k)) :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, hPcard, Nat.card_Ico] at hle
  omega

/-- Surjectivity of `stanleyRun m k` onto valid pair partitions of `S ∪ Finset.Ico m (m + k - 1)`.
-/
theorem exists_stanleyRun_eq :
    ∀ k m : ℕ, ∀ (S : Finset ℕ) (P : Finset (Finset ℕ)),
      S.card = k + 1 →
      (∀ x ∈ S, x < m) →
      (∀ B ∈ P, B.card = 2) →
      (P : Set (Finset ℕ)).PairwiseDisjoint id →
      P.biUnion id = (if k = 0 then ∅ else S ∪ Finset.Ico m (m + k - 1)) →
      ∃ t : BinaryTreeShape ℕ,
        t.IsCanonical ∧ t.leafLabels.Nodup ∧ t.numBranches = k ∧
          t.leafLabels.toFinset = S ∧ (stanleyRun m k t).1 = P := by
  classical
  intro k
  induction k with
  | zero =>
    intro m S P hS _ hcard _ hU
    simp only [↓reduceIte] at hU
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    have hP : P = ∅ := by
      ext B
      simp only [Finset.notMem_empty, iff_false]
      intro hB
      have hsub : B ⊆ P.biUnion id := Finset.subset_biUnion_of_mem id hB
      rw [hU, Finset.subset_empty] at hsub
      have h2 := hcard B hB
      rw [hsub, Finset.card_empty] at h2
      omega
    subst hP
    exact ⟨.leaf a, isCanonical_leaf a, List.nodup_singleton a, rfl, by simp, rfl⟩
  | succ k ih =>
    intro m S P hS hm hcard hdisj hU
    cases k with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Finset.Ico_self, Finset.union_empty] at hU
      obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_card_eq_two hS
      have hPcard : P.card = 1 := by
        have hbi := card_biUnion_eq_two_mul_of_pairwiseDisjoint hcard hdisj
        rw [hU, Finset.card_pair hab.ne] at hbi
        omega
      obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hPcard
      simp only [Finset.singleton_biUnion, id_eq] at hU
      subst hU
      refine ⟨.branch (.leaf a) (.leaf b), by simp [hab], ?_, rfl, ?_, rfl⟩
      · simp [hab.ne]
      · simp
    | succ k' =>
      set n : ℕ := k' + 1
      have hU' : P.biUnion id = S ∪ Finset.Ico m (m + n) := by
        simpa [n, Nat.add_assoc] using hU
      have hQ_ne : (P.filter fun B ↦ ∀ x ∈ B, x < m).Nonempty :=
        exists_mem_filter_all_lt_of_card (by omega) hS hm hcard hdisj hU'
      obtain ⟨B₀, hB₀Q, hB₀_min⟩ :=
        Finset.exists_min_image (P.filter fun B ↦ ∀ x ∈ B, x < m) Finset.min hQ_ne
      rw [Finset.mem_filter] at hB₀Q
      rcases hB₀Q with ⟨hB₀P, hB₀_lt⟩
      obtain ⟨a, b, hab, hB₀_eq⟩ := exists_lt_of_card_eq_two (hcard B₀ hB₀P)
      have hB₀_sub_S : B₀ ⊆ S := fun x hx ↦ by
        have hxU : x ∈ S ∪ Finset.Ico m (m + n) :=
          hU' ▸ Finset.mem_biUnion.mpr ⟨B₀, hB₀P, hx⟩
        rcases Finset.mem_union.mp hxU with hxS | hxI
        · exact hxS
        · exact (Nat.not_le_of_lt (hB₀_lt x hx) (Finset.mem_Ico.mp hxI).1).elim
      let S' : Finset ℕ := insert m (S \ B₀)
      let P' : Finset (Finset ℕ) := P.erase B₀
      have hm_not_sdiff : m ∉ S \ B₀ := fun h ↦
        Nat.lt_irrefl m (hm m (Finset.sdiff_subset h))
      have hS' : S'.card = n + 1 := by
        rw [Finset.card_insert_of_notMem hm_not_sdiff, Finset.card_sdiff_of_subset hB₀_sub_S, hS,
          hcard B₀ hB₀P]
        omega
      have hm' : ∀ x ∈ S', x < m + 1 := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx_sdiff
        · omega
        · exact Nat.lt_succ_of_lt (hm x (Finset.sdiff_subset hx_sdiff))
      have hcard' : ∀ B ∈ P', B.card = 2 := fun B hB ↦ hcard B (Finset.mem_of_mem_erase hB)
      have hdisj' : (P' : Set (Finset ℕ)).PairwiseDisjoint id :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset B₀ P))
      have hU_P' : P'.biUnion id = S' ∪ Finset.Ico (m + 1) (m + 1 + n - 1) := by
        have hdisj_B₀_P' : Disjoint B₀ (P'.biUnion id) :=
          Finset.disjoint_left.mpr fun x hxB₀ hxbi ↦ by
            obtain ⟨B, hBP', hxB⟩ := Finset.mem_biUnion.mp hxbi
            exact Finset.disjoint_left.mp
              (hdisj hB₀P (Finset.mem_of_mem_erase hBP') (Finset.ne_of_mem_erase hBP').symm)
              hxB₀ hxB
        have hP_union : P.biUnion id = B₀ ∪ P'.biUnion id := by
          conv_lhs => rw [← Finset.insert_erase hB₀P, Finset.biUnion_insert, id_eq]
        have hP'_eq : P'.biUnion id = (P.biUnion id) \ B₀ := by
          rw [hP_union, Finset.union_sdiff_cancel_left hdisj_B₀_P']
        have hdisj_B₀_I : Disjoint (Finset.Ico m (m + n)) B₀ :=
          Finset.disjoint_right.mpr fun x hxB hxI ↦
            Nat.not_le_of_lt (hB₀_lt x hxB) (Finset.mem_Ico.mp hxI).1
        rw [hP'_eq, hU', Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj_B₀_I]
        ext x
        simp only [S', Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        constructor
        · rintro (hx | ⟨h1, h2⟩)
          · exact Or.inl (Or.inr hx)
          · rcases eq_or_lt_of_le h1 with rfl | hgt
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨by omega, by omega⟩
        · rintro ((rfl | hx) | ⟨h1, h2⟩)
          · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inl hx
          · exact Or.inr ⟨by omega, by omega⟩
      have hU_ite : P'.biUnion id =
          (if n = 0 then ∅ else S' ∪ Finset.Ico (m + 1) (m + 1 + n - 1)) := by
        simpa [n] using hU_P'
      obtain ⟨t', hc', hd', hbr', hfin', hrun'⟩ :=
        ih (m + 1) S' P' hS' hm' hcard' hdisj' hU_ite
      let env : ℕ → BinaryTreeShape ℕ :=
        Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b))
      let t : BinaryTreeShape ℕ := t'.substLeaves env
      have hm_mem : m ∈ t'.leafLabels :=
        List.mem_toFinset.mp (hfin'.symm ▸ Finset.mem_insert_self m (S \ B₀))
      have ha_mem_B₀ : a ∈ B₀ := by rw [hB₀_eq]; simp
      have hb_mem_B₀ : b ∈ B₀ := by rw [hB₀_eq]; simp
      have ha_not : a ∉ t'.leafLabels := fun h ↦ by
        have hf := hfin' ▸ List.mem_toFinset.mpr h
        rcases Finset.mem_insert.mp hf with ham | ha_sdiff
        · exact absurd ham (ne_of_lt (hB₀_lt a ha_mem_B₀))
        · exact (Finset.mem_sdiff.mp ha_sdiff).2 ha_mem_B₀
      have hb_not : b ∉ t'.leafLabels := fun h ↦ by
        have hf := hfin' ▸ List.mem_toFinset.mpr h
        rcases Finset.mem_insert.mp hf with hbm | hb_sdiff
        · exact absurd hbm (ne_of_lt (hB₀_lt b hb_mem_B₀))
        · exact (Finset.mem_sdiff.mp hb_sdiff).2 hb_mem_B₀
      have hcan : t.IsCanonical :=
        isCanonical_substLeaves_update_cherry hab hc' hd' ha_not hb_not
      have hperm := substLeaves_leafLabels_perm_of_update_cherry (a := a) (b := b) hd' hm_mem
      have hnodup : t.leafLabels.Nodup := by
        rw [hperm.nodup_iff, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hd'.erase m⟩
        · simp only [List.mem_cons]
          rintro (rfl | ha_er)
          · exact hab.ne rfl
          · exact ha_not (List.mem_of_mem_erase ha_er)
        · exact fun hb_er ↦ hb_not (List.mem_of_mem_erase hb_er)
      have hfin : t.leafLabels.toFinset = S := by
        ext x
        rw [List.mem_toFinset, hperm.mem_iff, List.mem_cons, List.mem_cons,
          hd'.mem_erase_iff, ← List.mem_toFinset, hfin']
        simp only [S', Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro (rfl | rfl | ⟨hne, rfl | ⟨hxS, _⟩⟩)
          · exact hB₀_sub_S ha_mem_B₀
          · exact hB₀_sub_S hb_mem_B₀
          · exact absurd rfl hne
          · exact hxS
        · intro hxS
          by_cases hxB : x ∈ B₀
          · rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxB
            rcases hxB with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨hxS, hxB⟩⟩)
            exact ne_of_lt (hm x hxS)
      have hbr : t.numBranches = n + 1 := by
        have hc := card_toFinset_eq_numBranches_add_one hnodup
        rw [hfin, hS] at hc
        omega
      have hch : ∀ c ∈ t'.cherries, m ∉ c → (a : WithTop ℕ) < c.min := by
        intro c hc_ch hmc
        have hcP' : c ∈ P' := by
          rw [← hrun']
          exact cherries_subset_fst_stanleyRun hbr' hd'
            (fun x hx ↦ hm' x (hfin' ▸ List.mem_toFinset.mpr hx)) hc_ch
        have hcP : c ∈ P := Finset.mem_of_mem_erase hcP'
        have hc_ne : c ≠ B₀ := Finset.ne_of_mem_erase hcP'
        have hc_sub : c ⊆ S \ B₀ := fun x hx ↦ by
          have hxf : x ∈ t'.leafLabels.toFinset := subset_leafLabels_of_mem_cherries hc_ch hx
          rw [hfin'] at hxf
          rcases Finset.mem_insert.mp hxf with rfl | hx_sd
          · exact absurd hx hmc
          · exact hx_sd
        have hcQ : c ∈ P.filter (fun B ↦ ∀ x ∈ B, x < m) :=
          Finset.mem_filter.mpr ⟨hcP, fun x hx ↦ hm x (Finset.sdiff_subset (hc_sub hx))⟩
        have hle : B₀.min ≤ c.min := hB₀_min c hcQ
        have hlt : B₀.min < c.min := by
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hc_pos : c.Nonempty := Finset.card_pos.mp (by rw [hcard c hcP]; omega)
          obtain ⟨y, hy⟩ := Finset.min_of_nonempty hc_pos
          have hyc : y ∈ c := Finset.mem_of_min hy
          have hyB₀ : y ∈ B₀ := Finset.mem_of_min (heq.trans hy)
          exact Finset.disjoint_left.mp (hdisj hB₀P hcP hc_ne.symm) hyB₀ hyc
        rwa [hB₀_eq, min_pair_of_lt hab] at hlt
      have hstep :=
        (minCherryMin_and_stanleyStep_substLeaves_cherry m hab hc' hd' hm_mem hch).2
      have hrun_eq : (stanleyRun m (n + 1) t).1 = P := by
        rw [stanleyRun_succ]
        dsimp only [t]
        rw [show (stanleyStep m (t'.substLeaves env)).2 = t' from congrArg Prod.snd hstep,
          show (stanleyStep m (t'.substLeaves env)).1 = B₀ from
            (congrArg Prod.fst hstep).trans hB₀_eq.symm,
          hrun']
        exact Finset.insert_erase hB₀P
      exact ⟨t, hcan, hnodup, hbr, hfin, hrun_eq⟩

end BinaryTreeShape

namespace PhylogeneticTree

/-- Stanley's coding map `PhylogeneticTree.stanleyToPairing` is injective. -/
theorem stanleyToPairing_injective (n : ℕ) :
    Function.Injective (stanleyToPairing (n := n)) := by
  intro T₁ T₂ h
  have hrun : (BinaryTreeShape.stanleyRun (n + 2) n T₁.val).1 =
      (BinaryTreeShape.stanleyRun (n + 2) n T₂.val).1 := by
    have hp := congrArg (fun π ↦ π.val.parts) h
    simpa [stanleyToPairing_parts, stanleyBlocks_def] using hp
  have hval : T₁.val = T₂.val :=
    BinaryTreeShape.stanleyRun_inj n (n + 2) T₁.isCanonical T₂.isCanonical
      T₁.nodup_leafLabels T₂.nodup_leafLabels T₁.numBranches_eq T₂.numBranches_eq
      (by rw [T₁.toFinset_leafLabels, T₂.toFinset_leafLabels])
      (fun x hx ↦ by rw [T₁.mem_leafLabels_iff] at hx; omega)
      hrun
  exact ext hval

/-- Stanley's coding map `PhylogeneticTree.stanleyToPairing` is surjective. -/
theorem stanleyToPairing_surjective (n : ℕ) :
    Function.Surjective (stanleyToPairing (n := n)) := by
  intro π
  let S : Finset ℕ := Finset.Icc 1 (n + 1)
  have hS : S.card = n + 1 := by simp [S]
  have hm : ∀ x ∈ S, x < n + 2 := fun x hx ↦ by rw [Finset.mem_Icc] at hx; omega
  have hcard : ∀ B ∈ π.val.parts, B.card = 2 := Finpartition.isPairing_iff.mp π.property
  have hdisj : (π.val.parts : Set (Finset ℕ)).PairwiseDisjoint id :=
    fun B₁ hB₁ B₂ hB₂ hne ↦ π.val.disjoint hB₁ hB₂ hne
  have hU : π.val.parts.biUnion id =
      (if n = 0 then ∅ else S ∪ Finset.Ico (n + 2) (n + 2 + n - 1)) := by
    have hbi : π.val.parts.biUnion id = Finset.Icc 1 (2 * n) := by
      rw [← Finset.sup_eq_biUnion]
      exact π.val.sup_parts
    rw [hbi]
    split_ifs with hn0
    · subst hn0
      decide
    · ext x
      simp only [S, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      omega
  obtain ⟨t, hc, hd, _, hfin, hrun⟩ :=
    BinaryTreeShape.exists_stanleyRun_eq n (n + 2) S π.val.parts hS hm hcard hdisj hU
  have hperm : t.leafLabels.Perm (List.range' 1 (n + 1)) := by
    refine (List.perm_ext_iff_of_nodup hd List.nodup_range').mpr fun x ↦ ?_
    rw [← List.mem_toFinset, hfin, Finset.mem_Icc, List.mem_range'_1]
    omega
  have ht : IsPhylogeneticTree n t := (isPhylogeneticTree_iff n t).mpr ⟨hc, hperm⟩
  refine ⟨mk t ht, Subtype.ext (Finpartition.ext ?_)⟩
  change (BinaryTreeShape.stanleyRun (n + 2) n (mk t ht).val).1 = π.val.parts
  rw [val_mk, hrun]

/-- Stanley's coding map `PhylogeneticTree.stanleyToPairing` is bijective. -/
theorem stanleyToPairing_bijective (n : ℕ) :
    Function.Bijective (stanleyToPairing (n := n)) :=
  ⟨stanleyToPairing_injective n, stanleyToPairing_surjective n⟩

/-- Canonical bijection between phylogenetic trees on `n + 1` leaves `1, ..., n + 1` and
pair partitions of `{1, ..., 2 * n}`, realized via Stanley's bottom-up cherry contraction. -/
noncomputable def stanleyEquiv (n : ℕ) : PhylogeneticTree n ≃ Finpartition.IccPairing n :=
  Equiv.ofBijective (stanleyToPairing (n := n)) (stanleyToPairing_bijective n)

@[simp]
theorem stanleyEquiv_apply (n : ℕ) (T : PhylogeneticTree n) :
    stanleyEquiv n T = T.stanleyToPairing :=
  Equiv.ofBijective_apply (stanleyToPairing (n := n)) (stanleyToPairing_bijective n) T

@[simp]
theorem stanleyEquiv_symm_apply_stanleyToPairing (n : ℕ) (T : PhylogeneticTree n) :
    (stanleyEquiv n).symm T.stanleyToPairing = T :=
  (stanleyEquiv n).symm_apply_apply T

@[simp]
theorem stanleyToPairing_stanleyEquiv_symm (n : ℕ) (π : Finpartition.IccPairing n) :
    ((stanleyEquiv n).symm π).stanleyToPairing = π :=
  (stanleyEquiv n).apply_symm_apply π

/-- Closed-form double-factorial enumeration of rooted binary phylogenetic trees:
there are `(2 * n - 1)‼` phylogenetic trees on `n + 1` leaves labelled `1, ..., n + 1`. -/
theorem card_eq_doubleFactorial (n : ℕ) :
    Fintype.card (PhylogeneticTree n) = (2 * n - 1)‼ := by
  rw [Fintype.card_congr (stanleyEquiv n), Finpartition.IccPairing.card_eq_doubleFactorial]

/-- One-step recurrence for the number of phylogenetic trees:
`Fintype.card (PhylogeneticTree (n + 1)) = (2 * n + 1) * Fintype.card (PhylogeneticTree n)`. -/
theorem card_succ (n : ℕ) :
    Fintype.card (PhylogeneticTree (n + 1)) = (2 * n + 1) * Fintype.card (PhylogeneticTree n) := by
  rw [card_eq_doubleFactorial (n + 1), card_eq_doubleFactorial n]
  cases n with
  | zero => decide
  | succ k =>
    have h1 : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
    have h2 : (2 * (k + 1) - 1) + 2 = 2 * (k + 1) + 1 := by omega
    rw [h1, Nat.doubleFactorial_add_two, h2]

/-- Concrete enumeration on `3` leaves (`n = 2`): `Fintype.card (PhylogeneticTree 2) = 3`. -/
theorem card_two : Fintype.card (PhylogeneticTree 2) = 3 := by
  rw [card_eq_doubleFactorial]
  decide

/-- Concrete enumeration on `4` leaves (`n = 3`): `Fintype.card (PhylogeneticTree 3) = 15`. -/
theorem card_three : Fintype.card (PhylogeneticTree 3) = 15 := by
  rw [card_eq_doubleFactorial]
  decide

end PhylogeneticTree
