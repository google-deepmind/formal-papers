module

public import PaperLib.Analysis.SequenceSpace.JamesTreeProjections

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Branch Evaluations and Lindenstrauss–Stegall Tail Approximation on `JT^*`

Constructs the continuous bidual branch evaluations `PaperLib.SequenceSpace.jtBranchEval` on
`StrongDual ℝ (PaperLib.SequenceSpace.TreeSpace Bool)`, proves Bessel `ℓ₂` tail domination, subtree
dual norm convergence along infinite branches, and the Lindenstrauss–Stegall finite-branch tail
approximation under standard Lean axioms.

## Main definitions

- `PaperLib.SequenceSpace.jtBranchEval`: continuous bidual branch evaluations on `JT^*`.

## Main results

- `PaperLib.SequenceSpace.tendsto_jtBranchEval`, `PaperLib.SequenceSpace.norm_jtBranchEval`,
  `PaperLib.SequenceSpace.jtBranchEval_jtBranchFunctional`,
  `PaperLib.SequenceSpace.sum_sq_jtBranchEval_le`: properties of bidual branch evaluations and
  Bessel `ℓ₂` bound.
- `PaperLib.SequenceSpace.tendsto_norm_comp_jtSubtreeProj_branch`: branch subtree dual norm
  convergence.
- `PaperLib.SequenceSpace.exists_finset_branch_tail_approx`: Lindenstrauss–Stegall finite-branch
  tail approximation.

## References

* J. Lindenstrauss and C. Stegall, *Examples of separable spaces which do not contain `ℓ₁` and
  whose duals are non-separable*, Studia Math. 54 (1975), 81–105.
* M. Girardi, *Asymptotic uniform convexity of `JT^*`*, Studia Math. 147 (2001), no. 2, 119–130.
-/

public section
noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.SequenceSpace

/-! ### Section 1: Branch Evaluations on `JT^*` and Bessel `ℓ₂` Domination -/

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma false_of_linear_le_sqrt {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (h : ∀ M : ℕ, (M : ℝ) * A ≤ B * Real.sqrt (C * M)) : False := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C * (B / A) ^ 2 + 1)
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM.le
  have hle := h M; have hsq : (Real.sqrt (C * M)) ^ 2 = C * M := Real.sq_sqrt (by positivity)
  have hpos : 0 < (M : ℝ) * A ^ 2 := by positivity
  have hmul : C * (B / A) ^ 2 * ((M : ℝ) * A ^ 2) < (M : ℝ) * ((M : ℝ) * A ^ 2) := by nlinarith
  have hsimp : C * (B / A) ^ 2 * ((M : ℝ) * A ^ 2) = B ^ 2 * (C * M) := by field_simp [hA.ne']
  rw [hsimp] at hmul; have hlt : (B * Real.sqrt (C * M)) ^ 2 < ((M : ℝ) * A) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hB (Real.sqrt_nonneg (C * M)), show (0 : ℝ) ≤ (M : ℝ) * A by positivity]

private lemma card_filter_interval_le_one {M : ℕ} {a b : Fin M → ℕ}
    (hsep : ∀ r₁ r₂ : Fin M, r₁ < r₂ → b r₁ < a r₂) (p : ℕ) :
    (Finset.univ.filter fun r : Fin M ↦ a r ≤ p ∧ p ≤ b r).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
  have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hsep r₁ r₂ hlt; omega
  · have := hsep r₂ r₁ hlt; omega

private lemma sum_sq_segment_le_norm_sq (x : (TreeSpace Bool)) (F : Finset (Finset (List Bool)))
    (hseg : ∀ S ∈ F, IsTreeSegment S)
    (hdisj : (F : Set (Finset (List Bool))).PairwiseDisjoint id) :
    ∑ S ∈ F, (∑ u ∈ S, x u) ^ 2 ≤ ‖x‖ ^ 2 := by
  have hle := treeSegmentSqSum_le_norm x F hseg hdisj; rw [treeSegmentSqSum_apply] at hle
  have hsq := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ :
    0 ≤ ∑ S ∈ F, (∑ u ∈ S, x u) ^ 2)
  nlinarith [Real.sqrt_nonneg (∑ S ∈ F, (∑ u ∈ S, x u) ^ 2), norm_nonneg x]

private lemma jtBranchNode_eq (γ : ℕ → Bool) (n : ℕ) :
    treeBranchNode γ n = List.ofFn fun i : Fin n ↦ γ i :=
      congr_fun (congr_fun treeBranchNode_def γ) n

private lemma getElem_jtBranchNode (γ : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    (treeBranchNode γ n)[i]'(by rw [length_treeBranchNode]; exact hi) = γ i := by
      simp [jtBranchNode_eq]

private lemma jtBranchNode_succ (γ : ℕ → Bool) (n : ℕ) :
    treeBranchNode γ (n + 1) = treeBranchNode γ n ++ [γ n] := by
  refine List.ext_getElem (by simp [length_treeBranchNode]) fun k hk1 _ ↦ ?_
  rw [length_treeBranchNode] at hk1; rw [getElem_jtBranchNode γ hk1]; by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp [hkn]), getElem_jtBranchNode γ hkn]
  · obtain rfl : k = n := by omega
    rw [List.getElem_append_right (by rw [length_treeBranchNode])]; simp [length_treeBranchNode]

private lemma take_jtBranchNode (γ : ℕ → Bool) {m r : ℕ} (h : m ≤ r) :
    (treeBranchNode γ r).take m = treeBranchNode γ m := by
  simpa [length_treeBranchNode] using
    (prefix_iff_take_eq.mp ((treeBranchNode_prefix_iff γ).mpr h)).2

private lemma jtBranchNode_ne_of_getElem {γ γ' : ℕ → Bool} {k n : ℕ} (hk : γ k ≠ γ' k)
    (hkn : k < n) : treeBranchNode γ n ≠ treeBranchNode γ' n := fun heq ↦ by
  have h1 := getElem_jtBranchNode γ hkn; have h2 := getElem_jtBranchNode γ' hkn
  exact hk (h1.symm.trans ((by simp [heq] :
    (treeBranchNode γ n)[k]'(by rw [length_treeBranchNode]; exact hkn) =
    (treeBranchNode γ' n)[k]'(by rw [length_treeBranchNode]; exact hkn)).trans h2))

private lemma exists_Icc_branch_mem_segment (γ : ℕ → Bool) {S : Finset (List Bool)}
    (hS : IsTreeSegment S) (hne : ∃ i : ℕ, treeBranchNode γ i ∈ S) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ i : ℕ, treeBranchNode γ i ∈ S ↔ a ≤ i ∧ i ≤ b := by
  classical
  obtain ⟨_, s, t, _, hSmem⟩ := isTreeSegment_iff.mp hS
  let K : Finset ℕ := (S.filter fun u ↦ u = treeBranchNode γ u.length).image List.length
  have hmemK (i : ℕ) : i ∈ K ↔ treeBranchNode γ i ∈ S := by
    simp only [K, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨u, ⟨huS, hueq⟩, hulen⟩ ↦ hulen ▸ hueq ▸ huS,
      fun hiS ↦ ⟨treeBranchNode γ i, ⟨hiS, by rw [length_treeBranchNode]⟩,
        length_treeBranchNode γ i⟩⟩
  obtain ⟨i₀, hi₀⟩ := hne; have hKne : K.Nonempty := ⟨i₀, (hmemK i₀).mpr hi₀⟩
  refine ⟨K.min' hKne, K.max' hKne, K.min'_le _ (K.max'_mem hKne), fun i ↦ ?_⟩
  rw [← hmemK i]
  refine ⟨fun hi ↦ ⟨K.min'_le i hi, K.le_max' i hi⟩, fun ⟨ha, hb⟩ ↦ (hmemK i).mpr ?_⟩
  have haS := (hmemK _).mp (K.min'_mem hKne); have hbS := (hmemK _).mp (K.max'_mem hKne)
  exact (hSmem _).mpr ⟨((hSmem _).mp haS).1.trans ((treeBranchNode_prefix_iff γ).mpr ha),
    ((treeBranchNode_prefix_iff γ).mpr hb).trans ((hSmem _).mp hbS).2⟩

private lemma norm_alternating_branch_diff_le (γ : ℕ → Bool) (k : ℕ) (m n : Fin k → ℕ)
    (hmn : ∀ j : Fin k, m j < n j) (hsep : ∀ i j : Fin k, i < j → n i < m j)
    (ε : Fin k → ℝ) (hε : ∀ j : Fin k, |ε j| ≤ 1) :
    ‖∑ j : Fin k, ε j •
        (treeBasisVec (treeBranchNode γ (n j)) - treeBasisVec (treeBranchNode γ (m j)))‖ ≤
      2 * Real.sqrt k := by
  classical
  let z : (TreeSpace Bool) :=
    ∑ j : Fin k, ε j • (treeBasisVec (treeBranchNode γ (n j)) -
      treeBasisVec (treeBranchNode γ (m j)))
  let A : Finset (List Bool) :=
    (Finset.univ.image fun j : Fin k ↦ treeBranchNode γ (m j)) ∪
    (Finset.univ.image fun j : Fin k ↦ treeBranchNode γ (n j))
  have hA_card : A.card ≤ 2 * k := (Finset.card_union_le _ _).trans <|
    (add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp; omega)
  have hseg_bound (S : Finset (List Bool)) (hS : IsTreeSegment S) :
      (∑ u ∈ S, z u) ^ 2 ≤ 2 * ((S ∩ A).card : ℝ) := by
    have hsum_z : ∑ u ∈ S, z u = ∑ j : Fin k,
        ε j * ((if treeBranchNode γ (n j) ∈ S then (1 : ℝ) else 0) -
          (if treeBranchNode γ (m j) ∈ S then 1 else 0)) := by
      simp_rw [z, treeSpace_sum_apply, Finset.sum_comm (s := S)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [treeSpace_smul_apply, treeSpace_sub_apply, treeBasisVec_apply,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    by_cases hne : ∃ i : ℕ, treeBranchNode γ i ∈ S
    · obtain ⟨a, b, _, hIcc⟩ := exists_Icc_branch_mem_segment γ hS hne
      let J₁ : Finset (Fin k) := Finset.univ.filter fun j ↦ m j < a ∧ a ≤ n j ∧ n j ≤ b
      let J₂ : Finset (Fin k) := Finset.univ.filter fun j ↦ a ≤ m j ∧ m j ≤ b ∧ b < n j
      have hJ₁_card : J₁.card ≤ 1 := (Finset.card_le_card fun j hj ↦ by
        obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1.le, h2⟩).trans
        (card_filter_interval_le_one hsep a)
      have hJ₂_card : J₂.card ≤ 1 := (Finset.card_le_card fun j hj ↦ by
        obtain ⟨_, h2, h3⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2, h3.le⟩).trans
        (card_filter_interval_le_one hsep b)
      have hval_eq : ∑ u ∈ S, z u = (∑ j ∈ J₁, ε j) + ∑ j ∈ J₂, (-ε j) := by
        rw [hsum_z, ← Finset.sum_subset (Finset.subset_univ (J₁ ∪ J₂))]
        · rw [Finset.sum_union (Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
            have := (Finset.mem_filter.mp h₁).2.1; have := (Finset.mem_filter.mp h₂).2.1; omega)]
          congr 1
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            obtain ⟨hmj, ha, hb⟩ := (Finset.mem_filter.mp hj).2
            simp [(hIcc (n j)).mpr ⟨ha, hb⟩, show treeBranchNode γ (m j) ∉ S from fun h ↦ by
              have := ((hIcc (m j)).mp h).1; omega]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            obtain ⟨ha, hb, hnj⟩ := (Finset.mem_filter.mp hj).2
            simp [(hIcc (m j)).mpr ⟨ha, hb⟩, show treeBranchNode γ (n j) ∉ S from fun h ↦ by
              have := ((hIcc (n j)).mp h).2; omega]
        · intro j _ hnot
          have h1 : ¬ (m j < a ∧ a ≤ n j ∧ n j ≤ b) := fun h ↦
            hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
          have h2 : ¬ (a ≤ m j ∧ m j ≤ b ∧ b < n j) := fun h ↦
            hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
          have hlt := hmn j
          by_cases hnS : treeBranchNode γ (n j) ∈ S <;> by_cases hmS : treeBranchNode γ (m j) ∈ S
          · simp [hnS, hmS]
          · rw [hIcc] at hnS hmS; omega
          · rw [hIcc] at hnS hmS; omega
          · simp [hnS, hmS]
      have habs : |∑ u ∈ S, z u| ≤ (J₁.card : ℝ) + (J₂.card : ℝ) := by
        rw [hval_eq]; exact (abs_add_le _ _).trans <|
          (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans <|
          (add_le_add (Finset.sum_le_sum fun j _ ↦ hε j)
            (Finset.sum_le_sum fun j _ ↦ by simpa using hε j)).trans_eq (by simp)
      have hcard_SA : J₁.card + J₂.card ≤ (S ∩ A).card := by
        let f₁ : Fin k → List Bool := fun j ↦ treeBranchNode γ (n j)
        let f₂ : Fin k → List Bool := fun j ↦ treeBranchNode γ (m j)
        have hdisj_img : Disjoint (J₁.image f₁) (J₂.image f₂) :=
          Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦ by
            obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hu₁
            obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hu₂
            have hneq : n j₁ = m j₂ := treeBranchNode_injective γ heq.symm
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
            rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
            · have := hsep j₁ j₂ hlt; omega
            · have := hmn j₁; omega
            · have := hsep j₂ j₁ hgt; omega
        rw [← Finset.card_image_of_injOn (f := f₁)
            (fun j₁ hj₁ j₂ hj₂ _ ↦ Finset.card_le_one.mp hJ₁_card j₁ hj₁ j₂ hj₂),
          ← Finset.card_image_of_injOn (f := f₂)
            (fun j₁ hj₁ j₂ hj₂ _ ↦ Finset.card_le_one.mp hJ₂_card j₁ hj₁ j₂ hj₂),
          ← Finset.card_union_of_disjoint hdisj_img]
        refine Finset.card_le_card (Finset.union_subset (fun _ hu ↦ ?_) (fun _ hu ↦ ?_))
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨_, ha, hb⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_inter.mpr ⟨(hIcc (n j)).mpr ⟨ha, hb⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_inter.mpr ⟨(hIcc (m j)).mpr ⟨ha, hb⟩,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
      have h1 : (J₁.card : ℝ) ≤ 1 := by exact_mod_cast hJ₁_card
      have h2 : (J₂.card : ℝ) ≤ 1 := by exact_mod_cast hJ₂_card
      have h3 : (J₁.card : ℝ) + (J₂.card : ℝ) ≤ ((S ∩ A).card : ℝ) := by exact_mod_cast hcard_SA
      have hsq : (∑ u ∈ S, z u) ^ 2 ≤ ((J₁.card : ℝ) + (J₂.card : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith [show (0 : ℝ) ≤ (J₁.card : ℝ) + (J₂.card : ℝ) by positivity]
    · push Not at hne
      rw [hsum_z, Finset.sum_eq_zero fun j _ ↦ by simp [hne (n j), hne (m j)], sq, mul_zero]
      positivity
  rw [norm_treeSpace_le_iff]; intro F hseg hdisj; rw [treeSegmentSqSum_apply]
  have hcard_sum : ∑ S ∈ F, (S ∩ A).card ≤ A.card := by
    rw [← Finset.card_biUnion (t := fun S ↦ S ∩ A) fun _ hS₁ _ hS₂ hne ↦
      (hdisj hS₁ hS₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left]
    exact Finset.card_le_card fun _ hu ↦ by
      obtain ⟨_, _, huS⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_inter.mp huS).2
  have htot : ∑ S ∈ F, (∑ u ∈ S, z u) ^ 2 ≤ 4 * (k : ℝ) := by
    calc ∑ S ∈ F, (∑ u ∈ S, z u) ^ 2
        ≤ ∑ S ∈ F, 2 * ((S ∩ A).card : ℝ) := Finset.sum_le_sum fun S hS ↦ hseg_bound S (hseg S hS)
      _ = 2 * ((∑ S ∈ F, (S ∩ A).card : ℕ) : ℝ) := by rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 2 * ((2 * k : ℕ) : ℝ) := by gcongr; exact hcard_sum.trans hA_card
      _ = 4 * (k : ℝ) := by push_cast; ring
  exact (Real.sqrt_le_sqrt htot).trans_eq (sqrt_four_mul k)

private lemma cauchySeq_branch_eval (γ : ℕ → Bool) (f : StrongDual ℝ (TreeSpace Bool)) :
    CauchySeq (fun n : ℕ ↦ f (treeBasisVec (treeBranchNode γ n))) := by
  by_contra hnot; rw [Metric.cauchySeq_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep (N : ℕ) : ∃ p : ℕ × ℕ, N ≤ p.1 ∧ p.1 < p.2 ∧
      ε ≤ |f (treeBasisVec (treeBranchNode γ p.2)) - f (treeBasisVec (treeBranchNode γ p.1))| := by
    obtain ⟨a, ha, b, hb, hdist⟩ := hbad N; rw [Real.dist_eq] at hdist
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨(a, b), ha, hlt, by rwa [abs_sub_comm]⟩
    · simp at hdist; linarith
    · exact ⟨(b, a), hb, hgt, hdist⟩
  choose next hge hlt heps using hstep
  let seq : ℕ → ℕ × ℕ := Nat.rec (next 0) fun _ p ↦ next (p.2 + 1)
  have hseq_lt (r : ℕ) : (seq r).1 < (seq r).2 := by
    cases r with | zero => exact hlt 0 | succ r => exact hlt ((seq r).2 + 1)
  have hseq_eps (r : ℕ) : ε ≤ |f (treeBasisVec (treeBranchNode γ (seq r).2)) -
      f (treeBasisVec (treeBranchNode γ (seq r).1))| := by
    cases r with | zero => exact heps 0 | succ r => exact heps ((seq r).2 + 1)
  have hseq_sep : ∀ i j : ℕ, i < j → (seq i).2 < (seq j).1 := fun i j hij ↦ by
    induction hij with
    | refl => exact Nat.lt_of_succ_le (hge ((seq i).2 + 1))
    | @step j _ ih => exact ih.trans ((hseq_lt j).trans (Nat.lt_of_succ_le (hge ((seq j).2 + 1))))
  refine false_of_linear_le_sqrt hε (norm_nonneg f) (by norm_num : (0 : ℝ) < 4) fun k ↦ ?_
  let m : Fin k → ℕ := fun j ↦ (seq j.val).1; let n : Fin k → ℕ := fun j ↦ (seq j.val).2
  let d : Fin k → ℝ := fun j ↦
    f (treeBasisVec (treeBranchNode γ (n j))) - f (treeBasisVec (treeBranchNode γ (m j)))
  let σ : Fin k → ℝ := fun j ↦ if 0 ≤ d j then 1 else -1
  let z : (TreeSpace Bool) :=
    ∑ j : Fin k, σ j • (treeBasisVec (treeBranchNode γ (n j)) -
      treeBasisVec (treeBranchNode γ (m j)))
  have hz_norm : ‖z‖ ≤ Real.sqrt (4 * k) :=
    (norm_alternating_branch_diff_le γ k m n (fun j ↦ hseq_lt j.val)
      (fun i j hij ↦ hseq_sep i.val j.val hij) σ fun j ↦ by by_cases h : 0 ≤ d j <;> simp [σ, h])
      |>.trans_eq (sqrt_four_mul k).symm
  have hfz_lb : (k : ℝ) * ε ≤ f z := by
    rw [show f z = ∑ j : Fin k, |d j| by
      simp only [z, map_sum, map_smul, map_sub, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; change σ j * d j = |d j|
      by_cases h : 0 ≤ d j
      · simp [σ, h, abs_of_nonneg h]
      · push Not at h; simp [σ, not_le.mpr h, abs_of_neg h]]
    exact (by simp : (k : ℝ) * ε = ∑ _j : Fin k, ε).trans_le
      (Finset.sum_le_sum fun j _ ↦ hseq_eps j.val)
  exact hfz_lb.trans <| (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
    (ContinuousLinearMap.le_opNorm f z).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg f))

private lemma tendsto_limUnder_branch_eval (γ : ℕ → Bool) (f : StrongDual ℝ (TreeSpace Bool)) :
    Tendsto (fun n : ℕ ↦ f (treeBasisVec (treeBranchNode γ n))) atTop
      (𝓝 (limUnder atTop fun n : ℕ ↦ f (treeBasisVec (treeBranchNode γ n)))) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_branch_eval γ f); rwa [hL.limUnder_eq]

/-- Continuous bidual **branch evaluation functional** on `StrongDual ℝ (TreeSpace Bool)`, sending
`f` to `lim_{n → ∞} f (treeBasisVec (treeBranchNode γ n))`. -/
def jtBranchEval (γ : ℕ → Bool) : StrongDual ℝ (StrongDual ℝ (TreeSpace Bool)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ limUnder atTop fun n : ℕ ↦ f (treeBasisVec (treeBranchNode γ n))
      map_add' := fun f g ↦
        (by simpa using (tendsto_limUnder_branch_eval γ f).add (tendsto_limUnder_branch_eval γ g) :
          Tendsto (fun n : ℕ ↦ (f + g) (treeBasisVec (treeBranchNode γ n))) atTop (𝓝 _)).limUnder_eq
      map_smul' := fun c f ↦ by
        simpa [smul_eq_mul] using
          (by simpa using (tendsto_limUnder_branch_eval γ f).const_mul c :
            Tendsto (fun n : ℕ ↦ (c • f)
              (treeBasisVec (treeBranchNode γ n))) atTop (𝓝 _)).limUnder_eq }
    1 fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact le_of_tendsto (tendsto_limUnder_branch_eval γ f).abs
        (Filter.Eventually.of_forall fun n ↦ by
          simpa [Real.norm_eq_abs, norm_treeBasisVec] using
            ContinuousLinearMap.le_opNorm f (treeBasisVec (treeBranchNode γ n)))

/-- Evaluations `f (treeBasisVec (treeBranchNode γ n))` converge to `jtBranchEval γ f`. -/
theorem tendsto_jtBranchEval (γ : ℕ → Bool) (f : StrongDual ℝ (TreeSpace Bool)) :
    Tendsto (fun n : ℕ ↦ f (treeBasisVec (treeBranchNode γ n))) atTop (𝓝 (jtBranchEval γ f)) :=
  tendsto_limUnder_branch_eval γ f

/-- Biorthogonality of `jtBranchEval` and `treeBranchFunctional`. -/
@[simp] theorem jtBranchEval_jtBranchFunctional (γ γ' : ℕ → Bool) [Decidable (γ = γ')] :
    jtBranchEval γ (treeBranchFunctional γ') = if γ = γ' then 1 else 0 := by
  by_cases h : γ = γ'
  · subst h; simp only [↓reduceIte]
    refine tendsto_nhds_unique (tendsto_jtBranchEval γ (treeBranchFunctional γ))
      (tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_)
    rw [treeBranchFunctional_treeBasisVec, length_treeBranchNode, jtBranchNode_eq]; simp
  · simp only [h, ↓reduceIte]; obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    refine tendsto_nhds_unique (tendsto_jtBranchEval γ (treeBranchFunctional γ'))
      (tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ ?_)
    rw [treeBranchFunctional_treeBasisVec, length_treeBranchNode, ← jtBranchNode_eq]
    simp [jtBranchNode_ne_of_getElem hk (by omega : k < n)]

/-- Every branch evaluation functional `jtBranchEval γ` has operator norm `1`. -/
@[simp] theorem norm_jtBranchEval (γ : ℕ → Bool) : ‖jtBranchEval γ‖ = 1 := by
  classical
  exact le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <| by
    simpa [jtBranchEval_jtBranchFunctional, norm_treeBranchFunctional] using
      ContinuousLinearMap.le_opNorm (jtBranchEval γ) (treeBranchFunctional γ)

private lemma exists_level_injOn (F : Finset (ℕ → Bool)) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ Set.InjOn (fun γ ↦ treeBranchNode γ m) (F : Set (ℕ → Bool)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨n, le_rfl, by simp⟩
  | @insert γ G hγ ih =>
      obtain ⟨m₁, hm₁, hinj₁⟩ := ih
      have hsep (γ' : ℕ → Bool) (h' : γ' ∈ G) :
          ∃ k : ℕ, ∀ m ≥ k, treeBranchNode γ m ≠ treeBranchNode γ' m := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun heq : γ = γ' ↦ hγ (heq ▸ h'))
        exact ⟨k + 1, fun m hm ↦ jtBranchNode_ne_of_getElem hk (by omega)⟩
      choose sep hsep_eq using hsep
      let m := max m₁ (G.attach.sup fun x ↦ sep x.val x.property); have hm₁_le : m₁ ≤ m :=
          le_max_left _ _
      refine ⟨m, hm₁.trans hm₁_le, fun a ha b hb heq ↦ ?_⟩
      dsimp only at heq; rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact absurd heq (hsep_eq b hb m ((Finset.le_sup
          (f := fun x : {x // x ∈ G} ↦ sep x.val x.property) (Finset.mem_attach G ⟨b, hb⟩)).trans
          (le_max_right _ _)))
      · exact absurd heq.symm (hsep_eq a ha m ((Finset.le_sup
          (f := fun x : {x // x ∈ G} ↦ sep x.val x.property) (Finset.mem_attach G ⟨a, ha⟩)).trans
          (le_max_right _ _)))
      · exact hinj₁ ha hb (by
          dsimp only; rw [← take_jtBranchNode a hm₁_le, ← take_jtBranchNode b hm₁_le, heq])

private lemma injOn_jtBranchNode_mono {F : Finset (ℕ → Bool)} {m r : ℕ} (hmr : m ≤ r)
    (hinj : Set.InjOn (fun γ ↦ treeBranchNode γ m) (F : Set (ℕ → Bool))) :
    Set.InjOn (fun γ ↦ treeBranchNode γ r) (F : Set (ℕ → Bool)) := fun a ha b hb heq ↦ by
  dsimp only at heq
  exact hinj ha hb (by dsimp only; rw [← take_jtBranchNode a hmr, ← take_jtBranchNode b hmr, heq])

/-- Bessel-type `ℓ₂` bound: the sum of squares of `jtBranchEval γ f` over any finite branch family
is dominated by `‖f.comp (jtProjGe n)‖ ^ 2` for every level `n`. -/
theorem sum_sq_jtBranchEval_le (F : Finset (ℕ → Bool)) (n : ℕ) (f : StrongDual ℝ (TreeSpace Bool)) :
    ∑ γ ∈ F, (jtBranchEval γ f) ^ 2 ≤ ‖f.comp (jtProjGe n)‖ ^ 2 := by
  classical
  obtain ⟨m, hnm, hinj⟩ := exists_level_injOn F n; let R : ℝ := ∑ γ ∈ F, (jtBranchEval γ f) ^ 2
  have h_eval (r : ℕ) (hr : m ≤ r) :
      ∑ γ ∈ F, jtBranchEval γ f * f (treeBasisVec (treeBranchNode γ r)) ≤
        ‖f.comp (jtProjGe n)‖ * Real.sqrt R := by
    have hinj_r := injOn_jtBranchNode_mono hr hinj
    let x : (TreeSpace Bool) := ∑ γ ∈ F, jtBranchEval γ f • treeBasisVec (treeBranchNode γ r)
    have hproj : jtProjGe n x = x := treeSpace_ext fun u ↦ by
      rw [jtProjGe_apply]; by_cases hu : n ≤ u.length
      · simp [hu]
      · simp only [hu, ↓reduceIte, x, treeSpace_sum_apply]; symm
        exact Finset.sum_eq_zero fun γ _ ↦ by simp [show u ≠ treeBranchNode γ r from fun h ↦ by
          have := congrArg List.length h; rw [length_treeBranchNode] at this; omega]
    have hx_norm : ‖x‖ = Real.sqrt R := by
      let V : Finset (List Bool) := F.image fun γ ↦ treeBranchNode γ r
      have hV_inc : PairwiseIncomparable V := by
        rw [pairwiseIncomparable_def]; intro v hv w hw hne
        have hinc := pairwiseIncomparable_jtLevel r; rw [pairwiseIncomparable_def] at hinc
        obtain ⟨γ₁, _, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨γ₂, _, rfl⟩ := Finset.mem_image.mp hw
        exact hinc _ (mem_jtLevel.mpr (length_treeBranchNode γ₁ r)) _
          (mem_jtLevel.mpr (length_treeBranchNode γ₂ r)) hne
      let c : List Bool → ℝ := fun v ↦
        if h : ∃ γ ∈ F, treeBranchNode γ r = v then jtBranchEval h.choose f else 0
      have hch (γ : ℕ → Bool) (hγ : γ ∈ F) : c (treeBranchNode γ r) = jtBranchEval γ f := by
        have hex : ∃ γ' ∈ F, treeBranchNode γ' r = treeBranchNode γ r := ⟨γ, hγ, rfl⟩
        simp [c, hex, hinj_r hex.choose_spec.1 hγ hex.choose_spec.2]
      have hsq : ‖x‖ ^ 2 = R := by
        rw [show x = ∑ v ∈ V, c v • treeBasisVec v by
          dsimp only [x, V]; rw [Finset.sum_image fun a ha b hb h ↦ hinj_r ha hb h]
          exact Finset.sum_congr rfl fun γ hγ ↦ by rw [hch γ hγ],
          norm_sum_jtBasisVec_of_incomparable hV_inc c]
        dsimp only [V, R]; rw [Finset.sum_image fun a ha b hb h ↦ hinj_r ha hb h]
        exact Finset.sum_congr rfl fun γ hγ ↦ by rw [hch γ hγ]
      rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
    have hfx : (f.comp (jtProjGe n)) x =
        ∑ γ ∈ F, jtBranchEval γ f * f (treeBasisVec (treeBranchNode γ r)) := by
      change f (jtProjGe n x) = _; rw [hproj]; simp [x, map_sum, map_smul, smul_eq_mul]
    rw [← hfx]; exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      (ContinuousLinearMap.le_opNorm _ x).trans_eq (by rw [hx_norm])
  have htend : Tendsto
      (fun r : ℕ ↦ ∑ γ ∈ F,
        jtBranchEval γ f * f (treeBasisVec (treeBranchNode γ r))) atTop (𝓝 R) := by
    rw [show R = ∑ γ ∈ F, jtBranchEval γ f * jtBranchEval γ f from
      Finset.sum_congr rfl fun _ _ ↦ sq _]
    exact tendsto_sum_finset F fun γ _ ↦ (tendsto_jtBranchEval γ f).const_mul _
  have hle := le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨m, h_eval⟩)
  have hsq_R := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ R)
  nlinarith [Real.sqrt_nonneg R, norm_nonneg (f.comp (jtProjGe n))]

/-! ### Section 2: Asymptotic Subtree Dual Norms Along a Branch -/

private lemma norm_jtSubtreeProj_le (v : List Bool) : ‖jtSubtreeProj v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_jtSubtreeProj_apply_le v x

private lemma jtSubtreeProj_idem (v : List Bool) (x : (TreeSpace Bool)) :
    jtSubtreeProj v (jtSubtreeProj v x) = jtSubtreeProj v x :=
  treeSpace_ext fun u ↦ by simp only [jtSubtreeProj_apply]; split_ifs <;> rfl

private lemma norm_comp_jtSubtreeProj_mono {u v : List Bool} (huv : u <+: v)
    (f : StrongDual ℝ (TreeSpace Bool)) :
    ‖f.comp (jtSubtreeProj v)‖ ≤ ‖f.comp (jtSubtreeProj u)‖ := by
  have hcomp : f.comp (jtSubtreeProj v) = (f.comp (jtSubtreeProj u)).comp (jtSubtreeProj v) := by
    ext x; change f (jtSubtreeProj v x) = f (jtSubtreeProj u (jtSubtreeProj v x))
    congr 1; exact treeSpace_ext fun w ↦ by
      simp only [jtSubtreeProj_apply]; by_cases hw : v <+: w <;> simp [hw, fun h ↦ huv.trans h]
  rw [hcomp]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_jtSubtreeProj_le v))

private lemma norm_comp_jtSubtreeProj_branch_antitone (γ : ℕ → Bool)
    (f : StrongDual ℝ (TreeSpace Bool)) :
    Antitone (fun n : ℕ ↦ ‖f.comp (jtSubtreeProj (treeBranchNode γ n))‖) :=
  fun _ _ hmn ↦ norm_comp_jtSubtreeProj_mono ((treeBranchNode_prefix_iff γ).mpr hmn) f

private abbrev jtOffBranch (γ : ℕ → Bool) (k : ℕ) : List Bool := treeBranchNode γ k ++ [!(γ k)]

private lemma length_jtOffBranch (γ : ℕ → Bool) (k : ℕ) : (jtOffBranch γ k).length = k + 1 := by
  simp [length_treeBranchNode]

private lemma jtOffBranch_injective (γ : ℕ → Bool) : Function.Injective (jtOffBranch γ) :=
  fun _ _ h ↦ by simpa [length_jtOffBranch] using congrArg List.length h

private lemma getElem_jtOffBranch_lt (γ : ℕ → Bool) {k i : ℕ} (hi : i < k) :
    (jtOffBranch γ k)[i]'(by rw [length_jtOffBranch]; omega) = γ i := by
  rw [List.getElem_append_left (by rw [length_treeBranchNode]; exact hi), getElem_jtBranchNode γ hi]

private lemma getElem_jtOffBranch_self (γ : ℕ → Bool) (k : ℕ) :
    (jtOffBranch γ k)[k]'(by rw [length_jtOffBranch]; omega) = !(γ k) := by
  rw [List.getElem_append_right (by rw [length_treeBranchNode])]; simp [length_treeBranchNode]

private lemma not_prefix_jtOffBranch_of_ne (γ : ℕ → Bool) {i j : ℕ} (hij : i ≠ j) :
    ¬ (jtOffBranch γ i <+: jtOffBranch γ j) := fun hpre ↦ by
  have hlen := hpre.length_le; rw [length_jtOffBranch, length_jtOffBranch] at hlen
  have hlt : i < j := lt_of_le_of_ne (by omega) hij
  have hget := congrArg (fun l : List Bool ↦ l[i]?) (prefix_iff_take_eq.mp hpre).2
  rw [List.getElem?_take_of_lt (by rw [length_jtOffBranch]; omega),
    List.getElem?_eq_getElem (by rw [length_jtOffBranch]; omega),
    List.getElem?_eq_getElem (by rw [length_jtOffBranch]; omega)] at hget
  have hval := Option.some.inj hget
  rw [getElem_jtOffBranch_lt γ hlt, getElem_jtOffBranch_self γ i] at hval
  cases h : γ i <;> simp [h] at hval

private lemma pairwiseIncomparable_image_jtOffBranch (γ : ℕ → Bool) (I : Finset ℕ) :
    PairwiseIncomparable (I.image (jtOffBranch γ)) := by
  rw [pairwiseIncomparable_def]; intro v hv w hw hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
  exact not_prefix_jtOffBranch_of_ne γ fun h ↦ hne (congrArg _ h)

private lemma isOrderConvex_branch (γ : ℕ → Bool) :
    IsOrderConvex {u : List Bool | u = treeBranchNode γ u.length} := by
  rw [isOrderConvex_def]; intro _ u t _ ht _ hut
  change u = treeBranchNode γ u.length; change t = treeBranchNode γ t.length at ht
  exact (eq_treeBranchNode_of_prefix γ (ht ▸ hut)).1

private lemma jtProj_branch_apply (γ : ℕ → Bool) (x : (TreeSpace Bool)) (u : List Bool) :
    jtProj {w : List Bool | w = treeBranchNode γ w.length} (isOrderConvex_branch γ) x u =
      if u = treeBranchNode γ u.length then x u else 0 := by
  classical
  rw [jtProj_apply]; simp only [Set.mem_ofPred_eq]

private lemma decomp_branch_offBranch (γ : ℕ → Bool) {n m : ℕ} (x : (TreeSpace Bool))
    (hx_pre : ∀ u : List Bool, ¬ (treeBranchNode γ n <+: u) → x u = 0)
    (hx_len : ∀ u : List Bool, m ≤ u.length → x u = 0) :
    x = jtProj {u : List Bool | u = treeBranchNode γ u.length} (isOrderConvex_branch γ) x +
      ∑ k ∈ Finset.Ico n m, jtSubtreeProj (jtOffBranch γ k) x := by
  classical
  apply treeSpace_ext; intro u
  rw [treeSpace_add_apply, jtProj_branch_apply, treeSpace_sum_apply]
  have hzero_of (hxu : x u = 0) : x u = (if u = treeBranchNode γ u.length then x u else 0) +
      ∑ k ∈ Finset.Ico n m, jtSubtreeProj (jtOffBranch γ k) x u := by
    simp only [hxu, ite_self, zero_add]; symm
    exact Finset.sum_eq_zero fun k _ ↦ by rw [jtSubtreeProj_apply, hxu]; split_ifs <;> rfl
  by_cases hpre : treeBranchNode γ n <+: u
  · by_cases hlen : u.length < m
    · by_cases hon : u = treeBranchNode γ u.length
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hon hnot, Finset.sum_eq_zero fun k _ ↦ by
          rw [jtSubtreeProj_apply]; refine ite_eq_right_iff.mpr fun hp ↦ ?_
          rw [hon] at hp; have hle := hp.length_le
          rw [length_jtOffBranch, length_treeBranchNode] at hle
          have hget := congrArg (fun l : List Bool ↦ l[k]?) (prefix_iff_take_eq.mp hp).2
          rw [List.getElem?_take_of_lt (by rw [length_jtOffBranch]; omega),
            List.getElem?_eq_getElem (by rw [length_treeBranchNode]; omega),
            List.getElem?_eq_getElem (by rw [length_jtOffBranch]; omega)] at hget
          have hval := Option.some.inj hget
          rw [getElem_jtBranchNode γ (by omega), getElem_jtOffBranch_self γ k] at hval
          cases h : γ k <;> simp [h] at hval, add_zero]
      · rw [ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hon, zero_add]
        have hex_diff : ∃ i : ℕ, ∃ hi : i < u.length, u[i] ≠ γ i := by
          by_contra hall; push Not at hall
          exact hon <| List.ext_getElem (by simp) fun i hi1 _ ↦
            (hall i hi1).trans (getElem_jtBranchNode γ hi1).symm
        let k := Nat.find hex_diff; obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex_diff
        have hn_le_k : n ≤ k := by
          by_contra hlt; push Not at hlt
          have hget := congrArg (fun l : List Bool ↦ l[k]?) (prefix_iff_take_eq.mp hpre).2
          rw [List.getElem?_take_of_lt (by rw [length_treeBranchNode]; exact hlt),
            List.getElem?_eq_getElem hk_lt,
            List.getElem?_eq_getElem (by rw [length_treeBranchNode]; exact hlt)] at hget
          exact hk_ne ((Option.some.inj hget).trans (getElem_jtBranchNode γ hlt))
        have hbk_pre : jtOffBranch γ k <+: u := by
          rw [prefix_iff_take_eq, length_jtOffBranch]
          refine ⟨by omega, List.ext_getElem (by simp; omega) fun i _ hi2 ↦ ?_⟩
          rw [List.getElem_take]; by_cases hik : i < k
          · rw [getElem_jtOffBranch_lt γ hik]
            by_contra hne; exact Nat.find_min hex_diff hik ⟨lt_trans hik hk_lt, hne⟩
          · obtain rfl : i = k := by rw [length_jtOffBranch] at hi2; omega
            rw [getElem_jtOffBranch_self γ k]; have hk_ne' : u[k]'hk_lt ≠ γ k := hk_ne
            cases hu_k : u[k] <;> cases hγ_k : γ k <;> simp_all
        symm; rw [Finset.sum_eq_single k (fun k' _ hne ↦ by
          simp [show ¬ (jtOffBranch γ k' <+: u) from fun hbk' ↦ by
            rcases prefix_total_of_prefix_same hbk_pre hbk' with h | h
            · exact not_prefix_jtOffBranch_of_ne γ (Ne.symm hne) h
            · exact not_prefix_jtOffBranch_of_ne γ hne h])
          (fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨hn_le_k, lt_trans hk_lt hlen⟩) hnot)]
        simp [hbk_pre]
    · exact hzero_of (hx_len u (not_lt.mp hlen))
  · exact hzero_of (hx_pre u hpre)

private lemma norm_sum_zeroSum_branchBlocks_le (γ : ℕ → Bool) (M : ℕ) (a b : Fin M → ℕ)
    (y : Fin M → (TreeSpace Bool)) (hab : ∀ r : Fin M, a r ≤ b r)
    (hsep : ∀ r₁ r₂ : Fin M, r₁ < r₂ → b r₁ < a r₂)
    (hsupp : ∀ r : Fin M, ∀ u : List Bool,
      (∀ k : ℕ, a r ≤ k → k ≤ b r → u ≠ treeBranchNode γ k) → y r u = 0)
    (hzero : ∀ r : Fin M, ∑ k ∈ Finset.Icc (a r) (b r), y r (treeBranchNode γ k) = 0)
    (hnorm : ∀ r : Fin M, ‖y r‖ ≤ 2) :
    ‖∑ r : Fin M, y r‖ ≤ Real.sqrt (8 * (M : ℝ)) := by
  classical
  let z : (TreeSpace Bool) := ∑ r : Fin M, y r
  rw [norm_treeSpace_le_iff]; intro F hseg hdisj; rw [treeSegmentSqSum_apply]
  refine Real.sqrt_le_sqrt ?_
  have hseg_le (S : Finset (List Bool)) (hS : S ∈ F) :
      (∑ u ∈ S, z u) ^ 2 ≤ 2 * ∑ r : Fin M, (∑ u ∈ S, y r u) ^ 2 := by
    let R : Finset (Fin M) := Finset.univ.filter fun r ↦ ∑ u ∈ S, y r u ≠ 0
    have hR_card : R.card ≤ 2 := by
      by_cases hne : ∃ i : ℕ, treeBranchNode γ i ∈ S
      · obtain ⟨p, q, _, hIcc⟩ := exists_Icc_branch_mem_segment γ (hseg S hS) hne
        have hR_sub : R ⊆ (Finset.univ.filter fun r ↦ a r ≤ p ∧ p ≤ b r) ∪
            (Finset.univ.filter fun r ↦ a r ≤ q ∧ q ≤ b r) := fun r hr ↦ by
          have hr_ne : ∑ u ∈ S, y r u ≠ 0 := (Finset.mem_filter.mp hr).2
          by_contra hnot
          have h1 : ¬ (a r ≤ p ∧ p ≤ b r) := fun h ↦
            hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))
          have h2 : ¬ (a r ≤ q ∧ q ≤ b r) := fun h ↦
            hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))
          have hle := hab r
          by_cases hinside : p ≤ a r ∧ b r ≤ q
          · apply hr_ne; rw [← Finset.sum_subset (s₁ := (Finset.Icc (a r) (b r)).image
              (treeBranchNode γ)) (fun u hu ↦ by
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu; rw [Finset.mem_Icc] at hk
                exact (hIcc k).mpr ⟨le_trans hinside.1 hk.1, le_trans hk.2 hinside.2⟩)]
            · rw [Finset.sum_image fun _ _ _ _ h ↦ treeBranchNode_injective γ h]; exact hzero r
            · intro u _ hunot; exact hsupp r u fun k hak hkb hu_eq ↦
                hunot (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hak, hkb⟩, hu_eq.symm⟩)
          · apply hr_ne; refine Finset.sum_eq_zero fun u hu ↦ hsupp r u fun k hak hkb hu_eq ↦ ?_
            have := (hIcc k).mp (hu_eq ▸ hu); omega
        exact (Finset.card_le_card hR_sub).trans <| (Finset.card_union_le _ _).trans <|
          add_le_add (card_filter_interval_le_one hsep p) (card_filter_interval_le_one hsep q)
      · push Not at hne
        have hR0 : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦
          (Finset.mem_filter.mp hr).2 <|
            Finset.sum_eq_zero fun u hu ↦ hsupp r u fun k _ _ hu_eq ↦ hne k (hu_eq ▸ hu)
        simp [hR0]
    rw [show ∑ u ∈ S, z u = ∑ r ∈ R, ∑ u ∈ S, y r u by
      simp_rw [z, treeSpace_sum_apply, Finset.sum_comm (s := S)]
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      intro r _ hr; by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (fun r ↦ ∑ u ∈ S, y r u)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hR_real : (R.card : ℝ) ≤ 2 := by exact_mod_cast hR_card
    have hsub_le : ∑ r ∈ R, (∑ u ∈ S, y r u) ^ 2 ≤ ∑ r : Fin M, (∑ u ∈ S, y r u) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact hcs.trans <| (mul_le_mul_of_nonneg_right hR_real
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (by linarith)
  calc ∑ S ∈ F, (∑ u ∈ S, z u) ^ 2
      ≤ ∑ S ∈ F, 2 * ∑ r : Fin M, (∑ u ∈ S, y r u) ^ 2 := Finset.sum_le_sum hseg_le
    _ = 2 * ∑ r : Fin M, ∑ S ∈ F, (∑ u ∈ S, y r u) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ r : Fin M, ‖y r‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ ↦ sum_sq_segment_le_norm_sq (y r) F hseg hdisj) (by norm_num)
    _ ≤ 2 * ∑ _r : Fin M, (4 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
        have := hnorm r; nlinarith [norm_nonneg (y r)]) (by norm_num)
    _ = 8 * (M : ℝ) := by simp; ring

private lemma exists_finSupp_subtree_approx (h : StrongDual ℝ (TreeSpace Bool)) (v : List Bool) :
    ∃ m : ℕ, ∃ y : (TreeSpace Bool), ‖y‖ ≤ 1 ∧ (∀ u : List Bool, ¬ (v <+: u) → y u = 0) ∧
      (∀ u : List Bool, m ≤ u.length → y u = 0) ∧
      (3 / 4 : ℝ) * ‖h.comp (jtSubtreeProj v)‖ ≤ h y := by
  let g := h.comp (jtSubtreeProj v); by_cases hg0 : ‖g‖ = 0
  · exact ⟨1, 0, by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp [g, hg0]⟩
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    let g₁ : StrongDual ℝ (TreeSpace Bool) := ‖g‖⁻¹ • g
    have hg₁_norm : ‖g₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
    obtain ⟨m, _, u, hu_norm, hu_supp, hgu⟩ :=
      exists_finSupp_norm_one_approx g₁ hg₁_norm (η := 1 / 4) (by norm_num)
    refine ⟨m, jtSubtreeProj v u, (norm_jtSubtreeProj_apply_le v u).trans_eq hu_norm,
      fun w hw ↦ by simp [hw],
      fun w hw ↦ by rw [jtSubtreeProj_apply, hu_supp w hw]; split_ifs <;> rfl, ?_⟩
    have hgu' : (3 / 4 : ℝ) ≤ ‖g‖⁻¹ * g u := by
      have : g₁ u = ‖g‖⁻¹ * g u := by simp [g₁, smul_eq_mul]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgu' hg_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul] at hmul; simpa [g, mul_comm] using hmul

private lemma tendsto_norm_comp_jtSubtreeProj_branch_of_eval_eq_zero (γ : ℕ → Bool)
    (h : StrongDual ℝ (TreeSpace Bool)) (h0 : jtBranchEval γ h = 0) :
    Tendsto (fun n : ℕ ↦ ‖h.comp (jtSubtreeProj (treeBranchNode γ n))‖) atTop (𝓝 0) := by
  classical
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hge_all (n : ℕ) : ε ≤ ‖h.comp (jtSubtreeProj (treeBranchNode γ n))‖ := by
    obtain ⟨m, hnm, hm⟩ := hbad n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (norm_comp_jtSubtreeProj_branch_antitone γ h hnm)
  let c : ℕ → ℝ := fun k ↦ ‖h.comp (jtSubtreeProj (jtOffBranch γ k))‖ ^ 2
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, c k
  have hS_mono : Monotone S := fun _ _ hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ sq_nonneg _
  have hS_bdd : BddAbove (Set.range S) := ⟨‖h‖ ^ 2, by
    rintro _ ⟨m, rfl⟩; have hle := sum_sq_norm_comp_jtSubtreeProj_le
      (pairwiseIncomparable_image_jtOffBranch γ (Finset.range m)) h
    rwa [Finset.sum_image fun _ _ _ _ heq ↦ jtOffBranch_injective γ heq] at hle⟩
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (tendsto_atTop_ciSup hS_mono hS_bdd).cauchySeq
    ((ε / 4) ^ 2) (by positivity)
  have htail (n m : ℕ) (hNn : N₀ ≤ n) (hnm : n ≤ m) : ∑ k ∈ Finset.Ico n m, c k ≤ (ε / 4) ^ 2 := by
    rw [show ∑ k ∈ Finset.Ico n m, c k = S m - S n by
      dsimp only [S]; rw [← Finset.sum_range_add_sum_Ico c hnm, add_sub_cancel_left]]
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using (hN₀ m (hNn.trans hnm) n hNn).le)
  have hblock (n : ℕ) (hNn : N₀ ≤ n) :
      ∃ b : ℕ, n ≤ b ∧ ∃ y : (TreeSpace Bool), ‖y‖ ≤ 2 ∧
        (∀ u : List Bool, (∀ k : ℕ, n ≤ k → k ≤ b → u ≠ treeBranchNode γ k) → y u = 0) ∧
        (∑ k ∈ Finset.Icc n b, y (treeBranchNode γ k) = 0) ∧ ε / 4 ≤ h y := by
    obtain ⟨m₁, x, hx_norm, hx_pre, hx_len, hfx⟩ :=
      exists_finSupp_subtree_approx h (treeBranchNode γ n)
    let m := max m₁ (n + 1)
    have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
    have hx_len' (u : List Bool) (hu : m ≤ u.length) : x u = 0 :=
      hx_len u ((le_max_left _ _).trans hu)
    let Pγ := jtProj {u : List Bool | u = treeBranchNode γ u.length} (isOrderConvex_branch γ)
    have hdecomp := decomp_branch_offBranch γ (n := n) (m := m) x hx_pre hx_len'
    have hoff_bound : |h (∑ k ∈ Finset.Ico n m, jtSubtreeProj (jtOffBranch γ k) x)| ≤ ε / 4 := by
      rw [map_sum]
      have h1 : |∑ k ∈ Finset.Ico n m, h (jtSubtreeProj (jtOffBranch γ k) x)| ≤
          ∑ k ∈ Finset.Ico n m,
            ‖h.comp (jtSubtreeProj (jtOffBranch γ k))‖ * ‖jtSubtreeProj (jtOffBranch γ k) x‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
          have hid : h (jtSubtreeProj (jtOffBranch γ k) x) =
              (h.comp (jtSubtreeProj (jtOffBranch γ k))) (jtSubtreeProj (jtOffBranch γ k) x) := by
            change h _ = h (jtSubtreeProj _ (jtSubtreeProj _ x)); rw [jtSubtreeProj_idem]
          rw [hid]; simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (h.comp (jtSubtreeProj (jtOffBranch γ k))) _
      have hsum_x : ∑ k ∈ Finset.Ico n m, ‖jtSubtreeProj (jtOffBranch γ k) x‖ ^ 2 ≤ 1 := by
        have hle := sum_sq_norm_jtSubtreeProj_le
          (pairwiseIncomparable_image_jtOffBranch γ (Finset.Ico n m)) x
        rw [Finset.sum_image fun _ _ _ _ heq ↦ jtOffBranch_injective γ heq] at hle
        exact hle.trans (by nlinarith [norm_nonneg x])
      have h2 := Real.sqrt_le_sqrt <| (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico n m)
        (fun k ↦ ‖h.comp (jtSubtreeProj (jtOffBranch γ k))‖)
        (fun k ↦ ‖jtSubtreeProj (jtOffBranch γ k) x‖)).trans <|
        (mul_le_mul (htail n m hNn hnm.le) hsum_x
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_sq (by positivity)] at h2
      exact h1.trans h2
    let y₀ : (TreeSpace Bool) := Pγ x
    have hy₀_norm : ‖y₀‖ ≤ 1 := (norm_jtProj_apply_le _ _ x).trans hx_norm
    have hy₀_supp (u : List Bool) (hu : ∀ k : ℕ, n ≤ k → k < m → u ≠ treeBranchNode γ k) :
        y₀ u = 0 := by
      rw [jtProj_branch_apply]; by_cases hon : u = treeBranchNode γ u.length
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hon hnot]
        by_cases hlt : u.length < n
        · exact hx_pre u fun hp ↦ by have := hp.length_le; rw [length_treeBranchNode] at this; omega
        · by_cases hge : m ≤ u.length
          · exact hx_len' u hge
          · exact absurd hon (hu u.length (not_lt.mp hlt) (not_le.mp hge))
      · exact ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hon
    have hfy₀ : ε / 2 ≤ h y₀ := by
      have heq : h x = h y₀ + h (∑ k ∈ Finset.Ico n m, jtSubtreeProj (jtOffBranch γ k) x) := by
        conv_lhs => rw [hdecomp]
        exact map_add h _ _
      have := hge_all n; linarith [(abs_le.mp hoff_bound).2]
    let s : ℝ := ∑ k ∈ Finset.Ico n m, y₀ (treeBranchNode γ k)
    have hs_abs : |s| ≤ 1 := by
      have hIco_eq : Finset.Ico n m = Finset.Icc n (m - 1) := by ext k; simp; omega
      rw [show s = ∑ u ∈ (Finset.Icc n (m - 1)).image (treeBranchNode γ), y₀ u by
        rw [Finset.sum_image fun _ _ _ _ heq ↦ treeBranchNode_injective γ heq, ← hIco_eq]]
      exact (abs_segmentSum_le_norm_treeSpace y₀
        (isTreeSegment_branchIcc γ (by omega))).trans hy₀_norm
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_jtBranchEval γ h) (ε / 4) (by positivity)
    let b := max m M₁; have hmb : m ≤ b := le_max_left _ _
    have hhb : |h (treeBasisVec (treeBranchNode γ b))| ≤ ε / 4 := by
      simpa [h0, Real.dist_eq] using (hM₁ b (le_max_right _ _)).le
    let y : (TreeSpace Bool) := y₀ - s • treeBasisVec (treeBranchNode γ b)
    refine ⟨b, hnm.le.trans hmb, y, ?_, ?_, ?_, ?_⟩
    · have := norm_sub_le y₀ (s • treeBasisVec (treeBranchNode γ b))
      rw [norm_smul, Real.norm_eq_abs, norm_treeBasisVec, mul_one] at this; linarith
    · intro u hu; rw [treeSpace_sub_apply, treeSpace_smul_apply, treeBasisVec_apply]
      simp [hy₀_supp u fun k hnk hkm ↦ hu k hnk (hkm.le.trans hmb), hu b (hnm.le.trans hmb) le_rfl]
    · simp only [y, treeSpace_sub_apply, treeSpace_smul_apply, treeBasisVec_apply,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ k ∈ Finset.Icc n b, y₀ (treeBranchNode γ k) = s from (Finset.sum_subset
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
          (Finset.mem_Ico.mp hk).2.le.trans hmb⟩) fun k hk hnot ↦ by
          rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico] at hnot
          exact hy₀_supp (treeBranchNode γ k) fun j hnj hjm heq ↦ by
            have := treeBranchNode_injective γ heq; omega).symm,
        show ∑ k ∈ Finset.Icc n b,
          (if treeBranchNode γ k = treeBranchNode γ b then (1 : ℝ) else 0) = 1 by
          rw [Finset.sum_eq_single b (fun k _ hne ↦ by simp [show treeBranchNode γ k ≠
            treeBranchNode γ b from fun heq ↦ hne (treeBranchNode_injective γ heq)])
            (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hnm.le.trans hmb, le_rfl⟩) hnot)]; simp,
        mul_one, sub_self]
    · rw [map_sub, map_smul, smul_eq_mul]
      have hprod : |s * h (treeBasisVec (treeBranchNode γ b))| ≤ ε / 4 := by
        rw [abs_mul]; exact (mul_le_mul hs_abs hhb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [(abs_le.mp hprod).2]
  choose nextB hnext_le nextY hnext_norm hnext_supp hnext_zero hnext_val using hblock
  let step : ℕ → {p : ℕ × ℕ // N₀ ≤ p.1 ∧ p.1 ≤ p.2} :=
    Nat.rec ⟨(N₀, nextB N₀ le_rfl), le_rfl, hnext_le N₀ le_rfl⟩ fun _ s ↦
      have hge : N₀ ≤ s.val.2 + 1 := le_trans s.property.1 (le_trans s.property.2 (Nat.le_succ _))
      ⟨(s.val.2 + 1, nextB (s.val.2 + 1) hge), hge, hnext_le (s.val.2 + 1) hge⟩
  have hstep_sep : ∀ i j : ℕ, i < j → (step i).val.2 < (step j).val.1 := fun i j hij ↦ by
    induction hij with | refl => exact Nat.lt_succ_self _ | @step j _ ih =>
      exact lt_trans ih (lt_of_le_of_lt (step j).property.2 (Nat.lt_succ_self _))
  refine false_of_linear_le_sqrt (by positivity : 0 < ε / 4) (norm_nonneg h)
    (by norm_num : (0 : ℝ) < 8) fun M ↦ ?_
  let aF : Fin M → ℕ := fun r ↦ (step r.val).val.1; let bF : Fin M → ℕ := fun r ↦ (step r.val).val.2
  have ha_ge (r : Fin M) : N₀ ≤ aF r := (step r.val).property.1
  have hb_eq (r : Fin M) : bF r = nextB (aF r) (ha_ge r) := by
    cases hr : r.val <;> simp [aF, bF, step, hr]
  let yF : Fin M → (TreeSpace Bool) := fun r ↦ nextY (aF r) (ha_ge r)
  have hz_norm : ‖∑ r : Fin M, yF r‖ ≤ Real.sqrt (8 * (M : ℝ)) :=
    norm_sum_zeroSum_branchBlocks_le γ M aF bF yF
      (fun r ↦ (step r.val).property.2) (fun r₁ r₂ hlt ↦ hstep_sep r₁.val r₂.val hlt)
      (fun r u hu ↦ hnext_supp (aF r) (ha_ge r) u fun k hk1 hk2 ↦ hu k hk1 (hb_eq r ▸ hk2))
      (fun r ↦ by rw [hb_eq r]; exact hnext_zero (aF r) (ha_ge r))
      (fun r ↦ hnext_norm (aF r) (ha_ge r))
  have hhz_lb : (M : ℝ) * (ε / 4) ≤ h (∑ r : Fin M, yF r) := by
    rw [map_sum]; exact (by simp : (M : ℝ) * (ε / 4) = ∑ _r : Fin M, (ε / 4)).trans_le
      (Finset.sum_le_sum fun r _ ↦ hnext_val (aF r) (ha_ge r))
  exact hhz_lb.trans <| (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
    (ContinuousLinearMap.le_opNorm h _).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg h))

private lemma norm_jtBranchFunctional_comp_jtSubtreeProj (γ : ℕ → Bool) (n : ℕ) :
    ‖(treeBranchFunctional γ).comp (jtSubtreeProj (treeBranchNode γ n))‖ = 1 := by
  refine le_antisymm ((ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    rw [norm_treeBranchFunctional, one_mul]; exact norm_jtSubtreeProj_le _) ?_
  have h := ContinuousLinearMap.le_opNorm
    ((treeBranchFunctional γ).comp (jtSubtreeProj (treeBranchNode γ n)))
    (treeBasisVec (treeBranchNode γ n))
  have hproj : jtSubtreeProj (treeBranchNode γ n) (treeBasisVec (treeBranchNode γ n)) =
      treeBasisVec (treeBranchNode γ n) := treeSpace_ext fun u ↦ by
    simp only [jtSubtreeProj_apply, treeBasisVec_apply]
    by_cases h2 : u = treeBranchNode γ n
    · subst h2; simp
    · simp [h2]
  have hval : treeBranchFunctional γ (treeBasisVec (treeBranchNode γ n)) = 1 := by
    rw [treeBranchFunctional_treeBasisVec, length_treeBranchNode, jtBranchNode_eq]; simp
  change ‖treeBranchFunctional γ (jtSubtreeProj (treeBranchNode γ n)
    (treeBasisVec (treeBranchNode γ n)))‖ ≤ _ at h
  rwa [hproj, hval, norm_one, norm_treeBasisVec, mul_one] at h

/-- Along every infinite branch `γ`, the subtree dual norms
`‖f.comp (jtSubtreeProj (treeBranchNode γ n))‖` converge to `|jtBranchEval γ f|`. -/
theorem tendsto_norm_comp_jtSubtreeProj_branch (γ : ℕ → Bool) (f : StrongDual ℝ (TreeSpace Bool)) :
    Tendsto (fun n : ℕ ↦ ‖f.comp (jtSubtreeProj (treeBranchNode γ n))‖) atTop
      (𝓝 |jtBranchEval γ f|) := by
  classical
  let c : ℝ := jtBranchEval γ f; let h : StrongDual ℝ (TreeSpace Bool) :=
    f - c • treeBranchFunctional γ
  have hh_tend := tendsto_norm_comp_jtSubtreeProj_branch_of_eval_eq_zero γ h (by simp [h, c])
  rw [Metric.tendsto_atTop] at hh_tend ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hh_tend ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  have hfn : ‖h.comp (jtSubtreeProj (treeBranchNode γ n))‖ < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  have hnorm_c : ‖(c • treeBranchFunctional γ).comp (jtSubtreeProj (treeBranchNode γ n))‖ =
    |c| := by
    have heq : (c • treeBranchFunctional γ).comp (jtSubtreeProj (treeBranchNode γ n)) =
        c • ((treeBranchFunctional γ).comp (jtSubtreeProj (treeBranchNode γ n))) := by ext x; simp
    rw [heq, norm_smul, Real.norm_eq_abs, norm_jtBranchFunctional_comp_jtSubtreeProj, mul_one]
  have hsub_eq : f.comp (jtSubtreeProj (treeBranchNode γ n)) -
      (c • treeBranchFunctional γ).comp (jtSubtreeProj (treeBranchNode γ n)) =
      h.comp (jtSubtreeProj (treeBranchNode γ n)) := by ext x; simp [h]
  rw [Real.dist_eq, ← hnorm_c]; exact (abs_norm_sub_norm_le _ _).trans_lt (by rwa [hsub_eq])

/-! ### Section 3: König's Lemma and Lindenstrauss–Stegall Tail Approximation -/

private lemma konig_listBool {P : List Bool → Prop}
    (hdown : ∀ u v : List Bool, u <+: v → P v → P u)
    (hlevel : ∀ n : ℕ, ∃ v : List Bool, v.length = n ∧ P v) :
    ∃ γ : ℕ → Bool, ∀ n : ℕ, P (treeBranchNode γ n) := by
  classical
  let Ext : List Bool → Prop := fun v ↦
    ∀ k : ℕ, ∃ w : List Bool, v <+: w ∧ w.length = v.length + k ∧ P w
  have hExt_step (v : List Bool) (hv : Ext v) : Ext (v ++ [false]) ∨ Ext (v ++ [true]) := by
    by_contra hnot; simp only [Ext] at hnot; push Not at hnot
    obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩ := hnot
    obtain ⟨w, hvw, hwlen, hwP⟩ := hv (max k₀ k₁ + 1); have hlt : v.length < w.length := by omega
    have hchild : v ++ [w[v.length]'hlt] <+: w := by
      rw [prefix_iff_take_eq]
      refine ⟨by simp; omega, List.ext_getElem (by simp; omega) fun i _ hi2 ↦ ?_⟩
      rw [List.getElem_take]; by_cases hi : i < v.length
      · rw [List.getElem_append_left hi]
        have hget := congrArg (fun l : List Bool ↦ l[i]?) (prefix_iff_take_eq.mp hvw).2
        rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (lt_trans hi hlt),
          List.getElem?_eq_getElem hi] at hget
        exact Option.some.inj hget
      · obtain rfl : i = v.length := by simp at hi2; omega
        rw [List.getElem_append_right le_rfl]; simp
    have hkill (b : Bool) (kb : ℕ) (hkb : ∀ w' : List Bool, v ++ [b] <+: w' →
        w'.length = (v ++ [b]).length + kb → ¬ P w') (hb : w[v.length]'hlt = b)
        (hkle : kb ≤ max k₀ k₁) : False := by
      rw [hb] at hchild; let w' := w.take ((v ++ [b]).length + kb)
      have hw'_len : w'.length = (v ++ [b]).length + kb := by simp [w']; omega
      exact hkb w' (prefix_of_prefix_of_length_le hchild (List.take_prefix _ w)
        (by rw [hw'_len]; omega)) hw'_len (hdown w' w (List.take_prefix _ w) hwP)
    cases hwv : w[v.length]'hlt
    · exact hkill false k₀ hk₀ hwv (le_max_left _ _)
    · exact hkill true k₁ hk₁ hwv (le_max_right _ _)
  let pick (v : List Bool) : Bool := if Ext (v ++ [false]) then false else true
  let node : ℕ → List Bool := Nat.rec [] fun _ v ↦ v ++ [pick v]
  let γ : ℕ → Bool := fun n ↦ pick (node n)
  have hnode_eq (n : ℕ) : node n = treeBranchNode γ n := by
    induction n with | zero => simp [node, jtBranchNode_eq] | succ n ih =>
      change node n ++ [pick (node n)] = treeBranchNode γ (n + 1); rw [jtBranchNode_succ]; congr 1
  have hnode_ext (n : ℕ) : Ext (node n) := by
    induction n with
    | zero => intro k; obtain ⟨w, hl, hP⟩ := hlevel k
              exact ⟨w, List.nil_prefix, by simpa [node] using hl, hP⟩
    | succ n ih =>
        change Ext (node n ++ [pick (node n)])
        by_cases h0 : Ext (node n ++ [false])
        · simp [pick, h0]
        · rcases hExt_step (node n) ih with h | h
          · exact absurd h h0
          · simp [pick, h0, h]
  refine ⟨γ, fun n ↦ ?_⟩
  obtain ⟨w, ⟨r, hr⟩, hwlen, hwP⟩ := hnode_ext n 0
  have hrl := congrArg List.length hr; simp only [List.length_append, add_zero] at hrl hwlen
  have heq : node n = w := by
    simpa [List.eq_nil_of_length_eq_zero (by omega : r.length = 0)] using hr
  rwa [← hnode_eq n, heq]

private lemma exists_level_norm_comp_jtSubtreeProj_lt (h : StrongDual ℝ (TreeSpace Bool))
    {δ : ℝ} (hδ : ∀ γ : ℕ → Bool, |jtBranchEval γ h| < δ) :
    ∃ N : ℕ, ∀ v ∈ jtLevel N, ‖h.comp (jtSubtreeProj v)‖ < δ := by
  by_contra hnot; push Not at hnot
  obtain ⟨γ, hγ⟩ := konig_listBool (P := fun v ↦ δ ≤ ‖h.comp (jtSubtreeProj v)‖)
    (fun _ _ huv hv ↦ hv.trans (norm_comp_jtSubtreeProj_mono huv h))
    (fun n ↦ by obtain ⟨v, hv, hge⟩ := hnot n; exact ⟨v, mem_jtLevel.mp hv, hge⟩)
  exact not_le.mpr (hδ γ)
    (ge_of_tendsto (tendsto_norm_comp_jtSubtreeProj_branch γ h) (Filter.Eventually.of_forall hγ))

private def jtBranchSqSup (h : StrongDual ℝ (TreeSpace Bool)) : ℝ :=
  sSup {r : ℝ | ∃ F : Finset (ℕ → Bool), r = ∑ γ ∈ F, (jtBranchEval γ h) ^ 2}

private lemma jtBranchSqSup_nonempty (h : StrongDual ℝ (TreeSpace Bool)) :
    {r : ℝ | ∃ F : Finset (ℕ → Bool), r = ∑ γ ∈ F, (jtBranchEval γ h) ^ 2}.Nonempty :=
  ⟨0, ∅, by simp⟩

private lemma sum_sq_le_jtBranchSqSup (F : Finset (ℕ → Bool)) (h : StrongDual ℝ (TreeSpace Bool)) :
    ∑ γ ∈ F, (jtBranchEval γ h) ^ 2 ≤ jtBranchSqSup h :=
  le_csSup ⟨‖h.comp (jtProjGe 0)‖ ^ 2, by rintro _ ⟨G, rfl⟩; exact sum_sq_jtBranchEval_le G 0 h⟩
    ⟨F, rfl⟩

private lemma jtBranchEval_sub_finset_sum (h : StrongDual ℝ (TreeSpace Bool))
    (F : Finset (ℕ → Bool)) (γ : ℕ → Bool) [Decidable (γ ∈ F)] :
    jtBranchEval γ (h - ∑ γ' ∈ F, jtBranchEval γ' h • treeBranchFunctional γ') =
      if γ ∈ F then 0 else jtBranchEval γ h := by
  classical
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, jtBranchEval_jtBranchFunctional]
  by_cases hγ : γ ∈ F
  · rw [Finset.sum_eq_single γ (fun _ _ hne ↦ by simp [Ne.symm hne]) (fun hnot ↦ absurd hγ hnot)]
    simp [hγ]
  · rw [Finset.sum_eq_zero fun γ' hγ' ↦ by simp [show γ ≠ γ' from fun heq ↦ hγ (heq ▸ hγ')]]
    simp [hγ]

private lemma jtBranchFunctional_comp_jtSubtreeProj_eq_zero {γ : ℕ → Bool} {v : List Bool}
    (hne : v ≠ treeBranchNode γ v.length) :
    (treeBranchFunctional γ).comp (jtSubtreeProj v) = 0 := by
  ext x; change treeBranchFunctional γ (jtSubtreeProj v x) = 0
  refine tendsto_nhds_unique (tendsto_treeBranchFunctional γ (jtSubtreeProj v x))
    (tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [jtSubtreeProj_apply, ← jtBranchNode_eq]
  simp [show ¬ (v <+: treeBranchNode γ k) from fun hp ↦ hne (eq_treeBranchNode_of_prefix γ hp).1]

private lemma exists_band_vector (h : StrongDual ℝ (TreeSpace Bool)) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ n : ℕ, jtBranchSqSup h + Δ ^ 2 ≤ ‖h.comp (jtProjGe n)‖ ^ 2)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n m' : ℕ, m ≤ n ∧ n < m' ∧ ∃ x : (TreeSpace Bool), ‖x‖ ≤ 1 ∧
      (∀ u : List Bool, (u.length < n ∨ m' ≤ u.length) → x u = 0) ∧
      Δ / 2 ≤ h x ∧ ∀ T : Finset (List Bool), IsTreeSegment T → |∑ u ∈ T, x u| ≤ ε := by
  classical
  let S := jtBranchSqSup h
  obtain ⟨_, ⟨F, rfl⟩, hF_gt⟩ := exists_lt_of_lt_csSup (jtBranchSqSup_nonempty h)
    (sub_lt_self S (by positivity : 0 < (Δ * ε / 4) ^ 2))
  let h' : StrongDual ℝ (TreeSpace Bool) := h - ∑ γ ∈ F, jtBranchEval γ h • treeBranchFunctional γ
  have hh'_eval (γ : ℕ → Bool) : |jtBranchEval γ h'| < Δ * ε / 4 := by
    rw [jtBranchEval_sub_finset_sum]
    by_cases hγ : γ ∈ F
    · simp only [hγ, ↓reduceIte, abs_zero]; positivity
    · simp only [hγ, ↓reduceIte]
      have hins := sum_sq_le_jtBranchSqSup (insert γ F) h; rw [Finset.sum_insert hγ] at hins
      have := Real.sqrt_lt_sqrt (sq_nonneg _)
        (by linarith : (jtBranchEval γ h) ^ 2 < (Δ * ε / 4) ^ 2)
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  obtain ⟨N₁, hN₁⟩ := exists_level_norm_comp_jtSubtreeProj_lt h' hh'_eval
  obtain ⟨N₂, _, hN₂⟩ := exists_level_injOn F 0
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (tendsto_sum_finset F fun γ _ ↦ by
    simpa [Function.comp_def, sq_abs] using ((continuous_pow 2).continuousAt.tendsto).comp
      (tendsto_norm_comp_jtSubtreeProj_branch γ h)) (Δ ^ 2 / 4) (by positivity)
  let n := max m (max N₁ (max N₂ N₃))
  have hN₁_le : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hN₂_le : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN₃_le : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hinj_n := injOn_jtBranchNode_mono hN₂_le hN₂
  let B : Finset (List Bool) := F.image fun γ ↦ treeBranchNode γ n
  let G : Finset (List Bool) := jtLevel n \ B
  have hB_sub : B ⊆ jtLevel n := fun _ hv ↦ by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hv; exact mem_jtLevel.mpr (length_treeBranchNode γ n)
  have hG_inc : PairwiseIncomparable G := by
    rw [pairwiseIncomparable_def]; intro v hv w hw hne
    have hinc := pairwiseIncomparable_jtLevel n; rw [pairwiseIncomparable_def] at hinc
    exact hinc v (Finset.sdiff_subset hv) w (Finset.sdiff_subset hw) hne
  have hG_sum_lb : 3 * Δ ^ 2 / 4 ≤ ∑ v ∈ G, ‖h.comp (jtSubtreeProj v)‖ ^ 2 := by
    have hB_sum : ∑ v ∈ B, ‖h.comp (jtSubtreeProj v)‖ ^ 2 ≤ S + Δ ^ 2 / 4 := by
      rw [Finset.sum_image fun a ha b hb heq ↦ hinj_n ha hb heq]
      have hd := (hN₃ n hN₃_le).le; rw [Real.dist_eq] at hd
      linarith [(abs_le.mp hd).2, sum_sq_le_jtBranchSqSup F h]
    have hsplit : ∑ v ∈ G, ‖h.comp (jtSubtreeProj v)‖ ^ 2 +
        ∑ v ∈ B, ‖h.comp (jtSubtreeProj v)‖ ^ 2 = ‖h.comp (jtProjGe n)‖ ^ 2 := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB_sub,
        norm_comp_jtProjGe_sq n h]
    linarith [hgap n]
  have hG_norm_lt (v : List Bool) (hv : v ∈ G) : ‖h.comp (jtSubtreeProj v)‖ < Δ * ε / 4 := by
    have hv_lvl : v.length = n := mem_jtLevel.mp (Finset.mem_sdiff.mp hv).1
    have heq : h.comp (jtSubtreeProj v) = h'.comp (jtSubtreeProj v) := by
      have hsub : h'.comp (jtSubtreeProj v) = h.comp (jtSubtreeProj v) -
          ∑ γ ∈ F, jtBranchEval γ h • ((treeBranchFunctional γ).comp (jtSubtreeProj v)) := by
        ext w; simp [h']
      rw [hsub, Finset.sum_eq_zero fun γ hγ ↦ by
        rw [jtBranchFunctional_comp_jtSubtreeProj_eq_zero (fun heq' ↦ (Finset.mem_sdiff.mp hv).2 <|
          Finset.mem_image.mpr ⟨γ, hγ, by rw [← hv_lvl, ← heq']⟩), smul_zero], sub_zero]
    rw [heq]; exact (norm_comp_jtSubtreeProj_mono (List.take_prefix N₁ v) h').trans_lt
      (hN₁ _ (mem_jtLevel.mpr (List.length_take_of_le (by omega))))
  let D : ℝ := Real.sqrt (∑ v ∈ G, ‖h.comp (jtSubtreeProj v)‖ ^ 2)
  have hD_sq : D ^ 2 = ∑ v ∈ G, ‖h.comp (jtSubtreeProj v)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hD_ge : (2 / 3 : ℝ) * Δ ≤ D := by
    have := Real.sqrt_le_sqrt (by nlinarith : ((2 / 3 : ℝ) * Δ) ^ 2 ≤ D ^ 2)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at this
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  choose mv yv hyv_norm hyv_pre hyv_len hyv_val using fun v : List Bool ↦
    exists_finSupp_subtree_approx h v
  let m' := max (n + 1) (G.sup mv)
  let x : (TreeSpace Bool) := ∑ v ∈ G, (‖h.comp (jtSubtreeProj v)‖ / D) • yv v
  refine ⟨n, m', le_max_left _ _, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
    x, ?_, ?_, ?_, ?_⟩
  · have hx_sq : ‖x‖ ^ 2 ≤ 1 := by
      rw [norm_sum_of_support_subtree hG_inc (fun v ↦ (‖h.comp (jtSubtreeProj v)‖ / D) • yv v)
        (fun v _ u hnot ↦ by simp [hyv_pre v u hnot])]
      calc ∑ v ∈ G, ‖(‖h.comp (jtSubtreeProj v)‖ / D) • yv v‖ ^ 2
          ≤ ∑ v ∈ G, (‖h.comp (jtSubtreeProj v)‖ / D) ^ 2 := Finset.sum_le_sum fun v _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hD_pos.le)]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hD_pos.le) (hyv_norm v)) 2
        _ = 1 := by
            simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, ← hD_sq]
            exact mul_inv_cancel₀ (pow_ne_zero 2 hD_pos.ne')
    have := Real.sqrt_le_sqrt hx_sq; rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_one] at this
  · intro u hu; rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_; rw [treeSpace_smul_apply]
    rcases hu with hlt | hge
    · simp [hyv_pre v u fun hp ↦ by
        have := hp.length_le; rw [mem_jtLevel.mp (Finset.mem_sdiff.mp hv).1] at this; omega]
    · simp [hyv_len v u (((Finset.le_sup (f := mv) hv).trans (le_max_right _ _)).trans hge)]
  · rw [map_sum]
    calc Δ / 2 ≤ (3 / 4 : ℝ) * D := by linarith
      _ = ∑ v ∈ G, (‖h.comp (jtSubtreeProj v)‖ / D) *
            ((3 / 4 : ℝ) * ‖h.comp (jtSubtreeProj v)‖) := by
          rw [show (3 / 4 : ℝ) * D = (3 / 4 : ℝ) * (D ^ 2 / D) by field_simp [hD_pos.ne'], hD_sq]
          simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ ∑ v ∈ G, h ((‖h.comp (jtSubtreeProj v)‖ / D) • yv v) := by
          simp only [map_smul, smul_eq_mul]
          exact Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (hyv_val v) (div_nonneg (norm_nonneg _) hD_pos.le)
  · intro T hT
    by_cases hex : ∃ v ∈ G, ∃ u ∈ T, v <+: u
    · obtain ⟨v₀, hv₀, u₀, hu₀T, hu₀p⟩ := hex
      have hsum_eq : ∑ u ∈ T, x u = (‖h.comp (jtSubtreeProj v₀)‖ / D) * ∑ u ∈ T, yv v₀ u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [treeSpace_sum_apply, Finset.sum_eq_single v₀ (fun v hv hne ↦ by
          simp [hyv_pre v u fun hvu ↦ hne
            (eq_of_mem_segment_of_prefix_incomparable hG_inc hT hv hv₀ hu hu₀T hvu hu₀p)])
          (fun hnot ↦ absurd hv₀ hnot)]
        simp
      rw [hsum_eq, abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hD_pos.le)]
      have hcoef : ‖h.comp (jtSubtreeProj v₀)‖ / D ≤ ε := by
        rw [div_le_iff₀ hD_pos]; have := hG_norm_lt v₀ hv₀; nlinarith
      exact (mul_le_mul hcoef ((abs_segmentSum_le_norm_treeSpace (yv v₀) hT).trans
        (hyv_norm v₀)) (abs_nonneg _) hε.le).trans_eq (mul_one ε)
    · push Not at hex
      rw [Finset.sum_eq_zero fun u hu ↦ by
        rw [treeSpace_sum_apply]
        exact Finset.sum_eq_zero fun v hv ↦ by simp [hyv_pre v u (hex v hv u hu)], abs_zero]
      exact hε.le

private lemma sum_half_pow_le_one (M : ℕ) : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hform (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hform M]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

private lemma norm_sum_band_vectors_le (M : ℕ) (m n : ℕ → ℕ) (x : ℕ → (TreeSpace Bool))
    (hmn : ∀ k : ℕ, m k ≤ n k) (hnm : ∀ k : ℕ, n k < m (k + 1)) (hnorm : ∀ k : ℕ, ‖x k‖ ≤ 1)
    (hsupp : ∀ k : ℕ, ∀ u : List Bool, (u.length < n k ∨ m (k + 1) ≤ u.length) → x k u = 0)
    (hseg_eps : ∀ k : ℕ, ∀ T : Finset (List Bool), IsTreeSegment T →
      |∑ u ∈ T, x k u| ≤ (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (2 ^ m k)) :
    ‖∑ k ∈ Finset.range M, x k‖ ≤ 2 * Real.sqrt M := by
  classical
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun k ↦ (hmn k).trans (hnm k).le
  let z : (TreeSpace Bool) := ∑ k ∈ Finset.range M, x k
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (2 ^ m k)
  rw [norm_treeSpace_le_iff]; intro F hseg hdisj; rw [treeSegmentSqSum_apply]
  let J (S : Finset (List Bool)) : Finset ℕ :=
    (Finset.range M).filter fun k ↦ ∃ u ∈ S, n k ≤ u.length ∧ u.length < m (k + 1)
  let Fj (j : ℕ) : Finset (Finset (List Bool)) :=
    F.filter fun S ↦ ∃ hne : (J S).Nonempty, (J S).min' hne = j
  let Fcross (j : ℕ) : Finset (Finset (List Bool)) := (Fj j).filter fun S ↦ ∃ k ∈ J S, j < k
  have hsum_F_eq : ∑ S ∈ F, (∑ u ∈ S, z u) ^ 2 =
      ∑ j ∈ Finset.range M, ∑ S ∈ Fj j, (∑ u ∈ S, z u) ^ 2 := by
    rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, e₁⟩ := (Finset.mem_filter.mp h₁).2; obtain ⟨_, e₂⟩ := (Finset.mem_filter.mp h₂).2
      exact hne (e₁.symm.trans e₂)]
    symm; refine Finset.sum_subset (fun _ hS ↦ by
      obtain ⟨_, _, hSj⟩ := Finset.mem_biUnion.mp hS; exact (Finset.mem_filter.mp hSj).1)
      fun S hS hnot ↦ ?_
    have hJ_emp : J S = ∅ := by
      by_contra hne; have hne' := Finset.ne_empty_iff_nonempty.mp hne
      exact hnot (Finset.mem_biUnion.mpr ⟨(J S).min' hne',
        (Finset.mem_filter.mp (Finset.min'_mem _ hne')).1, Finset.mem_filter.mpr ⟨hS, hne', rfl⟩⟩)
    rw [Finset.sum_eq_zero fun u hu ↦ by
      rw [treeSpace_sum_apply]; refine Finset.sum_eq_zero fun k hk ↦ hsupp k u ?_
      have hc : ¬ (n k ≤ u.length ∧ u.length < m (k + 1)) := fun h ↦ by
        have hkJ : k ∈ J S := Finset.mem_filter.mpr ⟨hk, u, hu, h⟩; rw [hJ_emp] at hkJ; simp at hkJ
      omega, sq, mul_zero]
  have hFj_bound (j : ℕ) (_ : j ∈ Finset.range M) : ∑ S ∈ Fj j, (∑ u ∈ S, z u) ^ 2 ≤ 4 := by
    have hcross_card : (Fcross j).card ≤ 2 ^ (m (j + 1)) := by
      have hnode (S : Finset (List Bool)) (hS : S ∈ Fcross j) :
          ∃ v ∈ jtLevel (m (j + 1)), v ∈ S := by
        have hSFj := (Finset.mem_filter.mp hS).1
        obtain ⟨hne, hmin⟩ := (Finset.mem_filter.mp hSFj).2
        obtain ⟨k, hkJ, hjk⟩ := (Finset.mem_filter.mp hS).2
        obtain ⟨u₁, hu₁S, _, hu₁_lt⟩ := (Finset.mem_filter.mp (hmin ▸ Finset.min'_mem _ hne)).2
        obtain ⟨u₂, hu₂S, hu₂_ge, _⟩ := (Finset.mem_filter.mp hkJ).2
        obtain ⟨_, s, t, _, hSmem⟩ := isTreeSegment_iff.mp (hseg S (Finset.mem_filter.mp hSFj).1)
        have hs_le : s.length ≤ m (j + 1) := by have := ((hSmem u₁).mp hu₁S).1.length_le; omega
        have hm_le_t : m (j + 1) ≤ t.length := by
          have := hm_mono (Nat.add_one_le_iff.mpr hjk); have := hmn k
          have := ((hSmem u₂).mp hu₂S).2.length_le; omega
        have hv_len : (t.take (m (j + 1))).length = m (j + 1) := List.length_take_of_le hm_le_t
        exact ⟨t.take (m (j + 1)), mem_jtLevel.mpr hv_len, (hSmem _).mpr
          ⟨prefix_of_prefix_of_length_le (((hSmem u₁).mp hu₁S).1.trans ((hSmem u₁).mp hu₁S).2)
            (List.take_prefix _ t) (by rw [hv_len]; exact hs_le), List.take_prefix _ t⟩⟩
      choose vf hvf_lvl hvf_mem using hnode
      have hinj : Set.InjOn (fun S : {S // S ∈ Fcross j} ↦ vf S.val S.property)
          ((Fcross j).attach : Set _) := fun S₁ _ S₂ _ heq ↦ by
        dsimp only at heq; by_contra hne
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_filter.mp (Finset.mem_filter.mp S₁.property).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp S₂.property).1).1 fun h ↦ hne
                (Subtype.ext h))
          (hvf_mem S₁.val S₁.property) (heq ▸ hvf_mem S₂.val S₂.property)
      rw [← Finset.card_attach, ← Finset.card_image_of_injOn hinj, ← card_jtLevel (m (j + 1))]
      exact Finset.card_le_card fun _ hv ↦ by
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hv; exact hvf_lvl S.val S.property
    let tail : ℝ := ∑ k ∈ Finset.Ico (j + 1) M, ε k
    have htail_sq : (2 ^ (m (j + 1)) : ℝ) * tail ^ 2 ≤ 1 := by
      have htail_le : tail ≤ 1 / Real.sqrt (2 ^ m (j + 1)) :=
        (Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_left (by positivity)
          (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num)
            (hm_mono (Finset.mem_Ico.mp hk).1)))).trans <|
        (by simp_rw [div_eq_mul_inv, ← Finset.sum_mul] :
          ∑ k ∈ Finset.Ico (j + 1) M, (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (2 ^ m (j + 1)) =
            (∑ k ∈ Finset.Ico (j + 1) M, (1 / 2 : ℝ) ^ (k + 1)) / Real.sqrt (2 ^ m (j + 1)))
          |>.trans_le <| div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ ↦ by positivity).trans (sum_half_pow_le_one M)) (Real.sqrt_nonneg _)
      have hpow_pos : (0 : ℝ) < 2 ^ (m (j + 1)) := by positivity
      have hsq : tail ^ 2 ≤ 1 / (2 ^ (m (j + 1)) : ℝ) := by
        have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) htail_le 2
        rwa [div_pow, one_pow, Real.sq_sqrt hpow_pos.le] at h1
      exact (mul_le_mul_of_nonneg_left hsq hpow_pos.le).trans_eq (mul_one_div_cancel hpow_pos.ne')
    have hterm_Fj (S : Finset (List Bool)) (hS : S ∈ Fj j) :
        (∑ u ∈ S, z u) ^ 2 ≤
          2 * (∑ u ∈ S, x j u) ^ 2 + if S ∈ Fcross j then 2 * tail ^ 2 else 0 := by
      have hSF := (Finset.mem_filter.mp hS).1; obtain ⟨hne, hmin⟩ := (Finset.mem_filter.mp hS).2
      rw [show ∑ u ∈ S, z u = ∑ k ∈ J S, ∑ u ∈ S, x k u by
        simp_rw [z, treeSpace_sum_apply, Finset.sum_comm (s := S)]
        have hsubJ : J S ⊆ Finset.range M := Finset.filter_subset _ _
        rw [← Finset.sum_subset hsubJ]; intro k hk hnot
        refine Finset.sum_eq_zero fun u hu ↦ hsupp k u ?_
        have hc : ¬ (n k ≤ u.length ∧ u.length < m (k + 1)) := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨hk, u, hu, h⟩)
        omega, ← Finset.add_sum_erase _ _ (hmin ▸ Finset.min'_mem _ hne)]
      by_cases hcross : S ∈ Fcross j
      · simp only [hcross, ↓reduceIte]
        have hrem : |∑ k ∈ (J S).erase j, ∑ u ∈ S, x k u| ≤ tail :=
          (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun k _ ↦ hseg_eps k S (hseg S hSF)).trans <|
              Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
                have hk_ne := (Finset.mem_erase.mp hk).1; have hkJ := (Finset.mem_erase.mp hk).2
                exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne
                  (hmin ▸ Finset.min'_le _ k hkJ) (Ne.symm hk_ne)),
                  Finset.mem_range.mp (Finset.mem_filter.mp hkJ).1⟩) fun _ _ _ ↦ by positivity
        have hrem_sq : (∑ k ∈ (J S).erase j, ∑ u ∈ S, x k u) ^ 2 ≤ tail ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrem 2
        nlinarith [sq_nonneg ((∑ u ∈ S, x j u) - ∑ k ∈ (J S).erase j, ∑ u ∈ S, x k u)]
      · simp only [hcross, ↓reduceIte, add_zero]
        have hemp : (J S).erase j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hcross <|
          Finset.mem_filter.mpr ⟨hS, k, (Finset.mem_erase.mp hk).2,
            lt_of_le_of_ne (hmin ▸ Finset.min'_le _ k (Finset.mem_erase.mp hk).2)
              (Ne.symm (Finset.mem_erase.mp hk).1)⟩
        rw [hemp, Finset.sum_empty, add_zero]; nlinarith [sq_nonneg (∑ u ∈ S, x j u)]
    have hx_Fj : ∑ S ∈ Fj j, (∑ u ∈ S, x j u) ^ 2 ≤ 1 := by
      have h1 := sum_sq_segment_le_norm_sq (x j) (Fj j)
        (fun S hS ↦ hseg S (Finset.mem_filter.mp hS).1) (hdisj.subset (Finset.filter_subset _ F))
      have := hnorm j; nlinarith [norm_nonneg (x j)]
    have hcr : ((Fcross j).card : ℝ) ≤ (2 ^ (m (j + 1)) : ℝ) := by exact_mod_cast hcross_card
    have hcr2 := mul_le_mul_of_nonneg_right hcr (by positivity : (0 : ℝ) ≤ 2 * tail ^ 2)
    calc ∑ S ∈ Fj j, (∑ u ∈ S, z u) ^ 2
        ≤ ∑ S ∈ Fj j, (2 * (∑ u ∈ S, x j u) ^ 2 +
            if S ∈ Fcross j then 2 * tail ^ 2 else 0) := Finset.sum_le_sum hterm_Fj
      _ = 2 * (∑ S ∈ Fj j, (∑ u ∈ S, x j u) ^ 2) + ((Fcross j).card : ℝ) * (2 * tail ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 := by linarith
  exact (Real.sqrt_le_sqrt (by
    rw [hsum_F_eq]; exact (Finset.sum_le_sum hFj_bound).trans_eq (by simp; ring))).trans_eq
    (sqrt_four_mul M)

private lemma iInf_norm_comp_jtProjGe_sq_le_jtBranchSqSup (h : StrongDual ℝ (TreeSpace Bool)) :
    (⨅ n : ℕ, ‖h.comp (jtProjGe n)‖ ^ 2) ≤ jtBranchSqSup h := by
  by_contra hlt; push Not at hlt
  let L : ℝ := ⨅ n : ℕ, ‖h.comp (jtProjGe n)‖ ^ 2; let S : ℝ := jtBranchSqSup h
  let Δ : ℝ := Real.sqrt (L - S)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hΔ_sq : Δ ^ 2 = L - S := Real.sq_sqrt (sub_pos.mpr hlt).le
  have hgap (n : ℕ) : S + Δ ^ 2 ≤ ‖h.comp (jtProjGe n)‖ ^ 2 := by
    have := ciInf_le (f := fun k : ℕ ↦ ‖h.comp (jtProjGe k)‖ ^ 2)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩ n
    linarith
  have hstep (k m : ℕ) : ∃ d : ℕ × ℕ × (TreeSpace Bool), m ≤ d.1 ∧ d.1 < d.2.1 ∧ ‖d.2.2‖ ≤ 1 ∧
      (∀ u : List Bool, (u.length < d.1 ∨ d.2.1 ≤ u.length) → d.2.2 u = 0) ∧ Δ / 2 ≤ h d.2.2 ∧
      ∀ T : Finset (List Bool), IsTreeSegment T →
        |∑ u ∈ T, d.2.2 u| ≤ (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (2 ^ m) := by
    obtain ⟨n, m', h₁, h₂, x, h₃, h₄, h₅, h₆⟩ := exists_band_vector h hΔ_pos hgap m
      (ε := (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (2 ^ m)) (by positivity)
    exact ⟨(n, m', x), h₁, h₂, h₃, h₄, h₅, h₆⟩
  choose pick hpm hpn hpnorm hpsupp hpval hpseg using hstep
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦ (pick k mk).2.1
  let n : ℕ → ℕ := fun k ↦ (pick k (m k)).1
  let x : ℕ → (TreeSpace Bool) := fun k ↦ (pick k (m k)).2.2
  refine false_of_linear_le_sqrt (by positivity : 0 < Δ / 2) (norm_nonneg h)
    (by norm_num : (0 : ℝ) < 4) fun M ↦ ?_
  have hz_norm : ‖∑ k ∈ Finset.range M, x k‖ ≤ Real.sqrt (4 * M) :=
    (norm_sum_band_vectors_le M m n x (fun k ↦ hpm k (m k)) (fun k ↦ hpn k (m k))
      (fun k ↦ hpnorm k (m k)) (fun k u hu ↦ hpsupp k (m k) u hu)
      (fun k T hT ↦ hpseg k (m k) T hT)).trans_eq (sqrt_four_mul M).symm
  have hhz_lb : (M : ℝ) * (Δ / 2) ≤ h (∑ k ∈ Finset.range M, x k) := by
    rw [map_sum]; exact (by simp : (M : ℝ) * (Δ / 2) = ∑ _k ∈ Finset.range M, (Δ / 2)).trans_le
      (Finset.sum_le_sum fun k _ ↦ hpval k (m k))
  exact hhz_lb.trans <| (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
    (ContinuousLinearMap.le_opNorm h _).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg h))

/-- **Lindenstrauss–Stegall tail approximation**: for every continuous linear functional
`f : StrongDual ℝ (TreeSpace Bool)` and every `η > 0`, there exist a finite family of branches `F`
and a separating level `N ≥ 1` such that removing the branch evaluations on `F` leaves tail dual
norm at most `η` on levels `≥ N`. -/
theorem exists_finset_branch_tail_approx (f : StrongDual ℝ (TreeSpace Bool)) {η : ℝ} (hη : 0 < η) :
    ∃ (F : Finset (ℕ → Bool)) (N : ℕ), 1 ≤ N ∧
      Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)) ∧
      ‖(f - ∑ γ ∈ F, jtBranchEval γ f • treeBranchFunctional γ).comp (jtProjGe N)‖ ≤ η := by
  classical
  obtain ⟨_, ⟨F, rfl⟩, hF_gt⟩ := exists_lt_of_lt_csSup (jtBranchSqSup_nonempty f)
    (sub_lt_self (jtBranchSqSup f) (by positivity : 0 < η ^ 2 / 2))
  let f₀ : StrongDual ℝ (TreeSpace Bool) := f - ∑ γ ∈ F, jtBranchEval γ f • treeBranchFunctional γ
  have hf₀_sup : jtBranchSqSup f₀ ≤ η ^ 2 / 2 := by
    refine csSup_le (jtBranchSqSup_nonempty f₀) ?_; rintro _ ⟨G, rfl⟩
    rw [show ∑ γ ∈ G, (jtBranchEval γ f₀) ^ 2 = ∑ γ ∈ G \ F, (jtBranchEval γ f) ^ 2 by
      rw [← Finset.sum_subset Finset.sdiff_subset]
      · refine Finset.sum_congr rfl fun γ hγ ↦ by
          rw [jtBranchEval_sub_finset_sum]; simp [(Finset.mem_sdiff.mp hγ).2]
      · intro γ hγ hnot
        have hmem : γ ∈ F := by by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨hγ, hn⟩)
        rw [jtBranchEval_sub_finset_sum]; simp [hmem]]
    have hunion : ∑ γ ∈ G \ F, (jtBranchEval γ f) ^ 2 + ∑ γ ∈ F, (jtBranchEval γ f) ^ 2 ≤
        jtBranchSqSup f := by
      rw [← Finset.sum_union Finset.sdiff_disjoint]; exact sum_sq_le_jtBranchSqSup ((G \ F) ∪ F) f
    linarith
  have hiInf_lt : (⨅ n : ℕ, ‖f₀.comp (jtProjGe n)‖ ^ 2) < η ^ 2 := by
    have := iInf_norm_comp_jtProjGe_sq_le_jtBranchSqSup f₀; have : 0 < η ^ 2 := by positivity
    linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ‖f₀.comp (jtProjGe N₀)‖ ^ 2 < η ^ 2 := by
    by_contra hall; push Not at hall; linarith [le_ciInf hall]
  have hN₀_le : ‖f₀.comp (jtProjGe N₀)‖ ≤ η := by
    have := Real.sqrt_le_sqrt hN₀.le; rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hη.le] at this
  obtain ⟨N, hN_ge, hN_inj⟩ := exists_level_injOn F (max 1 N₀)
  exact ⟨F, N, (le_max_left 1 N₀).trans hN_ge, hN_inj,
    (norm_comp_jtProjGe_antitone f₀ ((le_max_right 1 N₀).trans hN_ge)).trans hN₀_le⟩
end PaperLib.SequenceSpace
end
