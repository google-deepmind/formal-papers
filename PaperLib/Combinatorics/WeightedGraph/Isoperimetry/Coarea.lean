/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrete Coarea Formula and Layer-Cake Inequalities on Weighted Graphs

This module establishes summability guards for weighted difference series, the discrete coarea
formula relating $\int_0^\infty \sigma(\partial \Omega_t(f))\,dt$ to the weighted $\ell^1$
difference energy, and the layer-cake integral identity and $\ell^s$-norm inequality on locally
summable weighted graphs $(X, b)$.

## Main declarations

- **Superlevel finsets and summability guards**: `WeightedGraph.superlevelFinset`,
  `WeightedGraph.mem_superlevelFinset_iff_of_pos`, `WeightedGraph.summable_ite_fst_support_mul`,
  `WeightedGraph.summable_weight_mul_rpow_abs_sub`, `WeightedGraph.summable_weight_mul_abs_sub`,
  `WeightedGraph.summable_weight_mul_sq_sub`, `WeightedGraph.summable_weight_mul_max_sub_zero`.
- **Discrete coarea formula and layer-cake inequalities**:
  `WeightedGraph.integrableOn_edgeBoundaryMeasure_superlevelFinset`,
  `WeightedGraph.integrableOn_vertexMeasure_superlevelFinset`,
  `WeightedGraph.integrableOn_rpow_mul_vertexMeasure_superlevelFinset`,
  `WeightedGraph.integrableOn_vertexMeasure_superlevelFinset_rpow`,
  `WeightedGraph.coarea_edgeBoundaryMeasure_eq_tsum_max_of_nonneg`,
  `WeightedGraph.tsum_weight_mul_max_sub_zero_eq_half`,
  `WeightedGraph.coarea_edgeBoundaryMeasure_of_nonneg`,
  `WeightedGraph.coarea_edgeBoundaryMeasure_eq`,
  `WeightedGraph.coarea_edgeBoundaryMeasure_le`,
  `WeightedGraph.layerCake_vertexMeasure_rpow`, `WeightedGraph.layerCake_vertexMeasure`,
  `WeightedGraph.layerCake_norm_le_integral_vertexMeasure_rpow`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Superlevel Finsets and Summability Guards -/

section SuperlevelAndSummability

variable {X : Type*}

/-- The finite superlevel set $\Omega_t(f) = \{x \in \mathrm{supp}(f) \mid t \le |f(x)|\}$ of a
finitely supported function $f \in C_c(X)$ at threshold $t \in \mathbb{R}$. -/
noncomputable def superlevelFinset (f : X →₀ ℝ) (t : ℝ) : Finset X :=
  f.support.filter fun x ↦ t ≤ |f x|

lemma superlevelFinset_def (f : X →₀ ℝ) (t : ℝ) :
    superlevelFinset f t = f.support.filter fun x ↦ t ≤ |f x| := rfl

lemma mem_superlevelFinset_iff {f : X →₀ ℝ} {t : ℝ} {x : X} :
    x ∈ superlevelFinset f t ↔ x ∈ f.support ∧ t ≤ |f x| :=
  Finset.mem_filter

lemma superlevelFinset_subset_support (f : X →₀ ℝ) (t : ℝ) :
    superlevelFinset f t ⊆ f.support :=
  Finset.filter_subset _ _

@[simp, grind =]
lemma mem_superlevelFinset_iff_of_pos {f : X →₀ ℝ} {t : ℝ} (ht : 0 < t) {x : X} :
    x ∈ superlevelFinset f t ↔ t ≤ |f x| := by
  rw [mem_superlevelFinset_iff, and_iff_right_iff_imp]
  exact fun hle ↦ Finsupp.mem_support_iff.mpr (abs_pos.mp (lt_of_lt_of_le ht hle))

@[simp, grind =]
lemma superlevelFinset_zero (t : ℝ) : superlevelFinset (0 : X →₀ ℝ) t = ∅ := by
  simp [superlevelFinset_def]

lemma superlevelFinset_antitone (f : X →₀ ℝ) : Antitone (superlevelFinset f) := fun _ _ ht _ hx ↦
  mem_superlevelFinset_iff.mpr ⟨(mem_superlevelFinset_iff.mp hx).1,
    ht.trans (mem_superlevelFinset_iff.mp hx).2⟩

lemma superlevelFinset_eq_empty_of_gt {f : X →₀ ℝ} {t : ℝ}
    (ht : ∀ x ∈ f.support, |f x| < t) : superlevelFinset f t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (ht x (mem_superlevelFinset_iff.mp hx).1).not_ge (mem_superlevelFinset_iff.mp hx).2

/-- For a locally summable graph weight $b$ and finite set $s \subseteq X$, the product series
$(x, y) \mapsto \mathbf{1}_{x \in s} C b(x, y)$ is summable. -/
theorem summable_ite_fst_support_mul [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (s : Finset X) (C : ℝ) :
    Summable fun q : X × X ↦ if q.1 ∈ s then C * b q.1 q.2 else 0 := by
  have hsingle : ∀ x : X, Summable fun q : X × X ↦ if q.1 = x then C * b x q.2 else 0 := by
    intro x
    have hinj : Function.Injective (fun y : X ↦ (x, y)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (hinj.summable_iff ?_).mp (((hb.summable x).mul_left C).congr fun y ↦ by simp)
    intro q hq
    have hne : q.1 ≠ x := fun heq ↦ hq ⟨q.2, Prod.ext heq.symm rfl⟩
    simp [hne]
  refine (summable_sum (s := s) fun x _ ↦ hsingle x).congr fun q ↦ ?_
  by_cases hq : q.1 ∈ s
  · rw [Finset.sum_eq_single q.1 (fun x _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ (hnot hq).elim)]
    simp [hq]
  · rw [Finset.sum_eq_zero fun x hx ↦ by
      have hne : q.1 ≠ x := fun heq ↦ hq (heq ▸ hx); simp [hne]]
    simp [hq]

private lemma summable_ite_snd_support_mul [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (s : Finset X) (C : ℝ) :
    Summable fun q : X × X ↦ if q.2 ∈ s then C * b q.1 q.2 else 0 :=
  ((Equiv.prodComm X X).summable_iff.mpr (summable_ite_fst_support_mul hb s C)).congr fun q ↦ by
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases hq : q.2 ∈ s
    · simp [hq, hb.symm q.2 q.1]
    · simp [hq]

private lemma summable_weight_mul_rpow_abs_sub_of_pos {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) {p : ℝ} (hp : 0 < p) :
    Summable fun q : X × X ↦ b q.1 q.2 * |f q.1 - f q.2| ^ p := by
  classical
  let M : ℝ := ∑ z ∈ f.support, |f z|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun z _ ↦ abs_nonneg (f z)
  have hf_le : ∀ x : X, |f x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ f.support
    · exact Finset.single_le_sum (f := fun z ↦ |f z|) (fun z _ ↦ abs_nonneg (f z)) hx
    · rw [Finsupp.notMem_support_iff.mp hx, abs_zero]; exact hM_nn
  let C : ℝ := (2 * M) ^ p
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (by linarith) p
  refine Summable.of_nonneg_of_le
    (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (Real.rpow_nonneg (abs_nonneg _) p)) (fun q ↦ ?_)
    ((summable_ite_fst_support_mul hb f.support C).add
      (summable_ite_snd_support_mul hb f.support C))
  have hsub : |f q.1 - f q.2| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hf_le q.1, hf_le q.2])
  have hmul : b q.1 q.2 * |f q.1 - f q.2| ^ p ≤ C * b q.1 q.2 := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hsub hp.le)
      (hb.nonneg q.1 q.2)
  by_cases h1 : q.1 ∈ f.support
  · have h2_nn : 0 ≤ (if q.2 ∈ f.support then C * b q.1 q.2 else 0) := by
      split_ifs <;> [exact mul_nonneg hC_nn (hb.nonneg q.1 q.2); exact le_rfl]
    simpa [h1] using hmul.trans (le_add_of_nonneg_right h2_nn)
  · by_cases h2 : q.2 ∈ f.support
    · simpa [h1, h2]
    · simp [h1, h2, Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2,
        Real.zero_rpow hp.ne']

/-- For any locally summable graph weight $b$, finitely supported $f \in C_c(X)$, and $p \ge 1$,
the weighted $p$-Dirichlet difference series $\sum_{(x, y) \in X \times X} b(x, y) |f(x) - f(y)|^p$
is summable. -/
theorem summable_weight_mul_rpow_abs_sub {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    Summable fun q : X × X ↦ b q.1 q.2 * |f q.1 - f q.2| ^ p :=
  summable_weight_mul_rpow_abs_sub_of_pos hb f (lt_of_lt_of_le zero_lt_one hp)

/-- Summability of the weighted $\ell^1$-difference series
$\sum_{(x, y) \in X \times X} b(x, y) |f(x) - f(y)|$ for $f \in C_c(X)$. -/
theorem summable_weight_mul_abs_sub {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) :
    Summable fun q : X × X ↦ b q.1 q.2 * |f q.1 - f q.2| :=
  (summable_weight_mul_rpow_abs_sub hb f le_rfl).congr fun _ ↦ by rw [Real.rpow_one]

/-- Summability of the weighted quadratic difference series
$\sum_{(x, y) \in X \times X} b(x, y) (f(y) - f(x))^2$ for $f \in C_c(X)$. -/
theorem summable_weight_mul_sq_sub {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) :
    Summable fun q : X × X ↦ b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  refine (summable_weight_mul_rpow_abs_sub hb f (p := 2) (by norm_num)).congr fun q ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sub_sq, sub_sq]
  ring

/-- Summability of the positive-part weighted difference series
$\sum_{(x, y) \in X \times X} b(x, y) \max(f(x) - f(y), 0)$ for $f \in C_c(X)$. -/
theorem summable_weight_mul_max_sub_zero {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) :
    Summable fun q : X × X ↦ b q.1 q.2 * max (f q.1 - f q.2) 0 :=
  Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (le_max_right _ _))
    (fun q ↦ mul_le_mul_of_nonneg_left
      (max_le (le_abs_self _) (abs_nonneg _)) (hb.nonneg q.1 q.2))
    (summable_weight_mul_abs_sub hb f)

private lemma tsum_prod_eq_sum_support_fst (g : X → X → ℝ) {s : Finset X}
    (hg : Summable fun q : X × X ↦ g q.1 q.2) (hrow : ∀ x, Summable (g x))
    (hzero : ∀ x ∉ s, ∀ y, g x y = 0) :
    (∑' q : X × X, g q.1 q.2) = ∑ x ∈ s, ∑' y, g x y := by
  rw [hg.tsum_prod' hrow, tsum_eq_sum (s := s)]
  intro x hx
  simp [hzero x hx]

end SuperlevelAndSummability

/-! ### Discrete Coarea Formula and Layer-Cake Inequalities -/

section CoareaAndLayerCake

variable {X : Type*}

private lemma iUnion_Ioc_fin {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : Monotone s) :
    (⋃ k : Fin m, Set.Ioc (s k.castSucc) (s k.succ)) = Set.Ioc (s 0) (s (Fin.last m)) := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    have hsplit : (⋃ k : Fin (m + 1), Set.Ioc (s k.castSucc) (s k.succ)) =
        (⋃ k : Fin m, Set.Ioc (s k.castSucc.castSucc) (s k.castSucc.succ)) ∪
          Set.Ioc (s (Fin.last m).castSucc) (s (Fin.last (m + 1))) := by
      ext u; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hlt
        · right; simpa [Fin.succ_last] using hk
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlt.ne
          exact Or.inl ⟨j, hk⟩
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, by simpa [Fin.succ_last] using hl⟩
    have hcast : ∀ k : Fin m, s k.castSucc.succ = s k.succ.castSucc := fun k ↦
      congrArg s (Fin.ext (by simp))
    simp_rw [hsplit, hcast]
    have ih' := ih (s := s ∘ Fin.castSucc)
      (hs.comp fun i j hij ↦ Fin.castSucc_le_castSucc_iff.mpr hij)
    dsimp only [Function.comp_def] at ih'
    rw [Fin.castSucc_zero] at ih'
    rw [ih']
    exact Set.Ioc_union_Ioc_eq_Ioc (hs (Fin.zero_le _)) (hs (Fin.castSucc_le_succ _))

private lemma pairwise_disjoint_Ioc_fin {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : Monotone s) :
    Pairwise (Function.onFun Disjoint fun k : Fin m ↦ Set.Ioc (s k.castSucc) (s k.succ)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro u hui huj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_le_of_lt hlt
    exact (hui.2.trans (hs hle)).not_gt huj.1
  · have hle : j.succ ≤ i.castSucc := by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_le_of_lt hgt
    exact (huj.2.trans (hs hle)).not_gt hui.1

private lemma sum_fin_sub {m : ℕ} (h : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, (h k.succ - h k.castSucc) = h (Fin.last m) - h 0 := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin m, h k.castSucc.succ = h (Fin.castSucc k.succ) := fun k ↦
      congrArg h (Fin.ext (by simp))
    simp_rw [hcast]
    have ih' := ih (h ∘ Fin.castSucc)
    dsimp only [Function.comp_def] at ih'
    rw [Fin.castSucc_zero] at ih'
    rw [ih', Fin.succ_last]
    ring

private lemma sum_fin_sub_ite {m : ℕ} (h : Fin (m + 1) → ℝ) (a b : Fin (m + 1)) :
    ∑ k : Fin m, (if k.succ ≤ a ∧ b < k.succ then h k.succ - h k.castSucc else 0) =
      if b ≤ a then h a - h b else 0 := by
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    let g : Fin (m + 1) → ℝ := fun i ↦ h (min (max i b) a)
    have hterm : ∀ k : Fin m,
        (if k.succ ≤ a ∧ b < k.succ then h k.succ - h k.castSucc else 0) =
          g k.succ - g k.castSucc := fun k ↦ by
      dsimp only [g]
      by_cases h1 : k.succ ≤ a
      · have h1' : k.castSucc ≤ a := (Fin.castSucc_le_succ k).trans h1
        by_cases h2 : b < k.succ
        · have h2' : b ≤ k.castSucc := by
            rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at h2; omega
          simp only [h1, h2, and_self, ↓reduceIte, max_eq_left h2.le, min_eq_left h1,
            max_eq_left h2', min_eq_left h1']
        · have h2' : k.succ ≤ b := le_of_not_gt h2
          have h2'' : k.castSucc ≤ b := (Fin.castSucc_le_succ k).trans h2'
          simp only [h2, and_false, ↓reduceIte, max_eq_right h2', max_eq_right h2'',
            min_eq_left hba, sub_self]
      · have h1' : a ≤ k.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; rw [not_le, Fin.lt_def, Fin.val_succ] at h1; omega
        have h1'' : a ≤ k.succ := h1'.trans (Fin.castSucc_le_succ k)
        simp only [h1, false_and, ↓reduceIte, min_eq_right (h1''.trans (le_max_left _ _)),
          min_eq_right (h1'.trans (le_max_left _ _)), sub_self]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, sum_fin_sub g]
    dsimp only [g]
    rw [max_eq_right (Fin.zero_le b), min_eq_left hba, max_eq_left (Fin.le_last b),
      min_eq_right (Fin.le_last a)]
  · simp only [hba, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with hk
      · exact (hba (hk.2.le.trans hk.1)).elim
      · rfl

private theorem integrableOn_and_integral_comp_superlevelFinset (f : X →₀ ℝ)
    (Φ : Finset X → ℝ) (hΦ : Φ ∅ = 0) :
    MeasureTheory.IntegrableOn (fun u ↦ Φ (superlevelFinset f u)) (Set.Ioi (0 : ℝ)) ∧
      ∃ (m : ℕ) (t : Fin (m + 1) ↪o ℝ),
        t 0 = 0 ∧
        (∀ x : X, ∃ j : Fin (m + 1), t j = |f x|) ∧
        (∫ u in Set.Ioi (0 : ℝ), Φ (superlevelFinset f u)) =
          ∑ k : Fin m, (t k.succ - t k.castSucc) * Φ (superlevelFinset f (t k.succ)) := by
  let L : Finset ℝ := insert 0 (f.support.image fun x ↦ |f x|)
  have h0L : (0 : ℝ) ∈ L := Finset.mem_insert_self 0 _
  have hL_ne : L.Nonempty := ⟨0, h0L⟩
  let m : ℕ := L.card - 1
  have hm : L.card = m + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr hL_ne)).symm
  let t : Fin (m + 1) ↪o ℝ := L.orderEmbOfFin hm
  have hL_nn : ∀ r ∈ L, 0 ≤ r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact le_rfl
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr'
      exact abs_nonneg (f x)
  have ht0 : t 0 = 0 :=
    le_antisymm ((Finset.orderEmbOfFin_zero hm (Nat.succ_pos m)) ▸ Finset.min'_le L 0 h0L)
      (hL_nn (t 0) (Finset.orderEmbOfFin_mem L hm 0))
  have hfx_mem : ∀ x : X, ∃ j : Fin (m + 1), t j = |f x| := fun x ↦ by
    have hxL : |f x| ∈ (L : Set ℝ) := by
      rw [Finset.mem_coe]
      by_cases hx : x ∈ f.support
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
      · rw [Finsupp.notMem_support_iff.mp hx, abs_zero]; exact h0L
    rwa [← Finset.range_orderEmbOfFin L hm] at hxL
  have hconst_Ioc : ∀ (k : Fin m) {u : ℝ}, u ∈ Set.Ioc (t k.castSucc) (t k.succ) →
      superlevelFinset f u = superlevelFinset f (t k.succ) := by
    intro k u hu; ext x
    rw [mem_superlevelFinset_iff, mem_superlevelFinset_iff]
    obtain ⟨j, hj⟩ := hfx_mem x; rw [← hj]
    refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, hu.2.trans hle⟩⟩
    have hklt : k.castSucc < j := t.lt_iff_lt.mp (hu.1.trans_le hle)
    exact t.le_iff_le.mpr (by
      rw [Fin.le_def, Fin.val_succ]; rw [Fin.lt_def, Fin.val_castSucc] at hklt
      exact Nat.succ_le_of_lt hklt)
  have hzero_Ioi : ∀ {u : ℝ}, u ∈ Set.Ioi (t (Fin.last m)) →
      Φ (superlevelFinset f u) = 0 := fun {u} hu ↦ by
    have hemp : superlevelFinset f u = ∅ := superlevelFinset_eq_empty_of_gt fun x _ ↦ by
      obtain ⟨j, hj⟩ := hfx_mem x; rw [← hj]
      exact (t.monotone (Fin.le_last j)).trans_lt hu
    rw [hemp, hΦ]
  let g : ℝ → ℝ := fun u ↦ Φ (superlevelFinset f u)
  let I : Fin m → Set ℝ := fun k ↦ Set.Ioc (t k.castSucc) (t k.succ)
  have hI_int : ∀ k : Fin m, MeasureTheory.IntegrableOn g (I k) := by
    intro k
    have hc : MeasureTheory.IntegrableOn
        (fun _ : ℝ ↦ Φ (superlevelFinset f (t k.succ))) (I k) :=
      MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (hC := ENNReal.coe_ne_top)
    exact hc.congr_fun (fun u hu ↦ (congrArg Φ (hconst_Ioc k hu)).symm) measurableSet_Ioc
  have h_union_Ioc : (⋃ k : Fin m, I k) = Set.Ioc 0 (t (Fin.last m)) := by
    simpa [I, ht0] using iUnion_Ioc_fin t.monotone
  have hint_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc 0 (t (Fin.last m))) := by
    rw [← h_union_Ioc, MeasureTheory.integrableOn_finite_iUnion]; exact hI_int
  have hint_tail : MeasureTheory.IntegrableOn g (Set.Ioi (t (Fin.last m))) :=
    MeasureTheory.integrableOn_zero.congr_fun (fun _ hu ↦ (hzero_Ioi hu).symm) measurableSet_Ioi
  have h_split : Set.Ioc 0 (t (Fin.last m)) ∪ Set.Ioi (t (Fin.last m)) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (ht0 ▸ t.monotone (Fin.zero_le (Fin.last m)))
  have h_disj : Disjoint (Set.Ioc 0 (t (Fin.last m))) (Set.Ioi (t (Fin.last m))) :=
    Set.Ioc_disjoint_Ioi le_rfl
  refine ⟨by rw [← h_split, MeasureTheory.integrableOn_union]; exact ⟨hint_Ioc, hint_tail⟩,
    m, t, ht0, hfx_mem, ?_⟩
  rw [← h_split, MeasureTheory.setIntegral_union h_disj measurableSet_Ioi hint_Ioc hint_tail,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun _ hu ↦ hzero_Ioi hu),
    MeasureTheory.integral_zero, add_zero, ← h_union_Ioc,
    MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc)
      (pairwise_disjoint_Ioc_fin t.monotone) hI_int]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    (fun u hu ↦ congrArg Φ (hconst_Ioc k hu)), MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (t.monotone (Fin.castSucc_le_succ k))]

/-- Integrability of $t \mapsto \sigma(\partial \Omega_t(f))$ on $(0, \infty)$ for $f \in C_c(X)$.
-/
theorem integrableOn_edgeBoundaryMeasure_superlevelFinset (b : X → X → ℝ) (f : X →₀ ℝ) :
    MeasureTheory.IntegrableOn
      (fun t ↦ edgeBoundaryMeasure b (superlevelFinset f t)) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_and_integral_comp_superlevelFinset f (edgeBoundaryMeasure b)
    (edgeBoundaryMeasure_empty b)).1

/-- Integrability of $t \mapsto \mu(\Omega_t(f))$ on $(0, \infty)$ for $f \in C_c(X)$. -/
theorem integrableOn_vertexMeasure_superlevelFinset (b : X → X → ℝ) (f : X →₀ ℝ) :
    MeasureTheory.IntegrableOn
      (fun t ↦ vertexMeasure b (superlevelFinset f t)) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_and_integral_comp_superlevelFinset f (vertexMeasure b) (vertexMeasure_empty b)).1

/-- Integrability of $t \mapsto \mu(\Omega_t(f))^r$ on $(0, \infty)$ for $f \in C_c(X)$ and
$r > 0$. -/
theorem integrableOn_vertexMeasure_superlevelFinset_rpow (b : X → X → ℝ) (f : X →₀ ℝ)
    {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn
      (fun t ↦ (vertexMeasure b (superlevelFinset f t)) ^ r) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_and_integral_comp_superlevelFinset f (fun Ω ↦ (vertexMeasure b Ω) ^ r)
    (by rw [vertexMeasure_empty, Real.zero_rpow hr.ne'])).1

private lemma integrableOn_indicator_rpow_deg (b : X → X → ℝ) (f : X →₀ ℝ) {q : ℝ} (hq : 0 < q)
    (x : X) :
    MeasureTheory.IntegrableOn
      ((Set.Ioc 0 |f x|).indicator (fun u ↦ q * u ^ (q - 1) * weightedDegree b x))
      (Set.Ioi (0 : ℝ)) := by
  have hint_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 1)) MeasureTheory.volume 0 |f x| :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (abs_nonneg (f x))] at hint_rpow
  have hint_mul : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ q * u ^ (q - 1) * weightedDegree b x) (Set.Ioc 0 |f x|) :=
    (hint_rpow.const_mul q).mul_const (weightedDegree b x)
  exact (hint_mul.integrable_indicator measurableSet_Ioc).integrableOn

/-- Integrability of the layer-cake integrand $t \mapsto q t^{q - 1} \mu(\Omega_t(f))$ on
$(0, \infty)$ for $f \in C_c(X)$ and $q > 0$. -/
theorem integrableOn_rpow_mul_vertexMeasure_superlevelFinset (b : X → X → ℝ) (f : X →₀ ℝ)
    {q : ℝ} (hq : 0 < q) :
    MeasureTheory.IntegrableOn
      (fun t ↦ q * t ^ (q - 1) * vertexMeasure b (superlevelFinset f t)) (Set.Ioi (0 : ℝ)) := by
  have hsum : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ∑ x ∈ f.support, (Set.Ioc 0 |f x|).indicator
        (fun u ↦ q * u ^ (q - 1) * weightedDegree b x) t) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrable_finsetSum f.support fun x _ ↦
      integrableOn_indicator_rpow_deg b f hq x
  refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Set.mem_Ioi] at ht
  rw [vertexMeasure_def, superlevelFinset_def, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hle : t ≤ |f x|
  · have hm : t ∈ Set.Ioc 0 |f x| := ⟨ht, hle⟩
    rw [Set.indicator_of_mem hm]; simp [hle]
  · have hm : t ∉ Set.Ioc 0 |f x| := fun h ↦ hle h.2
    rw [Set.indicator_of_notMem hm]; simp [hle]

/-- **Layer-cake integral identity**: for every $f \in C_c(X)$ and $q > 0$,
$\sum_{x \in \mathrm{supp}(f)} |f(x)|^q \deg_b(x) =
\int_0^\infty q t^{q - 1} \mu(\Omega_t(f))\,dt$. -/
theorem layerCake_vertexMeasure_rpow (b : X → X → ℝ) (f : X →₀ ℝ) {q : ℝ} (hq : 0 < q) :
    ∑ x ∈ f.support, |f x| ^ q * weightedDegree b x =
      ∫ t in Set.Ioi (0 : ℝ), q * t ^ (q - 1) * vertexMeasure b (superlevelFinset f t) := by
  let g : X → ℝ → ℝ := fun x ↦
    (Set.Ioc 0 |f x|).indicator (fun u ↦ q * u ^ (q - 1) * weightedDegree b x)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        q * t ^ (q - 1) * vertexMeasure b (superlevelFinset f t)) =
      ∫ t in Set.Ioi (0 : ℝ), ∑ x ∈ f.support, g x t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    rw [vertexMeasure_def, superlevelFinset_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hle : t ≤ |f x|
    · have hm : t ∈ Set.Ioc 0 |f x| := ⟨ht, hle⟩
      dsimp only [g]; rw [Set.indicator_of_mem hm]; simp [hle]
    · have hm : t ∉ Set.Ioc 0 |f x| := fun h ↦ hle h.2
      dsimp only [g]; rw [Set.indicator_of_notMem hm]; simp [hle]
  rw [hcongr, MeasureTheory.integral_finsetSum f.support
    (fun x _ ↦ integrableOn_indicator_rpow_deg b f hq x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 |f x| = Set.Ioc 0 |f x| :=
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
  rw [show (∫ t in Set.Ioi (0 : ℝ), g x t) =
      ∫ t in Set.Ioc 0 |f x|, q * t ^ (q - 1) * weightedDegree b x from by
    dsimp only [g]; rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter]]
  have heval : (∫ t in Set.Ioc 0 |f x|, q * t ^ (q - 1) * weightedDegree b x) =
      q * (∫ t in (0 : ℝ)..|f x|, t ^ (q - 1)) * weightedDegree b x := by
    rw [intervalIntegral.integral_of_le (abs_nonneg (f x))]
    simp_rw [mul_assoc]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  rw [heval, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
  field_simp [hq.ne']

/-- Specialization of `layerCake_vertexMeasure_rpow` at $q = 1$:
$\sum_{x \in \mathrm{supp}(f)} |f(x)| \deg_b(x) = \int_0^\infty \mu(\Omega_t(f))\,dt$. -/
theorem layerCake_vertexMeasure (b : X → X → ℝ) (f : X →₀ ℝ) :
    ∑ x ∈ f.support, |f x| * weightedDegree b x =
      ∫ t in Set.Ioi (0 : ℝ), vertexMeasure b (superlevelFinset f t) := by
  simpa [Real.rpow_one] using layerCake_vertexMeasure_rpow b f zero_lt_one

/-- **Discrete coarea formula (positive-part form)**: for a locally summable graph weight $b$ and
nonnegative $f \in C_c(X)$,
$\int_0^\infty \sigma(\partial \Omega_t(f))\,dt =
\sum_{(x, y) \in X \times X} b(x, y) \max(f(x) - f(y), 0)$. -/
theorem coarea_edgeBoundaryMeasure_eq_tsum_max_of_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b)
    {f : X →₀ ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∫ t in Set.Ioi (0 : ℝ), edgeBoundaryMeasure b (superlevelFinset f t)) =
      ∑' q : X × X, b q.1 q.2 * max (f q.1 - f q.2) 0 := by
  classical
  obtain ⟨-, m, t, ht0, hfx, hint_eq⟩ :=
    integrableOn_and_integral_comp_superlevelFinset f (edgeBoundaryMeasure b)
      (edgeBoundaryMeasure_empty b)
  rw [hint_eq]
  have hpos_k : ∀ k : Fin m, 0 < t k.succ := fun k ↦ ht0 ▸ t.strictMono (Fin.succ_pos k)
  have hterm : ∀ k : Fin m,
      (t k.succ - t k.castSucc) * edgeBoundaryMeasure b (superlevelFinset f (t k.succ)) =
        ∑ x ∈ f.support, ∑' y,
          if t k.succ ≤ f x ∧ ¬ t k.succ ≤ f y then
            (t k.succ - t k.castSucc) * b x y else 0 := by
    intro k
    rw [edgeBoundaryMeasure_eq_sum, superlevelFinset_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (hf x)]
    by_cases hkx : t k.succ ≤ f x
    · simp only [hkx, ↓reduceIte, true_and]
      rw [← tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      have hy_iff : y ∈ superlevelFinset f (t k.succ) ↔ t k.succ ≤ f y := by
        rw [mem_superlevelFinset_iff_of_pos (hpos_k k), abs_of_nonneg (hf y)]
      have hy_mem_def : y ∈ {z ∈ f.support | t k.succ ≤ |f z|} ↔ t k.succ ≤ f y := by
        rw [← superlevelFinset_def]; exact hy_iff
      by_cases hky : t k.succ ≤ f y
      · simp only [hy_mem_def.mpr hky, hky, not_true_eq_false, ↓reduceIte, mul_zero]
      · simp only [mt hy_mem_def.mp hky, hky, not_false_eq_true, ↓reduceIte]
    · simp only [hkx, ↓reduceIte, false_and, mul_zero, tsum_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have h_inner : ∀ x ∈ f.support,
      (∑ k : Fin m, ∑' y,
        if t k.succ ≤ f x ∧ ¬ t k.succ ≤ f y then (t k.succ - t k.castSucc) * b x y else 0) =
        ∑' y, b x y * max (f x - f y) 0 := by
    intro x _
    have hsum_y : ∀ k : Fin m, Summable fun y : X ↦
        if t k.succ ≤ f x ∧ ¬ t k.succ ≤ f y then (t k.succ - t k.castSucc) * b x y else 0 := by
      intro k
      have hdt : 0 ≤ t k.succ - t k.castSucc :=
        sub_nonneg.mpr (t.monotone (Fin.castSucc_le_succ k))
      exact Summable.of_nonneg_of_le
        (fun y ↦ by split_ifs <;> [exact mul_nonneg hdt (hb.nonneg x y); exact le_rfl])
        (fun y ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg hdt (hb.nonneg x y)])
        ((hb.summable x).mul_left _)
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_y k)]
    refine tsum_congr fun y ↦ ?_
    obtain ⟨a, ha⟩ := hfx x; obtain ⟨c, hc⟩ := hfx y
    rw [abs_of_nonneg (hf x)] at ha; rw [abs_of_nonneg (hf y)] at hc
    rw [← ha, ← hc]
    have hpull : (∑ k : Fin m,
        if t k.succ ≤ t a ∧ ¬ t k.succ ≤ t c then (t k.succ - t k.castSucc) * b x y else 0) =
        b x y * ∑ k : Fin m,
          if k.succ ≤ a ∧ c < k.succ then t k.succ - t k.castSucc else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hiff : (t k.succ ≤ t a ∧ ¬ t k.succ ≤ t c) ↔ (k.succ ≤ a ∧ c < k.succ) := by
        rw [not_le, t.le_iff_le, t.lt_iff_lt]
      split_ifs with h1 h2 h2
      · exact mul_comm _ _
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · exact (mul_zero _).symm
    rw [hpull, sum_fin_sub_ite t a c]
    congr 1
    split_ifs with hca
    · exact (max_eq_left (sub_nonneg.mpr (t.monotone hca))).symm
    · exact (max_eq_right (sub_nonpos.mpr (t.monotone (le_of_not_ge hca)))).symm
  rw [Finset.sum_congr rfl h_inner]
  symm
  refine tsum_prod_eq_sum_support_fst (fun x y ↦ b x y * max (f x - f y) 0)
    (summable_weight_mul_max_sub_zero hb f) (fun x ↦ ?_) (fun x hx y ↦ ?_)
  · exact Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (le_max_right _ _))
      (fun y ↦ mul_le_mul_of_nonneg_left
        (max_le ((sub_le_self (f x) (hf y)).trans (le_abs_self (f x))) (abs_nonneg (f x)))
        (hb.nonneg x y))
      ((hb.summable x).mul_right |f x|)
  · rw [Finsupp.notMem_support_iff.mp hx, zero_sub, max_eq_right (neg_nonpos.mpr (hf y)), mul_zero]

/-- Symmetry identity equating the positive-part difference sum to half the absolute difference sum
for a symmetric graph weight $b$. -/
theorem tsum_weight_mul_max_sub_zero_eq_half {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) :
    (∑' q : X × X, b q.1 q.2 * max (f q.1 - f q.2) 0) =
      (1 / 2) * ∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| := by
  let g : X × X → ℝ := fun q ↦ b q.1 q.2 * max (f q.1 - f q.2) 0
  have hg : Summable g := summable_weight_mul_max_sub_zero hb f
  have hg_swap : Summable fun q : X × X ↦ g (Equiv.prodComm X X q) :=
    (Equiv.prodComm X X).summable_iff.mpr hg
  have hadd : (∑' q : X × X, g q) + (∑' q : X × X, g (Equiv.prodComm X X q)) =
      ∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| := by
    rw [← hg.tsum_add hg_swap]
    refine tsum_congr fun q ↦ ?_
    dsimp only [g, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hb.symm q.2 q.1, ← mul_add]
    congr 1
    rcases le_total 0 (f q.1 - f q.2) with h | h
    · rw [max_eq_left h, show f q.2 - f q.1 = -(f q.1 - f q.2) by ring,
        max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, show f q.2 - f q.1 = -(f q.1 - f q.2) by ring,
        max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  rw [(Equiv.prodComm X X).tsum_eq g] at hadd
  change (∑' q : X × X, g q) = _
  linarith

/-- **Discrete coarea formula for nonnegative functions**: whenever $f \in C_c(X)$ satisfies
$f \ge 0$, $\int_0^\infty \sigma(\partial \Omega_t(f))\,dt =
\frac{1}{2} \sum_{(x, y) \in X \times X} b(x, y) |f(x) - f(y)|$. -/
theorem coarea_edgeBoundaryMeasure_of_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b)
    {f : X →₀ ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∫ t in Set.Ioi (0 : ℝ), edgeBoundaryMeasure b (superlevelFinset f t)) =
      (1 / 2) * ∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| := by
  rw [coarea_edgeBoundaryMeasure_eq_tsum_max_of_nonneg hb hf,
    tsum_weight_mul_max_sub_zero_eq_half hb f]

/-- **Discrete coarea identity for signed functions**: for arbitrary $f \in C_c(X)$,
$\int_0^\infty \sigma(\partial \Omega_t(f))\,dt =
\frac{1}{2} \sum_{(x, y) \in X \times X} b(x, y) ||f(x)| - |f(y)||$. -/
theorem coarea_edgeBoundaryMeasure_eq {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), edgeBoundaryMeasure b (superlevelFinset f t)) =
      (1 / 2) * ∑' q : X × X, b q.1 q.2 * |(|f q.1| - |f q.2|)| := by
  let af : X →₀ ℝ := f.mapRange abs abs_zero
  have hsupp : ∀ t : ℝ, superlevelFinset af t = superlevelFinset f t := fun t ↦ by
    ext x; simp [af, mem_superlevelFinset_iff]
  simp_rw [← hsupp]
  exact coarea_edgeBoundaryMeasure_of_nonneg hb (fun x ↦ abs_nonneg (f x))

/-- **Discrete coarea inequality for signed functions**: for arbitrary $f \in C_c(X)$,
$\int_0^\infty \sigma(\partial \Omega_t(f))\,dt \le
\frac{1}{2} \sum_{(x, y) \in X \times X} b(x, y) |f(x) - f(y)|$. -/
theorem coarea_edgeBoundaryMeasure_le {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), edgeBoundaryMeasure b (superlevelFinset f t)) ≤
      (1 / 2) * ∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| := by
  rw [coarea_edgeBoundaryMeasure_eq hb f]
  have hle : (∑' q : X × X, b q.1 q.2 * |(|f q.1| - |f q.2|)|) ≤
      ∑' q : X × X, b q.1 q.2 * |f q.1 - f q.2| :=
    ((summable_weight_mul_abs_sub hb (f.mapRange abs abs_zero)).congr
      (fun _ ↦ rfl)).tsum_le_tsum
      (fun q : X × X ↦ mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le (f q.1) (f q.2))
        (hb.nonneg q.1 q.2))
      (summable_weight_mul_abs_sub hb f)
  linarith

private lemma rpow_add_sub_rpow_mono {u x δ s : ℝ} (hu : 0 ≤ u) (hux : u ≤ x) (hδ : 0 ≤ δ)
    (hs : 1 ≤ s) :
    (u + δ) ^ s - u ^ s ≤ (x + δ) ^ s - x ^ s := by
  let L : ℝ := x - u + δ
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  rcases hL_nn.eq_or_lt with hL0 | hL_pos
  · have hux_eq : u = x := by dsimp [L] at hL0; linarith
    rw [hux_eq]
  · let w₁ : ℝ := (x - u) / L
    let w₂ : ℝ := δ / L
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hux) hL_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg hδ hL_pos.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp [w₁, w₂, L]; rw [← add_div, div_self hL_pos.ne']
    have hu_mem : u ∈ Set.Ici (0 : ℝ) := hu
    have hxd_mem : x + δ ∈ Set.Ici (0 : ℝ) := by change 0 ≤ x + δ; linarith
    have hc1 := (convexOn_rpow hs).2 hu_mem hxd_mem hw₁ hw₂ hw_sum
    have hc2 := (convexOn_rpow hs).2 hu_mem hxd_mem hw₂ hw₁ (by rw [add_comm]; exact hw_sum)
    have hp1 : w₁ • u + w₂ • (x + δ) = u + δ := by
      simp only [smul_eq_mul, w₁, w₂, L]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL_pos.ne']; ring
    have hp2 : w₂ • u + w₁ • (x + δ) = x := by
      simp only [smul_eq_mul, w₁, w₂, L]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL_pos.ne']; ring
    rw [hp1] at hc1; rw [hp2] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    have hu_s : w₁ * u ^ s + w₂ * u ^ s = u ^ s := by linear_combination u ^ s * hw_sum
    have hxd_s : w₂ * (x + δ) ^ s + w₁ * (x + δ) ^ s = (x + δ) ^ s := by
      linear_combination (x + δ) ^ s * hw_sum
    linarith

private lemma mul_rpow_sub_le_rpow_add_sub {u a c δ s : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (huc : u * c ≤ a) (hs : 1 ≤ s) :
    c ^ s * ((u + δ) ^ s - u ^ s) ≤ (a + c * δ) ^ s - a ^ s := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [Real.zero_rpow hs_pos.ne', zero_mul, zero_mul, add_zero, sub_self]
  · have ha_div : u ≤ a / c := (le_div_iff₀ hc_pos).mpr huc
    have ha_nn : 0 ≤ a / c := hu.trans ha_div
    have hmul := mul_le_mul_of_nonneg_left (rpow_add_sub_rpow_mono hu ha_div hδ hs)
      (Real.rpow_nonneg hc_pos.le s)
    have h1 : c ^ s * (a / c + δ) ^ s = (a + c * δ) ^ s := by
      rw [← Real.mul_rpow hc_pos.le (add_nonneg ha_nn hδ)]; congr 1; field_simp [hc_pos.ne']
    have h2 : c ^ s * (a / c) ^ s = a ^ s := by
      rw [← Real.mul_rpow hc_pos.le ha_nn, mul_div_cancel₀ a hc_pos.ne']
    linarith

/-- **Layer-cake $\ell^s$-norm inequality**: for a locally summable graph weight $b$, finitely
supported $f \in C_c(X)$, and $s \ge 1$,
$\left(\sum_{x \in \mathrm{supp}(f)} |f(x)|^s \deg_b(x)\right)^{1 / s} \le
\int_0^\infty \mu(\Omega_t(f))^{1 / s}\,dt$. -/
theorem layerCake_norm_le_integral_vertexMeasure_rpow {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) {s : ℝ} (hs : 1 ≤ s) :
    (∑ x ∈ f.support, |f x| ^ s * weightedDegree b x) ^ (1 / s) ≤
      ∫ t in Set.Ioi (0 : ℝ), (vertexMeasure b (superlevelFinset f t)) ^ (1 / s) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h_inv_pos : 0 < 1 / s := one_div_pos.mpr hs_pos
  obtain ⟨-, m, t, ht0, hfx, hint_eq⟩ :=
    integrableOn_and_integral_comp_superlevelFinset f (fun Ω ↦ (vertexMeasure b Ω) ^ (1 / s))
      (by rw [vertexMeasure_empty, Real.zero_rpow h_inv_pos.ne'])
  rw [hint_eq]
  let I : Fin m → ℝ := fun k ↦ vertexMeasure b (superlevelFinset f (t k.succ))
  have hI_nn : ∀ k : Fin m, 0 ≤ I k := fun _ ↦ vertexMeasure_nonneg hb _
  let c : Fin m → ℝ := fun k ↦ (I k) ^ (1 / s)
  have hc_nn : ∀ k : Fin m, 0 ≤ c k := fun k ↦ Real.rpow_nonneg (hI_nn k) _
  let H : Fin (m + 1) → ℝ := fun i ↦
    ∑ j : Fin m, if j.castSucc < i then (t j.succ - t j.castSucc) * c j else 0
  have hH_last : H (Fin.last m) = ∑ k : Fin m, (t k.succ - t k.castSucc) * c k :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hlt : k.castSucc < Fin.last m := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact k.isLt
      simp [hlt]
  have hH_succ : ∀ k : Fin m, H k.succ = H k.castSucc + (t k.succ - t k.castSucc) * c k := by
    intro k; dsimp only [H]
    have hsplit : ∀ j : Fin m,
        (if j.castSucc < k.succ then (t j.succ - t j.castSucc) * c j else 0) =
          (if j.castSucc < k.castSucc then (t j.succ - t j.castSucc) * c j else 0) +
            (if j = k then (t j.succ - t j.castSucc) * c j else 0) := fun j ↦ by
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have h1 : j.castSucc < k.succ := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
        simp [h1, Fin.castSucc_lt_castSucc_iff.mpr hlt, hlt.ne]
      · simp
      · have h1 : ¬ j.castSucc < k.succ := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
        simp [h1, Fin.castSucc_lt_castSucc_iff, hgt.not_gt, hgt.ne']
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  have hH_lower : ∀ k : Fin m, t k.castSucc * c k ≤ H k.castSucc := by
    intro k
    have htele : t k.castSucc =
        ∑ j : Fin m, if j.succ ≤ k.castSucc ∧ (0 : Fin (m + 1)) < j.succ then
          t j.succ - t j.castSucc else 0 := by
      have hs0 := sum_fin_sub_ite t k.castSucc 0
      simp only [Fin.zero_le, ↓reduceIte, ht0, sub_zero] at hs0
      exact hs0.symm
    rw [htele, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hiff : (j.succ ≤ k.castSucc ∧ (0 : Fin (m + 1)) < j.succ) ↔
        j.castSucc < k.castSucc := by
      rw [and_iff_left (Fin.succ_pos j), Fin.le_def, Fin.val_succ, Fin.val_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.lt_def]
      omega
    by_cases hj : j.castSucc < k.castSucc
    · simp only [hiff.mpr hj, hj, and_self, ↓reduceIte]
      have hjle : j.succ ≤ k.succ :=
        Fin.succ_le_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hj).le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hI_nn k)
        (vertexMeasure_mono hb (superlevelFinset_antitone f (t.monotone hjle))) h_inv_pos.le)
        (sub_nonneg.mpr (t.monotone (Fin.castSucc_le_succ j)))
    · simp only [mt hiff.mp hj, hj, ↓reduceIte, zero_mul, le_rfl]
  have hstep_rpow : ∀ k : Fin m,
      ((t k.succ) ^ s - (t k.castSucc) ^ s) * I k ≤ (H k.succ) ^ s - (H k.castSucc) ^ s := by
    intro k
    have hc_pow : (c k) ^ s = I k := by
      dsimp [c]; rw [← Real.rpow_mul (hI_nn k), one_div_mul_cancel hs_pos.ne', Real.rpow_one]
    have hkey := mul_rpow_sub_le_rpow_add_sub (ht0 ▸ t.monotone (Fin.zero_le _)) (hc_nn k)
      (sub_nonneg.mpr (t.monotone (Fin.castSucc_le_succ k))) (hH_lower k) hs
    rw [add_sub_cancel, hc_pow, show H k.castSucc + c k * (t k.succ - t k.castSucc) = H k.succ
      from by rw [hH_succ k]; ring] at hkey
    linarith
  have hsum_I : ∑ x ∈ f.support, |f x| ^ s * weightedDegree b x =
      ∑ k : Fin m, ((t k.succ) ^ s - (t k.castSucc) ^ s) * I k := by
    have hId : ∀ k : Fin m, ((t k.succ) ^ s - (t k.castSucc) ^ s) * I k =
        ∑ x ∈ f.support,
          if t k.succ ≤ |f x| then ((t k.succ) ^ s - (t k.castSucc) ^ s) * weightedDegree b x
          else 0 := fun k ↦ by
      rw [show I k = vertexMeasure b (superlevelFinset f (t k.succ)) from rfl,
        vertexMeasure_def, superlevelFinset_def, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    simp_rw [hId]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨a, ha⟩ := hfx x; rw [← ha]
    have hpull : (∑ k : Fin m,
        if t k.succ ≤ t a then ((t k.succ) ^ s - (t k.castSucc) ^ s) * weightedDegree b x
        else 0) =
        (∑ k : Fin m, if k.succ ≤ a ∧ (0 : Fin (m + 1)) < k.succ then
          (t k.succ) ^ s - (t k.castSucc) ^ s else 0) * weightedDegree b x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [t.le_iff_le, Fin.succ_pos]
    have hs0 := sum_fin_sub_ite (fun i ↦ (t i) ^ s) a 0
    simp only [Fin.zero_le, ↓reduceIte, ht0, Real.zero_rpow hs_pos.ne', sub_zero] at hs0
    rw [hpull, hs0]
  have htotal_s : ∑ x ∈ f.support, |f x| ^ s * weightedDegree b x ≤ (H (Fin.last m)) ^ s := by
    rw [hsum_I]
    calc ∑ k : Fin m, ((t k.succ) ^ s - (t k.castSucc) ^ s) * I k
        ≤ ∑ k : Fin m, ((H k.succ) ^ s - (H k.castSucc) ^ s) :=
          Finset.sum_le_sum fun k _ ↦ hstep_rpow k
      _ = (H (Fin.last m)) ^ s - (H 0) ^ s := sum_fin_sub (fun i ↦ (H i) ^ s)
      _ = (H (Fin.last m)) ^ s := by simp [H, Real.zero_rpow hs_pos.ne']
  have hLHS_nn : 0 ≤ ∑ x ∈ f.support, |f x| ^ s * weightedDegree b x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s)
      (weightedDegree_nonneg hb x)
  have hH_nn : 0 ≤ H (Fin.last m) := hH_last ▸ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (t.monotone (Fin.castSucc_le_succ k))) (hc_nn k)
  calc (∑ x ∈ f.support, |f x| ^ s * weightedDegree b x) ^ (1 / s)
      ≤ ((H (Fin.last m)) ^ s) ^ (1 / s) := Real.rpow_le_rpow hLHS_nn htotal_s h_inv_pos.le
    _ = H (Fin.last m) := by
        rw [← Real.rpow_mul hH_nn, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    _ = ∑ k : Fin m, (t k.succ - t k.castSucc) * c k := hH_last

end CoareaAndLayerCake

end WeightedGraph
