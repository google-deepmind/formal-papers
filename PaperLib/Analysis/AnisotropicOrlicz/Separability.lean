module

public import PaperLib.Analysis.AnisotropicOrlicz.Duality

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Separability of $E^\phi$ on Bounded Intervals

Separability of `anisoOrliczFiniteSubmodule E φ (volume.restrict (Ioo 0 T))` for
finite-dimensional `E` and `0 < T` via rational-endpoint step functions taking values in a
countable dense sequence.

## Main declarations

* `MeasureTheory.separableSpace_anisoOrliczFiniteSubmodule_Ioo`.

## References

* Stefania M. Demaria, Fernando D. Mazzone, *Existence of periodic solutions for Hamiltonian
  inclusion systems using Clarke duality*, arXiv:2608.19289 (2026) (source licensed under CC BY
  4.0).
-/

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

public noncomputable section

section Separability

private lemma exists_denseSeq_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ q : ℕ → E, q 0 = 0 ∧ DenseRange q := by
  obtain ⟨q', hq'⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨Nat.rec 0 (fun n _ ↦ q' n), rfl, ?_⟩
  rw [denseRange_iff_closure_range] at hq' ⊢
  refine Set.eq_univ_of_univ_subset fun x _ ↦ ?_
  have hx : x ∈ closure (Set.range q') := by rw [hq']; trivial
  exact closure_mono (Set.range_subset_iff.2 fun n ↦ Set.mem_range.2 ⟨n + 1, rfl⟩) hx

private def stepFn {E : Type*} [AddCommMonoid E] (q : ℕ → E) (L : List ((ℚ × ℚ) × ℕ)) (t : ℝ) :
    E :=
  (L.map fun p ↦ (Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)).indicator (fun _ ↦ q p.2) t).sum

private lemma stepFn_nil {E : Type*} [AddCommMonoid E] (q : ℕ → E) (t : ℝ) :
    stepFn q [] t = 0 := rfl

private lemma stepFn_cons {E : Type*} [AddCommMonoid E] (q : ℕ → E) (p : (ℚ × ℚ) × ℕ)
    (L : List ((ℚ × ℚ) × ℕ)) (t : ℝ) :
    stepFn q (p :: L) t =
      (Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)).indicator (fun _ ↦ q p.2) t + stepFn q L t := rfl

private lemma stepFn_append {E : Type*} [AddCommMonoid E] (q : ℕ → E)
    (L₁ L₂ : List ((ℚ × ℚ) × ℕ)) (t : ℝ) :
    stepFn q (L₁ ++ L₂) t = stepFn q L₁ t + stepFn q L₂ t := by
  simp [stepFn, List.map_append, List.sum_append]

private lemma stepFn_norm_le {E : Type*} [NormedAddCommGroup E] (q : ℕ → E)
    (L : List ((ℚ × ℚ) × ℕ)) (t : ℝ) :
    ‖stepFn q L t‖ ≤ (L.map fun p ↦ ‖q p.2‖).sum := by
  induction L with
  | nil => simp [stepFn_nil]
  | cons p rest ih =>
      simp only [stepFn_cons, List.map_cons, List.sum_cons]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      by_cases ht : t ∈ Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]

private lemma measurable_stepFn {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (q : ℕ → E) (L : List ((ℚ × ℚ) × ℕ)) :
    Measurable (stepFn q L) := by
  induction L with
  | nil => exact measurable_const
  | cons p L ih => exact (measurable_const.indicator measurableSet_Ioo).add ih

private def unionIoo (Is : List (ℚ × ℚ)) : Set ℝ :=
  ⋃ p ∈ Is, Set.Ioo (p.1 : ℝ) (p.2 : ℝ)

private lemma unionIoo_nil : unionIoo [] = ∅ := by simp [unionIoo]

private lemma unionIoo_cons (p : ℚ × ℚ) (Ps : List (ℚ × ℚ)) :
    unionIoo (p :: Ps) = Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ∪ unionIoo Ps := by
  simp [unionIoo]

private lemma unionIoo_append (Is Js : List (ℚ × ℚ)) :
    unionIoo (Is ++ Js) = unionIoo Is ∪ unionIoo Js := by
  ext t
  simp only [unionIoo, Set.mem_iUnion, List.mem_append, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨p, hp | hp, htp⟩
    · exact Or.inl ⟨p, hp, htp⟩
    · exact Or.inr ⟨p, hp, htp⟩
  · rintro (⟨p, hp, htp⟩ | ⟨p, hp, htp⟩)
    · exact ⟨p, Or.inl hp, htp⟩
    · exact ⟨p, Or.inr hp, htp⟩

private lemma measurableSet_unionIoo (Is : List (ℚ × ℚ)) : MeasurableSet (unionIoo Is) := by
  induction Is with
  | nil => simp [unionIoo_nil]
  | cons p Ps ih => rw [unionIoo_cons]; exact measurableSet_Ioo.union ih

private lemma inter_unionIoo (p : ℚ × ℚ) (Ps : List (ℚ × ℚ)) :
    Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ unionIoo Ps =
      unionIoo (Ps.map fun r ↦ (max p.1 r.1, min p.2 r.2)) := by
  ext t
  simp only [unionIoo, Set.mem_inter_iff, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨⟨h1, h2⟩, r, hr, h3, h4⟩
    exact ⟨(max p.1 r.1, min p.2 r.2), ⟨r, hr, rfl⟩, by simp [Set.mem_Ioo, h1, h2, h3, h4]⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, ht⟩
    simp only [Rat.cast_max, Rat.cast_min, Set.mem_Ioo, max_lt_iff, lt_min_iff] at ht
    exact ⟨⟨ht.1.1, ht.2.1⟩, r, hr, ht.1.2, ht.2.2⟩

private lemma indicator_union_eq {α E : Type*} [AddCommGroup E] (A B : Set α) (y : E) (t : α) :
    (A ∪ B).indicator (fun _ ↦ y) t =
      A.indicator (fun _ ↦ y) t + B.indicator (fun _ ↦ y) t +
        (A ∩ B).indicator (fun _ ↦ (-y)) t := by
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp [ha, hb]

private lemma exists_stepFn_approx_unionIoo_len {E : Type*} [NormedAddCommGroup E]
    {q : ℕ → E} (hq : DenseRange q)
    (n : ℕ) (Is : List (ℚ × ℚ)) (hlen : Is.length ≤ n) (y : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : List ((ℚ × ℚ) × ℕ),
      (∀ t ∉ unionIoo Is, stepFn q L t = 0) ∧
      (∀ t, ‖(unionIoo Is).indicator (fun _ ↦ y) t - stepFn q L t‖ ≤ δ) := by
  induction n generalizing Is y δ with
  | zero =>
      cases Is with
      | nil => refine ⟨[], fun _ _ ↦ rfl, fun t ↦ by simp [unionIoo_nil, stepFn_nil, hδ.le]⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      cases Is with
      | nil => refine ⟨[], fun _ _ ↦ rfl, fun t ↦ by simp [unionIoo_nil, stepFn_nil, hδ.le]⟩
      | cons p Ps =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          obtain ⟨m, hm⟩ := hq.exists_dist_lt y (div_pos hδ three_pos)
          rw [dist_eq_norm] at hm
          obtain ⟨L₁, hL₁_supp, hL₁⟩ := ih Ps hlen y (div_pos hδ three_pos)
          obtain ⟨L₂, hL₂_supp, hL₂⟩ :=
            ih (Ps.map fun r ↦ (max p.1 r.1, min p.2 r.2)) (by simpa using hlen) (-y)
              (div_pos hδ three_pos)
          refine ⟨(p, m) :: (L₁ ++ L₂), fun t ht ↦ ?_, fun t ↦ ?_⟩
          · rw [unionIoo_cons, Set.mem_union, not_or] at ht
            rw [stepFn_cons, stepFn_append, indicator_of_notMem ht.1, hL₁_supp t ht.2,
              hL₂_supp t (fun hmem ↦ ht.2 ((inter_unionIoo p Ps ▸ hmem).2)), add_zero, add_zero]
          · rw [unionIoo_cons, indicator_union_eq, inter_unionIoo, stepFn_cons, stepFn_append]
            have hterm1 : ‖(Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ y) t -
                (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ q m) t‖ ≤ δ / 3 := by
              by_cases ht : t ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)
              · simp only [indicator_of_mem ht]; exact hm.le
              · simp [indicator_of_notMem ht, (div_pos hδ three_pos).le]
            have hsplit : (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ y) t +
                (unionIoo Ps).indicator (fun _ ↦ y) t +
                (unionIoo (Ps.map fun r ↦ (max p.1 r.1, min p.2 r.2))).indicator (fun _ ↦ (-y)) t -
                ((Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ q m) t +
                  (stepFn q L₁ t + stepFn q L₂ t)) =
                ((Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ y) t -
                  (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ q m) t) +
                ((unionIoo Ps).indicator (fun _ ↦ y) t - stepFn q L₁ t) +
                ((unionIoo (Ps.map fun r ↦ (max p.1 r.1, min p.2 r.2))).indicator (fun _ ↦ (-y)) t -
                  stepFn q L₂ t) := by abel
            rw [hsplit]
            have h12 := (norm_add_le
              ((Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ y) t -
                (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)).indicator (fun _ ↦ q m) t)
              ((unionIoo Ps).indicator (fun _ ↦ y) t - stepFn q L₁ t)).trans
              (add_le_add hterm1 (hL₁ t))
            have h123 := (norm_add_le _
              ((unionIoo (Ps.map fun r ↦ (max p.1 r.1, min p.2 r.2))).indicator (fun _ ↦ (-y)) t -
                stepFn q L₂ t)).trans (add_le_add h12 (hL₂ t))
            linarith

private lemma exists_stepFn_approx_unionIoo {E : Type*} [NormedAddCommGroup E]
    {q : ℕ → E} (hq : DenseRange q)
    (Is : List (ℚ × ℚ)) (y : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : List ((ℚ × ℚ) × ℕ),
      (∀ t ∉ unionIoo Is, stepFn q L t = 0) ∧
      (∀ t, ‖(unionIoo Is).indicator (fun _ ↦ y) t - stepFn q L t‖ ≤ δ) :=
  exists_stepFn_approx_unionIoo_len hq Is.length Is le_rfl y hδ

private def diffSingleIoo (Is : List (ℚ × ℚ)) (r : ℚ × ℚ) : List (ℚ × ℚ) :=
  Is.flatMap fun p ↦ [(p.1, min p.2 r.1), (max p.1 r.2, p.2)]

private def diffIoo (Is Js : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  Js.foldl diffSingleIoo Is

private lemma unionIoo_diffSingleIoo_subset (Is : List (ℚ × ℚ)) (r : ℚ × ℚ) :
    unionIoo (diffSingleIoo Is r) ⊆ unionIoo Is \ Set.Ioo (r.1 : ℝ) (r.2 : ℝ) := by
  intro t ht
  simp only [unionIoo, diffSingleIoo, Set.mem_iUnion, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, exists_prop] at ht
  obtain ⟨_, ⟨p, hp, rfl | rfl⟩, ht_in⟩ := ht
  · simp only [Rat.cast_min, Set.mem_Ioo, lt_min_iff] at ht_in
    exact ⟨Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, ht_in.1, ht_in.2.1⟩⟩,
      by simp [Set.mem_Ioo, not_lt.2 ht_in.2.2.le]⟩
  · simp only [Rat.cast_max, Set.mem_Ioo, max_lt_iff] at ht_in
    exact ⟨Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, ht_in.1.1, ht_in.2⟩⟩,
      by simp [Set.mem_Ioo, not_lt.2 ht_in.1.2.le]⟩

private lemma unionIoo_diffIoo_subset (Is Js : List (ℚ × ℚ)) :
    unionIoo (diffIoo Is Js) ⊆ unionIoo Is \ unionIoo Js := by
  induction Js generalizing Is with
  | nil => simp [diffIoo, unionIoo_nil]
  | cons r Rs ih =>
      simp only [diffIoo, List.foldl_cons, unionIoo_cons]
      intro t ht
      have h1 := ih (diffSingleIoo Is r) ht
      have h2 := unionIoo_diffSingleIoo_subset Is r h1.1
      exact ⟨h2.1, fun h_or ↦ h_or.elim h2.2 h1.2⟩

private lemma unionIoo_diffSingleIoo_ae (Is : List (ℚ × ℚ)) (r : ℚ × ℚ) :
    (unionIoo (diffSingleIoo Is r) : Set ℝ) =ᵐ[volume]
      (unionIoo Is \ Set.Ioo (r.1 : ℝ) (r.2 : ℝ)) := by
  have hsub := unionIoo_diffSingleIoo_subset Is r
  have hdiff : (unionIoo Is \ Set.Ioo (r.1 : ℝ) (r.2 : ℝ)) \ unionIoo (diffSingleIoo Is r) ⊆
      ({(r.1 : ℝ), (r.2 : ℝ)} : Set ℝ) := by
    intro t ⟨⟨ht_Is, ht_not⟩, ht_not_diff⟩
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    simp only [unionIoo, Set.mem_iUnion, exists_prop] at ht_Is
    obtain ⟨p, hp, hp1, hp2⟩ := ht_Is
    simp only [Set.mem_Ioo, not_and_or, not_lt] at ht_not
    simp only [unionIoo, diffSingleIoo, Set.mem_iUnion, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, exists_prop, not_exists, not_and] at ht_not_diff
    rcases ht_not with hle1 | hge2
    · refine ht_not_diff (p.1, min p.2 r.1) ⟨p, hp, Or.inl rfl⟩ ?_
      simp [Set.mem_Ioo, hp1, hp2, lt_of_le_of_ne hle1 hne.1]
    · refine ht_not_diff (max p.1 r.2, p.2) ⟨p, hp, Or.inr rfl⟩ ?_
      simp [Set.mem_Ioo, hp1, hp2, lt_of_le_of_ne hge2 (Ne.symm hne.2)]
  have hnull := measure_mono_null hdiff ((Set.finite_singleton _ |>.insert _).measure_zero volume)
  change ∀ᵐ t ∂volume, t ∈ unionIoo (diffSingleIoo Is r) ↔
    t ∈ unionIoo Is \ Set.Ioo (r.1 : ℝ) (r.2 : ℝ)
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, not_iff] at ht
  by_cases h1 : t ∈ unionIoo (diffSingleIoo Is r)
  · exact False.elim ((ht.mpr (hsub h1)) h1)
  · exact ⟨ht.mp h1, h1⟩

private lemma unionIoo_diffIoo_ae (Is Js : List (ℚ × ℚ)) :
    (unionIoo (diffIoo Is Js) : Set ℝ) =ᵐ[volume] (unionIoo Is \ unionIoo Js) := by
  induction Js generalizing Is with
  | nil => simp [diffIoo, unionIoo_nil]
  | cons r Rs ih =>
      simp only [diffIoo, List.foldl_cons, unionIoo_cons]
      refine (ih (diffSingleIoo Is r)).trans ?_
      filter_upwards [unionIoo_diffSingleIoo_ae Is r] with t ht
      rw [Set.mem_sdiff, ht, Set.mem_sdiff, Set.mem_sdiff, Set.mem_union]
      tauto

private lemma exists_rat_unionIoo_symmDiff_lt {A : Set ℝ} (hA : MeasurableSet A)
    {T : ℝ} (hAT : A ⊆ Set.Ioo 0 T) {η : ℝ} (hη : 0 < η) :
    ∃ Is : List (ℚ × ℚ), volume (symmDiff A (unionIoo Is)) < ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := half_pos hη
  have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono hAT) (by simp)
  obtain ⟨U, hAU, hU_open, hU_lt⟩ :=
    A.exists_isOpen_lt_of_lt (volume A + ENNReal.ofReal (η / 2))
      (ENNReal.lt_add_right hA_fin.ne (ENNReal.ofReal_pos.2 hη2).ne')
  let U' : Set ℝ := U ∩ Set.Ioo 0 T
  have hU'_open : IsOpen U' := hU_open.inter isOpen_Ioo
  have hAU' : A ⊆ U' := Set.subset_inter hAU hAT
  have hU'_fin : volume U' < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp)
  have hU'_diff : volume (U' \ A) ≤ ENNReal.ofReal (η / 2) := by
    calc volume (U' \ A) ≤ volume (U \ A) :=
          measure_mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
      _ = volume U - volume A := measure_sdiff hAU hA.nullMeasurableSet hA_fin.ne
      _ ≤ (volume A + ENNReal.ofReal (η / 2)) - volume A := tsub_le_tsub_right hU_lt.le _
      _ = ENNReal.ofReal (η / 2) := ENNReal.add_sub_cancel_left hA_fin.ne
  have hU'_diff_ne_top : volume (U' \ A) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU'_fin).ne
  obtain ⟨S, hS_sub, hS_eq⟩ := Real.isTopologicalBasis_Ioo_rat.open_eq_sUnion hU'_open
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · refine ⟨[], ?_⟩
    rw [Set.sUnion_empty] at hS_eq
    have hA_emp : A = ∅ := Set.subset_empty_iff.mp (hS_eq ▸ hAU')
    simp [hA_emp, unionIoo_nil, hη]
  have hB_cnt : (⋃ (a : ℚ) (b : ℚ) (_ : a < b),
      ({Set.Ioo (a : ℝ) (b : ℝ)} : Set (Set ℝ))).Countable :=
    Set.countable_iUnion fun a ↦ Set.countable_iUnion fun b ↦
      Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  obtain ⟨f, hf_surj⟩ := (hB_cnt.mono hS_sub).exists_eq_range hS_ne
  have hf_mem : ∀ n : ℕ, f n ∈ S := fun n ↦ hf_surj ▸ Set.mem_range_self n
  have hU'_iUnion : U' = ⋃ n : ℕ, f n := by rw [hS_eq, hf_surj, Set.sUnion_range]
  let W_cum : ℕ → Set ℝ := fun N ↦ ⋃ n ∈ Finset.range N, f n
  have hW_union : (⋃ N : ℕ, W_cum N) = U' := by
    rw [hU'_iUnion]
    ext t
    simp only [W_cum, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, n, _, htn⟩ ↦ ⟨n, htn⟩, fun ⟨n, htn⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, htn⟩⟩
  have hW_mono : Monotone W_cum := fun N₁ N₂ hN ↦
    Set.biUnion_mono (Finset.range_mono hN) fun _ _ ↦ Subset.rfl
  have htend_U' : Tendsto (fun N : ℕ ↦ volume (W_cum N)) atTop (𝓝 (volume U')) := by
    rw [← hW_union]
    exact tendsto_measure_iUnion_atTop hW_mono
  have htend_diff : Tendsto (fun N : ℕ ↦ volume (U' \ W_cum N)) atTop (𝓝 0) := by
    have heq : ∀ N : ℕ, volume (U' \ W_cum N) = volume U' - volume (W_cum N) := by
      intro N
      have hsub : W_cum N ⊆ U' := hW_union ▸ Set.subset_iUnion W_cum N
      have hW_meas : MeasurableSet (W_cum N) := Finset.measurableSet_biUnion _ fun n _ ↦
        (Real.isTopologicalBasis_Ioo_rat.isOpen (hS_sub (hf_mem n))).measurableSet
      exact measure_sdiff hsub hW_meas.nullMeasurableSet
        (lt_of_le_of_lt (measure_mono hsub) hU'_fin).ne
    simp_rw [heq]
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds htend_U' (Or.inl hU'_fin.ne)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (htend_diff.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη2)))
  have hex_rat : ∀ n : ℕ, ∃ r : ℚ × ℚ, f n = Set.Ioo (r.1 : ℝ) (r.2 : ℝ) := by
    intro n
    have hmem := hS_sub (hf_mem n)
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hmem
    obtain ⟨a, b, _, hab⟩ := hmem
    exact ⟨(a, b), hab⟩
  choose r hr using hex_rat
  refine ⟨(List.range N).map r, ?_⟩
  have hunion_eq : unionIoo ((List.range N).map r) = W_cum N := by
    ext t
    simp only [unionIoo, W_cum, Set.mem_iUnion, List.mem_map, List.mem_range, Finset.mem_range,
      exists_prop]
    exact ⟨fun ⟨_, ⟨n, hn, rfl⟩, ht⟩ ↦ ⟨n, hn, (hr n).symm ▸ ht⟩,
      fun ⟨n, hn, ht⟩ ↦ ⟨r n, ⟨n, hn, rfl⟩, (hr n) ▸ ht⟩⟩
  rw [hunion_eq]
  have hVU' : W_cum N ⊆ U' := hW_union ▸ Set.subset_iUnion W_cum N
  have hsymm_sub : symmDiff A (W_cum N) ⊆ (U' \ A) ∪ (U' \ W_cum N) := by
    intro t ht
    rw [Set.mem_symmDiff] at ht
    rcases ht with ⟨htA, htV⟩ | ⟨htV, htA⟩
    · exact Or.inr ⟨hAU' htA, htV⟩
    · exact Or.inl ⟨hVU' htV, htA⟩
  calc volume (symmDiff A (W_cum N))
      ≤ volume ((U' \ A) ∪ (U' \ W_cum N)) := measure_mono hsymm_sub
    _ ≤ volume (U' \ A) + volume (U' \ W_cum N) := measure_union_le _ _
    _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        ENNReal.add_lt_add_of_le_of_lt hU'_diff_ne_top hU'_diff (hN N le_rfl)
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]

private def disjIooAux {E : Type*} (rawIs : E → List (ℚ × ℚ)) :
    List E → List (ℚ × ℚ) → List (List (ℚ × ℚ))
  | [], _ => []
  | c :: rest, prev =>
      let cur := diffIoo (rawIs c) prev
      cur :: disjIooAux rawIs rest (cur ++ prev)

private lemma disjIooAux_props {E : Type*} (rawIs : E → List (ℚ × ℚ)) (l : List E)
    (prev : List (ℚ × ℚ)) :
    (∀ i j, i < l.length → j < l.length → i ≠ j →
      Disjoint (unionIoo ((disjIooAux rawIs l prev).getD i []))
        (unionIoo ((disjIooAux rawIs l prev).getD j []))) ∧
    (∀ i, i < l.length →
      Disjoint (unionIoo ((disjIooAux rawIs l prev).getD i [])) (unionIoo prev)) := by
  induction l generalizing prev with
  | nil => refine ⟨by simp, by simp⟩
  | cons c rest ih =>
      let cur := diffIoo (rawIs c) prev
      have hcur_disj : Disjoint (unionIoo cur) (unionIoo prev) := by
        rw [Set.disjoint_left]
        exact fun t ht_cur ht_prev ↦ (unionIoo_diffIoo_subset (rawIs c) prev ht_cur).2 ht_prev
      obtain ⟨ih_pair, ih_prev⟩ := ih (cur ++ prev)
      refine ⟨?_, ?_⟩
      · intro i j hi hj hij
        cases i with
        | zero =>
            cases j with
            | zero => exact False.elim (hij rfl)
            | succ j' =>
                simp only [disjIooAux, List.getD_cons_zero, List.getD_cons_succ]
                have hd := ih_prev j' (Nat.succ_lt_succ_iff.1 hj)
                rw [unionIoo_append, disjoint_union_right] at hd
                exact hd.1.symm
        | succ i' =>
            cases j with
            | zero =>
                simp only [disjIooAux, List.getD_cons_zero, List.getD_cons_succ]
                have hd := ih_prev i' (Nat.succ_lt_succ_iff.1 hi)
                rw [unionIoo_append, disjoint_union_right] at hd
                exact hd.1
            | succ j' =>
                simp only [disjIooAux, List.getD_cons_succ]
                exact ih_pair i' j' (Nat.succ_lt_succ_iff.1 hi) (Nat.succ_lt_succ_iff.1 hj)
                  (fun h ↦ hij (congrArg Nat.succ h))
      · intro i hi
        cases i with
        | zero => simp only [disjIooAux, List.getD_cons_zero]; exact hcur_disj
        | succ i' =>
            simp only [disjIooAux, List.getD_cons_succ]
            have hd := ih_prev i' (Nat.succ_lt_succ_iff.1 hi)
            rw [unionIoo_append, disjoint_union_right] at hd
            exact hd.2

private lemma disjIooAux_getD_subset {E : Type*} (rawIs : E → List (ℚ × ℚ)) (l : List E)
    (prev : List (ℚ × ℚ)) (i : ℕ) (hi : i < l.length) :
    unionIoo ((disjIooAux rawIs l prev).getD i []) ⊆ unionIoo (rawIs l[i]) := by
  induction l generalizing prev i with
  | nil => simp at hi
  | cons c rest ih =>
      cases i with
      | zero =>
          simp only [disjIooAux, List.getD_cons_zero, List.getElem_cons_zero]
          exact (unionIoo_diffIoo_subset (rawIs c) prev).trans Set.sdiff_subset
      | succ i' =>
          simp only [disjIooAux, List.getD_cons_succ, List.getElem_cons_succ]
          exact ih (diffIoo (rawIs c) prev ++ prev) i' (Nat.succ_lt_succ_iff.1 hi)

private lemma disjIooAux_getD_ae {E : Type*} (rawIs : E → List (ℚ × ℚ)) (l : List E)
    (prev : List (ℚ × ℚ)) (i : ℕ) (hi : i < l.length) :
    (unionIoo ((disjIooAux rawIs l prev).getD i []) : Set ℝ) =ᵐ[volume]
      (unionIoo (rawIs l[i]) \
        (unionIoo prev ∪ ⋃ j ∈ Finset.range i,
          unionIoo ((disjIooAux rawIs l prev).getD j []))) := by
  induction l generalizing prev i with
  | nil => simp at hi
  | cons c rest ih =>
      cases i with
      | zero =>
          simp only [disjIooAux, List.getD_cons_zero, List.getElem_cons_zero, Finset.range_zero,
            Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty]
          exact unionIoo_diffIoo_ae (rawIs c) prev
      | succ i' =>
          simp only [disjIooAux, List.getD_cons_succ, List.getElem_cons_succ]
          let cur := diffIoo (rawIs c) prev
          refine (ih (cur ++ prev) i' (Nat.succ_lt_succ_iff.1 hi)).trans ?_
          refine Filter.Eventually.of_forall fun t ↦ ?_
          simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Finset.mem_range, exists_prop]
          rw [unionIoo_append]
          simp only [Set.mem_union]
          refine and_congr_right fun _ ↦ Iff.not ⟨?_, ?_⟩
          · rintro ((ht_cur | ht_prev) | ⟨j', hj', ht_j'⟩)
            · exact Or.inr ⟨0, Nat.zero_lt_succ _, ht_cur⟩
            · exact Or.inl ht_prev
            · exact Or.inr ⟨j' + 1, Nat.succ_lt_succ hj', ht_j'⟩
          · rintro (ht_prev | ⟨j, hj, ht_j⟩)
            · exact Or.inl (Or.inr ht_prev)
            · cases j with
              | zero => exact Or.inl (Or.inl ht_j)
              | succ j' => exact Or.inr ⟨j', Nat.succ_lt_succ_iff.1 hj, ht_j⟩

private lemma stepFn_flatMap_eq {E : Type*} [AddCommMonoid E] (q : ℕ → E) {k : ℕ}
    (L : Fin k → List ((ℚ × ℚ) × ℕ)) (W : Fin k → Set ℝ)
    (hL_supp : ∀ i : Fin k, ∀ t ∉ W i, stepFn q (L i) t = 0) (t : ℝ)
    (ht : ∀ i : Fin k, t ∉ W i) : stepFn q ((List.finRange k).flatMap L) t = 0 := by
  have hgen : ∀ l : List (Fin k), (∀ i ∈ l, t ∉ W i) → stepFn q (l.flatMap L) t = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i rest ih =>
        rw [List.flatMap_cons, stepFn_append, hL_supp i t (hl i List.mem_cons_self),
          ih fun j hj ↦ hl j (List.mem_cons_of_mem i hj), add_zero]
  exact hgen (List.finRange k) fun i _ ↦ ht i

private lemma stepFn_flatMap_eq_of_unique {E : Type*} [AddCommMonoid E] (q : ℕ → E) {k : ℕ}
    (L : Fin k → List ((ℚ × ℚ) × ℕ)) (W : Fin k → Set ℝ)
    (hL_supp : ∀ i : Fin k, ∀ t ∉ W i, stepFn q (L i) t = 0)
    (hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j)) {i₀ : Fin k} {t : ℝ} (ht : t ∈ W i₀) :
    stepFn q ((List.finRange k).flatMap L) t = stepFn q (L i₀) t := by
  have hgen : ∀ l : List (Fin k), l.Nodup →
      (i₀ ∈ l → stepFn q (l.flatMap L) t = stepFn q (L i₀) t) ∧
      (i₀ ∉ l → stepFn q (l.flatMap L) t = 0) := by
    intro l hnodup
    induction l with
    | nil => simp [stepFn_nil]
    | cons i rest ih =>
        rw [List.nodup_cons] at hnodup
        obtain ⟨ih_in, ih_out⟩ := ih hnodup.2
        rw [List.flatMap_cons, stepFn_append]
        refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
        · rcases List.mem_cons.1 hmem with rfl | hmem_rest
          · rw [ih_out hnodup.1, add_zero]
          · have hne : i ≠ i₀ := fun h ↦ hnodup.1 (h ▸ hmem_rest)
            have hnot_i : t ∉ W i := fun hti ↦ Set.disjoint_left.1 (hW_disj hne) hti ht
            rw [hL_supp i t hnot_i, zero_add, ih_in hmem_rest]
        · rw [List.mem_cons, not_or] at hnot
          have hnot_i : t ∉ W i := fun hti ↦
            Set.disjoint_left.1 (hW_disj fun h ↦ hnot.1 h.symm) hti ht
          rw [hL_supp i t hnot_i, zero_add, ih_out hnot.2]
  exact (hgen (List.finRange k) (List.nodup_finRange k)).1 (List.mem_finRange i₀)

private lemma exists_disjoint_rat_stepFn_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {q : ℕ → E} (hq : DenseRange q)
    {T : ℝ} (hT : 0 < T) (s : SimpleFunc ℝ E) {M : ℝ} (hM : ∀ t, ‖s t‖ ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ L : List ((ℚ × ℚ) × ℕ),
      (∀ t, ‖stepFn q L t‖ ≤ M + 1) ∧
      ∫ t in Set.Ioo 0 T, ‖s t - stepFn q L t‖ < η := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let cs : List E := s.range.toList
  have hcs_nodup : cs.Nodup := Finset.nodup_toList _
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  rcases eq_or_ne cs.length 0 with hlen0 | hlen_ne
  · refine ⟨[], fun _ ↦ by simp [stepFn_nil]; linarith, ?_⟩
    have hs0 : s = 0 := by
      ext t
      have hmem : s t ∈ s.range := SimpleFunc.mem_range_self s t
      rw [← Finset.mem_toList] at hmem
      simp [cs, List.length_eq_zero_iff.1 hlen0] at hmem
    simp [hs0, stepFn_nil, hη]
  have hk_pos : 0 < cs.length := Nat.pos_of_ne_zero hlen_ne
  let k : ℕ := cs.length
  let δ_set : ℝ := η / (4 * (k : ℝ) ^ 2 * (M + 1) * (T + 1))
  let δ_val : ℝ := η / (4 * (T + 1))
  have hδ_set : 0 < δ_set := by positivity
  have hδ_val : 0 < δ_val := by positivity
  choose rawIs hrawIs using fun c : E ↦ exists_rat_unionIoo_symmDiff_lt
    ((s.measurableSet_fiber c).inter measurableSet_Ioo) Set.inter_subset_right hδ_set
  let disjLists : List (List (ℚ × ℚ)) := disjIooAux rawIs cs []
  let A : Fin k → Set ℝ := fun i ↦ (s ⁻¹' {cs[i.val]}) ∩ Set.Ioo 0 T
  let W : Fin k → Set ℝ := fun i ↦ unionIoo (disjLists.getD i.val [])
  have hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j) := fun i j hij ↦
    (disjIooAux_props rawIs cs []).1 i.val j.val i.isLt j.isLt (Fin.val_ne_of_ne hij)
  have hW_meas : ∀ i : Fin k, MeasurableSet (W i) := fun i ↦ measurableSet_unionIoo _
  have hW_symm : ∀ i : Fin k,
      volume (symmDiff (A i) (W i)) ≤ ENNReal.ofReal ((k : ℝ) * δ_set) := by
    intro i
    let R_i : Set ℝ := unionIoo (rawIs cs[i.val])
    let U_prev : Set ℝ := ⋃ j ∈ Finset.range i.val, unionIoo (disjLists.getD j [])
    have hae_Wi : (W i : Set ℝ) =ᵐ[volume] (R_i \ U_prev) := by
      refine (disjIooAux_getD_ae rawIs cs [] i.val i.isLt).trans ?_
      simp [unionIoo_nil, R_i, U_prev, disjLists]
    have hsymm_ae : volume (symmDiff (A i) (W i)) = volume (symmDiff (A i) (R_i \ U_prev)) := by
      refine measure_congr ?_
      filter_upwards [hae_Wi] with t ht
      simp only [Set.mem_symmDiff]; rw [ht]
    rw [hsymm_ae]
    have hsub : symmDiff (A i) (R_i \ U_prev) ⊆
        symmDiff (A i) R_i ∪
          ⋃ j : Fin i.val,
            symmDiff (s ⁻¹' {cs[j.val]'(j.isLt.trans i.isLt)} ∩ Set.Ioo 0 T)
              (unionIoo (rawIs (cs[j.val]'(j.isLt.trans i.isLt)))) := by
      intro t ht
      rw [Set.mem_symmDiff] at ht
      rcases ht with ⟨htA, ht_not⟩ | ⟨ht_in, htA⟩
      · by_cases htR : t ∈ R_i
        · have htU : t ∈ U_prev := by by_contra hnotU; exact ht_not ⟨htR, hnotU⟩
          simp only [U_prev, Set.mem_iUnion, Finset.mem_range, exists_prop] at htU
          obtain ⟨j, hj_lt, htWj⟩ := htU
          have hj_k : j < k := hj_lt.trans i.isLt
          have hnot_Aj : t ∉ s ⁻¹' {cs[j]} ∩ Set.Ioo 0 T := fun htAj ↦
            Nat.ne_of_lt hj_lt ((hcs_nodup.getElem_inj_iff).1 (htA.1.symm.trans htAj.1)).symm
          exact Or.inr (Set.mem_iUnion.2 ⟨⟨j, hj_lt⟩,
            Set.mem_symmDiff.2
              (Or.inr ⟨disjIooAux_getD_subset rawIs cs [] j hj_k htWj, hnot_Aj⟩)⟩)
        · exact Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨htA, htR⟩))
      · exact Or.inl (Set.mem_symmDiff.2 (Or.inr ⟨ht_in.1, htA⟩))
    have hbi_le : volume (⋃ j : Fin i.val,
          symmDiff (s ⁻¹' {cs[j.val]'(j.isLt.trans i.isLt)} ∩ Set.Ioo 0 T)
            (unionIoo (rawIs (cs[j.val]'(j.isLt.trans i.isLt))))) ≤
        ∑ _ ∈ Finset.range i.val, ENNReal.ofReal δ_set := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      rw [Finset.sum_const, Finset.card_range]
      refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j : Fin i.val ↦
          volume (symmDiff (s ⁻¹' {cs[j.val]'(j.isLt.trans i.isLt)} ∩ Set.Ioo 0 T)
            (unionIoo (rawIs (cs[j.val]'(j.isLt.trans i.isLt))))))
        (fun j _ ↦ (hrawIs (cs[j.val]'(j.isLt.trans i.isLt))).le)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc volume (symmDiff (A i) (R_i \ U_prev))
        ≤ volume (symmDiff (A i) R_i) +
            volume (⋃ j : Fin i.val,
              symmDiff (s ⁻¹' {cs[j.val]'(j.isLt.trans i.isLt)} ∩ Set.Ioo 0 T)
                (unionIoo (rawIs (cs[j.val]'(j.isLt.trans i.isLt))))) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal δ_set + ∑ _ ∈ Finset.range i.val, ENNReal.ofReal δ_set :=
          add_le_add (hrawIs cs[i.val]).le hbi_le
      _ = ENNReal.ofReal (((i.val : ℝ) + 1) * δ_set) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add hδ_set.le (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((k : ℝ) * δ_set) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt i.isLt) hδ_set.le)
  choose L_i hL_supp hL_approx using fun i : Fin k ↦
    exists_stepFn_approx_unionIoo hq (disjLists.getD i.val []) cs[i.val] (lt_min zero_lt_one hδ_val)
  let L : List ((ℚ × ℚ) × ℕ) := (List.finRange k).flatMap L_i
  have hL_pt : ∀ t, ‖stepFn q L t‖ ≤ M + 1 := by
    intro t
    by_cases hex_t : ∃ i : Fin k, t ∈ W i
    · obtain ⟨i₀, hti₀⟩ := hex_t
      rw [stepFn_flatMap_eq_of_unique q L_i W hL_supp hW_disj hti₀]
      obtain ⟨t₀, hst₀⟩ := SimpleFunc.mem_range.1 (Finset.mem_toList.1 (List.getElem_mem i₀.isLt))
      have happ := hL_approx i₀ t
      rw [indicator_of_mem hti₀, ← hst₀] at happ
      have htri : ‖stepFn q (L_i i₀) t‖ ≤ ‖s t₀‖ + ‖s t₀ - stepFn q (L_i i₀) t‖ := by
        simpa [norm_sub_rev] using norm_add_le (s t₀) (stepFn q (L_i i₀) t - s t₀)
      linarith [hM t₀, happ.trans (min_le_left (1 : ℝ) δ_val)]
    · push Not at hex_t
      rw [stepFn_flatMap_eq q L_i W hL_supp t hex_t, norm_zero]
      linarith
  refine ⟨L, hL_pt, ?_⟩
  let E_bad : Set ℝ := ⋃ i : Fin k, symmDiff (A i) (W i)
  have hE_meas : MeasurableSet E_bad := MeasurableSet.iUnion fun i ↦
    (((s.measurableSet_fiber cs[i.val]).inter measurableSet_Ioo).symmDiff (hW_meas i))
  have hE_vol : volume E_bad ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * δ_set) := by
    calc volume E_bad ≤ ∑ i : Fin k, volume (symmDiff (A i) (W i)) :=
          measure_iUnion_fintype_le volume _
      _ ≤ ∑ _ : Fin k, ENNReal.ofReal ((k : ℝ) * δ_set) := Finset.sum_le_sum fun i _ ↦ hW_symm i
      _ = ENNReal.ofReal ((k : ℝ) ^ 2 * δ_set) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hpt_all : ∀ t ∈ Set.Ioo 0 T,
      ‖s t - stepFn q L t‖ ≤ δ_val + E_bad.indicator (fun _ ↦ 2 * (M + 1)) t := by
    intro t ht_Ioo
    by_cases htE : t ∈ E_bad
    · rw [indicator_of_mem htE]
      calc ‖s t - stepFn q L t‖ ≤ ‖s t‖ + ‖stepFn q L t‖ := norm_sub_le _ _
        _ ≤ M + (M + 1) := add_le_add (hM t) (hL_pt t)
        _ ≤ δ_val + 2 * (M + 1) := by linarith
    · rw [indicator_of_notMem htE, add_zero]
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ :=
        List.mem_iff_getElem.1 (Finset.mem_toList.2 (SimpleFunc.mem_range_self s t))
      have htW : t ∈ W ⟨i₀, hi₀_lt⟩ := by
        by_contra hnotW
        exact htE (Set.mem_iUnion.2 ⟨⟨i₀, hi₀_lt⟩,
          Set.mem_symmDiff.2 (Or.inl ⟨⟨hi₀_eq.symm, ht_Ioo⟩, hnotW⟩)⟩)
      rw [stepFn_flatMap_eq_of_unique q L_i W hL_supp hW_disj htW, ← hi₀_eq]
      have happ := hL_approx ⟨i₀, hi₀_lt⟩ t
      rw [indicator_of_mem htW] at happ
      exact happ.trans (min_le_right (1 : ℝ) δ_val)
  have hint_lhs : IntegrableOn (fun t ↦ ‖s t - stepFn q L t‖) (Set.Ioo 0 T) :=
    (integrableOn_const (C := M + (M + 1)) (hs := by simp)).mono'
      ((s.measurable.sub (measurable_stepFn q L)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hM t) (hL_pt t)))
  have hvol_Ioo_ne_top : volume (Set.Ioo (0 : ℝ) T) ≠ ⊤ := by simp
  have hint_ind : IntegrableOn (E_bad.indicator (fun _ ↦ 2 * (M + 1))) (Set.Ioo 0 T) :=
    (integrableOn_const (C := 2 * (M + 1)) (hs := hvol_Ioo_ne_top)).indicator hE_meas
  have hint_rhs : IntegrableOn (fun t ↦ δ_val + E_bad.indicator (fun _ ↦ 2 * (M + 1)) t)
      (Set.Ioo 0 T) :=
    (integrableOn_const (hs := by simp)).add hint_ind
  calc ∫ t in Set.Ioo 0 T, ‖s t - stepFn q L t‖
      ≤ ∫ t in Set.Ioo 0 T, (δ_val + E_bad.indicator (fun _ ↦ 2 * (M + 1)) t) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpt_all
    _ = (∫ _ in Set.Ioo 0 T, δ_val) +
          ∫ t in Set.Ioo 0 T, E_bad.indicator (fun _ ↦ 2 * (M + 1)) t :=
        integral_add (integrableOn_const (hs := by simp)) hint_ind
    _ ≤ δ_val * T + 2 * (M + 1) * ((k : ℝ) ^ 2 * δ_set) := by
        refine add_le_add ?_ ?_
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le, mul_comm]
        · rw [integral_indicator hE_meas, Measure.restrict_restrict hE_meas, setIntegral_const,
            smul_eq_mul, mul_comm, Measure.real]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (volume (E_bad ∩ Set.Ioo 0 T)).toReal
              = (volume.restrict (Set.Ioo 0 T) E_bad).toReal := by
                  rw [Measure.restrict_apply hE_meas]
            _ ≤ (ENNReal.ofReal ((k : ℝ) ^ 2 * δ_set)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top
                  ((Measure.restrict_apply_le (Set.Ioo (0 : ℝ) T) E_bad).trans hE_vol)
            _ = (k : ℝ) ^ 2 * δ_set := ENNReal.toReal_ofReal (by positivity)
    _ < η := by
        have h1 : δ_val * T ≤ η / 4 := by
          dsimp [δ_val]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        have h2 : 2 * (M + 1) * ((k : ℝ) ^ 2 * δ_set) ≤ η / 2 := by
          dsimp [δ_set]
          have hrew : 2 * (M + 1) * ((k : ℝ) ^ 2 * (η / (4 * (k : ℝ) ^ 2 * (M + 1) * (T + 1)))) =
              η / (2 * (T + 1)) := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
            field_simp [hk_ne]; ring
          rw [hrew, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
        linarith

/-- **Separability of the finite Orlicz submodule on `(0, T)`**: for finite-dimensional `E` and
`0 < T`, `anisoOrliczFiniteSubmodule E φ (volume.restrict (Set.Ioo 0 T))` is separable. -/
theorem separableSpace_anisoOrliczFiniteSubmodule_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) :
    TopologicalSpace.SeparableSpace
      (anisoOrliczFiniteSubmodule E φ (volume.restrict (Set.Ioo 0 T))) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨q, _, hq_dense⟩ := exists_denseSeq_zero E
  have hstep_mem : ∀ L : List ((ℚ × ℚ) × ℕ), MemAnisoOrlicz φ (stepFn q L) μ := fun L ↦
    memAnisoOrlicz_of_bdd_support (μ := μ)
      (measurable_stepFn q L).aestronglyMeasurable MeasurableSet.univ (by simp [μ])
      (stepFn_norm_le q L) (fun t ht ↦ False.elim (ht (Set.mem_univ t)))
  have hstep_memLp : ∀ L : List ((ℚ × ℚ) × ℕ),
      MemLp (((hstep_mem L).toAnisoOrliczSpace (stepFn q L) : AnisoOrliczSpace E φ μ) : ℝ → E)
        ∞ μ := fun L ↦
    (memLp_top_of_bound (measurable_stepFn q L).aestronglyMeasurable _
      (Eventually.of_forall (stepFn_norm_le q L))).ae_eq
      (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (hstep_mem L)).symm
  let stepElem : List ((ℚ × ℚ) × ℕ) → anisoOrliczFiniteSubmodule E φ μ := fun L ↦
    ⟨(hstep_mem L).toAnisoOrliczSpace (stepFn q L),
      mem_anisoOrliczFiniteSubmodule_of_memLp_top (hstep_memLp L)⟩
  refine ⟨⟨Set.range stepElem, Set.countable_range stepElem, Metric.dense_iff.2 fun u ε hε ↦ ?_⟩⟩
  obtain ⟨f, hf_memLp, hf_dist⟩ :=
      (mem_anisoOrliczFiniteSubmodule_iff.1 u.property) (ε / 2) (half_pos hε)
  set r : ℝ := ε / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hf_ae_bd : ∀ᵐ t ∂μ, ‖(f : ℝ → E) t‖ ≤ (eLpNormEssSup (f : ℝ → E) μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := (f : ℝ → E)) (μ := μ)] with t ht
    have htop : eLpNormEssSup (f : ℝ → E) μ ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (AnisoOrliczSpace.aestronglyMeasurable f)]
      exact hf_memLp.eLpNorm_ne_top
    simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono htop ht
  set M₀ : ℝ := (eLpNormEssSup (f : ℝ → E) μ).toReal
  have hM₀ : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) M₀ := by simp [hM₀]
  let f_meas : ℝ → E := (AnisoOrliczSpace.aestronglyMeasurable f).mk f
  have hf_mk_ae : (f : ℝ → E) =ᵐ[μ] f_meas := (AnisoOrliczSpace.aestronglyMeasurable f).ae_eq_mk
  have hf_mk_meas : Measurable f_meas :=
    (AnisoOrliczSpace.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  let s : ℕ → SimpleFunc ℝ E :=
    SimpleFunc.approxOn f_meas hf_mk_meas (Metric.closedBall (0 : E) M₀) 0 h0_mem
  have hs_bd : ∀ n t, ‖s n t‖ ≤ M₀ := fun n t ↦ by
    simpa [dist_zero_right] using SimpleFunc.approxOn_mem hf_mk_meas h0_mem n t
  have hs_tend : ∀ᵐ t ∂μ, Tendsto (fun n ↦ s n t) atTop (𝓝 (f_meas t)) := by
    filter_upwards [hf_ae_bd, hf_mk_ae] with t ht_bd ht_ae
    refine SimpleFunc.tendsto_approxOn hf_mk_meas h0_mem ?_
    simpa [dist_zero_right, ht_ae] using ht_bd
  obtain ⟨C₁, hC₁⟩ := hφ.out.bddAbove_closedBall (0 : E) (r⁻¹ * (2 * M₀))
  let g_s : ℕ → ℝ → ℝ := fun n t ↦ φ (r⁻¹ • (f_meas t - s n t))
  have hgs_meas : ∀ n, AEStronglyMeasurable (g_s n) μ := fun n ↦
    hφ.out.continuous.comp_aestronglyMeasurable
      ((hf_mk_meas.aestronglyMeasurable.sub (s n).measurable.aestronglyMeasurable).const_smul r⁻¹)
  have hgs_bd : ∀ n, ∀ᵐ t ∂μ, ‖g_s n t‖ ≤ max C₁ 0 := fun n ↦ by
    filter_upwards [hf_ae_bd, hf_mk_ae] with t ht_bd ht_ae
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)]
    have hnorm : ‖r⁻¹ • (f_meas t - s n t)‖ ≤ r⁻¹ * (2 * M₀) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
      calc ‖f_meas t - s n t‖ ≤ ‖f_meas t‖ + ‖s n t‖ := norm_sub_le _ _
        _ ≤ M₀ + M₀ := add_le_add (ht_ae ▸ ht_bd) (hs_bd n t)
        _ = 2 * M₀ := by ring
    exact (hC₁ ⟨_, by simpa [dist_zero_right] using hnorm, rfl⟩).trans (le_max_left _ _)
  have hgs_lim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ g_s n t) atTop (𝓝 0) := by
    filter_upwards [hs_tend] with t ht
    have hcont : Continuous (fun z : E ↦ φ (r⁻¹ • (f_meas t - z))) :=
      hφ.out.continuous.comp ((continuous_const_smul r⁻¹).comp (continuous_const.sub continuous_id))
    have hlim : Tendsto (fun n ↦ g_s n t) atTop (𝓝 (φ (r⁻¹ • (f_meas t - f_meas t)))) :=
      hcont.continuousAt.tendsto.comp ht
    simpa [sub_self, smul_zero, hφ.out.map_zero] using hlim
  have htend_gs : Tendsto (fun n ↦ ∫ t, g_s n t ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ max C₁ 0)
      hgs_meas (integrable_const _) hgs_bd hgs_lim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (htend_gs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hgs_n₀_int : Integrable (g_s n₀) μ :=
    (integrable_const (max C₁ 0)).mono' (hgs_meas n₀) (hgs_bd n₀)
  set R_ball : ℝ := r⁻¹ * (M₀ + (M₀ + 1))
  obtain ⟨C₂, hC₂⟩ := hφ.out.bddAbove_closedBall (0 : E) R_ball
  set C₂' : ℝ := max C₂ 1
  have hC₂' : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hunif : UniformContinuousOn φ (Metric.closedBall (0 : E) R_ball) :=
    (isCompact_closedBall (0 : E) R_ball).uniformContinuousOn_of_continuous
      hφ.out.continuous.continuousOn
  obtain ⟨δ_u, hδ_u, hδ_u_spec⟩ := Metric.uniformContinuousOn_iff.1 hunif
    (1 / (4 * (T + 1))) (by positivity)
  obtain ⟨L, hL_bd, hL_int⟩ := exists_disjoint_rat_stepFn_approx hq_dense hT (s n₀) (hs_bd n₀)
    (by positivity : 0 < min (r * δ_u / (8 * C₂')) 1)
  refine ⟨stepElem L, ⟨?_, Set.mem_range_self L⟩⟩
  let d_diff : ℝ → ℝ := fun t ↦
    |φ (r⁻¹ • (f_meas t - stepFn q L t)) - φ (r⁻¹ • (f_meas t - s n₀ t))|
  have hd_meas : AEStronglyMeasurable d_diff μ :=
    ((hφ.out.continuous.comp_aestronglyMeasurable
        ((hf_mk_meas.aestronglyMeasurable.sub
          (measurable_stepFn q L).aestronglyMeasurable).const_smul r⁻¹)).sub
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((hf_mk_meas.aestronglyMeasurable.sub
          (s n₀).measurable.aestronglyMeasurable).const_smul r⁻¹))).norm
  let B_bad : Set ℝ := {t : ℝ | δ_u ≤ r⁻¹ * ‖s n₀ t - stepFn q L t‖}
  have hB_meas : MeasurableSet B_bad := measurableSet_le measurable_const
    (measurable_const.mul ((s n₀).measurable.sub (measurable_stepFn q L)).norm)
  have hd_bd_all : ∀ᵐ t ∂μ, d_diff t ≤
      1 / (4 * (T + 1)) + B_bad.indicator (fun _ ↦ 2 * C₂') t := by
    filter_upwards [hf_ae_bd, hf_mk_ae] with t ht_bd ht_ae
    have hx_mem : r⁻¹ • (f_meas t - stepFn q L t) ∈ Metric.closedBall (0 : E) R_ball := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (ht_ae ▸ ht_bd) (hL_bd t))) (inv_nonneg.2 hr.le)
    have hy_mem : r⁻¹ • (f_meas t - s n₀ t) ∈ Metric.closedBall (0 : E) R_ball := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (ht_ae ▸ ht_bd)
          ((hs_bd n₀ t).trans (by linarith)))) (inv_nonneg.2 hr.le)
    by_cases htB : t ∈ B_bad
    · rw [indicator_of_mem htB]
      have habs : d_diff t ≤ 2 * C₂' := by
        dsimp [d_diff]; rw [abs_le]
        constructor <;> linarith [(hC₂ ⟨_, hx_mem, rfl⟩).trans (le_max_left C₂ 1),
          (hC₂ ⟨_, hy_mem, rfl⟩).trans (le_max_left C₂ 1),
          hφ.out.nonneg (r⁻¹ • (f_meas t - stepFn q L t)),
          hφ.out.nonneg (r⁻¹ • (f_meas t - s n₀ t))]
      linarith [show (0 : ℝ) ≤ 1 / (4 * (T + 1)) by positivity]
    · rw [indicator_of_notMem htB, add_zero]
      have hdist_lt : dist (r⁻¹ • (f_meas t - stepFn q L t))
          (r⁻¹ • (f_meas t - s n₀ t)) < δ_u := by
        rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hr)]
        exact not_le.1 (show ¬ δ_u ≤ r⁻¹ * ‖s n₀ t - stepFn q L t‖ from htB)
      exact (hδ_u_spec _ hx_mem _ hy_mem hdist_lt).le
  have hB_vol : (μ B_bad).toReal ≤ 1 / (8 * C₂') := by
    have hmarkov : ENNReal.ofReal (r * δ_u) * μ B_bad ≤
        ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal ‖s n₀ t - stepFn q L t‖ := by
      calc ENNReal.ofReal (r * δ_u) * μ B_bad
          = ∫⁻ _ in B_bad, ENNReal.ofReal (r * δ_u) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in B_bad, ENNReal.ofReal ‖s n₀ t - stepFn q L t‖ ∂μ := by
            refine setLIntegral_mono' hB_meas fun t htB ↦ ENNReal.ofReal_le_ofReal ?_
            have h1 : δ_u ≤ r⁻¹ * ‖s n₀ t - stepFn q L t‖ := htB
            rw [inv_mul_eq_div, le_div_iff₀ hr] at h1; linarith
        _ ≤ ∫⁻ t, ENNReal.ofReal ‖s n₀ t - stepFn q L t‖ ∂μ := setLIntegral_le_lintegral _ _
    have hint_norm : IntegrableOn (fun t ↦ ‖s n₀ t - stepFn q L t‖) (Set.Ioo 0 T) :=
      (integrableOn_const (C := M₀ + (M₀ + 1)) (hs := by simp)).mono'
        (((s n₀).measurable.sub (measurable_stepFn q L)).norm.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_norm]
          exact (norm_sub_le _ _).trans (add_le_add (hs_bd n₀ t) (hL_bd t)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_toReal (measure_ne_top μ B_bad), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)] at hmarkov
    have hdiv : (μ B_bad).toReal ≤ min (r * δ_u / (8 * C₂')) 1 / (r * δ_u) :=
      (le_div_iff₀' (by positivity)).2 (hmarkov.trans hL_int.le)
    calc (μ B_bad).toReal ≤ min (r * δ_u / (8 * C₂')) 1 / (r * δ_u) := hdiv
      _ ≤ (r * δ_u / (8 * C₂')) / (r * δ_u) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 1 / (8 * C₂') := by
          have hrd : r * δ_u ≠ 0 := by positivity
          rw [div_div, mul_comm (8 * C₂') (r * δ_u), ← div_div, div_self hrd]
  have hconst_ind : Integrable (B_bad.indicator (fun _ : ℝ ↦ 2 * C₂')) μ :=
    (integrable_const (2 * C₂') : Integrable (fun _ : ℝ ↦ 2 * C₂') μ).indicator hB_meas
  have hd_int : Integrable d_diff μ :=
    ((integrable_const (1 / (4 * (T + 1)))).add hconst_ind).mono' hd_meas
      (hd_bd_all.mono fun t ht ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact ht)
  have hd_int_le : ∫ t, d_diff t ∂μ ≤ 1 / 2 := by
    calc ∫ t, d_diff t ∂μ
        ≤ ∫ t, (1 / (4 * (T + 1)) + B_bad.indicator (fun _ ↦ 2 * C₂') t) ∂μ :=
          integral_mono_ae hd_int ((integrable_const _).add hconst_ind) hd_bd_all
      _ = (1 / (4 * (T + 1))) * T + (2 * C₂') * (μ B_bad).toReal := by
          rw [integral_add (integrable_const _) hconst_ind,
            integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le,
            integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real]
          ring
      _ ≤ 1 / 4 + (2 * C₂') * (1 / (8 * C₂')) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hB_vol (by positivity))
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      _ = 1 / 2 := by field_simp [hC₂'.ne']; norm_num
  have hφ_step_int : Integrable (fun t ↦ φ (r⁻¹ • (f_meas t - stepFn q L t))) μ :=
    (hgs_n₀_int.add hd_int).mono'
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((hf_mk_meas.aestronglyMeasurable.sub
          (measurable_stepFn q L).aestronglyMeasurable).const_smul r⁻¹))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)]
        have htri := le_abs_self
          (φ (r⁻¹ • (f_meas t - stepFn q L t)) - φ (r⁻¹ • (f_meas t - s n₀ t)))
        dsimp [g_s, d_diff]; linarith)
  have hmod_ae : (fun t ↦ r⁻¹ • ((f : ℝ → E) t - stepFn q L t)) =ᵐ[μ]
      fun t ↦ r⁻¹ • (f_meas t - stepFn q L t) :=
    hf_mk_ae.mono fun t (ht : (f : ℝ → E) t = f_meas t) ↦ by dsimp only; rw [ht]
  have hmod_le : anisoModular φ (fun t ↦ r⁻¹ • ((f : ℝ → E) t - stepFn q L t)) μ ≤ 1 := by
    rw [anisoModular_congr_ae hmod_ae, anisoModular_apply,
      ← ofReal_integral_eq_lintegral_ofReal hφ_step_int
        (Eventually.of_forall fun _ ↦ hφ.out.nonneg _)]
    refine ENNReal.ofReal_le_one.2 ?_
    calc ∫ t, φ (r⁻¹ • (f_meas t - stepFn q L t)) ∂μ
        ≤ ∫ t, (g_s n₀ t + d_diff t) ∂μ :=
          integral_mono hφ_step_int (hgs_n₀_int.add hd_int) fun t ↦ by
            have htri := le_abs_self
              (φ (r⁻¹ • (f_meas t - stepFn q L t)) - φ (r⁻¹ • (f_meas t - s n₀ t)))
            dsimp [g_s, d_diff]; linarith
      _ = (∫ t, g_s n₀ t ∂μ) + ∫ t, d_diff t ∂μ := integral_add hgs_n₀_int hd_int
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hn₀ n₀ le_rfl).le hd_int_le
      _ = 1 := by norm_num
  have hdiff_ae : (fun t ↦ r⁻¹ • (⇑(f - (stepElem L : AnisoOrliczSpace E φ μ)) : ℝ → E) t) =ᵐ[μ]
      fun t ↦ r⁻¹ • ((f : ℝ → E) t - stepFn q L t) := by
    filter_upwards [AnisoOrliczSpace.coeFn_sub f (stepElem L : AnisoOrliczSpace E φ μ),
      AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (hstep_mem L)] with t hsub hstep
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hstep]
  have he_le : anisoELuxemburgNorm φ (⇑(f - (stepElem L : AnisoOrliczSpace E φ μ)) : ℝ → E) μ ≤
      ENNReal.ofReal r :=
    (anisoELuxemburgNorm_le_ofReal_iff hφ.out (AnisoOrliczSpace.aestronglyMeasurable _) hr).2
      (by rw [anisoModular_congr_ae hdiff_ae]; exact hmod_le)
  have hnorm_diff : ‖f - (stepElem L : AnisoOrliczSpace E φ μ)‖ ≤ r := by
    rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply]
    simpa [hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le
  change dist (stepElem L) u < ε
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  calc ‖(u : AnisoOrliczSpace E φ μ) - (stepElem L : AnisoOrliczSpace E φ μ)‖
      ≤ ‖(u : AnisoOrliczSpace E φ μ) - f‖ + ‖f - (stepElem L : AnisoOrliczSpace E φ μ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + r := add_lt_add_of_lt_of_le hf_dist hnorm_diff
    _ < ε := by dsimp [r]; linarith

end Separability

end

end MeasureTheory
