module

public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.Centered
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.SimilarityMeasure

import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.SelfSimilarDensity
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Centered Hausdorff Measure Density Formula under the Open Set Condition

This module establishes the Llorente–Morán (2007/2012) density characterization for centered
Hausdorff measure $C^s$ on the attractor $E$ of a contracting-similarity iterated function system
$(f_i)_{i \in \iota}$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) satisfying the Open Set
Condition (OSC), at similarity dimension $s = \dim_{\mathrm{sim}}$ (`Dynamics.similarityDim`):
$$C^s(E) = \Bigl(\sup_{x \in E,\, d > 0} \theta_{\mu^*}^s(x, d)\Bigr)^{-1},$$
where $\mu^* = \pi_* \nu_p$ is the natural self-similar probability measure
(`PaperLib.Dynamics.ifsNaturalMeasure`).

## Main results

- `PaperLib.MeasureTheory.centeredHausdorffMeasure_attractor_eq_iSup_inv`

## References

- M. Llorente and M. Morán, *Self-similar sets with optimal coverings and packings*,
  J. Math. Anal. Appl. **334** (2007), 1088–1099, `doi:10.1016/j.jmaa.2007.01.003`.
- M. Llorente and M. Morán, *An algorithm for computing the centered Hausdorff measures of
  self-similar sets*, Chaos Solitons Fractals **45** (2012), 246–255,
  `doi:10.1016/j.chaos.2011.12.001`.
- X. Saint Raymond and C. Tricot, *Packing regularity of sets in $n$-space*, Math. Proc. Cambridge
  Philos. Soc. **103** (1988), 133–145, `doi:10.1017/s0305004100064690`.
* Marta Llorente, María Eugenia Mera, Manuel Morán, *On the Centred Hausdorff Measure of the
  Sierpinski Gasket*, arXiv:2301.08298 (2023) (source licensed under CC BY 4.0).
-/

open scoped ENNReal NNReal Pointwise Topology
open _root_.MeasureTheory _root_.Dynamics Filter

namespace PaperLib

public section

open PaperLib.MeasureTheory PaperLib.Dynamics

section CenteredOSCDensity

private lemma seqRestrict_getElem {α : Type*} (ω : ℕ → α) (n k : ℕ) (hk : k < n) :
    (seqRestrict ω n)[k]'(by simpa [length_seqRestrict] using hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih => cases k with
    | zero => simp [seqRestrict_succ]
    | succ m => simp only [seqRestrict_succ, List.getElem_cons_succ]; exact ih _ m (by omega)

private lemma dist_wordMap_eq {ι : Type*} {n : ℕ} {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (w : Word ι)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (wordMap f w x) (wordMap f w y) = wordProd r w * dist x y := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, wordProd_cons,
      (hsim i).dist_eq, ih, mul_assoc]

private lemma wordMap_lipschitzWith {ι : Type*} {n : ℕ} {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (w : Word ι) :
    LipschitzWith ⟨wordProd r w, wordProd_nonneg (fun i ↦ (hsim i).pos.le) w⟩ (wordMap f w) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ (dist_wordMap_eq hsim w a b).le

private lemma wordProd_le_sup_pow {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hne : (Finset.univ : Finset ι).Nonempty) (w : Word ι) :
    wordProd r w ≤ (Finset.univ.sup' hne r) ^ w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ a)) ih (wordProd_nonneg hr0 u)
      ((hr0 hne.choose).trans (Finset.le_sup' r hne.choose_spec))

private lemma codingMap_mem_ifsCell_seqRestrict {ι : Type*} [Finite ι] [Nonempty ι]
    {n : ℕ} {rmax : ℝ≥0}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hifs : IsHyperbolicIFSWith rmax f) (ω : ℕ → ι) (m : ℕ) :
    (existsUnique_codingMap hifs).choose ω ∈
      ifsCell f (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))) (seqRestrict ω m) := by
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  rw [ifsCell_def]
  refine ⟨π (seqShift^[m] ω), hπ.mem_attractor _, ?_⟩
  rw [← hπ.map_seqAppendWord, seqAppendWord_seqRestrict_seqShift]

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} [NeZero n]

omit [Nonempty ι] in
private lemma simBernoulliMeasure_avoid_block_eq_zero (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (u₀ : Word ι) (hu₀ : 0 < u₀.length) (k : ℕ) :
    simBernoulliMeasure hcard hr0 hr1
      {ω : ℕ → ι | ∀ j : ℕ, k ≤ j →
        ∃ (t : ℕ) (ht : t < u₀.length), ω (j * u₀.length + t) ≠ u₀[t]} = 0 := by
  classical
  let m := u₀.length
  let p := simStepPMF hcard hr0 hr1
  let ν := simBernoulliMeasure hcard hr0 hr1
  have := isProbabilityMeasure_simBernoulliMeasure hcard hr0 hr1
  let f : ι → ℝ≥0∞ := fun i ↦ p.toMeasure ({i} : Set ι)
  have hf_sum : ∑ i : ι, f i = 1 := by
    have huniv : (⋃ i ∈ (Finset.univ : Finset ι), ({i} : Set ι)) = Set.univ := by
      ext x; simp
    have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun i ↦ ({i} : Set ι) :=
      fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
    calc ∑ i : ι, f i
        = p.toMeasure (⋃ i ∈ (Finset.univ : Finset ι), ({i} : Set ι)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.singleton _).symm
      _ = p.toMeasure Set.univ := by rw [huniv]
      _ = 1 := measure_univ
  let p₀ : ℝ≥0∞ := ∏ t : Fin m, f u₀[t.val]
  have hp₀_pos : 0 < p₀ := pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ ↦ by
    dsimp [f, p]; rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    rw [simStepPMF_def]; dsimp
    exact (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (hr0 _) (similarityDim r))).ne')
  have hp₀_le_one : p₀ ≤ 1 := Finset.prod_le_one fun t _ ↦ by
    dsimp [f, p]; rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    rw [simStepPMF_def]; dsimp
    exact ENNReal.ofReal_le_one.mpr
      (Real.rpow_le_one (hr0 _).le (hr1 _).le (similarityDim_pos hcard hr0 hr1).le)
  have hsum_avoid : ∀ (N : ℕ) (L : ℕ) (hL : L = (k + N) * m),
      (∑ a : Fin L → ι,
        Set.indicator {a : Fin L → ι |
          ∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + N)), ∃ (t : ℕ) (ht : t < m),
            a ⟨j * m + t, by
              have : j + 1 ≤ k + N := (Finset.mem_Ico.mp hj).2
              have hmul : (j + 1) * m ≤ (k + N) * m := Nat.mul_le_mul_right m this
              rw [Nat.succ_mul] at hmul; omega⟩ ≠ u₀[t]}
          (fun a ↦ ∏ idx : Fin L, f (a idx)) a) = (1 - p₀) ^ N := by
    intro N; induction N with
    | zero =>
      intro L hL
      have huniv : {a : Fin L → ι |
          ∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + 0)), ∃ (t : ℕ) (ht : t < m),
            a ⟨j * m + t, by
              have : j + 1 ≤ k + 0 := (Finset.mem_Ico.mp hj).2
              have hmul : (j + 1) * m ≤ (k + 0) * m := Nat.mul_le_mul_right m this
              rw [Nat.succ_mul] at hmul; omega⟩ ≠ u₀[t]} = Set.univ := by
        ext a; simp
      rw [huniv]
      simp only [Set.indicator_univ]
      rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hf_sum, one_pow, pow_zero]
    | succ N ih =>
      intro L hL
      let L₀ := (k + N) * m
      have hL_eq : L = L₀ + m := by dsimp [L₀]; rw [hL]; ring
      subst hL_eq
      let S₀ : Set (Fin L₀ → ι) := {a |
        ∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + N)), ∃ (t : ℕ) (ht : t < m),
          a ⟨j * m + t, by
            have : j + 1 ≤ k + N := (Finset.mem_Ico.mp hj).2
            have hmul : (j + 1) * m ≤ (k + N) * m := Nat.mul_le_mul_right m this
            rw [Nat.succ_mul] at hmul; dsimp [L₀]; omega⟩ ≠ u₀[t]}
      let S₁ : Set (Fin m → ι) := {b | ∃ t : Fin m, b t ≠ u₀[t.val]}
      let splitEquiv : (Fin (L₀ + m) → ι) ≃ (Fin L₀ → ι) × (Fin m → ι) :=
        (Fin.castOrderIso rfl).toEquiv.piCongrLeft (fun _ ↦ ι)
          |>.trans (Fin.appendEquiv L₀ m).symm
      have hP_iff : ∀ c : Fin (L₀ + m) → ι,
          (∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + (N + 1))), ∃ (t : ℕ) (ht : t < m),
            c ⟨j * m + t, by
              have : j + 1 ≤ k + (N + 1) := (Finset.mem_Ico.mp hj).2
              have hmul : (j + 1) * m ≤ (k + (N + 1)) * m := Nat.mul_le_mul_right m this
              rw [Nat.succ_mul] at hmul; dsimp [L₀]; omega⟩ ≠ u₀[t]) ↔
          (splitEquiv c).1 ∈ S₀ ∧ (splitEquiv c).2 ∈ S₁ := fun c ↦ by
        simp only [S₀, S₁, Set.mem_ofPred_eq, Finset.mem_Ico]
        constructor
        · intro h
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · obtain ⟨t, ht, hne⟩ := h j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩
            exact ⟨t, ht, hne⟩
          · obtain ⟨t, ht, hne⟩ := h (k + N) ⟨Nat.le_add_right k N, by omega⟩
            exact ⟨⟨t, ht⟩, hne⟩
        · rintro ⟨h0, ⟨t, hne⟩⟩ j ⟨hj1, hj2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
          · exact h0 j ⟨hj1, hlt⟩
          · exact ⟨t.val, t.isLt, hne⟩
      have hsum_P₁ :
          (∑ b : Fin m → ι, S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) b) = 1 - p₀ := by
        let b₀ : Fin m → ι := fun t ↦ u₀[t.val]
        have htot : (∑ b : Fin m → ι, ∏ t : Fin m, f (b t)) = 1 := by
          rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            hf_sum, one_pow]
        have h_ite : ∀ b : Fin m → ι,
            S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) b +
              (if b = b₀ then p₀ else 0) = ∏ t : Fin m, f (b t) := fun b ↦ by
          by_cases hb : b = b₀
          · subst hb
            have hnot : b₀ ∉ S₁ := by
              simp only [S₁, b₀, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, exists_false,
                not_false_eq_true]
            simp [hnot, p₀, b₀]
          · have hmem : b ∈ S₁ := by
              obtain ⟨t, ht⟩ := Function.ne_iff.mp hb
              exact ⟨t, ht⟩
            simp [hmem, hb]
        have hsum_eq :
            (∑ b : Fin m → ι, S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) b) + p₀ = 1 := by
          calc (∑ b : Fin m → ι, S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) b) + p₀
              = ∑ b : Fin m → ι, (S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) b +
                  if b = b₀ then p₀ else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b₀]
                simp
            _ = ∑ b : Fin m → ι, ∏ t : Fin m, f (b t) := Finset.sum_congr rfl fun b _ ↦ h_ite b
            _ = 1 := htot
        exact ENNReal.eq_sub_of_add_eq (hp₀_le_one.trans_lt ENNReal.one_lt_top).ne hsum_eq
      calc (∑ c : Fin (L₀ + m) → ι, Set.indicator _ (fun c ↦ ∏ idx : Fin (L₀ + m), f (c idx)) c)
          = ∑ q : (Fin L₀ → ι) × (Fin m → ι),
              S₀.indicator (fun a ↦ ∏ idx : Fin L₀, f (a idx)) q.1 *
                S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) q.2 := by
            refine Fintype.sum_equiv splitEquiv _ _ fun c ↦ ?_
            have hprod : (∏ idx : Fin (L₀ + m), f (c idx)) =
                (∏ idx : Fin L₀, f ((splitEquiv c).1 idx)) *
                  (∏ t : Fin m, f ((splitEquiv c).2 t)) := by
              rw [Fin.prod_univ_add]; rfl
            by_cases hc : (splitEquiv c).1 ∈ S₀ ∧ (splitEquiv c).2 ∈ S₁
            · have hc' : c ∈ {c : Fin (L₀ + m) → ι |
                  ∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + (N + 1))), ∃ (t : ℕ) (ht : t < m),
                    c ⟨j * m + t, by
                      have : j + 1 ≤ k + (N + 1) := (Finset.mem_Ico.mp hj).2
                      have hmul : (j + 1) * m ≤ (k + (N + 1)) * m := Nat.mul_le_mul_right m this
                      rw [Nat.succ_mul] at hmul; dsimp [L₀]; omega⟩ ≠ u₀[t]} :=
                (hP_iff c).mpr hc
              simp only [Set.indicator_of_mem hc', Set.indicator_of_mem hc.1,
                Set.indicator_of_mem hc.2, hprod]
            · have hc' : c ∉ {c : Fin (L₀ + m) → ι |
                  ∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + (N + 1))), ∃ (t : ℕ) (ht : t < m),
                    c ⟨j * m + t, by
                      have : j + 1 ≤ k + (N + 1) := (Finset.mem_Ico.mp hj).2
                      have hmul : (j + 1) * m ≤ (k + (N + 1)) * m := Nat.mul_le_mul_right m this
                      rw [Nat.succ_mul] at hmul; dsimp [L₀]; omega⟩ ≠ u₀[t]} :=
                fun h ↦ hc ((hP_iff c).mp h)
              simp only [Set.indicator_of_notMem hc']
              by_cases h0 : (splitEquiv c).1 ∈ S₀
              · have h1 : (splitEquiv c).2 ∉ S₁ := fun h1 ↦ hc ⟨h0, h1⟩
                simp only [Set.indicator_of_notMem h1, mul_zero]
              · simp only [Set.indicator_of_notMem h0, zero_mul]
        _ = (∑ a : Fin L₀ → ι, S₀.indicator (fun a ↦ ∏ idx : Fin L₀, f (a idx)) a) *
              (∑ b : Fin m → ι, S₁.indicator (fun b ↦ ∏ t : Fin m, f (b t)) b) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        _ = (1 - p₀) ^ N * (1 - p₀) := by rw [ih L₀ rfl, hsum_P₁]
        _ = (1 - p₀) ^ (N + 1) := (pow_succ (1 - p₀) N).symm
  have hA_bound : ∀ N : ℕ,
      ν {ω : ℕ → ι | ∀ j : ℕ, k ≤ j →
          ∃ (t : ℕ) (ht : t < m), ω (j * m + t) ≠ u₀[t]} ≤ (1 - p₀) ^ N := fun N ↦ by
    let L := (k + N) * m
    let GoodSet : Set (Fin L → ι) := {a : Fin L → ι |
      ∀ (j : ℕ) (hj : j ∈ Finset.Ico k (k + N)), ∃ (t : ℕ) (ht : t < m),
        a ⟨j * m + t, by
          have : j + 1 ≤ k + N := (Finset.mem_Ico.mp hj).2
          have hmul : (j + 1) * m ≤ (k + N) * m := Nat.mul_le_mul_right m this
          rw [Nat.succ_mul] at hmul; dsimp [L]; omega⟩ ≠ u₀[t]}
    let cyl (a : Fin L → ι) : Set (ℕ → ι) :=
      Set.pi (Finset.range L)
        (fun idx ↦ ({if h : idx < L then a ⟨idx, h⟩ else u₀[0]'hu₀} : Set ι))
    have hsub : {ω : ℕ → ι | ∀ j : ℕ, k ≤ j →
        ∃ (t : ℕ) (ht : t < m), ω (j * m + t) ≠ u₀[t]} ⊆ ⋃ a ∈ GoodSet, cyl a := by
      intro ω hω
      refine Set.mem_iUnion₂.mpr ⟨fun idx : Fin L ↦ ω idx.val, fun j hj ↦ ?_, ?_⟩
      · obtain ⟨t, ht, hne⟩ := hω j (Finset.mem_Ico.mp hj).1
        exact ⟨t, ht, hne⟩
      · intro idx hidx
        have hlt : idx < L := Finset.mem_range.mp hidx
        simp [hlt]
    have hdisj : GoodSet.PairwiseDisjoint cyl := fun a₁ _ a₂ _ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <| funext fun idx ↦ by
        have h1' : ω idx.val = a₁ idx := by
          simpa [cyl, idx.isLt] using h1 idx.val (Finset.mem_range.mpr idx.isLt)
        have h2' : ω idx.val = a₂ idx := by
          simpa [cyl, idx.isLt] using h2 idx.val (Finset.mem_range.mpr idx.isLt)
        exact h1'.symm.trans h2'
    calc ν {ω : ℕ → ι | ∀ j : ℕ, k ≤ j →
            ∃ (t : ℕ) (ht : t < m), ω (j * m + t) ≠ u₀[t]}
        ≤ ν (⋃ a ∈ GoodSet, cyl a) := measure_mono hsub
      _ = ∑' a : GoodSet, ν (cyl a.val) :=
          measure_biUnion (Set.to_countable GoodSet) hdisj fun _ _ ↦
            MeasurableSet.pi (Finset.countable_toSet (Finset.range L))
              fun _ _ ↦ MeasurableSet.singleton _
      _ = ∑' a : Fin L → ι, GoodSet.indicator (fun a ↦ ν (cyl a)) a :=
          tsum_subtype GoodSet fun a ↦ ν (cyl a)
      _ = ∑ a : Fin L → ι, GoodSet.indicator (fun a ↦ ν (cyl a)) a := tsum_fintype _
      _ = ∑ a : Fin L → ι, GoodSet.indicator (fun a ↦ ∏ idx : Fin L, f (a idx)) a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a ∈ GoodSet
          · simp only [Set.indicator_of_mem ha]
            dsimp [cyl]
            rw [show ν = Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) from
                simBernoulliMeasure_def hcard hr0 hr1,
              Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _),
              ← Fin.prod_univ_eq_prod_range]
            refine Finset.prod_congr rfl fun idx _ ↦ ?_
            simp [f, idx.isLt]
          · simp [ha]
      _ = (1 - p₀) ^ N := hsum_avoid N L rfl
  have hlt1 : 1 - p₀ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp₀_pos.ne'
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) hA_bound)
    bot_le

namespace MeasureTheory

/-- Llorente–Morán (2007/2012) centered Hausdorff measure characterization under the Open Set
Condition:
$C^s(E) = \bigl(\sup_{x \in E,\, d > 0} \theta_{\mu^*}^s(x, d)\bigr)^{-1}$. -/
theorem centeredHausdorffMeasure_attractor_eq_iSup_inv
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (hosc : SatisfiesOSC f) :
    centeredHausdorffMeasure (similarityDim r)
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) =
      (⨆ (x : ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin n)))) (d > (0 : ℝ)),
        closedBallDensity (ifsNaturalMeasure hcard hsim) (similarityDim r) x.val d)⁻¹ := by
  classical
  let s := similarityDim r
  have hs_pos : 0 < s := similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := hifs.attractor
  let μstar := ifsNaturalMeasure hcard hsim
  have := isProbabilityMeasure_ifsNaturalMeasure hcard hsim
  let Mc : ℝ≥0∞ := ⨆ (x : E) (d > (0 : ℝ)), closedBallDensity μstar s x.val d
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    change Mc * centeredHausdorffMeasure s E ≤ 1
    dsimp [Mc]
    rw [ENNReal.iSup_mul]
    refine iSup_le fun x ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun d ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hd ↦ ?_
    let c₀ : ℝ≥0∞ := closedBallDensity μstar s x.val d
    by_cases hc₀ : c₀ = 0
    · dsimp [c₀] at hc₀
      rw [hc₀, zero_mul]
      exact bot_le
    have hc₀_ne_top : c₀ ≠ ⊤ := by
      dsimp [c₀]; rw [closedBallDensity_def]
      exact ENNReal.div_ne_top (measure_ne_top μstar _)
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
    obtain ⟨hH_pos, hH_lt⟩ := hausdorffMeasure_attractor_pos_and_lt_top hcard hsim hosc
    have hprop := restrict_attractor_eq_smul_ifsNaturalMeasure hcard hsim hH_pos hH_lt
      fun i A _ ↦ by
        rw [← ENNReal.ofReal_rpow_of_pos (hsim i).pos]
        exact TauCeti.hausdorffMeasure_image_of_edist_eq (Real.toNNReal_pos.mpr (hsim i).pos).ne'
          (fun u v ↦ by
            rw [edist_dist, edist_dist, (hsim i).dist_eq, ENNReal.ofReal_mul (hsim i).pos.le]; rfl)
          hs_pos.le A
    have hC_ne_top : centeredHausdorffMeasure s E ≠ ⊤ :=
      ((centeredHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure hs_pos.le E).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs_pos.le
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) hH_lt)).ne
    have hne_ι : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    let rmax : ℝ := Finset.univ.sup' hne_ι r
    have hrmax0 : 0 ≤ rmax := (hsim hne_ι.choose).pos.le.trans (Finset.le_sup' r hne_ι.choose_spec)
    have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff hne_ι).mpr fun i _ ↦ (hsim i).lt_one
    let π := (existsUnique_codingMap hifs).choose
    have hπ := (existsUnique_codingMap hifs).choose_spec.1
    let ν := simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [mul_comm]
    let δ_scale : ℝ≥0 :=
      ⟨(ε : ℝ) / ((centeredHausdorffMeasure s E).toReal * c₀.toReal + 1), by positivity⟩
    have h2d_pos : 0 < 2 * d := by positivity
    have h2d_pos_enn : ENNReal.ofReal (2 * d) ^ s ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h2d_pos) ENNReal.ofReal_ne_top).ne'
    have h2d_top : ENNReal.ofReal (2 * d) ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr h2d_pos).ne' ENNReal.ofReal_ne_top
    have hδ_scale_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞) :=
      ENNReal.mul_pos h2d_pos_enn
        (ENNReal.coe_pos.mpr (by
          change 0 < (ε : ℝ) / ((centeredHausdorffMeasure s E).toReal * c₀.toReal + 1)
          positivity)).ne'
    have hcont_d : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (2 * ρ) ^ s) (𝓝 d)
        (𝓝 (ENNReal.ofReal (2 * d) ^ s)) :=
      ((ENNReal.continuous_rpow_const (y := s)).comp
        (ENNReal.continuous_ofReal.comp
          ((continuous_const (y := (2 : ℝ))).mul continuous_id))).continuousAt
    obtain ⟨δ_r, hδr_pos, hδr⟩ := Metric.mem_nhds_iff.mp
      ((tendsto_order.mp hcont_d).2
        (ENNReal.ofReal (2 * d) ^ s + ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞))
        (ENNReal.lt_add_right h2d_top hδ_scale_pos.ne'))
    let η : ℝ := min (δ_r / 2) 1
    have hη_pos : 0 < η := lt_min (half_pos hδr_pos) zero_lt_one
    have hlim_diam : Tendsto (fun b : ℕ ↦ rmax ^ b * Metric.diam E) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const (Metric.diam E)
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_diam).2 η hη_pos)
    let m := m₀ + 1
    have hm_le : rmax ^ m * Metric.diam E ≤ η := by
      have h1 : rmax ^ m ≤ rmax ^ m₀ := pow_le_pow_of_le_one hrmax0 hrmax1.le (Nat.le_succ m₀)
      exact (mul_le_mul_of_nonneg_right h1 Metric.diam_nonneg).trans (hm₀ m₀ le_rfl).le
    have hx_range : x.val ∈ Set.range π := by rw [hπ.range_eq]; exact x.property
    obtain ⟨ω_x, hω_x⟩ := hx_range
    let u₀ : Word ι := seqRestrict ω_x m
    have hu₀_len : u₀.length = m := length_seqRestrict ω_x m
    have hx_cell : x.val ∈ ifsCell f E u₀ := hω_x ▸ codingMap_mem_ifsCell_seqRestrict hifs ω_x m
    have hdiam_u₀ : Metric.diam (ifsCell f E u₀) ≤ η := by
      rw [ifsCell_def]
      calc Metric.diam (wordMap f u₀ '' E)
          ≤ wordProd r u₀ * Metric.diam E :=
            (wordMap_lipschitzWith hsim u₀).diam_image_le E hifs.attractor.isCompact.isBounded
        _ ≤ rmax ^ m * Metric.diam E := mul_le_mul_of_nonneg_right
            ((wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne_ι u₀).trans_eq (by rw [hu₀_len]))
            Metric.diam_nonneg
        _ ≤ η := hm_le
    let : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    have : BorelSpace ι := ⟨by
      ext s
      exact ⟨fun _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s),
        fun _ ↦ (Set.toFinite s).measurableSet⟩⟩
    have : IsProbabilityMeasure ν :=
      isProbabilityMeasure_simBernoulliMeasure hcard
        (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    have hπ_cont : Continuous π := by
      rw [continuous_iff_continuousAt]; intro ω
      change Tendsto π (𝓝 ω) (𝓝 (π ω))
      rw [Metric.nhds_basis_ball.tendsto_right_iff]; intro ε hε
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_diam).2 ε hε)
      rw [eventually_nhds_iff]
      refine ⟨{ω' : ℕ → ι | ∀ j < K, ω' j = ω j}, fun ω' hω' ↦ ?_, ?_, fun j _ ↦ rfl⟩
      · have hsr : seqRestrict ω' K = seqRestrict ω K := by
          apply List.ext_getElem
          · simp [length_seqRestrict]
          · intro j hj1 hj2
            have hjK : j < K := by simpa [length_seqRestrict] using hj1
            rw [seqRestrict_getElem ω' K j hjK, seqRestrict_getElem ω K j hjK]
            exact hω' j hjK
        have hp1 : π ω' ∈ ifsCell f E (seqRestrict ω K) :=
          hsr ▸ codingMap_mem_ifsCell_seqRestrict hifs ω' K
        have hp2 : π ω ∈ ifsCell f E (seqRestrict ω K) :=
          codingMap_mem_ifsCell_seqRestrict hifs ω K
        have hdiam_K : Metric.diam (ifsCell f E (seqRestrict ω K)) ≤ rmax ^ K * Metric.diam E := by
          rw [ifsCell_def]
          calc Metric.diam (wordMap f (seqRestrict ω K) '' E)
              ≤ wordProd r (seqRestrict ω K) * Metric.diam E :=
                (wordMap_lipschitzWith hsim (seqRestrict ω K)).diam_image_le E
                  hifs.attractor.isCompact.isBounded
            _ ≤ rmax ^ K * Metric.diam E := mul_le_mul_of_nonneg_right
                ((wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne_ι (seqRestrict ω K)).trans_eq
                  (by rw [length_seqRestrict]))
                Metric.diam_nonneg
        rw [Metric.mem_ball]
        exact ((Metric.dist_le_diam_of_mem
          (isCompact_ifsCell hifs.continuous hifs.attractor.isCompact _).isBounded hp1 hp2).trans
          hdiam_K).trans_lt (hK K le_rfl)
      · have heq : {ω' : ℕ → ι | ∀ j < K, ω' j = ω j} =
            ⋂ (j : Fin K), {ω' : ℕ → ι | ω' j.val = ω j.val} := by
          ext ω'; simp [Fin.forall_iff]
        rw [heq]
        exact isOpen_iInter_of_finite fun j ↦ by
          rw [show {ω' : ℕ → ι | ω' j.val = ω j.val} =
              (fun ω' : ℕ → ι ↦ ω' j.val) ⁻¹' {ω j.val} by ext; simp]
          exact (continuous_apply (ι := ℕ) (A := fun _ ↦ ι) j.val).isOpen_preimage
            ({ω j.val} : Set ι) (isOpen_discrete _)
    let Bad : Set (ℕ → ι) := ⋃ k : ℕ, {ω : ℕ → ι | ∀ j : ℕ, k ≤ j →
      ∃ (t : ℕ) (ht : t < u₀.length), ω (j * u₀.length + t) ≠ u₀[t]}
    have hBad_null : ν Bad = 0 := measure_iUnion_null fun k ↦
      simBernoulliMeasure_avoid_block_eq_zero hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
        u₀ (hu₀_len ▸ Nat.succ_pos m₀) k
    have hBad_meas : MeasurableSet Bad := by
      refine MeasurableSet.iUnion fun k ↦ ?_
      have heq : {ω : ℕ → ι | ∀ j : ℕ, k ≤ j →
          ∃ (t : ℕ) (ht : t < u₀.length), ω (j * u₀.length + t) ≠ u₀[t]} =
          ⋂ (j : ℕ) (_ : k ≤ j), ⋃ (t : Fin u₀.length),
            {ω : ℕ → ι | ω (j * u₀.length + t.val) ≠ u₀[t.val]} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Fin.exists_iff]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iUnion fun t ↦ ?_
      exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl
    have hK_ex : ∀ r : ℕ, ∃ K : Set (ℕ → ι),
        K ⊆ Badᶜ ∧ IsCompact K ∧ ν Badᶜ < ν K + ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun r ↦
      hBad_meas.compl.exists_isCompact_lt_add (measure_ne_top ν _)
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (r + 1)))
    choose K hK_sub hK_comp hK_meas using hK_ex
    let Good : Set (EuclideanSpace ℝ (Fin n)) := ⋃ r : ℕ, π '' K r
    have hGood_meas : MeasurableSet Good :=
      MeasurableSet.iUnion fun r ↦ ((hK_comp r).image hπ_cont).measurableSet
    have hEG_meas : MeasurableSet (E \ Good) :=
      hifs.attractor.isCompact.isClosed.measurableSet.diff hGood_meas
    have hμ_null : μstar (E \ Good) = 0 := by
      dsimp [μstar]; rw [ifsNaturalMeasure_def]
      rw [Measure.map_apply hπ_cont.measurable hEG_meas]
      refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) fun r ↦ ?_) bot_le
      have hsub_Kc : π ⁻¹' (E \ Good) ⊆ (K r)ᶜ := fun ω hω hωK ↦
        hω.2 (Set.mem_iUnion.mpr ⟨r, ω, hωK, rfl⟩)
      have hKc_eq : ν (K r)ᶜ ≤ ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        have huniv_split : ν (K r)ᶜ = ν Bad + ν (Badᶜ \ K r) := by
          rw [← measure_union (s₁ := Bad) (s₂ := Badᶜ \ K r)
            (Set.disjoint_left.mpr fun ω h1 hK ↦ hK.1 h1)
            (hBad_meas.compl.diff (hK_comp r).measurableSet)]
          congr 1
          ext ω
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
          by_cases h1 : ω ∈ Bad
          · simp only [h1, not_true_eq_false, false_and, or_false, iff_true]
            exact fun hK ↦ hK_sub r hK h1
          · simp [h1]
        have hdiff_le : ν (Badᶜ \ K r) ≤ ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [measure_sdiff (hK_sub r) (hK_comp r).nullMeasurableSet (measure_ne_top ν _)]
          exact tsub_le_iff_right.mpr (by rw [add_comm]; exact (hK_meas r).le)
        rw [huniv_split, hBad_null, zero_add]
        exact hdiff_le
      exact (measure_mono hsub_Kc).trans hKc_eq
    have hH_null : μH[s] (E \ Good) = 0 := by
      have h1 : (μH[s].restrict E) (E \ Good) = μH[s] E * μstar (E \ Good) :=
        congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m (E \ Good)) hprop
      rw [Measure.restrict_apply' hifs.attractor.isCompact.isClosed.measurableSet,
        Set.inter_eq_left.mpr Set.sdiff_subset, hμ_null, mul_zero] at h1
      exact h1
    have hC_null : centeredHausdorffMeasure s (E \ Good) = 0 :=
      le_antisymm ((centeredHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure hs_pos.le _).trans
        (by rw [hH_null, mul_zero])) bot_le
    let c_eff : ℝ≥0∞ := ENNReal.ofReal (2 * d) ^ s * c₀ / ENNReal.ofReal (2 * (d + η)) ^ s
    have h2dη_pos : 0 < 2 * (d + η) := by positivity
    have h2dη_top : ENNReal.ofReal (2 * (d + η)) ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr h2dη_pos).ne' ENNReal.ofReal_ne_top
    have h2dη_pos_enn : ENNReal.ofReal (2 * (d + η)) ^ s ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h2dη_pos) ENNReal.ofReal_ne_top).ne'
    have hC_good : c_eff * centeredHausdorffMeasure s Good ≤ 1 := by
      rw [centeredHausdorffMeasure_apply_measurable hGood_meas, centeredHausdorffOuterMeasure_def,
        ENNReal.mul_iSup]
      refine iSup_le fun F ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hF ↦ ?_
      refine (PaperLib.MeasureTheory.Measure.mul_centeredHausdorffPreMeasure_le_measure
        (μ := μstar) (s := s) hs_pos.le (c := c_eff) (A := F) fun y hy ↦
          (nhdsGT_basis (0 : ℝ)).frequently_iff.mpr fun δ hδ ↦ ?_).trans
        (prob_le_one (s := F))
      rcases Set.mem_iUnion.mp (hF hy) with ⟨r_idx, ω, hωK, rfl⟩
      have hω_not_bad : ω ∈ Badᶜ := hK_sub r_idx hωK
      simp only [Bad, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
        not_forall, not_not] at hω_not_bad
      have hlim_dη : Tendsto (fun b : ℕ ↦ rmax ^ b * (d + η)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const (d + η)
      obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_dη).2 δ hδ)
      obtain ⟨j, hj_ge, hj_match⟩ := hω_not_bad k₀
      let w : Word ι := seqRestrict ω (j * m)
      have hw_len : w.length = j * m := length_seqRestrict ω (j * m)
      let ρ : ℝ := wordProd r w * (d + η)
      refine ⟨ρ, ⟨mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w) (by positivity), ?_⟩, ?_⟩
      · calc ρ ≤ rmax ^ (j * m) * (d + η) := mul_le_mul_of_nonneg_right
              ((wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne_ι w).trans_eq (by rw [hw_len]))
              (by positivity)
          _ ≤ rmax ^ k₀ * (d + η) := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hrmax0 hrmax1.le
                (hj_ge.trans (Nat.le_mul_of_pos_right j (Nat.succ_pos m₀))))
              (by positivity)
          _ < δ := hk₀ k₀ le_rfl
      · let ω_tail : ℕ → ι := seqShift^[j * m] ω
        have hω_tail_apply : ∀ t : ℕ, ω_tail t = ω (j * m + t) := by
          have hshift : ∀ (k t : ℕ), (seqShift^[k] ω) t = ω (k + t) := by
            intro k; induction k with
            | zero => intro t; simp
            | succ k ih =>
              intro t
              rw [Function.iterate_succ_apply', seqShift_apply, ih, Nat.succ_add, Nat.add_succ]
          exact hshift (j * m)
        have hω_eq : ω = seqAppendWord w ω_tail :=
          (seqAppendWord_seqRestrict_seqShift ω (j * m)).symm
        have htail_u₀ : seqRestrict ω_tail m = u₀ := by
          apply List.ext_getElem
          · simp [length_seqRestrict, hu₀_len]
          · intro t ht1 ht2
            have htm : t < m := by simpa [length_seqRestrict] using ht1
            rw [seqRestrict_getElem ω_tail m t htm, hω_tail_apply t]
            simpa only [hu₀_len] using hj_match t (hu₀_len.symm ▸ htm)
        have hz_cell : π ω_tail ∈ ifsCell f E u₀ :=
          htail_u₀ ▸ codingMap_mem_ifsCell_seqRestrict hifs ω_tail m
        have hdist_zx : dist (π ω_tail) x.val ≤ η :=
          (Metric.dist_le_diam_of_mem
            (isCompact_ifsCell hifs.continuous hifs.attractor.isCompact u₀).isBounded
            hz_cell hx_cell).trans hdiam_u₀
        have hy_eq : π ω = wordMap f w (π ω_tail) := by
          calc π ω = π (seqAppendWord w ω_tail) := congr_arg π hω_eq
            _ = wordMap f w (π ω_tail) := hπ.map_seqAppendWord w ω_tail
        have hball_sub :
            wordMap f w '' Metric.closedBall x.val d ⊆ Metric.closedBall (π ω) ρ := by
          rintro _ ⟨v, hv, rfl⟩
          rw [Metric.mem_closedBall, hy_eq, dist_wordMap_eq hsim w]
          calc wordProd r w * dist v (π ω_tail)
              ≤ wordProd r w * (dist v x.val + dist x.val (π ω_tail)) :=
                mul_le_mul_of_nonneg_left (dist_triangle v x.val (π ω_tail))
                  (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
            _ ≤ wordProd r w * (d + η) := mul_le_mul_of_nonneg_left
                (add_le_add (Metric.mem_closedBall.mp hv)
                  (dist_comm x.val (π ω_tail) ▸ hdist_zx))
                (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
        have hμ_scale : ENNReal.ofReal (wordProd r w ^ s) * μstar (Metric.closedBall x.val d) ≤
            μstar (wordMap f w '' Metric.closedBall x.val d) := by
          have hrw_pos := wordProd_pos (fun i ↦ (hsim i).pos) w
          have hcell_sub : wordMap f w '' E ⊆ E := by
            have h1 := ifsCell_subset_of_mapsTo
              (fun i ↦ image_attractor_subset hifs.isHyperbolicIFS i) w
            rw [ifsCell_def, ← hifs.attractor_eq] at h1
            exact h1
          have hsub_E : wordMap f w '' (Metric.closedBall x.val d ∩ E) ⊆
              wordMap f w '' Metric.closedBall x.val d ∩ E := by
            rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
            exact ⟨⟨v, hv1, rfl⟩, hcell_sub ⟨v, hv2, rfl⟩⟩
          have hH_w : μH[s] (wordMap f w '' (Metric.closedBall x.val d ∩ E)) =
              ENNReal.ofReal (wordProd r w ^ s) * μH[s] (Metric.closedBall x.val d ∩ E) := by
            rw [← ENNReal.ofReal_rpow_of_pos hrw_pos]
            exact TauCeti.hausdorffMeasure_image_of_edist_eq (Real.toNNReal_pos.mpr hrw_pos).ne'
              (fun u v ↦ by
                rw [edist_dist, edist_dist, dist_wordMap_eq hsim w,
                  ENNReal.ofReal_mul hrw_pos.le]; rfl)
              hs_pos.le _
          have h1 := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦
            m (wordMap f w '' Metric.closedBall x.val d)) hprop
          have h2 := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦
            m (Metric.closedBall x.val d)) hprop
          simp only [Measure.restrict_apply' hifs.attractor.isCompact.isClosed.measurableSet,
            smul_apply, smul_eq_mul] at h1 h2
          have hmul_le :
              μH[s] E * (ENNReal.ofReal (wordProd r w ^ s) * μstar (Metric.closedBall x.val d)) ≤
                μH[s] E * μstar (wordMap f w '' Metric.closedBall x.val d) := by
            calc μH[s] E *
                  (ENNReal.ofReal (wordProd r w ^ s) * μstar (Metric.closedBall x.val d))
                = ENNReal.ofReal (wordProd r w ^ s) *
                    (μH[s] E * μstar (Metric.closedBall x.val d)) := by ac_rfl
              _ = ENNReal.ofReal (wordProd r w ^ s) * μH[s] (Metric.closedBall x.val d ∩ E) := by
                  rw [h2]
              _ = μH[s] (wordMap f w '' (Metric.closedBall x.val d ∩ E)) := hH_w.symm
              _ ≤ μH[s] (wordMap f w '' Metric.closedBall x.val d ∩ E) := measure_mono hsub_E
              _ = μH[s] E * μstar (wordMap f w '' Metric.closedBall x.val d) := h1
          exact (ENNReal.mul_le_mul_iff_right hH_pos.ne' hH_lt.ne).mp hmul_le
        calc c_eff * ENNReal.ofReal (2 * ρ) ^ s
            = c_eff * (ENNReal.ofReal (wordProd r w ^ s) * ENNReal.ofReal (2 * (d + η)) ^ s) := by
              congr 1
              rw [show 2 * ρ = wordProd r w * (2 * (d + η)) by dsimp [ρ]; ring,
                ENNReal.ofReal_rpow_of_pos
                  (mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w) h2dη_pos),
                Real.mul_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) h2dη_pos.le,
                ENNReal.ofReal_mul
                  (Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) _),
                ENNReal.ofReal_rpow_of_pos h2dη_pos]
          _ = ENNReal.ofReal (wordProd r w ^ s) * (c_eff * ENNReal.ofReal (2 * (d + η)) ^ s) := by
              ac_rfl
          _ = ENNReal.ofReal (wordProd r w ^ s) * (ENNReal.ofReal (2 * d) ^ s * c₀) := by
              congr 1; dsimp [c_eff]; exact ENNReal.div_mul_cancel h2dη_pos_enn h2dη_top
          _ = ENNReal.ofReal (wordProd r w ^ s) * μstar (Metric.closedBall x.val d) := by
              congr 1; dsimp [c₀]; rw [closedBallDensity_def, mul_comm]
              exact ENNReal.div_mul_cancel h2d_pos_enn h2d_top
          _ ≤ μstar (wordMap f w '' Metric.closedBall x.val d) := hμ_scale
          _ ≤ μstar (Metric.closedBall (π ω) ρ) := measure_mono hball_sub
    have hC_le_good : centeredHausdorffMeasure s E ≤ centeredHausdorffMeasure s Good := by
      calc centeredHausdorffMeasure s E
          ≤ centeredHausdorffMeasure s (Good ∪ (E \ Good)) := measure_mono (fun y hy ↦ by
            by_cases hyG : y ∈ Good; exacts [Or.inl hyG, Or.inr ⟨hy, hyG⟩])
        _ ≤ centeredHausdorffMeasure s Good + centeredHausdorffMeasure s (E \ Good) :=
            measure_union_le _ _
        _ = centeredHausdorffMeasure s Good := by rw [hC_null, add_zero]
    have hd_near : dist (d + η) d < δ_r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδr_pos)
    have hed : ENNReal.ofReal (2 * (d + η)) ^ s ≤
        ENNReal.ofReal (2 * d) ^ s + ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞) :=
      (hδr hd_near).le
    have hceff_mul : ENNReal.ofReal (2 * (d + η)) ^ s * (c_eff * centeredHausdorffMeasure s E) =
        ENNReal.ofReal (2 * d) ^ s * (centeredHausdorffMeasure s E * c₀) := by
      dsimp [c_eff]
      rw [← mul_assoc, ENNReal.mul_div_cancel h2dη_pos_enn h2dη_top]
      ac_rfl
    by_cases h1 : (1 : ℝ≥0∞) ≤ centeredHausdorffMeasure s E * c₀
    · have hstep1 : ENNReal.ofReal (2 * d) ^ s * (centeredHausdorffMeasure s E * c₀) ≤
          ENNReal.ofReal (2 * d) ^ s *
            (1 + (δ_scale : ℝ≥0∞) * (centeredHausdorffMeasure s E * c₀)) := by
        calc ENNReal.ofReal (2 * d) ^ s * (centeredHausdorffMeasure s E * c₀)
            = ENNReal.ofReal (2 * (d + η)) ^ s * (c_eff * centeredHausdorffMeasure s E) :=
              hceff_mul.symm
          _ ≤ ENNReal.ofReal (2 * (d + η)) ^ s * 1 :=
              mul_le_mul_right ((mul_le_mul_right hC_le_good c_eff).trans hC_good) _
          _ = ENNReal.ofReal (2 * (d + η)) ^ s := mul_one _
          _ ≤ ENNReal.ofReal (2 * d) ^ s + ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞) := hed
          _ ≤ ENNReal.ofReal (2 * d) ^ s +
                ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞) *
                  (centeredHausdorffMeasure s E * c₀) := by
              have hmul1 :
                  ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞) * 1 ≤
                    ENNReal.ofReal (2 * d) ^ s * (δ_scale : ℝ≥0∞) *
                      (centeredHausdorffMeasure s E * c₀) :=
                mul_le_mul_right h1 _
              rw [mul_one] at hmul1
              exact add_le_add_right hmul1 _
          _ = ENNReal.ofReal (2 * d) ^ s *
                (1 + (δ_scale : ℝ≥0∞) * (centeredHausdorffMeasure s E * c₀)) := by
              rw [mul_add, mul_one, mul_assoc]
      have hstep2 : centeredHausdorffMeasure s E * c₀ ≤
          1 + (δ_scale : ℝ≥0∞) * (centeredHausdorffMeasure s E * c₀) :=
        (ENNReal.mul_le_mul_iff_right h2d_pos_enn h2d_top).mp hstep1
      refine hstep2.trans ?_
      have hprod_ne_top : centeredHausdorffMeasure s E * c₀ ≠ ⊤ :=
        ENNReal.mul_ne_top hC_ne_top hc₀_ne_top
      have hdelta_le : (δ_scale : ℝ≥0∞) * (centeredHausdorffMeasure s E * c₀) ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hprod_ne_top, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ENNReal.toReal_mul]
        change ((ε : ℝ) / ((centeredHausdorffMeasure s E).toReal * c₀.toReal + 1)) *
          ((centeredHausdorffMeasure s E).toReal * c₀.toReal) ≤ (ε : ℝ)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [NNReal.coe_nonneg ε]
      exact add_le_add_right hdelta_le _
    · push Not at h1
      exact h1.le.trans le_self_add
  · by_cases hMc_top : Mc = ⊤
    · change Mc⁻¹ ≤ centeredHausdorffMeasure s E
      rw [hMc_top, ENNReal.inv_top]
      exact bot_le
    have hMc_pos : Mc ≠ 0 := by
      let R0 : ℝ := Metric.diam E + 1
      have hR0_pos : 0 < R0 := by linarith [Metric.diam_nonneg (s := E)]
      let x₀ : E := ⟨hifs.attractor.nonempty.some, hifs.attractor.nonempty.some_mem⟩
      have hpos_big : 0 < μstar (Metric.closedBall x₀.val R0) := by
        refine lt_of_lt_of_le zero_lt_one ?_
        rw [← ifsNaturalMeasure_attractor hcard hsim]
        exact measure_mono fun y hy ↦ Metric.mem_closedBall.mpr
          ((Metric.dist_le_diam_of_mem hifs.attractor.isCompact.isBounded hy x₀.property).trans
            (by dsimp [R0]; linarith))
      have hdens_pos : 0 < closedBallDensity μstar s x₀.val R0 := by
        rw [closedBallDensity_def]
        exact ENNReal.div_pos hpos_big.ne' (ENNReal.rpow_ne_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top)
      exact (lt_of_lt_of_le hdens_pos ((le_iSup₂_of_le R0 hR0_pos le_rfl).trans
        (le_iSup (fun y : E ↦ ⨆ d > (0 : ℝ), closedBallDensity μstar s y.val d) x₀))).ne'
    rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hMc_pos) (fun h ↦ absurd h hMc_top),
      centeredHausdorffMeasure_apply_measurable
        hifs.attractor.isCompact.isClosed.measurableSet, centeredHausdorffOuterMeasure_def]
    refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun F (_ : F ⊆ E) ↦
      centeredHausdorffPreMeasure s F) E Set.Subset.rfl) Mc)
    rw [centeredHausdorffPreMeasure_def]
    refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
      centeredHausdorffPreMeasureAux s δ E) 1 zero_lt_one) Mc)
    rw [centeredHausdorffPreMeasureAux_def, ENNReal.mul_iInf_of_ne hMc_pos hMc_top]
    refine le_iInf fun c ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hMc_pos hMc_top]
    refine le_iInf fun hc ↦ ?_
    obtain ⟨hc1, hc2⟩ := PaperLib.Metric.isCenteredClosedBallCover_iff.mp hc
    calc (1 : ℝ≥0∞) = μstar E := (ifsNaturalMeasure_attractor hcard hsim).symm
      _ ≤ μstar (⋃ idx, Option.elim (c idx) ∅ fun p ↦ Metric.closedBall p.1 p.2) :=
          measure_mono hc2
      _ ≤ ∑' idx, μstar (Option.elim (c idx) ∅ fun p ↦ Metric.closedBall p.1 p.2) :=
          measure_iUnion_le _
      _ ≤ ∑' idx, Mc * Option.elim (c idx) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
          refine tsum_le_tsum fun idx ↦ ?_
          cases hcn : c idx with
          | none => simp
          | some p =>
            simp only [Option.elim_some]
            obtain ⟨hxpE, hrp, _⟩ := hc1 idx p.1 p.2 hcn
            have hp2_pos_enn : ENNReal.ofReal (2 * p.2) ^ s ≠ 0 :=
              (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
            have hp2_top : ENNReal.ofReal (2 * p.2) ^ s ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                ENNReal.ofReal_ne_top
            have hle_M : closedBallDensity μstar s p.1 p.2 ≤ Mc :=
              (le_iSup₂_of_le p.2 hrp le_rfl).trans
                (le_iSup (fun y : E ↦ ⨆ d > (0 : ℝ), closedBallDensity μstar s y.val d)
                  ⟨p.1, hxpE⟩)
            rw [closedBallDensity_def, ENNReal.div_le_iff_le_mul
              (Or.inl hp2_pos_enn) (Or.inl hp2_top)] at hle_M
            exact hle_M
      _ = Mc * ∑' idx, Option.elim (c idx) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s :=
          ENNReal.tsum_mul_left

end MeasureTheory

end CenteredOSCDensity

end

end PaperLib
