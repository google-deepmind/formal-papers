module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StrongOSC

import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Positive Lebesgue Measure, Nonempty Interior, and Open Set Condition in One Dimension

This module establishes Schief's positive-measure theorem and the full-dimension four-way
equivalence for finite one-dimensional contracting-similarity iterated function systems at
$\sum_{i \in \iota} r_i = 1$ (equivalently `Dynamics.similarityDim r = 1`):
1. **Similarity dimension one and stopping-word measure conservation**: characterization
   `Dynamics.similarityDim_eq_one_iff`, stopping-word attractor decomposition
   `Dynamics.iUnion_stoppingWords_image_attractor`, and exact Lebesgue measure conservation
   `Dynamics.volume_attractor_inter_eq_sum_stoppingWords`.
2. **Interior witness and OSC lower volume bound**: when $\sum_{i \in \iota} r_i = 1$, nonemptiness
   of $\mathrm{int}(K)$ implies that $U = \mathrm{int}(K)$ witnesses `Dynamics.SatisfiesSOSC`
   (`Dynamics.satisfiesSOSC_of_nonempty_interior_attractor`), while `Dynamics.SatisfiesOSC` forces
   $\mathcal{L}^1(K) > 0$ (`Dynamics.volume_attractor_pos_of_satisfiesOSC`).
3. **Schief's Positive-Measure Theorem (1994, 1D)**: when $\sum_{i \in \iota} r_i = 1$ and
   $\mathcal{L}^1(K) > 0$, blowing up $K$ around a Lebesgue density point via stopping-word
   cylinder rescalings and finite-union interior conservation yields `(interior K).Nonempty`
   (`Dynamics.nonempty_interior_attractor_of_volume_pos`), completing the equivalence of
   `Dynamics.SatisfiesOSC`, `Dynamics.SatisfiesSOSC`, `(interior K).Nonempty`, and
   `0 < volume K` (together with `Dynamics.similarityDim r = 1` variants).
4. **Concrete witnesses and sharpness counterexamples**: positive full-dimension witness on
   `Dynamics.halfContractionIFS` ($K = [0, 2]$) and sharpness of $\sum_{i \in \iota} r_i = 1$ in
   both directions via `Dynamics.overlapFin2IFS` ($K = [0, 1]$, $\mathcal{L}^1(K) = 1 > 0$, OSC
   fails) and `Dynamics.cantorBoolIFS` (OSC holds, $\mathcal{L}^1(K) = 0$).

## Main declarations

- `Dynamics.similarityDim_eq_one_iff`, `Dynamics.iUnion_stoppingWords_image_attractor`,
  `Dynamics.volume_attractor_inter_eq_sum_stoppingWords`.
- `Dynamics.satisfiesSOSC_of_nonempty_interior_attractor`,
  `Dynamics.satisfiesOSC_of_nonempty_interior_attractor`,
  `Dynamics.volume_attractor_pos_of_satisfiesOSC`,
  `Dynamics.nonempty_interior_attractor_of_volume_pos`,
  `Dynamics.satisfiesSOSC_of_volume_attractor_pos`, `Dynamics.satisfiesOSC_of_volume_attractor_pos`,
  `Dynamics.nonempty_interior_attractor_of_satisfiesOSC`.
- `Dynamics.satisfiesOSC_iff_volume_attractor_pos`,
  `Dynamics.satisfiesOSC_iff_nonempty_interior_attractor`,
  `Dynamics.satisfiesSOSC_iff_volume_attractor_pos`,
  `Dynamics.volume_attractor_pos_iff_nonempty_interior`,
  `Dynamics.nonempty_interior_attractor_of_similarityDim_eq_one`,
  `Dynamics.satisfiesSOSC_of_volume_attractor_pos_of_similarityDim_eq_one`,
  `Dynamics.satisfiesOSC_of_volume_attractor_pos_of_similarityDim_eq_one`,
  `Dynamics.satisfiesOSC_iff_volume_attractor_pos_of_similarityDim_eq_one`,
  `Dynamics.satisfiesOSC_iff_nonempty_interior_attractor_of_similarityDim_eq_one`.
- `Dynamics.attractor_halfContractionIFS`, `Dynamics.volume_attractor_halfContractionIFS`,
  `Dynamics.interior_attractor_halfContractionIFS`, `Dynamics.satisfiesSOSC_halfContractionIFS`,
  `Dynamics.attractor_overlapFin2IFS`, `Dynamics.volume_attractor_overlapFin2IFS`,
  `Dynamics.interior_attractor_overlapFin2IFS`,
  `Dynamics.nonempty_interior_attractor_overlapFin2IFS`,
  `Dynamics.volume_attractor_cantorBoolIFS`, `Dynamics.interior_attractor_cantorBoolIFS`.

## References

* Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar
  sets*, arXiv:2603.07575 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Similarity Dimension One and Stopping-Word Measure Conservation -/

section SimilarityDimAndConservation

variable {ι : Type*}

/-- For contraction ratios $r_i \in (0, 1)$ over a finite index type $\iota$, Moran's similarity
dimension `Dynamics.similarityDim r` equals $1$ if and only if $\sum_{i \in \iota} r_i = 1$. -/
theorem similarityDim_eq_one_iff [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1) :
    similarityDim r = 1 ↔ ∑ i : ι, r i = 1 := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have h0 : similarityDim r = 0 := by
      classical
      rw [similarityDim_def, dite_eq_right]
      exact fun ⟨⟨i, _⟩, _⟩ ↦ IsEmpty.false i
    simp [h0]
  · refine ⟨fun hs ↦ ?_, fun hsum ↦ ?_⟩
    · have hsum := sum_rpow_similarityDim_eq_one hr0 hr1
      rw [hs] at hsum; simpa using hsum
    · exact (eq_similarityDim_of_sum_rpow_eq_one hr0 hr1 zero_le_one (by simpa using hsum)).symm

private lemma wordMap_image_attractor_sub [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    wordMap S w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ⊆
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  rintro y ⟨x, hx, rfl⟩
  rw [← range_simCodingMap_eq_attractor hsim] at hx ⊢
  obtain ⟨ω, rfl⟩ := hx
  exact ⟨seqAppendWord w ω, simCodingMap_seqAppendWord hsim w ω⟩

private lemma volume_compact_lt_top {K : Set ℝ} (hK : IsCompact K) : volume K < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  exact (measure_mono hR₀).trans_lt (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)

/-- Stopping-word decomposition of the attractor: for every scale $u \in (0, 1]$, the attractor
$K$ equals $\bigcup_{w \in \mathcal{W}(u)} S_w(K)$. -/
theorem iUnion_stoppingWords_image_attractor [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (⋃ w ∈ stoppingWords r u,
      wordMap S w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) =
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  apply Subset.antisymm (iUnion₂_subset fun w _ ↦ wordMap_image_attractor_sub hsim w)
  intro x hx
  rw [← range_simCodingMap_eq_attractor hsim] at hx
  obtain ⟨ω, rfl⟩ := hx
  obtain ⟨w, ⟨hw_mem, hw_pre⟩, _⟩ :=
    existsUnique_stoppingWords_prefix (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
  refine mem_iUnion₂.mpr ⟨w, hw_mem, simCodingMap S (seqShift^[w.length] ω), ?_, ?_⟩
  · rw [← range_simCodingMap_eq_attractor hsim]; exact mem_range_self _
  · have hω : seqAppendWord w (seqShift^[w.length] ω) = ω := by
      have h := seqAppendWord_seqRestrict_seqShift ω w.length
      rwa [hw_pre] at h
    rw [← simCodingMap_seqAppendWord hsim, hω]

/-- Exact Lebesgue measure conservation across stopping words at full similarity dimension
$\sum_{i \in \iota} r_i = 1$: for every $u \in (0, 1]$ and every Borel measurable set
$B \subseteq \mathbb{R}$, $\mathcal{L}^1(K \cap B) = \sum_{w \in \mathcal{W}(u)}
\mathcal{L}^1(S_w(K) \cap B)$. -/
theorem volume_attractor_inter_eq_sum_stoppingWords [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) :
    volume (((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ∩ B) =
      ∑ w ∈ stoppingWords r u,
        volume (wordMap S w ''
          ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ∩ B) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  have hK_fin : volume K ≠ ⊤ := (volume_compact_lt_top hhyp.attractor.isCompact).ne
  have hcov : (⋃ w ∈ stoppingWords r u, wordMap S w '' K) = K :=
    iUnion_stoppingWords_image_attractor hsim hu
  have hsum_w : ∑ w ∈ stoppingWords r u, wordProd r w = 1 := by
    simpa using sum_stoppingWords_rpow_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
      (s := 1) (by simpa using hdim) hu
  have hsum_vol : ∑ w ∈ stoppingWords r u, volume (wordMap S w '' K) = volume K := by
    simp_rw [IsContractingSimilarity.volume_wordMap_image hsim, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ wordProd_nonneg (fun i ↦ (hsim i).pos.le) w,
      hsum_w, ENNReal.ofReal_one, one_mul]
  have hle_inter : volume (K ∩ B) ≤ ∑ w ∈ stoppingWords r u, volume (wordMap S w '' K ∩ B) := by
    have h1 : K ∩ B = ⋃ w ∈ stoppingWords r u, (wordMap S w '' K ∩ B) := by
      conv_lhs => rw [← hcov]
      exact iUnion₂_inter _ _
    rw [h1]; exact measure_biUnion_finset_le (stoppingWords r u) fun w ↦ wordMap S w '' K ∩ B
  have hle_sdiff : volume (K \ B) ≤ ∑ w ∈ stoppingWords r u, volume (wordMap S w '' K \ B) := by
    have h1 : K \ B = ⋃ w ∈ stoppingWords r u, (wordMap S w '' K \ B) := by
      conv_lhs => rw [← hcov]
      ext x; simp only [Set.mem_sdiff, mem_iUnion]
      exact ⟨fun ⟨⟨w, hw, hx⟩, hxB⟩ ↦ ⟨w, hw, hx, hxB⟩,
        fun ⟨w, hw, hx, hxB⟩ ↦ ⟨⟨w, hw, hx⟩, hxB⟩⟩
    rw [h1]; exact measure_biUnion_finset_le (stoppingWords r u) fun w ↦ wordMap S w '' K \ B
  set a := volume (K ∩ B)
  set b := volume (K \ B)
  set c := ∑ w ∈ stoppingWords r u, volume (wordMap S w '' K ∩ B)
  set d := ∑ w ∈ stoppingWords r u, volume (wordMap S w '' K \ B)
  have hab : a + b = volume K := measure_inter_add_sdiff K hB
  have hcd : c + d = volume K := by
    dsimp only [c, d]; rw [← Finset.sum_add_distrib]
    simp_rw [measure_inter_add_sdiff _ hB]; exact hsum_vol
  have hc : c ≠ ⊤ := fun h ↦ hK_fin (by rw [← hcd, h]; simp)
  have hd : d ≠ ⊤ := fun h ↦ hK_fin (by rw [← hcd, h]; simp)
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc hle_inter
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top hd hle_sdiff
  have hreal : c.toReal + d.toReal = a.toReal + b.toReal := by
    rw [← ENNReal.toReal_add hc hd, hcd, ← hab, ENNReal.toReal_add ha hb]
  have hac : a.toReal = c.toReal := by
    linarith [ENNReal.toReal_mono hc hle_inter, ENNReal.toReal_mono hd hle_sdiff]
  exact (ENNReal.toReal_eq_toReal_iff' ha hc).mp hac

end SimilarityDimAndConservation

/-! ### Section 2: Interior-Witness SOSC and Positive Measure from OSC -/

section InteriorWitnessAndOSCViaMeasure

variable {ι : Type*}

/-- **Interior-Witness SOSC Lemma**: if $\sum_{i \in \iota} r_i = 1$ and the attractor $K$ has
nonempty interior, then $U := \mathrm{int}(K)$ witnesses `Dynamics.SatisfiesSOSC S K`. -/
theorem satisfiesSOSC_of_nonempty_interior_attractor [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1)
    (hint : (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty) :
    SatisfiesSOSC S
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  classical
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  have hK_comp : IsCompact K := hhyp.attractor.isCompact
  have hK_fin : volume K ≠ ⊤ := (volume_compact_lt_top hK_comp).ne
  have himg_sub : ∀ k : ι, S k '' K ⊆ K := fun k ↦ by
    simpa only [wordMap_singleton, Function.comp_id] using wordMap_image_attractor_sub hsim [k]
  have hK_union : (⋃ k : ι, S k '' K) = K := by
    dsimp only [K]; rw [IsHyperbolicIFSWith.attractor_eq]
    exact iUnion_image_attractor hhyp.isHyperbolicIFS
  have hsum_vol : ∑ k : ι, volume (S k '' K) = volume K := by
    have hvol_k : ∀ k : ι, volume (S k '' K) = ENNReal.ofReal (r k) * volume K := fun k ↦ by
      simpa [wordMap_singleton] using IsContractingSimilarity.volume_wordMap_image hsim [k] K
    simp_rw [hvol_k, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hsim k).pos.le, hdim, ENNReal.ofReal_one, one_mul]
  refine satisfiesSOSC_iff.mpr ⟨interior K, isOpen_interior,
    hK_comp.isBounded.subset interior_subset, ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rwa [inter_eq_left.mpr interior_subset]
  · refine interior_maximal ((image_mono interior_subset).trans (himg_sub i)) ?_
    simpa [wordMap_singleton] using
      IsContractingSimilarity.isOpen_wordMap_image hsim [i] isOpen_interior
  · by_contra hnot
    obtain ⟨w, hw⟩ := Set.not_disjoint_iff_nonempty_inter.mp hnot
    have hopen_i : IsOpen (S i '' interior K) := by
      simpa [wordMap_singleton] using
        IsContractingSimilarity.isOpen_wordMap_image hsim [i] isOpen_interior
    have hopen_j : IsOpen (S j '' interior K) := by
      simpa [wordMap_singleton] using
        IsContractingSimilarity.isOpen_wordMap_image hsim [j] isOpen_interior
    have hpos_inter : 0 < volume (S i '' K ∩ S j '' K) :=
      ((hopen_i.inter hopen_j).measure_pos volume ⟨w, hw⟩).trans_le
        (measure_mono (inter_subset_inter (image_mono interior_subset)
          (image_mono interior_subset)))
    let R_rest : Finset ι := (Finset.univ.erase i).erase j
    have hcov_split : K ⊆ (S i '' K ∪ S j '' K) ∪ ⋃ k ∈ R_rest, S k '' K := by
      conv_lhs => rw [← hK_union]
      intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      by_cases hki : k = i
      · subst hki; exact Or.inl (Or.inl hk)
      · by_cases hkj : k = j
        · subst hkj; exact Or.inl (Or.inr hk)
        · exact Or.inr (mem_iUnion₂.mpr ⟨k,
            Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, hk⟩)
    have hle1 : volume K ≤ volume (S i '' K ∪ S j '' K) + ∑ k ∈ R_rest, volume (S k '' K) :=
      (measure_mono hcov_split).trans <| (measure_union_le _ _).trans <|
        add_le_add le_rfl (measure_biUnion_finset_le R_rest fun k ↦ S k '' K)
    have hj_meas : MeasurableSet (S j '' K) :=
      (hK_comp.image (hsim j).continuous).isClosed.measurableSet
    have hsum_split : volume (S i '' K) + volume (S j '' K) + ∑ k ∈ R_rest, volume (S k '' K) =
        ∑ k : ι, volume (S k '' K) := by
      have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      dsimp only [R_rest]
      rw [add_assoc,
        Finset.add_sum_erase ((Finset.univ : Finset ι).erase i) (fun k ↦ volume (S k '' K)) hj_mem,
        Finset.add_sum_erase Finset.univ (fun k ↦ volume (S k '' K)) (Finset.mem_univ i)]
    have hineq : volume K + volume (S i '' K ∩ S j '' K) ≤ volume K := by
      calc volume K + volume (S i '' K ∩ S j '' K)
          ≤ (volume (S i '' K ∪ S j '' K) + ∑ k ∈ R_rest, volume (S k '' K)) +
              volume (S i '' K ∩ S j '' K) := add_le_add hle1 le_rfl
        _ = (volume (S i '' K ∪ S j '' K) + volume (S i '' K ∩ S j '' K)) +
              ∑ k ∈ R_rest, volume (S k '' K) := by ac_rfl
        _ = volume (S i '' K) + volume (S j '' K) + ∑ k ∈ R_rest, volume (S k '' K) := by
              rw [measure_union_add_inter (S i '' K) hj_meas]
        _ = volume K := hsum_split.trans hsum_vol
    have hinter_fin : volume (S i '' K ∩ S j '' K) ≠ ⊤ :=
      ne_top_of_le_ne_top hK_fin
        ((measure_mono inter_subset_left).trans (measure_mono (himg_sub i)))
    have hto := ENNReal.toReal_mono hK_fin hineq
    rw [ENNReal.toReal_add hK_fin hinter_fin] at hto
    linarith [ENNReal.toReal_pos hpos_inter.ne' hinter_fin]

/-- If $\sum_{i \in \iota} r_i = 1$ and $\mathrm{int}(K) \ne \emptyset$, then `S` satisfies the
Open Set Condition. -/
theorem satisfiesOSC_of_nonempty_interior_attractor [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1)
    (hint : (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty) :
    SatisfiesOSC S :=
  (satisfiesSOSC_of_nonempty_interior_attractor hsim hdim hint).satisfiesOSC

private lemma disjoint_wordMap_of_same_length {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) {U : Set ℝ}
    (hsub : ∀ i : ι, S i '' U ⊆ U) (hdisj : Pairwise fun i j ↦ Disjoint (S i '' U) (S j '' U))
    {w₁ w₂ : Word ι} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (wordMap S w₁ '' U) (wordMap S w₂ '' U) := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | cons i₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons i₂ t₂ =>
      by_cases hij : i₁ = i₂
      · subst hij; rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        have hinj : Function.Injective (S i₁) := by
          simpa [wordMap_singleton] using IsContractingSimilarity.injective_wordMap hsim [i₁]
        have hrec := ih (Nat.succ.inj hlen) fun ht ↦ hne (congrArg (i₁ :: ·) ht)
        exact Set.disjoint_left.mpr fun z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦
          Set.disjoint_left.mp hrec ha ((hinj (hza.trans hzb.symm)) ▸ hb)
      · rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        exact (hdisj hij).mono (image_mono (wordMap_image_subset_of_maps hsub t₁))
          (image_mono (wordMap_image_subset_of_maps hsub t₂))

/-- When $\sum_{i \in \iota} r_i = 1$, the Open Set Condition implies strictly positive Lebesgue
measure of the attractor $K$. -/
theorem volume_attractor_pos_of_satisfiesOSC [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1) (hosc : SatisfiesOSC S) :
    0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ := satisfiesOSC_iff.mp hosc
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  have hvolU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hcl_sub : ∀ i : ι, S i '' closure U ⊆ closure U := fun i ↦
    (image_closure_subset_closure_image (hsim i).continuous).trans (closure_mono (hU_sub i))
  let C : ℕ → Set ℝ := fun n ↦ ⋃ w ∈ wordsOfLengthFinset ι n, wordMap S w '' closure U
  have hC_comp : ∀ n : ℕ, IsCompact (C n) := fun n ↦
    (wordsOfLengthFinset ι n).isCompact_biUnion fun w _ ↦
      hU_bdd.isCompact_closure.image (continuous_wordMap (fun i ↦ (hsim i).continuous) w)
  have hC_anti : Antitone C := antitone_nat_of_succ_le fun n x hx ↦ by
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    have hw_len : w.length = n + 1 := mem_wordsOfLengthFinset_iff.mp hw
    have hw_ne : w ≠ [] := by intro h; simp [h] at hw_len
    have hv_mem : w.dropLast ∈ wordsOfLengthFinset ι n := by
      rw [mem_wordsOfLengthFinset_iff, List.length_dropLast, hw_len]; omega
    rw [← List.dropLast_append_getLast hw_ne, wordMap_append, Function.comp_apply,
      wordMap_singleton]
    exact mem_iUnion₂.mpr ⟨w.dropLast, hv_mem, S (w.getLast hw_ne) y, hcl_sub _ ⟨y, hy, rfl⟩, rfl⟩
  have hvolU_le : ∀ n : ℕ, volume U ≤ volume (C n) := fun n ↦ by
    have hpw : (wordsOfLengthFinset ι n : Set (Word ι)).PairwiseDisjoint
        fun w ↦ wordMap S w '' U := fun w₁ hw₁ w₂ hw₂ hne ↦
      disjoint_wordMap_of_same_length hsim hU_sub hU_disj
        ((mem_wordsOfLengthFinset_iff.mp hw₁).trans (mem_wordsOfLengthFinset_iff.mp hw₂).symm) hne
    have hV_eq : volume (⋃ w ∈ wordsOfLengthFinset ι n, wordMap S w '' U) = volume U := by
      rw [measure_biUnion_finset hpw fun w _ ↦
        (IsContractingSimilarity.isOpen_wordMap_image hsim w hU_open).measurableSet]
      simp_rw [IsContractingSimilarity.volume_wordMap_image hsim, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ wordProd_nonneg (fun i ↦ (hsim i).pos.le) w,
        sum_wordsOfLengthFinset_wordProd, hdim, one_pow, ENNReal.ofReal_one, one_mul]
    rw [← hV_eq]; exact measure_mono (iUnion₂_mono fun w _ ↦ image_mono subset_closure)
  have hInter_sub : (⋂ n : ℕ, C n) ⊆ K := by
    obtain ⟨a, ha⟩ := hhyp.attractor.nonempty
    obtain ⟨R₀, hR₀⟩ := hU_bdd.isCompact_closure.isBounded.subset_closedBall a
    let ρ := Finset.univ.sup' Finset.univ_nonempty r
    have hρ0 : 0 ≤ ρ :=
      (hsim (Classical.arbitrary ι)).pos.le.trans (Finset.le_sup' r (Finset.mem_univ _))
    intro x hx
    have hex_n : ∀ n : ℕ, ∃ z ∈ K, dist z x ≤ ρ ^ n * max R₀ 0 := fun n ↦ by
      obtain ⟨w, hw, y, hy, rfl⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
      refine ⟨wordMap S w a, wordMap_image_attractor_sub hsim w ⟨a, ha, rfl⟩, ?_⟩
      rw [IsContractingSimilarity.dist_wordMap hsim, dist_comm a y]
      exact mul_le_mul ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) w).trans_eq
          (by rw [mem_wordsOfLengthFinset_iff.mp hw]))
        ((mem_closedBall.mp (hR₀ hy)).trans (le_max_left R₀ 0)) dist_nonneg (pow_nonneg hρ0 n)
    choose z hzK hz_dist using hex_n
    have htend : Tendsto z atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
          (sup_r_lt_one fun i ↦ (hsim i).lt_one)).mul_const (max R₀ 0))
        (fun _ ↦ dist_nonneg) hz_dist
    exact hhyp.attractor.isCompact.isClosed.mem_of_tendsto htend (Eventually.of_forall hzK)
  have hInter_vol : volume (⋂ n : ℕ, C n) = ⨅ n : ℕ, volume (C n) :=
    hC_anti.measure_iInter (fun n ↦ (hC_comp n).isClosed.measurableSet.nullMeasurableSet)
      ⟨0, (volume_compact_lt_top (hC_comp 0)).ne⟩
  exact hvolU_pos.trans_le <|
    (le_iInf hvolU_le).trans (hInter_vol.symm.le.trans (measure_mono hInter_sub))

end InteriorWitnessAndOSCViaMeasure

/-! ### Section 3: Schief's Positive-Measure Theorem and Full-Dimension Equivalence -/

section SchiefPositiveMeasure

variable {ι : Type*}

private lemma interior_biUnion_eq_empty_of_isClosed {α : Type*} (s : Finset α) (E : α → Set ℝ)
    (hcl : ∀ a ∈ s, IsClosed (E a)) (hemp : ∀ a ∈ s, interior (E a) = ∅) :
    interior (⋃ a ∈ s, E a) = ∅ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hA_cl : IsClosed (E a) := hcl a (Finset.mem_cons_self a s)
    have hA_emp : interior (E a) = ∅ := hemp a (Finset.mem_cons_self a s)
    have hB_emp : interior (⋃ b ∈ s, E b) = ∅ :=
      ih (fun b hb ↦ hcl b (Finset.mem_cons_of_mem hb))
        (fun b hb ↦ hemp b (Finset.mem_cons_of_mem hb))
    have hcons : (⋃ b ∈ Finset.cons a s ha, E b) = E a ∪ ⋃ b ∈ s, E b := by ext x; simp
    rw [hcons]
    by_contra! hne
    obtain ⟨x, hx⟩ := hne
    let U := interior (E a ∪ ⋃ b ∈ s, E b)
    have hU_not_sub : ¬ (U ⊆ E a) := fun hsub ↦ by
      have hxA : x ∈ interior (E a) := interior_maximal hsub isOpen_interior hx
      rw [hA_emp] at hxA; exact hxA
    obtain ⟨y, hyU, hy_notA⟩ := Set.not_subset.mp hU_not_sub
    have hsub_B : U ∩ (E a)ᶜ ⊆ ⋃ b ∈ s, E b := fun z ⟨hzU, hzA⟩ ↦
      (interior_subset hzU).resolve_left hzA
    have hyB : y ∈ interior (⋃ b ∈ s, E b) :=
      interior_maximal hsub_B (isOpen_interior.inter hA_cl.isOpen_compl) ⟨hyU, hy_notA⟩
    rw [hB_emp] at hyB; exact hyB

private lemma exists_density_point_along_seq {K : Set ℝ} (hK_meas : MeasurableSet K)
    (hvol : 0 < volume K) {D : ℝ} (hD_pos : 0 < D) :
    ∃ x₀ ∈ K,
      Tendsto (fun n : ℕ ↦
        (volume (closedBall x₀ (D / ((n : ℝ) + 2)) \ K)).toReal / (D / ((n : ℝ) + 2)))
        atTop (𝓝 0) := by
  let ρ : ℕ → ℝ := fun n ↦ D / ((n : ℝ) + 2)
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ div_pos hD_pos (by positivity)
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
    have hfun : ρ = fun n : ℕ ↦ D * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      ext n; push_cast; dsimp only [ρ]; ring
    rw [hfun]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul D
  have hρ_nhdsGT : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ_tendsto, Eventually.of_forall hρ_pos⟩
  have hae : ∀ᵐ x ∂volume.restrict K, x ∈ K ∧
      Tendsto (fun n : ℕ ↦ volume (K ∩ closedBall x (ρ n)) / volume (closedBall x (ρ n)))
        atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem hK_meas,
      IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) K 0] with x hxK hd
    exact ⟨hxK, hd (fun _ : ℕ ↦ x) ρ hρ_nhdsGT (Eventually.of_forall fun _ ↦ by simp)⟩
  have hex : ∃ x₀ ∈ K,
      Tendsto (fun n : ℕ ↦ volume (K ∩ closedBall x₀ (ρ n)) / volume (closedBall x₀ (ρ n)))
        atTop (𝓝 1) := by
    by_contra! hall
    have hsub : univ ⊆ {x | ¬ (x ∈ K ∧ Tendsto (fun n ↦
        volume (K ∩ closedBall x (ρ n)) / volume (closedBall x (ρ n))) atTop (𝓝 1))} :=
      fun x _ ⟨hxK, ht⟩ ↦ hall x hxK ht
    have hnull : (volume.restrict K) univ = 0 := measure_mono_null hsub (ae_iff.mp hae)
    rw [Measure.restrict_apply_univ] at hnull; exact hvol.ne' hnull
  obtain ⟨x₀, hx₀, hlim⟩ := hex
  refine ⟨x₀, hx₀, ?_⟩
  have hlim_real := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  have hfun_eq : (fun n : ℕ ↦ (volume (closedBall x₀ (ρ n) \ K)).toReal / ρ n) =
      fun n : ℕ ↦ 2 * (1 - (volume (K ∩ closedBall x₀ (ρ n)) /
        volume (closedBall x₀ (ρ n))).toReal) := by
    ext n
    let Bn := closedBall x₀ (ρ n)
    have hρn : 0 < ρ n := hρ_pos n
    have hBn_vol : volume Bn = ENNReal.ofReal (2 * ρ n) := Real.volume_closedBall x₀ (ρ n)
    have hBn_fin : volume Bn ≠ ⊤ := by rw [hBn_vol]; exact ENNReal.ofReal_ne_top
    have hBn_real : (volume Bn).toReal = 2 * ρ n := by
      rw [hBn_vol, ENNReal.toReal_ofReal (by positivity)]
    have hinter_fin : volume (Bn ∩ K) ≠ ⊤ :=
      ne_top_of_le_ne_top hBn_fin (measure_mono inter_subset_left)
    have hsdiff_fin : volume (Bn \ K) ≠ ⊤ :=
      ne_top_of_le_ne_top hBn_fin (measure_mono sdiff_subset)
    have hadd : (volume (K ∩ Bn)).toReal + (volume (Bn \ K)).toReal = 2 * ρ n := by
      rw [inter_comm K Bn, ← ENNReal.toReal_add hinter_fin hsdiff_fin,
        measure_inter_add_sdiff Bn hK_meas, hBn_real]
    rw [ENNReal.toReal_div, hBn_real, show (volume (Bn \ K)).toReal =
      2 * ρ n - (volume (K ∩ Bn)).toReal by linarith]
    field_simp [hρn.ne']; ring
  rw [hfun_eq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_real).const_mul (2 : ℝ)

private lemma wordMap_affine_endpoints {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) (x : ℝ) :
    wordMap S w x = wordMap S w 0 + (wordMap S w 1 - wordMap S w 0) * x := by
  obtain ⟨ε, _, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim w
  rw [haff x, haff 1]; ring

private lemma diam_pos_of_volume_pos {K : Set ℝ} (hK_bdd : Bornology.IsBounded K)
    (hK_ne : K.Nonempty) (hvol : 0 < volume K) : 0 < Metric.diam K := by
  obtain ⟨a₀, ha₀⟩ := hK_ne
  refine lt_of_le_of_ne Metric.diam_nonneg fun h0 ↦ ?_
  have hsub : K ⊆ {a₀} := fun y hy ↦ mem_singleton_iff.mpr <| dist_le_zero.mp <|
    (Metric.dist_le_diam_of_mem hK_bdd hy ha₀).trans h0.symm.le
  exact hvol.not_ge ((measure_mono hsub).trans_eq Real.volume_singleton)

private lemma exists_active_stoppingWords_bound [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1)
    (hvol : 0 < volume
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ))
    {x₀ : ℝ}
    (hx₀ : x₀ ∈ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    let D : ℝ := Metric.diam K
    ∃ M : ℕ, 1 ≤ M ∧ ∀ ρ ∈ Ioo (0 : ℝ) D, ∃ active : Finset (Word ι),
      active ⊆ stoppingWords r (ρ / D) ∧ active.Nonempty ∧ active.card ≤ M ∧
      K ∩ closedBall x₀ ρ ⊆ (⋃ w ∈ active, wordMap S w '' K) ∧
      ∀ w ∈ active, wordMap S w '' K ⊆ closedBall x₀ (2 * ρ) := by
  classical
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  let D : ℝ := Metric.diam K
  have hK_comp : IsCompact K := hhyp.attractor.isCompact
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_fin : volume K ≠ ⊤ := (volume_compact_lt_top hK_comp).ne
  have hK_vol_pos : 0 < (volume K).toReal := ENNReal.toReal_pos hvol.ne' hK_fin
  have hD_pos : 0 < D := diam_pos_of_volume_pos hK_bdd hhyp.attractor.nonempty hvol
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * D / (rmin * (volume K).toReal))
  have hM_pos : 1 ≤ M := by
    have hpos : (0 : ℝ) < M :=
      (div_pos (mul_pos (by norm_num) hD_pos) (mul_pos hrmin0 hK_vol_pos)).trans hM
    exact_mod_cast hpos
  refine ⟨M, hM_pos, fun ρ hρ ↦ ?_⟩
  have hu_ioc : ρ / D ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hρ.1 hD_pos, (div_le_one hD_pos).mpr hρ.2.le⟩
  let active : Finset (Word ι) :=
    (stoppingWords r (ρ / D)).filter fun w ↦ (wordMap S w '' K ∩ closedBall x₀ ρ).Nonempty
  have hball2 : ∀ w ∈ active, wordMap S w '' K ⊆ closedBall x₀ (2 * ρ) := by
    rintro w hw y ⟨a, ha, rfl⟩
    obtain ⟨hw_sw, y₁, ⟨a₁, ha₁, rfl⟩, hy₁B⟩ := Finset.mem_filter.mp hw
    have hwu := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu_ioc hw_sw).2
    have h1 : dist (wordMap S w a) (wordMap S w a₁) ≤ ρ := by
      rw [IsContractingSimilarity.dist_wordMap hsim]
      exact (mul_le_mul hwu (Metric.dist_le_diam_of_mem hK_bdd ha ha₁)
        dist_nonneg hu_ioc.1.le).trans_eq (div_mul_cancel₀ ρ hD_pos.ne')
    rw [mem_closedBall]
    exact (dist_triangle _ _ _).trans
      ((add_le_add h1 (mem_closedBall.mp hy₁B)).trans_eq (by ring))
  refine ⟨active, Finset.filter_subset _ _, ?_, ?_, ?_, hball2⟩
  · have hx₀_mem : x₀ ∈ ⋃ w ∈ stoppingWords r (ρ / D), wordMap S w '' K := by
      rw [iUnion_stoppingWords_image_attractor hsim hu_ioc]; exact hx₀
    obtain ⟨w, hw, hx₀_w⟩ := mem_iUnion₂.mp hx₀_mem
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, x₀, hx₀_w, mem_closedBall_self hρ.1.le⟩⟩
  · let B2 := closedBall x₀ (2 * ρ)
    have hsum_le : ∑ w ∈ active, volume (wordMap S w '' K) ≤ volume B2 := by
      calc ∑ w ∈ active, volume (wordMap S w '' K)
          = ∑ w ∈ active, volume (wordMap S w '' K ∩ B2) := Finset.sum_congr rfl fun w hw ↦
              congrArg volume (inter_eq_left.mpr (hball2 w hw)).symm
        _ ≤ ∑ w ∈ stoppingWords r (ρ / D), volume (wordMap S w '' K ∩ B2) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = volume (K ∩ B2) := (volume_attractor_inter_eq_sum_stoppingWords hsim hdim hu_ioc
              measurableSet_closedBall).symm
        _ ≤ volume B2 := measure_mono inter_subset_right
    have hB2_vol : volume B2 = ENNReal.ofReal (4 * ρ) := by rw [Real.volume_closedBall]; ring_nf
    have hto := ENNReal.toReal_mono (by rw [hB2_vol]; exact ENNReal.ofReal_ne_top) hsum_le
    rw [ENNReal.toReal_sum fun w _ ↦ by
        rw [IsContractingSimilarity.volume_wordMap_image hsim]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin,
      hB2_vol, ENNReal.toReal_ofReal (by linarith [hρ.1])] at hto
    have hlb : (active.card : ℝ) * (rmin * (ρ / D) * (volume K).toReal) ≤ 4 * ρ := by
      calc (active.card : ℝ) * (rmin * (ρ / D) * (volume K).toReal)
          = ∑ _ ∈ active, rmin * (ρ / D) * (volume K).toReal := by simp [nsmul_eq_mul]
        _ ≤ ∑ w ∈ active, (volume (wordMap S w '' K)).toReal := Finset.sum_le_sum fun w hw ↦ by
              rw [IsContractingSimilarity.volume_wordMap_image hsim, ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)]
              exact mul_le_mul_of_nonneg_right
                (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
                  hu_ioc (Finset.mem_filter.mp hw).1).1.le ENNReal.toReal_nonneg
        _ ≤ 4 * ρ := hto
    have hcard_real : (active.card : ℝ) ≤ 4 * D / (rmin * (volume K).toReal) := by
      rw [le_div_iff₀ (mul_pos hrmin0 hK_vol_pos)]
      have hmul : (active.card : ℝ) * (rmin * (volume K).toReal) * ρ ≤ 4 * D * ρ := by
        calc (active.card : ℝ) * (rmin * (volume K).toReal) * ρ
            = (active.card : ℝ) * (rmin * (ρ / D) * (volume K).toReal) * D := by
                field_simp [hD_pos.ne']
          _ ≤ (4 * ρ) * D := mul_le_mul_of_nonneg_right hlb hD_pos.le
          _ = 4 * D * ρ := by ring
      exact le_of_mul_le_mul_right hmul hρ.1
    exact Nat.cast_le.mp (hcard_real.trans hM.le)
  · intro y ⟨hyK, hyB⟩
    have hy_mem : y ∈ ⋃ w ∈ stoppingWords r (ρ / D), wordMap S w '' K := by
      rw [iUnion_stoppingWords_image_attractor hsim hu_ioc]; exact hyK
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hy_mem
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, y, hyw, hyB⟩, hyw⟩

private lemma exists_rescaled_subseq_params [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    let D : ℝ := Metric.diam K
    ∃ (x₀ : ℝ) (M : ℕ) (φ : ℕ → ℕ) (c_seq α_seq : ℕ → Fin M → ℝ) (c_star α_star : Fin M → ℝ),
      StrictMono φ ∧
      Tendsto (fun n : ℕ ↦
        (volume (closedBall x₀ (D / ((n : ℝ) + 2)) \ K)).toReal / (D / ((n : ℝ) + 2)))
        atTop (𝓝 0) ∧
      (∀ m, Tendsto (fun k ↦ c_seq (φ k) m) atTop (𝓝 (c_star m))) ∧
      (∀ m, Tendsto (fun k ↦ α_seq (φ k) m) atTop (𝓝 (α_star m))) ∧
      (∀ m, α_star m ≠ 0) ∧
      ∀ n : ℕ, ∀ y ∈ K ∩ closedBall x₀ (D / ((n : ℝ) + 2)),
        ∃ m : Fin M, ∃ x ∈ K,
          (y - x₀) / (D / ((n : ℝ) + 2)) = c_seq n m + α_seq n m * x := by
  classical
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  let D : ℝ := Metric.diam K
  have hK_comp : IsCompact K := hhyp.attractor.isCompact
  obtain ⟨a₀, ha₀⟩ := hhyp.attractor.nonempty
  have hD_pos : 0 < D := diam_pos_of_volume_pos hK_comp.isBounded hhyp.attractor.nonempty hvol
  obtain ⟨x₀, hx₀, hdens⟩ :=
    exists_density_point_along_seq hK_comp.isClosed.measurableSet hvol hD_pos
  obtain ⟨M, hM_pos, hact_ex⟩ := exists_active_stoppingWords_bound hsim hdim hvol hx₀
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  let ρ : ℕ → ℝ := fun n ↦ D / ((n : ℝ) + 2)
  have hρ_ioo : ∀ n : ℕ, ρ n ∈ Ioo (0 : ℝ) D := fun n ↦
    ⟨div_pos hD_pos (by positivity), div_lt_self hD_pos (by linarith)⟩
  have hu_ioc : ∀ n : ℕ, ρ n / D ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨div_pos (hρ_ioo n).1 hD_pos, (div_le_one hD_pos).mpr (hρ_ioo n).2.le⟩
  choose active hact_sw hact_ne hact_card hact_cov hact_ball2 using fun n ↦ hact_ex (ρ n) (hρ_ioo n)
  let w_fn : ℕ → Fin M → Word ι := fun n m ↦ ((active n).toList)[m.val]?.getD (hact_ne n).choose
  have hw_mem : ∀ n m, w_fn n m ∈ active n := fun n m ↦ by
    dsimp only [w_fn]; cases hget : ((active n).toList)[m.val]? with
    | none => exact (hact_ne n).choose_spec
    | some w => exact Finset.mem_toList.mp (List.mem_of_getElem? hget)
  have hw_surj : ∀ n, ∀ w ∈ active n, ∃ m : Fin M, w_fn n m = w := fun n w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hw)
    exact ⟨⟨i, lt_of_lt_of_le (by simpa using hi) (hact_card n)⟩, by
      dsimp only [w_fn]; rw [List.getElem?_eq_getElem hi, Option.getD_some]⟩
  let c_seq : ℕ → Fin M → ℝ := fun n m ↦ (wordMap S (w_fn n m) 0 - x₀) / ρ n
  let α_seq : ℕ → Fin M → ℝ := fun n m ↦ (wordMap S (w_fn n m) 1 - wordMap S (w_fn n m) 0) / ρ n
  have haff_rescale : ∀ n m x,
      (wordMap S (w_fn n m) x - x₀) / ρ n = c_seq n m + α_seq n m * x := fun n m x ↦ by
    dsimp only [c_seq, α_seq]; rw [wordMap_affine_endpoints hsim (w_fn n m) x]
    field_simp [(hρ_ioo n).1.ne']; ring
  have hα_abs : ∀ n m, rmin / D ≤ |α_seq n m| ∧ |α_seq n m| ≤ 1 / D := fun n m ↦ by
    have hρn : 0 < ρ n := (hρ_ioo n).1
    have hbd := wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) (hu_ioc n) (hact_sw n (hw_mem n m))
    have hnum : |wordMap S (w_fn n m) 1 - wordMap S (w_fn n m) 0| = wordProd r (w_fn n m) := by
      simpa [Real.dist_eq] using IsContractingSimilarity.dist_wordMap hsim (w_fn n m) 1 0
    rw [show |α_seq n m| = wordProd r (w_fn n m) / ρ n by
      dsimp only [α_seq]; rw [abs_div, hnum, abs_of_pos hρn]]
    refine ⟨(div_le_div_iff₀ hD_pos hρn).mpr ?_,
      (div_le_div_iff₀ hρn hD_pos).mpr (by linarith [(le_div_iff₀ hD_pos).mp hbd.2])⟩
    have h1 := mul_lt_mul_of_pos_right hbd.1 hD_pos
    rw [mul_assoc, div_mul_cancel₀ _ hD_pos.ne'] at h1; dsimp only [rmin] at *; linarith
  let C_bd : ℝ := 2 + (1 / D) * |a₀|
  have hc_abs : ∀ n m, |c_seq n m| ≤ C_bd := fun n m ↦ by
    have hρn : 0 < ρ n := (hρ_ioo n).1
    have ha₀_ball := mem_closedBall.mp (hact_ball2 n (w_fn n m) (hw_mem n m) ⟨a₀, ha₀, rfl⟩)
    rw [Real.dist_eq] at ha₀_ball
    have hdiv : |c_seq n m + α_seq n m * a₀| ≤ 2 := by
      rw [← haff_rescale n m a₀, abs_div, abs_of_pos hρn, div_le_iff₀ hρn]; linarith
    have htri : |c_seq n m| ≤ |c_seq n m + α_seq n m * a₀| + |α_seq n m| * |a₀| := by
      calc |c_seq n m| = |(c_seq n m + α_seq n m * a₀) - α_seq n m * a₀| := by ring_nf
        _ ≤ |c_seq n m + α_seq n m * a₀| + |α_seq n m * a₀| := abs_sub _ _
        _ = |c_seq n m + α_seq n m * a₀| + |α_seq n m| * |a₀| := by rw [abs_mul]
    exact htri.trans (add_le_add hdiv (mul_le_mul_of_nonneg_right (hα_abs n m).2 (abs_nonneg a₀)))
  let Box : Set (Fin M → ℝ × ℝ) :=
    Set.pi Set.univ fun _ : Fin M ↦ Icc (-C_bd) C_bd ×ˢ Icc (-(1 / D)) (1 / D)
  obtain ⟨P_star, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_Icc : IsCompact Box).tendsto_subseq
      (x := fun n m ↦ (c_seq n m, α_seq n m))
      (fun n m _ ↦ ⟨abs_le.mp (hc_abs n m), abs_le.mp (hα_abs n m).2⟩)
  let c_star : Fin M → ℝ := fun m ↦ (P_star m).1
  let α_star : Fin M → ℝ := fun m ↦ (P_star m).2
  have hc_lim : ∀ m, Tendsto (fun k ↦ c_seq (φ k) m) atTop (𝓝 (c_star m)) :=
    fun m ↦ (Prod.tendsto_iff _ _).mp ((tendsto_pi_nhds.mp hφ_lim) m) |>.1
  have hα_lim : ∀ m, Tendsto (fun k ↦ α_seq (φ k) m) atTop (𝓝 (α_star m)) :=
    fun m ↦ (Prod.tendsto_iff _ _).mp ((tendsto_pi_nhds.mp hφ_lim) m) |>.2
  have hα_star_ne : ∀ m, α_star m ≠ 0 := fun m ↦ abs_pos.mp <|
    (div_pos hrmin0 hD_pos).trans_le <|
      ge_of_tendsto' ((hα_lim m).norm.congr fun _ ↦ Real.norm_eq_abs _) fun k ↦ (hα_abs (φ k) m).1
  refine ⟨x₀, M, φ, c_seq, α_seq, c_star, α_star, hφ_mono, hdens, hc_lim, hα_lim, hα_star_ne,
    fun n y hy ↦ ?_⟩
  obtain ⟨w, hw, x, hxK, rfl⟩ := mem_iUnion₂.mp (hact_cov n hy)
  obtain ⟨m, rfl⟩ := hw_surj n w hw
  exact ⟨m, x, hxK, haff_rescale n m x⟩

private lemma exists_rescaled_limit_covering_Ioo [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    ∃ (M : ℕ) (c_star α_star : Fin M → ℝ),
      (∀ m : Fin M, α_star m ≠ 0) ∧
      Ioo (-1 : ℝ) 1 ⊆ ⋃ m : Fin M, (fun x : ℝ ↦ c_star m + α_star m * x) '' K := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  let D : ℝ := Metric.diam K
  have hK_comp : IsCompact K := hhyp.attractor.isCompact
  obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall 0
  have hD_pos : 0 < D := diam_pos_of_volume_pos hK_comp.isBounded hhyp.attractor.nonempty hvol
  obtain ⟨x₀, M, φ, c_seq, α_seq, c_star, α_star, hφ_mono, hdens, hc_lim, hα_lim, hα_ne, hrep⟩ :=
    exists_rescaled_subseq_params hsim hdim hvol
  let ρ : ℕ → ℝ := fun n ↦ D / ((n : ℝ) + 2)
  let F_star : Set ℝ := ⋃ m : Fin M, (fun x : ℝ ↦ c_star m + α_star m * x) '' K
  have hF_closed : IsClosed F_star := (isCompact_iUnion fun m ↦
    hK_comp.image (continuous_const.add (continuous_const.mul continuous_id))).isClosed
  refine ⟨M, c_star, α_star, hα_ne, fun z hz ↦ ?_⟩
  by_contra hz_not
  obtain ⟨δ₀, hδ₀_pos, hball_disj⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl z hz_not
  let η : ℝ := min (δ₀ / 2) (min ((1 - z) / 2) ((z + 1) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos)
    (lt_min (half_pos (sub_pos.mpr hz.2)) (half_pos (by linarith [hz.1])))
  have hη_δ : η ≤ δ₀ / 2 := min_le_left _ _
  have hη_hi : z + η ≤ 1 := by
    linarith [hz.2, show η ≤ (1 - z) / 2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hη_lo : -1 ≤ z - η := by
    linarith [hz.1, show η ≤ (z + 1) / 2 from (min_le_right _ _).trans (min_le_right _ _)]
  have herr_lim : ∀ m : Fin M,
      Tendsto (fun k : ℕ ↦ |c_seq (φ k) m - c_star m| + |α_seq (φ k) m - α_star m| * R_K)
        atTop (𝓝 0) := fun m ↦ by
    have h1 : Tendsto (fun k : ℕ ↦ |c_seq (φ k) m - c_star m|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, sub_self, abs_zero] using ((hc_lim m).sub_const (c_star m)).norm
    have h2 : Tendsto (fun k : ℕ ↦ |α_seq (φ k) m - α_star m| * R_K) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, sub_self, abs_zero, zero_mul] using
        ((hα_lim m).sub_const (α_star m)).norm.mul_const R_K
    simpa using h1.add h2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    eventually_all.mpr fun m ↦ (herr_lim m).eventually (gt_mem_nhds (half_pos hδ₀_pos))
  have hlb_seq : ∀ k ≥ K₀,
      2 * η ≤ (volume (closedBall x₀ (ρ (φ k)) \ K)).toReal / ρ (φ k) := fun k hk ↦ by
    let n := φ k
    have hρn : 0 < ρ n := div_pos hD_pos (by positivity)
    let J := Ioo (x₀ + ρ n * (z - η)) (x₀ + ρ n * (z + η))
    have hJ_sub : J ⊆ closedBall x₀ (ρ n) \ K := fun y hy ↦ by
      have hty : (y - x₀) / ρ n ∈ Ioo (z - η) (z + η) :=
        ⟨(lt_div_iff₀ hρn).mpr (by linarith [hy.1]), (div_lt_iff₀ hρn).mpr (by linarith [hy.2])⟩
      have hty_z : |(y - x₀) / ρ n - z| < δ₀ / 2 :=
        abs_lt.mpr ⟨by linarith [hty.1, hη_δ], by linarith [hty.2, hη_δ]⟩
      have hy_ball : y ∈ closedBall x₀ (ρ n) := by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [(le_div_iff₀ hρn).mp (hη_lo.trans hty.1.le)],
          by linarith [(div_le_iff₀ hρn).mp (hty.2.le.trans hη_hi)]⟩
      refine ⟨hy_ball, fun hyK ↦ ?_⟩
      obtain ⟨m, x, hxK, hy_eq⟩ := hrep n y ⟨hyK, hy_ball⟩
      let u : ℝ := c_star m + α_star m * x
      have hu_far : δ₀ ≤ |u - z| := by
        by_contra! hlt
        exact hball_disj (mem_ball.mpr (by simpa [Real.dist_eq] using hlt))
          (mem_iUnion.mpr ⟨m, x, hxK, rfl⟩)
      have hx_abs : |x| ≤ R_K := by simpa [Real.dist_eq] using mem_closedBall.mp (hR_K hxK)
      have hclose : |(y - x₀) / ρ n - u| < δ₀ / 2 := by
        rw [hy_eq]; dsimp only [u]
        calc |c_seq n m + α_seq n m * x - (c_star m + α_star m * x)|
            = |(c_seq n m - c_star m) + (α_seq n m - α_star m) * x| := by ring_nf
          _ ≤ |c_seq n m - c_star m| + |(α_seq n m - α_star m) * x| := abs_add_le _ _
          _ = |c_seq n m - c_star m| + |α_seq n m - α_star m| * |x| := by rw [abs_mul]
          _ ≤ |c_seq n m - c_star m| + |α_seq n m - α_star m| * R_K :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_abs (abs_nonneg _))
          _ < δ₀ / 2 := hK₀ k hk m
      have htri : |u - z| ≤ |u - (y - x₀) / ρ n| + |(y - x₀) / ρ n - z| := abs_sub_le _ _ _
      rw [abs_sub_comm u ((y - x₀) / ρ n)] at htri
      linarith
    have hJ_vol : volume J = ENNReal.ofReal (2 * η * ρ n) := by
      dsimp only [J]; rw [Real.volume_Ioo]; ring_nf
    have hto := ENNReal.toReal_mono
      (ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
        (measure_mono sdiff_subset)) (measure_mono hJ_sub)
    rw [hJ_vol, ENNReal.toReal_ofReal (by positivity)] at hto
    exact (le_div_iff₀ hρn).mpr hto
  linarith [ge_of_tendsto (hdens.comp hφ_mono.tendsto_atTop) (eventually_atTop.mpr ⟨K₀, hlb_seq⟩)]

/-- **Schief's Positive-Measure Theorem (1994, 1D)**: for a finite nonempty family of contracting
similarities on $\mathbb{R}$ satisfying $\sum_{i \in \iota} r_i = 1$, if the attractor $K$ has
positive Lebesgue measure, then $\mathrm{int}(K)$ is nonempty. -/
theorem nonempty_interior_attractor_of_volume_pos [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty := by
  let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
  have hK_comp : IsCompact K :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  obtain ⟨M, c_star, α_star, hα_ne, hIoo_sub⟩ :=
    exists_rescaled_limit_covering_Ioo hsim hdim hvol
  let E : Fin M → Set ℝ := fun m ↦ (fun x : ℝ ↦ c_star m + α_star m * x) '' K
  by_contra hK_int_not
  have hK_int_emp : interior K = ∅ := Set.not_nonempty_iff_eq_empty.mp hK_int_not
  have hE_int_emp : ∀ m : Fin M, interior (E m) = ∅ := fun m ↦ by
    let ϕ : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (α_star m) (hα_ne m)).trans
      (Homeomorph.addLeft (c_star m))
    rw [show E m = ϕ '' K by ext y; simp [E, ϕ]]; apply eq_empty_iff_forall_notMem.mpr; intro y hy
    have hsub_K : ϕ.symm '' interior (ϕ '' K) ⊆ K := by
      rintro x ⟨z, hz, rfl⟩; obtain ⟨x', hx', rfl⟩ := interior_subset hz; simpa using hx'
    have hx_int : ϕ.symm y ∈ interior K :=
      interior_maximal hsub_K (ϕ.symm.isOpenMap _ isOpen_interior) ⟨y, hy, rfl⟩
    rw [hK_int_emp] at hx_int; exact hx_int
  have hF_int_emp : interior (⋃ m : Fin M, E m) = ∅ := by
    simpa using interior_biUnion_eq_empty_of_isClosed (Finset.univ : Finset (Fin M)) E
      (fun m _ ↦ (hK_comp.image (continuous_const.add
        (continuous_const.mul continuous_id))).isClosed)
      (fun m _ ↦ hE_int_emp m)
  have h0_mem : (0 : ℝ) ∈ interior (⋃ m : Fin M, E m) :=
    interior_maximal hIoo_sub isOpen_Ioo (by norm_num)
  rw [hF_int_emp] at h0_mem; exact h0_mem

end SchiefPositiveMeasure

section SchiefPositiveMeasureCorollaries
variable {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}

/-- Positive Lebesgue measure of $K$ implies `Dynamics.SatisfiesSOSC` at $\sum_i r_i = 1$. -/
theorem satisfiesSOSC_of_volume_attractor_pos (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    SatisfiesSOSC S ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  satisfiesSOSC_of_nonempty_interior_attractor hsim hdim
    (nonempty_interior_attractor_of_volume_pos hsim hdim hvol)

/-- **Schief's Positive-Measure OSC Theorem (1994, 1D)**: at $\sum_i r_i = 1$, positive Lebesgue
measure of $K$ implies the Open Set Condition. -/
theorem satisfiesOSC_of_volume_attractor_pos (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    SatisfiesOSC S :=
  (satisfiesSOSC_of_volume_attractor_pos hsim hdim hvol).satisfiesOSC

/-- At $\sum_i r_i = 1$, `Dynamics.SatisfiesOSC` implies `(interior K).Nonempty`. -/
theorem nonempty_interior_attractor_of_satisfiesOSC
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1)
    (hosc : SatisfiesOSC S) : (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty :=
  nonempty_interior_attractor_of_volume_pos hsim hdim
    (volume_attractor_pos_of_satisfiesOSC hsim hdim hosc)

/-- Equivalence of `Dynamics.SatisfiesOSC` and `0 < volume K` at $\sum_i r_i = 1$. -/
theorem satisfiesOSC_iff_volume_attractor_pos (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (hdim : ∑ i : ι, r i = 1) : SatisfiesOSC S ↔
      0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  ⟨volume_attractor_pos_of_satisfiesOSC hsim hdim, satisfiesOSC_of_volume_attractor_pos hsim hdim⟩

/-- Equivalence of `Dynamics.SatisfiesOSC` and `(interior K).Nonempty` at $\sum_i r_i = 1$. -/
theorem satisfiesOSC_iff_nonempty_interior_attractor
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1) :
    SatisfiesOSC S ↔ (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty :=
  ⟨nonempty_interior_attractor_of_satisfiesOSC hsim hdim,
    satisfiesOSC_of_nonempty_interior_attractor hsim hdim⟩

/-- Equivalence of `Dynamics.SatisfiesSOSC S K` and `0 < volume K` at $\sum_i r_i = 1$. -/
theorem satisfiesSOSC_iff_volume_attractor_pos
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1) :
    SatisfiesSOSC S ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ↔
      0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  ⟨fun h ↦ volume_attractor_pos_of_satisfiesOSC hsim hdim h.satisfiesOSC,
    satisfiesSOSC_of_volume_attractor_pos hsim hdim⟩

/-- Equivalence of `0 < volume K` and `(interior K).Nonempty` at $\sum_i r_i = 1$. -/
theorem volume_attractor_pos_iff_nonempty_interior
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : ∑ i : ι, r i = 1) :
    0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ↔
      (interior
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty :=
  ⟨nonempty_interior_attractor_of_volume_pos hsim hdim,
    fun h ↦ (isOpen_interior.measure_pos volume h).trans_le (measure_mono interior_subset)⟩

/-- Similarity-dimension-one variant of `Dynamics.nonempty_interior_attractor_of_volume_pos`. -/
theorem nonempty_interior_attractor_of_similarityDim_eq_one
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : similarityDim r = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty :=
  nonempty_interior_attractor_of_volume_pos hsim
    ((similarityDim_eq_one_iff (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).mp hdim) hvol

/-- `Dynamics.similarityDim r = 1` variant of `Dynamics.satisfiesSOSC_of_volume_attractor_pos`. -/
theorem satisfiesSOSC_of_volume_attractor_pos_of_similarityDim_eq_one
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : similarityDim r = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    SatisfiesSOSC S ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  satisfiesSOSC_of_volume_attractor_pos hsim
    ((similarityDim_eq_one_iff (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).mp hdim) hvol

/-- `Dynamics.similarityDim r = 1` variant of `Dynamics.satisfiesOSC_of_volume_attractor_pos`. -/
theorem satisfiesOSC_of_volume_attractor_pos_of_similarityDim_eq_one
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : similarityDim r = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    SatisfiesOSC S :=
  satisfiesOSC_of_volume_attractor_pos hsim
    ((similarityDim_eq_one_iff (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).mp hdim) hvol

/-- `Dynamics.similarityDim r = 1` variant of `Dynamics.satisfiesOSC_iff_volume_attractor_pos`. -/
theorem satisfiesOSC_iff_volume_attractor_pos_of_similarityDim_eq_one
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : similarityDim r = 1) :
    SatisfiesOSC S ↔
      0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  satisfiesOSC_iff_volume_attractor_pos hsim
    ((similarityDim_eq_one_iff (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).mp hdim)

/-- `Dynamics.similarityDim r = 1` variant of
`Dynamics.satisfiesOSC_iff_nonempty_interior_attractor`. -/
theorem satisfiesOSC_iff_nonempty_interior_attractor_of_similarityDim_eq_one
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : similarityDim r = 1) :
    SatisfiesOSC S ↔ (interior
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty :=
  satisfiesOSC_iff_nonempty_interior_attractor hsim
    ((similarityDim_eq_one_iff (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).mp hdim)
end SchiefPositiveMeasureCorollaries

/-! ### Section 4: Concrete Witnesses and Sharpness of Full Similarity Dimension -/
section WitnessesAndSharpness

private lemma overlapFin2IFS_apply_eq (i : Fin 2) (x : ℝ) :
    overlapFin2IFS i x = 2 / 3 * x + (i : ℝ) / 3 := rfl

private lemma cantorBoolIFS_apply_eq (b : Bool) (x : ℝ) :
    cantorBoolIFS b x = if b then x / 3 + 2 / 3 else x / 3 := rfl

private lemma cantorRatio_apply_eq (b : Bool) : cantorRatio b = 1 / 3 := rfl

private lemma attractor_eq_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) {a b : ℝ} (hab : a ≤ b)
    (hU : (⋃ i : ι, S i '' Icc a b) = Icc a b) :
    ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) = Icc a b := by
  let B : TopologicalSpace.NonemptyCompacts ℝ := ⟨⟨Icc a b, isCompact_Icc⟩, nonempty_Icc.mpr hab⟩
  rw [IsHyperbolicIFSWith.attractor_eq]
  exact congrArg SetLike.coe (eq_attractor_of_iUnion_image_eq (B := B)
    (isHyperbolicIFS_of_isContractingSimilarity hsim) hU).symm

/-- The attractor of `Dynamics.halfContractionIFS` is the closed interval $[0, 2]$. -/
theorem attractor_halfContractionIFS :
    ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_halfContractionIFS).attractor : Set ℝ) = Icc (0 : ℝ) 2 := by
  refine attractor_eq_Icc isContractingSimilarity_halfContractionIFS (by norm_num) ?_
  ext x; simp only [mem_iUnion, mem_image, mem_Icc, halfContractionIFS_apply]
  refine ⟨fun ⟨i, y, ⟨hy0, hy2⟩, hyx⟩ ↦ by fin_cases i <;> norm_num at hyx <;> constructor <;>
    linarith, fun ⟨hx0, hx2⟩ ↦ if hx1 : x ≤ 1 then
      ⟨0, 2 * x, ⟨by linarith, by linarith⟩, by norm_num; ring⟩
    else ⟨1, 2 * x - 2, ⟨by linarith, by linarith⟩, by norm_num; ring⟩⟩

/-- Positive witness: the attractor of `Dynamics.halfContractionIFS` has Lebesgue measure $2$. -/
theorem volume_attractor_halfContractionIFS :
    volume ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_halfContractionIFS).attractor : Set ℝ) = 2 := by
  rw [attractor_halfContractionIFS, Real.volume_Icc]; norm_num

/-- Positive witness: the interior of the attractor of `Dynamics.halfContractionIFS` is $(0, 2)$. -/
theorem interior_attractor_halfContractionIFS :
    interior ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_halfContractionIFS).attractor : Set ℝ) = Ioo (0 : ℝ) 2 := by
  rw [attractor_halfContractionIFS, interior_Icc]

/-- Positive witness: `Dynamics.halfContractionIFS` satisfies SOSC on its attractor $[0, 2]$. -/
theorem satisfiesSOSC_halfContractionIFS :
    SatisfiesSOSC halfContractionIFS
      ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_halfContractionIFS).attractor : Set ℝ) :=
  satisfiesSOSC_of_volume_attractor_pos isContractingSimilarity_halfContractionIFS
    (by norm_num) (by rw [volume_attractor_halfContractionIFS]; norm_num)

/-- The attractor of `Dynamics.overlapFin2IFS` is $[0, 1]$. -/
theorem attractor_overlapFin2IFS :
    ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_overlapFin2IFS).attractor : Set ℝ) = Icc (0 : ℝ) 1 := by
  refine attractor_eq_Icc isContractingSimilarity_overlapFin2IFS zero_le_one ?_
  ext x; simp only [mem_iUnion, mem_image, mem_Icc, overlapFin2IFS_apply_eq]
  refine ⟨fun ⟨i, y, ⟨hy0, hy1⟩, hyx⟩ ↦ by fin_cases i <;> norm_num at hyx <;> constructor <;>
    linarith, fun ⟨hx0, hx1⟩ ↦ if hx2 : x ≤ 2 / 3 then
      ⟨0, 3 / 2 * x, ⟨by linarith, by linarith⟩, by norm_num; ring⟩
    else ⟨1, 3 / 2 * (x - 1 / 3), ⟨by linarith, by linarith⟩, by norm_num; ring⟩⟩

/-- Sharpness witness: the attractor of `Dynamics.overlapFin2IFS` has Lebesgue measure $1 > 0$
even though $\sum_{i \in \mathrm{Fin}\,2} r_i = 4 / 3 \ne 1$ and OSC fails. -/
theorem volume_attractor_overlapFin2IFS :
    volume ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_overlapFin2IFS).attractor : Set ℝ) = 1 := by
  rw [attractor_overlapFin2IFS, Real.volume_Icc]; norm_num

/-- Interior of the attractor of `Dynamics.overlapFin2IFS` equals $(0, 1)$. -/
theorem interior_attractor_overlapFin2IFS :
    interior ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_overlapFin2IFS).attractor : Set ℝ) = Ioo (0 : ℝ) 1 := by
  rw [attractor_overlapFin2IFS, interior_Icc]

/-- Sharpness witness: `Dynamics.overlapFin2IFS` has nonempty attractor interior yet fails OSC. -/
theorem nonempty_interior_attractor_overlapFin2IFS :
    (interior ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_overlapFin2IFS).attractor : Set ℝ)).Nonempty := by
  rw [interior_attractor_overlapFin2IFS]; exact ⟨1 / 2, by norm_num⟩

/-- Sharpness witness: the middle-third Cantor attractor has Lebesgue measure $0$ despite
satisfying OSC (`Dynamics.satisfiesOSC_cantorBoolIFS`). -/
theorem volume_attractor_cantorBoolIFS :
    volume ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_cantorBoolIFS).attractor : Set ℝ) = 0 := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity isContractingSimilarity_cantorBoolIFS
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  have hsub01 : K ⊆ Icc (0 : ℝ) 1 := by
    dsimp only [K]; rw [IsHyperbolicIFSWith.attractor_eq]
    refine attractor_subset_of_mapsTo
      (isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_cantorBoolIFS)
      isClosed_Icc (nonempty_Icc.mpr zero_le_one) fun b x hx ↦ ?_
    rw [cantorBoolIFS_apply_eq]; cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2]
  have hcov_n : ∀ n : ℕ, K ⊆ ⋃ w ∈ wordsOfLengthFinset Bool n,
      wordMap cantorBoolIFS w '' Icc (0 : ℝ) 1 := fun n ↦ by
    induction n with
    | zero => rw [wordsOfLengthFinset_zero]; intro x hx; simpa using hsub01 hx
    | succ n ih =>
      have hK_eq : K = ⋃ b : Bool, cantorBoolIFS b '' K := by
        dsimp only [K]; rw [IsHyperbolicIFSWith.attractor_eq]
        exact (iUnion_image_attractor hhyp.isHyperbolicIFS).symm
      intro x hx; rw [hK_eq] at hx
      obtain ⟨b, y, hyK, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨u, hu, z, hz, rfl⟩ := mem_iUnion₂.mp (ih hyK)
      refine mem_iUnion₂.mpr ⟨b :: u, ?_, z, hz, rfl⟩
      rw [mem_wordsOfLengthFinset_iff, List.length_cons, mem_wordsOfLengthFinset_iff.mp hu]
  have hle_pow : ∀ n : ℕ, volume K ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := fun n ↦ by
    calc volume K
        ≤ volume (⋃ w ∈ wordsOfLengthFinset Bool n,
            wordMap cantorBoolIFS w '' Icc (0 : ℝ) 1) := measure_mono (hcov_n n)
      _ ≤ ∑ w ∈ wordsOfLengthFinset Bool n,
            volume (wordMap cantorBoolIFS w '' Icc (0 : ℝ) 1) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
          simp_rw [IsContractingSimilarity.volume_wordMap_image
            isContractingSimilarity_cantorBoolIFS, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
            mul_one, ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
              wordProd_nonneg (fun b ↦ (isContractingSimilarity_cantorBoolIFS b).pos.le) w,
            sum_wordsOfLengthFinset_wordProd]
          have hsum : ∑ b : Bool, cantorRatio b = 2 / 3 := by simp [cantorRatio_apply_eq]; norm_num
          rw [hsum]
  have hK_fin : volume K ≠ ⊤ := (volume_compact_lt_top hhyp.attractor.isCompact).ne
  have hreal_le : ∀ n : ℕ, (volume K).toReal ≤ (2 / 3 : ℝ) ^ n := fun n ↦ by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_pow n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hreal_zero : (volume K).toReal = 0 := le_antisymm
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hreal_le)
    ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (volume K)).mp hreal_zero |>.resolve_right hK_fin

/-- Sharpness witness: the middle-third Cantor attractor has empty interior despite OSC. -/
theorem interior_attractor_cantorBoolIFS :
    interior ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_cantorBoolIFS).attractor : Set ℝ) = ∅ := by
  by_contra! hne
  have hpos : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_cantorBoolIFS).attractor : Set ℝ) :=
    (isOpen_interior.measure_pos volume hne).trans_le (measure_mono interior_subset)
  rw [volume_attractor_cantorBoolIFS] at hpos; exact lt_irrefl 0 hpos

end WitnessesAndSharpness

end Dynamics
