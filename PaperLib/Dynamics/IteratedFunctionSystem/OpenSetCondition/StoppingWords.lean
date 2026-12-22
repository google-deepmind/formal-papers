module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic

/-!
# Stopping Words, Bounded Overlap, Ahlfors Regularity, and Atomlessness under OSC

This module develops the stopping-word machinery for finite one-dimensional contracting-similarity
iterated function systems satisfying the Open Set Condition (`Dynamics.SatisfiesOSC`):
1. **Stopping prefixes and stopping words**: `Dynamics.stoppingPrefixes`, `Dynamics.stoppingWords`,
   scale bounds $r_{\min} u < r_w \le u$, prefix-freeness, unique prefix decomposition, telescoping
   sums, partition of unity $\sum_{w \in \mathcal{W}(u)} r_w^s = 1$, iterated self-similarity, and
   cardinality/generation bounds.
2. **Hutchinson bounded overlap and disjoint-interior partition**: uniform multiplicity bound
   `Dynamics.exists_bounded_overlap_of_satisfiesOSC` and greedy interval coloring into $M$
   disjoint-interior subfamilies `Dynamics.exists_partition_disjoint_interior_of_satisfiesOSC`.
3. **Ahlfors $s$-regularity, Frostman bridge, and atomlessness**: upper Ahlfors $s$-regularity
   `Dynamics.isUpperAhlforsRegularWith_naturalSelfSimilarMeasure`, Frostman ball-growth bounds,
   unconditional lower Ahlfors bound on the attractor, and atomlessness
   `Dynamics.nullSingletonClass_naturalSelfSimilarMeasure`.

## Main declarations

- `Dynamics.stoppingLen`, `Dynamics.stoppingPrefixes`, `Dynamics.stoppingPrefixes_def`,
  `Dynamics.stoppingWords`, `Dynamics.stoppingWords_def`, `Dynamics.stoppingWords_one`,
  `Dynamics.stoppingPrefixes_one`, `Dynamics.mem_stoppingPrefixes_iff`,
  `Dynamics.mem_stoppingWords_iff`, `Dynamics.wordProd_stoppingWords_bounds`,
  `Dynamics.stoppingWords_prefixFree`, `Dynamics.existsUnique_stoppingWords_prefix`,
  `Dynamics.sum_stoppingPrefixes_telescoping`, `Dynamics.sum_stoppingWords_rpow_eq_one`,
  `Dynamics.naturalSelfSimilarMeasure_eq_sum_stoppingWords`, `Dynamics.card_stoppingWords_le`,
  `Dynamics.sum_stoppingPrefixes_length_rpow_le_one`, `Dynamics.card_stoppingPrefixes_length_le`.
- `Dynamics.wordMap_image_subset_of_maps`,
  `Dynamics.card_stoppingWords_filter_subset_closedBall_le`,
  `Dynamics.exists_bounded_overlap_of_satisfiesOSC`,
  `Dynamics.exists_partition_disjoint_interior_of_satisfiesOSC`.
- `Dynamics.isUpperAhlforsRegularWith_naturalSelfSimilarMeasure`,
  `Dynamics.isFrostmanMeasure_naturalSelfSimilarMeasure`,
  `Dynamics.exists_isFrostmanMeasure_naturalSelfSimilarMeasure`,
  `Dynamics.exists_lower_ahlfors_bound_of_naturalSelfSimilarMeasure`,
  `Dynamics.nullSingletonClass_naturalSelfSimilarMeasure`.

## References

* Mumtaz Hussain, Benjamin Ward, *Liminf approximation sets for abstract rationals*,
  arXiv:2309.13338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Stopping Words and Stopping Prefixes -/

section StoppingWords

variable {ι : Type*}

/-- Auxiliary length bound for stopping prefixes and stopping words. -/
@[nolint unusedArguments]
noncomputable def stoppingLen [Fintype ι] (r : ι → ℝ) (u : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, ∀ w : Word ι, w.length = N → wordProd r w ≤ u then
    Nat.find h else 0

/-- The finite set $\mathcal{T}(u) = \{v \in \iota^* : r_v > u\}$ of super-threshold prefixes. -/
noncomputable def stoppingPrefixes [Fintype ι] (r : ι → ℝ) (u : ℝ) : Finset (Word ι) := by
  classical
  exact ((Finset.range (stoppingLen r u)).biUnion (wordsOfLengthFinset ι)).filter
    fun v ↦ u < wordProd r v

/-- Definitional unfolding of `Dynamics.stoppingPrefixes`. -/
lemma stoppingPrefixes_def [Fintype ι] (r : ι → ℝ) (u : ℝ) :
    stoppingPrefixes r u = by
      classical
      exact ((Finset.range (stoppingLen r u)).biUnion (wordsOfLengthFinset ι)).filter
        fun v ↦ u < wordProd r v := rfl

/-- The stopping-word family $\mathcal{W}(u)$ at scale $u \in (0, 1]$. -/
noncomputable def stoppingWords [Fintype ι] (r : ι → ℝ) (u : ℝ) : Finset (Word ι) := by
  classical
  exact if u = 1 then {[]} else
    ((Finset.range (stoppingLen r u + 1)).biUnion (wordsOfLengthFinset ι)).filter
      fun w ↦ w ≠ [] ∧ wordProd r w ≤ u ∧ u < wordProd r w.dropLast

/-- Definitional unfolding of `Dynamics.stoppingWords`. -/
lemma stoppingWords_def [Fintype ι] (r : ι → ℝ) (u : ℝ) :
    stoppingWords r u = by
      classical
      exact if u = 1 then {[]} else
        ((Finset.range (stoppingLen r u + 1)).biUnion (wordsOfLengthFinset ι)).filter
          fun w ↦ w ≠ [] ∧ wordProd r w ≤ u ∧ u < wordProd r w.dropLast := rfl

/-- At scale $u = 1$, the stopping-word family is the singleton $\{[]\}$. -/
@[simp]
lemma stoppingWords_one [Fintype ι] (r : ι → ℝ) : stoppingWords r 1 = {[]} := by
  classical simp [stoppingWords_def]

/-- At scale $u = 1$, there are no strictly super-threshold prefixes. -/
@[simp]
lemma stoppingPrefixes_one [Fintype ι] (r : ι → ℝ) : stoppingPrefixes r 1 = ∅ := by
  classical
  have hz : stoppingLen r 1 = 0 := by
    dsimp [stoppingLen]
    split_ifs
    · rw [Nat.find_eq_zero]; intro w hw; cases List.length_eq_zero_iff.mp hw; simp
    · rfl
  simp [stoppingPrefixes_def, hz]

/-- Truncating a word increases its contraction product when $0 \le r_i \le 1$. -/
lemma wordProd_take_le {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (w : Word ι) (N : ℕ) : wordProd r w ≤ wordProd r (w.take N) := by
  conv_lhs => rw [← List.take_append_drop N w, wordProd_append]
  have hle1 : ∀ u : Word ι, wordProd r u ≤ 1 := fun u ↦ by
    induction u with
    | nil => simp
    | cons i t ih =>
      rw [wordProd_cons]
      exact (mul_le_mul (hr1 i) ih (wordProd_nonneg hr0 t) zero_le_one).trans_eq (one_mul 1)
  exact mul_le_of_le_one_right (wordProd_nonneg hr0 _) (hle1 _)

private lemma exists_stoppingLen_spec [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : 0 < u) :
    ∃ N : ℕ, (∀ w : Word ι, w.length = N → wordProd r w ≤ u) ∧
      N = stoppingLen r u := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hu (sup_r_lt_one hr1)
  have hex : ∃ N : ℕ, ∀ w : Word ι, w.length = N → wordProd r w ≤ u :=
    ⟨N₀, fun w hw ↦ (wordProd_le_pow_sup (fun i ↦ (hr0 i).le) w).trans (hw ▸ hN₀.le)⟩
  refine ⟨stoppingLen r u, ?_, rfl⟩
  dsimp [stoppingLen]
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

private lemma length_lt_stoppingLen_of_lt_wordProd [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : 0 < u) {v : Word ι}
    (hv : u < wordProd r v) : v.length < stoppingLen r u := by
  obtain ⟨N, hN, hNeq⟩ := exists_stoppingLen_spec hr0 hr1 hu
  rw [← hNeq]; by_contra! hle
  linarith [(wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) v N).trans
    (hN _ (List.length_take_of_le hle))]

/-- Membership characterization for `Dynamics.stoppingPrefixes`. -/
lemma mem_stoppingPrefixes_iff [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : 0 < u) (v : Word ι) :
    v ∈ stoppingPrefixes r u ↔ u < wordProd r v := by
  classical
  rw [stoppingPrefixes_def, Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨v.length,
    Finset.mem_range.mpr (length_lt_stoppingLen_of_lt_wordProd hr0 hr1 hu hv),
    mem_wordsOfLengthFinset_iff.mpr rfl⟩, hv⟩⟩

/-- Membership characterization for `Dynamics.stoppingWords` at $u \in (0, 1)$. -/
theorem mem_stoppingWords_iff [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : Word ι) :
    w ∈ stoppingWords r u ↔ w ≠ [] ∧ wordProd r w ≤ u ∧ u < wordProd r w.dropLast := by
  classical
  rw [stoppingWords_def]
  simp only [hu.2.ne, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.2, fun ⟨hne, hle, hgt⟩ ↦ ⟨⟨w.length, Finset.mem_range.mpr ?_,
    mem_wordsOfLengthFinset_iff.mpr rfl⟩, hne, hle, hgt⟩⟩
  have hdrop := length_lt_stoppingLen_of_lt_wordProd hr0 hr1 hu.1 hgt
  rw [List.length_dropLast] at hdrop; have := List.length_pos_of_ne_nil hne; omega

/-- Every stopping word $w \in \mathcal{W}(u)$ satisfies $r_{\min} u < r_w \le u$. -/
theorem wordProd_stoppingWords_bounds [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w : Word ι} (hw : w ∈ stoppingWords r u) :
    (Finset.univ.inf' Finset.univ_nonempty r) * u < wordProd r w ∧ wordProd r w ≤ u := by
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [stoppingWords_one, Finset.mem_singleton] at hw; subst hw
    simpa [rmin] using (Finset.inf'_lt_iff Finset.univ_nonempty).mpr
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hr1 _⟩
  · obtain ⟨hne, hle, hgt⟩ := (mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w).mp hw
    refine ⟨?_, hle⟩
    conv_rhs => rw [← List.dropLast_append_getLast hne, wordProd_append, wordProd_singleton]
    calc rmin * u < rmin * wordProd r w.dropLast := mul_lt_mul_of_pos_left hgt hrmin0
      _ ≤ r (w.getLast hne) * wordProd r w.dropLast := mul_le_mul_of_nonneg_right
          (Finset.inf'_le r (Finset.mem_univ _)) (wordProd_nonneg (fun i ↦ (hr0 i).le) _)
      _ = wordProd r w.dropLast * r (w.getLast hne) := mul_comm _ _

/-- The stopping-word family $\mathcal{W}(u)$ is prefix-free. -/
theorem stoppingWords_prefixFree [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w₁ w₂ : Word ι} (hw₁ : w₁ ∈ stoppingWords r u) (hw₂ : w₂ ∈ stoppingWords r u)
    (hpref : w₁ <+: w₂) : w₁ = w₂ := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp only [stoppingWords_one, Finset.mem_singleton] at hw₁ hw₂
    exact hw₁.trans hw₂.symm
  · obtain ⟨_, hle₁, _⟩ := (mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w₁).mp hw₁
    obtain ⟨_, _, hgt₂⟩ := (mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w₂).mp hw₂
    by_contra hne; rcases hpref with ⟨t, rfl⟩
    have ht_ne : t ≠ [] := fun ht ↦ hne (by simp [ht])
    rw [List.dropLast_append_of_ne_nil ht_ne, wordProd_append] at hgt₂
    have hle1 : wordProd r t.dropLast ≤ 1 := by
      simpa using wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) t.dropLast 0
    have hprod_le : wordProd r w₁ * wordProd r t.dropLast ≤ u :=
      (mul_le_of_le_one_right (wordProd_nonneg (fun i ↦ (hr0 i).le) w₁) hle1).trans hle₁
    linarith

/-- Every infinite symbolic sequence $\omega \in \iota^{\mathbb{N}}$ has a unique prefix in
$\mathcal{W}(u)$. -/
theorem existsUnique_stoppingWords_prefix [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (ω : ℕ → ι) :
    ∃! w : Word ι, w ∈ stoppingWords r u ∧ seqRestrict ω w.length = w := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact ⟨[], ⟨by simp, rfl⟩, fun w ⟨hw, _⟩ ↦ by simpa using hw⟩
  · obtain ⟨N, hN, _⟩ := exists_stoppingLen_spec hr0 hr1 hu.1
    have hex : ∃ n : ℕ, wordProd r (seqRestrict ω n) ≤ u :=
      ⟨N, hN _ (length_seqRestrict ω N)⟩
    classical
    let n₀ := Nat.find hex
    have hn₀_pos : 0 < n₀ := by
      by_contra! h0
      have hspec : wordProd r (seqRestrict ω n₀) ≤ u := Nat.find_spec hex
      rw [Nat.le_zero.mp h0, seqRestrict_zero, wordProd_nil] at hspec
      linarith [hu1]
    let w₀ := seqRestrict ω n₀
    have hw₀_ne : w₀ ≠ [] := fun h ↦ by
      have : w₀.length = 0 := by rw [h]; rfl
      rw [length_seqRestrict] at this; omega
    have hw₀_drop : w₀.dropLast = seqRestrict ω (n₀ - 1) := by
      dsimp [w₀]
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hn₀_pos, seqRestrict_succ_append]
      simp
    have hw₀_mem : w₀ ∈ stoppingWords r u :=
      (mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w₀).mpr
        ⟨hw₀_ne, Nat.find_spec hex, hw₀_drop ▸
          lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hn₀_pos zero_lt_one))⟩
    refine ⟨w₀, ⟨hw₀_mem, by simp [w₀]⟩, fun w ⟨hw, hseq⟩ ↦ ?_⟩
    rcases le_total w.length w₀.length with hle | hle
    · exact stoppingWords_prefixFree hr0 hr1 hu hw hw₀_mem
        (by simpa [w₀, hseq] using seqRestrict_prefix_of_le ω hle)
    · exact (stoppingWords_prefixFree hr0 hr1 hu hw₀_mem hw
        (by simpa [w₀, hseq] using seqRestrict_prefix_of_le ω hle)).symm

private lemma sum_stoppingPrefixes_addCommMonoid [Fintype ι] [Nonempty ι]
    {M : Type*} [AddCommMonoid M] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (F : Word ι → M) :
    F [] + ∑ v ∈ stoppingPrefixes r u, ∑ i : ι, F (v ++ [i]) =
      ∑ v ∈ stoppingPrefixes r u, F v + ∑ w ∈ stoppingWords r u, F w := by
  classical
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp
  · let T := stoppingPrefixes r u; let W := stoppingWords r u
    let f : Word ι × ι → Word ι := fun p ↦ p.1 ++ [p.2]
    have hf_inj : Set.InjOn f (T ×ˢ Finset.univ : Finset (Word ι × ι)) := by
      rintro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ h
      have hv : v₁ = v₂ := by
        simpa [f, List.dropLast_append_of_ne_nil] using congrArg List.dropLast h
      subst hv
      have hi : i₁ = i₂ := by simpa [f] using congrArg (List.drop v₁.length) h
      simp [hi]
    have himg : (T ×ˢ (Finset.univ : Finset ι)).image f = (T.erase []) ∪ W := by
      ext w; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_erase, f, T, W]
      constructor
      · rintro ⟨⟨v, i⟩, hvT, rfl⟩
        have hv_gt := (mem_stoppingPrefixes_iff hr0 hr1 hu.1 v).mp hvT
        by_cases hgt : u < wordProd r (v ++ [i])
        · exact Or.inl ⟨by simp, (mem_stoppingPrefixes_iff hr0 hr1 hu.1 _).mpr hgt⟩
        · exact Or.inr <| (mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ _).mpr
            ⟨by simp, le_of_not_gt hgt, by simpa [List.dropLast_append_of_ne_nil] using hv_gt⟩
      · rintro (⟨hne, hwT⟩ | hwW)
        · refine ⟨⟨w.dropLast, w.getLast hne⟩,
            (mem_stoppingPrefixes_iff hr0 hr1 hu.1 _).mpr ?_,
            List.dropLast_append_getLast hne⟩
          have hprod : wordProd r w ≤ wordProd r w.dropLast := by
            conv_lhs =>
              rw [← List.dropLast_append_getLast hne, wordProd_append, wordProd_singleton]
            exact mul_le_of_le_one_right (wordProd_nonneg (fun i ↦ (hr0 i).le) _) (hr1 _).le
          exact ((mem_stoppingPrefixes_iff hr0 hr1 hu.1 w).mp hwT).trans_le hprod
        · obtain ⟨hne, _, hw_drop⟩ := (mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w).mp hwW
          exact ⟨⟨w.dropLast, w.getLast hne⟩,
            (mem_stoppingPrefixes_iff hr0 hr1 hu.1 _).mpr hw_drop,
            List.dropLast_append_getLast hne⟩
    have hdisj : Disjoint (T.erase []) W := Finset.disjoint_left.mpr fun w hwT hwW ↦ by
      linarith [(mem_stoppingPrefixes_iff hr0 hr1 hu.1 w).mp (Finset.mem_of_mem_erase hwT),
        ((mem_stoppingWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w).mp hwW).2.1]
    have hnil : [] ∈ T := (mem_stoppingPrefixes_iff hr0 hr1 hu.1 []).mpr (by simpa using hu1)
    rw [show ∑ v ∈ T, ∑ i : ι, F (v ++ [i]) = ∑ w ∈ (T ×ˢ Finset.univ).image f, F w by
        rw [Finset.sum_image hf_inj, Finset.sum_product],
      himg, Finset.sum_union hdisj, ← add_assoc, Finset.add_sum_erase T F hnil]

/-- Telescoping sum identity over $\mathcal{T}(u)$ and $\mathcal{W}(u)$. -/
theorem sum_stoppingPrefixes_telescoping [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (F : Word ι → ℝ) :
    ∑ w ∈ stoppingWords r u, F w - F [] =
      ∑ v ∈ stoppingPrefixes r u, (∑ i : ι, F (v ++ [i]) - F v) := by
  have h := sum_stoppingPrefixes_addCommMonoid hr0 hr1 hu F
  simp only [Finset.sum_sub_distrib]; linarith

/-- Partition of unity $\sum_{w \in \mathcal{W}(u)} r_w^s = 1$ for stopping words. -/
theorem sum_stoppingWords_rpow_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∑ w ∈ stoppingWords r u, (wordProd r w) ^ s = 1 := by
  have htel := sum_stoppingPrefixes_telescoping hr0 hr1 hu fun w ↦ (wordProd r w) ^ s
  have hzero : ∀ v : Word ι, ∑ i : ι, (wordProd r (v ++ [i])) ^ s - (wordProd r v) ^ s = 0 :=
    fun v ↦ by
      simp_rw [wordProd_append, wordProd_singleton,
        Real.mul_rpow (wordProd_nonneg (fun j ↦ (hr0 j).le) v) (hr0 _).le,
        ← Finset.mul_sum, hdim, mul_one, sub_self]
  simp_rw [hzero, Finset.sum_const_zero, wordProd_nil, Real.one_rpow] at htel; linarith

/-- Iterated self-similarity equation $\mu = \sum_{w \in \mathcal{W}(u)} r_w^s (S_w)_* \mu$. -/
theorem naturalSelfSimilarMeasure_eq_sum_stoppingWords [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    naturalSelfSimilarMeasure S r s =
      ∑ w ∈ stoppingWords r u,
        ENNReal.ofReal ((wordProd r w) ^ s) •
          (naturalSelfSimilarMeasure S r s).map (wordMap S w) := by
  let μ := naturalSelfSimilarMeasure S r s
  have hμ_prob := isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have hμ_eq := naturalSelfSimilarMeasure_eq_sum_map hsim hdim
  let F : Word ι → Measure ℝ :=
    fun w ↦ ENNReal.ofReal ((wordProd r w) ^ s) • μ.map (wordMap S w)
  have hstep : ∀ v : Word ι, ∑ i : ι, F (v ++ [i]) = F v := fun v ↦ by
    ext A hA
    have hv : Measurable (wordMap S v) :=
      (continuous_wordMap (fun i ↦ (hsim i).continuous) v).measurable
    rw [finset_sum_measure_apply, show F v A =
        ENNReal.ofReal ((wordProd r v) ^ s) *
          (∑ i : ι, ENNReal.ofReal ((r i) ^ s) • μ.map (S i)) (wordMap S v ⁻¹' A) by
        dsimp [F]; rw [smul_apply, smul_eq_mul, Measure.map_apply hv hA, ← hμ_eq],
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Measurable (S i) := (hsim i).continuous.measurable
    have hvi : Measurable (wordMap S (v ++ [i])) :=
      (continuous_wordMap (fun j ↦ (hsim j).continuous) _).measurable
    dsimp [F]
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply hvi hA,
      Measure.map_apply hi (hv hA), wordProd_append, wordProd_singleton,
      Real.mul_rpow (wordProd_nonneg (fun j ↦ (hsim j).pos.le) v) (hsim i).pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (wordProd_nonneg (fun j ↦ (hsim j).pos.le) v) s),
      mul_assoc, show wordMap S (v ++ [i]) ⁻¹' A = S i ⁻¹' (wordMap S v ⁻¹' A) by
        ext x; simp [wordMap_append]]
  have htel := sum_stoppingPrefixes_addCommMonoid (fun i ↦ (hsim i).pos)
    (fun i ↦ (hsim i).lt_one) hu F
  simp_rw [hstep] at htel
  ext A hA
  have heval := congrArg (fun (m : Measure ℝ) ↦ m A) htel
  simp only [add_apply, finset_sum_measure_apply] at heval
  have hne_top : ∑ v ∈ stoppingPrefixes r u, F v A ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun v _ ↦ by
      dsimp [F]; rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
  rw [add_comm (F [] A)] at heval
  simpa [μ, F, finset_sum_measure_apply] using (ENNReal.add_right_inj hne_top).mp heval

/-- Cardinality bound $\#\mathcal{W}(u) \le r_{\min}^{-s} u^{-s}$ for stopping words. -/
theorem card_stoppingWords_le [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ((stoppingWords r u).card : ℝ) ≤
      (Finset.univ.inf' Finset.univ_nonempty r) ^ (-s) * u ^ (-s) := by
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  have hsum : ((stoppingWords r u).card : ℝ) * (rmin * u) ^ s ≤ 1 := calc
    ((stoppingWords r u).card : ℝ) * (rmin * u) ^ s
        = ∑ _ ∈ stoppingWords r u, (rmin * u) ^ s := by simp [nsmul_eq_mul]
    _ ≤ ∑ w ∈ stoppingWords r u, (wordProd r w) ^ s := Finset.sum_le_sum fun w hw ↦
        Real.rpow_le_rpow (mul_pos hrmin0 hu.1).le
          (wordProd_stoppingWords_bounds hr0 hr1 hu hw).1.le hs0
    _ = 1 := sum_stoppingWords_rpow_eq_one hr0 hr1 hdim hu
  calc ((stoppingWords r u).card : ℝ)
      ≤ 1 / (rmin * u) ^ s :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hrmin0 hu.1) s)).mpr hsum
    _ = (rmin * u) ^ (-s) := by rw [one_div, ← Real.rpow_neg (mul_pos hrmin0 hu.1).le]
    _ = rmin ^ (-s) * u ^ (-s) := Real.mul_rpow hrmin0.le hu.1.le

/-- Power distribution over `Dynamics.wordProd`. -/
lemma wordProd_rpow {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (s : ℝ) (v : Word ι) :
    (wordProd r v) ^ s = wordProd (fun i ↦ (r i) ^ s) v := by
  induction v with
  | nil => simp
  | cons i t ih =>
    rw [wordProd_cons, wordProd_cons, Real.mul_rpow (hr0 i) (wordProd_nonneg hr0 t), ih]

/-- Generation weight bound $\sum_{v \in \mathcal{T}(u),\, |v| = k} r_v^s \le 1$. -/
theorem sum_stoppingPrefixes_length_rpow_le_one [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) (u : ℝ) (k : ℕ) :
    ∑ v ∈ (stoppingPrefixes r u).filter (·.length = k), (wordProd r v) ^ s ≤ 1 := calc
  ∑ v ∈ (stoppingPrefixes r u).filter (·.length = k), (wordProd r v) ^ s
      ≤ ∑ v ∈ wordsOfLengthFinset ι k, (wordProd r v) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun v hv ↦ mem_wordsOfLengthFinset_iff.mpr (Finset.mem_filter.mp hv).2)
          fun v _ _ ↦ Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hr0 i).le) v) s
  _ = ∑ v ∈ wordsOfLengthFinset ι k, wordProd (fun i ↦ (r i) ^ s) v :=
      Finset.sum_congr rfl fun v _ ↦ wordProd_rpow (fun i ↦ (hr0 i).le) s v
  _ = 1 := by rw [sum_wordsOfLengthFinset_wordProd, hdim, one_pow]

/-- Generation cardinality bound $\#\{v \in \mathcal{T}(u) : |v| = k\} \le u^{-s}$. -/
theorem card_stoppingPrefixes_length_le [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (((stoppingPrefixes r u).filter (·.length = k)).card : ℝ) ≤ u ^ (-s) := by
  have hsum : (((stoppingPrefixes r u).filter (·.length = k)).card : ℝ) * u ^ s ≤ 1 := calc
    (((stoppingPrefixes r u).filter (·.length = k)).card : ℝ) * u ^ s
        = ∑ _ ∈ (stoppingPrefixes r u).filter (·.length = k), u ^ s := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ (stoppingPrefixes r u).filter (·.length = k), (wordProd r v) ^ s :=
        Finset.sum_le_sum fun v hv ↦ Real.rpow_le_rpow hu.le
          ((mem_stoppingPrefixes_iff hr0 hr1 hu v).mp (Finset.mem_filter.mp hv).1).le hs0
    _ ≤ 1 := sum_stoppingPrefixes_length_rpow_le_one hr0 hdim u k
  rw [Real.rpow_neg hu.le, ← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hu s)).mpr hsum

end StoppingWords

/-! ### Section 2: Hutchinson Bounded Overlap and Disjoint-Interior Partition -/

section BoundedOverlap

variable {ι : Type*}

/-- Forward invariance of a set $U$ extends to all finite word maps $S_w$. -/
lemma wordMap_image_subset_of_maps {S : ι → ℝ → ℝ} {U : Set ℝ}
    (hsub : ∀ i : ι, S i '' U ⊆ U) (w : Word ι) : wordMap S w '' U ⊆ U := by
  induction w with
  | nil => simp
  | cons i t ih => rw [wordMap_cons, image_comp]; exact (image_mono ih).trans (hsub i)

private lemma disjoint_wordMap_image_of_not_prefix {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) {U : Set ℝ}
    (hsub : ∀ i, S i '' U ⊆ U) (hdisj : Pairwise fun i j ↦ Disjoint (S i '' U) (S j '' U))
    (w₁ w₂ : Word ι) (h1 : ¬ w₁ <+: w₂) (h2 : ¬ w₂ <+: w₁) :
    Disjoint (wordMap S w₁ '' U) (wordMap S w₂ '' U) := by
  induction w₁ generalizing w₂ with
  | nil => exact absurd List.nil_prefix h1
  | cons i₁ t₁ ih =>
    cases w₂ with
    | nil => exact absurd List.nil_prefix h2
    | cons i₂ t₂ =>
      by_cases hij : i₁ = i₂
      · subst hij; rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        have hinj : Function.Injective (S i₁) := by
          simpa [wordMap_singleton] using IsContractingSimilarity.injective_wordMap hsim [i₁]
        have hrec := ih t₂ (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact Set.disjoint_left.mpr fun z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦
          Set.disjoint_left.mp hrec ha ((hinj (hza.trans hzb.symm)) ▸ hb)
      · rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        exact (hdisj hij).mono (image_mono (wordMap_image_subset_of_maps hsub t₁))
          (image_mono (wordMap_image_subset_of_maps hsub t₂))

/-- Volume packing bound for stopping words whose $S_w(U)$ images lie inside a closed ball. -/
lemma card_stoppingWords_filter_subset_closedBall_le [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {U : Set ℝ} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_sub : ∀ i, S i '' U ⊆ U) (hU_disj : Pairwise fun i j ↦ Disjoint (S i '' U) (S j '' U))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {W₀ : Finset (Word ι)}
    (hW₀ : W₀ ⊆ stoppingWords r u) {c R : ℝ} (hR : 0 ≤ R)
    (hcov : ∀ w ∈ W₀, wordMap S w '' U ⊆ closedBall c R) :
    (W₀.card : ℝ) * (Finset.univ.inf' Finset.univ_nonempty r * u) * (volume U).toReal ≤
      2 * R := by
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall 0
  have hvol_lt_top : volume U < ⊤ :=
    (measure_mono hR₀).trans_lt (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)
  have hpw : (W₀ : Set (Word ι)).PairwiseDisjoint fun w ↦ wordMap S w '' U :=
    fun w₁ hw₁ w₂ hw₂ hne ↦
      disjoint_wordMap_image_of_not_prefix hsim hU_sub hU_disj w₁ w₂
        (fun hp ↦ hne (stoppingWords_prefixFree (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) hu (hW₀ hw₁) (hW₀ hw₂) hp))
        (fun hp ↦ hne (stoppingWords_prefixFree (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) hu (hW₀ hw₂) (hW₀ hw₁) hp).symm)
  have hsum_le : ∑ w ∈ W₀, volume (wordMap S w '' U) ≤ volume (closedBall c R) := by
    rw [← measure_biUnion_finset hpw fun w _ ↦
      (IsContractingSimilarity.isOpen_wordMap_image hsim w hU_open).measurableSet]
    exact measure_mono (iUnion₂_subset hcov)
  have hsum_real : (∑ w ∈ W₀, (volume (wordMap S w '' U)).toReal) ≤ 2 * R := by
    have hto := ENNReal.toReal_mono (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
      hsum_le
    rw [ENNReal.toReal_sum fun w _ ↦ by
        rw [IsContractingSimilarity.volume_wordMap_image hsim]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt_top.ne,
      Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)] at hto
    exact hto
  calc (W₀.card : ℝ) * (rmin * u) * (volume U).toReal
      = ∑ _ ∈ W₀, (rmin * u) * (volume U).toReal := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ w ∈ W₀, (volume (wordMap S w '' U)).toReal := Finset.sum_le_sum fun w hw ↦ by
        rw [IsContractingSimilarity.volume_wordMap_image hsim, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)]
        exact mul_le_mul_of_nonneg_right (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) hu (hW₀ hw)).1.le ENNReal.toReal_nonneg
    _ ≤ 2 * R := hsum_real

/-- **Hutchinson Bounded Overlap Lemma**: under the Open Set Condition, there exists $M \ge 1$
such that for every $u \in (0, 1]$ and $x \in \mathbb{R}$, at most $M$ stopping-word intervals
$S_w([0, 1])$ ($w \in \mathcal{W}(u)$) contain $x$. -/
theorem exists_bounded_overlap_of_satisfiesOSC [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hosc : SatisfiesOSC S) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ u ∈ Ioc (0 : ℝ) 1, ∀ (x : ℝ)
      [DecidablePred fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1],
      ((stoppingWords r u).filter fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1).card ≤ M := by
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ := hosc
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall 0
  have hU_vol_pos : 0 < (volume U).toReal := ENNReal.toReal_pos
    (hU_open.measure_pos volume hU_ne).ne'
    ((measure_mono hR₀).trans_lt (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)).ne
  have hR₀_pos : 0 ≤ R₀ :=
    let ⟨y₀, hy₀⟩ := hU_ne
    dist_nonneg.trans (mem_closedBall.mp (hR₀ hy₀))
  let R := R₀ + 1
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (2 * R / (rmin * (volume U).toReal)))
  refine ⟨M, Nat.one_le_cast.mp ((le_max_left 1 _).trans hM.le), fun u hu x _ ↦ ?_⟩
  let W₀ := (stoppingWords r u).filter fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1
  have hcov : ∀ w ∈ W₀, wordMap S w '' U ⊆ closedBall x (u * R) := by
    rintro w hw z ⟨y, hyU, rfl⟩
    obtain ⟨t, ht, htx⟩ := (Finset.mem_filter.mp hw).2
    have hwu := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu (Finset.mem_filter.mp hw).1).2
    have hdist_t : dist (0 : ℝ) t ≤ 1 := by simp [Real.dist_eq, abs_of_nonneg ht.1, ht.2]
    rw [mem_closedBall, ← htx, IsContractingSimilarity.dist_wordMap hsim]
    exact (mul_le_mul_of_nonneg_left ((dist_triangle y 0 t).trans
        (add_le_add (mem_closedBall.mp (hR₀ hyU)) hdist_t))
        (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)).trans
      (mul_le_mul_of_nonneg_right hwu (by linarith))
  have hbd := card_stoppingWords_filter_subset_closedBall_le hsim hU_open hU_bdd hU_sub
    hU_disj hu (Finset.filter_subset _ _) (mul_nonneg hu.1.le (by linarith)) hcov
  have hreal : (W₀.card : ℝ) ≤ 2 * R / (rmin * (volume U).toReal) := by
    rw [le_div_iff₀ (mul_pos hrmin0 hU_vol_pos)]; exact le_of_mul_le_mul_right (by linarith) hu.1
  exact Nat.cast_le.mp (hreal.trans ((le_max_right 1 _).trans hM.le))

private lemma greedy_interval_partition {ι : Type*} {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) {M : ℕ} (F : Finset (Word ι))
    (hbd : ∀ (x : ℝ) [DecidablePred fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1],
      (F.filter fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1).card ≤ M) :
    ∃ W : Fin M → Finset (Word ι),
      (∀ k, ∀ w ∈ W k, w ∈ F) ∧ (∀ w ∈ F, ∃! k, w ∈ W k) ∧
        ∀ k, (W k : Set (Word ι)).PairwiseDisjoint fun w ↦
          interior (wordMap S w '' Icc (0 : ℝ) 1) := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ F : Finset (Word ι), F.card = n →
      (∀ (x : ℝ) [DecidablePred fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1],
        (F.filter fun w ↦ x ∈ wordMap S w '' Icc (0 : ℝ) 1).card ≤ M) →
      ∃ W : Fin M → Finset (Word ι),
        (∀ k, ∀ w ∈ W k, w ∈ F) ∧ (∀ w ∈ F, ∃! k, w ∈ W k) ∧
          ∀ k, (W k : Set (Word ι)).PairwiseDisjoint fun w ↦
            interior (wordMap S w '' Icc (0 : ℝ) 1) from hmain F.card F rfl hbd
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro F hF_card hF_bd
    by_cases hF_ne : F.Nonempty
    · let a : Word ι → ℝ := fun w ↦ min (wordMap S w 0) (wordMap S w 1)
      obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := F.exists_max_image a hF_ne
      let F' := F.erase w₀
      have hF'_lt : F'.card < n := by rw [← hF_card]; exact Finset.card_erase_lt_of_mem hw₀_mem
      obtain ⟨W', hW'_sub, hW'_uniq, hW'_disj⟩ := ih F'.card hF'_lt F' rfl fun x _ ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
          (hF_bd x)
      let C : Finset (Fin M) := Finset.univ.filter fun k ↦ ∃ v ∈ W' k,
        ¬ Disjoint (interior (wordMap S w₀ '' Icc (0 : ℝ) 1))
          (interior (wordMap S v '' Icc (0 : ℝ) 1))
      have hC_lt : C.card < M := by
        have hex : ∀ k ∈ C, ∃ v ∈ W' k, a w₀ ∈ wordMap S v '' Icc (0 : ℝ) 1 := by
          intro k hk
          obtain ⟨v, hvWk, hnot⟩ := (Finset.mem_filter.mp hk).2
          obtain ⟨y, hy0, hyv⟩ := Set.not_disjoint_iff.mp hnot
          rw [IsContractingSimilarity.interior_wordMap_image_Icc hsim] at hy0 hyv
          refine ⟨v, hvWk, ?_⟩
          rw [IsContractingSimilarity.wordMap_image_Icc hsim]
          exact ⟨hw₀_max v (Finset.erase_subset _ _ (hW'_sub k v hvWk)),
            (hy0.1.trans hyv.2).le⟩
        choose v hv_mem hv_in using hex
        let S_bad : Finset (Word ι) := C.attach.image fun k ↦ v k.val k.property
        have hS_inj : Set.InjOn (fun k : {k : Fin M // k ∈ C} ↦ v k.val k.property)
            (C.attach : Finset {k : Fin M // k ∈ C}) := by
          rintro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq
          obtain ⟨k, _, hk_uniq⟩ := hW'_uniq _ (hW'_sub k₁ _ (hv_mem k₁ hk₁))
          have h2 : v k₁ hk₁ ∈ W' k₂ := by dsimp at heq; rw [heq]; exact hv_mem k₂ hk₂
          have : k₁ = k₂ := (hk_uniq k₁ (hv_mem k₁ hk₁)).trans (hk_uniq k₂ h2).symm
          subst this; rfl
        have hw₀_not : w₀ ∉ S_bad := fun hmem ↦ by
          obtain ⟨⟨k, hk⟩, _, heq⟩ := Finset.mem_image.mp hmem
          have hF' := hW'_sub k _ (hv_mem k hk)
          dsimp at heq; rw [heq] at hF'; exact Finset.notMem_erase w₀ F hF'
        have hsub_F :
            insert w₀ S_bad ⊆ F.filter fun w ↦ a w₀ ∈ wordMap S w '' Icc (0 : ℝ) 1 := by
          intro w hw; rw [Finset.mem_filter]
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact ⟨hw₀_mem, by
              rw [IsContractingSimilarity.wordMap_image_Icc hsim]; exact ⟨le_rfl, min_le_max⟩⟩
          · obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hwS
            exact ⟨Finset.erase_subset _ _ (hW'_sub k _ (hv_mem k hk)), hv_in k hk⟩
        have hcard_le : C.card + 1 ≤ M := by
          rw [← Finset.card_attach (s := C), ← Finset.card_image_of_injOn hS_inj,
            ← Finset.card_insert_of_notMem hw₀_not]
          exact (Finset.card_le_card hsub_F).trans (hF_bd (a w₀))
        omega
      have hk₀_ex : ∃ k₀ : Fin M, k₀ ∉ C := by
        by_contra! hall
        have : C.card = M := by rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_fin]
        omega
      obtain ⟨k₀, hk₀⟩ := hk₀_ex
      let W : Fin M → Finset (Word ι) :=
        fun k ↦ if k = k₀ then insert w₀ (W' k₀) else W' k
      refine ⟨W, fun k w hw ↦ ?_, fun w hw ↦ ?_, fun k ↦ ?_⟩
      · dsimp [W] at hw; split_ifs at hw with hk
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          exacts [hw₀_mem, Finset.erase_subset _ _ (hW'_sub k₀ w hw')]
        · exact Finset.erase_subset _ _ (hW'_sub k w hw)
      · by_cases hw0 : w = w₀
        · subst hw0; refine ⟨k₀, by simp [W], fun k hk ↦ ?_⟩
          by_contra hne; dsimp [W] at hk; simp only [hne, ↓reduceIte] at hk
          exact Finset.notMem_erase w F (hW'_sub k w hk)
        · obtain ⟨k, hk_mem, hk_uniq⟩ := hW'_uniq w (Finset.mem_erase.mpr ⟨hw0, hw⟩)
          refine ⟨k, by
              dsimp [W]
              split_ifs with hk
              · exact Finset.mem_insert_of_mem (hk ▸ hk_mem)
              · exact hk_mem,
            fun k' hk' ↦ ?_⟩
          dsimp [W] at hk'; split_ifs at hk' with hk
          · rcases Finset.mem_insert.mp hk' with rfl | hk0
            · exact (hw0 rfl).elim
            · exact hk.trans (hk_uniq k₀ hk0)
          · exact hk_uniq k' hk'
      · dsimp [W]; split_ifs with hk
        · intro w₁ hw₁ w₂ hw₂ hne
          rcases Finset.mem_insert.mp hw₁ with rfl | hw₁' <;>
            rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
          · exact (hne rfl).elim
          · by_contra hnot
            exact hk₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, w₂, hw₂', hnot⟩)
          · by_contra hnot
            exact hk₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, w₁, hw₁',
              fun hd ↦ hnot hd.symm⟩)
          · exact hW'_disj k₀ hw₁' hw₂' hne
        · exact hW'_disj k
    · rw [Finset.not_nonempty_iff_eq_empty] at hF_ne; subst hF_ne
      exact ⟨fun _ ↦ ∅, fun _ _ h ↦ by simp at h, fun _ h ↦ by simp at h,
        fun _ ↦ by simp⟩

/-- **Disjoint-interior stopping-word partition**: under the Open Set Condition, $\mathcal{W}(u)$
partitions into $M$ subfamilies with pairwise disjoint open interiors inside each subfamily. -/
theorem exists_partition_disjoint_interior_of_satisfiesOSC [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hosc : SatisfiesOSC S) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ u ∈ Ioc (0 : ℝ) 1, ∃ W : Fin M → Finset (Word ι),
      (∀ k, ∀ w ∈ W k, w ∈ stoppingWords r u) ∧
      (∀ w ∈ stoppingWords r u, ∃! k, w ∈ W k) ∧
      (∀ k, (W k : Set (Word ι)).PairwiseDisjoint fun w ↦
        interior (wordMap S w '' Icc (0 : ℝ) 1)) := by
  obtain ⟨M, hM, hbd⟩ := exists_bounded_overlap_of_satisfiesOSC hsim hosc
  exact ⟨M, hM, fun u hu ↦ greedy_interval_partition hsim (stoppingWords r u) (hbd u hu)⟩

end BoundedOverlap

/-! ### Section 3: Ahlfors $s$-Regularity, Frostman Bridge, and Atomlessness -/

section AhlforsRegularity

variable {ι : Type*}

/-- **Upper Ahlfors $s$-regularity** of `Dynamics.naturalSelfSimilarMeasure` under OSC. -/
theorem isUpperAhlforsRegularWith_naturalSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) {s : ℝ} (hs0 : 0 < s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) (hosc : SatisfiesOSC S) :
    ∃ A : ℝ≥0, 1 ≤ A ∧
      IsUpperAhlforsRegularWith s A (naturalSelfSimilarMeasure S r s) := by
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ := hosc
  let μ := naturalSelfSimilarMeasure S r s
  have hμ_prob := isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall 0
  have hR₀_pos : 0 ≤ R₀ :=
    let ⟨y₀, hy₀⟩ := hU_ne
    dist_nonneg.trans (mem_closedBall.mp (hR₀ hy₀))
  have hU_vol_pos : 0 < (volume U).toReal := ENNReal.toReal_pos
    (hU_open.measure_pos volume hU_ne).ne'
    ((measure_mono hR₀).trans_lt (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)).ne
  let R := R₀ + 2
  let A_real : ℝ := max 1 (2 * R / (rmin * (volume U).toReal))
  have hA1 : 1 ≤ A_real := le_max_left 1 _
  let A : ℝ≥0 := ⟨A_real, by linarith⟩
  refine ⟨A, hA1, by exact_mod_cast (zero_lt_one.trans_le hA1), fun x ρ hρ ↦ ?_⟩
  by_cases hρ1 : 1 < ρ
  · calc μ (closedBall x ρ) ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ (A : ℝ≥0∞) * ENNReal.ofReal ρ ^ s := by
          have h1 : (1 : ℝ≥0∞) ≤ A := by exact_mod_cast hA1
          have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ρ ^ s := by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_rpow_of_pos hρ]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hρ1.le hs0.le)
          simpa using mul_le_mul' h1 h2
  · have hρ_ioc : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ, not_lt.mp hρ1⟩
    classical
    let W₀ := (stoppingWords r ρ).filter fun w ↦
      (wordMap S w '' Icc (0 : ℝ) 1 ∩ closedBall x ρ).Nonempty
    have hcov : ∀ w ∈ W₀, wordMap S w '' U ⊆ closedBall x (ρ * R) := by
      rintro w hw z ⟨y, hyU, rfl⟩
      obtain ⟨z₀, ⟨t, ht, htz₀⟩, hz₀_ball⟩ := (Finset.mem_filter.mp hw).2
      have hwρ := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
        (fun i ↦ (hsim i).lt_one) hρ_ioc (Finset.mem_filter.mp hw).1).2
      have hdist_t : dist (0 : ℝ) t ≤ 1 := by simp [Real.dist_eq, abs_of_nonneg ht.1, ht.2]
      have hdist_z : dist (wordMap S w y) z₀ ≤ wordProd r w * (R₀ + 1) := by
        rw [← htz₀, IsContractingSimilarity.dist_wordMap hsim]
        exact mul_le_mul_of_nonneg_left ((dist_triangle y 0 t).trans
          (add_le_add (mem_closedBall.mp (hR₀ hyU)) hdist_t))
          (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
      rw [mem_closedBall] at hz₀_ball ⊢
      calc dist (wordMap S w y) x ≤ dist (wordMap S w y) z₀ + dist z₀ x := dist_triangle _ _ _
        _ ≤ ρ * (R₀ + 1) + ρ :=
            add_le_add (hdist_z.trans (mul_le_mul_of_nonneg_right hwρ (by linarith))) hz₀_ball
        _ = ρ * R := by ring
    have hbd := card_stoppingWords_filter_subset_closedBall_le hsim hU_open hU_bdd hU_sub
      hU_disj hρ_ioc (Finset.filter_subset _ _) (mul_nonneg hρ.le (by linarith)) hcov
    have hcard_le : (W₀.card : ℝ) ≤ A_real := by
      have hdiv : (W₀.card : ℝ) ≤ 2 * R / (rmin * (volume U).toReal) := by
        rw [le_div_iff₀ (mul_pos hrmin0 hU_vol_pos)]
        exact le_of_mul_le_mul_right (by linarith) hρ
      exact hdiv.trans (le_max_right 1 _)
    have hμ_sum := naturalSelfSimilarMeasure_eq_sum_stoppingWords hsim hdim hρ_ioc
    have hnull_out : μ (Icc (0 : ℝ) 1)ᶜ = 0 := naturalSelfSimilarMeasure_Icc_compl hsim hmap s
    have hterm : ∀ w ∈ stoppingWords r ρ,
        (ENNReal.ofReal ((wordProd r w) ^ s) • μ.map (wordMap S w)) (closedBall x ρ) ≤
          if w ∈ W₀ then ENNReal.ofReal (ρ ^ s) else 0 := fun w hw ↦ by
      rw [smul_apply, smul_eq_mul, Measure.map_apply
        (continuous_wordMap (fun i ↦ (hsim i).continuous) w).measurable measurableSet_closedBall]
      by_cases hw0 : w ∈ W₀
      · simp only [hw0, ↓reduceIte]
        have hrp : (wordProd r w) ^ s ≤ ρ ^ s := Real.rpow_le_rpow
          (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
          (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
            hρ_ioc hw).2 hs0.le
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hrp)
          ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (mul_one _)
      · simp only [hw0, ↓reduceIte]
        have hdisj_pre : wordMap S w ⁻¹' closedBall x ρ ⊆ (Icc (0 : ℝ) 1)ᶜ :=
          fun y hy hyIcc ↦ hw0
            (Finset.mem_filter.mpr ⟨hw, ⟨wordMap S w y, ⟨y, hyIcc, rfl⟩, hy⟩⟩)
        rw [measure_mono_null hdisj_pre hnull_out, mul_zero]
    calc μ (closedBall x ρ)
        = ∑ w ∈ stoppingWords r ρ,
            (ENNReal.ofReal ((wordProd r w) ^ s) • μ.map (wordMap S w)) (closedBall x ρ) := by
          dsimp only [μ]; conv_lhs => rw [hμ_sum]; exact finset_sum_measure_apply _ _ _
      _ ≤ ∑ w ∈ stoppingWords r ρ, if w ∈ W₀ then ENNReal.ofReal (ρ ^ s) else 0 :=
          Finset.sum_le_sum hterm
      _ = (W₀.card : ℝ≥0∞) * ENNReal.ofReal (ρ ^ s) := by
          rw [← Finset.sum_filter, show (stoppingWords r ρ).filter (· ∈ W₀) = W₀ by
            ext w; simp [W₀], Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ≥0∞) * ENNReal.ofReal ρ ^ s := by
          rw [ENNReal.ofReal_rpow_of_pos hρ]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) zero_le

/-- **Frostman ball-growth bound** on $[0, 1]$ for `Dynamics.naturalSelfSimilarMeasure`. -/
theorem isFrostmanMeasure_naturalSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) {s : ℝ} (hs0 : 0 < s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) (hosc : SatisfiesOSC S) :
    ∃ A ≥ (1 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      (naturalSelfSimilarMeasure S r s).real (ball x ρ) ≤ A * ρ ^ s := by
  obtain ⟨A, hA1, hreg⟩ :=
    isUpperAhlforsRegularWith_naturalSelfSimilarMeasure hsim hmap hs0 hdim hosc
  refine ⟨A, by exact_mod_cast hA1, fun x _ ρ hρ ↦ ?_⟩
  have hne : (A : ℝ≥0∞) * ENNReal.ofReal ρ ^ s ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos hρ.1]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hne (hreg.measure_ball_le x hρ.1)
  rwa [← Measure.real_def, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.ofReal_rpow_of_pos hρ.1, ENNReal.toReal_ofReal (Real.rpow_nonneg hρ.1.le s)] at hto

/-- `MeasureTheory.IsFrostmanMeasure` bridge for `Dynamics.naturalSelfSimilarMeasure`. -/
theorem exists_isFrostmanMeasure_naturalSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) {s : ℝ} (hs0 : 0 < s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) (hosc : SatisfiesOSC S) :
    ∃ A : ℝ≥0, 1 ≤ A ∧ IsFrostmanMeasure (naturalSelfSimilarMeasure S r s) s A 1 := by
  obtain ⟨A, hA1, hreg⟩ :=
    isUpperAhlforsRegularWith_naturalSelfSimilarMeasure hsim hmap hs0 hdim hosc
  exact ⟨A, hA1, hreg.isFrostmanMeasure zero_lt_one⟩

/-- **Lower Ahlfors $s$-regularity** on the attractor $K$ (requiring no OSC). -/
theorem exists_lower_ahlfors_bound_of_naturalSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) {s : ℝ} (hs0 : 0 < s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) :
    ∃ c > (0 : ℝ),
      ∀ x ∈ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ),
        ∀ ρ ∈ Ioc (0 : ℝ) 1,
          c * ρ ^ s ≤ (naturalSelfSimilarMeasure S r s).real (ball x ρ) := by
  let μ := naturalSelfSimilarMeasure S r s
  have hμ_prob := isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  refine ⟨(rmin / 2) ^ s, Real.rpow_pos_of_pos (half_pos hrmin0) s, fun x hx ρ hρ ↦ ?_⟩
  rw [← range_simCodingMap_eq_attractor hsim] at hx
  obtain ⟨ω, rfl⟩ := hx
  have hρ2 : ρ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hρ.1, by linarith [hρ.2]⟩
  obtain ⟨w, ⟨hw_mem, hseq⟩, _⟩ :=
    existsUnique_stoppingWords_prefix (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hρ2 ω
  have hω_eq : seqAppendWord w (seqShift^[w.length] ω) = ω := by
    conv_lhs => rw [← hseq]
    simpa [length_seqRestrict] using seqAppendWord_seqRestrict_seqShift ω w.length
  have hx_eq : simCodingMap S ω = wordMap S w (simCodingMap S (seqShift^[w.length] ω)) := by
    conv_lhs => rw [← hω_eq, simCodingMap_seqAppendWord hsim]
  have hy_Icc : simCodingMap S (seqShift^[w.length] ω) ∈ Icc (0 : ℝ) 1 := by
    have hK_sub : ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ⊆
        Icc (0 : ℝ) 1 := by
      rw [IsHyperbolicIFSWith.attractor_eq]
      exact attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsim)
        isClosed_Icc (nonempty_Icc.mpr zero_le_one) hmap
    exact hK_sub (by rw [← range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩)
  have hw_bd := wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    hρ2 hw_mem
  have hpre_sub : Icc (0 : ℝ) 1 ⊆ wordMap S w ⁻¹' ball (simCodingMap S ω) ρ := by
    intro z hz
    rw [mem_preimage, mem_ball, hx_eq, IsContractingSimilarity.dist_wordMap hsim]
    have hdist1 : dist z (simCodingMap S (seqShift^[w.length] ω)) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hz.1, hy_Icc.2], by linarith [hz.2, hy_Icc.1]⟩
    calc wordProd r w * dist z (simCodingMap S (seqShift^[w.length] ω))
        ≤ (ρ / 2) * 1 := mul_le_mul hw_bd.2 hdist1 dist_nonneg (half_pos hρ.1).le
      _ < ρ := by linarith [hρ.1]
  have hμ_Icc : μ (Icc (0 : ℝ) 1) = 1 := by
    have htot := measure_add_measure_compl (s := Icc (0 : ℝ) 1) measurableSet_Icc (μ := μ)
    rw [measure_univ, naturalSelfSimilarMeasure_Icc_compl hsim hmap s, add_zero] at htot; exact htot
  have hμ_pre : μ (wordMap S w ⁻¹' ball (simCodingMap S ω) ρ) = 1 :=
    le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
      (hμ_Icc.symm.trans_le (measure_mono hpre_sub))
  have hmass_ge : ENNReal.ofReal ((wordProd r w) ^ s) ≤ μ (ball (simCodingMap S ω) ρ) := by
    dsimp only [μ]
    conv_rhs => rw [naturalSelfSimilarMeasure_eq_sum_stoppingWords hsim hdim hρ2]
    rw [finset_sum_measure_apply]
    have hsingle := Finset.single_le_sum (f := fun v ↦
        (ENNReal.ofReal ((wordProd r v) ^ s) • (naturalSelfSimilarMeasure S r s).map
          (wordMap S v)) (ball (simCodingMap S ω) ρ)) (fun _ _ ↦ zero_le) hw_mem
    rwa [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_wordMap (fun i ↦ (hsim i).continuous) w).measurable
        measurableSet_ball, hμ_pre, mul_one] at hsingle
  have hrpow_ge : (rmin / 2) ^ s * ρ ^ s ≤ (wordProd r w) ^ s := by
    rw [← Real.mul_rpow (half_pos hrmin0).le hρ.1.le,
      show rmin / 2 * ρ = rmin * (ρ / 2) by ring]
    exact Real.rpow_le_rpow (mul_pos hrmin0 (half_pos hρ.1)).le hw_bd.1.le hs0.le
  have hreal_ge := ENNReal.toReal_mono (measure_ne_top μ _) hmass_ge
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) s),
    ← Measure.real_def] at hreal_ge
  exact hrpow_ge.trans hreal_ge

/-- Under the Open Set Condition, `Dynamics.naturalSelfSimilarMeasure` has no atoms. -/
theorem nullSingletonClass_naturalSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) {s : ℝ} (hs0 : 0 < s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) (hosc : SatisfiesOSC S) :
    NullSingletonClass (naturalSelfSimilarMeasure S r s) := by
  obtain ⟨A, _, hfrost⟩ :=
    exists_isFrostmanMeasure_naturalSelfSimilarMeasure hsim hmap hs0 hdim hosc
  refine ⟨fun x ↦ le_antisymm ?_ zero_le⟩
  calc naturalSelfSimilarMeasure S r s {x}
      ≤ naturalSelfSimilarMeasure S r s (Metric.closedEBall x 0) :=
        measure_mono (singleton_subset_iff.mpr Metric.mem_closedEBall_self)
    _ ≤ (A : ℝ≥0∞) * (0 : ℝ≥0∞) ^ s := hfrost.measure_closedEBall_le x zero_le
    _ = 0 := by rw [ENNReal.zero_rpow_of_pos hs0, mul_zero]

end AhlforsRegularity

end Dynamics
