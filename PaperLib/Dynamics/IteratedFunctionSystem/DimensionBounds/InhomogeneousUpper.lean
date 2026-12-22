module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.SchiefMeasure
public import PaperLib.MeasureTheory.Geometric.PackingMeasure

/-!
# Metric Strong Open Set Condition and Inhomogeneous Dimension Upper Bounds

This module establishes the metric-space Strong Open Set Condition (`Dynamics.SatisfiesMetricSOSC`)
and general inhomogeneous contraction upper bounds on box-counting, packing, and Hausdorff
dimensions for bounded self-covering sets $K \subseteq \bigcup_{i \in \iota} w_i(K)$:
1. **Metric-Space Strong Open Set Condition**: `Dynamics.SatisfiesMetricSOSC`, equivalence with
   `Dynamics.SatisfiesSOSC` on $\mathbb{R}$, implication `Dynamics.SatisfiesOSC`, finite-word
   disjointness `Dynamics.disjoint_wordMap_image_of_prefixFree`, and
   `Dynamics.SatisfiesSSC.satisfiesMetricSOSC`.
2. **Inhomogeneous Contraction Dimension Upper Bounds**: word-level Lipschitz bounds
   `Dynamics.lipschitzWith_wordMap_wordProd` and `Dynamics.diam_wordMap_image_le`, stopping-word
   covering `Dynamics.subset_iUnion_stoppingWords_image`, sub-unit stopping-word weight bound
   `Dynamics.sum_stoppingWords_rpow_le_one`, box-scaling bound
   `Dynamics.hasBoxScaling_of_subset_iUnion_image`, and upper dimension bounds
   $\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{P}}(K) \le \overline{\dim}_{\mathrm{B}}(K) \le s$
   whenever $\sum_{i \in \iota} r_i^s \le 1$, together with specializations to Hutchinson
   attractors, `Dynamics.similarityDim`, and homogeneous attractors.

## Main declarations

- `Dynamics.SatisfiesMetricSOSC`, `Dynamics.satisfiesMetricSOSC_def`,
  `Dynamics.satisfiesMetricSOSC_iff`, `Dynamics.SatisfiesMetricSOSC.satisfiesOSC`,
  `Dynamics.satisfiesMetricSOSC_real_iff`, `Dynamics.SatisfiesMetricSOSC.mono_set`,
  `Dynamics.wordMap_image_subset_of_maps_metric`, `Dynamics.disjoint_wordMap_image_of_prefixFree`,
  `Dynamics.SatisfiesSSC.satisfiesMetricSOSC`.
- `Dynamics.lipschitzWith_wordMap_wordProd`, `Dynamics.diam_wordMap_image_le`,
  `Dynamics.subset_iUnion_stoppingWords_image`, `Dynamics.sum_stoppingWords_rpow_le_one`,
  `Dynamics.card_stoppingWords_le_of_sum_le_one`, `Dynamics.hasBoxScaling_of_subset_iUnion_image`,
  `Dynamics.upperBoxDim_le_of_subset_iUnion_image`, `Dynamics.packingDim_le_of_subset_iUnion_image`,
  `Dynamics.dimH_le_of_subset_iUnion_image`, `Dynamics.upperBoxDim_attractor_le_of_sum_rpow_le_one`,
  `Dynamics.packingDim_attractor_le_of_sum_rpow_le_one`,
  `Dynamics.dimH_attractor_le_of_sum_rpow_le_one`,
  `Dynamics.upperBoxDim_le_similarityDim_of_subset_iUnion_image`,
  `Dynamics.packingDim_le_similarityDim_of_subset_iUnion_image`,
  `Dynamics.dimH_le_similarityDim_of_subset_iUnion_image`,
  `Dynamics.upperBoxDim_attractor_le_similarityDim`,
  `Dynamics.packingDim_attractor_le_similarityDim`, `Dynamics.dimH_attractor_le_similarityDim`,
  `Dynamics.upperBoxDim_attractor_le_log_div_neg_log`.

## References

* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Metric-Space Strong Open Set Condition (`SatisfiesMetricSOSC`) -/

section MetricSOSC

variable {ι X : Type*}

/-- The **Strong Open Set Condition (SOSC)** on a pseudometric space $X$ relative to a subset
$K \subseteq X$: there exists a bounded open set $U \subseteq X$ with $U \cap K \ne \emptyset$,
$w_i(U) \subseteq U$ for all $i \in \iota$, and pairwise disjoint images $w_i(U)$. -/
def SatisfiesMetricSOSC [PseudoMetricSpace X] (w : ι → X → X) (K : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ (U ∩ K).Nonempty ∧
    (∀ i : ι, w i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (w i '' U) (w j '' U))

/-- Definitional unfolding of `Dynamics.SatisfiesMetricSOSC`. -/
lemma satisfiesMetricSOSC_def [PseudoMetricSpace X] (w : ι → X → X) (K : Set X) :
    SatisfiesMetricSOSC w K =
      (∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ (U ∩ K).Nonempty ∧
        (∀ i : ι, w i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (w i '' U) (w j '' U))) := rfl

/-- Logical characterization of `Dynamics.SatisfiesMetricSOSC`. -/
@[simp, grind =]
lemma satisfiesMetricSOSC_iff [PseudoMetricSpace X] {w : ι → X → X} {K : Set X} :
    SatisfiesMetricSOSC w K ↔
      ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ (U ∩ K).Nonempty ∧
        (∀ i : ι, w i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (w i '' U) (w j '' U)) := Iff.rfl

/-- Every IFS satisfying `Dynamics.SatisfiesMetricSOSC` also satisfies `Dynamics.SatisfiesOSC`. -/
theorem SatisfiesMetricSOSC.satisfiesOSC [PseudoMetricSpace X] {w : ι → X → X} {K : Set X}
    (h : SatisfiesMetricSOSC w K) : SatisfiesOSC w :=
  let ⟨U, h1, h2, ⟨x, hx, _⟩, h4, h5⟩ := h; ⟨U, h1, h2, ⟨x, hx⟩, h4, h5⟩

/-- On $\mathbb{R}$, `Dynamics.SatisfiesMetricSOSC` coincides with `Dynamics.SatisfiesSOSC`. -/
theorem satisfiesMetricSOSC_real_iff {S : ι → ℝ → ℝ} {K : Set ℝ} :
    SatisfiesMetricSOSC S K ↔ SatisfiesSOSC S K := Iff.rfl

/-- Monotonicity of `Dynamics.SatisfiesMetricSOSC` in the target set $K$. -/
theorem SatisfiesMetricSOSC.mono_set [PseudoMetricSpace X] {w : ι → X → X} {K K' : Set X}
    (h : SatisfiesMetricSOSC w K) (hKK' : K ⊆ K') : SatisfiesMetricSOSC w K' :=
  let ⟨U, h1, h2, h3, h4, h5⟩ := h
  ⟨U, h1, h2, h3.mono (inter_subset_inter_right U hKK'), h4, h5⟩

/-- Forward invariance of $U$ passes to all finite word maps $w_v$. -/
lemma wordMap_image_subset_of_maps_metric {w : ι → X → X} {U : Set X}
    (hsub : ∀ i : ι, w i '' U ⊆ U) (v : Word ι) : wordMap w v '' U ⊆ U := by
  induction v with
  | nil => simp
  | cons i t ih => rw [wordMap_cons, image_comp]; exact (image_mono ih).trans (hsub i)

/-- Under OSC forward invariance and pairwise disjointness, distinct prefix-free words with
injective branches yield disjoint images of $U$. -/
lemma disjoint_wordMap_image_of_prefixFree {w : ι → X → X} {U : Set X}
    (hinj : ∀ i : ι, Function.Injective (w i)) (hsub : ∀ i : ι, w i '' U ⊆ U)
    (hdisj : Pairwise fun i j ↦ Disjoint (w i '' U) (w j '' U))
    {v₁ v₂ : Word ι} (hp12 : ¬ v₁ <+: v₂) (hp21 : ¬ v₂ <+: v₁) :
    Disjoint (wordMap w v₁ '' U) (wordMap w v₂ '' U) := by
  induction v₁ generalizing v₂ with
  | nil => exact (hp12 (List.nil_prefix)).elim
  | cons a u₁ ih =>
    cases v₂ with
    | nil => exact (hp21 (List.nil_prefix)).elim
    | cons b u₂ =>
      by_cases hab : a = b
      · subst hab
        have hu12 : ¬ u₁ <+: u₂ := fun h ↦ hp12 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have hu21 : ¬ u₂ <+: u₁ := fun h ↦ hp21 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        exact Set.disjoint_left.mpr fun _ ⟨y₁, hy₁, hz₁⟩ ⟨y₂, hy₂, hz₂⟩ ↦
          Set.disjoint_left.mp (ih hu12 hu21) hy₁ (hinj a (hz₁.trans hz₂.symm) ▸ hy₂)
      · rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        exact (hdisj hab).mono
          (image_mono (wordMap_image_subset_of_maps_metric hsub u₁))
          (image_mono (wordMap_image_subset_of_maps_metric hsub u₂))

/-- **Strong Separation implies Metric SOSC**: for any finite Lipschitz contracting family on a
metric space, `Dynamics.SatisfiesSSC w K` implies `Dynamics.SatisfiesMetricSOSC w K`. -/
theorem SatisfiesSSC.satisfiesMetricSOSC [MetricSpace X] [Finite ι] {r : ι → ℝ}
    {w : ι → X → X} {K : Set X} (hr1 : ∀ i, r i < 1)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) (hssc : SatisfiesSSC w K) :
    SatisfiesMetricSOSC w K := by
  classical
  cases nonempty_fintype ι
  have hK_comp : IsCompact K := hssc.isCompact
  have hK_ne : K.Nonempty := hssc.nonempty
  have hcont : ∀ i, Continuous (w i) := fun i ↦ (hlip i).continuous
  have himg_sub : ∀ i, w i '' K ⊆ K := fun i ↦
    (subset_iUnion (fun j ↦ w j '' K) i).trans hssc.iUnion_image_eq.subset
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ S, ∀ a ∈ w p.1 '' K, ∀ b ∈ w p.2 '' K, 2 * δ ≤ dist a b := by
    by_cases hS : S.Nonempty
    · have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ d : ℝ, 0 < d ∧
          ∀ a ∈ w p.1 '' K, ∀ b ∈ w p.2 '' K, d ≤ dist a b := fun p hp ↦ by
        obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
          ((hK_comp.image (hcont p.1)).prod (hK_comp.image (hcont p.2))).exists_isMinOn
            ((hK_ne.image _).prod (hK_ne.image _)) continuous_dist.continuousOn
        exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦
          Set.disjoint_left.mp (hssc.pairwise_disjoint hp) ha₀ (h ▸ hb₀),
          fun a ha b hb ↦ hmin (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩
      choose d hd_pos hd_le using fun p : {p : ι × ι // p ∈ S} ↦
        hpair p.val (Finset.mem_filter.mp p.property).2
      let d₀ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) d
      have hd₀_pos : 0 < d₀ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hd_pos p
      exact ⟨d₀ / 3, by positivity, fun p hp a ha b hb ↦
        (by linarith : 2 * (d₀ / 3) ≤ d₀).trans <|
          (Finset.inf'_le d (Finset.mem_attach S ⟨p, hp⟩)).trans (hd_le ⟨p, hp⟩ a ha b hb)⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hS ⟨p, hp⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_δ
  let U : Set X := Metric.thickening δ K
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hU_bdd : Bornology.IsBounded U := hK_comp.isBounded.thickening
  have hK_sub_U : K ⊆ U := Metric.self_subset_thickening hδ_pos K
  have hU_inter : (U ∩ K).Nonempty := hK_ne.mono (subset_inter hK_sub_U Subset.rfl)
  refine ⟨U, hU_open, hU_bdd, hU_inter, fun i z ⟨x, hxU, hzx⟩ ↦ ?_,
    fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  · obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp hxU
    refine Metric.mem_thickening_iff.mpr ⟨w i y, himg_sub i (mem_image_of_mem _ hyK), ?_⟩
    rw [← hzx]
    calc dist (w i x) (w i y) ≤ (Real.toNNReal (r i) : ℝ) * dist x y := (hlip i).dist_le_mul x y
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right
          (Real.toNNReal_le_one.mpr (hr1 i).le) dist_nonneg
      _ < δ := by simpa using hxy
  · obtain ⟨x₁, hx₁U, rfl⟩ := hzi
    obtain ⟨x₂, hx₂U, hxz⟩ := hzj
    obtain ⟨y₁, hy₁K, hxy₁⟩ := Metric.mem_thickening_iff.mp hx₁U
    obtain ⟨y₂, hy₂K, hxy₂⟩ := Metric.mem_thickening_iff.mp hx₂U
    have h1 : dist (w i x₁) (w i y₁) < δ :=
      (hlip i).dist_le_mul x₁ y₁ |>.trans_lt <|
        (mul_le_of_le_one_left dist_nonneg (Real.toNNReal_le_one.mpr (hr1 i).le)).trans_lt hxy₁
    have h2 : dist (w j x₂) (w j y₂) < δ :=
      (hlip j).dist_le_mul x₂ y₂ |>.trans_lt <|
        (mul_le_of_le_one_left dist_nonneg (Real.toNNReal_le_one.mpr (hr1 j).le)).trans_lt hxy₂
    have hpair : 2 * δ ≤ dist (w i y₁) (w j y₂) :=
      hδ_le (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        (w i y₁) (mem_image_of_mem _ hy₁K) (w j y₂) (mem_image_of_mem _ hy₂K)
    have htri : dist (w i y₁) (w j y₂) ≤ dist (w i y₁) (w i x₁) + dist (w i x₁) (w j y₂) :=
      dist_triangle _ _ _
    have htri2 : dist (w i x₁) (w j y₂) = dist (w j x₂) (w j y₂) := by rw [hxz]
    rw [dist_comm (w i y₁) (w i x₁), htri2] at htri
    linarith

end MetricSOSC

/-! ### Inhomogeneous Contractions and General Dimension Upper Bounds -/

section InhomogeneousUpperBounds

variable {ι X : Type*}

/-- Inhomogeneous word Lipschitz bound: if each branch `w i` is `r i`-Lipschitz with `0 ≤ r i`,
then `wordMap w v` is `wordProd r v`-Lipschitz. -/
theorem lipschitzWith_wordMap_wordProd [PseudoEMetricSpace X] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) (v : Word ι) :
    LipschitzWith (Real.toNNReal (wordProd r v)) (wordMap w v) := by
  induction v with
  | nil => simpa using LipschitzWith.id
  | cons i t ih =>
    rw [wordMap_cons, wordProd_cons, Real.toNNReal_mul (hr0 i)]
    exact (hlip i).comp ih

/-- Diameter bound for inhomogeneous contracting word images of a bounded set. -/
theorem diam_wordMap_image_le [PseudoMetricSpace X] {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK : Bornology.IsBounded K) (v : Word ι) :
    Metric.diam (wordMap w v '' K) ≤ wordProd r v * Metric.diam K := by
  have h := (lipschitzWith_wordMap_wordProd hr0 hlip v).diam_image_le K hK
  rwa [Real.coe_toNNReal _ (wordProd_nonneg hr0 v)] at h

/-- Any set $K$ satisfying $K \subseteq \bigcup_{i \in \iota} w_i(K)$ is covered by stopping-word
images $w_v(K)$ ($v \in \mathcal{W}(u)$) at every scale $u \in (0, 1]$. -/
theorem subset_iUnion_stoppingWords_image [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X} {K : Set X}
    (hK_sub : K ⊆ ⋃ i : ι, w i '' K) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    K ⊆ ⋃ v ∈ stoppingWords r u, wordMap w v '' K := by
  classical
  have hstep : ∀ z : {z : X // z ∈ K}, ∃ p : ι × {z : X // z ∈ K}, z.val = w p.1 p.2.val :=
      fun z ↦ by
    obtain ⟨i, y, hyK, hyz⟩ := mem_iUnion.mp (hK_sub z.property)
    exact ⟨(i, ⟨y, hyK⟩), hyz.symm⟩
  choose nxt hnxt using hstep
  intro x hx
  let z : ℕ → {z : X // z ∈ K} := fun n ↦ (fun q ↦ (nxt q).2)^[n] ⟨x, hx⟩
  let ω : ℕ → ι := fun n ↦ (nxt (z n)).1
  have hz_step : ∀ n : ℕ, (z n).val = w (ω n) (z (n + 1)).val := fun n ↦ by
    simpa [z, ω, Function.iterate_succ_apply'] using hnxt (z n)
  have hrep : ∀ n : ℕ, x = wordMap w (seqRestrict ω n) (z n).val := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
        ← hz_step n, ih]
  obtain ⟨v, ⟨hv_mem, hv_pre⟩, _⟩ := existsUnique_stoppingWords_prefix hr0 hr1 hu ω
  refine mem_iUnion₂.mpr ⟨v, hv_mem, (z v.length).val, (z v.length).property, ?_⟩
  symm; rw [hrep v.length, hv_pre]

/-- Sub-unit stopping-word weight bound: if $\sum_{i \in \iota} r_i^s \le 1$, then
$\sum_{v \in \mathcal{W}(u)} r_v^s \le 1$ for every $u \in (0, 1]$. -/
theorem sum_stoppingWords_rpow_le_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hsum : ∑ i : ι, (r i) ^ s ≤ 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∑ v ∈ stoppingWords r u, (wordProd r v) ^ s ≤ 1 := by
  have htel := sum_stoppingPrefixes_telescoping hr0 hr1 hu fun v ↦ (wordProd r v) ^ s
  have hnonpos : ∀ v : Word ι, ∑ i : ι, (wordProd r (v ++ [i])) ^ s - (wordProd r v) ^ s ≤ 0 :=
    fun v ↦ by
      have hrw : 0 ≤ (wordProd r v) ^ s :=
        Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hr0 i).le) v) s
      simp_rw [wordProd_append, wordProd_singleton,
        Real.mul_rpow (wordProd_nonneg (fun j ↦ (hr0 j).le) v) (hr0 _).le, ← Finset.mul_sum]
      nlinarith
  have hsum_le : ∑ v ∈ stoppingPrefixes r u,
      (∑ i : ι, (wordProd r (v ++ [i])) ^ s - (wordProd r v) ^ s) ≤ 0 :=
    Finset.sum_nonpos fun v _ ↦ hnonpos v
  rw [wordProd_nil, Real.one_rpow] at htel
  linarith

/-- Stopping-word cardinality bound under $\sum_{i \in \iota} r_i^s \le 1$:
$\#\mathcal{W}(u) \le r_{\min}^{-s} u^{-s}$ for every $s \ge 0$ and $u \in (0, 1]$. -/
theorem card_stoppingWords_le_of_sum_le_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ((stoppingWords r u).card : ℝ) ≤
      (Finset.univ.inf' Finset.univ_nonempty r) ^ (-s) * u ^ (-s) := by
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  have hcard : ((stoppingWords r u).card : ℝ) * (rmin * u) ^ s ≤ 1 := calc
    ((stoppingWords r u).card : ℝ) * (rmin * u) ^ s
        = ∑ _ ∈ stoppingWords r u, (rmin * u) ^ s := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ stoppingWords r u, (wordProd r v) ^ s := Finset.sum_le_sum fun v hv ↦
        Real.rpow_le_rpow (mul_pos hrmin0 hu.1).le
          (wordProd_stoppingWords_bounds hr0 hr1 hu hv).1.le hs0
    _ ≤ 1 := sum_stoppingWords_rpow_le_one hr0 hr1 hsum hu
  calc ((stoppingWords r u).card : ℝ)
      ≤ 1 / (rmin * u) ^ s :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hrmin0 hu.1) s)).mpr hcard
    _ = (rmin * u) ^ (-s) := by rw [one_div, ← Real.rpow_neg (mul_pos hrmin0 hu.1).le]
    _ = rmin ^ (-s) * u ^ (-s) := Real.mul_rpow hrmin0.le hu.1.le

/-- **Box-scaling bound for inhomogeneous contracting IFSs**: on any pseudometric space $X$, if
$K \subseteq \bigcup_{i \in \iota} w_i(K)$ is bounded and $\sum_{i \in \iota} r_i^s \le 1$ with
$0 < r_i < 1$ and $s \ge 0$, then $K$ satisfies $(C, s)$-box scaling for some
$C \in \mathbb{R}_{\ge 0}$. -/
theorem hasBoxScaling_of_subset_iUnion_image [PseudoMetricSpace X] [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) {K : Set X} (hK_bdd : Bornology.IsBounded K)
    (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    ∃ C : ℝ≥0, Metric.HasBoxScaling C ⟨s, hs0⟩ K := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hK_emp : K = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      simpa using hK_sub hx
    subst hK_emp
    exact ⟨1, Bornology.isBounded_empty, fun ε _ _ ↦ by simp⟩
  set D : ℝ := Metric.diam K
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := K)) with hD0 | hD_pos
  · refine ⟨1, hK_bdd, fun ε hε0 hε1 ↦ ?_⟩
    have hed : Metric.ediam K ≤ ε := by
      have hed0 : Metric.ediam K ≤ 0 := Metric.ediam_le fun x hx y hy ↦ by
        rw [edist_dist, le_antisymm ((Metric.dist_le_diam_of_mem hK_bdd hx hy).trans_eq hD0.symm)
          dist_nonneg, ENNReal.ofReal_zero]
      exact hed0.trans zero_le
    calc (Metric.coveringNumber ε K : ℝ≥0∞)
        ≤ (1 : ℕ∞) := ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le hed)
      _ = (1 : ℝ≥0∞) := by simp
      _ ≤ ↑((1 : ℝ≥0) * ε⁻¹ ^ s) := by
          rw [one_mul]; exact_mod_cast Real.one_le_rpow
            (by exact_mod_cast (one_le_inv₀ hε0).mpr hε1) hs0
  · let rmin := Finset.univ.inf' Finset.univ_nonempty r
    have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
    let C : ℝ≥0 := Real.toNNReal (rmin ^ (-s) * max 1 (D ^ s))
    have hC_coe : (C : ℝ) = rmin ^ (-s) * max 1 (D ^ s) := Real.coe_toNNReal _
      (mul_nonneg (Real.rpow_nonneg hrmin0.le _) (le_max_of_le_left zero_le_one))
    refine ⟨C, hK_bdd, fun ε hε0 hε1 ↦ ?_⟩
    have hε_pos : (0 : ℝ) < ε := hε0
    let u : ℝ := min 1 ((ε : ℝ) / D)
    have hu_ioc : u ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (div_pos hε_pos hD_pos), min_le_left _ _⟩
    let F : Finset (Word ι) := (stoppingWords r u).filter fun v ↦ (wordMap w v '' K ∩ K).Nonempty
    choose z hz using fun v : F ↦ (Finset.mem_filter.mp v.property).2
    let S : Set X := Set.range z
    have hS_sub : S ⊆ K := Set.range_subset_iff.mpr fun v ↦ (hz v).2
    have hcov : Metric.IsCover ε K S := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro x hx
      have hcov_sw := subset_iUnion_stoppingWords_image hr0 hr1 hK_sub hu_ioc hx
      obtain ⟨v, hv_sw, hx_img⟩ := mem_iUnion₂.mp hcov_sw
      have hv_F : v ∈ F := Finset.mem_filter.mpr ⟨hv_sw, ⟨x, hx_img, hx⟩⟩
      refine mem_iUnion₂.mpr ⟨z ⟨v, hv_F⟩, mem_range_self _, ?_⟩
      rw [Metric.mem_closedBall]
      have hbd_img : Bornology.IsBounded (wordMap w v '' K) :=
        (lipschitzWith_wordMap_wordProd (fun i ↦ (hr0 i).le) hlip v).isBounded_image hK_bdd
      have hdiam := diam_wordMap_image_le (fun i ↦ (hr0 i).le) hlip hK_bdd v
      have hprod_le : wordProd r v ≤ u := (wordProd_stoppingWords_bounds hr0 hr1 hu_ioc hv_sw).2
      calc dist x (z ⟨v, hv_F⟩) ≤ Metric.diam (wordMap w v '' K) :=
            Metric.dist_le_diam_of_mem hbd_img hx_img (hz ⟨v, hv_F⟩).1
        _ ≤ wordProd r v * D := hdiam
        _ ≤ u * D := mul_le_mul_of_nonneg_right hprod_le hD_pos.le
        _ ≤ ((ε : ℝ) / D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
        _ = (ε : ℝ) := div_mul_cancel₀ _ hD_pos.ne'
    have hS_card : S.encard ≤ (F.card : ℕ∞) := by
      calc S.encard = (z '' Set.univ).encard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set F).encard := encard_image_le z Set.univ
        _ = ENat.card F := Set.encard_univ F
        _ = (F.card : ℕ∞) := by simp
    have hcov_real : (F.card : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ s := by
      have hF_le : (F.card : ℝ) ≤ rmin ^ (-s) * u ^ (-s) :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
          (card_stoppingWords_le_of_sum_le_one hr0 hr1 hs0 hsum hu_ioc)
      have hu_pow : u ^ (-s) ≤ max 1 (D ^ s) * (ε : ℝ)⁻¹ ^ s := by
        rcases le_total ((ε : ℝ) / D) 1 with hle | hge
        · rw [show u = (ε : ℝ) / D from min_eq_right hle,
            Real.rpow_neg (div_pos hε_pos hD_pos).le, ← Real.inv_rpow (div_pos hε_pos hD_pos).le,
            inv_div, div_eq_mul_inv, Real.mul_rpow hD_pos.le (inv_nonneg.mpr hε_pos.le)]
          exact mul_le_mul_of_nonneg_right (le_max_right 1 (D ^ s))
            (Real.rpow_nonneg (inv_nonneg.mpr hε_pos.le) s)
        · rw [show u = 1 from min_eq_left hge, Real.one_rpow]
          have h1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ ^ s := Real.one_le_rpow
            (by rw [← one_div]; exact (one_le_div hε_pos).mpr hε1) hs0
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ max 1 (D ^ s) * (ε : ℝ)⁻¹ ^ s :=
                mul_le_mul (le_max_left _ _) h1 zero_le_one (le_max_of_le_left zero_le_one)
      calc (F.card : ℝ) ≤ rmin ^ (-s) * u ^ (-s) := hF_le
        _ ≤ rmin ^ (-s) * (max 1 (D ^ s) * (ε : ℝ)⁻¹ ^ s) :=
            mul_le_mul_of_nonneg_left hu_pow (Real.rpow_nonneg hrmin0.le _)
        _ = (C : ℝ) * (ε : ℝ)⁻¹ ^ s := by rw [hC_coe, mul_assoc]
    have hcov_nat : (Metric.coveringNumber ε K : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by
      have h1 : (Metric.coveringNumber ε K : ℝ≥0∞) ≤ ENat.toENNReal S.encard :=
        ENat.toENNReal_mono (hcov.coveringNumber_le_encard hS_sub)
      exact h1.trans (by simpa using ENat.toENNReal_mono hS_card)
    refine hcov_nat.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcov_real

private lemma exists_pos_ratio_sum_rpow_le_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) :
    ∃ r' : ι → ℝ, (∀ i, 0 < r' i) ∧ (∀ i, r' i < 1) ∧ (∀ i, r i ≤ r' i) ∧
      ∑ i : ι, (r' i) ^ t ≤ 1 := by
  have ht_pos : 0 < t := hs0.trans_lt hst
  have hsum_lt : ∑ i : ι, (r i) ^ t < 1 := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · have hcard : Fintype.card ι ≤ 1 := by
        simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum
      have hcard1 : Fintype.card ι = 1 := le_antisymm hcard Fintype.card_pos
      obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀ i) hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      exact Real.rpow_lt_one (hr0 i₀) (hr1 i₀) ht_pos
    · by_cases hzero : ∀ i, r i = 0
      · simp [hzero, ht_pos.ne']
      · push Not at hzero
        obtain ⟨i₀, hi₀⟩ := hzero
        have hi₀_pos : 0 < r i₀ := lt_of_le_of_ne (hr0 i₀) hi₀.symm
        have hlt_i₀ : (r i₀) ^ t < (r i₀) ^ s :=
          Real.rpow_lt_rpow_of_exponent_gt hi₀_pos (hr1 i₀) hst
        have hle_all : ∀ i ∈ (Finset.univ : Finset ι), (r i) ^ t ≤ (r i) ^ s := fun i _ ↦ by
          rcases eq_or_lt_of_le (hr0 i) with hi0 | hi_pos
          · rw [← hi0, Real.zero_rpow ht_pos.ne', Real.zero_rpow hs_pos.ne']
          · exact (Real.rpow_le_rpow_of_exponent_ge hi_pos (hr1 i).le hst.le)
        exact (Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩).trans_le hsum
  let gap : ℝ := 1 - ∑ i : ι, (r i) ^ t
  have hgap_pos : 0 < gap := sub_pos.mpr hsum_lt
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := min (1 / 2) ((gap / N) ^ t⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hgap_pos hN_pos) _)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨fun i ↦ max (r i) δ, fun i ↦ hδ_pos.trans_le (le_max_right _ _),
    fun i ↦ max_lt (hr1 i) hδ_lt1, fun i ↦ le_max_left _ _, ?_⟩
  have hterm : ∀ i : ι, (max (r i) δ) ^ t ≤ (r i) ^ t + gap / N := fun i ↦ by
    rcases le_total (r i) δ with hle | hge
    · rw [max_eq_right hle]
      have hδ_pow : δ ^ t ≤ gap / N := by
        calc δ ^ t ≤ ((gap / N) ^ t⁻¹) ^ t :=
              Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) ht_pos.le
          _ = gap / N := Real.rpow_inv_rpow (div_pos hgap_pos hN_pos).le ht_pos.ne'
      linarith [Real.rpow_nonneg (hr0 i) t]
    · rw [max_eq_left hge]
      linarith [div_pos hgap_pos hN_pos]
  calc ∑ i : ι, (max (r i) δ) ^ t ≤ ∑ i : ι, ((r i) ^ t + gap / N) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ i : ι, (r i) ^ t + N * (gap / N) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 1 := by rw [mul_div_cancel₀ _ hN_pos.ne']; dsimp [gap]; ring

/-- **Inhomogeneous upper box-counting dimension bound**: on any pseudometric space $X$, if
$K \subseteq \bigcup_{i \in \iota} w_i(K)$ is bounded and each $w_i$ is $r_i$-Lipschitz with
$0 \le r_i < 1$ and $\sum_{i \in \iota} r_i^s \le 1$ ($s \ge 0$), then
$\overline{\dim}_{\mathrm{B}}(K) \le s$. -/
theorem upperBoxDim_le_of_subset_iUnion_image [PseudoMetricSpace X] [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) {K : Set X} (hK_bdd : Bornology.IsBounded K)
    (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    Metric.upperBoxDim K ≤ ENNReal.ofReal s := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have hK_emp : K = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using hK_sub hx
    simp [hK_emp]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hsε : s < s + (ε : ℝ) := by linarith [NNReal.coe_pos.mpr hε]
  obtain ⟨r', hr'0, hr'1, hrr', hsum'⟩ :=
    exists_pos_ratio_sum_rpow_le_one hr0 hr1 hs0 hsε hsum
  have hlip' : ∀ i, LipschitzWith (Real.toNNReal (r' i)) (w i) := fun i ↦
    (hlip i).weaken (Real.toNNReal_mono (hrr' i))
  obtain ⟨C, hbox⟩ := hasBoxScaling_of_subset_iUnion_image hr'0 hr'1 hlip'
    (by linarith [NNReal.coe_nonneg ε]) hsum' hK_bdd hK_sub
  let t₀ : ℝ≥0 := ⟨s + (ε : ℝ), add_nonneg hs0 (NNReal.coe_nonneg ε)⟩
  calc Metric.upperBoxDim K ≤ (t₀ : ℝ≥0∞) := Metric.upperBoxDim_le_of_hasBoxScaling hbox
    _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, show (t₀ : ℝ) = s + (ε : ℝ) from rfl,
            ENNReal.ofReal_add hs0 (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- **Inhomogeneous packing dimension bound**: $\dim_{\mathrm{P}}(K) \le s$ whenever
$K \subseteq \bigcup_{i \in \iota} w_i(K)$ is bounded and $\sum_{i \in \iota} r_i^s \le 1$. -/
theorem packingDim_le_of_subset_iUnion_image [PseudoMetricSpace X] [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) {K : Set X} (hK_bdd : Bornology.IsBounded K)
    (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    Metric.packingDim K ≤ ENNReal.ofReal s :=
  (Metric.packingDim_le_upperBoxDim K).trans
    (upperBoxDim_le_of_subset_iUnion_image hr0 hr1 hlip hs0 hsum hK_bdd hK_sub)

/-- **Inhomogeneous Hausdorff dimension bound**: $\dim_{\mathrm{H}}(K) \le s$ whenever
$K \subseteq \bigcup_{i \in \iota} w_i(K)$ is bounded and $\sum_{i \in \iota} r_i^s \le 1$. -/
theorem dimH_le_of_subset_iUnion_image [MetricSpace X] [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) {K : Set X} (hK_bdd : Bornology.IsBounded K)
    (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    dimH K ≤ ENNReal.ofReal s :=
  (Metric.dimH_le_upperBoxDim K).trans
    (upperBoxDim_le_of_subset_iUnion_image hr0 hr1 hlip hs0 hsum hK_bdd hK_sub)

/-- Upper box dimension bound for the Hutchinson attractor of an inhomogeneous contracting IFS. -/
theorem upperBoxDim_attractor_le_of_sum_rpow_le_one [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w)
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) :
    Metric.upperBoxDim (hw.attractor : Set X) ≤ ENNReal.ofReal s := by
  rw [hw.attractor_eq]
  exact upperBoxDim_le_of_subset_iUnion_image hr0 hr1 hlip hs0 hsum
    hw.isHyperbolicIFS.attractor.isCompact.isBounded
    (iUnion_image_attractor hw.isHyperbolicIFS).symm.subset

/-- Packing dimension bound for the Hutchinson attractor of an inhomogeneous contracting IFS. -/
theorem packingDim_attractor_le_of_sum_rpow_le_one [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w)
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) :
    Metric.packingDim (hw.attractor : Set X) ≤ ENNReal.ofReal s :=
  (Metric.packingDim_le_upperBoxDim _).trans
    (upperBoxDim_attractor_le_of_sum_rpow_le_one hw hr0 hr1 hlip hs0 hsum)

/-- Hausdorff dimension bound for the Hutchinson attractor of an inhomogeneous contracting IFS. -/
theorem dimH_attractor_le_of_sum_rpow_le_one [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w)
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s ≤ 1) :
    dimH (hw.attractor : Set X) ≤ ENNReal.ofReal s :=
  (Metric.dimH_le_upperBoxDim _).trans
    (upperBoxDim_attractor_le_of_sum_rpow_le_one hw hr0 hr1 hlip hs0 hsum)

/-- Upper box-counting dimension bound by Moran's similarity dimension `Dynamics.similarityDim r`.
-/
theorem upperBoxDim_le_similarityDim_of_subset_iUnion_image [PseudoMetricSpace X] [Fintype ι]
    [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {K : Set X}
    (hK_bdd : Bornology.IsBounded K) (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    Metric.upperBoxDim K ≤ ENNReal.ofReal (similarityDim r) :=
  upperBoxDim_le_of_subset_iUnion_image (fun i ↦ (hr0 i).le) hr1 hlip (similarityDim_nonneg r)
    (sum_rpow_similarityDim_eq_one hr0 hr1).le hK_bdd hK_sub

/-- Packing dimension bound by Moran's similarity dimension `Dynamics.similarityDim r`. -/
theorem packingDim_le_similarityDim_of_subset_iUnion_image [PseudoMetricSpace X] [Fintype ι]
    [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {K : Set X}
    (hK_bdd : Bornology.IsBounded K) (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    Metric.packingDim K ≤ ENNReal.ofReal (similarityDim r) :=
  (Metric.packingDim_le_upperBoxDim K).trans
    (upperBoxDim_le_similarityDim_of_subset_iUnion_image hr0 hr1 hlip hK_bdd hK_sub)

/-- Hausdorff dimension bound by Moran's similarity dimension `Dynamics.similarityDim r`. -/
theorem dimH_le_similarityDim_of_subset_iUnion_image [MetricSpace X] [Fintype ι]
    [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i)) {K : Set X}
    (hK_bdd : Bornology.IsBounded K) (hK_sub : K ⊆ ⋃ i : ι, w i '' K) :
    dimH K ≤ ENNReal.ofReal (similarityDim r) :=
  (Metric.dimH_le_upperBoxDim K).trans
    (upperBoxDim_le_similarityDim_of_subset_iUnion_image hr0 hr1 hlip hK_bdd hK_sub)

/-- Upper box dimension of a contracting-similarity attractor is at most `similarityDim r`. -/
private lemma upperBoxDim_attractor_le_similarityDim [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) :
    Metric.upperBoxDim ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (similarityDim r) := by
  let hw := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  rw [hw.attractor_eq]
  exact upperBoxDim_le_similarityDim_of_subset_iUnion_image (fun i ↦ (hsim i).pos)
    (fun i ↦ (hsim i).lt_one) (fun i ↦ (hsim i).lipschitzWith)
    hw.isHyperbolicIFS.attractor.isCompact.isBounded
    (iUnion_image_attractor hw.isHyperbolicIFS).symm.subset

/-- Packing dimension of a contracting-similarity attractor is at most `similarityDim r`. -/
theorem packingDim_attractor_le_similarityDim [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) :
    Metric.packingDim ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (similarityDim r) :=
  (Metric.packingDim_le_upperBoxDim _).trans (upperBoxDim_attractor_le_similarityDim hsim)

/-- Hausdorff dimension of a contracting-similarity attractor is at most `similarityDim r`. -/
theorem dimH_attractor_le_similarityDim [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (similarityDim r) :=
  (Metric.dimH_le_upperBoxDim _).trans (upperBoxDim_attractor_le_similarityDim hsim)

/-- Homogeneous hyperbolic IFS dimension bound: if each branch is $r$-Lipschitz ($0 < r < 1$),
then $\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{P}}(K) \le \overline{\dim}_{\mathrm{B}}(K) \le
\log |\iota| / (-\log r)$. -/
theorem upperBoxDim_attractor_le_log_div_neg_log [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ℝ≥0} (hr0 : 0 < r) {w : ι → X → X}
    (hw : IsHyperbolicIFSWith r w) :
    Metric.upperBoxDim (hw.attractor : Set X) ≤
      ENNReal.ofReal (Real.log (Fintype.card ι : ℝ) / (-Real.log r)) := by
  have hr_pos : (0 : ℝ) < r := hr0
  have hr_lt : (r : ℝ) < 1 := hw.lt_one
  rw [← similarityDim_const hr_pos hr_lt]
  refine upperBoxDim_attractor_le_of_sum_rpow_le_one hw (fun _ ↦ hr_pos.le) (fun _ ↦ hr_lt)
    (fun i ↦ by simpa using hw.lipschitzWith i) (similarityDim_nonneg _)
    (sum_rpow_similarityDim_eq_one (fun _ ↦ hr_pos) (fun _ ↦ hr_lt)).le

end InhomogeneousUpperBounds

end Dynamics
