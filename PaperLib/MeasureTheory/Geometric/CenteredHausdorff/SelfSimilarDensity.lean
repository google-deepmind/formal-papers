module

public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.SimilarityMeasure
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.Spherical

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Self-Similar Measures and Spherical Hausdorff Densities

This module establishes the classical Hutchinson–Morán–Llorente theory relating Hausdorff and
spherical Hausdorff measures on the attractor $E$ of a contracting-similarity iterated function
system $(f_i)_{i \in \iota}$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) to the natural
self-similar probability measure $\mu^* = \pi_* \nu_p$ (`PaperLib.Dynamics.ifsNaturalMeasure`) at
the similarity dimension `Dynamics.similarityDim`:

1. **Positivity, finiteness, and proportionality under OSC**:
   `PaperLib.MeasureTheory.hausdorffMeasure_attractor_pos_and_lt_top`
   ($0 < \mathcal{H}^s(E) < \infty$ under OSC),
   `PaperLib.MeasureTheory.restrict_attractor_eq_smul_ifsNaturalMeasure`
   ($\mathcal{H}^s\lfloor_E = \mathcal{H}^s(E) \cdot \mu^*$), and exact cylinder mass
   $\mu^*(E_w) = (\prod_m r_{w_m})^s$ (`PaperLib.Dynamics.ifsNaturalMeasure_ifsCell`, under OSC).
2. **Morán's upper bound and density formula for spherical Hausdorff measure (without OSC)**:
   `PaperLib.MeasureTheory.sphericalHausdorffMeasure_attractor_le_inv_closedBallDensity` and
   `PaperLib.MeasureTheory.sphericalHausdorffMeasure_attractor_eq_iSup_inv`:
   $\mathcal{H}_{\mathrm{sph}}^s(E) = \bigl(\sup_{x \in \mathbb{R}^n,\, d > 0}
   \theta_{\mu^*}^s(x, d)\bigr)^{-1}$.

## Main results

- `PaperLib.MeasureTheory.hausdorffMeasure_attractor_pos_and_lt_top`
- `PaperLib.MeasureTheory.restrict_attractor_eq_smul_ifsNaturalMeasure`
- `PaperLib.Dynamics.ifsNaturalMeasure_ifsCell`
- `PaperLib.MeasureTheory.sphericalHausdorffMeasure_attractor_le_inv_closedBallDensity`
- `PaperLib.MeasureTheory.sphericalHausdorffMeasure_attractor_eq_iSup_inv`

## References

- J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. **30** (1981), 713–747.
- M. Llorente and M. Morán, *Self-similar sets with optimal coverings and packings*,
  J. Math. Anal. Appl. **334** (2007), 1088–1099, `doi:10.1016/j.jmaa.2007.01.003`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  `doi:10.1017/cbo9780511623813`, ISBN 0-521-46576-1.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., Wiley, 2014,
  ISBN 978-1-119-94239-9.
* Marta Llorente, María Eugenia Mera, Manuel Morán, *On the Centred Hausdorff Measure of the
  Sierpinski Gasket*, arXiv:2301.08298 (2023) (source licensed under CC BY 4.0).
-/

open scoped ENNReal NNReal Pointwise Topology
open _root_.MeasureTheory _root_.Dynamics

namespace PaperLib

public section

open PaperLib.Dynamics PaperLib.MeasureTheory

section OSCDensityCharacterizations

private lemma seqRestrict_getElem {α : Type*} (ω : ℕ → α) (n k : ℕ) (hk : k < n) :
    (seqRestrict ω n)[k]'(by simpa [length_seqRestrict] using hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih => cases k with
    | zero => simp [seqRestrict_succ]
    | succ m => simp only [seqRestrict_succ, List.getElem_cons_succ]; exact ih _ m (by omega)

variable {ι : Type*} {n : ℕ}

private lemma dist_wordMap_eq {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (w : Word ι)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (wordMap f w x) (wordMap f w y) = wordProd r w * dist x y := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, wordProd_cons,
      (hsim i).dist_eq, ih, mul_assoc]

private lemma wordMap_lipschitzWith {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (w : Word ι) :
    LipschitzWith ⟨wordProd r w, wordProd_nonneg (fun i ↦ (hsim i).pos.le) w⟩ (wordMap f w) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ (dist_wordMap_eq hsim w a b).le

private lemma wordProd_le_one_of_le_one {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (w : Word ι) : wordProd r w ≤ 1 := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons]
    calc r a * wordProd r u ≤ 1 * 1 := mul_le_mul (hr1 a) ih (wordProd_nonneg hr0 u) zero_le_one
      _ = 1 := one_mul 1

private lemma wordProd_le_sup_pow [Fintype ι] {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hne : (Finset.univ : Finset ι).Nonempty) (w : Word ι) :
    wordProd r w ≤ (Finset.univ.sup' hne r) ^ w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ a)) ih (wordProd_nonneg hr0 u)
      ((hr0 hne.choose).trans (Finset.le_sup' r hne.choose_spec))

private lemma codingMap_mem_ifsCell_seqRestrict [Finite ι] [Nonempty ι] {rmax : ℝ≥0}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hifs : IsHyperbolicIFSWith rmax f)
    (ω : ℕ → ι) (m : ℕ) :
    (existsUnique_codingMap hifs).choose ω ∈
      ifsCell f (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))) (seqRestrict ω m) := by
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  rw [ifsCell_def]
  refine ⟨π (seqShift^[m] ω), hπ.mem_attractor _, ?_⟩
  rw [← hπ.map_seqAppendWord, seqAppendWord_seqRestrict_seqShift]

private lemma measurable_codingMap_of_sim [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    Measurable
      (existsUnique_codingMap (isHyperbolicIFSWith_of_isContractingSimilarity hsim)).choose := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  let x₀ : EuclideanSpace ℝ (Fin n) := hifs.attractor.nonempty.some
  let approx : ℕ → (ℕ → ι) → EuclideanSpace ℝ (Fin n) := fun k ω ↦ wordMap f (seqRestrict ω k) x₀
  have hmeas_approx : ∀ k : ℕ, Measurable (approx k) := fun k ↦ by
    have hcomp : approx k = (fun a : Fin k → ι ↦ wordMap f (List.ofFn a) x₀) ∘
        (fun ω (m : Fin k) ↦ ω m.val) := by
      funext ω; simp only [Function.comp_apply, approx]
      refine congr_arg (fun w ↦ wordMap f w x₀) ?_
      apply List.ext_getElem
      · simp [length_seqRestrict]
      · intro idx h1 _
        have hidx : idx < k := by simpa [length_seqRestrict] using h1
        rw [List.getElem_ofFn, seqRestrict_getElem ω k idx hidx]
    rw [hcomp]
    exact (measurable_of_countable _).comp
      (Measurable.of_eval fun m ↦ measurable_pi_apply m.val)
  let rmax : ℝ := Finset.univ.sup' hne r
  have hrmax0 : 0 ≤ rmax := (hsim hne.choose).pos.le.trans (Finset.le_sup' r hne.choose_spec)
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hsim i).lt_one
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ rmax ^ k * Metric.diam (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const
      (Metric.diam (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))))
  refine measurable_of_tendsto_metrizable' Filter.atTop hmeas_approx
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hω_eq : π ω = wordMap f (seqRestrict ω k) (π (seqShift^[k] ω)) := by
    conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift ω k]
    exact hπ.map_seqAppendWord _ _
  have hwp_le : wordProd r (seqRestrict ω k) ≤ rmax ^ k := by
    simpa [length_seqRestrict] using wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne
      (seqRestrict ω k)
  change dist (approx k ω) (π ω) < ε
  rw [hω_eq, dist_wordMap_eq hsim]
  calc wordProd r (seqRestrict ω k) * dist x₀ (π (seqShift^[k] ω))
      ≤ rmax ^ k * Metric.diam (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))) :=
        mul_le_mul hwp_le (Metric.dist_le_diam_of_mem hifs.attractor.isCompact.isBounded
          hifs.attractor.nonempty.some_mem (hπ.mem_attractor _)) dist_nonneg (pow_nonneg hrmax0 k)
    _ < ε := hK k hk

private lemma volume_image_wordMap {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (w : Word ι)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    volume (wordMap f w '' U) = ENNReal.ofReal (wordProd r w ^ n) * volume U := by
  have hrw_pos : 0 < wordProd r w := wordProd_pos (fun i ↦ (hsim i).pos) w
  obtain ⟨L, hL⟩ :=
    Metric.exists_linearIsometryEquiv_of_dist_eq_mul hrw_pos (dist_wordMap_eq hsim w)
  have himg : wordMap f w '' U =
      (fun y ↦ y + wordMap f w 0) '' ((fun y ↦ wordProd r w • y) '' (L '' U)) := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨wordProd r w • L x, ⟨L x, ⟨x, hx, rfl⟩, rfl⟩, (hL x).symm⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, hL x⟩
  have hLimg : (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' U = L.symm ⁻¹' U :=
    congr_fun (Set.image_eq_preimage_of_inverse L.left_inv L.right_inv) U
  rw [himg, Set.image_add_right, measure_preimage_add_right, Set.image_smul,
    Measure.addHaar_smul_of_nonneg volume hrw_pos.le,
    finrank_euclideanSpace_fin, hLimg,
    (L.symm.measurePreserving).measure_preimage_emb L.symm.toHomeomorph.measurableEmbedding]

private lemma disjoint_wordMap_image_of_not_prefix {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_inv : ∀ i, f i '' U ⊆ U)
    (hU_disj : Pairwise fun i j ↦ Disjoint (f i '' U) (f j '' U)) :
    ∀ {w₁ w₂ : Word ι}, ¬ (w₁ <+: w₂) → ¬ (w₂ <+: w₁) →
      Disjoint (wordMap f w₁ '' U) (wordMap f w₂ '' U)
  | [], _, h1, _ => absurd List.nil_prefix h1
  | _, [], _, h2 => absurd List.nil_prefix h2
  | i :: u₁, j :: u₂, h1, h2 => by
    by_cases hij : i = j
    · subst hij
      have hu1 : ¬ (u₁ <+: u₂) := fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have hu2 : ¬ (u₂ <+: u₁) := fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      rw [wordMap_cons, wordMap_cons, Set.image_comp, Set.image_comp, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have hab' := (Metric.bijective_of_dist_eq_mul (hsim i).pos (hsim i).dist_eq).1 hab
      exact Set.disjoint_left.mp (disjoint_wordMap_image_of_not_prefix hsim hU_inv hU_disj hu1 hu2)
        ha (hab' ▸ hb)
    · have hw_sub : ∀ (k : ι) (u : Word ι), wordMap f (k :: u) '' U ⊆ f k '' U := by
        intro k u; rw [wordMap_cons, Set.image_comp]; refine Set.image_mono ?_
        induction u with
        | nil => simp
        | cons a v ih =>
          rw [wordMap_cons, Set.image_comp]; exact (Set.image_mono ih).trans (hU_inv a)
      exact (hU_disj hij).mono (hw_sub i u₁) (hw_sub j u₂)

variable [NeZero n] [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

namespace MeasureTheory

omit [NeZero n] in
/-- Upper bound $\mathcal{H}_{\mathrm{sph}}^s(E) \le (\theta_{\mu^*}^s(x, d))^{-1}$ for every
closed ball $\overline{B}(x, d)$ on the attractor $E$ of a contracting-similarity IFS
($|\iota| \ge 2$). -/
theorem sphericalHausdorffMeasure_attractor_le_inv_closedBallDensity
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i))
    (x : EuclideanSpace ℝ (Fin n)) {d : ℝ} (hd : 0 < d) :
    sphericalHausdorffMeasure (similarityDim r)
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) ≤
      (closedBallDensity (ifsNaturalMeasure hcard hsim) (similarityDim r) x d)⁻¹ := by
  classical
  let s := similarityDim r
  have hs_pos : 0 < s := similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := hifs.attractor
  let μstar := ifsNaturalMeasure hcard hsim
  have := isProbabilityMeasure_ifsNaturalMeasure hcard hsim
  by_cases hball0 : μstar (Metric.closedBall x d) = 0
  · rw [closedBallDensity_def, hball0, ENNReal.zero_div, ENNReal.inv_zero]
    exact le_top
  have hne_ι : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  let rmax : ℝ := Finset.univ.sup' hne_ι r
  have hrmax0 : 0 ≤ rmax := (hsim hne_ι.choose).pos.le.trans (Finset.le_sup' r hne_ι.choose_spec)
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff hne_ι).mpr fun i _ ↦ (hsim i).lt_one
  rw [sphericalHausdorffMeasure_apply hs_pos.le]
  refine sphericalHausdorffOuterMeasure_le fun δ hδ ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h2d_pos : 0 < 2 * d := by positivity
  let L0 : ℝ≥0∞ := ENNReal.ofReal (2 * d) ^ s / μstar (Metric.closedBall x d)
  have hL0_ne_top : L0 ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.rpow_ne_top_of_ne_zero
      (ENNReal.ofReal_pos.mpr h2d_pos).ne' ENNReal.ofReal_ne_top) hball0).ne
  have hcont_d : Filter.Tendsto
      (fun ρ : ℝ ↦ ENNReal.ofReal (2 * ρ) ^ s / μstar (Metric.closedBall x d)) (𝓝 d) (𝓝 L0) :=
    ENNReal.Tendsto.div_const
      ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt)
      (Or.inr hball0)
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_order.mp hcont_d).2 (L0 + (ε / 2 : ℝ≥0))
      (ENNReal.lt_add_right hL0_ne_top (ENNReal.coe_pos.mpr (half_pos hε)).ne'))
  let η : ℝ := min (η₀ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) zero_lt_one
  have hlim_diam : Filter.Tendsto (fun b : ℕ ↦ rmax ^ b * Metric.diam E) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const (Metric.diam E)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_diam).2 η hη_pos)
  have hm' : rmax ^ m * Metric.diam E < η := hm m le_rfl
  let Jm : Finset (Word ι) :=
    (wordsOfLengthFinset ι m).filter fun u ↦ (ifsCell f E u ∩ Metric.closedBall x d).Nonempty
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  have hpre_sub : π ⁻¹' (Metric.closedBall x d) ⊆
      ⋃ u ∈ Jm, {ω : ℕ → ι | ∀ k (hk : k < u.length), ω k = u[k]} := by
    intro ω hω
    refine Set.mem_iUnion₂.mpr ⟨seqRestrict ω m, Finset.mem_filter.mpr
      ⟨mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω m),
        ⟨π ω, codingMap_mem_ifsCell_seqRestrict hifs ω m, hω⟩⟩, fun k hk ↦ ?_⟩
    rw [length_seqRestrict] at hk; exact (seqRestrict_getElem ω m k hk).symm
  let p : ℝ := ∑ u ∈ Jm, wordProd r u ^ s
  have hp_ge_enn : μstar (Metric.closedBall x d) ≤ ENNReal.ofReal p := by
    calc μstar (Metric.closedBall x d)
        = simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
            (π ⁻¹' Metric.closedBall x d) := by
          dsimp [μstar]; rw [ifsNaturalMeasure_def]
          exact Measure.map_apply (measurable_codingMap_of_sim hsim)
            Metric.isClosed_closedBall.measurableSet
      _ ≤ ∑ u ∈ Jm, simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
            {ω : ℕ → ι | ∀ k (hk : k < u.length), ω k = u[k]} :=
          (measure_biUnion_finset_le _ _).trans' (measure_mono hpre_sub)
      _ = ∑ u ∈ Jm, ENNReal.ofReal (wordProd r u ^ s) :=
          Finset.sum_congr rfl fun u _ ↦ ifsNaturalMeasure_bernoulli_prefix _ _ _ u
      _ = ENNReal.ofReal p := (ENNReal.ofReal_sum_of_nonneg fun u _ ↦
            Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) u) _).symm
  have hp_pos : 0 < p := by
    by_contra hp0; push Not at hp0
    rw [ENNReal.ofReal_of_nonpos hp0, nonpos_iff_eq_zero] at hp_ge_enn; exact hball0 hp_ge_enn
  have hsum_words : ∀ k : ℕ, ∑ u ∈ wordsOfLengthFinset ι k, wordProd r u ^ s = 1 := fun k ↦ by
    have hsum_apply : ∀ (T : Finset (Word ι)) (ν : Word ι → Measure (EuclideanSpace ℝ (Fin n))),
        (∑ u ∈ T, ν u) Set.univ = ∑ u ∈ T, ν u Set.univ := by
      intro T ν
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih => simp [Finset.sum_insert ha, ih]
    have h1 := congr_arg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ (ν Set.univ).toReal)
      (eq_sum_wordsOfLengthFinset_map hsim (ifsNaturalMeasure_eq_sum_map hcard hsim) k)
    rw [measure_univ, ENNReal.toReal_one, hsum_apply] at h1
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at h1
    simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg (wordProd_nonneg
      (fun i ↦ (hsim i).pos.le) _) _)] using h1.symm
  let Km : Finset (Word ι) := wordsOfLengthFinset ι m \ Jm
  let q : ℝ := ∑ u ∈ Km, wordProd r u ^ s
  have hpq : p + q = 1 := by
    dsimp [p, q, Km]
    rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _), hsum_words m]
  have hq_nonneg : 0 ≤ q := Finset.sum_nonneg fun u _ ↦
    Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) u) _
  have hq_lt_one : q < 1 := by linarith
  let Rbig : ℝ := max (d + η) (Metric.diam E + 1)
  have hRbig_pos : 0 < Rbig := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlim_Rbig : Filter.Tendsto (fun b : ℕ ↦ 2 * (rmax ^ b * Rbig)) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const Rbig).const_mul 2
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_Rbig).2 δ hδ)
  have ht0' : 2 * (rmax ^ t0 * Rbig) ≤ δ := (ht0 t0 le_rfl).le
  have hlim_q : Filter.Tendsto (fun b : ℕ ↦ q ^ b * (2 * Rbig) ^ s) Filter.atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ((2 * Rbig) ^ s)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlim_q).2 ((ε / 2 : ℝ≥0) : ℝ) (half_pos hε))
  have hN' : q ^ N * (2 * Rbig) ^ s < ((ε / 2 : ℝ≥0) : ℝ) := hN N le_rfl
  let stepWords : ℕ → Finset (Word ι) :=
    Nat.rec (wordsOfLengthFinset ι t0) fun _ prev ↦ prev.biUnion fun w ↦ Km.image fun u ↦ w ++ u
  have hstep_sum : ∀ k : ℕ, ∑ w ∈ stepWords k, wordProd r w ^ s = q ^ k := fun k ↦ by
    induction k with
    | zero => dsimp [stepWords]; rw [hsum_words t0, pow_zero]
    | succ k ih =>
      dsimp [stepWords]; rw [Finset.sum_biUnion]
      · simp_rw [Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_left h), wordProd_append,
          Real.mul_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) _)
            (wordProd_nonneg (fun i ↦ (hsim i).pos.le) _), ← Finset.mul_sum]
        change ∑ w ∈ stepWords k, wordProd r w ^ s * q = q ^ (k + 1)
        rw [← Finset.sum_mul, ih, pow_succ]
      · intro w₁ hw₁ w₂ hw₂ hne
        have hlen_eq : ∀ w ∈ stepWords k, w.length = t0 + k * m := by
          clear hw₁ hw₂ hne ih; induction k with
          | zero => intro w hw; simpa [stepWords] using mem_wordsOfLengthFinset_iff.mp hw
          | succ k ihk =>
            intro w hw; dsimp [stepWords] at hw
            rcases Finset.mem_biUnion.mp hw with ⟨w', hw', hw''⟩
            rcases Finset.mem_image.mp hw'' with ⟨u, hu, rfl⟩
            have hu_len : u.length = m := mem_wordsOfLengthFinset_iff.mp (Finset.sdiff_subset hu)
            rw [List.length_append, ihk w' hw', hu_len]; ring
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hz₁ hz₂
        rcases Finset.mem_image.mp hz₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hz₂ with ⟨u₂, _, heq⟩
        exact hne (List.append_inj_left heq.symm ((hlen_eq w₁ hw₁).trans (hlen_eq w₂ hw₂).symm))
  have hstep_rmax : ∀ (k : ℕ), ∀ w ∈ stepWords k, wordProd r w ≤ rmax ^ t0 := fun k w hw ↦ by
    induction k generalizing w with
    | zero =>
      dsimp [stepWords] at hw
      simpa [mem_wordsOfLengthFinset_iff.mp hw] using
        wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne_ι w
    | succ k ih =>
      dsimp [stepWords] at hw
      rcases Finset.mem_biUnion.mp hw with ⟨w', hw', hw''⟩
      rcases Finset.mem_image.mp hw'' with ⟨u, _, rfl⟩
      rw [wordProd_append]
      exact (mul_le_of_le_one_right (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w')
        (wordProd_le_one_of_le_one (fun i ↦ (hsim i).pos.le) (fun i ↦ (hsim i).lt_one.le) u)).trans
        (ih w' hw')
  let B_good : Finset (Word ι) := (Finset.range N).biUnion stepWords
  have hgood_cover : ∀ w ∈ B_good, ∀ u ∈ Jm,
      ifsCell f E (w ++ u) ⊆ Metric.closedBall (wordMap f w x) (wordProd r w * (d + η)) := by
    intro w _ u hu z hz
    rcases Finset.mem_filter.mp hu with ⟨hu_len, ⟨y, hy_cell, hy_ball⟩⟩
    rw [ifsCell_append, ifsCell_def] at hz; rcases hz with ⟨_, ⟨v, hvE, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_wordMap_eq hsim w]
    refine mul_le_mul_of_nonneg_left ?_ (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
    have hdiam_u : Metric.diam (ifsCell f E u) ≤ η := by
      rw [ifsCell_def]
      calc Metric.diam (wordMap f u '' E)
          ≤ wordProd r u * Metric.diam E :=
            (wordMap_lipschitzWith hsim u).diam_image_le E hifs.attractor.isCompact.isBounded
        _ ≤ rmax ^ m * Metric.diam E := mul_le_mul_of_nonneg_right
            ((wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne_ι u).trans_eq
              (by rw [mem_wordsOfLengthFinset_iff.mp hu_len])) Metric.diam_nonneg
        _ ≤ η := hm'.le
    have hvy : dist (wordMap f u v) y ≤ η :=
      (Metric.dist_le_diam_of_mem
        (isCompact_ifsCell hifs.continuous hifs.attractor.isCompact u).isBounded
        (ifsCell_def f E u ▸ Set.mem_image_of_mem _ hvE) hy_cell).trans hdiam_u
    calc dist (wordMap f u v) x ≤ dist (wordMap f u v) y + dist y x := dist_triangle _ _ _
      _ ≤ η + d := add_le_add hvy (Metric.mem_closedBall.mp hy_ball)
      _ = d + η := add_comm _ _
  have hbad_cover : ∀ w ∈ stepWords N,
      ifsCell f E w ⊆ Metric.closedBall (wordMap f w hifs.attractor.nonempty.some)
        (wordProd r w * Rbig) := by
    intro w _ z hz; rw [ifsCell_def] at hz; rcases hz with ⟨v, hvE, rfl⟩
    rw [Metric.mem_closedBall, dist_wordMap_eq hsim w]
    refine mul_le_mul_of_nonneg_left ?_ (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
    exact (Metric.dist_le_diam_of_mem hifs.attractor.isCompact.isBounded hvE
      hifs.attractor.nonempty.some_mem)
        |>.trans (by dsimp [Rbig]; linarith [le_max_right (d + η) (Metric.diam E + 1)])
  let allBalls : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (B_good.image fun w ↦ (wordMap f w x, wordProd r w * (d + η))) ∪
      ((stepWords N).image fun w ↦ (wordMap f w hifs.attractor.nonempty.some, wordProd r w * Rbig))
  let enc := Finset.equivFin allBalls
  let c : ℕ → Option (EuclideanSpace ℝ (Fin n) × ℝ) := fun idx ↦
    if h : idx < allBalls.card then some (enc.symm ⟨idx, h⟩).val else none
  have hc : Metric.IsClosedBallCover δ E c := by
    rw [Metric.isClosedBallCover_iff]
    refine ⟨fun idx z ρ hn ↦ ?_, fun y hyE ↦ ?_⟩
    · dsimp [c] at hn; split_ifs at hn with hidx
      simp only [Option.some.injEq] at hn
      have hρ_eq : ρ = (enc.symm ⟨idx, hidx⟩).val.2 := congr_arg Prod.snd hn.symm
      rw [hρ_eq]
      rcases Finset.mem_union.mp (enc.symm ⟨idx, hidx⟩).property with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨w, hwB, heq⟩
        rw [show (enc.symm ⟨idx, hidx⟩).val.2 = wordProd r w * (d + η)
          from congr_arg Prod.snd heq.symm]
        rcases Finset.mem_biUnion.mp hwB with ⟨k, _, hwk⟩
        refine ⟨mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w) (by positivity), ?_⟩
        have h1' := hstep_rmax k w hwk; have h2' : d + η ≤ Rbig := le_max_left _ _
        calc 2 * (wordProd r w * (d + η)) ≤ 2 * (rmax ^ t0 * Rbig) := by
              nlinarith [wordProd_pos (fun i ↦ (hsim i).pos) w]
          _ ≤ δ := ht0'
      · rcases Finset.mem_image.mp h2 with ⟨w, hwN, heq⟩
        rw [show (enc.symm ⟨idx, hidx⟩).val.2 = wordProd r w * Rbig
          from congr_arg Prod.snd heq.symm]
        refine ⟨mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w) hRbig_pos, ?_⟩
        have h1' := hstep_rmax N w hwN
        calc 2 * (wordProd r w * Rbig) ≤ 2 * (rmax ^ t0 * Rbig) := by
              nlinarith [wordProd_pos (fun i ↦ (hsim i).pos) w]
          _ ≤ δ := ht0'
    · change y ∈ (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))) at hyE
      rw [← hπ.range_eq] at hyE; rcases hyE with ⟨ω, rfl⟩
      let blk (k : ℕ) : Word ι := List.ofFn fun j : Fin m ↦ ω (t0 + k * m + j.val)
      have hblk_len : ∀ k : ℕ, (blk k).length = m := fun _ ↦ List.length_ofFn
      have hcat_eq :
          ∀ k : ℕ, seqRestrict ω (t0 + k * m) ++ blk k = seqRestrict ω (t0 + (k + 1) * m) :=
        fun k ↦ by
          apply List.ext_getElem
          · simp [length_seqRestrict, hblk_len]; ring
          · intro idx h1 _
            have hidx_lt : idx < t0 + (k + 1) * m := by
              simp only [List.length_append, length_seqRestrict, hblk_len] at h1
              linarith
            rw [seqRestrict_getElem ω (t0 + (k + 1) * m) idx hidx_lt]
            by_cases hlt1 : idx < t0 + k * m
            · rw [List.getElem_append_left (by simpa [length_seqRestrict] using hlt1),
                seqRestrict_getElem ω (t0 + k * m) idx hlt1]
            · push Not at hlt1
              rw [List.getElem_append_right (by simpa [length_seqRestrict] using hlt1)]
              simp [blk, length_seqRestrict, Nat.add_sub_cancel' hlt1]
      have hpref_step : ∀ k : ℕ, (∀ j < k, blk j ∈ Km) →
          seqRestrict ω (t0 + k * m) ∈ stepWords k := by
        intro k hnotJ; induction k with
        | zero =>
          dsimp [stepWords]; rw [Nat.zero_mul, Nat.add_zero]
          exact mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω t0)
        | succ k ih =>
          dsimp [stepWords]
          refine Finset.mem_biUnion.mpr ⟨seqRestrict ω (t0 + k * m),
            ih fun j hj ↦ hnotJ j (Nat.lt_succ_of_lt hj),
            Finset.mem_image.mpr ⟨blk k, hnotJ k (Nat.lt_succ_self k), hcat_eq k⟩⟩
      by_cases hexJ : ∃ k < N, blk k ∈ Jm
      · let k := Nat.find hexJ; have hk_spec := Nat.find_spec hexJ
        have hw_step : seqRestrict ω (t0 + k * m) ∈ stepWords k :=
          hpref_step k fun j hj ↦ by
            by_contra hKm
            have hj_Jm : blk j ∈ Jm := by
              by_contra hnot; exact hKm (Finset.mem_sdiff.mpr
                ⟨mem_wordsOfLengthFinset_iff.mpr (hblk_len j), hnot⟩)
            exact Nat.find_min hexJ hj ⟨hj.trans hk_spec.1, hj_Jm⟩
        have hw_B : seqRestrict ω (t0 + k * m) ∈ B_good :=
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_spec.1, hw_step⟩
        have hmem_cell : π ω ∈ ifsCell f E (seqRestrict ω (t0 + k * m) ++ blk k) :=
          (hcat_eq k) ▸ codingMap_mem_ifsCell_seqRestrict hifs ω (t0 + (k + 1) * m)
        have hball_mem := hgood_cover _ hw_B _ hk_spec.2 hmem_cell
        let pair := (wordMap f (seqRestrict ω (t0 + k * m)) x,
          wordProd r (seqRestrict ω (t0 + k * m)) * (d + η))
        have hpair : pair ∈ allBalls :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hw_B, rfl⟩)
        refine Set.mem_iUnion.mpr ⟨(enc ⟨pair, hpair⟩).val, ?_⟩
        simp only [c, (enc ⟨pair, hpair⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
          Option.elim_some]
        exact hball_mem
      · push Not at hexJ
        have hwN : seqRestrict ω (t0 + N * m) ∈ stepWords N :=
          hpref_step N fun j hj ↦ Finset.mem_sdiff.mpr
            ⟨mem_wordsOfLengthFinset_iff.mpr (hblk_len j), hexJ j hj⟩
        have hball_mem := hbad_cover _ hwN (codingMap_mem_ifsCell_seqRestrict hifs ω (t0 + N * m))
        let pair := (wordMap f (seqRestrict ω (t0 + N * m)) hifs.attractor.nonempty.some,
          wordProd r (seqRestrict ω (t0 + N * m)) * Rbig)
        have hpair : pair ∈ allBalls :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hwN, rfl⟩)
        refine Set.mem_iUnion.mpr ⟨(enc ⟨pair, hpair⟩).val, ?_⟩
        simp only [c, (enc ⟨pair, hpair⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
          Option.elim_some]
        exact hball_mem
  refine (sphericalHausdorffPreMeasureAux_le_of_cover hc).trans ?_
  have hsum_c : (∑' idx, Option.elim (c idx) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) =
      ∑ y ∈ allBalls, ENNReal.ofReal (2 * y.2) ^ s := by
    rw [tsum_eq_sum (s := Finset.range allBalls.card)
      (fun idx hn ↦ by simp [c, Finset.mem_range.not.mp hn])]
    refine Finset.sum_bij (fun idx hidx ↦ (enc.symm ⟨idx, Finset.mem_range.mp hidx⟩).val)
      (fun idx hidx ↦ (enc.symm ⟨idx, Finset.mem_range.mp hidx⟩).property)
      (fun i₁ h₁ i₂ h₂ heq ↦ by
        have h := congr_arg enc (Subtype.ext heq); simpa [Fin.mk.injEq] using h)
      (fun y hy ↦ ⟨(enc ⟨y, hy⟩).val, Finset.mem_range.mpr (enc ⟨y, hy⟩).isLt, by simp⟩)
      (fun idx hidx ↦ by simp [c, Finset.mem_range.mp hidx])
  rw [hsum_c]
  have hsum_union : ∀ (A B : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
      (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞),
      (∑ y ∈ A ∪ B, g y) ≤ (∑ y ∈ A, g y) + ∑ y ∈ B, g y := fun A B g ↦ by
    calc ∑ y ∈ A ∪ B, g y
        ≤ ∑ y ∈ A ∪ B, ((if y ∈ A then g y else 0) + (if y ∈ B then g y else 0)) :=
          Finset.sum_le_sum fun y hy ↦ by
            rcases Finset.mem_union.mp hy with hA | hB
            · simp [hA]
            · simp [hB]
      _ = (∑ y ∈ A ∪ B, if y ∈ A then g y else 0) + (∑ y ∈ A ∪ B, if y ∈ B then g y else 0) :=
          Finset.sum_add_distrib
      _ = (∑ y ∈ A, g y) + ∑ y ∈ B, g y := by
          rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
            Finset.union_inter_cancel_right]
  have hsum_img : ∀ (W : Finset (Word ι)) (φ : Word ι → EuclideanSpace ℝ (Fin n) × ℝ)
      (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞),
      (∑ y ∈ W.image φ, g y) ≤ ∑ w ∈ W, g (φ w) := fun W φ g ↦ by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert w W hw ih =>
      rw [Finset.image_insert, Finset.sum_insert hw]
      by_cases hmem : φ w ∈ W.image φ
      · rw [Finset.insert_eq_of_mem hmem]; exact ih.trans le_add_self
      · rw [Finset.sum_insert hmem]; exact add_le_add le_rfl ih
  calc ∑ y ∈ allBalls, ENNReal.ofReal (2 * y.2) ^ s
      ≤ (∑ w ∈ B_good, ENNReal.ofReal (2 * (wordProd r w * (d + η))) ^ s) +
          ∑ w ∈ stepWords N, ENNReal.ofReal (2 * (wordProd r w * Rbig)) ^ s :=
        (hsum_union _ _ _).trans (add_le_add (hsum_img _ _ _) (hsum_img _ _ _))
    _ ≤ ENNReal.ofReal ((∑ k ∈ Finset.range N, q ^ k) * (2 * (d + η)) ^ s) +
          ∑ w ∈ stepWords N, ENNReal.ofReal (2 * (wordProd r w * Rbig)) ^ s := by
        have hscale : ∀ (W : Finset (Word ι)) (R : ℝ), 0 < R →
            (∑ w ∈ W, ENNReal.ofReal (2 * (wordProd r w * R)) ^ s) =
              ENNReal.ofReal ((∑ w ∈ W, wordProd r w ^ s) * (2 * R) ^ s) := fun W R hR ↦ by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg
            (Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) _) (by positivity)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [show 2 * (wordProd r w * R) = wordProd r w * (2 * R) by ring,
            ENNReal.ofReal_rpow_of_pos
              (mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w) (by positivity)),
            Real.mul_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) (by positivity)]
        have hbi_le : ∀ (S : Finset ℕ) (g : Word ι → ℝ≥0∞),
            (∑ w ∈ S.biUnion stepWords, g w) ≤ ∑ k ∈ S, ∑ w ∈ stepWords k, g w := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp
          | @insert k S hk ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hk]
            calc ∑ w ∈ stepWords k ∪ S.biUnion stepWords, g w
                ≤ ∑ w ∈ stepWords k ∪ S.biUnion stepWords,
                    ((if w ∈ stepWords k then g w else 0) +
                      (if w ∈ S.biUnion stepWords then g w else 0)) :=
                  Finset.sum_le_sum fun w hw ↦ by
                    rcases Finset.mem_union.mp hw with hA | hB
                    · simp [hA]
                    · simp [hB]
              _ = (∑ w ∈ stepWords k ∪ S.biUnion stepWords, if w ∈ stepWords k then g w else 0) +
                    (∑ w ∈ stepWords k ∪ S.biUnion stepWords,
                      if w ∈ S.biUnion stepWords then g w else 0) :=
                  Finset.sum_add_distrib
              _ = (∑ w ∈ stepWords k, g w) + ∑ w ∈ S.biUnion stepWords, g w := by
                  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
                    Finset.union_inter_cancel_right]
              _ ≤ (∑ w ∈ stepWords k, g w) + ∑ j ∈ S, ∑ w ∈ stepWords j, g w :=
                  add_le_add le_rfl ih
        refine add_le_add ?_ le_rfl
        refine (hbi_le _ _).trans ?_
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          fun k _ ↦ mul_nonneg (pow_nonneg hq_nonneg k) (by positivity)]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hscale _ _ (by positivity), hstep_sum k]
    _ = ENNReal.ofReal ((∑ k ∈ Finset.range N, q ^ k) * (2 * (d + η)) ^ s +
          q ^ N * (2 * Rbig) ^ s) := by
        have hscaleN : (∑ w ∈ stepWords N, ENNReal.ofReal (2 * (wordProd r w * Rbig)) ^ s) =
            ENNReal.ofReal ((∑ w ∈ stepWords N, wordProd r w ^ s) * (2 * Rbig) ^ s) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg
            (Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) _) (by positivity)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [show 2 * (wordProd r w * Rbig) = wordProd r w * (2 * Rbig) by ring,
            ENNReal.ofReal_rpow_of_pos
              (mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w) (by positivity)),
            Real.mul_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) (by positivity)]
        rw [hscaleN, hstep_sum N, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * (d + η)) ^ s / p + ((ε / 2 : ℝ≥0) : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ hN'.le)
        have hgeom : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / p := by
          rw [geom_sum_eq (ne_of_lt hq_lt_one), ← neg_div_neg_eq, neg_sub, neg_sub,
            show 1 - q = p by linarith]
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_nonneg N)) hp_pos.le
        calc (∑ k ∈ Finset.range N, q ^ k) * (2 * (d + η)) ^ s
            ≤ (1 / p) * (2 * (d + η)) ^ s := mul_le_mul_of_nonneg_right hgeom (by positivity)
          _ = (2 * (d + η)) ^ s / p := by ring
    _ ≤ (closedBallDensity μstar s x d)⁻¹ + ε := by
        rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg (ε / 2)),
          ENNReal.ofReal_coe_nnreal (p := ε / 2),
          show (ε : ℝ≥0∞) = (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) by
            norm_cast; exact (add_halves ε).symm,
          ← add_assoc]
        refine add_le_add_left ?_ _
        have hd_near : dist (d + η) d < η₀ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hη₀_pos)
        have hed : ENNReal.ofReal (2 * (d + η)) ^ s / μstar (Metric.closedBall x d) ≤
            L0 + (ε / 2 : ℝ≥0) :=
          (show ENNReal.ofReal (2 * (d + η)) ^ s / μstar (Metric.closedBall x d) <
            L0 + (ε / 2 : ℝ≥0) from hη₀ hd_near).le
        rw [closedBallDensity_def,
          ENNReal.inv_div (Or.inr (measure_ne_top μstar _)) (Or.inr hball0)]
        calc ENNReal.ofReal ((2 * (d + η)) ^ s / p)
            ≤ ENNReal.ofReal ((2 * (d + η)) ^ s) / ENNReal.ofReal p :=
              ENNReal.ofReal_div_le hp_pos.le
          _ = ENNReal.ofReal (2 * (d + η)) ^ s / ENNReal.ofReal p := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
          _ ≤ ENNReal.ofReal (2 * (d + η)) ^ s / μstar (Metric.closedBall x d) :=
              ENNReal.div_le_div_left hp_ge_enn _
          _ ≤ ENNReal.ofReal (2 * d) ^ s / μstar (Metric.closedBall x d) + (ε / 2 : ℝ≥0) := hed

/-- Under the Open Set Condition, the $s$-dimensional Hausdorff measure of the attractor of a
contracting-similarity IFS on `EuclideanSpace ℝ (Fin n)` ($s = \dim_{\mathrm{sim}}$) is strictly
positive and finite. -/
theorem hausdorffMeasure_attractor_pos_and_lt_top
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (hosc : SatisfiesOSC f) :
    0 < μH[similarityDim r]
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) ∧
    μH[similarityDim r]
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) < ⊤ := by
  classical
  let s := similarityDim r
  have hs_pos : 0 < s := similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := hifs.attractor
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_inv, hU_disj⟩ := satisfiesOSC_iff.mp hosc
    have hattr_eq : (hifs.isHyperbolicIFS.attractor : Set (EuclideanSpace ℝ (Fin n))) = E :=
      congr_arg SetLike.coe (IsHyperbolicIFSWith.attractor_eq_attractor
        hifs.isHyperbolicIFS.choose_spec hifs)
    have hE_sub_cl : E ⊆ closure U := by
      rw [← hattr_eq]
      exact attractor_subset_of_mapsTo hifs.isHyperbolicIFS isClosed_closure hU_ne.closure
        fun i x hx ↦ closure_mono (hU_inv i)
          (image_closure_subset_closure_image (hsim i).continuous ⟨x, hx, rfl⟩)
    obtain ⟨x₀, hx₀U⟩ := hU_ne
    obtain ⟨ε₀, hε₀_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let e₀ : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun k : Fin n ↦ if k = ⟨0, hn_pos⟩ then ε₀ / 2 else 0)
    have he₀_norm : ‖e₀‖ = ε₀ / 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖e₀.ofLp i‖ ^ 2 = (ε₀ / 2) ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
        · simp [e₀, Real.norm_of_nonneg (half_pos hε₀_pos).le]
        · intro b _ hb
          have hb0 : b ≠ 0 := fun h0 ↦ hb (Fin.ext (Fin.val_eq_of_eq h0))
          simp [e₀, hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Real.sqrt_sq (half_pos hε₀_pos).le]
    have hx₁U : x₀ + e₀ ∈ U := hball_U (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he₀_norm]; linarith)
    have hdiamU_pos : 0 < Metric.diam U := by
      have hd : dist (x₀ + e₀) x₀ ≤ Metric.diam U := Metric.dist_le_diam_of_mem hU_bdd hx₁U hx₀U
      rw [dist_eq_norm, add_sub_cancel_left, he₀_norm] at hd; linarith
    have hvolU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀U⟩
    have hvolU_lt_top : volume U < ⊤ := hU_bdd.measure_lt_top
    have hne_ι : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let rmin : ℝ := Finset.univ.inf' hne_ι r
    have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hne_ι).mpr fun i _ ↦ (hsim i).pos
    let rmax : ℝ := Finset.univ.sup' hne_ι r
    have hrmax_nonneg : 0 ≤ rmax :=
      (hsim hne_ι.choose).pos.le.trans (Finset.le_sup' r hne_ι.choose_spec)
    have hrmax_lt_one : rmax < 1 := (Finset.sup'_lt_iff hne_ι).mpr fun i _ ↦ (hsim i).lt_one
    let V1 : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    have hV1_lt_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    let N0 : ℕ := Nat.ceil (((2 * Metric.diam U) / rmin) ^ n * (V1 / (volume U).toReal)) + 1
    let C1 : ℝ≥0∞ := (N0 : ℝ≥0∞) * ENNReal.ofReal ((1 / Metric.diam U) ^ s)
    have hC1_ne_top : C1 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top N0) ENNReal.ofReal_ne_top
    let μstar := ifsNaturalMeasure hcard hsim
    have := isProbabilityMeasure_ifsNaturalMeasure hcard hsim
    let π := (existsUnique_codingMap hifs).choose
    have hμstar_ball : ∀ (x : EuclideanSpace ℝ (Fin n)) {ρ : ℝ},
        0 < ρ → ρ < Metric.diam U →
        μstar (Metric.closedBall x ρ) ≤ C1 * ENNReal.ofReal (2 * ρ) ^ s := by
      intro x ρ hρ_pos hρ_lt
      let γ : ℝ := ρ / Metric.diam U
      have hγ_pos : 0 < γ := div_pos hρ_pos hdiamU_pos
      let cut : Set (Word ι) :=
        {w : Word ι | w ≠ [] ∧ γ ≤ wordProd r w.dropLast ∧ wordProd r w < γ}
      have hcut_incomp : ∀ {w₁ w₂ : Word ι}, w₁ ∈ cut → w₂ ∈ cut → w₁ ≠ w₂ →
          ¬ (w₁ <+: w₂) ∧ ¬ (w₂ <+: w₁) := by
        have hnot_pre : ∀ {a b : Word ι}, a ∈ cut → b ∈ cut → a ≠ b → ¬ (a <+: b) := by
          intro a b ha hb hab ⟨u, hu⟩
          have hu_ne : u ≠ [] := fun h_nil ↦ hab (by simpa [h_nil] using hu)
          have hprod_le : wordProd r b.dropLast ≤ wordProd r a := by
            rw [← hu, List.dropLast_append_of_ne_nil hu_ne, wordProd_append]
            exact mul_le_of_le_one_right (wordProd_nonneg (fun i ↦ (hsim i).pos.le) a)
              (wordProd_le_one_of_le_one (fun i ↦ (hsim i).pos.le) (fun i ↦ (hsim i).lt_one.le) _)
          linarith [ha.2.2, hb.2.1]
        exact fun {w₁ w₂} hw₁ hw₂ hne ↦ ⟨hnot_pre hw₁ hw₂ hne, hnot_pre hw₂ hw₁ hne.symm⟩
      have hex_cut : ∀ ω : ℕ → ι, ∃ w ∈ cut, ∀ k (hk : k < w.length), ω k = w[k] := by
        intro ω
        obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax_nonneg hrmax_lt_one)).2 γ hγ_pos)
        have hex_m : ∃ m : ℕ, wordProd r (seqRestrict ω m) < γ := ⟨m₀, lt_of_le_of_lt
          ((wordProd_le_sup_pow (fun i ↦ (hsim i).pos.le) hne_ι _).trans_eq
            (by rw [length_seqRestrict])) (hm₀ m₀ le_rfl)⟩
        let m : ℕ := Nat.find hex_m
        have hm_lt : wordProd r (seqRestrict ω m) < γ := Nat.find_spec hex_m
        have hm_ne : m ≠ 0 := fun hm0 ↦ by
          rw [hm0, seqRestrict_zero, wordProd_nil] at hm_lt
          linarith [(div_lt_one hdiamU_pos).mpr hρ_lt]
        have hm_ge : γ ≤ wordProd r (seqRestrict ω (m - 1)) := by
          by_contra hlt; push Not at hlt
          exact Nat.find_min hex_m (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) zero_lt_one) hlt
        have hdrop : (seqRestrict ω m).dropLast = seqRestrict ω (m - 1) := by
          apply List.ext_getElem
          · simp [length_seqRestrict]
          · intro k hk₁ hk₂
            have hk_m : k < m := lt_of_lt_of_le (by simpa [length_seqRestrict] using hk₂)
              (Nat.sub_le m 1)
            rw [List.getElem_dropLast, seqRestrict_getElem ω m k hk_m,
              seqRestrict_getElem ω (m - 1) k (by simpa [length_seqRestrict] using hk₂)]
        have hne_nil : seqRestrict ω m ≠ [] := fun hnil ↦ by
          have hlen := congr_arg List.length hnil
          rw [length_seqRestrict, List.length_nil] at hlen
          exact hm_ne hlen
        refine ⟨seqRestrict ω m, ⟨hne_nil, hdrop ▸ hm_ge, hm_lt⟩, fun k hk ↦ ?_⟩
        rw [length_seqRestrict] at hk; exact (seqRestrict_getElem ω m k hk).symm
      let hit : Set (Word ι) :=
        {w ∈ cut | (ifsCell f E w ∩ Metric.closedBall x ρ).Nonempty}
      have hhit_sub_ball : ∀ w ∈ hit, wordMap f w '' U ⊆ Metric.closedBall x (2 * ρ) := by
        intro w hw z hzU
        rcases hw.2 with ⟨y, hy_cell, hy_ball⟩
        have hy_cl : y ∈ closure (wordMap f w '' U) := by
          rw [ifsCell_def] at hy_cell; rcases hy_cell with ⟨u, huE, rfl⟩
          exact image_closure_subset_closure_image (continuous_wordMap hifs.continuous w)
            (Set.mem_image_of_mem _ (hE_sub_cl huE))
        have hdiam_w : Metric.diam (wordMap f w '' U) ≤ ρ := by
          calc Metric.diam (wordMap f w '' U)
              ≤ wordProd r w * Metric.diam U :=
                (wordMap_lipschitzWith hsim w).diam_image_le U hU_bdd
            _ ≤ γ * Metric.diam U := mul_le_mul_of_nonneg_right hw.1.2.2.le Metric.diam_nonneg
            _ = ρ := div_mul_cancel₀ ρ hdiamU_pos.ne'
        have hzy : dist z y ≤ ρ := by
          have hdiam_cl : Metric.diam (closure (wordMap f w '' U)) ≤ ρ :=
            (Metric.diam_closure (wordMap f w '' U)).symm ▸ hdiam_w
          exact (Metric.dist_le_diam_of_mem
            (Metric.isBounded_closure_iff.mpr
              ((wordMap_lipschitzWith hsim w).isBounded_image hU_bdd))
            (subset_closure hzU) hy_cl).trans hdiam_cl
        rw [Metric.mem_closedBall] at hy_ball ⊢
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ ≤ ρ + ρ := add_le_add hzy hy_ball
          _ = 2 * ρ := by ring
      have hrw_ge : ∀ w ∈ cut, γ * rmin ≤ wordProd r w := fun w hw ↦ by
        have hw_eq : w = w.dropLast ++ [w.getLast hw.1] := (List.dropLast_append_getLast hw.1).symm
        conv_rhs => rw [hw_eq, wordProd_append, wordProd_singleton]
        exact mul_le_mul hw.2.1 (Finset.inf'_le r (Finset.mem_univ _)) hrmin_pos.le
          (wordProd_nonneg (fun i ↦ (hsim i).pos.le) _)
      have hvol_ball2 : volume (Metric.closedBall x (2 * ρ)) =
          ENNReal.ofReal ((2 * ρ) ^ n) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        have hshift : Metric.closedBall x (2 * ρ) =
            (fun y ↦ y + x) '' ((fun y ↦ (2 * ρ) • y) ''
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          ext z; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
          constructor
          · intro hz
            refine ⟨z - x, ⟨(2 * ρ)⁻¹ • (z - x), ?_, ?_⟩, sub_add_cancel z x⟩
            · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (by positivity)).le,
                inv_mul_le_iff₀ (by positivity), mul_one]; rwa [dist_eq_norm] at hz
            · rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) hy
        rw [hshift, Set.image_add_right, measure_preimage_add_right, Set.image_smul,
          Measure.addHaar_smul_of_nonneg volume (by positivity), finrank_euclideanSpace_fin]
      have hdenom_pos : 0 < ENNReal.ofReal ((γ * rmin) ^ n) * volume U :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos hγ_pos hrmin_pos) n)).ne'
          hvolU_pos.ne'
      have hdenom_ne_top : ENNReal.ofReal ((γ * rmin) ^ n) * volume U ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolU_lt_top.ne
      have hvol_unit : volume (Metric.closedBall x (2 * ρ)) /
          (ENNReal.ofReal ((γ * rmin) ^ n) * volume U) ≤ (N0 : ℝ≥0∞) := by
        rw [hvol_ball2]
        have hnum_ne_top : ENNReal.ofReal ((2 * ρ) ^ n) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV1_lt_top.ne
        rw [← ENNReal.ofReal_toReal hnum_ne_top, ← ENNReal.ofReal_toReal hdenom_ne_top,
          ← ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hdenom_pos.ne' hdenom_ne_top)]
        refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_natCast N0).le
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        have hρ_eq : 2 * ρ = (2 * Metric.diam U) * γ := by dsimp [γ]; field_simp [hdiamU_pos.ne']
        have hratio : ((2 * ρ) ^ n * V1) / ((γ * rmin) ^ n * (volume U).toReal) =
            ((2 * Metric.diam U) / rmin) ^ n * (V1 / (volume U).toReal) := by
          rw [hρ_eq, div_pow, mul_pow, mul_pow]
          have hγn : γ ^ n ≠ 0 := (pow_pos hγ_pos n).ne'
          have hrmin_n : rmin ^ n ≠ 0 := (pow_pos hrmin_pos n).ne'
          have hvolU_ne : (volume U).toReal ≠ 0 :=
            (ENNReal.toReal_pos hvolU_pos.ne' hvolU_lt_top.ne).ne'
          field_simp [hγn, hrmin_n, hvolU_ne]
          ring
        rw [hratio]
        dsimp [N0]
        push_cast
        linarith [Nat.le_ceil (((2 * Metric.diam U) / rmin) ^ n * (V1 / (volume U).toReal))]
      have hopen_w : ∀ w : Word ι, IsOpen (wordMap f w '' U) := fun w ↦ by
        let e := Equiv.ofBijective (wordMap f w)
          (Metric.bijective_of_dist_eq_mul
            (wordProd_pos (fun i ↦ (hsim i).pos) w) (dist_wordMap_eq hsim w))
        have hsymm_cont : Continuous e.symm :=
          (LipschitzWith.of_dist_le' (K := (wordProd r w)⁻¹) fun u v ↦ by
            have huv : dist u v = wordProd r w * dist (e.symm u) (e.symm v) := by
              calc dist u v = dist (wordMap f w (e.symm u)) (wordMap f w (e.symm v)) := by
                    rw [show wordMap f w (e.symm u) = u from e.apply_symm_apply u,
                      show wordMap f w (e.symm v) = v from e.apply_symm_apply v]
                _ = wordProd r w * dist (e.symm u) (e.symm v) := dist_wordMap_eq hsim w _ _
            rw [huv, inv_mul_cancel_left₀ (wordProd_pos (fun i ↦ (hsim i).pos) w).ne']).continuous
        rw [show wordMap f w '' U = e.symm ⁻¹' U from by
          ext z
          exact ⟨by
              rintro ⟨u, hu, rfl⟩
              change e.symm (e u) ∈ U
              rwa [e.symm_apply_apply],
            fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩]
        exact hU_open.preimage hsymm_cont
      have hcard_le_of_sub : ∀ F : Finset (Word ι), (F : Set (Word ι)) ⊆ hit →
          (F.card : ℝ≥0∞) ≤ N0 := fun F hF_sub ↦ by
        have hdisjF : (F : Set (Word ι)).PairwiseDisjoint fun w ↦ wordMap f w '' U :=
          fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_wordMap_image_of_not_prefix hsim hU_inv hU_disj
            (hcut_incomp (hF_sub hw₁).1 (hF_sub hw₂).1 hne).1
            (hcut_incomp (hF_sub hw₁).1 (hF_sub hw₂).1 hne).2
        have hsum_le : (F.card : ℝ≥0∞) * (ENNReal.ofReal ((γ * rmin) ^ n) * volume U) ≤
            volume (Metric.closedBall x (2 * ρ)) := by
          calc (F.card : ℝ≥0∞) * (ENNReal.ofReal ((γ * rmin) ^ n) * volume U)
              = ∑ _w ∈ F, (ENNReal.ofReal ((γ * rmin) ^ n) * volume U) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ w ∈ F, volume (wordMap f w '' U) := Finset.sum_le_sum fun w hw ↦ by
                  rw [volume_image_wordMap hsim w U]
                  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
                    (pow_le_pow_left₀ (by positivity) (hrw_ge w (hF_sub hw).1) n)) _
            _ = volume (⋃ w ∈ F, wordMap f w '' U) :=
                  (measure_biUnion_finset hdisjF fun w _ ↦ (hopen_w w).measurableSet).symm
            _ ≤ volume (Metric.closedBall x (2 * ρ)) :=
                  measure_mono (Set.iUnion₂_subset fun w hw ↦ hhit_sub_ball w (hF_sub hw))
        calc (F.card : ℝ≥0∞)
            ≤ volume (Metric.closedBall x (2 * ρ)) /
                (ENNReal.ofReal ((γ * rmin) ^ n) * volume U) :=
              (ENNReal.le_div_iff_mul_le (Or.inl hdenom_pos.ne') (Or.inl hdenom_ne_top)).mpr hsum_le
          _ ≤ (N0 : ℝ≥0∞) := hvol_unit
      have hhit_fin : hit.Finite := by
        by_contra hinf
        obtain ⟨F, hF_sub, hF_card⟩ := (show hit.Infinite from hinf).exists_subset_card_eq (N0 + 1)
        have hle := hcard_le_of_sub F hF_sub; rw [hF_card, Nat.cast_le] at hle; omega
      let F := hhit_fin.toFinset
      have hF_card : (F.card : ℝ≥0∞) ≤ N0 :=
        hcard_le_of_sub F fun w hw ↦ hhit_fin.mem_toFinset.mp hw
      have hpre_sub : π ⁻¹' (Metric.closedBall x ρ) ⊆
          ⋃ w ∈ F, {ω : ℕ → ι | ∀ k (hk : k < w.length), ω k = w[k]} := by
        intro ω hω; obtain ⟨w, hw_cut, hw_pre⟩ := hex_cut ω
        have hw_eq : w = seqRestrict ω w.length := List.ext_getElem
          (by simp [length_seqRestrict])
          (fun k hk1 _ ↦ by
            rw [seqRestrict_getElem ω w.length k hk1]
            exact (hw_pre k hk1).symm)
        have hmem_cell : π ω ∈ ifsCell f E w :=
          hw_eq ▸ codingMap_mem_ifsCell_seqRestrict hifs ω w.length
        refine Set.mem_iUnion₂.mpr
          ⟨w, hhit_fin.mem_toFinset.mpr ⟨hw_cut, ⟨π ω, hmem_cell, hω⟩⟩, hw_pre⟩
      calc μstar (Metric.closedBall x ρ)
          = simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
              (π ⁻¹' Metric.closedBall x ρ) := by
            dsimp [μstar]; rw [ifsNaturalMeasure_def]
            exact Measure.map_apply (measurable_codingMap_of_sim hsim)
              Metric.isClosed_closedBall.measurableSet
        _ ≤ ∑ w ∈ F, simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
              {ω : ℕ → ι | ∀ k (hk : k < w.length), ω k = w[k]} :=
            measure_biUnion_finset_le _ _ |>.trans' (measure_mono hpre_sub)
        _ = ∑ w ∈ F, ENNReal.ofReal (wordProd r w ^ s) :=
            Finset.sum_congr rfl fun w _ ↦ ifsNaturalMeasure_bernoulli_prefix _ _ _ w
        _ ≤ ∑ _w ∈ F, ENNReal.ofReal (γ ^ s) := Finset.sum_le_sum fun w hw ↦
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
              (hhit_fin.mem_toFinset.mp hw).1.2.2.le hs_pos.le)
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (γ ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N0 : ℝ≥0∞) * ENNReal.ofReal (γ ^ s) := mul_le_mul_left hF_card _
        _ = C1 * ENNReal.ofReal ρ ^ s := by
            dsimp [C1, γ]; rw [mul_assoc]; congr 1
            calc ENNReal.ofReal ((ρ / Metric.diam U) ^ s)
                = ENNReal.ofReal ((1 / Metric.diam U) ^ s * ρ ^ s) := by
                  congr 1
                  rw [← Real.mul_rpow (by positivity) (by positivity)]
                  congr 1
                  ring
              _ = ENNReal.ofReal ((1 / Metric.diam U) ^ s) * ENNReal.ofReal (ρ ^ s) :=
                  ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) s)
              _ = ENNReal.ofReal ((1 / Metric.diam U) ^ s) * ENNReal.ofReal ρ ^ s := by
                  congr 1
                  exact (ENNReal.ofReal_rpow_of_pos (by positivity)).symm
        _ ≤ C1 * ENNReal.ofReal (2 * ρ) ^ s :=
            mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith))
              hs_pos.le) C1
    let δ₀ : ℝ := Metric.diam U / 2
    have hδ₀_pos : 0 < δ₀ := half_pos hdiamU_pos
    have hδ₀s_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ₀ ^ s :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ₀_pos) ENNReal.ofReal_ne_top
    let K_const : ℝ≥0∞ := max (C1 * ENNReal.ofReal 2 ^ s) (ENNReal.ofReal δ₀ ^ s)⁻¹
    have hK_ne_top : K_const ≠ ⊤ := max_ne_top
      (ENNReal.mul_ne_top hC1_ne_top
        (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
          ENNReal.ofReal_ne_top))
      (ENNReal.inv_ne_top.mpr hδ₀s_pos.ne')
    have hK_pos : K_const ≠ 0 := (lt_of_lt_of_le (ENNReal.inv_pos.mpr
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hδ₀_pos).ne' ENNReal.ofReal_ne_top))
      (le_max_right _ _)).ne'
    have h1_le : (1 : ℝ≥0∞) ≤ K_const * μH[s] E := by
      have hμE1 : μstar E = 1 := ifsNaturalMeasure_attractor hcard hsim
      rw [_root_.MeasureTheory.Measure.hausdorffMeasure_apply]
      refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
        ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : E ⊆ ⋃ k, t k)
          (_ : ∀ k, Metric.ediam (t k) ≤ δ),
          ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s)
        (ENNReal.ofReal δ₀) (ENNReal.ofReal_pos.mpr hδ₀_pos)) _)
      rw [ENNReal.mul_iInf_of_ne hK_pos hK_ne_top]
      refine le_iInf fun t ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hK_pos hK_ne_top]
      refine le_iInf fun hcov ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hK_pos hK_ne_top]
      refine le_iInf fun _hdiam_le ↦ ?_
      by_cases hsum_top : (∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) = ⊤
      · rw [hsum_top, ENNReal.mul_top hK_pos]; exact le_top
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hterm_lt_top : ∀ k : ℕ, (t k).Nonempty → Metric.ediam (t k) < ⊤ := fun k hne_tk ↦ by
        have hk_ne_top : Metric.ediam (t k) ^ s ≠ ⊤ := by
          have hk_le := le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, Metric.ediam (t m) ^ s) k
          rw [ciSup_pos hne_tk] at hk_le
          exact ne_top_of_le_ne_top hsum_top hk_le
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos hs_pos] at hk_ne_top; exact hk_ne_top rfl
      let η0 : ℝ≥0 := ⟨(ε : ℝ) / (K_const.toReal + 1), by positivity⟩
      obtain ⟨η', hη'_pos, hη'_sum⟩ :=
        ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr (by
          intro h0; have : (η0 : ℝ) = 0 := congr_arg NNReal.toReal h0
          change (ε : ℝ) / (K_const.toReal + 1) = 0 at this
          linarith [show 0 < (ε : ℝ) / (K_const.toReal + 1) by positivity])) ℕ
      have hk_bound : ∀ k : ℕ,
          μstar (E ∩ t k) ≤ K_const * ((⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + η' k) := by
        intro k
        rcases (E ∩ t k).eq_empty_or_nonempty with hemp | ⟨xk, _, hxkt⟩
        · simp [hemp]
        · have hne_tk : (t k).Nonempty := ⟨xk, hxkt⟩
          rw [ciSup_pos hne_tk]
          rcases lt_or_ge (Metric.ediam (t k)) (ENNReal.ofReal δ₀) with hlt | hge
          · have hdiam_lt : Metric.diam (t k) < δ₀ := by
              rw [Metric.diam, ← ENNReal.ofReal_lt_ofReal_iff hδ₀_pos,
                ENNReal.ofReal_toReal (hterm_lt_top k hne_tk).ne]; exact hlt
            let Lk : ℝ≥0∞ := ENNReal.ofReal 2 ^ s * Metric.ediam (t k) ^ s
            have hLk_ne_top : Lk ≠ ⊤ := ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
                ENNReal.ofReal_ne_top)
              (ENNReal.rpow_ne_top_of_nonneg hs_pos.le (hterm_lt_top k hne_tk).ne)
            have hcont : Filter.Tendsto
                (fun ρ : ℝ ↦ ENNReal.ofReal 2 ^ s * ENNReal.ofReal ρ ^ s)
                (𝓝 (Metric.diam (t k))) (𝓝 Lk) := by
              have hlim : Filter.Tendsto
                  (fun ρ : ℝ ↦ ENNReal.ofReal 2 ^ s * ENNReal.ofReal ρ ^ s)
                  (𝓝 (Metric.diam (t k)))
                  (𝓝 (ENNReal.ofReal 2 ^ s * ENNReal.ofReal (Metric.diam (t k)) ^ s)) :=
                (ENNReal.continuousAt_const_mul (Or.inl (ENNReal.rpow_ne_top_of_ne_zero
                  (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top))).comp
                  (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousAt
              rwa [Metric.diam, ENNReal.ofReal_toReal (hterm_lt_top k hne_tk).ne] at hlim
            obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
              ((tendsto_order.mp hcont).2 (Lk + η' k)
                (ENNReal.lt_add_right hLk_ne_top (ENNReal.coe_pos.mpr (hη'_pos k)).ne'))
            let ρk : ℝ := Metric.diam (t k) + min (δ₁ / 2) (δ₀ / 2)
            have hρk_pos : 0 < ρk := by
              have : 0 ≤ Metric.diam (t k) := Metric.diam_nonneg
              have : 0 < min (δ₁ / 2) (δ₀ / 2) := lt_min (half_pos hδ₁_pos) (half_pos hδ₀_pos)
              linarith
            have hρk_lt : ρk < Metric.diam U := by
              have : min (δ₁ / 2) (δ₀ / 2) ≤ δ₀ / 2 := min_le_right _ _
              dsimp [ρk, δ₀] at *; linarith
            have hsub_ball : E ∩ t k ⊆ Metric.closedBall xk ρk := by
              rintro y ⟨_, hyt⟩; rw [Metric.mem_closedBall]
              calc dist y xk ≤ Metric.diam (t k) :=
                    Metric.dist_le_diam_of_mem
                      (Metric.isBounded_iff_ediam_ne_top.mpr (hterm_lt_top k hne_tk).ne)
                      hyt hxkt
                _ ≤ ρk := by dsimp [ρk]; linarith [lt_min (half_pos hδ₁_pos) (half_pos hδ₀_pos)]
            have hpow_le : ENNReal.ofReal (2 * ρk) ^ s ≤
                ENNReal.ofReal 2 ^ s * Metric.ediam (t k) ^ s + η' k := by
              have hd_near : dist ρk (Metric.diam (t k)) < δ₁ := by
                rw [Real.dist_eq, show ρk - Metric.diam (t k) = min (δ₁ / 2) (δ₀ / 2) by
                  dsimp [ρk]; ring, abs_of_pos (lt_min (half_pos hδ₁_pos) (half_pos hδ₀_pos))]
                exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
              exact (hδ₁ hd_near).le
            have hC1_le : C1 ≤ C1 * ENNReal.ofReal 2 ^ s :=
              le_mul_of_one_le_right' (ENNReal.one_le_rpow
                (ENNReal.one_le_ofReal.mpr one_le_two) hs_pos)
            calc μstar (E ∩ t k) ≤ μstar (Metric.closedBall xk ρk) := measure_mono hsub_ball
              _ ≤ C1 * ENNReal.ofReal (2 * ρk) ^ s := hμstar_ball xk hρk_pos hρk_lt
              _ ≤ C1 * (ENNReal.ofReal 2 ^ s * Metric.ediam (t k) ^ s + η' k) :=
                  mul_le_mul_right hpow_le C1
              _ = C1 * (ENNReal.ofReal 2 ^ s * Metric.ediam (t k) ^ s) + C1 * η' k :=
                  mul_add _ _ _
              _ = C1 * ENNReal.ofReal 2 ^ s * Metric.ediam (t k) ^ s + C1 * η' k := by
                  rw [← mul_assoc]
              _ ≤ K_const * Metric.ediam (t k) ^ s + K_const * η' k :=
                  add_le_add (mul_le_mul_left (le_max_left _ _) _)
                    (mul_le_mul_left (hC1_le.trans (le_max_left _ _)) _)
              _ = K_const * (Metric.ediam (t k) ^ s + η' k) := (mul_add _ _ _).symm
          · have h1 : (1 : ℝ≥0∞) ≤ K_const * Metric.ediam (t k) ^ s := by
              calc (1 : ℝ≥0∞) = (ENNReal.ofReal δ₀ ^ s)⁻¹ * ENNReal.ofReal δ₀ ^ s :=
                    (ENNReal.inv_mul_cancel hδ₀s_pos.ne'
                      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hδ₀_pos).ne'
                        ENNReal.ofReal_ne_top)).symm
                _ ≤ K_const * Metric.ediam (t k) ^ s :=
                    mul_le_mul' (le_max_right _ _) (ENNReal.rpow_le_rpow hge hs_pos.le)
            calc μstar (E ∩ t k) ≤ μstar Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
              _ ≤ K_const * Metric.ediam (t k) ^ s := h1
              _ ≤ K_const * (Metric.ediam (t k) ^ s + η' k) := mul_le_mul_right le_self_add K_const
      calc (1 : ℝ≥0∞) = μstar E := hμE1.symm
        _ ≤ μstar (⋃ k, E ∩ t k) := measure_mono fun x hxE ↦ by
            obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxE); exact Set.mem_iUnion.mpr ⟨k, hxE, hxk⟩
        _ ≤ ∑' k, μstar (E ∩ t k) := measure_iUnion_le _
        _ ≤ ∑' k, K_const * ((⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + η' k) :=
            tsum_le_tsum hk_bound
        _ = K_const * ∑' k, ((⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + η' k) :=
            ENNReal.tsum_mul_left
        _ = K_const * ((∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) +
              ∑' k, (η' k : ℝ≥0∞)) := by rw [tsum_add]
        _ ≤ K_const * ((∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + η0) := by gcongr
        _ = K_const * (∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + K_const * η0 :=
            mul_add _ _ _
        _ ≤ K_const * (∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + ε := by
            refine add_le_add le_rfl ?_
            conv_rhs => rw [← ENNReal.ofReal_coe_nnreal (p := ε)]
            rw [← ENNReal.ofReal_toReal hK_ne_top, ← ENNReal.ofReal_coe_nnreal (p := η0),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            refine ENNReal.ofReal_le_ofReal ?_
            change K_const.toReal * ((ε : ℝ) / (K_const.toReal + 1)) ≤ (ε : ℝ)
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [NNReal.coe_nonneg ε]
    by_contra hzero; rw [not_lt, nonpos_iff_eq_zero] at hzero
    rw [hzero, mul_zero, nonpos_iff_eq_zero] at h1_le; exact one_ne_zero h1_le
  · exact (hausdorffMeasure_le_sphericalHausdorffMeasure hs_pos.le E).trans_lt
      ((sphericalHausdorffMeasure_attractor_le_inv_closedBallDensity hcard hsim
        hifs.attractor.nonempty.some (d := Metric.diam E + 1)
        (by linarith [Metric.diam_nonneg (s := E)])).trans_lt
        (ENNReal.inv_lt_top.mpr (by
          rw [closedBallDensity_def]
          refine ENNReal.div_pos ?_ (ENNReal.rpow_ne_top_of_ne_zero
            (ENNReal.ofReal_pos.mpr (by linarith [Metric.diam_nonneg (s := E)])).ne'
            ENNReal.ofReal_ne_top)
          refine (lt_of_lt_of_le (zero_lt_one (α := ℝ≥0∞)) ?_).ne'
          calc (1 : ℝ≥0∞) = ifsNaturalMeasure hcard hsim E :=
                (ifsNaturalMeasure_attractor hcard hsim).symm
            _ ≤ ifsNaturalMeasure hcard hsim
                  (Metric.closedBall hifs.attractor.nonempty.some (Metric.diam E + 1)) :=
              measure_mono fun y hy ↦ Metric.mem_closedBall.mpr
                ((Metric.dist_le_diam_of_mem hifs.attractor.isCompact.isBounded hy
                  hifs.attractor.nonempty.some_mem).trans (by linarith)))))

omit [NeZero n] in
/-- Proportionality of restricted similarity-scaling measures on the attractor $E$ of a
contracting-similarity IFS ($|\iota| \ge 2$): $\alpha\lfloor_E = \alpha(E)\,\mu^*$. -/
theorem restrict_attractor_eq_smul_ifsNaturalMeasure
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i))
    {α : Measure (EuclideanSpace ℝ (Fin n))}
    (hα_pos : 0 < α ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin n))))
    (hα_lt : α ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hα_sim : ∀ (i : ι) (A : Set (EuclideanSpace ℝ (Fin n))),
      A ⊆ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) →
      α (f i '' A) = ENNReal.ofReal (r i ^ similarityDim r) * α A) :
    (α.restrict ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin n)))) =
      α ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) • ifsNaturalMeasure hcard hsim := by
  classical
  let s := similarityDim r
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := hifs.attractor
  have hsum_one : ∑ i : ι, ENNReal.ofReal (r i ^ s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hsim i).pos.le _,
      sum_rpow_similarityDim hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one),
        ENNReal.ofReal_one]
  have hattr_eq : (hifs.isHyperbolicIFS.attractor : Set (EuclideanSpace ℝ (Fin n))) = E :=
    congr_arg SetLike.coe (IsHyperbolicIFSWith.attractor_eq_attractor
      hifs.isHyperbolicIFS.choose_spec hifs)
  have hE_union : E = ⋃ i : ι, f i '' E := by
    rw [← hattr_eq]; exact (iUnion_image_attractor hifs.isHyperbolicIFS).symm
  have hsum_α : ∑ i : ι, α (f i '' E) = α E := by
    have hsim_E : ∀ i : ι, α (f i '' E) = ENNReal.ofReal (r i ^ s) * α E :=
      fun i ↦ hα_sim i E Set.Subset.rfl
    simp_rw [hsim_E, ← Finset.sum_mul]
    change (∑ i : ι, ENNReal.ofReal (r i ^ s)) * α E = α E
    rw [hsum_one, one_mul]
  have hinter_zero : ∀ {i j : ι}, i ≠ j → α (f i '' E ∩ f j '' E) = 0 := by
    intro i j hij
    have hE_split : E = (f i '' E ∪ f j '' E) ∪ ⋃ k ∈ (Finset.univ.erase i).erase j, f k '' E := by
      ext x
      conv_lhs => rw [hE_union]
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hki : k = i; · exact Or.inl (Or.inl (hki ▸ hk))
        by_cases hkj : k = j; · exact Or.inl (Or.inr (hkj ▸ hk))
        exact Or.inr ⟨k, ⟨hkj, hki, Finset.mem_univ k⟩, hk⟩
      · rintro ((hi | hj) | ⟨k, _, hk⟩); exacts [⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩]
    have hle : α E + α (f i '' E ∩ f j '' E) ≤ α E + 0 := by
      calc α E + α (f i '' E ∩ f j '' E)
          ≤ (α (f i '' E ∪ f j '' E) + ∑ k ∈ (Finset.univ.erase i).erase j, α (f k '' E)) +
              α (f i '' E ∩ f j '' E) := by
            gcongr; conv_lhs => rw [hE_split]
            exact (measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le _ _) _)
        _ = (α (f i '' E ∪ f j '' E) + α (f i '' E ∩ f j '' E)) +
              ∑ k ∈ (Finset.univ.erase i).erase j, α (f k '' E) := by ac_rfl
        _ ≤ (α (f i '' E) + α (f j '' E)) +
              ∑ k ∈ (Finset.univ.erase i).erase j, α (f k '' E) :=
            add_le_add_left (measure_union_add_inter _ (hifs.attractor.isCompact.image
              (hsim j).continuous).isClosed.measurableSet).le _
        _ = ∑ k : ι, α (f k '' E) := by
            rw [add_assoc,
              Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ α (f k '' E))
                (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
              Finset.add_sum_erase Finset.univ (fun k ↦ α (f k '' E)) (Finset.mem_univ i)]
        _ = α E + 0 := by rw [hsum_α, add_zero]
    exact le_antisymm ((ENNReal.add_le_add_iff_left hα_lt.ne).mp hle) zero_le
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := (α E)⁻¹ • α.restrict E
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hα_pos.ne' hα_lt.ne⟩
  have hfix : μ₀ = ∑ i : ι, ENNReal.ofReal (r i ^ s) • μ₀.map (f i) := by
    refine Measure.ext fun B hB ↦ ?_
    have hsum_B : α (B ∩ E) = ∑ i : ι, α (B ∩ (f i '' E)) := by
      have hBE : B ∩ E = ⋃ i ∈ (Finset.univ : Finset ι), B ∩ (f i '' E) := by
        conv_lhs => rw [hE_union, Set.inter_iUnion]
        simp only [Finset.mem_univ, Set.iUnion_true]
      rw [hBE]
      exact measure_biUnion_finset₀
        (fun _ _ _ _ hij ↦ by
          change α ((B ∩ (f _ '' E)) ∩ (B ∩ (f _ '' E))) = 0
          rw [Set.inter_inter_inter_comm]
          exact measure_mono_null Set.inter_subset_right (hinter_zero hij))
        (fun i _ ↦ (hB.inter (hifs.attractor.isCompact.image
          (hsim i).continuous).isClosed.measurableSet).nullMeasurableSet)
    have hmap_i : ∀ i : ι, α (B ∩ (f i '' E)) =
        ENNReal.ofReal (r i ^ s) * α ((f i) ⁻¹' B ∩ E) := fun i ↦ by
      have himg : f i '' ((f i) ⁻¹' B ∩ E) = B ∩ (f i '' E) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨by rintro ⟨x, ⟨hxB, hxE⟩, rfl⟩; exact ⟨hxB, x, hxE, rfl⟩,
          by rintro ⟨hyB, x, hxE, rfl⟩; exact ⟨x, ⟨hyB, hxE⟩, rfl⟩⟩
      rw [← himg, hα_sim i _ Set.inter_subset_right]
    have hsum_apply : ∀ (T : Finset ι) (ν : ι → Measure (EuclideanSpace ℝ (Fin n))),
        (∑ i ∈ T, ν i) B = ∑ i ∈ T, ν i B := by
      intro T ν
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply]
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      Measure.map_apply (hsim _).continuous.measurable hB,
      Measure.restrict_apply ((hsim _).continuous.measurable hB), hsum_B, hmap_i]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ac_rfl
  rw [← eq_ifsNaturalMeasure_of_eq_sum_map hcard hsim hfix]
  dsimp [μ₀]; rw [smul_smul, ENNReal.mul_inv_cancel hα_pos.ne' hα_lt.ne, one_smul]

end MeasureTheory

namespace Dynamics

/-- Cylinder measure identity $\mu^*(f_w(E)) = r_w^s$ under the Open Set Condition. -/
theorem ifsNaturalMeasure_ifsCell (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (hosc : SatisfiesOSC f) (w : Word ι) :
    ifsNaturalMeasure hcard hsim
      (ifsCell f ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) w) =
      ENNReal.ofReal (wordProd r w ^ similarityDim r) := by
  let s := similarityDim r
  have hs_pos : 0 < s := similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := hifs.attractor
  obtain ⟨hH_pos, hH_lt⟩ := MeasureTheory.hausdorffMeasure_attractor_pos_and_lt_top hcard hsim hosc
  have hprop := MeasureTheory.restrict_attractor_eq_smul_ifsNaturalMeasure hcard hsim hH_pos hH_lt
    fun i A _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_pos (hsim i).pos]
      exact TauCeti.hausdorffMeasure_image_of_edist_eq (Real.toNNReal_pos.mpr (hsim i).pos).ne'
        (fun u v ↦ by
          rw [edist_dist, edist_dist, (hsim i).dist_eq, ENNReal.ofReal_mul (hsim i).pos.le]; rfl)
        hs_pos.le A
  have hattr_eq : (hifs.isHyperbolicIFS.attractor : Set (EuclideanSpace ℝ (Fin n))) = E :=
    congr_arg SetLike.coe (IsHyperbolicIFSWith.attractor_eq_attractor
      hifs.isHyperbolicIFS.choose_spec hifs)
  have hcell_sub : ifsCell f E w ⊆ E := by
    rw [← hattr_eq]
    exact ifsCell_subset_of_mapsTo
      (fun i ↦ image_attractor_subset hifs.isHyperbolicIFS i) w
  have hcell_meas : MeasurableSet (ifsCell f E w) :=
    (isCompact_ifsCell hifs.continuous hifs.attractor.isCompact w).isClosed.measurableSet
  have h1 : μH[s] (ifsCell f E w) = μH[s] E * ifsNaturalMeasure hcard hsim (ifsCell f E w) := by
    have h := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m (ifsCell f E w)) hprop
    rw [Measure.restrict_apply hcell_meas, Set.inter_eq_left.mpr hcell_sub, smul_apply,
      smul_eq_mul] at h
    exact h
  have h2 : μH[s] (ifsCell f E w) = ENNReal.ofReal (wordProd r w ^ s) * μH[s] E := by
    have hrw := wordProd_pos (fun i ↦ (hsim i).pos) w
    rw [ifsCell_def, ← ENNReal.ofReal_rpow_of_pos hrw]
    exact TauCeti.hausdorffMeasure_image_of_edist_eq (Real.toNNReal_pos.mpr hrw).ne'
      (fun u v ↦ by
        rw [edist_dist, edist_dist, dist_wordMap_eq hsim w, ENNReal.ofReal_mul hrw.le]; rfl)
      hs_pos.le E
  rw [h2, mul_comm (μH[s] E)] at h1
  exact (ENNReal.mul_left_inj hH_pos.ne' hH_lt.ne).mp h1.symm

end Dynamics

namespace MeasureTheory

omit [NeZero n] in
/-- Llorente--Morán (2007) spherical Hausdorff measure density characterization on the attractor
$E$ of a contracting-similarity IFS ($|\iota| \ge 2$):
$\mathcal{H}_{\mathrm{sph}}^s(E) =
\bigl(\sup_{x \in \mathbb{R}^n,\, d > 0} \theta_{\mu^*}^s(x, d)\bigr)^{-1}$. -/
theorem sphericalHausdorffMeasure_attractor_eq_iSup_inv
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    sphericalHausdorffMeasure (similarityDim r)
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) =
      (⨆ (x : EuclideanSpace ℝ (Fin n)) (d > (0 : ℝ)),
        closedBallDensity (ifsNaturalMeasure hcard hsim) (similarityDim r) x d)⁻¹ := by
  let s := similarityDim r
  have hs_pos : 0 < s := similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := hifs.attractor
  let μstar := ifsNaturalMeasure hcard hsim
  have := isProbabilityMeasure_ifsNaturalMeasure hcard hsim
  let Msph : ℝ≥0∞ := ⨆ (x : EuclideanSpace ℝ (Fin n)) (d > (0 : ℝ)), closedBallDensity μstar s x d
  change sphericalHausdorffMeasure s E = Msph⁻¹
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_mul_le]
    dsimp [Msph]
    rw [ENNReal.mul_iSup]
    refine iSup_le fun (x : EuclideanSpace ℝ (Fin n)) ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun (d : ℝ) ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun (hd : 0 < d) ↦ ?_
    rw [← ENNReal.le_inv_iff_mul_le]
    exact sphericalHausdorffMeasure_attractor_le_inv_closedBallDensity hcard hsim x hd
  · by_cases hMsph_top : Msph = ⊤
    · rw [hMsph_top, ENNReal.inv_top]
      exact zero_le
    have hMsph_pos : Msph ≠ 0 := by
      let R0 : ℝ := Metric.diam E + 1
      have hR0_pos : 0 < R0 := by linarith [Metric.diam_nonneg (s := E)]
      have hsub_ball : E ⊆ Metric.closedBall hifs.attractor.nonempty.some R0 := fun y hy ↦
        Metric.mem_closedBall.mpr
          ((Metric.dist_le_diam_of_mem hifs.attractor.isCompact.isBounded hy
            hifs.attractor.nonempty.some_mem).trans (by dsimp [R0]; linarith))
      have hpos_big : 0 < μstar (Metric.closedBall hifs.attractor.nonempty.some R0) := by
        calc (0 : ℝ≥0∞) < 1 := zero_lt_one
          _ = μstar E := (ifsNaturalMeasure_attractor hcard hsim).symm
          _ ≤ μstar (Metric.closedBall hifs.attractor.nonempty.some R0) := measure_mono hsub_ball
      have hdens_pos : 0 < closedBallDensity μstar s hifs.attractor.nonempty.some R0 := by
        rw [closedBallDensity_def]
        exact ENNReal.div_pos hpos_big.ne' (ENNReal.rpow_ne_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top)
      exact (lt_of_lt_of_le hdens_pos ((le_iSup₂_of_le R0 hR0_pos le_rfl).trans
        (le_iSup (fun x ↦ ⨆ d > (0 : ℝ), closedBallDensity μstar s x d)
          hifs.attractor.nonempty.some))).ne'
    rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hMsph_pos) (fun h ↦ absurd h hMsph_top),
      sphericalHausdorffMeasure_apply hs_pos.le]
    refine le_trans ?_
      (mul_le_mul_right (le_sphericalHausdorffOuterMeasure_of_pos s zero_lt_one E) Msph)
    rw [sphericalHausdorffPreMeasureAux_def]
    rw [ENNReal.mul_iInf_of_ne hMsph_pos hMsph_top]; refine le_iInf fun c ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hMsph_pos hMsph_top]; refine le_iInf fun hc ↦ ?_
    calc (1 : ℝ≥0∞) = μstar E := (ifsNaturalMeasure_attractor hcard hsim).symm
      _ ≤ μstar (⋃ idx, Option.elim (c idx) ∅ fun p ↦ Metric.closedBall p.1 p.2) :=
          measure_mono hc.subset_iUnion
      _ ≤ ∑' idx, μstar (Option.elim (c idx) ∅ fun p ↦ Metric.closedBall p.1 p.2) :=
          measure_iUnion_le _
      _ ≤ ∑' idx, Msph * Option.elim (c idx) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
          refine tsum_le_tsum fun idx ↦ ?_
          cases hcn : c idx with
          | none => simp
          | some p =>
            simp only [Option.elim_some]
            have hrp : 0 < p.2 := hc.radius_pos hcn
            have hle_M : closedBallDensity μstar s p.1 p.2 ≤ Msph :=
              (le_iSup₂_of_le p.2 hrp le_rfl).trans
                (le_iSup (fun x ↦ ⨆ d > (0 : ℝ), closedBallDensity μstar s x d) p.1)
            rw [closedBallDensity_def, ENNReal.div_le_iff_le_mul
              (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
                ENNReal.ofReal_ne_top).ne')
              (Or.inl (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                ENNReal.ofReal_ne_top))] at hle_M
            exact hle_M
      _ = Msph * ∑' idx, Option.elim (c idx) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s :=
          ENNReal.tsum_mul_left


end MeasureTheory

end OSCDensityCharacterizations

end

end PaperLib
