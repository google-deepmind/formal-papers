/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.EuclideanSimilitude
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.HyperplaneGame

import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Euclidean Hutchinson--Moran Theorem, Ahlfors Regularity, and Hyperplane Nullity

Metric-measure geometry of self-similar attractors of finite contracting-similarity iterated
function systems on $\mathbb{R}^d = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$
under the Open Set Condition, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Strong separation implies OSC**: `Dynamics.satisfiesOSC_of_satisfiesSSC_euclidean`.
2. **Ahlfors $s$-regularity of the natural self-similar measure**:
   `Dynamics.isAhlforsRegularUpTo_euclideanSelfSimilarMeasure` at every positive scale horizon
   $R_0 > 0$, where $s = \mathrm{similarityDim}(r)$.
3. **Hutchinson--Moran theorem**: Ahlfors $s$-regularity of $\mu_{\mathrm{H}}^s \llcorner K$,
   strict positivity and finiteness $0 < \mu_{\mathrm{H}}^s(K) < \infty$, exact Hausdorff
   dimension $\dim_{\mathrm{H}}(K) = s$, uniform two-sided ball bounds on scales $\rho \in (0, 1]$,
   and global Ahlfors $s$-regularity with full support $K$ and local finiteness when
   $|\iota| \ge 2$.
4. **Hyperplane nullity**: if $K$ is not contained in any codimension-$1$ affine hyperplane
   $P \subset \mathbb{R}^d$, then $\mu_{\mathrm{H}}^s(K \cap P) = 0$ and
   $\mu_{\mathrm{H}}^s(K \cap \mathrm{cthickening}(\varepsilon, P)) \to 0$ as $\varepsilon \to 0^+$.
5. **Two-dimensional four-corner Cantor dust example**: concrete four-branch
   contracting-similarity IFS on $\mathbb{R}^2$ satisfying SSC, OSC, hyperplane non-containment,
   $\dim_{\mathrm{H}}(K) = \log 4 / \log 3$, and hyperplane nullity.

## Main definitions

- `Dynamics.fourCornerCantorRatio`, `Dynamics.fourCornerCantorIFS`: contraction ratio vector and
  four-branch homothety IFS for the two-dimensional four-corner Cantor dust.

## Main results

- `Dynamics.satisfiesOSC_of_satisfiesSSC_euclidean`: strong separation implies the Open Set
  Condition for finite Euclidean contracting-similarity IFSs.
- `Dynamics.isAhlforsRegularUpTo_euclideanSelfSimilarMeasure`: Ahlfors $s$-regularity of the
  natural self-similar probability measure on the attractor at every positive scale horizon.
- `Dynamics.isAhlforsRegularUpTo_hausdorffMeasure_attractor_of_satisfiesOSC`,
  `Dynamics.hausdorffMeasure_attractor_pos_and_lt_top_of_satisfiesOSC`,
  `Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC_euclidean`,
  `Dynamics.exists_hausdorffMeasure_ball_bounds_of_satisfiesOSC`,
  `Dynamics.isGloballyAhlforsRegularMeasure_hausdorffMeasure_attractor_of_satisfiesOSC`:
  Hutchinson--Moran theorem on Ahlfors regularity, positive finite Hausdorff measure, exact
  Hausdorff dimension, uniform ball bounds, and global Ahlfors regularity on the support.
- `Dynamics.hausdorffMeasure_attractor_inter_hyperplane_eq_zero`,
  `Dynamics.tendsto_hausdorffMeasure_attractor_inter_cthickening_hyperplane`: hyperplane nullity
  and vanishing closed-neighborhood measure for attractors not lying in any affine hyperplane.
- `Dynamics.fourCornerCantorRatio_def`, `Dynamics.fourCornerCantorRatio_apply`,
  `Dynamics.fourCornerCantorIFS_def`, `Dynamics.fourCornerCantorIFS_apply`,
  `Dynamics.isContractingSimilarity_fourCornerCantorIFS`,
  `Dynamics.satisfiesSSC_fourCornerCantorIFS`, `Dynamics.satisfiesOSC_fourCornerCantorIFS`,
  `Dynamics.not_subset_hyperplane_fourCornerCantorIFS`,
  `Dynamics.similarityDim_fourCornerCantorRatio`, `Dynamics.dimH_fourCornerCantorIFS_attractor`,
  `Dynamics.hausdorffMeasure_fourCornerCantorIFS_inter_hyperplane_eq_zero`: four-corner Cantor
  dust verification.

## References

- J. E. Hutchinson, *Fractals and Self Similarity*, Indiana Univ. Math. J. **30** (1981), no. 5,
  713–747. `doi:10.1512/iumj.1981.30.30055`.
- P. A. P. Moran, *Additive functions of intervals and Hausdorff measure*, Math. Proc. Cambridge
  Philos. Soc. **42** (1946), 15–23. `doi:10.1017/s0305004100022684`.
- A. Schief, *Separation properties for self-similar sets*, Proc. Amer. Math. Soc. **122**
  (1994), no. 1, 111–115. `doi:10.1090/s0002-9939-1994-1191872-1`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge Univ. Press, 1995. `doi:10.1017/cbo9780511623813`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., John
  Wiley & Sons, 2003. `doi:10.1002/0470013850`.
- J.-J. Li and M. Wu, *Pointwise dimensions of general Moran measures with open set condition*,
  Sci. China Math. **54** (2011), 699–710. `doi:10.1007/s11425-011-4187-8`.
* Yongtao Wang, *Tangent measures of self-similar sets satisfying the strong separation
  condition*, arXiv:2603.16467 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Dynamics

/-! ### Section 1: Strong Separation Implies the Open Set Condition -/

section SSCImpliesOSC

/-- For a finite family of Euclidean contracting similarities, the Strong Separation Condition
`Dynamics.SatisfiesSSC φ C` implies the Open Set Condition `Dynamics.SatisfiesOSC φ`. -/
theorem satisfiesOSC_of_satisfiesSSC_euclidean {ι : Type*} [Finite ι] {d : ℕ} {r : ι → ℝ}
    {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hssc : SatisfiesSSC φ C) :
    SatisfiesOSC φ := by
  classical
  cases nonempty_fintype ι
  rw [satisfiesOSC_iff_exists_isOpen_nonempty hsim]
  by_cases hsub : Subsingleton ι
  · exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun _ ↦ subset_univ _,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · have hpair : ∀ p : ι × ι, p.1 ≠ p.2 →
        ∃ δ : ℝ, 0 < δ ∧
          Disjoint (Metric.thickening δ (φ p.1 '' C)) (Metric.thickening δ (φ p.2 '' C)) :=
      fun p hp ↦ (hssc.pairwise_disjoint hp).exists_thickenings
        (hssc.isCompact.image (hsim p.1).continuous)
        (hssc.isCompact.image (hsim p.2).continuous).isClosed
    let S : Finset (ι × ι) := (Finset.univ : Finset ι).offDiag
    have hS_ne : S.Nonempty := by
      rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩
    let δfn : ι × ι → ℝ := fun p ↦ if h : p.1 ≠ p.2 then (hpair p h).choose else 1
    let δ : ℝ := S.inf' hS_ne δfn
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      dsimp only [δfn]; rw [dite_eq_left hne]; exact (hpair p hne).choose_spec.1
    have himg : ∀ i : ι, φ i '' Metric.thickening δ C ⊆ Metric.thickening δ (φ i '' C) := by
      rintro i _ ⟨x, hx, rfl⟩
      obtain ⟨y, hyC, hxy⟩ := Metric.mem_thickening_iff.mp hx
      refine Metric.mem_thickening_iff.mpr ⟨φ i y, ⟨y, hyC, rfl⟩, ?_⟩
      rw [(hsim i).dist_eq]
      exact (mul_le_of_le_one_left dist_nonneg (hsim i).lt_one.le).trans_lt hxy
    refine ⟨Metric.thickening δ C, Metric.isOpen_thickening,
      hssc.nonempty.mono (Metric.self_subset_thickening hδ_pos C), fun i ↦ (himg i).trans <|
        Metric.thickening_subset_of_subset δ fun z hz ↦
          hssc.iUnion_image_eq ▸ Set.mem_iUnion.mpr ⟨i, hz⟩,
      fun i j hij ↦ ?_⟩
    have hmem : (i, j) ∈ S := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
    have hle : δ ≤ (hpair (i, j) hij).choose := by
      have h := Finset.inf'_le δfn hmem; dsimp only [δfn] at h; rwa [dite_eq_left hij] at h
    exact (hpair (i, j) hij).choose_spec.2.mono
      ((himg i).trans (Metric.thickening_mono hle _))
      ((himg j).trans (Metric.thickening_mono hle _))

end SSCImpliesOSC

/-! ### Section 2: Ahlfors $s$-Regularity of the Natural Self-Similar Measure -/

section SelfSimilarMeasureAhlfors

variable {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} {r : ι → ℝ}
  {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma wordMap_image_attractor_subset
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι) :
    wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) ⊆
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [← range_euclideanCodingMap_eq_attractor hsim] at hy ⊢
  obtain ⟨ω, rfl⟩ := hy
  exact ⟨seqAppendWord w ω, euclideanCodingMap_seqAppendWord hsim w ω⟩

private lemma diam_attractor_pos_of_satisfiesOSC
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ)
    (hcard : 2 ≤ Fintype.card ι) :
    0 < Metric.diam ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  have hs0 : 0 < s := similarityDim_pos hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  have hsum : ∑ i : ι, (r i) ^ s = 1 :=
    sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  obtain ⟨M, hM1, hM⟩ := exists_bounded_overlap_euclideanOSC hsim hosc
  by_contra hle
  have hdiam0 : Metric.diam C = 0 := le_antisymm (not_lt.mp hle) Metric.diam_nonneg
  obtain ⟨x₀, hx₀⟩ := hhyp.attractor.nonempty
  have hsing : ∀ y ∈ C, y = x₀ := fun y hy ↦ dist_eq_zero.mp <| le_antisymm
    ((Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hy hx₀).trans_eq hdiam0)
    dist_nonneg
  let u : ℝ := ((M : ℝ) + 1) ^ (-s⁻¹)
  have hM1_gt : (1 : ℝ) < (M : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hM1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu : u ∈ Ioc (0 : ℝ) 1 :=
    ⟨hu_pos, Real.rpow_le_one_of_one_le_of_nonpos hM1_gt.le
      (neg_nonpos.mpr (inv_nonneg.mpr hs0.le))⟩
  have hfilt : (stoppingWords r u).filter (fun w ↦ (wordMap φ w '' C ∩ closedBall x₀ u).Nonempty) =
      stoppingWords r u := Finset.filter_true_of_mem fun w _ ↦
    ⟨wordMap φ w x₀, ⟨x₀, hx₀, rfl⟩, by
      rw [hsing _ (wordMap_image_attractor_subset hsim w ⟨x₀, hx₀, rfl⟩)]
      exact mem_closedBall_self hu_pos.le⟩
  have hcard_le : (stoppingWords r u).card ≤ M := by
    have hb := hM u hu x₀ u hu_pos le_rfl; rwa [hfilt] at hb
  have hus : u ^ s = ((M : ℝ) + 1)⁻¹ := by
    dsimp only [u]; rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hs0.ne',
      Real.rpow_neg_one]
  have hone_le : (1 : ℝ) ≤ (M : ℝ) * ((M : ℝ) + 1)⁻¹ := calc
    (1 : ℝ) = ∑ w ∈ stoppingWords r u, (wordProd r w) ^ s :=
        (sum_stoppingWords_rpow_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
          hsum hu).symm
    _ ≤ ∑ _w ∈ stoppingWords r u, u ^ s := Finset.sum_le_sum fun w hw ↦
        Real.rpow_le_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
          (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
            hu hw).2 hs0.le
    _ = ((stoppingWords r u).card : ℝ) * u ^ s := by simp [nsmul_eq_mul]
    _ ≤ (M : ℝ) * u ^ s := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
    _ = (M : ℝ) * ((M : ℝ) + 1)⁻¹ := by rw [hus]
  have hlt1 : (M : ℝ) * ((M : ℝ) + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  linarith

private lemma wordMap_stoppingWord_subset_inter_closedBall
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))))
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (hD_pos : 0 < Metric.diam ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))))
    (hρD : ρ ≤ Metric.diam ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ w ∈ stoppingWords r (ρ / Metric.diam
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d)))),
      x ∈ wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) ∧
      wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) ⊆
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall x ρ := by
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set D : ℝ := Metric.diam C
  have hu : ρ / D ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hρ0 hD_pos, (div_le_one hD_pos).mpr hρD⟩
  have hrange : Set.range (euclideanCodingMap φ) = C := range_euclideanCodingMap_eq_attractor hsim
  obtain ⟨ω, rfl⟩ := hrange.symm ▸ hx
  obtain ⟨w, ⟨hw, hseq⟩, _⟩ := existsUnique_stoppingWords_prefix
    (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
  have hx_mem : euclideanCodingMap φ ω ∈ wordMap φ w '' C := by
    refine ⟨euclideanCodingMap φ (seqShift^[w.length] ω), hrange ▸ Set.mem_range_self _, ?_⟩
    rw [← euclideanCodingMap_seqAppendWord hsim, ← hseq, length_seqRestrict,
      seqAppendWord_seqRestrict_seqShift]
  refine ⟨w, hw, hx_mem, fun z hz ↦ ⟨wordMap_image_attractor_subset hsim w hz, ?_⟩⟩
  obtain ⟨y, hyC, rfl⟩ := hz; obtain ⟨y₀, hy₀C, hx₀⟩ := hx_mem
  rw [mem_closedBall, ← hx₀, IsContractingSimilarity.dist_wordMap_euclidean hsim]
  calc wordProd r w * dist y y₀ ≤ (ρ / D) * D := mul_le_mul
        (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu hw).2
        (Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hyC hy₀C)
        dist_nonneg (div_nonneg hρ0.le hD_pos.le)
    _ = ρ := div_mul_cancel₀ ρ hD_pos.ne'

private lemma isProbabilityMeasure_selfSimilar
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) :
    IsProbabilityMeasure (euclideanSelfSimilarMeasure φ r (similarityDim r)) :=
  isProbabilityMeasure_euclideanSelfSimilarMeasure hsim
    (sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one))

private lemma restrict_inter_closedBall {s : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C)
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    (μH[s].restrict C) (C ∩ Metric.closedBall x ρ) = μH[s] (C ∩ Metric.closedBall x ρ) := by
  rw [Measure.restrict_apply (hC.inter measurableSet_closedBall), inter_right_comm, inter_self]

/-- Under the Open Set Condition on $\mathbb{R}^d$, the natural self-similar measure
`Dynamics.euclideanSelfSimilarMeasure φ r (similarityDim r)` is Ahlfors $s$-regular on the
attractor up to every positive scale horizon $R_0 > 0$, where $s = \mathrm{similarityDim}(r)$. -/
theorem isAhlforsRegularUpTo_euclideanSelfSimilarMeasure
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c₁ c₂ : ℝ,
      MeasureTheory.IsAhlforsRegularUpTo (euclideanSelfSimilarMeasure φ r (similarityDim r))
        (similarityDim r) c₁ c₂ (ENNReal.ofReal R₀)
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  -- Step 1: Set up the probability measure ν and basic attractor measurability
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := euclideanSelfSimilarMeasure φ r s
  have hs0 : 0 ≤ s := similarityDim_nonneg r
  have hsum : ∑ i : ι, (r i) ^ s = 1 :=
    sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_selfSimilar hsim
  have hC_meas : MeasurableSet C := hhyp.attractor.isCompact.isClosed.measurableSet
  have hν_compl : ν Cᶜ = 0 := euclideanSelfSimilarMeasure_attractor_compl hsim s
  have hνC : ν C = 1 := (prob_compl_eq_zero_iff (μ := ν) hC_meas).mp hν_compl
  by_cases hcard : 2 ≤ Fintype.card ι
  · -- Step 2: When |ι| ≥ 2, use diam C > 0 and bounded overlap to choose c₁, c₂ > 0
    have hD_pos : 0 < Metric.diam C := diam_attractor_pos_of_satisfiesOSC hsim hosc hcard
    set D : ℝ := Metric.diam C
    let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hrmin_pos : 0 < rmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
    obtain ⟨M, _, hM⟩ := exists_bounded_overlap_euclideanOSC hsim hosc
    let c₁ : ℝ := min ((rmin / D) ^ s) (R₀ ^ (-s))
    let c₂ : ℝ := max (M : ℝ) 1
    refine ⟨c₁, c₂, hs0, lt_min (Real.rpow_pos_of_pos (div_pos hrmin_pos hD_pos) s)
        (Real.rpow_pos_of_pos hR₀ (-s)), zero_lt_one.trans_le (le_max_right _ _),
        ENNReal.ofReal_pos.mpr hR₀, fun x hx ρ hρ0 hρR ↦ ?_⟩
    have hρ_lt : ρ < R₀ := (ENNReal.ofReal_lt_ofReal_iff hR₀).mp hρR
    constructor
    · -- Step 3: Lower Ahlfors bound via stopping-word cylinder containment
      by_cases hρD : ρ ≤ D
      · obtain ⟨w, hw, -, hsub⟩ :=
          wordMap_stoppingWord_subset_inter_closedBall hsim hx hρ0 hD_pos hρD
        have hu : ρ / D ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hρ0 hD_pos, (div_le_one hD_pos).mpr hρD⟩
        have hle_prod : c₁ * ρ ^ s ≤ (wordProd r w) ^ s := calc
          c₁ * ρ ^ s ≤ (rmin / D) ^ s * ρ ^ s :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hρ0.le s)
          _ = (rmin * (ρ / D)) ^ s := by
              rw [← Real.mul_rpow (div_nonneg hrmin_pos.le hD_pos.le) hρ0.le,
                div_mul_eq_mul_div, mul_div_assoc]
          _ ≤ (wordProd r w) ^ s := Real.rpow_le_rpow (by positivity)
              (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
                hu hw).1.le hs0
        exact (ENNReal.ofReal_le_ofReal hle_prod).trans
          ((euclideanSelfSimilarMeasure_wordMap_image_ge hsim hsum w).trans (measure_mono hsub))
      · have hC_sub : C ⊆ C ∩ Metric.closedBall x ρ := fun y hy ↦ ⟨hy, mem_closedBall.mpr <|
          (Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hy hx).trans
            (le_of_not_ge hρD)⟩
        have h1 : c₁ * ρ ^ s ≤ 1 := calc
          c₁ * ρ ^ s ≤ R₀ ^ (-s) * ρ ^ s :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hρ0.le s)
          _ = (ρ / R₀) ^ s := by
              rw [Real.div_rpow hρ0.le hR₀.le, Real.rpow_neg hR₀.le, div_eq_mul_inv, mul_comm]
          _ ≤ 1 := Real.rpow_le_one (div_nonneg hρ0.le hR₀.le) ((div_le_one hR₀).mpr hρ_lt.le) hs0
        exact (ENNReal.ofReal_le_ofReal h1).trans
          (by rw [ENNReal.ofReal_one, ← hνC]; exact measure_mono hC_sub)
    · -- Step 4: Upper Ahlfors bound via bounded overlap of stopping words
      by_cases hρ1 : ρ ≤ 1
      · have hu : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ0, hρ1⟩
        let A : Set (EuclideanSpace ℝ (Fin d)) := C ∩ Metric.closedBall x ρ
        let W_hit := (stoppingWords r ρ).filter
          fun w ↦ (wordMap φ w '' C ∩ Metric.closedBall x ρ).Nonempty
        have hsum_eq : ν A = ∑ w ∈ stoppingWords r ρ,
            ENNReal.ofReal ((wordProd r w) ^ s) * ν (wordMap φ w ⁻¹' A) := by
          conv_lhs => rw [show ν = euclideanSelfSimilarMeasure φ r s from rfl,
            euclideanSelfSimilarMeasure_eq_sum_stoppingWords hsim hsum hu]
          rw [finset_sum_measure_apply]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [smul_apply, smul_eq_mul, Measure.map_apply
            (continuous_wordMap (fun i ↦ (hsim i).continuous) w).measurable
            (hC_meas.inter measurableSet_closedBall)]
        have hzero : ∀ w ∈ stoppingWords r ρ, w ∉ W_hit →
            ENNReal.ofReal ((wordProd r w) ^ s) * ν (wordMap φ w ⁻¹' A) = 0 := fun w hw hnot ↦ by
          have hdisj : ¬ (wordMap φ w '' C ∩ Metric.closedBall x ρ).Nonempty := by
            simpa [W_hit, hw] using hnot
          have hsub_compl : wordMap φ w ⁻¹' A ⊆ Cᶜ := fun y hy hyC ↦
            hdisj ⟨wordMap φ w y, ⟨y, hyC, rfl⟩, hy.2⟩
          have hμ0 : ν (wordMap φ w ⁻¹' A) = 0 := measure_mono_null hsub_compl hν_compl
          simp [hμ0]
        rw [hsum_eq, ← Finset.sum_subset (Finset.filter_subset _ _) hzero]
        calc ∑ w ∈ W_hit, ENNReal.ofReal ((wordProd r w) ^ s) * ν (wordMap φ w ⁻¹' A)
            ≤ ∑ _w ∈ W_hit, ENNReal.ofReal (ρ ^ s) := Finset.sum_le_sum fun w hw ↦
              (mul_le_mul' (ENNReal.ofReal_le_ofReal <|
                Real.rpow_le_rpow (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)
                  (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
                    hu (Finset.mem_filter.mp hw).1).2 hs0) prob_le_one).trans_eq (mul_one _)
          _ = (W_hit.card : ℝ≥0∞) * ENNReal.ofReal (ρ ^ s) := by simp [nsmul_eq_mul]
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (ρ ^ s) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM ρ hu x ρ hρ0 le_rfl)) zero_le
          _ = ENNReal.ofReal ((M : ℝ) * ρ ^ s) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (c₂ * ρ ^ s) := ENNReal.ofReal_le_ofReal <|
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ0.le s)
      · have hpow1 : (1 : ℝ) ≤ ρ ^ s := Real.one_le_rpow (le_of_not_ge hρ1) hs0
        exact (prob_le_one (μ := ν)).trans <| ENNReal.ofReal_one.symm.trans_le <|
          ENNReal.ofReal_le_ofReal (by nlinarith [le_max_right (M : ℝ) 1])
  · -- Step 5: Degenerate singleton case |ι| = 1 (s = 0)
    have hcard1 : Fintype.card ι = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hcard)) Fintype.card_pos
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hs_eq0 : s = 0 := (eq_similarityDim_of_sum_rpow_eq_one (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) le_rfl (by simp [hcard1])).symm
    have hrange : Set.range (euclideanCodingMap φ) = C := range_euclideanCodingMap_eq_attractor hsim
    refine ⟨1, 1, hs0, zero_lt_one, zero_lt_one, ENNReal.ofReal_pos.mpr hR₀,
      fun x hx ρ hρ0 _ ↦ ?_⟩
    have hC_sub : C ⊆ Metric.closedBall x ρ := fun y hy ↦ by
      obtain ⟨ω₁, rfl⟩ := hrange.symm ▸ hx
      obtain ⟨ω₂, rfl⟩ := hrange.symm ▸ hy
      rw [show ω₂ = ω₁ from funext fun _ ↦ Subsingleton.elim _ _]
      exact mem_closedBall_self hρ0.le
    rw [inter_eq_left.mpr hC_sub, hνC, hs_eq0, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    exact ⟨le_rfl, le_rfl⟩

end SelfSimilarMeasureAhlfors

/-! ### Section 3: Hutchinson--Moran Theorem -/

section HutchinsonMoran

variable {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} {r : ι → ℝ}
  {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Under the Open Set Condition on $\mathbb{R}^d$, the restricted Hausdorff measure
$\mu_{\mathrm{H}}^s \llcorner K$ ($s = \mathrm{similarityDim}(r)$) is Ahlfors $s$-regular on
the attractor $K$ up to every positive scale horizon $R_0 > 0$. -/
theorem isAhlforsRegularUpTo_hausdorffMeasure_attractor_of_satisfiesOSC
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c₁ c₂ : ℝ,
      MeasureTheory.IsAhlforsRegularUpTo
        (μH[similarityDim r].restrict
          ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d))))
        (similarityDim r) c₁ c₂ (ENNReal.ofReal R₀)
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) := by
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  have hC_meas : MeasurableSet C := hhyp.attractor.isCompact.isClosed.measurableSet
  obtain ⟨a₁, a₂, hν⟩ :=
    isAhlforsRegularUpTo_euclideanSelfSimilarMeasure hsim hosc (show 0 < 2 * R₀ + 1 by linarith)
  let c₁ : ℝ := a₁ / a₂
  let c₂ : ℝ := (10 ^ s / a₁) * a₂ * 2 ^ s
  refine ⟨c₁, c₂, hν.nonneg_dim, div_pos hν.c₁_pos hν.c₂_pos,
    mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) s) hν.c₁_pos) hν.c₂_pos)
      (Real.rpow_pos_of_pos zero_lt_two s), ENNReal.ofReal_pos.mpr hR₀, fun x hx ρ hρ0 hρR ↦ ?_⟩
  have hρ_lt : ρ < R₀ := (ENNReal.ofReal_lt_ofReal_iff hR₀).mp hρR
  have hρ_lt2 : ENNReal.ofReal ρ < ENNReal.ofReal (2 * R₀ + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have h2ρ_lt : ENNReal.ofReal (2 * ρ) < ENNReal.ofReal (2 * R₀ + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [restrict_inter_closedBall hC_meas]
  constructor
  · have hlow : ENNReal.ofReal (a₁ * ρ ^ s) ≤
        ENNReal.ofReal a₂ * μH[s] (C ∩ Metric.closedBall x ρ) :=
      (hν.le_measure_inter_closedBall hx hρ0 hρ_lt2).trans
        (hν.measure_le_hausdorffMeasure inter_subset_left)
    have hdiv : ENNReal.ofReal (a₁ * ρ ^ s) / ENNReal.ofReal a₂ ≤
        μH[s] (C ∩ Metric.closedBall x ρ) :=
      (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hν.c₂_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm (μH[s] _)])
    rwa [← ENNReal.ofReal_div_of_pos hν.c₂_pos, mul_div_right_comm] at hdiv
  · have hup₁ := hν.hausdorffMeasure_le_measure_inter_of_isOpen (A := C ∩ Metric.closedBall x ρ)
      (U := Metric.ball x (2 * ρ)) inter_subset_left isOpen_ball
      (inter_subset_right.trans (Metric.closedBall_subset_ball (by linarith)))
    have hup₂ := (measure_mono (inter_subset_inter_right C Metric.ball_subset_closedBall)).trans
      (hν.measure_inter_closedBall_le hx (by positivity) h2ρ_lt)
    calc μH[s] (C ∩ Metric.closedBall x ρ)
        ≤ ENNReal.ofReal (10 ^ s / a₁) * ENNReal.ofReal (a₂ * (2 * ρ) ^ s) :=
          hup₁.trans (mul_le_mul_of_nonneg_left hup₂ zero_le)
      _ = ENNReal.ofReal (c₂ * ρ ^ s) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) s) hν.c₁_pos.le),
            Real.mul_rpow zero_le_two hρ0.le]
          congr 1
          dsimp only [c₂]
          ring

/-- **Hutchinson--Moran positivity and finiteness**: under the Open Set Condition on $\mathbb{R}^d$,
the attractor $K$ satisfies $0 < \mu_{\mathrm{H}}^s(K) < \infty$ at $s = \mathrm{similarityDim}(r)$.
-/
theorem hausdorffMeasure_attractor_pos_and_lt_top_of_satisfiesOSC
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ) :
    0 < μH[similarityDim r]
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) ∧
      μH[similarityDim r]
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
  have hprob : IsProbabilityMeasure (euclideanSelfSimilarMeasure φ r (similarityDim r)) :=
    isProbabilityMeasure_selfSimilar hsim
  obtain ⟨_, _, hν⟩ := isAhlforsRegularUpTo_euclideanSelfSimilarMeasure hsim hosc one_pos
  exact ⟨hν.hausdorffMeasure_pos
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.nonempty,
    hν.hausdorffMeasure_lt_top (measure_ne_top _ _)⟩

/-- **Hutchinson--Moran dimension formula**: under the Open Set Condition on $\mathbb{R}^d$, the
Hausdorff dimension of the attractor equals its similarity dimension. -/
theorem dimH_attractor_eq_similarityDim_of_satisfiesOSC_euclidean
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ) :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal (similarityDim r) := by
  have hprob : IsProbabilityMeasure (euclideanSelfSimilarMeasure φ r (similarityDim r)) :=
    isProbabilityMeasure_selfSimilar hsim
  obtain ⟨_, _, hν⟩ := isAhlforsRegularUpTo_euclideanSelfSimilarMeasure hsim hosc one_pos
  exact hν.dimH_eq (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.nonempty
    (measure_ne_top _ _)

/-- **Mattila Theorem 4.14 ball bounds**: under the Open Set Condition on $\mathbb{R}^d$, there
exist $a, b > 0$ such that $a (2\rho)^s \le \mu_{\mathrm{H}}^s(K \cap \overline{B}(x, \rho)) \le
b (2\rho)^s$ for all $x \in K$ and $\rho \in (0, 1]$, where $s = \mathrm{similarityDim}(r)$. -/
theorem exists_hausdorffMeasure_ball_bounds_of_satisfiesOSC
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))),
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
          ENNReal.ofReal (a * (2 * ρ) ^ similarityDim r) ≤
            μH[similarityDim r]
              (((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
                Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall x ρ) ∧
          μH[similarityDim r]
              (((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
                Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall x ρ) ≤
            ENNReal.ofReal (b * (2 * ρ) ^ similarityDim r) := by
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  have hC_meas : MeasurableSet C := hhyp.attractor.isCompact.isClosed.measurableSet
  obtain ⟨c₁, c₂, hH⟩ := isAhlforsRegularUpTo_hausdorffMeasure_attractor_of_satisfiesOSC hsim hosc
    (show (0 : ℝ) < 2 by norm_num)
  have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos zero_lt_two s
  refine ⟨c₁ / 2 ^ s, c₂ / 2 ^ s, div_pos hH.c₁_pos h2s_pos, div_pos hH.c₂_pos h2s_pos,
    fun x hx ρ hρ0 hρ1 ↦ ?_⟩
  have hρ2 : ENNReal.ofReal ρ < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  rw [show (c₁ / 2 ^ s) * (2 * ρ) ^ s = c₁ * ρ ^ s by
      rw [Real.mul_rpow zero_le_two hρ0.le]; field_simp [h2s_pos.ne'],
    show (c₂ / 2 ^ s) * (2 * ρ) ^ s = c₂ * ρ ^ s by
      rw [Real.mul_rpow zero_le_two hρ0.le]; field_simp [h2s_pos.ne'],
    ← restrict_inter_closedBall hC_meas x ρ]
  exact ⟨hH.le_measure_inter_closedBall hx hρ0 hρ2, hH.measure_inter_closedBall_le hx hρ0 hρ2⟩

/-- When $|\iota| \ge 2$ and the Open Set Condition holds on $\mathbb{R}^d$, the restricted
Hausdorff measure $\mu_{\mathrm{H}}^s \llcorner K$ ($s = \mathrm{similarityDim}(r)$) is globally
Ahlfors $s$-regular, has topological support equal to $K$, and is locally finite. -/
theorem isGloballyAhlforsRegularMeasure_hausdorffMeasure_attractor_of_satisfiesOSC
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ)
    (hcard : 2 ≤ Fintype.card ι) :
    MeasureTheory.IsGloballyAhlforsRegularMeasure
        (μH[similarityDim r].restrict
          ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d))))
        (similarityDim r) ∧
      (μH[similarityDim r].restrict
          ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d)))).support =
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) ∧
      MeasureTheory.IsLocallyFiniteMeasure
        (μH[similarityDim r].restrict
          ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d)))) := by
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := μH[s].restrict C
  have hC_meas : MeasurableSet C := hhyp.attractor.isCompact.isClosed.measurableSet
  have hfin : IsFiniteMeasure μ := ⟨by
    change (μH[s].restrict C) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (hausdorffMeasure_attractor_pos_and_lt_top_of_satisfiesOSC hsim hosc).2⟩
  have hD_pos : 0 < Metric.diam C := diam_attractor_pos_of_satisfiesOSC hsim hosc hcard
  obtain ⟨c₁, c₂, hH⟩ :=
    isAhlforsRegularUpTo_hausdorffMeasure_attractor_of_satisfiesOSC hsim hosc hD_pos
  have hsupp : μ.support = C := by
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hhyp.attractor.isCompact.isClosed ?_
      change μ Cᶜ = 0
      rw [Measure.restrict_apply hC_meas.compl, compl_inter_self, measure_empty]
    · rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨ε, hε0, hball⟩ := Metric.mem_nhds_iff.mp hU
      let ρ : ℝ := min (ε / 2) (Metric.diam C / 2)
      have hρ0 : 0 < ρ := lt_min (half_pos hε0) (half_pos hD_pos)
      have hρD : ENNReal.ofReal ρ < ENNReal.ofReal (Metric.diam C) :=
        (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr
          ((min_le_right _ _).trans_lt (half_lt_self hD_pos))
      exact (ENNReal.ofReal_pos.mpr (mul_pos hH.c₁_pos (Real.rpow_pos_of_pos hρ0 s))).trans_le <|
        (hH.le_measure_inter_closedBall hx hρ0 hρD).trans <| measure_mono <|
          inter_subset_right.trans <| (Metric.closedBall_subset_ball
            ((min_le_left _ _).trans_lt (half_lt_self hε0))).trans hball
  have hediam : Metric.ediam C = ENNReal.ofReal (Metric.diam C) := by
    rw [Metric.diam, ENNReal.ofReal_toReal hhyp.attractor.isCompact.isBounded.ediam_ne_top]
  refine ⟨?_, hsupp, inferInstance⟩
  rw [MeasureTheory.isGloballyAhlforsRegularMeasure_iff, hsupp, hediam]
  exact ⟨c₁, c₂, hH⟩

end HutchinsonMoran

/-! ### Section 4: Hyperplane Nullity (Mattila Corollary 4.3) -/

section HyperplaneNullity

variable {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} {r : ι → ℝ}
  {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma exists_pos_hyperplane_dist_of_not_subset
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hd : 0 < d)
    (hnot : ∀ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      EuclideanSchmidtGame.IsCodimOneHyperplane P → ¬ C ⊆ (P : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), ‖u‖ = 1 →
      ∃ z ∈ C, δ₀ ≤ |inner ℝ u z - c| := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hpair : ∀ u : S, ∃ x ∈ C, ∃ y ∈ C, 0 < |inner ℝ (u : EuclideanSpace ℝ (Fin d)) (x - y)| := by
    intro ⟨u, hu⟩
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    obtain ⟨x₀, hx₀⟩ := hC_ne
    by_contra hnone
    push Not at hnone
    refine hnot _ (EuclideanSchmidtGame.isCodimOneHyperplane_hyperplaneOfNormal hu1
      (inner ℝ u x₀)) fun x hx ↦ ?_
    rw [EuclideanSchmidtGame.coe_hyperplaneOfNormal hu1, mem_ofPred_eq]
    have h0 : |inner ℝ u (x - x₀)| = 0 := le_antisymm (hnone x hx x₀ hx₀) (abs_nonneg _)
    rwa [abs_eq_zero, inner_sub_right, sub_eq_zero] at h0
  choose xfn hxfn yfn hyfn hpos using hpair
  let η : S → ℝ := fun u ↦ |inner ℝ (u : EuclideanSpace ℝ (Fin d)) (xfn u - yfn u)| / 2
  let W : S → Set (EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ {v | η u < |inner ℝ v (xfn u - yfn u)|}
  obtain ⟨t, ht_cov⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).elim_finite_subcover W
    (fun u ↦ isOpen_lt continuous_const (continuous_id.inner continuous_const).abs)
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, half_lt_self (hpos ⟨v, hv⟩)⟩)
  obtain ⟨L₀, hL₀⟩ := EuclideanSchmidtGame.exists_isCodimOneHyperplane hd
  obtain ⟨u₀, _, hu₀, _⟩ := hL₀.exists_unit_normal
  have ht_ne : t.Nonempty := by
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.mp (ht_cov (mem_sphere_zero_iff_norm.mpr hu₀))
    exact ⟨u, hu⟩
  let η₀ : ℝ := t.inf' ht_ne η
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff ht_ne).mpr fun u _ ↦ half_pos (hpos u)
  refine ⟨η₀ / 2, half_pos hη₀_pos, fun u c hu1 ↦ ?_⟩
  obtain ⟨w, hwt, huW⟩ := Set.mem_iUnion₂.mp (ht_cov (mem_sphere_zero_iff_norm.mpr hu1))
  have hgt : η₀ < |inner ℝ u (xfn w - yfn w)| := (Finset.inf'_le η hwt).trans_lt huW
  have htri : |inner ℝ u (xfn w - yfn w)| ≤ |inner ℝ u (xfn w) - c| + |inner ℝ u (yfn w) - c| := by
    rw [inner_sub_right, show inner ℝ u (xfn w) - inner ℝ u (yfn w) =
      (inner ℝ u (xfn w) - c) - (inner ℝ u (yfn w) - c) by ring]
    exact abs_sub _ _
  by_cases h1 : η₀ / 2 ≤ |inner ℝ u (xfn w) - c|
  · exact ⟨xfn w, hxfn w, h1⟩
  · exact ⟨yfn w, hyfn w, by linarith⟩

/-- **Mattila Corollary 4.3 (hyperplane nullity)**: if a finite contracting-similarity IFS on
$\mathbb{R}^d$ satisfies the Open Set Condition and its attractor $K$ is not contained in any
codimension-$1$ affine hyperplane, then $\mu_{\mathrm{H}}^s(K \cap P) = 0$ for every
codimension-$1$ affine hyperplane $P \subset \mathbb{R}^d$, where $s = \mathrm{similarityDim}(r)$.
-/
theorem hausdorffMeasure_attractor_inter_hyperplane_eq_zero
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ)
    (hnot : ∀ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      EuclideanSchmidtGame.IsCodimOneHyperplane P →
        ¬ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d))) ⊆ (P : Set (EuclideanSpace ℝ (Fin d))))
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hP : EuclideanSchmidtGame.IsCodimOneHyperplane P) :
    μH[similarityDim r]
      (((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) ∩ (P : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  -- Step 1: Establish positive diameter and uniform hyperplane separation δ₀ > 0
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  obtain ⟨uP, cP, huP, hP_eq⟩ := hP.exists_unit_normal
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    exists_pos_hyperplane_dist_of_not_subset hhyp.attractor.nonempty hP.pos_dim hnot
  have hD_pos : 0 < Metric.diam C := by
    obtain ⟨x₀, hx₀⟩ := hhyp.attractor.nonempty
    obtain ⟨z, hzC, hz_dist⟩ := hδ₀ uP (inner ℝ uP x₀) huP
    have hle : |inner ℝ uP z - inner ℝ uP x₀| ≤ dist z x₀ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm uP (z - x₀)).trans_eq (by rw [huP, one_mul, dist_eq_norm])
    exact hδ₀_pos.trans_le (hz_dist.trans (hle.trans
      (Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hzC hx₀)))
  -- Step 2: Set up Ahlfors regularity on K and finite-measure complement A = K \ P
  set D : ℝ := Metric.diam C
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin_pos : 0 < rmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  obtain ⟨c₁, _, hH⟩ := isAhlforsRegularUpTo_hausdorffMeasure_attractor_of_satisfiesOSC
    hsim hosc (show 0 < 2 * D + 1 by linarith)
  have hC_meas : MeasurableSet C := hhyp.attractor.isCompact.isClosed.measurableSet
  have hP_closed : IsClosed (P : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hP_eq, EuclideanSchmidtGame.coe_hyperplaneOfNormal huP]
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  let A : Set (EuclideanSpace ℝ (Fin d)) := C \ (P : Set _)
  have hA_meas : MeasurableSet A := hC_meas.diff hP_closed.measurableSet
  have hA_fin : μH[s] A ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt
    (hausdorffMeasure_attractor_pos_and_lt_top_of_satisfiesOSC hsim hosc).2).ne
  -- Step 3: Prove a positive lower density bound at every x ∈ K ∩ P
  let α : ℝ := min (1 / 2) (rmin * δ₀ / (4 * D))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  let η : ℝ := c₁ * (α / 4) ^ s
  have hη_pos : 0 < η := mul_pos hH.c₁_pos (Real.rpow_pos_of_pos (by positivity) s)
  have hnot_tend : ∀ x ∈ C ∩ (P : Set _),
      ¬ Tendsto (fun r' : ℝ ↦ μH[s] (A ∩ Metric.closedBall x r') / ENNReal.ofReal (2 * r') ^ s)
        (𝓝[>] 0) (𝓝 0) := by
    intro x ⟨hxC, _⟩ htend
    have hev : ∀ᶠ r' : ℝ in 𝓝[>] 0,
        ENNReal.ofReal η ≤ μH[s] (A ∩ Metric.closedBall x r') / ENNReal.ofReal (2 * r') ^ s := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * D by positivity)] with r' ⟨hr'0, hr'D⟩
      let ρ : ℝ := r' / 2
      have hρ0 : 0 < ρ := half_pos hr'0
      have hρD : ρ ≤ D := by dsimp only [ρ]; linarith
      obtain ⟨w, hw, -, hsub_ball⟩ :=
        wordMap_stoppingWord_subset_inter_closedBall hsim hxC hρ0 hD_pos hρD
      have hu : ρ / D ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hρ0 hD_pos, (div_le_one hD_pos).mpr hρD⟩
      have hlow_w := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
        (fun i ↦ (hsim i).lt_one) hu hw).1
      obtain ⟨g, hg⟩ := IsContractingSimilarity.wordMap_eq_affine hsim w
      have hrw_pos : 0 < wordProd r w := wordProd_pos (fun i ↦ (hsim i).pos) w
      let u' : EuclideanSpace ℝ (Fin d) := g.symm uP
      have hu' : ‖u'‖ = 1 := by dsimp only [u']; rw [g.symm.norm_map, huP]
      let c' : ℝ := (cP - inner ℝ uP (wordMap φ w 0)) / wordProd r w
      obtain ⟨z, hzC, hz_dist⟩ := hδ₀ u' c' hu'
      let y : EuclideanSpace ℝ (Fin d) := wordMap φ w z
      have hyC : y ∈ C := (hsub_ball ⟨z, hzC, rfl⟩).1
      have hyx : dist y x ≤ ρ := (hsub_ball ⟨z, hzC, rfl⟩).2
      have hy_dist : 4 * α * ρ ≤ |inner ℝ uP y - cP| := by
        have hinner : inner ℝ uP y - cP = wordProd r w * (inner ℝ u' z - c') := by
          dsimp only [y, c']
          rw [hg z, inner_add_right, inner_smul_right,
            show inner ℝ uP (g z) = inner ℝ u' z by simpa [u'] using g.inner_map_map u' z]
          field_simp [hrw_pos.ne']
          ring
        rw [hinner, abs_mul, abs_of_pos hrw_pos]
        have h1 : 4 * α * ρ ≤ rmin * (ρ / D) * δ₀ := by
          have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (rmin * δ₀ / (4 * D)))
            (by positivity : 0 ≤ 4 * ρ)
          have heq : rmin * δ₀ / (4 * D) * (4 * ρ) = rmin * (ρ / D) * δ₀ := by
            field_simp [hD_pos.ne']
          linarith
        exact h1.trans (mul_le_mul hlow_w.le hz_dist hδ₀_pos.le hrw_pos.le)
      have hball_sub : C ∩ Metric.closedBall y (α * ρ) ⊆ A ∩ Metric.closedBall x r' := by
        intro q ⟨hqC, hqy⟩
        rw [mem_closedBall] at hqy
        refine ⟨⟨hqC, fun hqP ↦ ?_⟩, ?_⟩
        · have hqc : inner ℝ uP q = cP := by
            rw [hP_eq, EuclideanSchmidtGame.coe_hyperplaneOfNormal huP] at hqP
            exact hqP
          have hstep : |inner ℝ uP y - cP| ≤ α * ρ := by
            rw [← hqc, ← inner_sub_right]
            exact (abs_real_inner_le_norm uP (y - q)).trans
              (by rw [huP, one_mul, ← dist_eq_norm, dist_comm]; exact hqy)
          linarith [mul_pos hα_pos hρ0]
        · rw [mem_closedBall]
          have htri := dist_triangle q y x
          have hr'eq : r' = 2 * ρ := by dsimp only [ρ]; ring
          nlinarith [min_le_left (1 / 2) (rmin * δ₀ / (4 * D))]
      have hlow_H : ENNReal.ofReal (c₁ * (α * ρ) ^ s) ≤ μH[s] (A ∩ Metric.closedBall x r') := by
        have h1 := hH.le_measure_inter_closedBall hyC (mul_pos hα_pos hρ0)
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
            (by nlinarith [min_le_left (1 / 2) (rmin * δ₀ / (4 * D))]))
        rw [restrict_inter_closedBall hC_meas] at h1
        exact h1.trans (measure_mono hball_sub)
      have h2r'_pos : 0 < 2 * r' := by positivity
      have hrpow_eq : ENNReal.ofReal (2 * r') ^ s = ENNReal.ofReal ((2 * r') ^ s) :=
        ENNReal.ofReal_rpow_of_pos h2r'_pos
      rw [hrpow_eq, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h2r'_pos s)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hη_pos.le]
      have heq_alg : η * (2 * r') ^ s = c₁ * (α * ρ) ^ s := by
        dsimp only [η, ρ]
        rw [mul_assoc, ← Real.mul_rpow (by positivity) h2r'_pos.le]
        congr 2
        ring
      rwa [heq_alg]
    exact not_lt_of_ge (ge_of_tendsto htend hev) (ENNReal.ofReal_pos.mpr hη_pos)
  -- Step 4: Apply the Hausdorff density theorem outside A
  have hae := TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div
    (X := EuclideanSpace ℝ (Fin d)) hA_meas.nullMeasurableSet hA_fin
  have hsub_null : C ∩ (P : Set _) ⊆
      {x | ¬ (x ∉ A →
        Tendsto (fun r' ↦ μH[s] (A ∩ Metric.closedBall x r') / ENNReal.ofReal (2 * r') ^ s)
          (𝓝[>] 0) (𝓝 0))} :=
    fun x hx h ↦ hnot_tend x hx (h fun hxA ↦ hxA.2 hx.2)
  exact measure_mono_null hsub_null hae

/-- Under the hypotheses of `Dynamics.hausdorffMeasure_attractor_inter_hyperplane_eq_zero`, the
Hausdorff measure of the intersection of the attractor with the closed $\varepsilon$-neighborhood
of any codimension-$1$ affine hyperplane vanishes as $\varepsilon \to 0^+$. -/
theorem tendsto_hausdorffMeasure_attractor_inter_cthickening_hyperplane
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ)
    (hnot : ∀ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      EuclideanSchmidtGame.IsCodimOneHyperplane P →
        ¬ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d))) ⊆ (P : Set (EuclideanSpace ℝ (Fin d))))
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hP : EuclideanSchmidtGame.IsCodimOneHyperplane P) :
    Tendsto
      (fun ε : ℝ ↦ μH[similarityDim r]
        (((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.cthickening ε (P : Set (EuclideanSpace ℝ (Fin d)))))
      (𝓝[>] 0) (𝓝 0) := by
  set hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  set C : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  set s : ℝ := similarityDim r
  obtain ⟨uP, cP, huP, hP_eq⟩ := hP.exists_unit_normal
  have hC_meas : MeasurableSet C := hhyp.attractor.isCompact.isClosed.measurableSet
  let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ C ∩ Metric.cthickening (1 / ((n : ℝ) + 1)) (P : Set _)
  have hE_anti : Antitone E := fun m n hmn ↦ inter_subset_inter_right C <|
    Metric.cthickening_mono (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) _
  have hiInter : (⋂ n : ℕ, E n) = C ∩ (P : Set _) := by
    ext x
    simp only [mem_iInter, mem_inter_iff, E]
    rw [hP_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, (EuclideanSchmidtGame.mem_hyperplaneOfNormal_iff huP cP x).mpr ?_⟩
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hle := (EuclideanSchmidtGame.mem_cthickening_hyperplaneOfNormal_iff huP cP
        (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) x).mp (h n).2
      linarith
    · rintro ⟨hxC, hxP⟩ n
      have hxc := (EuclideanSchmidtGame.mem_hyperplaneOfNormal_iff huP cP x).mp hxP
      refine ⟨hxC, (EuclideanSchmidtGame.mem_cthickening_hyperplaneOfNormal_iff huP cP
        (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) x).mpr ?_⟩
      rw [hxc, sub_self, abs_zero]
      positivity
  have hseq : Tendsto (fun n : ℕ ↦ μH[s] (E n)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hC_meas.inter Metric.isClosed_cthickening.measurableSet).nullMeasurableSet)
      hE_anti ⟨0, ((measure_mono inter_subset_left).trans_lt
        (hausdorffMeasure_attractor_pos_and_lt_top_of_satisfiesOSC hsim hosc).2).ne⟩
    rwa [hiInter, hausdorffMeasure_attractor_inter_hyperplane_eq_zero hsim hosc hnot hP] at ht
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hseq δ hδ).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)] with ε ⟨_, hεN⟩
  exact (measure_mono (inter_subset_inter_right C (Metric.cthickening_mono hεN.le _))).trans hN

end HyperplaneNullity

/-! ### Section 5: Nontrivial Two-Dimensional Witness (Four-Corner Cantor Dust) -/

section FourCornerWitness

/-- Constant contraction ratio $1/3$ for the four-corner Cantor dust IFS on $\mathbb{R}^2$. -/
noncomputable def fourCornerCantorRatio : Fin 4 → ℝ := fun _ ↦ (3 : ℝ)⁻¹

/-- Definitional unfolding of `Dynamics.fourCornerCantorRatio`. -/
lemma fourCornerCantorRatio_def : fourCornerCantorRatio = fun _ : Fin 4 ↦ (3 : ℝ)⁻¹ := by rfl

/-- Pointwise evaluation of `Dynamics.fourCornerCantorRatio`. -/
@[simp, grind =]
lemma fourCornerCantorRatio_apply (i : Fin 4) : fourCornerCantorRatio i = (3 : ℝ)⁻¹ := by rfl

/-- The two-dimensional four-corner Cantor dust iterated function system on $\mathbb{R}^2$,
consisting of the four homothety contractions $\varphi_i(x) = \frac{1}{3} x + v_i$ with offsets
$(0, 0)$, $(2/3, 0)$, $(0, 2/3)$, and $(2/3, 2/3)$. -/
noncomputable def fourCornerCantorIFS (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ)⁻¹ • x + WithLp.toLp 2 fun k : Fin 2 ↦
    if k = 0 then (if i = 1 ∨ i = 3 then (2 / 3 : ℝ) else 0)
    else (if i = 2 ∨ i = 3 then (2 / 3 : ℝ) else 0)

/-- Definitional unfolding of `Dynamics.fourCornerCantorIFS`. -/
lemma fourCornerCantorIFS_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    fourCornerCantorIFS i x =
      (3 : ℝ)⁻¹ • x + WithLp.toLp 2 fun k : Fin 2 ↦
        if k = 0 then (if i = 1 ∨ i = 3 then (2 / 3 : ℝ) else 0)
        else (if i = 2 ∨ i = 3 then (2 / 3 : ℝ) else 0) := by rfl

/-- Pointwise coordinate evaluation of `Dynamics.fourCornerCantorIFS`. -/
lemma fourCornerCantorIFS_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fourCornerCantorIFS i x k =
      (3 : ℝ)⁻¹ * x k +
        if k = 0 then (if i = 1 ∨ i = 3 then (2 / 3 : ℝ) else 0)
        else (if i = 2 ∨ i = 3 then (2 / 3 : ℝ) else 0) := by rfl

/-- Each branch of `Dynamics.fourCornerCantorIFS` is a contracting similarity of ratio $1/3$. -/
theorem isContractingSimilarity_fourCornerCantorIFS (i : Fin 4) :
    IsContractingSimilarity (fourCornerCantorRatio i) (fourCornerCantorIFS i) := by
  rw [isContractingSimilarity_iff_exists_linearIsometryEquiv]
  exact ⟨by norm_num, by norm_num, LinearIsometryEquiv.refl ℝ _, _, fun _ ↦ rfl⟩

private lemma fourCornerCantorIFS_attractor_subset_unitSquare :
    ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_fourCornerCantorIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ∀ k : Fin 2, x k ∈ Icc (0 : ℝ) 1} := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k : Fin 2, x k ∈ Icc (0 : ℝ) 1}
  have hQ_closed : IsClosed Q := by
    rw [show Q = ⋂ k : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) ⁻¹' Icc (0 : ℝ) 1 by
      ext x; simp [Q]]
    exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ k)
  have hsub := attractor_subset_closure_of_mapsTo isContractingSimilarity_fourCornerCantorIFS
    (U := Q) ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩ fun i ↦ by
      rintro _ ⟨x, hx, rfl⟩ k
      rw [fourCornerCantorIFS_apply]; obtain ⟨hx0, hx1⟩ := hx k
      split_ifs <;> constructor <;> linarith
  rwa [hQ_closed.closure_eq] at hsub

/-- `Dynamics.fourCornerCantorIFS` satisfies the Strong Separation Condition on its attractor. -/
theorem satisfiesSSC_fourCornerCantorIFS :
    SatisfiesSSC fourCornerCantorIFS
      ((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_fourCornerCantorIFS).attractor :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity
    isContractingSimilarity_fourCornerCantorIFS
  refine ⟨hhyp.attractor.isCompact, hhyp.attractor.nonempty, ?_, fun i j hij ↦ ?_⟩
  · rw [IsHyperbolicIFSWith.attractor_eq]
    exact iUnion_image_attractor (isHyperbolicIFS_of_isContractingSimilarity
      isContractingSimilarity_fourCornerCantorIFS)
  · dsimp only; rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxQ := fourCornerCantorIFS_attractor_subset_unitSquare hx
    have hyQ := fourCornerCantorIFS_attractor_subset_unitSquare hy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
    simp only [fourCornerCantorIFS_apply] at h0 h1
    obtain ⟨hx00, hx01⟩ := hxQ 0; obtain ⟨hx10, hx11⟩ := hxQ 1
    obtain ⟨hy00, hy01⟩ := hyQ 0; obtain ⟨hy10, hy11⟩ := hyQ 1
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- `Dynamics.fourCornerCantorIFS` satisfies the Open Set Condition on $\mathbb{R}^2$. -/
theorem satisfiesOSC_fourCornerCantorIFS : SatisfiesOSC fourCornerCantorIFS :=
  satisfiesOSC_of_satisfiesSSC_euclidean isContractingSimilarity_fourCornerCantorIFS
    satisfiesSSC_fourCornerCantorIFS

private lemma mem_attractor_of_fixed_fourCorner {i : Fin 4} {p : EuclideanSpace ℝ (Fin 2)}
    (hfix : fourCornerCantorIFS i p = p) :
    p ∈ ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_fourCornerCantorIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← range_euclideanCodingMap_eq_attractor isContractingSimilarity_fourCornerCantorIFS]
  refine ⟨fun _ ↦ i, ?_⟩
  have hconst : ∀ n : ℕ, wordMap fourCornerCantorIFS (seqRestrict (fun _ ↦ i) n) p = p := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton, hfix, ih]
  have ht := tendsto_wordMap_euclideanCodingMap isContractingSimilarity_fourCornerCantorIFS
    (fun _ ↦ i) p
  simp_rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The four-corner Cantor dust is not contained in any affine line in $\mathbb{R}^2$. -/
theorem not_subset_hyperplane_fourCornerCantorIFS
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hP : EuclideanSchmidtGame.IsCodimOneHyperplane P) :
    ¬ ((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_fourCornerCantorIFS).attractor :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨u, c, hu, rfl⟩ := hP.exists_unit_normal
  intro hsub
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp₀ := mem_attractor_of_fixed_fourCorner (i := 0) (p := p₀)
    (by ext k; fin_cases k <;> simp [fourCornerCantorIFS_apply, p₀])
  have hp₁ := mem_attractor_of_fixed_fourCorner (i := 1) (p := p₁)
    (by ext k; fin_cases k <;> simp [fourCornerCantorIFS_apply, p₁]; norm_num)
  have hp₂ := mem_attractor_of_fixed_fourCorner (i := 2) (p := p₂)
    (by ext k; fin_cases k <;> simp [fourCornerCantorIFS_apply, p₂]; norm_num)
  have hc0 : c = 0 := by
    simpa [p₀] using ((EuclideanSchmidtGame.mem_hyperplaneOfNormal_iff hu c p₀).mp (hsub hp₀)).symm
  have hu0 : u 0 = 0 := by
    have h1 := (EuclideanSchmidtGame.mem_hyperplaneOfNormal_iff hu c p₁).mp (hsub hp₁)
    rw [hc0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
    simpa [p₁] using h1
  have hu1 : u 1 = 0 := by
    have h2 := (EuclideanSchmidtGame.mem_hyperplaneOfNormal_iff hu c p₂).mp (hsub hp₂)
    rw [hc0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h2
    simpa [p₂] using h2
  have hu_zero : u = 0 := by ext k; fin_cases k <;> assumption
  rw [hu_zero, norm_zero] at hu; norm_num at hu

/-- Exact similarity dimension $\log 4 / \log 3$ of `Dynamics.fourCornerCantorRatio`. -/
theorem similarityDim_fourCornerCantorRatio :
    similarityDim fourCornerCantorRatio = Real.log 4 / Real.log 3 := by
  rw [fourCornerCantorRatio_def, similarityDim_const (by norm_num) (by norm_num)]
  simp [Real.log_inv]

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}(K) = \log 4 / \log 3$ of the four-corner Cantor
dust. -/
theorem dimH_fourCornerCantorIFS_attractor :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_fourCornerCantorIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal (Real.log 4 / Real.log 3) := by
  rw [dimH_attractor_eq_similarityDim_of_satisfiesOSC_euclidean
    isContractingSimilarity_fourCornerCantorIFS satisfiesOSC_fourCornerCantorIFS,
    similarityDim_fourCornerCantorRatio]

/-- Every affine line in $\mathbb{R}^2$ intersects the four-corner Cantor dust in a set of zero
$(\log 4 / \log 3)$-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_fourCornerCantorIFS_inter_hyperplane_eq_zero
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSchmidtGame.IsCodimOneHyperplane P) :
    μH[Real.log 4 / Real.log 3]
      (((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_fourCornerCantorIFS).attractor :
        Set (EuclideanSpace ℝ (Fin 2))) ∩ (P : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [← similarityDim_fourCornerCantorRatio]
  exact hausdorffMeasure_attractor_inter_hyperplane_eq_zero
    isContractingSimilarity_fourCornerCantorIFS satisfiesOSC_fourCornerCantorIFS
    not_subset_hyperplane_fourCornerCantorIFS hP

end FourCornerWitness

end Dynamics
