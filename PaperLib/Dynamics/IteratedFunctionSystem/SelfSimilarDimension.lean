module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.Coincidence
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Self-Similar Dimension, Open Set Condition Separation, and Moran's Formula

This module establishes the upper box-counting dimension bound for arbitrary contracting-similarity
iterated function systems (IFS) in complete metric spaces, derives the Open Set Condition from
pairwise disjoint attractor pieces, specializes the Hutchinson–Moran dimension theorem in Euclidean
space $\mathbb{R}^d$ under the Open Set Condition to `DimensionBounds.Coincidence`, and provides
positive and negative witnesses on $\mathbb{R}^1$:
1. **Unconditional upper box dimension bound**: `Dynamics.upperBoxDim_attractor_le_similarityDim`
   proves $\overline{\dim}_{\mathrm{B}}(F) \le \mathrm{similarityDim}(c)$ for the attractor $F$ of
   any finite nonempty family of contracting similarities in a complete metric space, without any
   separation condition.
2. **Disjoint attractor pieces imply OSC**: `Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor`
   proves that if the branch images $w_i(F)$ of the attractor are pairwise disjoint, then $w$
   satisfies `Dynamics.SatisfiesOSC` via a sufficiently small open metric thickening of $F$.
3. **Moran's dimension theorem under OSC**:
   `Dynamics.similarityDim_le_dimH_attractor_of_satisfiesOSC` proves
   $\mathrm{similarityDim}(c) \le \dim_{\mathrm{H}}(F)$ in `EuclideanSpace ℝ (Fin d)` under
   `Dynamics.SatisfiesOSC`, and deduces equality of Hausdorff, lower box-counting, and upper
   box-counting dimensions with the similarity dimension in
   `Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC`,
   `Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`, and
   `Dynamics.lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`.
4. **Euclidean witnesses**: `Dynamics.cantorEuclideanIFS` exhibits the middle-third Cantor IFS on
   `EuclideanSpace ℝ (Fin 1)` satisfying `Dynamics.SatisfiesOSC` with Hausdorff dimension
   $\log 2 / \log 3$, while `Dynamics.overlapEuclideanIFS` exhibits an overlapping IFS on
   `EuclideanSpace ℝ (Fin 1)` whose attractor has Hausdorff dimension strictly less than its
   similarity dimension $\log 2 / \log(3/2)$, showing that the Open Set Condition fails.

## Main declarations

- `Dynamics.upperBoxDim_attractor_le_similarityDim`: unconditional upper box-counting dimension
  bound $\overline{\dim}_{\mathrm{B}}(F) \le \mathrm{similarityDim}(c)$ on complete metric spaces.
- `Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor`: Open Set Condition from pairwise
  disjoint branch images $w_i(F)$ of the attractor.
- `Dynamics.similarityDim_le_dimH_attractor_of_satisfiesOSC`: Moran's lower bound
  $\mathrm{similarityDim}(c) \le \dim_{\mathrm{H}}(F)$ in `EuclideanSpace ℝ (Fin d)` under OSC.
- `Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC`,
  `Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`,
  `Dynamics.lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC`: coincidence of Hausdorff,
  upper box-counting, and lower box-counting dimensions with similarity dimension under OSC.
- `Dynamics.cantorEuclideanIFS`, `Dynamics.isContractingSimilarity_cantorEuclideanIFS`,
  `Dynamics.satisfiesOSC_cantorEuclideanIFS`, `Dynamics.dimH_attractor_cantorEuclideanIFS`:
  positive middle-third Cantor witness on `EuclideanSpace ℝ (Fin 1)`.
- `Dynamics.overlapEuclideanIFS`, `Dynamics.isContractingSimilarity_overlapEuclideanIFS`,
  `Dynamics.dimH_attractor_overlapEuclideanIFS_lt_similarityDim`,
  `Dynamics.not_satisfiesOSC_overlapEuclideanIFS`: negative overlapping witness on
  `EuclideanSpace ℝ (Fin 1)`.

## References

- J. E. Hutchinson, *Fractals and Self Similarity*, Indiana Univ. Math. J. **30** (1981), no. 5,
  713–747. `doi:10.1512/iumj.1981.30.30055`.
- P. A. P. Moran, *Additive functions of intervals and Hausdorff measure*, Math. Proc. Cambridge
  Philos. Soc. **42** (1946), 15–23. `doi:10.1017/s0305004100022684`.
- A. Schief, *Separation properties for self-similar sets*, Proc. Amer. Math. Soc. **122**
  (1994), no. 1, 111–115. `doi:10.1090/s0002-9939-1994-1191872-1`.
- G. A. Edgar, *Measure, Topology, and Fractal Geometry*, Undergrad. Texts Math., Springer, 1990.
  `doi:10.1007/978-1-4757-4134-6`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., John
  Wiley & Sons, 2003. `doi:10.1002/0470013850`.
* Alamgir Hossain, *Study of attractors and fractal functions on the product spaces and
  Dimensional aspects*, arXiv:2603.12890 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

namespace Dynamics

/-! ### Section 1: Unconditional Upper Box Dimension Bound -/

section UpperBoxBound

/-- **Unconditional Upper Box-Counting Dimension Bound**: for any finite nonempty family of
contracting similarities $w : \iota \to X \to X$ with ratios $c_i \in (0, 1)$ on a nonempty
complete metric space $X$, the upper box-counting dimension of the Hutchinson–Barnsley attractor $F$
satisfies $\overline{\dim}_{\mathrm{B}}(F) \le \mathrm{similarityDim}(c)$ without any separation
assumption. -/
theorem upperBoxDim_attractor_le_similarityDim {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i)) :
    Metric.upperBoxDim
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (similarityDim c) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set X := (hhyp.attractor : Set X)
  have hF_sub : F ⊆ ⋃ i : ι, w i '' F := by
    dsimp only [F]; rw [hhyp.attractor_eq]
    exact (iUnion_image_attractor hhyp.isHyperbolicIFS).symm.subset
  exact upperBoxDim_le_similarityDim_of_subset_iUnion_image
    (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    (fun i ↦ (hsim i).lipschitzWith) hhyp.attractor.isCompact.isBounded hF_sub

end UpperBoxBound

/-! ### Section 2: Pairwise Disjoint Attractor Pieces Imply Open Set Condition -/

section DisjointAttractorOSC

/-- If the branch images $w_i(F)$ of the attractor $F$ of a finite nonempty hyperbolic IFS
`Dynamics.IsHyperbolicIFSWith r w` on a nonempty complete metric space are pairwise disjoint, then
$w$ satisfies the Open Set Condition `Dynamics.SatisfiesOSC`. -/
theorem satisfiesOSC_of_pairwise_disjoint_attractor {ι X : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w)
    (hdisj : Pairwise fun i j : ι ↦
      Disjoint (w i '' (hr.attractor : Set X)) (w j '' (hr.attractor : Set X))) :
    SatisfiesOSC w := by
  cases nonempty_fintype ι
  classical
  let F : Set X := (hr.attractor : Set X)
  have hF_comp : IsCompact F := hr.attractor.isCompact
  have hF_ne : F.Nonempty := hr.attractor.nonempty
  have hF_bdd : Bornology.IsBounded F := hF_comp.isBounded
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ w p.1 '' F, ∀ b ∈ w p.2 '' F, δ ≤ dist a b := by
    intro p hp
    have hKc : ∀ i : ι, IsCompact (w i '' F) := fun i ↦ hF_comp.image (hr.continuous i)
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := ((hKc p.1).prod (hKc p.2)).exists_isMinOn
      ((hF_ne.image _).prod (hF_ne.image _)) continuous_dist.continuousOn
    exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦ Set.disjoint_left.mp (hdisj hp) ha₀ (h ▸ hb₀),
      fun a ha b hb ↦ hmin (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hδmin_ex : ∃ δmin : ℝ, 0 < δmin ∧
      ∀ i j : ι, i ≠ j → ∀ a ∈ w i '' F, ∀ b ∈ w j '' F, δmin ≤ dist a b := by
    by_cases hS : S.Nonempty
    · choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦
        hpair p.val (Finset.mem_filter.mp p.property).2
      refine ⟨S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) δ,
        (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p, fun i j hij a ha b hb ↦ ?_⟩
      have hpS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact (Finset.inf'_le δ (Finset.mem_attach S ⟨(i, j), hpS⟩)).trans
        (hδ_le ⟨(i, j), hpS⟩ a ha b hb)
    · refine ⟨1, zero_lt_one, fun i j hij _ _ _ _ ↦ ?_⟩
      exact (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩).elim
  obtain ⟨δmin, hδmin0, hδmin_le⟩ := hδmin_ex
  let δ : ℝ := δmin / 3
  have hδ0 : 0 < δ := by positivity
  let U : Set X := Metric.thickening δ F
  refine ⟨U, Metric.isOpen_thickening, hF_bdd.thickening,
    hF_ne.mono (Metric.self_subset_thickening hδ0 F), ?_, ?_⟩
  · intro i
    rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨a, haF, hxa⟩ := Metric.mem_thickening_iff.mp hxU
    rw [Metric.mem_thickening_iff]
    refine ⟨w i a, ?_, ?_⟩
    · dsimp only [F] at haF ⊢
      rw [hr.attractor_eq] at haF ⊢
      exact image_attractor_subset hr.isHyperbolicIFS i (mem_image_of_mem _ haF)
    · calc dist (w i x) (w i a) ≤ (r : ℝ) * dist x a := hr.dist_le_mul i x a
        _ ≤ 1 * dist x a :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hr.lt_one.le) dist_nonneg
        _ < δ := by linarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    obtain ⟨a, haF, hxa⟩ := Metric.mem_thickening_iff.mp hxU
    obtain ⟨b, hbF, hyb⟩ := Metric.mem_thickening_iff.mp hyU
    have h1 : dist (w i a) (w i x) ≤ (r : ℝ) * dist a x := hr.dist_le_mul i a x
    have h2 : dist (w j y) (w j b) ≤ (r : ℝ) * dist y b := hr.dist_le_mul j y b
    have hr1 : (r : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hr.lt_one.le
    have hxa' : dist a x < δ := by simpa [dist_comm] using hxa
    have htri : dist (w i a) (w j b) ≤ dist (w i a) (w i x) + dist (w j y) (w j b) := by
      rw [← hxy]; exact dist_triangle _ _ _
    have hsep := hδmin_le i j hij (w i a) (mem_image_of_mem _ haF) (w j b) (mem_image_of_mem _ hbF)
    have hbd1 : (r : ℝ) * dist a x ≤ dist a x :=
      mul_le_of_le_one_left dist_nonneg hr1
    have hbd2 : (r : ℝ) * dist y b ≤ dist y b :=
      mul_le_of_le_one_left dist_nonneg hr1
    dsimp only [δ] at hxa' hyb
    linarith

end DisjointAttractorOSC

/-! ### Section 3: Moran's Theorem in Euclidean Space under the Open Set Condition -/

section MoranTheorem

/-- **Moran's Theorem (Lower Bound under OSC)**: for any finite nonempty family of contracting
similarities $w : \iota \to \mathbb{R}^d \to \mathbb{R}^d$ with ratios $c_i \in (0, 1)$ satisfying
the Open Set Condition `Dynamics.SatisfiesOSC`, the Hausdorff dimension of the attractor $F$ is at
least $\mathrm{similarityDim}(c)$. -/
theorem similarityDim_le_dimH_attractor_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    ENNReal.ofReal (similarityDim c) ≤
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  have hF_eq : (⋃ i : ι, w i '' F) = F := by
    dsimp only [F]; rw [hhyp.attractor_eq]; exact iUnion_image_attractor hhyp.isHyperbolicIFS
  exact (dimensions_eq_similarityDim_of_satisfiesOSC_inner
    hsim hhyp.attractor.isCompact hhyp.attractor.nonempty hF_eq hosc).2.1.ge

/-- **Moran's Hausdorff Dimension Formula**: under the Open Set Condition `Dynamics.SatisfiesOSC`,
the Hausdorff dimension of the attractor of a finite nonempty contracting-similarity IFS on
`EuclideanSpace ℝ (Fin d)` equals `ENNReal.ofReal (similarityDim c)`. -/
theorem dimH_attractor_eq_similarityDim_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (similarityDim c) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  have hF_eq : (⋃ i : ι, w i '' F) = F := by
    dsimp only [F]; rw [hhyp.attractor_eq]; exact iUnion_image_attractor hhyp.isHyperbolicIFS
  exact (dimensions_eq_similarityDim_of_satisfiesOSC_inner
    hsim hhyp.attractor.isCompact hhyp.attractor.nonempty hF_eq hosc).2.1

/-- **Moran's Upper Box-Counting Dimension Formula**: under `Dynamics.SatisfiesOSC`, the upper
box-counting dimension of the attractor of a finite nonempty contracting-similarity IFS on
`EuclideanSpace ℝ (Fin d)` equals `ENNReal.ofReal (similarityDim c)`. -/
theorem upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    Metric.upperBoxDim ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (similarityDim c) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))
  have hF_eq : (⋃ i : ι, w i '' F) = F := by
    dsimp only [F]; rw [hhyp.attractor_eq]; exact iUnion_image_attractor hhyp.isHyperbolicIFS
  exact (dimensions_eq_similarityDim_of_satisfiesOSC_inner
    hsim hhyp.attractor.isCompact hhyp.attractor.nonempty hF_eq hosc).2.2.2

/-- **Moran's Lower Box-Counting Dimension Formula**: under `Dynamics.SatisfiesOSC`, the lower
box-counting dimension of the attractor of a finite nonempty contracting-similarity IFS on
`EuclideanSpace ℝ (Fin d)` equals `ENNReal.ofReal (similarityDim c)`. -/
theorem lowerBoxDim_attractor_eq_similarityDim_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (c i) (w i))
    (hosc : SatisfiesOSC w) :
    Metric.lowerBoxDim ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (similarityDim c) := by
  let F := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
    Set (EuclideanSpace ℝ (Fin d)))
  exact le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim F).trans
      (upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC hsim hosc).le)
    ((dimH_attractor_eq_similarityDim_of_satisfiesOSC hsim hosc).symm.trans_le
      (Metric.dimH_le_lowerBoxDim F))

end MoranTheorem

/-! ### Section 4: Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section EuclideanWitnesses

/-- The middle-third Cantor iterated function system on `EuclideanSpace ℝ (Fin 1)`, given by
$w_0(x) = \frac{1}{3} x$ and $w_1(x) = \frac{1}{3} x + \frac{2}{3} e_0$. -/
@[expose]
noncomputable def cantorEuclideanIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i x ↦ (1 / 3 : ℝ) • x +
    if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (2 / 3 : ℝ)

/-- Definitional equality for `Dynamics.cantorEuclideanIFS`. -/
lemma cantorEuclideanIFS_def :
    cantorEuclideanIFS = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      (1 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (2 / 3 : ℝ) :=
  rfl

/-- Pointwise evaluation of `Dynamics.cantorEuclideanIFS`. -/
@[simp, grind =]
lemma cantorEuclideanIFS_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    cantorEuclideanIFS i x =
      (1 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (2 / 3 : ℝ) :=
  rfl

/-- Each branch of `Dynamics.cantorEuclideanIFS` is a contracting similarity of ratio $1/3$. -/
theorem isContractingSimilarity_cantorEuclideanIFS (i : Fin 2) :
    IsContractingSimilarity (1 / 3) (cantorEuclideanIFS i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [cantorEuclideanIFS_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- Positive witness: `Dynamics.cantorEuclideanIFS` satisfies the Open Set Condition on
`EuclideanSpace ℝ (Fin 1)` via the open unit interval $U = \{x : 0 < x_0 < 1\}$. -/
theorem satisfiesOSC_cantorEuclideanIFS : SatisfiesOSC cantorEuclideanIFS := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (fun _ : Fin 1 ↦ ℝ) 0)).inter
      (isOpen_lt (PiLp.continuous_apply (p := 2) (fun _ : Fin 1 ↦ ℝ) 0) continuous_const)
  have hU_bdd : Bornology.IsBounded U := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
  have hcoord : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
      (cantorEuclideanIFS i x) 0 = (1 / 3 : ℝ) * x 0 + if i = 0 then 0 else 2 / 3 := by
    intro i x
    simp only [cantorEuclideanIFS_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  refine ⟨U, hU_open, hU_bdd,
    ⟨EuclideanSpace.single 0 (1 / 2), by simp [U]; norm_num⟩, ?_, ?_⟩
  · intro i
    rintro _ ⟨x, hxU, rfl⟩
    have hx0 : 0 < x 0 ∧ x 0 < 1 := hxU
    suffices 0 < (cantorEuclideanIFS i x) 0 ∧ (cantorEuclideanIFS i x) 0 < 1 from this
    rw [hcoord]
    fin_cases i <;> simp <;> constructor <;> linarith [hx0.1, hx0.2]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    have hx0 : 0 < x 0 ∧ x 0 < 1 := hxU
    have hy0 : 0 < y 0 ∧ y 0 < 1 := hyU
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxy
    rw [hcoord, hcoord] at h0
    fin_cases i <;> fin_cases j <;> simp at h0
    · exact hij rfl
    · linarith [hx0.2, hy0.1]
    · linarith [hx0.1, hy0.2]
    · exact hij rfl

/-- Positive witness: the Hausdorff dimension of the middle-third Cantor attractor on
`EuclideanSpace ℝ (Fin 1)` is $\log 2 / \log 3$. -/
theorem dimH_attractor_cantorEuclideanIFS :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_cantorEuclideanIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 1))) =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [dimH_attractor_eq_similarityDim_of_satisfiesOSC
      isContractingSimilarity_cantorEuclideanIFS satisfiesOSC_cantorEuclideanIFS,
    similarityDim_const (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  congr 1
  have hlog : -Real.log (1 / 3 : ℝ) = Real.log 3 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog, Fintype.card_fin, Nat.cast_ofNat]

/-- Overlapping two-branch affine similarity IFS on `EuclideanSpace ℝ (Fin 1)` with contraction
ratio $2/3$, given by $w_0(x) = \frac{2}{3} x$ and $w_1(x) = \frac{2}{3} x + \frac{1}{3} e_0$. -/
@[expose]
noncomputable def overlapEuclideanIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i x ↦ (2 / 3 : ℝ) • x +
    if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ)

/-- Definitional equality for `Dynamics.overlapEuclideanIFS`. -/
lemma overlapEuclideanIFS_def :
    overlapEuclideanIFS = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      (2 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ) :=
  rfl

/-- Pointwise evaluation of `Dynamics.overlapEuclideanIFS`. -/
@[simp, grind =]
lemma overlapEuclideanIFS_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    overlapEuclideanIFS i x =
      (2 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ) :=
  rfl

/-- Each branch of `Dynamics.overlapEuclideanIFS` is a contracting similarity of ratio $2/3$. -/
theorem isContractingSimilarity_overlapEuclideanIFS (i : Fin 2) :
    IsContractingSimilarity (2 / 3) (overlapEuclideanIFS i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [overlapEuclideanIFS_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]

/-- Negative witness: for the overlapping IFS `Dynamics.overlapEuclideanIFS` on
`EuclideanSpace ℝ (Fin 1)`, the Hausdorff dimension of the attractor is at most $1$ and strictly
less than its similarity dimension $\log 2 / \log(3/2)$. -/
theorem dimH_attractor_overlapEuclideanIFS_lt_similarityDim :
    dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_overlapEuclideanIFS).attractor :
      Set (EuclideanSpace ℝ (Fin 1))) <
      ENNReal.ofReal (similarityDim fun _ : Fin 2 ↦ (2 / 3 : ℝ)) := by
  have hdim_le :
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_overlapEuclideanIFS).attractor :
        Set (EuclideanSpace ℝ (Fin 1))) ≤ 1 := by
    calc dimH _ ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
        Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin 1))
      _ = 1 := by norm_cast; exact finrank_euclideanSpace_fin
  have hsim_eq :
      similarityDim (fun _ : Fin 2 ↦ (2 / 3 : ℝ)) = Real.log 2 / Real.log (3 / 2) := by
    rw [similarityDim_const (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
    have hlog : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2) := by
      rw [← Real.log_inv (2 / 3 : ℝ), inv_div]
    rw [hlog, Fintype.card_fin, Nat.cast_ofNat]
  have hgt_one : (1 : ℝ) < Real.log 2 / Real.log (3 / 2) := by
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [hsim_eq]
  exact hdim_le.trans_lt
    (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt_one)

/-- Negative witness: `Dynamics.overlapEuclideanIFS` fails the Open Set Condition on
`EuclideanSpace ℝ (Fin 1)` because Moran's dimension formula is strictly violated. -/
theorem not_satisfiesOSC_overlapEuclideanIFS : ¬ SatisfiesOSC overlapEuclideanIFS :=
  fun hosc ↦ dimH_attractor_overlapEuclideanIFS_lt_similarityDim.not_ge
    (similarityDim_le_dimH_attractor_of_satisfiesOSC
      isContractingSimilarity_overlapEuclideanIFS hosc)

end EuclideanWitnesses

end Dynamics
