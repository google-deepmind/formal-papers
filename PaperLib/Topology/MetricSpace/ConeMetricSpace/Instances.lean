module

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Infinite-Dimensional Banach-Space Cone Metric Models on `C(K, ℝ)` and `ℓ²(ℕ)`

This module constructs and analyzes two canonical Banach-space cone metric models that separate
cone normality from cone solidity in infinite dimensions:

1. **Continuous-function Banach model (`C(K, ℝ)`)**: the pointwise nonnegative cone
   `PaperLib.ConeMetric.posConeContinuousMap K` and pointwise absolute-difference cone metric
   `PaperLib.ConeMetric.absSubContinuousMap` on $C(K, \mathbb{R})$. When $K$ is compact, the cone
   is normal and symmetrically normal with constant $1$, its topological interior consists of the
   strictly positive continuous functions $\{f \in C(K, \mathbb{R}) : \forall t \in K,\; 0 < f(t)\}$
   (hence is nonempty, witnessed by positive constants), and when $K$ is also nonempty it is a
   genuine Huang–Zhang cone whose sequential convergence, Cauchyness, boundedness, and completeness
   coincide with the supremum-norm Banach topology (and $C([0, 1], \mathbb{R})$ is
   infinite-dimensional).
2. **Square-summable sequence Hilbert model (`lp (fun _ : ℕ ↦ ℝ) 2`)**: the coordinatewise
   nonnegative cone `PaperLib.ConeMetric.posConeLpTwo` and coordinatewise absolute-difference cone
   metric `PaperLib.ConeMetric.absSubLpTwo` on $\ell^2(\mathbb{N})$. Here $\ell^2(\mathbb{N})$ is
   an infinite-dimensional real Banach space, `posConeLpTwo` is a cone that is both normal and
   symmetrically normal with constant $1$, and `‖absSubLpTwo u v‖ = ‖u - v‖`, yet coordinate decay
   forces `interior posConeLpTwo = ∅`, collapsing the interior relation `coneLl` to the empty
   relation so every sequence vacuously cone-converges to every point and no sequence is
   cone-bounded.

## Main definitions

- `PaperLib.ConeMetric.posConeContinuousMap`, `PaperLib.ConeMetric.absSubContinuousMap`:
  the pointwise nonnegative cone and pointwise absolute-difference map on $C(K, \mathbb{R})$.
- `PaperLib.ConeMetric.posConeLpTwo`, `PaperLib.ConeMetric.absSubLpTwo`:
  the coordinatewise nonnegative cone and coordinatewise absolute-difference map on
  $\ell^2(\mathbb{N})$.

## Main results

- `PaperLib.ConeMetric.norm_absSubContinuousMap`, `PaperLib.ConeMetric.isCone_posConeContinuousMap`,
  `PaperLib.ConeMetric.mem_interior_posConeContinuousMap_iff`,
  `PaperLib.ConeMetric.interior_posConeContinuousMap_eq`,
  `PaperLib.ConeMetric.coneLl_posConeContinuousMap_iff`,
  `PaperLib.ConeMetric.const_mem_interior_posConeContinuousMap`,
  `PaperLib.ConeMetric.interior_posConeContinuousMap_nonempty`: interior geometry and norm identity
  on $C(K, \mathbb{R})$.
- `PaperLib.ConeMetric.isNormalConeWith_posConeContinuousMap`,
  `PaperLib.ConeMetric.isNormalCone_posConeContinuousMap`,
  `PaperLib.ConeMetric.isSymmetricNormalWith_posConeContinuousMap`,
  `PaperLib.ConeMetric.isConeMetric_absSubContinuousMap`,
  `PaperLib.ConeMetric.convergesTo_absSubContinuousMap_iff`,
  `PaperLib.ConeMetric.isCauchySeq_absSubContinuousMap_iff`,
  `PaperLib.ConeMetric.isBoundedSeq_absSubContinuousMap_iff`,
  `PaperLib.ConeMetric.isComplete_absSubContinuousMap`,
  `PaperLib.ConeMetric.not_finiteDimensional_continuousMap_unitInterval`: normality, symmetric
  normality, cone metric structure, topological equivalence, completeness, and
  infinite-dimensionality on $C(K, \mathbb{R})$.
- `PaperLib.ConeMetric.norm_absSubLpTwo`, `PaperLib.ConeMetric.not_finiteDimensional_lpTwo`,
  `PaperLib.ConeMetric.isCone_posConeLpTwo`,
  `PaperLib.ConeMetric.isNormalConeWith_posConeLpTwo`,
  `PaperLib.ConeMetric.isNormalCone_posConeLpTwo`,
  `PaperLib.ConeMetric.isSymmetricNormalWith_posConeLpTwo`,
  `PaperLib.ConeMetric.isConeMetric_absSubLpTwo`: cone metric, normality, and
  infinite-dimensionality on $\ell^2(\mathbb{N})$.
- `PaperLib.ConeMetric.interior_posConeLpTwo_eq_empty`,
  `PaperLib.ConeMetric.not_nonempty_interior_posConeLpTwo`,
  `PaperLib.ConeMetric.not_coneLl_posConeLpTwo`, `PaperLib.ConeMetric.convergesTo_posConeLpTwo`,
  `PaperLib.ConeMetric.exists_convergesTo_ne_absSubLpTwo`,
  `PaperLib.ConeMetric.not_isBoundedSeq_posConeLpTwo`: empty interior of the $\ell^2(\mathbb{N})$
  cone and vacuous sequential behavior demonstrating independence of normality and solidity.

## References

- L.-G. Huang and X. Zhang, *Cone metric spaces and fixed point theorems of contractive mappings*,
  J. Math. Anal. Appl. **332** (2007), 1468–1476, doi:10.1016/j.jmaa.2005.03.087.
- Sh. Rezapour and R. H. Haghi, *Some notes on the paper "Cone metric spaces and fixed point
  theorems of contractive mappings"*, J. Math. Anal. Appl. **345** (2008), 719–724,
  doi:10.1016/j.jmaa.2008.04.049.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer-Verlag, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- W. Rudin, *Functional Analysis*, McGraw-Hill, New York, 1991, ISBN 978-0-07-054236-5.
* Rahul Mondal, *Rough Cauchy Sequences in a Cone Metric Space*, arXiv:2107.11343 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology ENNReal

namespace PaperLib.ConeMetric

/-! ### Continuous-Function Banach Space Model `C(K, ℝ)` -/

section ContinuousMapTopological

/-- The pointwise nonnegative cone $\{f \in C(K, \mathbb{R}) : \forall t \in K,\; 0 \le f(t)\}$
in the space of continuous real-valued functions on a topological space $K$. -/
@[expose]
def posConeContinuousMap (K : Type*) [TopologicalSpace K] : Set C(K, ℝ) :=
  {f | ∀ t : K, 0 ≤ f t}

lemma posConeContinuousMap_def (K : Type*) [TopologicalSpace K] :
    posConeContinuousMap K = {f | ∀ t : K, 0 ≤ f t} := rfl

@[grind =]
lemma mem_posConeContinuousMap_iff {K : Type*} [TopologicalSpace K] {f : C(K, ℝ)} :
    f ∈ posConeContinuousMap K ↔ ∀ t : K, 0 ≤ f t := Iff.rfl

variable {K : Type*} [TopologicalSpace K]

/-- On $C(K, \mathbb{R})$, the cone partial order induced by `posConeContinuousMap K` coincides
with the pointwise inequality $\forall t \in K,\; f(t) \le g(t)$. -/
theorem coneLe_posConeContinuousMap_iff {f g : C(K, ℝ)} :
    coneLe (posConeContinuousMap K) f g ↔ ∀ t : K, f t ≤ g t := by
  simp only [coneLe_iff, mem_posConeContinuousMap_iff, sub_apply, sub_nonneg]

/-- Pointwise absolute-difference map $d_{C(K)}(f, g)(t) = |f(t) - g(t)|$ on $C(K, \mathbb{R})$. -/
@[expose]
noncomputable def absSubContinuousMap (f g : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun t ↦ |f t - g t|, (f.continuous.sub g.continuous).abs⟩

lemma absSubContinuousMap_def (f g : C(K, ℝ)) :
    absSubContinuousMap f g = ⟨fun t ↦ |f t - g t|, (f.continuous.sub g.continuous).abs⟩ := rfl

@[simp, grind =]
lemma absSubContinuousMap_apply (f g : C(K, ℝ)) (t : K) :
    absSubContinuousMap f g t = |f t - g t| := rfl

/-- Self-distance vanishes identically under `absSubContinuousMap`. -/
@[simp]
theorem absSubContinuousMap_self (f : C(K, ℝ)) : absSubContinuousMap f f = 0 := by
  ext t
  simp

/-- Symmetry of `absSubContinuousMap`. -/
theorem absSubContinuousMap_comm (f g : C(K, ℝ)) :
    absSubContinuousMap f g = absSubContinuousMap g f := by
  ext t
  exact abs_sub_comm (f t) (g t)

/-- The pointwise absolute-difference map `absSubContinuousMap` equips $C(K, \mathbb{R})$ with a
cone metric over `posConeContinuousMap K`. -/
theorem isConeMetric_absSubContinuousMap :
    IsConeMetric (posConeContinuousMap K) (absSubContinuousMap (K := K)) := by
  rw [isConeMetric_iff]
  refine ⟨fun f g ↦ ?_, fun f g ↦ ?_, absSubContinuousMap_comm, fun f g h ↦ ?_⟩
  · rw [coneLe_zero_left, mem_posConeContinuousMap_iff]
    intro t
    exact abs_nonneg (f t - g t)
  · refine ⟨fun hfg ↦ ?_, fun hfg ↦ hfg ▸ absSubContinuousMap_self f⟩
    ext t
    exact sub_eq_zero.mp (abs_eq_zero.mp (DFunLike.congr_fun hfg t))
  · rw [coneLe_posConeContinuousMap_iff]
    intro t
    simp only [absSubContinuousMap_apply, add_apply]
    exact abs_sub_le (f t) (h t) (g t)

end ContinuousMapTopological

section ContinuousMapCompact

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- On a compact space $K$, the supremum norm of `absSubContinuousMap f g` equals $\|f - g\|$. -/
theorem norm_absSubContinuousMap (f g : C(K, ℝ)) : ‖absSubContinuousMap f g‖ = ‖f - g‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ ?_
  simp only [absSubContinuousMap_apply, sub_apply, Real.norm_eq_abs, abs_abs]

/-- On a nonempty compact space $K$, the pointwise nonnegative cone `posConeContinuousMap K` is a
Huang–Zhang cone in the Banach space $C(K, \mathbb{R})$. -/
theorem isCone_posConeContinuousMap [Nonempty K] : IsCone (posConeContinuousMap K) := by
  rw [isCone_iff]
  refine ⟨?_, ⟨0, fun _ ↦ le_rfl⟩, ?_, ?_, ?_⟩
  · have heq : posConeContinuousMap K = ⋂ t : K, (fun f : C(K, ℝ) ↦ f t) ⁻¹' Set.Ici 0 := by
      ext f
      simp only [mem_posConeContinuousMap_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_Ici.preimage
      (LipschitzWith.mk_one fun _ _ ↦ ContinuousMap.dist_apply_le_dist t).continuous
  · intro hzero
    have h1 : ContinuousMap.const K (1 : ℝ) ∈ posConeContinuousMap K := fun _ ↦ zero_le_one
    rw [hzero, Set.mem_singleton_iff] at h1
    obtain ⟨t₀⟩ := ‹Nonempty K›
    exact one_ne_zero (DFunLike.congr_fun h1 t₀)
  · intro a b ha hb f hf g hg t
    exact add_nonneg (mul_nonneg ha (hf t)) (mul_nonneg hb (hg t))
  · intro f hf hnf
    ext t
    exact le_antisymm (neg_nonneg.mp (hnf t)) (hf t)

/-- On a compact space $K$, a continuous function $f \in C(K, \mathbb{R})$ lies in the topological
interior of `posConeContinuousMap K` if and only if $0 < f(t)$ for every $t \in K$. -/
theorem mem_interior_posConeContinuousMap_iff {f : C(K, ℝ)} :
    f ∈ interior (posConeContinuousMap K) ↔ ∀ t : K, 0 < f t := by
  constructor
  · intro hf t
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f hf
    let g : C(K, ℝ) := f - ContinuousMap.const K (r / 2)
    have hg_ball : g ∈ ball f r := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        (ContinuousMap.const K (r / 2)).norm_lt_iff hr]
      intro s
      simp only [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hg_mem : g ∈ posConeContinuousMap K := interior_subset (hball hg_ball)
    have hgt : 0 ≤ f t - r / 2 := hg_mem t
    linarith [half_pos hr]
  · intro hf
    rcases isEmpty_or_nonempty K with hK | hK
    · have huniv : posConeContinuousMap K = Set.univ :=
        Set.eq_univ_of_forall fun _ t ↦ (IsEmpty.false t).elim
      simp [huniv]
    · obtain ⟨t₀, -, ht₀⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
      have hm : 0 < f t₀ := hf t₀
      refine mem_interior.mpr ⟨ball f (f t₀), fun g hg t ↦ ?_, isOpen_ball, mem_ball_self hm⟩
      rw [mem_ball, dist_eq_norm, (g - f).norm_lt_iff hm] at hg
      have hgt : |g t - f t| < f t₀ := by
        simpa only [sub_apply, Real.norm_eq_abs] using hg t
      have hmin : f t₀ ≤ f t := ht₀ (Set.mem_univ t)
      linarith [(abs_lt.mp hgt).1]

/-- Explicit set characterization of the interior of `posConeContinuousMap K` on a compact space
$K$. -/
theorem interior_posConeContinuousMap_eq :
    interior (posConeContinuousMap K) = {f : C(K, ℝ) | ∀ t : K, 0 < f t} :=
  Set.ext fun _ ↦ mem_interior_posConeContinuousMap_iff

/-- On a compact space $K$, the strict interior cone relation `coneLl (posConeContinuousMap K) f g`
coincides with the pointwise strict inequality $\forall t \in K,\; f(t) < g(t)$. -/
theorem coneLl_posConeContinuousMap_iff {f g : C(K, ℝ)} :
    coneLl (posConeContinuousMap K) f g ↔ ∀ t : K, f t < g t := by
  simp only [coneLl_iff, mem_interior_posConeContinuousMap_iff, sub_apply, sub_pos]

/-- Every positive constant map belongs to the interior of `posConeContinuousMap K` on a compact
space $K$. -/
theorem const_mem_interior_posConeContinuousMap {c : ℝ} (hc : 0 < c) :
    ContinuousMap.const K c ∈ interior (posConeContinuousMap K) :=
  mem_interior_posConeContinuousMap_iff.mpr fun _ ↦ hc

/-- The constant-one function belongs to the interior of `posConeContinuousMap K` on a compact
space $K$. -/
theorem one_mem_interior_posConeContinuousMap :
    (1 : C(K, ℝ)) ∈ interior (posConeContinuousMap K) :=
  mem_interior_posConeContinuousMap_iff.mpr fun _ ↦ zero_lt_one

/-- On a compact space $K$, the cone `posConeContinuousMap K` has nonempty interior. -/
theorem interior_posConeContinuousMap_nonempty : (interior (posConeContinuousMap K)).Nonempty :=
  ⟨ContinuousMap.const K 1, const_mem_interior_posConeContinuousMap zero_lt_one⟩

/-- On a compact space $K$, `posConeContinuousMap K` is symmetrically normal with constant $1$. -/
theorem isSymmetricNormalWith_posConeContinuousMap :
    IsSymmetricNormalWith (posConeContinuousMap K) 1 := by
  rw [isSymmetricNormalWith_iff]
  intro p c hpc hnpc hc
  rw [coneLe_posConeContinuousMap_iff] at hpc hnpc
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg c)]
  intro t
  rw [Real.norm_eq_abs]
  have habs : |p t| ≤ c t :=
    abs_le.mpr ⟨by linarith [hnpc t, neg_apply p t], hpc t⟩
  exact habs.trans (c.apply_le_norm t)

/-- On a compact space $K$, `posConeContinuousMap K` is normal with constant $1$. -/
theorem isNormalConeWith_posConeContinuousMap : IsNormalConeWith (posConeContinuousMap K) 1 := by
  rw [isNormalConeWith_iff]
  refine ⟨zero_lt_one, fun f g hf hfg ↦ ?_⟩
  rw [coneLe_zero_left, mem_posConeContinuousMap_iff] at hf
  rw [coneLe_posConeContinuousMap_iff] at hfg
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
  intro t
  rw [Real.norm_of_nonneg (hf t)]
  exact (hfg t).trans (g.apply_le_norm t)

/-- On a compact space $K$, `posConeContinuousMap K` is a normal cone. -/
theorem isNormalCone_posConeContinuousMap : IsNormalCone (posConeContinuousMap K) :=
  isNormalCone_iff.mpr ⟨1, isNormalConeWith_posConeContinuousMap⟩

/-- On a nonempty compact space $K$, cone sequential convergence on $(C(K, \mathbb{R}), d_{C(K)})$
coincides with convergence in the supremum-norm topology. -/
theorem convergesTo_absSubContinuousMap_iff [Nonempty K] {u : ℕ → C(K, ℝ)} {f : C(K, ℝ)} :
    ConvergesTo (posConeContinuousMap K) absSubContinuousMap u f ↔ Tendsto u atTop (𝓝 f) := by
  constructor
  · intro hu
    have h0 := tendsto_dist_zero_of_convergesTo isCone_posConeContinuousMap
      interior_posConeContinuousMap_nonempty isConeMetric_absSubContinuousMap
      isNormalConeWith_posConeContinuousMap hu
    have hnorm : Tendsto (fun n ↦ ‖u n - f‖) atTop (𝓝 0) := by
      simpa only [norm_absSubContinuousMap, norm_zero] using h0.norm
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  · intro hu
    rw [convergesTo_iff_ge]
    intro c hc
    have hnorm : Tendsto (fun n ↦ ‖absSubContinuousMap (u n) f‖) atTop (𝓝 0) := by
      simpa only [norm_absSubContinuousMap] using tendsto_iff_norm_sub_tendsto_zero.mp hu
    exact eventually_coneLl_of_tendsto_zero (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm) hc

/-- On a nonempty compact space $K$, cone Cauchy sequences in $(C(K, \mathbb{R}), d_{C(K)})$
coincide with uniform Cauchy sequences (`CauchySeq`). -/
theorem isCauchySeq_absSubContinuousMap_iff [Nonempty K] {u : ℕ → C(K, ℝ)} :
    IsCauchySeq (posConeContinuousMap K) absSubContinuousMap u ↔ CauchySeq u := by
  constructor
  · intro hu
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc : coneLl (posConeContinuousMap K) 0 (ContinuousMap.const K ε) :=
      coneLl_zero_left.mpr (const_mem_interior_posConeContinuousMap hε)
    obtain ⟨m, hm⟩ := isCauchySeq_iff.mp hu (ContinuousMap.const K ε) hc
    refine ⟨m, fun i hi j hj ↦ ContinuousMap.dist_lt_of_nonempty fun t ↦ ?_⟩
    have ht := coneLl_posConeContinuousMap_iff.mp (hm i hi j hj) t
    simpa only [Real.dist_eq, absSubContinuousMap_apply, ContinuousMap.const_apply] using ht
  · intro hu
    rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsub⟩ := exists_norm_lt_imp_sub_mem_interior hε
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp hu δ hδ
    refine ⟨m, fun i hi j hj ↦ coneLl_iff.mpr (hsub (absSubContinuousMap (u i) (u j)) ?_)⟩
    rw [norm_absSubContinuousMap, ← dist_eq_norm]
    exact hm i hi j hj

/-- On a compact space $K$, a sequence in $(C(K, \mathbb{R}), d_{C(K)})$ is cone-bounded if and
only if its pairwise supremum distances are uniformly bounded above. -/
theorem isBoundedSeq_absSubContinuousMap_iff {u : ℕ → C(K, ℝ)} :
    IsBoundedSeq (posConeContinuousMap K) absSubContinuousMap u ↔
      ∃ M : ℝ, ∀ m n : ℕ, ‖u m - u n‖ ≤ M := by
  constructor
  · rintro ⟨g, _, hbound⟩
    refine ⟨‖g‖, fun m n ↦ ?_⟩
    rw [← norm_absSubContinuousMap]
    have hle := isNormalConeWith_posConeContinuousMap.norm_le
      (isConeMetric_absSubContinuousMap.coneLe_zero (u m) (u n))
      (coneLl_imp_coneLe (hbound m n))
    simpa only [one_mul] using hle
  · rintro ⟨M, hM⟩
    let c : ℝ := max M 0 + 1
    have hc : 0 < c := by positivity
    refine ⟨ContinuousMap.const K c, const_mem_interior_posConeContinuousMap hc, fun m n ↦ ?_⟩
    rw [coneLl_posConeContinuousMap_iff]
    intro t
    have hle : |u m t - u n t| ≤ ‖u m - u n‖ := by
      simpa only [sub_apply, Real.norm_eq_abs] using (u m - u n).norm_coe_le_norm t
    have hlt : ‖u m - u n‖ < c := by
      have hm0 : ‖u m - u n‖ ≤ max M 0 := (hM m n).trans (le_max_left M 0)
      linarith
    simpa only [absSubContinuousMap_apply, ContinuousMap.const_apply] using hle.trans_lt hlt

/-- On a nonempty compact space $K$, $(C(K, \mathbb{R}), d_{C(K)})$ is a complete cone metric
space over `posConeContinuousMap K`. -/
theorem isComplete_absSubContinuousMap [Nonempty K] :
    IsComplete (posConeContinuousMap K) (absSubContinuousMap (K := K)) := by
  rw [isComplete_iff]
  intro u hu
  have hcomp : CompleteSpace C(K, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact K ℝ).completeSpace_iff.mpr inferInstance
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (isCauchySeq_absSubContinuousMap_iff.mp hu)
  exact ⟨f, convergesTo_absSubContinuousMap_iff.mpr hf⟩

end ContinuousMapCompact

/-- The Banach space $C([0, 1], \mathbb{R})$ of continuous real-valued functions on the compact unit
interval is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_continuousMap_unitInterval :
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := by
  let a : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ) + 2)
  let mid : ℕ → ℝ := fun n ↦ (a n + b n) / 2
  let rad : ℕ → ℝ := fun n ↦ (b n - a n) / 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
    dsimp only [a, b]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hb_le : ∀ n : ℕ, b n ≤ 1 := fun n ↦ by
    dsimp only [b]
    rw [div_le_one (by positivity)]
    linarith
  have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ half_pos (sub_pos.mpr (hab n))
  let pt : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨mid n, Set.mem_Icc.mpr ⟨by dsimp only [mid]; linarith [ha_pos n, hab n],
      by dsimp only [mid]; linarith [hab n, hb_le n]⟩⟩
  let tent : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun t ↦ max 0 (rad n - |(t : ℝ) - mid n|),
      continuous_const.max (continuous_const.sub (continuous_subtypeVal.sub continuous_const).abs)⟩
  have htent_self : ∀ n : ℕ, tent n (pt n) = rad n := fun n ↦ by
    change max 0 (rad n - |mid n - mid n|) = rad n
    rw [sub_self, abs_zero, sub_zero, max_eq_right (hrad_pos n).le]
  have htent_ne : ∀ {n k : ℕ}, n ≠ k → tent n (pt k) = 0 := by
    intro n k hnk
    change max 0 (rad n - |mid k - mid n|) = 0
    rw [max_eq_left_iff, sub_nonpos]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have hbn_ak : b k < a n := by
        dsimp only [a, b]
        have hcast : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hdiff : rad n ≤ mid n - mid k := by
        dsimp only [rad, mid]
        linarith [hab k]
      have hneg : mid k - mid n ≤ 0 := by linarith [hrad_pos n]
      rw [abs_of_nonpos hneg]
      linarith
    · have hbn_ak : b n < a k := by
        dsimp only [a, b]
        have hcast : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hdiff : rad n ≤ mid k - mid n := by
        dsimp only [rad, mid]
        linarith [hab k]
      exact hdiff.trans (le_abs_self _)
  have hlin : LinearIndependent ℝ tent := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have heval : (∑ n ∈ s, c n • tent n) (pt k) = 0 := by rw [hsum]; rfl
    rw [FunLike.coe_sum, Finset.sum_apply] at heval
    have hsingle : ∑ n ∈ s, (c n • tent n) (pt k) = c k * rad k := by
      rw [Finset.sum_eq_single k]
      · simp only [smul_apply, smul_eq_mul, htent_self]
      · intro n _ hnk
        simp only [smul_apply, smul_eq_mul, htent_ne hnk, mul_zero]
      · intro hnot
        exact (hnot hk).elim
    rw [hsingle] at heval
    exact (mul_eq_zero.mp heval).resolve_right (hrad_pos k).ne'
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite tent hlin

/-! ### Square-Summable Sequence Banach Space Model `lp (fun _ : ℕ ↦ ℝ) 2` -/

/-- The coordinatewise nonnegative cone
$\{u \in \ell^2(\mathbb{N}) : \forall i \in \mathbb{N},\; 0 \le u_i\}$ in the real Hilbert space
$\ell^2(\mathbb{N})$. -/
@[expose]
def posConeLpTwo : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {u | ∀ i : ℕ, 0 ≤ u i}

lemma posConeLpTwo_def : posConeLpTwo = {u | ∀ i : ℕ, 0 ≤ u i} := rfl

@[grind =]
lemma mem_posConeLpTwo_iff {u : lp (fun _ : ℕ ↦ ℝ) 2} :
    u ∈ posConeLpTwo ↔ ∀ i : ℕ, 0 ≤ u i := Iff.rfl

/-- On $\ell^2(\mathbb{N})$, the cone partial order induced by `posConeLpTwo` coincides with the
coordinatewise inequality $\forall i \in \mathbb{N},\; u_i \le v_i$. -/
theorem coneLe_posConeLpTwo_iff {u v : lp (fun _ : ℕ ↦ ℝ) 2} :
    coneLe posConeLpTwo u v ↔ ∀ i : ℕ, u i ≤ v i := by
  simp only [coneLe_iff, mem_posConeLpTwo_iff, FunLike.coe_sub, Pi.sub_apply, sub_nonneg]

/-- Coordinatewise absolute-difference map $d_{\ell^2}(u, v)_i = |u_i - v_i|$ on
$\ell^2(\mathbb{N})$. -/
@[expose]
noncomputable def absSubLpTwo (u v : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun i ↦ |u i - v i|, (lp.memℓp (u - v)).mono' fun i ↦ (norm_norm (u i - v i)).le⟩

lemma absSubLpTwo_def (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    absSubLpTwo u v =
      ⟨fun i ↦ |u i - v i|, (lp.memℓp (u - v)).mono' fun i ↦ (norm_norm (u i - v i)).le⟩ := rfl

@[simp, grind =]
lemma absSubLpTwo_apply (u v : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    absSubLpTwo u v i = |u i - v i| := rfl

/-- Self-distance vanishes identically under `absSubLpTwo`. -/
@[simp]
theorem absSubLpTwo_self (u : lp (fun _ : ℕ ↦ ℝ) 2) : absSubLpTwo u u = 0 := by
  ext i
  simp

/-- Symmetry of `absSubLpTwo`. -/
theorem absSubLpTwo_comm (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    absSubLpTwo u v = absSubLpTwo v u := by
  ext i
  exact abs_sub_comm (u i) (v i)

/-- The $\ell^2$-norm of `absSubLpTwo u v` coincides with $\|u - v\|$. -/
theorem norm_absSubLpTwo (u v : lp (fun _ : ℕ ↦ ℝ) 2) : ‖absSubLpTwo u v‖ = ‖u - v‖ := by
  have heq : absSubLpTwo u v = lp.toNorm (u - v) := by
    ext i
    simp [Real.norm_eq_abs]
  rw [heq, lp.norm_toNorm]

/-- The real Hilbert space $\ell^2(\mathbb{N})$ is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_lpTwo : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let basisSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i (1 : ℝ)
  have hlin : LinearIndependent ℝ basisSeq := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have heval : (∑ i ∈ s, c i • basisSeq i) k = 0 := by rw [hsum]; rfl
    rw [FunLike.coe_sum, Finset.sum_apply] at heval
    have hsingle : ∑ i ∈ s, (c i • basisSeq i) k = c k := by
      rw [Finset.sum_eq_single k]
      · simp [basisSeq]
      · intro i _ hik
        simp [basisSeq, Pi.single_eq_of_ne hik.symm]
      · intro hnot
        exact (hnot hk).elim
    rwa [hsingle] at heval
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite basisSeq hlin

/-- The coordinatewise nonnegative cone `posConeLpTwo` is a Huang–Zhang cone in
$\ell^2(\mathbb{N})$. -/
theorem isCone_posConeLpTwo : IsCone posConeLpTwo := by
  rw [isCone_iff]
  refine ⟨?_, ⟨0, fun _ ↦ le_rfl⟩, ?_, ?_, ?_⟩
  · have heq : posConeLpTwo = ⋂ i : ℕ, (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u i) ⁻¹' Set.Ici 0 := by
      ext u
      simp only [mem_posConeLpTwo_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage (lp.lipschitzWith_one_eval 2 i).continuous
  · intro hzero
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    have he₀ : e₀ ∈ posConeLpTwo := fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · simp [e₀]
      · simp [e₀, Pi.single_eq_of_ne hi]
    rw [hzero, Set.mem_singleton_iff] at he₀
    have h0 : e₀ 0 = (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 := by rw [he₀]
    simp [e₀] at h0
  · intro a b ha hb u hu v hv i
    exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  · intro u hu hnu
    ext i
    exact le_antisymm (neg_nonneg.mp (hnu i)) (hu i)

/-- The cone `posConeLpTwo` in $\ell^2(\mathbb{N})$ is symmetrically normal with constant $1$. -/
theorem isSymmetricNormalWith_posConeLpTwo : IsSymmetricNormalWith posConeLpTwo 1 := by
  rw [isSymmetricNormalWith_iff]
  intro p c hpc hnpc hc
  rw [coneLe_posConeLpTwo_iff] at hpc hnpc
  rw [one_mul]
  refine lp.norm_mono two_ne_zero fun i ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hc i)]
  have hnp : -p i ≤ c i := hnpc i
  exact abs_le.mpr ⟨by linarith, hpc i⟩

/-- The cone `posConeLpTwo` in $\ell^2(\mathbb{N})$ is normal with constant $1$. -/
theorem isNormalConeWith_posConeLpTwo : IsNormalConeWith posConeLpTwo 1 := by
  rw [isNormalConeWith_iff]
  refine ⟨zero_lt_one, fun u v hu huv ↦ ?_⟩
  rw [coneLe_zero_left, mem_posConeLpTwo_iff] at hu
  rw [coneLe_posConeLpTwo_iff] at huv
  rw [one_mul]
  refine lp.norm_mono two_ne_zero fun i ↦ ?_
  rw [Real.norm_of_nonneg (hu i), Real.norm_of_nonneg ((hu i).trans (huv i))]
  exact huv i

/-- The cone `posConeLpTwo` in $\ell^2(\mathbb{N})$ is a normal cone. -/
theorem isNormalCone_posConeLpTwo : IsNormalCone posConeLpTwo :=
  isNormalCone_iff.mpr ⟨1, isNormalConeWith_posConeLpTwo⟩

/-- The coordinatewise absolute-difference map `absSubLpTwo` equips $\ell^2(\mathbb{N})$ with a
cone metric over `posConeLpTwo`. -/
theorem isConeMetric_absSubLpTwo : IsConeMetric posConeLpTwo absSubLpTwo := by
  rw [isConeMetric_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, absSubLpTwo_comm, fun u v w ↦ ?_⟩
  · rw [coneLe_zero_left, mem_posConeLpTwo_iff]
    intro i
    exact abs_nonneg (u i - v i)
  · refine ⟨fun huv ↦ ?_, fun huv ↦ huv ▸ absSubLpTwo_self u⟩
    ext i
    have hi : absSubLpTwo u v i = (0 : lp (fun _ : ℕ ↦ ℝ) 2) i := by rw [huv]
    simpa only [absSubLpTwo_apply, FunLike.coe_zero, Pi.zero_apply, abs_eq_zero, sub_eq_zero]
      using hi
  · rw [coneLe_posConeLpTwo_iff]
    intro i
    simp only [FunLike.coe_add, Pi.add_apply, absSubLpTwo_apply]
    exact abs_sub_le (u i) (w i) (v i)

/-- The coordinatewise nonnegative cone `posConeLpTwo` in $\ell^2(\mathbb{N})$ has empty
topological interior. -/
theorem interior_posConeLpTwo_eq_empty : interior posConeLpTwo = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hex : ∃ i₀ : ℕ, u i₀ < r / 2 := by
    by_contra! hge
    have hrad_pos : 0 < (r / 2) ^ (2 : ℝ≥0∞).toReal := Real.rpow_pos_of_pos (half_pos hr) _
    obtain ⟨N, hN⟩ := exists_nat_gt (‖u‖ ^ (2 : ℝ≥0∞).toReal / (r / 2) ^ (2 : ℝ≥0∞).toReal)
    have hsum_ge :
        (N : ℝ) * (r / 2) ^ (2 : ℝ≥0∞).toReal ≤
          ∑ i ∈ Finset.range N, ‖u i‖ ^ (2 : ℝ≥0∞).toReal := by
      calc (N : ℝ) * (r / 2) ^ (2 : ℝ≥0∞).toReal
          = ∑ _ ∈ Finset.range N, (r / 2) ^ (2 : ℝ≥0∞).toReal := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range N, ‖u i‖ ^ (2 : ℝ≥0∞).toReal := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine Real.rpow_le_rpow (half_pos hr).le ?_ hp.le
              exact (hge i).trans (Real.le_norm_self (u i))
    have hsum_le : ∑ i ∈ Finset.range N, ‖u i‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖u‖ ^ (2 : ℝ≥0∞).toReal :=
      lp.sum_rpow_le_norm_rpow hp u (Finset.range N)
    have hgt : ‖u‖ ^ (2 : ℝ≥0∞).toReal < (N : ℝ) * (r / 2) ^ (2 : ℝ≥0∞).toReal :=
      (div_lt_iff₀ hrad_pos).mp hN
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := u - lp.single 2 i₀ (r / 2)
  have hw_ball : w ∈ ball u r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hw_mem : w ∈ posConeLpTwo := interior_subset (hball hw_ball)
  have hwi₀ : 0 ≤ w i₀ := hw_mem i₀
  have hweq : w i₀ = u i₀ - r / 2 := by
    simp [w]
  linarith

/-- The cone `posConeLpTwo` in $\ell^2(\mathbb{N})$ is not solid
(`¬ (interior posConeLpTwo).Nonempty`). -/
theorem not_nonempty_interior_posConeLpTwo : ¬ (interior posConeLpTwo).Nonempty := by
  simp [interior_posConeLpTwo_eq_empty]

/-- Because `posConeLpTwo` has empty interior, the strict interior relation `coneLl posConeLpTwo`
never holds. -/
theorem not_coneLl_posConeLpTwo (u v : lp (fun _ : ℕ ↦ ℝ) 2) : ¬ coneLl posConeLpTwo u v := by
  rw [coneLl_iff, interior_posConeLpTwo_eq_empty]
  exact Set.notMem_empty _

/-- Over `posConeLpTwo` (whose interior is empty), every sequence vacuously cone-converges to
every point. -/
theorem convergesTo_posConeLpTwo {X : Type*} (d : X → X → lp (fun _ : ℕ ↦ ℝ) 2) (u : ℕ → X)
    (x : X) : ConvergesTo posConeLpTwo d u x :=
  convergesTo_iff.mpr fun c hc ↦ (not_coneLl_posConeLpTwo 0 c hc).elim

/-- In $(\ell^2(\mathbb{N}), d_{\ell^2})$ over `posConeLpTwo`, cone limits fail to be unique: the
constant zero sequence cone-converges simultaneously to two distinct points, showing that solidity
cannot be omitted from `PaperLib.ConeMetric.convergesTo_unique`. -/
theorem exists_convergesTo_ne_absSubLpTwo :
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (x y : lp (fun _ : ℕ ↦ ℝ) 2),
      x ≠ y ∧ ConvergesTo posConeLpTwo absSubLpTwo u x ∧
        ConvergesTo posConeLpTwo absSubLpTwo u y := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  refine ⟨fun _ ↦ 0, 0, e₀, fun h ↦ ?_,
    convergesTo_posConeLpTwo _ _ _, convergesTo_posConeLpTwo _ _ _⟩
  have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = e₀ 0 := by rw [← h]
  simp [e₀] at h0

/-- Over `posConeLpTwo`, no sequence is cone-bounded in the sense of
`PaperLib.ConeMetric.IsBoundedSeq`. -/
theorem not_isBoundedSeq_posConeLpTwo {X : Type*} (d : X → X → lp (fun _ : ℕ ↦ ℝ) 2) (u : ℕ → X) :
    ¬ IsBoundedSeq posConeLpTwo d u := by
  rw [isBoundedSeq_iff, interior_posConeLpTwo_eq_empty]
  rintro ⟨_, ⟨⟩, _⟩

end PaperLib.ConeMetric
