module

public import PaperLib.InformationTheory.Divergence.Bregman.Generators
public import PaperLib.Optimization.Complementarity.Copositive

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Vector Kullback–Leibler Divergence and Affine Bregman Projections

This module develops the coordinatewise vector Kullback–Leibler divergence on finite-dimensional
coordinate spaces $\mathbb{R}^\iota$ and its Bregman projection onto open positive affine slices:

1. **Positive and nonnegative orthants and affine slices**:
   convexity and openness of `Complementarity.posOrthant`, convexity of
   `Complementarity.nonnegOrthant`, and `PaperLib.Optimization.BregmanProjection.affineSlice`
   together with membership characterization, convexity, and closedness.
2. **Vector Kullback–Leibler divergence**:
   `PaperLib.Optimization.BregmanProjection.vecKL`, defined by summing
   `PaperLib.InformationTheory.scalarBregmanDivReal PaperLib.InformationTheory.klGen` across
   coordinates, with exact closed form on `nonnegOrthant ι × posOrthant ι`, nonnegativity, strict
   positivity and zero characterization, strict convexity and continuity in the first argument,
   the vector three-point identity, coordinatewise sublevel upper bounds, bounded-coordinate $L^2$
   Pinsker-type bounds, and sequential convergence/uniqueness lemmas.
3. **Kullback–Leibler Bregman projections onto affine slices**:
   `PaperLib.Optimization.BregmanProjection.IsKLProjection` and
   `PaperLib.Optimization.BregmanProjection.klProjection`, uniqueness, first-order characterization
   via `LinearMap.range Aᵀ.mulVecLin`, and the exact Pythagorean identity on
   `nonnegOrthant ι ∩ affineSlice A b`.

## Main definitions

- `PaperLib.Optimization.BregmanProjection.affineSlice`,
  `PaperLib.Optimization.BregmanProjection.vecKL`,
  `PaperLib.Optimization.BregmanProjection.IsKLProjection`,
  `PaperLib.Optimization.BregmanProjection.klProjection`.

## Main results

- `PaperLib.Optimization.BregmanProjection.convex_posOrthant`,
  `PaperLib.Optimization.BregmanProjection.isOpen_posOrthant`,
  `PaperLib.Optimization.BregmanProjection.convex_nonnegOrthant`,
  `PaperLib.Optimization.BregmanProjection.convex_affineSlice`,
  `PaperLib.Optimization.BregmanProjection.isClosed_affineSlice`.
- `PaperLib.Optimization.BregmanProjection.vecKL_self`,
  `PaperLib.Optimization.BregmanProjection.vecKL_eq_sum_log_sub_add`,
  `PaperLib.Optimization.BregmanProjection.vecKL_nonneg`,
  `PaperLib.Optimization.BregmanProjection.vecKL_pos_of_ne`,
  `PaperLib.Optimization.BregmanProjection.vecKL_eq_zero_iff`,
  `PaperLib.Optimization.BregmanProjection.strictConvexOn_vecKL`,
  `PaperLib.Optimization.BregmanProjection.continuousOn_vecKL_left`,
  `PaperLib.Optimization.BregmanProjection.vecKL_three_point`.
- `PaperLib.Optimization.BregmanProjection.le_of_vecKL_le`,
  `PaperLib.Optimization.BregmanProjection.sq_sub_le_mul_scalarBregmanDivReal_klGen`,
  `PaperLib.Optimization.BregmanProjection.sum_sq_sub_le_two_mul_vecKL`,
  `PaperLib.Optimization.BregmanProjection.tendsto_vecKL_zero_of_tendsto`,
  `PaperLib.Optimization.BregmanProjection.eq_of_tendsto_vecKL_zero`.
- `PaperLib.Optimization.BregmanProjection.IsKLProjection.unique`,
  `PaperLib.Optimization.BregmanProjection.IsKLProjection.mem_posOrthant`,
  `PaperLib.Optimization.BregmanProjection.IsKLProjection.mem_affineSlice`,
  `PaperLib.Optimization.BregmanProjection.klProjection_spec`,
  `PaperLib.Optimization.BregmanProjection.klProjection_eq`,
  `PaperLib.Optimization.BregmanProjection.IsKLProjection.log_div_mem_range_transpose`,
  `PaperLib.Optimization.BregmanProjection.isKLProjection_iff_mem_range_transpose`,
  `PaperLib.Optimization.BregmanProjection.IsKLProjection.pythagorean`.

## References

- L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*, USSR Comput. Math. Math. Phys.
  7 (1967), 200–217, `doi:10.1016/0041-5553(67)90040-7`.
- I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probab. 3 (1975), 146–158, `doi:10.1214/aop/1176996454`.
- Y. Censor and A. Lent, *An iterative row-action method for interval convex programming*,
  J. Optim. Theory Appl. 34 (1981), 321–353, `doi:10.1007/bf00934676`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer (2017), `doi:10.1007/978-3-319-48311-5`.
* Martin Corless, Anthony Quinn, Sarah Boufelja, Robert Shorten, *Algorithms for constrained
  optimal transport*, arXiv:2404.00003 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complementarity Filter PaperLib.InformationTheory Matrix Set
open scoped Topology

namespace PaperLib.Optimization.BregmanProjection

/-! ### Orthant Convexity, Openness, and Affine Slices -/

section Orthants

/-- The strictly positive orthant is convex over $\mathbb{R}$. -/
theorem convex_posOrthant {ι : Type*} : Convex ℝ (posOrthant ι) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos hapos (hx i)) (mul_nonneg hb (hy i).le)

/-- On a finite index type, the strictly positive orthant is open in the product topology. -/
theorem isOpen_posOrthant {ι : Type*} [Finite ι] : IsOpen (posOrthant ι) := by
  have heq : posOrthant ι = ⋂ i : ι, {x : ι → ℝ | 0 < x i} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- The nonnegative orthant is convex over $\mathbb{R}$. -/
theorem convex_nonnegOrthant {ι : Type*} : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

end Orthants

section AffineSlice

variable {μ ι : Type*} [Fintype ι]

/-- The affine slice $\{x \in \mathbb{R}^\iota \mid A x = b\}$ cut out by a matrix
$A \in \mathbb{R}^{\mu \times \iota}$ and right-hand side $b \in \mathbb{R}^\mu$. -/
def affineSlice (A : Matrix μ ι ℝ) (b : μ → ℝ) : Set (ι → ℝ) := {x | A *ᵥ x = b}

/-- Definitional unfolding of `affineSlice`. -/
lemma affineSlice_def (A : Matrix μ ι ℝ) (b : μ → ℝ) :
    affineSlice A b = {x : ι → ℝ | A *ᵥ x = b} := by rfl

@[simp, grind =]
lemma mem_affineSlice_iff {A : Matrix μ ι ℝ} {b : μ → ℝ} {x : ι → ℝ} :
    x ∈ affineSlice A b ↔ A *ᵥ x = b := Iff.rfl

/-- Every affine slice `affineSlice A b` is convex over $\mathbb{R}$. -/
theorem convex_affineSlice (A : Matrix μ ι ℝ) (b : μ → ℝ) :
    Convex ℝ (affineSlice A b) := by
  intro x hx y hy a c _ _ hac
  simp only [mem_affineSlice_iff] at hx hy ⊢
  rw [mulVec_add, mulVec_smul, mulVec_smul, hx, hy, ← add_smul, hac, one_smul]

/-- Every affine slice `affineSlice A b` is closed in the product topology on $\mathbb{R}^\iota$. -/
theorem isClosed_affineSlice (A : Matrix μ ι ℝ) (b : μ → ℝ) :
    IsClosed (affineSlice A b) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ A *ᵥ x) :=
    continuous_pi fun m ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  exact isClosed_eq hcont continuous_const

end AffineSlice

/-! ### Vector Kullback–Leibler Divergence and Estimates -/

section VecKL

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise vector Kullback–Leibler divergence
$\mathrm{KL}(x \mid y) = \sum_i B_{\mathrm{KL}}^{\mathbb{R}}(x_i, y_i)$ on $\mathbb{R}^\iota$,
defined via `PaperLib.InformationTheory.scalarBregmanDivReal PaperLib.InformationTheory.klGen`. -/
noncomputable def vecKL (x y : ι → ℝ) : ℝ :=
  ∑ i, scalarBregmanDivReal klGen (x i) (y i)

/-- Definitional unfolding of `vecKL`. -/
lemma vecKL_def (x y : ι → ℝ) :
    vecKL x y = ∑ i, scalarBregmanDivReal klGen (x i) (y i) := by rfl

/-- On the nonnegative orthant, `vecKL x x = 0`. -/
@[simp, grind =]
theorem vecKL_self {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) : vecKL x x = 0 := by
  rw [vecKL_def]
  exact Finset.sum_eq_zero fun i _ ↦ scalarBregmanDivReal_self klGen (hx i)

/-- Explicit coordinatewise formula for `vecKL x y` when $x \in \mathbb{R}_+^\iota$ and
$y \in \mathbb{R}_{++}^\iota$:
$\mathrm{KL}(x \mid y) = \sum_i (x_i \log(x_i / y_i) - x_i + y_i)$
(with $0 \log 0 = 0$ at coordinates where $x_i = 0$). -/
theorem vecKL_eq_sum_log_sub_add {x y : ι → ℝ} (hx : x ∈ nonnegOrthant ι)
    (hy : y ∈ posOrthant ι) :
    vecKL x y = ∑ i, (x i * Real.log (x i / y i) - x i + y i) := by
  rw [vecKL_def]
  exact Finset.sum_congr rfl fun i _ ↦ scalarBregmanDivReal_klGen_of_pos (hx i) (hy i)

/-- Nonnegativity of `vecKL x y` for $x \in \mathbb{R}_+^\iota$ and
$y \in \mathbb{R}_{++}^\iota$. -/
theorem vecKL_nonneg {x y : ι → ℝ} (hx : x ∈ nonnegOrthant ι) (hy : y ∈ posOrthant ι) :
    0 ≤ vecKL x y := by
  rw [vecKL_def]
  exact Finset.sum_nonneg fun i _ ↦
    scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
      (hx i) (hy i).le (Or.inl (hy i))

/-- Strict positivity of `vecKL x y` for distinct $x \in \mathbb{R}_+^\iota$ and
$y \in \mathbb{R}_{++}^\iota$. -/
theorem vecKL_pos_of_ne {x y : ι → ℝ} (hx : x ∈ nonnegOrthant ι) (hy : y ∈ posOrthant ι)
    (hxy : x ≠ y) : 0 < vecKL x y := by
  have hex : ∃ i, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [vecKL_def]
  refine Finset.sum_pos' (fun i _ ↦
    scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
      (hx i) (hy i).le (Or.inl (hy i))) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact scalarBregmanDivReal_pos_of_ne isStrictBregmanGenerator_klGen
    (hx i₀) (hy i₀).le hi₀ (Or.inl (hy i₀))

/-- For $x \in \mathbb{R}_+^\iota$ and $y \in \mathbb{R}_{++}^\iota$, `vecKL x y = 0` holds if and
only if $x = y$. -/
theorem vecKL_eq_zero_iff {x y : ι → ℝ} (hx : x ∈ nonnegOrthant ι) (hy : y ∈ posOrthant ι) :
    vecKL x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ vecKL_self hx⟩
  by_contra hne
  exact (vecKL_pos_of_ne hx hy hne).ne' h0

/-- For any anchor $y \in \mathbb{R}_{++}^\iota$, `x ↦ vecKL x y` is strictly convex on
`nonnegOrthant ι`. -/
theorem strictConvexOn_vecKL {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    StrictConvexOn ℝ (nonnegOrthant ι) (fun x ↦ vecKL x y) := by
  refine ⟨convex_nonnegOrthant, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hex : ∃ i, u i ≠ v i := by
    by_contra hall
    push Not at hall
    exact huv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  simp only [vecKL_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hsc := (strictConvexOn_scalarBregmanDivReal isStrictBregmanGenerator_klGen
      (hy i).le).convexOn.2 (hu i) (hv i) ha.le hb.le hab
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsc
  · have hsc := (strictConvexOn_scalarBregmanDivReal isStrictBregmanGenerator_klGen (hy i₀).le).2
      (hu i₀) (hv i₀) hi₀ ha hb hab
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsc

/-- For any anchor $y \in \mathbb{R}_{++}^\iota$, `x ↦ vecKL x y` is continuous on
`nonnegOrthant ι`. -/
theorem continuousOn_vecKL_left {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    ContinuousOn (fun x ↦ vecKL x y) (nonnegOrthant ι) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      ContinuousOn (fun x : ι → ℝ ↦ scalarBregmanDivReal klGen (x i) (y i))
        (nonnegOrthant ι) := fun i _ ↦ by
    have hbase : ContinuousOn
        (fun u : ℝ ↦ klGen u - klGen (y i) - deriv klGen (y i) * (u - y i)) (Ici 0) :=
      (isStrictBregmanGenerator_klGen.2.1.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hcont_i : ContinuousOn (fun u : ℝ ↦ scalarBregmanDivReal klGen u (y i)) (Ici 0) :=
      hbase.congr fun u _ ↦ scalarBregmanDivReal_of_pos klGen u (hy i)
    exact hcont_i.comp (continuous_apply i).continuousOn fun x hx ↦ hx i
  exact (continuousOn_finsetSum Finset.univ hterm).congr fun _ _ ↦ rfl

/-- **Vector Kullback–Leibler three-point identity**: for $z \in \mathbb{R}_+^\iota$ and
$y, x \in \mathbb{R}_{++}^\iota$,
$\mathrm{KL}(z \mid x) = \mathrm{KL}(z \mid y) + \mathrm{KL}(y \mid x) +
\sum_i (z_i - y_i) \log(y_i / x_i)$. -/
theorem vecKL_three_point {z y x : ι → ℝ} (hz : z ∈ nonnegOrthant ι)
    (hy : y ∈ posOrthant ι) (hx : x ∈ posOrthant ι) :
    vecKL z x = vecKL z y + vecKL y x + ∑ i, (z i - y i) * Real.log (y i / x i) := by
  rw [vecKL_eq_sum_log_sub_add hz hx, vecKL_def, vecKL_def,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← scalarBregmanDivReal_klGen_of_pos (hz i) (hx i),
    scalarBregmanDivReal_three_point klGen (z i) (hy i) (hx i),
    deriv_klGen_of_pos (hy i), deriv_klGen_of_pos (hx i),
    Real.log_div (hy i).ne' (hx i).ne']

private lemma le_two_mul_scalarBregmanDivReal_klGen_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    v ≤ 2 * scalarBregmanDivReal klGen u v + 2 * u * Real.log 2 := by
  rw [scalarBregmanDivReal_klGen_of_pos hu hv]
  rcases hu.eq_or_lt with rfl | hupos
  · simp only [zero_mul, zero_sub]
    linarith
  · have h2pos : (0 : ℝ) < 2 := zero_lt_two
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv (mul_pos h2pos hupos))
    have hlog_eq : Real.log (v / (2 * u)) = -Real.log (u / v) - Real.log 2 := by
      rw [Real.log_div hv.ne' (mul_pos h2pos hupos).ne',
        Real.log_mul h2pos.ne' hupos.ne', Real.log_div hupos.ne' hv.ne']
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two hupos.le)
    have hsimp : 2 * u * (v / (2 * u) - 1) = v - 2 * u := by
      field_simp [hupos.ne']
    rw [hsimp] at hmul
    linarith

/-- Coordinatewise sublevel upper bound in the second argument: for $z \in \mathbb{R}_+^\iota$,
$y \in \mathbb{R}_{++}^\iota$, and any coordinate $i$,
$y_i \le 2 \, \mathrm{KL}(z \mid y) + 2 z_i \log 2$. -/
theorem le_of_vecKL_le {z y : ι → ℝ} (hz : z ∈ nonnegOrthant ι) (hy : y ∈ posOrthant ι)
    (i : ι) : y i ≤ 2 * vecKL z y + 2 * z i * Real.log 2 := by
  have hsingle : scalarBregmanDivReal klGen (z i) (y i) ≤ vecKL z y := by
    rw [vecKL_def]
    exact Finset.single_le_sum (fun j _ ↦
      scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
        (hz j) (hy j).le (Or.inl (hy j))) (Finset.mem_univ i)
  linarith [le_two_mul_scalarBregmanDivReal_klGen_add (hz i) (hy i)]

private lemma hasDerivAt_scalarBregmanDivReal_klGen {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun s : ℝ ↦ scalarBregmanDivReal klGen s v) (Real.log (u / v)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ klGen s - klGen v) (Real.log u) u :=
    (hasDerivAt_klGen hu).sub_const (klGen v)
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv klGen v * (s - v)) (Real.log v) u := by
    have hm := ((hasDerivAt_id' u).sub_const v).const_mul (deriv klGen v)
    exact hm.congr_deriv (by rw [deriv_klGen_of_pos hv, mul_one])
  have h3 : HasDerivAt
      (fun s : ℝ ↦ (klGen s - klGen v) - deriv klGen v * (s - v))
      (Real.log (u / v)) u := by
    rw [Real.log_div hu.ne' hv.ne']
    exact h1.sub h2
  exact h3.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ scalarBregmanDivReal_of_pos klGen s hv)

/-- Scalar quadratic lower bound (bounded-coordinate Pinsker inequality) for `klGen`: if
$0 < u \le B$ and $0 < v \le B$, then $(u - v)^2 \le 2 B \, B_{\mathrm{KL}}^{\mathbb{R}}(u, v)$. -/
theorem sq_sub_le_mul_scalarBregmanDivReal_klGen {u v B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huB : u ≤ B) (hvB : v ≤ B) :
    (u - v) ^ 2 ≤ 2 * B * scalarBregmanDivReal klGen u v := by
  let g : ℝ → ℝ := fun t ↦ 2 * B * scalarBregmanDivReal klGen t v - (t - v) ^ 2
  have hg_cont : ContinuousOn g (Icc (min u v) (max u v)) := by
    have hbase : ContinuousOn
        (fun t : ℝ ↦ klGen t - klGen v - deriv klGen v * (t - v)) (Ici 0) :=
      (isStrictBregmanGenerator_klGen.2.1.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hkl_cont : ContinuousOn (fun t : ℝ ↦ scalarBregmanDivReal klGen t v)
        (Icc (min u v) (max u v)) :=
      (hbase.congr fun t _ ↦ scalarBregmanDivReal_of_pos klGen t hv).mono
        fun t ht ↦ (lt_of_lt_of_le (lt_min hu hv) ht.1).le
    exact (continuousOn_const.mul hkl_cont).sub
      ((continuousOn_id.sub continuousOn_const).pow 2)
  have hg_deriv : ∀ t, 0 < t →
      HasDerivAt g (2 * B * Real.log (t / v) - 2 * (t - v)) t := fun t ht ↦ by
    have hd_kl := (hasDerivAt_scalarBregmanDivReal_klGen ht hv).const_mul (2 * B)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ (s - v) ^ 2) (2 * (t - v)) t := by
      have hp := ((hasDerivAt_id' t).sub_const v).mul ((hasDerivAt_id' t).sub_const v)
      exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (s - v))).congr_deriv
        (by ring)
    exact hd_kl.sub hd_sq
  have hgv : g v = 0 := by simp [g, hv.le]
  have hge0 : 0 ≤ g u := by
    rcases le_total v u with hvu | huv
    · rw [min_eq_right hvu, max_eq_left hvu] at hg_cont
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc v u) hg_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hg_deriv t (hv.trans ht.1)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htpos : 0 < t := hv.trans ht.1
          rw [(hg_deriv t htpos).deriv]
          have htB : t ≤ B := ht.2.le.trans huB
          have hlog : 1 - v / t ≤ Real.log (t / v) := by
            simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos htpos hv)
          have hmul1 : t * (1 - v / t) ≤ t * Real.log (t / v) :=
            mul_le_mul_of_nonneg_left hlog htpos.le
          have ht_sub : t - v = t * (1 - v / t) := by field_simp [htpos.ne']
          have hlog_nn : 0 ≤ Real.log (t / v) := Real.log_nonneg ((one_le_div hv).mpr ht.1.le)
          have hmul2 : t * Real.log (t / v) ≤ B * Real.log (t / v) :=
            mul_le_mul_of_nonneg_right htB hlog_nn
          linarith)
      exact hgv ▸ hmono ⟨le_rfl, hvu⟩ ⟨hvu, le_rfl⟩ hvu
    · rw [min_eq_left huv, max_eq_right huv] at hg_cont
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u v) hg_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hg_deriv t (hu.trans ht.1)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htpos : 0 < t := hu.trans ht.1
          rw [(hg_deriv t htpos).deriv]
          have hlog : Real.log (t / v) ≤ t / v - 1 :=
            Real.log_le_sub_one_of_pos (div_pos htpos hv)
          have hmul1 : v * Real.log (t / v) ≤ v * (t / v - 1) :=
            mul_le_mul_of_nonneg_left hlog hv.le
          have hv_sub : v * (t / v - 1) = t - v := by field_simp [hv.ne']
          have hlog_np : Real.log (t / v) ≤ 0 := Real.log_nonpos (div_nonneg htpos.le hv.le)
            ((div_le_one hv).mpr ht.2.le)
          have hmul2 : B * Real.log (t / v) ≤ v * Real.log (t / v) :=
            mul_le_mul_of_nonpos_right hvB hlog_np
          linarith)
      exact hgv ▸ hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  dsimp only [g] at hge0
  linarith

/-- Vector quadratic lower bound (bounded-coordinate Pinsker inequality) for `vecKL`: if
$x, y \in \mathbb{R}_{++}^\iota$ satisfy $x_i \le B$ and $y_i \le B$ for all $i$, then
$\sum_i (x_i - y_i)^2 \le 2 B \, \mathrm{KL}(x \mid y)$. -/
theorem sum_sq_sub_le_two_mul_vecKL {x y : ι → ℝ} {B : ℝ} (hx : x ∈ posOrthant ι)
    (hy : y ∈ posOrthant ι) (hxB : ∀ i, x i ≤ B) (hyB : ∀ i, y i ≤ B) :
    ∑ i, (x i - y i) ^ 2 ≤ 2 * B * vecKL x y := by
  rw [vecKL_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    sq_sub_le_mul_scalarBregmanDivReal_klGen (hx i) (hy i) (hxB i) (hyB i)

/-- If $x^* \in \mathbb{R}_+^\iota$ and a sequence $u : \mathbb{N} \to \mathbb{R}^\iota$ in
`posOrthant ι` converges to $x^*$, then $\mathrm{KL}(x^* \mid u_l) \to 0$ as $l \to \infty$. -/
theorem tendsto_vecKL_zero_of_tendsto {xStar : ι → ℝ} {u : ℕ → ι → ℝ}
    (hxStar : xStar ∈ nonnegOrthant ι) (hu : ∀ l, u l ∈ posOrthant ι)
    (htend : Tendsto u atTop (𝓝 xStar)) :
    Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 0) := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι),
      Tendsto (fun l ↦ scalarBregmanDivReal klGen (xStar i) (u l i)) atTop (𝓝 0) :=
      fun i _ ↦ by
    have hui : Tendsto (fun l ↦ u l i) atTop (𝓝 (xStar i)) :=
      ((continuous_apply i).tendsto xStar).comp htend
    have heq : (fun l ↦ scalarBregmanDivReal klGen (xStar i) (u l i)) =
        fun l ↦ xStar i * Real.log (xStar i / u l i) - xStar i + u l i :=
      funext fun l ↦ scalarBregmanDivReal_klGen_of_pos (hxStar i) (hu l i)
    rw [heq]
    rcases (hxStar i).eq_or_lt with hzero | hpos
    · simp only [← hzero, zero_div, Real.log_zero, zero_mul, sub_self, zero_add]
      simpa only [← hzero] using hui
    · have hdiv : Tendsto (fun l ↦ xStar i / u l i) atTop (𝓝 (xStar i / xStar i)) :=
        tendsto_const_nhds.div hui hpos.ne'
      rw [div_self hpos.ne'] at hdiv
      have hlog : Tendsto (fun l ↦ Real.log (xStar i / u l i)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      have hlim := ((hlog.const_mul (xStar i)).sub_const (xStar i)).add hui
      simpa only [mul_zero, zero_sub, neg_add_cancel] using hlim
  simpa only [vecKL_def, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hcoord

/-- Sequential limit identification via `vecKL`: if $x^*, x_{\mathrm{lim}} \in \mathbb{R}_+^\iota$,
$u_l \in \mathbb{R}_{++}^\iota$ converges to $x_{\mathrm{lim}}$, and
$\mathrm{KL}(x^* \mid u_l) \to 0$, then $x^* = x_{\mathrm{lim}}$. -/
theorem eq_of_tendsto_vecKL_zero {xStar xLim : ι → ℝ} {u : ℕ → ι → ℝ}
    (hxStar : xStar ∈ nonnegOrthant ι) (hxLim : xLim ∈ nonnegOrthant ι)
    (hu : ∀ l, u l ∈ posOrthant ι) (htend : Tendsto u atTop (𝓝 xLim))
    (hkl : Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 0)) :
    xStar = xLim := by
  ext i
  have hui : Tendsto (fun l ↦ u l i) atTop (𝓝 (xLim i)) :=
    ((continuous_apply i).tendsto xLim).comp htend
  have hterm_tend : Tendsto (fun l ↦ scalarBregmanDivReal klGen (xStar i) (u l i))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun l ↦
      scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
        (hxStar i) (hu l i).le (Or.inl (hu l i))) (fun l ↦ ?_) hkl
    rw [vecKL_def]
    exact Finset.single_le_sum (fun j _ ↦
      scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
        (hxStar j) (hu l j).le (Or.inl (hu l j))) (Finset.mem_univ i)
  have heq : (fun l ↦ scalarBregmanDivReal klGen (xStar i) (u l i)) =
      fun l ↦ xStar i * Real.log (xStar i / u l i) - xStar i + u l i :=
    funext fun l ↦ scalarBregmanDivReal_klGen_of_pos (hxStar i) (hu l i)
  rw [heq] at hterm_tend
  rcases (hxStar i).eq_or_lt with hzero | hpos
  · simp only [← hzero, zero_div, Real.log_zero, zero_mul, sub_self, zero_add] at hterm_tend
    exact hzero.symm.trans (tendsto_nhds_unique hterm_tend hui)
  · have hxLim_pos : 0 < xLim i := by
      rcases (hxLim i).eq_or_lt with hlim0 | hlim_pos
      · exfalso
        have hinv : Tendsto (fun l ↦ (u l i)⁻¹) atTop atTop :=
          Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
            tendsto_nhdsWithin_iff.mpr ⟨hlim0 ▸ hui, Eventually.of_forall fun l ↦ hu l i⟩
        have hdiv_top : Tendsto (fun l ↦ xStar i / u l i) atTop atTop := by
          simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hpos hinv
        have hlog_top : Tendsto (fun l ↦ Real.log (xStar i / u l i)) atTop atTop :=
          Real.tendsto_log_atTop.comp hdiv_top
        have hmul_top : Tendsto (fun l ↦ xStar i * Real.log (xStar i / u l i)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hpos hlog_top
        have hsub_top : Tendsto (fun l ↦ xStar i * Real.log (xStar i / u l i) - xStar i)
            atTop atTop := Filter.tendsto_atTop_add_const_right _ (-xStar i) hmul_top
        have hsum_top : Tendsto (fun l ↦ xStar i * Real.log (xStar i / u l i) - xStar i + u l i)
            atTop atTop := by
          refine tendsto_atTop.mpr fun M ↦ ?_
          filter_upwards [tendsto_atTop.mp hsub_top M] with l hl
          linarith [hu l i]
        exact not_tendsto_nhds_of_tendsto_atTop hsum_top 0 hterm_tend
      · exact hlim_pos
    have hdiv : Tendsto (fun l ↦ xStar i / u l i) atTop (𝓝 (xStar i / xLim i)) :=
      tendsto_const_nhds.div hui hxLim_pos.ne'
    have hlog : Tendsto (fun l ↦ Real.log (xStar i / u l i)) atTop
        (𝓝 (Real.log (xStar i / xLim i))) :=
      (Real.continuousAt_log (div_pos hpos hxLim_pos).ne').tendsto.comp hdiv
    have hlim_val : Tendsto (fun l ↦ xStar i * Real.log (xStar i / u l i) - xStar i + u l i)
        atTop (𝓝 (scalarBregmanDivReal klGen (xStar i) (xLim i))) := by
      rw [scalarBregmanDivReal_klGen_of_pos hpos.le hxLim_pos]
      exact ((hlog.const_mul (xStar i)).sub_const (xStar i)).add hui
    have hkl_zero : scalarBregmanDivReal klGen (xStar i) (xLim i) = 0 :=
      tendsto_nhds_unique hlim_val hterm_tend
    by_contra hne
    exact (scalarBregmanDivReal_pos_of_ne isStrictBregmanGenerator_klGen
      hpos.le hxLim_pos.le hne (Or.inl hxLim_pos)).ne' hkl_zero

end VecKL

/-! ### Kullback–Leibler Projections and Pythagorean Identity -/

section KLProjection

variable {μ ι : Type*} [Fintype ι]

/-- `y` is a Kullback–Leibler Bregman projection of `x` onto the open positive affine slice
`posOrthant ι ∩ affineSlice A b` if `y ∈ posOrthant ι ∩ affineSlice A b` and `y` minimizes
`z ↦ vecKL z x` over `posOrthant ι ∩ affineSlice A b`. -/
def IsKLProjection (A : Matrix μ ι ℝ) (b : μ → ℝ) (x y : ι → ℝ) : Prop :=
  y ∈ posOrthant ι ∩ affineSlice A b ∧
    IsMinOn (fun z ↦ vecKL z x) (posOrthant ι ∩ affineSlice A b) y

/-- Definitional unfolding of `IsKLProjection`. -/
lemma isKLProjection_def (A : Matrix μ ι ℝ) (b : μ → ℝ) (x y : ι → ℝ) :
    IsKLProjection A b x y =
      (y ∈ posOrthant ι ∩ affineSlice A b ∧
        IsMinOn (fun z ↦ vecKL z x) (posOrthant ι ∩ affineSlice A b) y) := by rfl

@[grind =]
lemma isKLProjection_iff {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ} :
    IsKLProjection A b x y ↔
      y ∈ posOrthant ι ∩ affineSlice A b ∧
        IsMinOn (fun z ↦ vecKL z x) (posOrthant ι ∩ affineSlice A b) y := Iff.rfl

/-- A KL projection lies in the strictly positive orthant `posOrthant ι`. -/
theorem IsKLProjection.mem_posOrthant {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hy : IsKLProjection A b x y) : y ∈ posOrthant ι :=
  hy.1.1

/-- A KL projection lies in the affine slice `affineSlice A b`. -/
theorem IsKLProjection.mem_affineSlice {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hy : IsKLProjection A b x y) : y ∈ affineSlice A b :=
  hy.1.2

/-- **Uniqueness of the KL projection**: for any anchor $x \in \mathbb{R}_{++}^\iota$, at most one
point $y$ satisfies `IsKLProjection A b x y`. -/
theorem IsKLProjection.unique {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y₁ y₂ : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy₁ : IsKLProjection A b x y₁) (hy₂ : IsKLProjection A b x y₂) :
    y₁ = y₂ := by
  have hsc : StrictConvexOn ℝ (posOrthant ι ∩ affineSlice A b) (fun z ↦ vecKL z x) :=
    (strictConvexOn_vecKL hx).subset
      (inter_subset_left.trans posOrthant_subset_nonnegOrthant)
      (convex_posOrthant.inter (convex_affineSlice A b))
  exact hsc.eq_of_isMinOn hy₁.2 hy₂.2 hy₁.1 hy₂.1

/-- The Kullback–Leibler Bregman projection of `x` onto `posOrthant ι ∩ affineSlice A b` when such
a projection exists, and `x` otherwise. -/
noncomputable def klProjection (A : Matrix μ ι ℝ) (b : μ → ℝ) (x : ι → ℝ) : ι → ℝ := by
  classical
  exact if h : ∃ y, IsKLProjection A b x y then h.choose else x

/-- Definitional unfolding of `klProjection`. -/
lemma klProjection_def (A : Matrix μ ι ℝ) (b : μ → ℝ) (x : ι → ℝ) :
    klProjection A b x =
      @dite _ (∃ y, IsKLProjection A b x y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x) := by
  classical
  rfl

/-- Specification of `klProjection`: if a KL projection of `x` onto `affineSlice A b` exists, then
`klProjection A b x` satisfies `IsKLProjection A b x (klProjection A b x)`. -/
theorem klProjection_spec {A : Matrix μ ι ℝ} {b : μ → ℝ} {x : ι → ℝ}
    (h : ∃ y, IsKLProjection A b x y) :
    IsKLProjection A b x (klProjection A b x) := by
  rw [klProjection_def, dite_eq_left h]
  exact h.choose_spec

/-- Uniqueness characterization of `klProjection`: for $x \in \mathbb{R}_{++}^\iota$, if
`IsKLProjection A b x y` holds, then `klProjection A b x = y`. -/
theorem klProjection_eq {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : IsKLProjection A b x y) :
    klProjection A b x = y :=
  (klProjection_spec ⟨y, hy⟩).unique hx hy

private lemma dotProduct_log_div_eq_zero_of_isKLProjection {A : Matrix μ ι ℝ} {b : μ → ℝ}
    {x y : ι → ℝ} (hx : x ∈ posOrthant ι) (hy : IsKLProjection A b x y)
    {v : ι → ℝ} (hv : A *ᵥ v = 0) :
    v ⬝ᵥ (fun r ↦ Real.log (y r / x r)) = 0 := by
  let g : ℝ → ℝ := fun t ↦ vecKL (y + t • v) x
  have hmem_nhds : {t : ℝ | y + t • v ∈ posOrthant ι} ∈ 𝓝 (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ y + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt.preimage_mem_nhds
      (isOpen_posOrthant.mem_nhds (by simpa using hy.mem_posOrthant))
  have hloc : IsLocalMin g 0 := by
    refine Filter.Eventually.mono hmem_nhds fun t ht ↦ ?_
    have haff : y + t • v ∈ affineSlice A b := by
      rw [mem_affineSlice_iff, mulVec_add, mulVec_smul, hy.mem_affineSlice, hv, smul_zero, add_zero]
    have hmin := isMinOn_iff.mp hy.2 (y + t • v) ⟨ht, haff⟩
    simpa [g] using hmin
  have hderiv : HasDerivAt g (v ⬝ᵥ fun r ↦ Real.log (y r / x r)) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun t : ℝ ↦ scalarBregmanDivReal klGen (y i + t * v i) (x i))
          (v i * Real.log (y i / x i)) 0 := fun i _ ↦ by
      have hd_inner : HasDerivAt (fun t : ℝ ↦ y i + t * v i) (v i) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (y i)).congr_deriv (one_mul (v i))
      have hd_kl : HasDerivAt (fun u : ℝ ↦ scalarBregmanDivReal klGen u (x i))
          (Real.log (y i / x i)) (y i + (0 : ℝ) * v i) := by
        simpa only [zero_mul, add_zero] using
          hasDerivAt_scalarBregmanDivReal_klGen (hy.mem_posOrthant i) (hx i)
      exact (hd_kl.comp (0 : ℝ) hd_inner).congr_deriv (mul_comm _ _)
    simpa [g, vecKL_def, dotProduct] using HasDerivAt.fun_sum (u := Finset.univ) hterm
  exact hloc.hasDerivAt_eq_zero hderiv

/-- **Pythagorean identity for Kullback–Leibler Bregman projections**: if
$x \in \mathbb{R}_{++}^\iota$ and `IsKLProjection A b x y` holds, then for every feasible
$z \in \mathbb{R}_+^\iota \cap \{w \mid A w = b\}$ (including boundary points with zero
coordinates), $\mathrm{KL}(z \mid x) = \mathrm{KL}(z \mid y) + \mathrm{KL}(y \mid x)$. -/
theorem IsKLProjection.pythagorean {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y z : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : IsKLProjection A b x y)
    (hz : z ∈ nonnegOrthant ι ∩ affineSlice A b) :
    vecKL z x = vecKL z y + vecKL y x := by
  have horth : (z - y) ⬝ᵥ (fun r ↦ Real.log (y r / x r)) = 0 := by
    refine dotProduct_log_div_eq_zero_of_isKLProjection hx hy ?_
    rw [mulVec_sub, hz.2, hy.mem_affineSlice, sub_self]
  have h3 := vecKL_three_point hz.1 hy.mem_posOrthant hx
  rw [show (∑ i, (z i - y i) * Real.log (y i / x i)) =
      (z - y) ⬝ᵥ (fun r ↦ Real.log (y r / x r)) from rfl, horth, add_zero] at h3
  exact h3

end KLProjection

section FirstOrderRange

variable {μ ι : Type*} [Fintype μ] [Fintype ι]

private lemma mem_range_transpose_mulVecLin_iff {A : Matrix μ ι ℝ} {w : ι → ℝ} :
    w ∈ LinearMap.range Aᵀ.mulVecLin ↔ ∀ v : ι → ℝ, A *ᵥ v = 0 → v ⬝ᵥ w = 0 := by
  classical
  have hdual : ∀ (u : μ → ℝ) (v : ι → ℝ),
      dotProductEquiv ℝ ι (Aᵀ.mulVecLin u) v =
        (A.mulVecLin.dualMap (dotProductEquiv ℝ μ u)) v := fun u v ↦ by
    simp only [dotProductEquiv_apply_apply, mulVecLin_apply, mulVec_transpose,
      LinearMap.dualMap_apply, dotProduct_mulVec, dotProduct_comm]
  have hmap : Submodule.map (dotProductEquiv ℝ ι : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ (ι → ℝ))
      (LinearMap.range Aᵀ.mulVecLin) = LinearMap.range A.mulVecLin.dualMap := by
    ext φ
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨dotProductEquiv ℝ μ u, ?_⟩
      exact LinearMap.ext fun v ↦ (hdual u v).symm
    · rintro ⟨ψ, rfl⟩
      refine ⟨Aᵀ.mulVecLin ((dotProductEquiv ℝ μ).symm ψ), ⟨_, rfl⟩, ?_⟩
      refine LinearMap.ext fun v ↦ ?_
      have h := hdual ((dotProductEquiv ℝ μ).symm ψ) v
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
  have hmem : w ∈ LinearMap.range Aᵀ.mulVecLin ↔
      dotProductEquiv ℝ ι w ∈
        Submodule.map (dotProductEquiv ℝ ι : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ (ι → ℝ))
          (LinearMap.range Aᵀ.mulVecLin) := by
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right]
  rw [hmem, hmap, LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  refine forall_congr' fun v ↦ ?_
  simp only [LinearMap.mem_ker, mulVecLin_apply, dotProductEquiv_apply_apply,
    dotProduct_comm w v]

/-- **First-order necessity for KL projections**: if $x \in \mathbb{R}_{++}^\iota$ and
`IsKLProjection A b x y` holds, then the vector $r \mapsto \log(y_r / x_r)$ belongs to the column
space of $A^\top$ (`LinearMap.range Aᵀ.mulVecLin`). -/
theorem IsKLProjection.log_div_mem_range_transpose {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : IsKLProjection A b x y) :
    (fun r ↦ Real.log (y r / x r)) ∈ LinearMap.range Aᵀ.mulVecLin :=
  mem_range_transpose_mulVecLin_iff.mpr fun _ hv ↦
    dotProduct_log_div_eq_zero_of_isKLProjection hx hy hv

/-- **First-order characterization of KL projections**: for any $x \in \mathbb{R}_{++}^\iota$,
`IsKLProjection A b x y` holds if and only if $y \in \mathbb{R}_{++}^\iota \cap \{z \mid A z = b\}$
and $(r \mapsto \log(y_r / x_r)) \in \mathrm{range}(A^\top)$. -/
theorem isKLProjection_iff_mem_range_transpose {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) :
    IsKLProjection A b x y ↔
      y ∈ posOrthant ι ∩ affineSlice A b ∧
        (fun r ↦ Real.log (y r / x r)) ∈ LinearMap.range Aᵀ.mulVecLin := by
  refine ⟨fun hy ↦ ⟨hy.1, hy.log_div_mem_range_transpose hx⟩, fun ⟨hy_mem, hrange⟩ ↦ ⟨hy_mem, ?_⟩⟩
  rw [isMinOn_iff]
  intro z hz
  have horth : (z - y) ⬝ᵥ (fun r ↦ Real.log (y r / x r)) = 0 := by
    refine mem_range_transpose_mulVecLin_iff.mp hrange (z - y) ?_
    rw [mulVec_sub, hz.2, hy_mem.2, sub_self]
  have h3 := vecKL_three_point (posOrthant_subset_nonnegOrthant hz.1) hy_mem.1 hx
  rw [show (∑ i, (z i - y i) * Real.log (y i / x i)) =
      (z - y) ⬝ᵥ (fun r ↦ Real.log (y r / x r)) from rfl, horth, add_zero] at h3
  have hnonneg : 0 ≤ vecKL z y :=
    vecKL_nonneg (posOrthant_subset_nonnegOrthant hz.1) hy_mem.1
  linarith

end FirstOrderRange

end PaperLib.Optimization.BregmanProjection
