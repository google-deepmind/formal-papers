module

public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.ClampedSpace
public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.Basic
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import Mathlib.LinearAlgebra.Basis.Defs

import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
import PaperLib.NumericalAnalysis.Approximation.KnotVector
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Curry–Schoenberg Characterization and B-Spline Smoothness

Proves sharp local B-spline continuity (`BSpline.continuousAt_zBasis_of_knotMult_le`),
local span polynomial differentiation (`BSpline.derivative_basisPoly`), interior derivative
matching (`BSpline.derivJumpAt_eq_zero_of_add_mult_le_degree`), linear independence
(`BSpline.linearIndependent_clampedBasisFun`), and the Curry–Schoenberg theorem
(`BSpline.mem_splineSpace_iff_isPiecewisePolySpline`, `BSpline.finrank_splineSpace`,
`BSpline.splineSpaceBasis`).

## Main declarations

* `BSpline.continuousAt_zBasis_of_knotMult_le`, `BSpline.derivative_basisPoly`,
  `BSpline.eq_iteratedDeriv_across_knot_basisPoly`,
  `BSpline.derivJumpAt_eq_zero_of_add_mult_le_degree`,
  `BSpline.linearIndependent_clampedBasisFun`, `BSpline.finrank_splineSpace`,
  `BSpline.splineSpaceBasis`, `BSpline.mem_splineSpace_iff_isPiecewisePolySpline`

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BSpline

open KnotVector

/-! ### 2. B-Spline Continuity, Derivative Matching, and Curry–Schoenberg -/

private lemma poly_cont (P : ℝ[X]) : Continuous (fun x ↦ P.eval x) := by
  simpa using (P.contDiff_aeval (𝕜 := ℝ) ⊤).continuous

private lemma poly_contDiffAt (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k (fun y ↦ P.eval y) x := by
  simpa using (P.contDiff_aeval (𝕜 := ℝ) k).contDiffAt

private lemma knotMult_insert_left {t : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b + 1) (τ₀ : ℝ) :
    knotMult t (a - 1) b τ₀ = knotMult t a b τ₀ + if t (a - 1) = τ₀ then 1 else 0 := by
  have hdec : Finset.Icc (a - 1) b = insert (a - 1) (Finset.Icc a b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [knotMult_apply, hdec, Finset.filter_insert]; split_ifs
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega),
      ← knotMult_apply]
  · rw [← knotMult_apply, add_zero]

private lemma knotMult_insert_right {t : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b + 1) (τ₀ : ℝ) :
    knotMult t a (b + 1) τ₀ = knotMult t a b τ₀ + if t (b + 1) = τ₀ then 1 else 0 := by
  have hdec : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [knotMult_apply, hdec, Finset.filter_insert]; split_ifs
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega),
      ← knotMult_apply]
  · rw [← knotMult_apply, add_zero]

private lemma continuousAt_linear_zero_mul_zBasis {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (j : ℤ)
    (τ₀ c d : ℝ) (hc : c = τ₀) : ContinuousAt (fun x ↦ ((x - c) / d) * zBasis t p j x) τ₀ := by
  have hlin : Filter.Tendsto (fun x : ℝ ↦ |x - τ₀| / |d|) (nhds τ₀) (nhds (|τ₀ - τ₀| / |d|)) :=
    ((continuousAt_id.sub continuousAt_const).abs.div_const |d|).tendsto
  rw [sub_self, abs_zero, zero_div] at hlin
  have hlim : Filter.Tendsto (fun x ↦ ((x - c) / d) * zBasis t p j x) (nhds τ₀) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlin (fun _ ↦ norm_nonneg _) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, hc]
        calc (|x - τ₀| / |d|) * |zBasis t p j x|
            ≤ (|x - τ₀| / |d|) * 1 := by
              gcongr; rw [abs_of_nonneg (zBasis_nonneg ht p j x)]; exact zBasis_le_one ht p j x
          _ = |x - τ₀| / |d| := mul_one _)
  simpa [ContinuousAt, hc] using hlim

private lemma continuousAt_const_sub_mul_zBasis {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (j : ℤ)
    (τ₀ c d : ℝ) (hc : c = τ₀) : ContinuousAt (fun x ↦ ((c - x) / d) * zBasis t p j x) τ₀ :=
  (continuousAt_linear_zero_mul_zBasis ht p j τ₀ c (-d) hc).congr
    (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma continuousAt_zBasis_of_block_eq {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (j : ℤ)
    (τ₀ : ℝ) (hlt : t (j - 1) < τ₀)
    (hmult : ∀ k ∈ Finset.Icc j (j + (p : ℤ)), t k = τ₀) (hright : τ₀ < t (j + (p : ℤ) + 1)) :
    ContinuousAt (zBasis t (p + 1) j) τ₀ := by
  have hval : zBasis t (p + 1) j τ₀ = 1 := zBasis_eval_knot_of_mult_eq_one ht (p + 1) j τ₀ hlt.le
    (fun k hk ↦ hmult k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩)) (by simpa [add_assoc] using hright)
  rw [← continuousWithinAt_univ, ← Set.Iio_union_Ici (a := τ₀)]
  refine ContinuousWithinAt.union ?_ (continuousWithinAt_Ici_zBasis t (p + 1) j τ₀)
  rw [ContinuousWithinAt, hval]
  exact tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one ht p j τ₀ hlt hmult

private lemma knot_eq_of_knotMult_full {t : ℤ → ℝ} {a b : ℤ} {τ₀ : ℝ}
    (hcard : knotMult t a b τ₀ = (b + 1 - a).toNat) : ∀ k ∈ Finset.Icc a b, t k = τ₀ := by
  have hsub : (Finset.Icc a b).filter (fun k ↦ t k = τ₀) = Finset.Icc a b :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [← knotMult_apply, hcard, Int.card_Icc])
  intro k hk; rw [← hsub] at hk; exact (Finset.mem_filter.mp hk).2

/-- **Local continuity of B-splines**: if `τ₀` appears at most `p` times in
`{t (j - 1), …, t (j + p)}`, then `zBasis t p j` is continuous at `τ₀`. -/
theorem continuousAt_zBasis_of_knotMult_le {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (j : ℤ)
    (τ₀ : ℝ) (hm : knotMult t (j - 1) (j + (p : ℤ)) τ₀ ≤ p) :
    ContinuousAt (zBasis t p j) τ₀ := by
  induction p generalizing j with
  | zero =>
    rw [Int.ofNat_zero, add_zero, Nat.le_zero, knotMult_eq_zero_iff] at hm
    have h1 := hm (j - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have h2 := hm j (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases lt_or_gt_of_ne h1 with h1lt | h1gt
    · rcases lt_or_gt_of_ne h2 with h2lt | h2gt
      · rw [ContinuousAt, zBasis_zero_of_not_mem_Ico (fun hm ↦ not_lt_of_ge hm.2.le h2lt)]
        exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioi_mem_nhds h2lt) fun x hx ↦
          (zBasis_zero_of_not_mem_Ico (fun hm ↦ not_lt_of_ge hm.2.le (Set.mem_Ioi.mp hx))).symm)
      · rw [ContinuousAt, zBasis_zero_of_mem_Ico ⟨h1lt.le, h2gt⟩]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioi_mem_nhds h1lt, Iio_mem_nhds h2gt] with x hx1 hx2
        exact (zBasis_zero_of_mem_Ico ⟨(Set.mem_Ioi.mp hx1).le, Set.mem_Iio.mp hx2⟩).symm
    · rw [ContinuousAt, zBasis_zero_of_not_mem_Ico (fun hm ↦ not_lt_of_ge hm.1 h1gt)]
      exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Iio_mem_nhds h1gt) fun x hx ↦
        (zBasis_zero_of_not_mem_Ico (fun hm ↦ not_lt_of_ge hm.1 (Set.mem_Iio.mp hx))).symm)
  | succ p ih =>
    have hm_succ : knotMult t (j - 1) (j + (p : ℤ) + 1) τ₀ ≤ p + 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hm
    have hsucc_fun : zBasis t (p + 1) j = fun x ↦
        ((x - t (j - 1)) / (t (j + (p : ℤ)) - t (j - 1))) * zBasis t p j x +
          ((t (j + (p : ℤ) + 1) - x) / (t (j + (p : ℤ) + 1) - t j)) *
            zBasis t p (j + 1) x := funext fun x ↦ zBasis_succ t p j x
    have hm_L : knotMult t (j - 1) (j + (p : ℤ)) τ₀ ≤ p + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc le_rfl (by omega)))).trans hm_succ
    have hm_R : knotMult t j (j + (p : ℤ) + 1) τ₀ ≤ p + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc (by omega) le_rfl))).trans hm_succ
    by_cases hL : knotMult t (j - 1) (j + (p : ℤ)) τ₀ ≤ p
    · by_cases hR : knotMult t j (j + (p : ℤ) + 1) τ₀ ≤ p
      · rw [hsucc_fun]
        exact (((continuous_id.sub continuous_const).div_const _).continuousAt.mul (ih j hL)).add
          (((continuous_const.sub continuous_id).div_const _).continuousAt.mul
            (ih (j + 1) (by simpa [add_assoc, add_comm, add_left_comm] using hR)))
      · have hR_eq : knotMult t j (j + (p : ℤ) + 1) τ₀ = p + 1 := by omega
        by_cases htop : t (j + (p : ℤ) + 1) = τ₀
        · rw [hsucc_fun]
          exact (((continuous_id.sub continuous_const).div_const _).continuousAt.mul (ih j hL)).add
            (continuousAt_const_sub_mul_zBasis ht p (j + 1) τ₀ _ _ htop)
        · have hR_in : knotMult t j (j + (p : ℤ)) τ₀ = p + 1 := by
            have hd := knotMult_insert_right (t := t) (a := j) (b := j + (p : ℤ)) (by omega) τ₀
            rw [ite_eq_right htop, add_zero] at hd; exact hd.symm.trans hR_eq
          have hblock := knot_eq_of_knotMult_full (t := t) (a := j) (b := j + (p : ℤ))
            (by rw [hR_in]; omega)
          have hbot : t (j - 1) < τ₀ := lt_of_le_of_ne
            ((ht (by omega : j - 1 ≤ j)).trans_eq
              (hblock j (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))) fun heq ↦ by
              have hd := knotMult_insert_left (t := t) (a := j)
                (b := j + (p : ℤ) + 1) (by omega) τ₀
              rw [ite_eq_left heq, hR_eq] at hd; omega
          exact continuousAt_zBasis_of_block_eq ht p j τ₀ hbot hblock
            (lt_of_le_of_ne ((hblock (j + (p : ℤ))
              (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm.trans_le
              (ht (by omega))) (Ne.symm htop))
    · have hL_eq : knotMult t (j - 1) (j + (p : ℤ)) τ₀ = p + 1 := by omega
      by_cases hbot : t (j - 1) = τ₀
      · have htop_ne : t (j + (p : ℤ) + 1) ≠ τ₀ := fun heq ↦ by
          have hd := knotMult_insert_right (t := t) (a := j - 1) (b := j + (p : ℤ)) (by omega) τ₀
          rw [ite_eq_left heq, hL_eq] at hd; omega
        have hR_le : knotMult t (j + 1 - 1) (j + 1 + (p : ℤ)) τ₀ ≤ p := by
          have hdL := knotMult_insert_left (t := t) (a := j) (b := j + (p : ℤ)) (by omega) τ₀
          have hdR := knotMult_insert_right (t := t) (a := j) (b := j + (p : ℤ)) (by omega) τ₀
          rw [ite_eq_left hbot] at hdL; rw [ite_eq_right htop_ne, add_zero] at hdR
          rw [add_sub_cancel_right, add_right_comm, hdR]; omega
        rw [hsucc_fun]
        exact (continuousAt_linear_zero_mul_zBasis ht p j τ₀ _ _ hbot).add
          (((continuous_const.sub continuous_id).div_const _).continuousAt.mul (ih (j + 1) hR_le))
      · have hL_in : knotMult t j (j + (p : ℤ)) τ₀ = p + 1 := by
          have hd := knotMult_insert_left (t := t) (a := j) (b := j + (p : ℤ)) (by omega) τ₀
          rw [ite_eq_right hbot, add_zero] at hd; exact hd.symm.trans hL_eq
        have hblock := knot_eq_of_knotMult_full (t := t) (a := j) (b := j + (p : ℤ))
          (by rw [hL_in]; omega)
        have hbot_lt : t (j - 1) < τ₀ := lt_of_le_of_ne
          ((ht (by omega : j - 1 ≤ j)).trans_eq
            (hblock j (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))) hbot
        have htop_lt : τ₀ < t (j + (p : ℤ) + 1) := lt_of_le_of_ne
          ((hblock (j + (p : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm.trans_le
            (ht (by omega))) fun heq ↦ by
            have hd := knotMult_insert_right (t := t) (a := j - 1)
              (b := j + (p : ℤ)) (by omega) τ₀
            rw [ite_eq_left heq.symm, hL_eq] at hd; omega
        exact continuousAt_zBasis_of_block_eq ht p j τ₀ hbot_lt hblock htop_lt

private noncomputable def extKnotZ (Ξ : KnotVector) (z : ℤ) : ℝ :=
  if z < 0 then Ξ.firstKnot - 1 else Ξ.expandedKnot z.toNat

private lemma extKnotZ_monotone {Ξ : KnotVector} (h : Ξ.IsAdmissible) : Monotone (extKnotZ Ξ) := by
  intro a b hab; simp only [extKnotZ]; split_ifs with ha hb hb
  · exact le_rfl
  · have h0 : Ξ.firstKnot ≤ Ξ.expandedKnot b.toNat := by
      rw [firstKnot_def, ← Ξ.expandedKnot_eq_of_mem_block (i := 0) (by simp)
        (by rw [cumMult_zero]; exact h.mult_pos 0)]
      exact Ξ.expandedKnot_monotone h (Nat.zero_le _)
    linarith
  · omega
  · exact Ξ.expandedKnot_monotone h (Int.toNat_le_toNat hab)

private lemma basis_eq_zBasis_extKnotZ (Ξ : KnotVector) (d j : ℕ) (x : ℝ) :
    basis Ξ.expandedKnot d j x = zBasis (extKnotZ Ξ) d (1 + (j : ℤ)) x := by
  rw [zBasis_eq_basis_shift (extKnotZ Ξ) 1 d j x]
  congr 1; ext r; dsimp [extKnotZ]; rw [ite_eq_right (by omega)]
  congr 1; omega

private lemma knotMult_extKnotZ_interior {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    (l u : ℤ) : knotMult (extKnotZ Ξ) l u (Ξ.knot i) ≤ Ξ.mult i := by
  rw [knotMult_apply]
  have hsub : (Finset.Icc l u).filter (fun z ↦ extKnotZ Ξ z = Ξ.knot i) ⊆
      Finset.Ico (Ξ.prevCumMult i : ℤ) (Ξ.cumMult i : ℤ) := by
    intro z hz; rw [Finset.mem_filter] at hz
    have hfirst_lt : Ξ.firstKnot < Ξ.knot i := by
      rw [firstKnot_def]; exact h.strictMono_knot (show (0 : Fin _) < i from hi_pos)
    by_cases hz0 : z < 0
    · simp only [extKnotZ, hz0, ↓reduceIte] at hz; linarith
    · simp only [extKnotZ, hz0, ↓reduceIte] at hz
      have hblk := (Ξ.expandedKnot_eq_knot_iff h (show i < Fin.last Ξ.numIntervals from hi_lt)
        z.toNat).mp hz.2
      rw [Finset.mem_Ico]; omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Ico]; have hle := Ξ.prevCumMult_le_cumMult i
  rw [← Ξ.prevCumMult_add_mult i]; omega

/-- Algebraic derivative identity for `basisPoly` on any knot-free open interval `(a, b)`. -/
theorem derivative_basisPoly {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ k, τ k ≤ a ∨ b ≤ τ k) (p j : ℕ) :
    Polynomial.derivative (basisPoly τ a b (p + 1) j) =
      Polynomial.C ((p + 1 : ℝ) / (τ (j + p + 1) - τ j)) * basisPoly τ a b p j -
        Polynomial.C ((p + 1 : ℝ) / (τ (j + p + 2) - τ (j + 1))) *
          basisPoly τ a b p (j + 1) := by
  by_cases hex_lo : ∃ k, τ k ≤ a
  · by_cases hex_hi : ∃ k, b ≤ τ k
    · classical
      let m := Nat.find hex_hi; have hm_hi : b ≤ τ m := Nat.find_spec hex_hi
      obtain ⟨k₀, hk₀⟩ := hex_lo
      have hm_pos : 0 < m := by
        by_contra hz; have h0 : m = 0 := by omega
        linarith [(hτ (Nat.zero_le k₀)).trans hk₀, h0 ▸ hm_hi]
      have hm_lo : τ (m - 1) ≤ a := (hfree (m - 1)).resolve_right
        (Nat.find_min hex_hi (Nat.sub_lt hm_pos one_pos))
      let tZ : ℤ → ℝ := fun z ↦ if z < 0 then τ 0 else τ z.toNat
      have htZ : Monotone tZ := fun u v huv ↦ by
        dsimp [tZ]; split_ifs with h1 h2 h2
        · exact le_rfl
        · exact hτ (Nat.zero_le _)
        · omega
        · exact hτ (Int.toNat_le_toNat huv)
      have hshift (d r : ℕ) (y : ℝ) : basis τ d r y = zBasis tZ d (1 + (r : ℤ)) y := by
        rw [zBasis_eq_basis_shift tZ 1 d r y]
        congr 1; ext k; dsimp [tZ]; rw [ite_eq_right (by omega)]; congr 1; omega
      refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hab).mono fun x hx ↦ ?_)
      simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have hd_poly : HasDerivAt (basis τ (p + 1) j)
          ((Polynomial.derivative (basisPoly τ a b (p + 1) j)).eval x) x :=
        ((basisPoly τ a b (p + 1) j).hasDerivAt x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
            basis_eq_eval_basisPoly hfree (p + 1) j hy)
      have hx_span : x ∈ Set.Ioo (tZ ((m : ℤ) - 1)) (tZ (m : ℤ)) := by
        have ht_lo : tZ ((m : ℤ) - 1) = τ (m - 1) := by
          dsimp [tZ]; rw [ite_eq_right (by omega)]; congr 1; omega
        have ht_hi : tZ (m : ℤ) = τ m := by
          dsimp [tZ]; rw [ite_eq_right (by omega)]
        rw [ht_lo, ht_hi]; exact ⟨hm_lo.trans_lt hx.1, hx.2.trans_le hm_hi⟩
      have hd_z : HasDerivAt (basis τ (p + 1) j) (zBasisDeriv tZ p (1 + (j : ℤ)) x) x := by
        rw [show basis τ (p + 1) j = zBasis tZ (p + 1) (1 + (j : ℤ)) from
          funext (hshift (p + 1) j)]
        exact hasDerivAt_zBasis_succ htZ p (1 + (j : ℤ)) hx_span
      rw [hd_poly.unique hd_z, zBasisDeriv_apply]
      have ht1 : tZ ((1 + (j : ℤ)) + (p : ℤ)) = τ (j + p + 1) := by
        dsimp [tZ]; rw [ite_eq_right (by omega)]; congr 1; omega
      have ht2 : tZ ((1 + (j : ℤ)) - 1) = τ j := by
        dsimp [tZ]; rw [ite_eq_right (by omega)]; congr 1; omega
      have ht3 : tZ ((1 + (j : ℤ)) + (p : ℤ) + 1) = τ (j + p + 2) := by
        dsimp [tZ]; rw [ite_eq_right (by omega)]; congr 1; omega
      have ht4 : tZ (1 + (j : ℤ)) = τ (j + 1) := by
        dsimp [tZ]; rw [ite_eq_right (by omega)]; congr 1; omega
      rw [ht1, ht2, ht3, ht4, show 1 + (j : ℤ) + 1 = 1 + ((j + 1 : ℕ) : ℤ) by omega,
        ← hshift p j x, ← hshift p (j + 1) x,
        basis_eq_eval_basisPoly hfree p j hx, basis_eq_eval_basisPoly hfree p (j + 1) hx]
    · push Not at hex_hi
      have hzero (d r : ℕ) : basisPoly τ a b d r = 0 :=
        Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hab).mono fun x hx ↦ by
          simp only [Set.mem_ofPred_eq, Polynomial.eval_zero,
            ← basis_eq_eval_basisPoly hfree d r hx]
          exact basis_eq_zero_of_le hτ
            (((hfree (r + d + 1)).resolve_right
              (not_le_of_gt (hex_hi (r + d + 1)))).trans hx.1.le))
      rw [hzero (p + 1) j, hzero p j, hzero p (j + 1)]; simp
  · push Not at hex_lo
    have hzero (d r : ℕ) : basisPoly τ a b d r = 0 :=
      Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hab).mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, Polynomial.eval_zero, ← basis_eq_eval_basisPoly hfree d r hx]
        exact basis_eq_zero_of_lt hτ
          (hx.2.trans_le ((hfree r).resolve_left (not_le_of_gt (hex_lo r)))))
    rw [hzero (p + 1) j, hzero p j, hzero p (j + 1)]; simp

private lemma basis_eq_eval_basisPoly_on_Ico {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    (e : Fin Ξ.numIntervals) (d j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (Ξ.knot e.castSucc) (Ξ.knot e.succ)) :
    basis Ξ.expandedKnot d j x =
      (basisPoly Ξ.expandedKnot (Ξ.knot e.castSucc) (Ξ.knot e.succ) d j).eval x := by
  have hab : Ξ.knot e.castSucc < Ξ.knot e.succ := h.strictMono_knot Fin.castSucc_lt_succ
  have hfree := expandedKnot_le_or_ge_knotSpan h e
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · let P := basisPoly Ξ.expandedKnot (Ξ.knot e.castSucc) (Ξ.knot e.succ) d j
    have hlim_poly : Filter.Tendsto (fun y ↦ P.eval y)
        (nhdsWithin (Ξ.knot e.castSucc) (Set.Ioo (Ξ.knot e.castSucc) (Ξ.knot e.succ)))
        (nhds (P.eval (Ξ.knot e.castSucc))) := (poly_cont P).continuousWithinAt.tendsto
    have hlim_basis : Filter.Tendsto (basis Ξ.expandedKnot d j)
        (nhdsWithin (Ξ.knot e.castSucc) (Set.Ioo (Ξ.knot e.castSucc) (Ξ.knot e.succ)))
        (nhds (basis Ξ.expandedKnot d j (Ξ.knot e.castSucc))) := by
      have hcont : ContinuousWithinAt (basis Ξ.expandedKnot d j) (Set.Ici (Ξ.knot e.castSucc))
          (Ξ.knot e.castSucc) := by
        simpa [funext fun y ↦ basis_eq_zBasis_extKnotZ Ξ d j y] using
          continuousWithinAt_Ici_zBasis (extKnotZ Ξ) d (1 + (j : ℤ)) (Ξ.knot e.castSucc)
      exact hcont.tendsto.mono_left (nhdsWithin_mono _ (fun _ hy ↦ hy.1.le))
    have hne : (nhdsWithin (Ξ.knot e.castSucc)
        (Set.Ioo (Ξ.knot e.castSucc) (Ξ.knot e.succ))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ Set.left_mem_Icc.mpr hab.le)
    exact tendsto_nhds_unique hlim_basis (hlim_poly.congr' (Filter.eventually_of_mem
      self_mem_nhdsWithin fun y hy ↦ (basis_eq_eval_basisPoly hfree d j hy).symm))
  · exact basis_eq_eval_basisPoly hfree d j ⟨hx_gt, hx.2⟩

private noncomputable def clampedZKnots (Ξ : KnotVector) (z : ℤ) : ℝ :=
  if z + (Ξ.degree : ℤ) < 0 then Ξ.firstKnot else Ξ.expandedKnot (z + (Ξ.degree : ℤ)).toNat

private lemma isClampedKnotVector_clampedZKnots {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    IsClampedKnotVector (clampedZKnots Ξ) Ξ.degree Ξ.numBasis Ξ.firstKnot Ξ.lastKnot := by
  have hadm := h.isAdmissible
  refine ⟨h.degree_add_one_le_numBasis, h.firstKnot_lt_lastKnot, fun u v huv ↦ ?_,
    fun k hk ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · dsimp [clampedZKnots]; split_ifs with h1 h2 h2
    · exact le_rfl
    · rw [firstKnot_def, ← Ξ.expandedKnot_eq_of_mem_block (i := 0) (by simp)
        (by rw [cumMult_zero]; exact hadm.mult_pos 0)]
      exact Ξ.expandedKnot_monotone hadm (Nat.zero_le _)
    · omega
    · exact Ξ.expandedKnot_monotone hadm (Int.toNat_le_toNat (by omega))
  · rw [Finset.mem_Icc] at hk; dsimp [clampedZKnots]; rw [ite_eq_right (by omega)]
    exact h.expandedKnot_eq_firstKnot_of_le (by omega)
  · dsimp [clampedZKnots]; rw [ite_eq_right (by omega)]
    have h1lt : 1 < Ξ.numIntervals + 1 := by have := hadm.numIntervals_pos; omega
    have hblk : Ξ.knot 0 < Ξ.expandedKnot (1 + Ξ.degree) := by
      have hlt := hadm.strictMono_knot (by change (0 : ℕ) < 1; omega :
        (0 : Fin (Ξ.numIntervals + 1)) < ⟨1, h1lt⟩)
      refine hlt.trans_le ((Ξ.knot_le_expandedKnot_iff hadm ⟨1, h1lt⟩ _).mpr ?_)
      rw [prevCumMult_eq_sum_lt, show Finset.univ.filter (fun m : Fin (Ξ.numIntervals + 1) ↦
          m < ⟨1, h1lt⟩) = {0} by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]; exact Nat.lt_one_iff,
        Finset.sum_singleton, h.mult_zero]; omega
    rw [firstKnot_def]; simpa [show (1 + (Ξ.degree : ℤ)).toNat = 1 + Ξ.degree by omega] using hblk
  · dsimp [clampedZKnots]; have hN := h.numBasis_pos; have hdeg := h.degree_add_one_le_numBasis
    rw [ite_eq_right (by omega), show ((Ξ.numBasis : ℤ) - (Ξ.degree : ℤ) - 1 +
        (Ξ.degree : ℤ)).toNat = Ξ.numBasis - 1 by omega]
    let eLast : Fin Ξ.numIntervals := ⟨Ξ.numIntervals - 1, Nat.sub_lt hadm.numIntervals_pos one_pos⟩
    have heSucc : eLast.succ = Fin.last Ξ.numIntervals := by
      ext; simp only [eLast, Fin.val_succ, Fin.val_last]; have := hadm.numIntervals_pos; omega
    have hcum : Ξ.numBasis - 1 < Ξ.cumMult eLast.castSucc := by
      rw [← prevCumMult_succ, heSucc, h.prevCumMult_last]; omega
    rw [lastKnot_def]
    exact ((Ξ.expandedKnot_le_knot_iff hadm (Fin.castSucc_lt_last eLast) _).mpr hcum).trans_lt
      (hadm.strictMono_knot (Fin.castSucc_lt_last eLast))
  · rw [Finset.mem_Icc] at hk; dsimp [clampedZKnots]; rw [ite_eq_right (by omega)]
    exact h.expandedKnot_eq_lastKnot_of_ge (by omega)

private lemma basis_eq_zBasis_clampedZKnots (Ξ : KnotVector) (j : ℕ) (y : ℝ) :
    basis Ξ.expandedKnot Ξ.degree j y =
      zBasis (clampedZKnots Ξ) Ξ.degree (1 - (Ξ.degree : ℤ) + (j : ℤ)) y := by
  rw [zBasis_eq_basis_shift (clampedZKnots Ξ) (1 - (Ξ.degree : ℤ)) Ξ.degree j y]
  congr 1; ext r; dsimp [clampedZKnots]; rw [ite_eq_right (by omega)]; congr 1; omega

private lemma clampedBasisFun_eq_eval_basisPoly_on_last {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    (j : ℕ) :
    let eLast : Fin Ξ.numIntervals :=
      ⟨Ξ.numIntervals - 1, Nat.sub_lt h.isAdmissible.numIntervals_pos one_pos⟩
    clampedBasisFun Ξ j Ξ.lastKnot =
      (basisPoly Ξ.expandedKnot (Ξ.knot eLast.castSucc) (Ξ.knot eLast.succ) Ξ.degree j).eval
        Ξ.lastKnot := by
  intro eLast; have hadm := h.isAdmissible
  have heSucc : eLast.succ = Fin.last Ξ.numIntervals := by
    ext; simp only [eLast, Fin.val_succ, Fin.val_last]; have := hadm.numIntervals_pos; omega
  have hfree := expandedKnot_le_or_ge_knotSpan hadm eLast
  have htC := isClampedKnotVector_clampedZKnots h
  have hlim_basis : Filter.Tendsto (basis Ξ.expandedKnot Ξ.degree j)
      (nhdsWithin Ξ.lastKnot (Set.Iio Ξ.lastKnot))
      (nhds (if j = Ξ.numBasis - 1 then 1 else 0)) := by
    rw [show basis Ξ.expandedKnot Ξ.degree j =
        zBasis (clampedZKnots Ξ) Ξ.degree (1 - (Ξ.degree : ℤ) + (j : ℤ)) from
      funext (basis_eq_zBasis_clampedZKnots Ξ j)]
    by_cases hj : j = Ξ.numBasis - 1
    · subst hj; rw [ite_eq_left rfl, show 1 - (Ξ.degree : ℤ) + ((Ξ.numBasis - 1 : ℕ) : ℤ) =
          (Ξ.numBasis : ℤ) - (Ξ.degree : ℤ) by have := h.numBasis_pos; omega]
      exact tendsto_zBasis_clamped_right_endpoint htC
    · rw [ite_eq_right hj]
      exact tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne htC (fun heq ↦ hj (by
        have := h.numBasis_pos; omega))
  let P := basisPoly Ξ.expandedKnot (Ξ.knot eLast.castSucc) (Ξ.knot eLast.succ) Ξ.degree j
  have hlim_poly : Filter.Tendsto (fun y ↦ P.eval y) (nhdsWithin Ξ.lastKnot (Set.Iio Ξ.lastKnot))
      (nhds (P.eval Ξ.lastKnot)) := (poly_cont P).continuousWithinAt.tendsto
  have hlim_poly' : Filter.Tendsto (basis Ξ.expandedKnot Ξ.degree j)
      (nhdsWithin Ξ.lastKnot (Set.Iio Ξ.lastKnot)) (nhds (P.eval Ξ.lastKnot)) := by
    refine hlim_poly.congr' ?_
    have hlt_e : Ξ.knot eLast.castSucc < Ξ.lastKnot := by
      rw [lastKnot_def, ← heSucc]; exact hadm.strictMono_knot Fin.castSucc_lt_succ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt_e)] with y hy1 hy2
    exact (basis_eq_eval_basisPoly hfree Ξ.degree j ⟨hy2, by rwa [heSucc, ← lastKnot_def]⟩).symm
  have hne : (nhdsWithin Ξ.lastKnot (Set.Iio Ξ.lastKnot)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  rw [clampedBasisFun_lastKnot h j]; exact tendsto_nhds_unique hlim_basis hlim_poly'

private lemma iterate_derivative_sub (k : ℕ) (P Q : ℝ[X]) :
    Polynomial.derivative^[k] (P - Q) =
      Polynomial.derivative^[k] P - Polynomial.derivative^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_sub,
      ← Function.iterate_succ_apply' Polynomial.derivative,
      ← Function.iterate_succ_apply' Polynomial.derivative]

private lemma iterate_derivative_C_mul (k : ℕ) (c : ℝ) (P : ℝ[X]) :
    Polynomial.derivative^[k] (Polynomial.C c * P) =
      Polynomial.C c * Polynomial.derivative^[k] P := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative]

private lemma eq_iteratedDeriv_across_knot_basisPoly_aux {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    (d k j : ℕ) (hk : k + Ξ.mult i ≤ d) :
    iteratedDeriv k (fun x ↦
      (basisPoly Ξ.expandedKnot (Ξ.knot ⟨i.val - 1, by omega⟩) (Ξ.knot i) d j).eval x)
        (Ξ.knot i) =
      iteratedDeriv k (fun x ↦
        (basisPoly Ξ.expandedKnot (Ξ.knot i) (Ξ.knot ⟨i.val + 1, by omega⟩) d j).eval x)
        (Ξ.knot i) := by
  have hdata : Ξ.knot ⟨i.val - 1, by omega⟩ < Ξ.knot i ∧
      Ξ.knot i < Ξ.knot ⟨i.val + 1, by omega⟩ ∧
      (∀ m, Ξ.expandedKnot m ≤ Ξ.knot ⟨i.val - 1, by omega⟩ ∨ Ξ.knot i ≤ Ξ.expandedKnot m) ∧
      (∀ m, Ξ.expandedKnot m ≤ Ξ.knot i ∨
        Ξ.knot ⟨i.val + 1, by omega⟩ ≤ Ξ.expandedKnot m) := by
    let eL : Fin Ξ.numIntervals := ⟨i.val - 1, by omega⟩
    let eR : Fin Ξ.numIntervals := ⟨i.val, hi_lt⟩
    have heL_cast : eL.castSucc = ⟨i.val - 1, by omega⟩ := by ext; rfl
    have heL_succ : eL.succ = i := by ext; simp [eL]; omega
    have heR_cast : eR.castSucc = i := by ext; rfl
    have heR_succ : eR.succ = ⟨i.val + 1, by omega⟩ := by ext; rfl
    exact ⟨by simpa [heL_cast, heL_succ] using h.strictMono_knot (Fin.castSucc_lt_succ (i := eL)),
      by simpa [heR_cast, heR_succ] using h.strictMono_knot (Fin.castSucc_lt_succ (i := eR)),
      by simpa [heL_cast, heL_succ] using expandedKnot_le_or_ge_knotSpan h eL,
      by simpa [heR_cast, heR_succ] using expandedKnot_le_or_ge_knotSpan h eR⟩
  rcases hdata with ⟨habL, habR, hfreeL, hfreeR⟩
  induction k generalizing d j with
  | zero =>
    simp only [iteratedDeriv_zero]
    have hcont : ContinuousAt (basis Ξ.expandedKnot d j) (Ξ.knot i) := by
      rw [show basis Ξ.expandedKnot d j = zBasis (extKnotZ Ξ) d (1 + (j : ℤ)) from
        funext (basis_eq_zBasis_extKnotZ Ξ d j)]
      exact continuousAt_zBasis_of_knotMult_le (extKnotZ_monotone h) d (1 + (j : ℤ)) (Ξ.knot i)
        ((knotMult_extKnotZ_interior h hi_pos hi_lt _ _).trans (by omega))
    let PL := basisPoly Ξ.expandedKnot (Ξ.knot ⟨i.val - 1, by omega⟩) (Ξ.knot i) d j
    let PR := basisPoly Ξ.expandedKnot (Ξ.knot i) (Ξ.knot ⟨i.val + 1, by omega⟩) d j
    have hlimL : Filter.Tendsto (basis Ξ.expandedKnot d j)
        (nhdsWithin (Ξ.knot i) (Set.Iio (Ξ.knot i))) (nhds (PL.eval (Ξ.knot i))) := by
      refine (poly_cont PL).continuousWithinAt.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds habL)] with y hy1 hy2
      exact (basis_eq_eval_basisPoly hfreeL d j ⟨hy2, hy1⟩).symm
    have hlimR : Filter.Tendsto (basis Ξ.expandedKnot d j)
        (nhdsWithin (Ξ.knot i) (Set.Ioi (Ξ.knot i))) (nhds (PR.eval (Ξ.knot i))) := by
      refine (poly_cont PR).continuousWithinAt.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds habR)] with y hy1 hy2
      exact (basis_eq_eval_basisPoly hfreeR d j ⟨hy1, hy2⟩).symm
    have hneL : (nhdsWithin (Ξ.knot i) (Set.Iio (Ξ.knot i))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    have hneR : (nhdsWithin (Ξ.knot i) (Set.Ioi (Ξ.knot i))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
    exact (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlimL).symm.trans
      (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlimR)
  | succ k ih =>
    obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by have := h.mult_pos i; omega⟩
    have hmono := Ξ.expandedKnot_monotone h
    simp only [Polynomial.iteratedDeriv, Function.iterate_succ_apply]
    rw [derivative_basisPoly hmono habL hfreeL q j, derivative_basisPoly hmono habR hfreeR q j]
    have hstep (m : ℕ) := ih q m (by omega) habL habR hfreeL hfreeR
    simp only [Polynomial.iteratedDeriv] at hstep
    rw [iterate_derivative_sub, iterate_derivative_sub, iterate_derivative_C_mul,
      iterate_derivative_C_mul, iterate_derivative_C_mul, iterate_derivative_C_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hstep j, hstep (j + 1)]

/-- **Global interior derivative matching for `basisPoly`**: for every interior breakpoint `i`,
every `j`, and every `k + Ξ.mult i ≤ Ξ.degree`, left and right `k`-th derivatives match. -/
theorem eq_iteratedDeriv_across_knot_basisPoly {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {k : ℕ} (hk : k + Ξ.mult i ≤ Ξ.degree) (j : ℕ) :
    iteratedDeriv k (fun x ↦
      (basisPoly Ξ.expandedKnot (Ξ.knot ⟨i.val - 1, by omega⟩) (Ξ.knot i) Ξ.degree j).eval x)
        (Ξ.knot i) =
      iteratedDeriv k (fun x ↦
        (basisPoly Ξ.expandedKnot (Ξ.knot i) (Ξ.knot ⟨i.val + 1, by omega⟩) Ξ.degree j).eval x)
        (Ξ.knot i) :=
  eq_iteratedDeriv_across_knot_basisPoly_aux h hi_pos hi_lt Ξ.degree k j hk

private lemma eq_iteratedDeriv_across_knot_basisPoly_span {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {k : ℕ} (hk : k + Ξ.mult i ≤ Ξ.degree) (j : ℕ) :
    let eL : Fin Ξ.numIntervals := ⟨i.val - 1, by omega⟩
    let eR : Fin Ξ.numIntervals := ⟨i.val, hi_lt⟩
    iteratedDeriv k (fun x ↦
      (basisPoly Ξ.expandedKnot (Ξ.knot eL.castSucc) (Ξ.knot eL.succ) Ξ.degree j).eval x)
        (Ξ.knot i) =
      iteratedDeriv k (fun x ↦
        (basisPoly Ξ.expandedKnot (Ξ.knot eR.castSucc) (Ξ.knot eR.succ) Ξ.degree j).eval x)
        (Ξ.knot i) := by
  intro eL eR
  rw [show eL.succ = i by ext; simp [eL]; omega, show eR.castSucc = i by ext; rfl,
    show eR.succ = ⟨i.val + 1, by omega⟩ by ext; rfl]
  exact eq_iteratedDeriv_across_knot_basisPoly h hi_pos hi_lt hk j

/-- At an interior breakpoint `i`, `Ξ.derivJumpAt i hi_pos hi_lt k j = 0` for all `j` whenever
`k + Ξ.mult i ≤ Ξ.degree`. -/
theorem derivJumpAt_eq_zero_of_add_mult_le_degree {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {k : ℕ} (hk : k + Ξ.mult i ≤ Ξ.degree) (j : ℕ) :
    Ξ.derivJumpAt i hi_pos hi_lt k j = 0 := by
  rw [derivJumpAt_def, rightDerivAt_def, leftDerivAt_def,
    eq_iteratedDeriv_across_knot_basisPoly h hi_pos hi_lt hk j, sub_self]

theorem isPiecewisePolySpline_clampedBasisFun {Ξ : KnotVector} (h : Ξ.IsClampedGrid) (j : ℕ) :
    IsPiecewisePolySpline Ξ (clampedBasisFun Ξ j) := by
  have hadm := h.isAdmissible
  refine ⟨fun x hx ↦ clampedBasisFun_eq_zero_of_notMem h j hx,
    fun e ↦ basisPoly Ξ.expandedKnot (Ξ.knot e.castSucc) (Ξ.knot e.succ) Ξ.degree j,
    fun _ ↦ natDegree_basisPoly_le _ _ _ _ _,
    fun e x hx ↦ ?_, fun _ ↦ clampedBasisFun_eq_eval_basisPoly_on_last h j,
    fun i hi_pos hi_lt k hk ↦ eq_iteratedDeriv_across_knot_basisPoly_span hadm hi_pos hi_lt hk j⟩
  have hx_lt : x < Ξ.lastKnot := by
    rw [lastKnot_def]; exact hx.2.trans_le (hadm.strictMono_knot.monotone (Fin.le_last e.succ))
  rw [clampedBasisFun_eq_basis_of_lt h j hx_lt]; exact basis_eq_eval_basisPoly_on_Ico hadm e _ j hx

private lemma isPiecewisePolySpline_of_mem_splineSpace {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    {f : ℝ → ℝ} (hf : f ∈ splineSpace Ξ) : IsPiecewisePolySpline Ξ f := by
  rw [mem_splineSpace_iff] at hf; obtain ⟨c, rfl⟩ := hf; have hadm := h.isAdmissible
  refine ⟨fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [clampedBasisFun_eq_zero_of_notMem h j.val hx, mul_zero],
    fun e ↦ ∑ j : Fin Ξ.numBasis, Polynomial.C (c j) *
      basisPoly Ξ.expandedKnot (Ξ.knot e.castSucc) (Ξ.knot e.succ) Ξ.degree j.val,
    fun e ↦ (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_basisPoly_le _ _ _ _ _)),
    fun e x hx ↦ ?_, fun _ ↦ ?_, fun i hi_pos hi_lt k hk ↦ ?_⟩
  · have hx_lt : x < Ξ.lastKnot := by
      rw [lastKnot_def]; exact hx.2.trans_le (hadm.strictMono_knot.monotone (Fin.le_last e.succ))
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [clampedBasisFun_eq_basis_of_lt h j.val hx_lt,
      basis_eq_eval_basisPoly_on_Ico hadm e _ j.val hx]
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (c j * ·) (by simpa only using clampedBasisFun_eq_eval_basisPoly_on_last h j.val)
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hcd (e' : Fin Ξ.numIntervals) (j : Fin Ξ.numBasis) :
        ContDiffAt ℝ k (fun x ↦ c j * (basisPoly Ξ.expandedKnot
          (Ξ.knot e'.castSucc) (Ξ.knot e'.succ) Ξ.degree j.val).eval x) (Ξ.knot i) :=
      contDiffAt_const.mul (poly_contDiffAt _ k _)
    rw [iteratedDeriv_fun_sum (fun j _ ↦ hcd ⟨i.val - 1, by omega⟩ j),
      iteratedDeriv_fun_sum (fun j _ ↦ hcd ⟨i.val, hi_lt⟩ j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [iteratedDeriv_const_mul_field]
      exact congrArg (c j * ·)
        (eq_iteratedDeriv_across_knot_basisPoly_span hadm hi_pos hi_lt hk j.val)

/-- **Global linear independence** of `{clampedBasisFun Ξ i | i < Ξ.numBasis}` on `ℝ`. -/
theorem linearIndependent_clampedBasisFun {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    LinearIndependent ℝ (fun i : Fin Ξ.numBasis ↦ clampedBasisFun Ξ i.val) := by
  let tC := clampedZKnots Ξ; have htC := isClampedKnotVector_clampedZKnots h
  have hsupp : ∀ i ∈ Finset.Icc (1 - (Ξ.degree : ℤ)) ((Ξ.numBasis : ℤ) - (Ξ.degree : ℤ)),
      tC (i - 1) < tC (i + (Ξ.degree : ℤ)) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; dsimp [tC, clampedZKnots]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    let r := (i - 1 + (Ξ.degree : ℤ)).toNat
    simpa [r, show (i + (Ξ.degree : ℤ) + (Ξ.degree : ℤ)).toNat = r + Ξ.degree + 1 by omega] using
      h.expandedKnot_lt_add_succ (by omega : r < Ξ.numBasis)
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ x ∈ Set.Ico Ξ.firstKnot Ξ.lastKnot,
      ∑ j ∈ Finset.Icc (1 - (Ξ.degree : ℤ)) ((Ξ.numBasis : ℤ) - (Ξ.degree : ℤ)),
        (if hj : 0 ≤ j - (1 - (Ξ.degree : ℤ)) ∧ (j - (1 - (Ξ.degree : ℤ))).toNat < Ξ.numBasis
          then c ⟨(j - (1 - (Ξ.degree : ℤ))).toNat, hj.2⟩ else 0) * zBasis tC Ξ.degree j x = 0 := by
    intro x hx; have hval := congr_fun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval; rw [← hval]
    refine Finset.sum_bij (fun j hj ↦ ⟨(j - (1 - (Ξ.degree : ℤ))).toNat,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [Finset.mem_Icc] at hj₁ hj₂; have h1 := congrArg Fin.val heq; simp at h1; omega)
      (fun r _ ↦ ⟨1 - (Ξ.degree : ℤ) + (r.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by ext; simp⟩) (fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj
    have hgood : 0 ≤ j - (1 - (Ξ.degree : ℤ)) ∧ (j - (1 - (Ξ.degree : ℤ))).toNat < Ξ.numBasis :=
      ⟨by omega, by omega⟩
    rw [dite_eq_left hgood]; congr 1
    let idx := (j - (1 - (Ξ.degree : ℤ))).toNat
    rw [clampedBasisFun_eq_basis_of_lt h idx hx.2, basis_eq_zBasis_clampedZKnots Ξ idx x,
      show 1 - (Ξ.degree : ℤ) + (idx : ℤ) = j by omega]
  have hzero := eq_zero_of_sum_zBasis_clamped_eq_zero htC hsupp _ hsum
  intro r
  have hz := hzero (1 - (Ξ.degree : ℤ) + (r.val : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [dite_eq_left (by omega)] at hz; convert hz using 2; ext; simp

private def polyTupleSubmodule (Ξ : KnotVector) :
    Submodule ℝ (Fin Ξ.numIntervals → Polynomial ℝ) where
  carrier := {P | (∀ e, (P e).natDegree ≤ Ξ.degree) ∧
    (∀ i : Fin (Ξ.numIntervals + 1),
      ∀ (_hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals),
      ∀ k, k + Ξ.mult i ≤ Ξ.degree →
        iteratedDeriv k (fun x ↦ (P ⟨i.val - 1, by omega⟩).eval x) (Ξ.knot i) =
          iteratedDeriv k (fun x ↦ (P ⟨i.val, hi_lt⟩).eval x) (Ξ.knot i))}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' {P₁ P₂} h₁ h₂ :=
    ⟨fun e ↦ (Polynomial.natDegree_add_le _ _).trans (max_le (h₁.1 e) (h₂.1 e)),
    fun i hi_pos hi_lt k hk ↦ by
      change iteratedDeriv k (fun x ↦ ((P₁ + P₂) ⟨i.val - 1, by omega⟩).eval x) (Ξ.knot i) =
          iteratedDeriv k (fun x ↦ ((P₁ + P₂) ⟨i.val, hi_lt⟩).eval x) (Ξ.knot i)
      simp only [Pi.add_apply, Polynomial.eval_add,
        iteratedDeriv_fun_add (poly_contDiffAt _ k _) (poly_contDiffAt _ k _),
        h₁.2 i hi_pos hi_lt k hk, h₂.2 i hi_pos hi_lt k hk]⟩
  smul_mem' c {P} h := ⟨fun e ↦ (Polynomial.natDegree_smul_le c (P e)).trans (h.1 e),
    fun i hi_pos hi_lt k hk ↦ by
      change iteratedDeriv k (fun x ↦ ((c • P) ⟨i.val - 1, by omega⟩).eval x) (Ξ.knot i) =
          iteratedDeriv k (fun x ↦ ((c • P) ⟨i.val, hi_lt⟩).eval x) (Ξ.knot i)
      simp only [Pi.smul_apply, smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        iteratedDeriv_const_mul_field]
      congr 1; exact h.2 i hi_pos hi_lt k hk⟩

private noncomputable def polyOfCoeffs (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] Polynomial ℝ where
  toFun c := ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.val
  map_add' c₁ c₂ := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_eq_C_mul, mul_assoc]

private lemma poly_eq_polyOfCoeffs {d : ℕ} {P : Polynomial ℝ} (hP : P.natDegree + 1 ≤ d) :
    P = polyOfCoeffs d (fun k ↦ P.coeff k.val) := by
  dsimp [polyOfCoeffs]
  have h := Polynomial.as_sum_range' P d hP
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ Polynomial.monomial r (P.coeff r)) d] at h
  conv_lhs => rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm

private noncomputable def jumpParamMap (Ξ : KnotVector) :
    ((Fin (Ξ.degree + 1) → ℝ) ×
      (∀ j : Fin (Ξ.numIntervals - 1),
        Fin (Ξ.mult ⟨j.val + 1, by omega⟩) → ℝ)) →ₗ[ℝ]
      (Fin Ξ.numIntervals → Polynomial ℝ) where
  toFun pair e :=
    polyOfCoeffs (Ξ.degree + 1) pair.1 +
      ∑ j : Fin (Ξ.numIntervals - 1),
        if j.val < e.val then
          (Polynomial.X - Polynomial.C (Ξ.knot ⟨j.val + 1, by omega⟩)) ^
            (Ξ.degree + 1 - Ξ.mult ⟨j.val + 1, by omega⟩) *
          polyOfCoeffs (Ξ.mult ⟨j.val + 1, by omega⟩) (pair.2 j)
        else 0
  map_add' p₁ p₂ := by
    funext e; simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    refine congrArg (polyOfCoeffs (Ξ.degree + 1) p₁.1 + polyOfCoeffs (Ξ.degree + 1) p₂.1 + ·) ?_
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [ring; simp]
  map_smul' a p := by
    funext e
    have h1 : (a • p).1 = a • p.1 := rfl
    have h2 : (a • p).2 = a • p.2 := rfl
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_add, LinearMap.map_smul, Finset.smul_sum, RingHom.id_apply]
    refine congrArg (a • polyOfCoeffs (Ξ.degree + 1) p.1 + ·) ?_
    exact Finset.sum_congr rfl fun j _ ↦ by
      split_ifs <;> [exact mul_smul_comm _ _ _; simp]

private lemma polyTupleSubmodule_le_range_jumpParamMap {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    polyTupleSubmodule Ξ ≤ LinearMap.range (jumpParamMap Ξ) := by
  intro P hP; have hadm := h.isAdmissible; have hm := hadm.numIntervals_pos
  have hP0 : (P ⟨0, hm⟩).natDegree + 1 ≤ Ξ.degree + 1 := Nat.succ_le_succ (hP.1 ⟨0, hm⟩)
  let Q : ∀ j : Fin (Ξ.numIntervals - 1), Polynomial ℝ := fun j ↦
    let i : Fin (Ξ.numIntervals + 1) := ⟨j.val + 1, by omega⟩
    (P ⟨j.val + 1, by omega⟩ - P ⟨j.val, by omega⟩) /ₘ
      ((Polynomial.X - Polynomial.C (Ξ.knot i)) ^ (Ξ.degree + 1 - Ξ.mult i))
  have hQ_eq (j : Fin (Ξ.numIntervals - 1)) :
      let i : Fin (Ξ.numIntervals + 1) := ⟨j.val + 1, by omega⟩
      (Polynomial.X - Polynomial.C (Ξ.knot i)) ^ (Ξ.degree + 1 - Ξ.mult i) * Q j =
        P ⟨j.val + 1, by omega⟩ - P ⟨j.val, by omega⟩ := by
    intro i
    have hmonic : ((Polynomial.X - Polynomial.C (Ξ.knot i)) ^ (Ξ.degree + 1 - Ξ.mult i)).Monic :=
      (Polynomial.monic_X_sub_C _).pow _
    have hdvd : (Polynomial.X - Polynomial.C (Ξ.knot i)) ^ (Ξ.degree + 1 - Ξ.mult i) ∣
        (P ⟨j.val + 1, by omega⟩ - P ⟨j.val, by omega⟩) := by
      rw [Polynomial.X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
      intro k hk; have hle_m := hadm.mult_le i
      have hderiv := hP.2 i (by simp [i]) (by simp [i]; omega) k (by omega)
      have hfac : (k.factorial : ℝ) *
          (Polynomial.hasseDeriv k (P ⟨j.val + 1, by omega⟩ - P ⟨j.val, by omega⟩)).eval
            (Ξ.knot i) = 0 := by
        rw [← Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv]
        simp only [Polynomial.eval_sub, iteratedDeriv_fun_sub (poly_contDiffAt _ k _)
          (poly_contDiffAt _ k _), sub_eq_zero]
        simpa [i] using hderiv.symm
      exact (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr hdvd
    rw [← zero_add (_ * Q j), ← hmod]
    exact Polynomial.modByMonic_add_div (P ⟨j.val + 1, by omega⟩ - P ⟨j.val, by omega⟩) _
  have hQ_deg (j : Fin (Ξ.numIntervals - 1)) :
      (Q j).natDegree + 1 ≤ Ξ.mult ⟨j.val + 1, by omega⟩ := by
    let i : Fin (Ξ.numIntervals + 1) := ⟨j.val + 1, by omega⟩
    have hm_pos := hadm.mult_pos ⟨j.val + 1, by omega⟩
    have hm_le := hadm.mult_le ⟨j.val + 1, by omega⟩
    by_cases hq0 : Q j = 0
    · rw [hq0, Polynomial.natDegree_zero]; omega
    · have hmonic : ((Polynomial.X - Polynomial.C (Ξ.knot i)) ^ (Ξ.degree + 1 - Ξ.mult i)).Monic :=
        (Polynomial.monic_X_sub_C _).pow _
      have hdeg_pow : ((Polynomial.X - Polynomial.C (Ξ.knot i)) ^
          (Ξ.degree + 1 - Ξ.mult i)).natDegree = Ξ.degree + 1 - Ξ.mult i := by
        rw [Polynomial.natDegree_pow' (by simp [Polynomial.leadingCoeff_X_sub_C]),
          Polynomial.natDegree_X_sub_C, mul_one]
      have hdeg_mul := (Polynomial.natDegree_mul hmonic.ne_zero hq0).trans (by rw [hdeg_pow])
      have hdeg_rhs : (P ⟨j.val + 1, by omega⟩ - P ⟨j.val, by omega⟩).natDegree ≤ Ξ.degree :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hP.1 _) (hP.1 _))
      have hmul := hQ_eq j; dsimp only at hmul; rw [hmul] at hdeg_mul
      change (P ⟨j.val + 1, _⟩ - P ⟨j.val, _⟩).natDegree =
        Ξ.degree + 1 - Ξ.mult ⟨j.val + 1, _⟩ + (Q j).natDegree at hdeg_mul
      omega
  refine ⟨(fun k ↦ (P ⟨0, hm⟩).coeff k.val, fun j k ↦ (Q j).coeff k.val), ?_⟩
  ext e; dsimp [jumpParamMap]; rw [← poly_eq_polyOfCoeffs hP0]
  have hsum_j : ∑ j : Fin (Ξ.numIntervals - 1),
      (if j.val < e.val then
        (Polynomial.X - Polynomial.C (Ξ.knot ⟨j.val + 1, by omega⟩)) ^
          (Ξ.degree + 1 - Ξ.mult ⟨j.val + 1, by omega⟩) *
          polyOfCoeffs (Ξ.mult ⟨j.val + 1, by omega⟩) (fun k ↦ (Q j).coeff k.val)
      else 0) =
      ∑ j : Fin e.val, (P ⟨j.val + 1, by have := j.isLt; have := e.isLt; omega⟩ -
        P ⟨j.val, by have := j.isLt; have := e.isLt; omega⟩) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin (Ξ.numIntervals - 1)) hj ↦
        ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (by rw [Fin.ext_iff] at heq; exact heq))
      (fun r _ ↦ ⟨⟨r.val, by have := e.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, by ext; simp⟩) (fun j hj ↦ ?_)
    rw [← poly_eq_polyOfCoeffs (hQ_deg j)]; exact hQ_eq j
  have htelesc (k : ℕ) (hk : k < Ξ.numIntervals) :
      ∑ j : Fin k, (P ⟨j.val + 1, by have := j.isLt; omega⟩ -
        P ⟨j.val, by have := j.isLt; omega⟩) = P ⟨k, hk⟩ - P ⟨0, hm⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc]
      rw [ih (by omega)]; simp only [Fin.val_last]; ring
  rw [hsum_j, htelesc e.val e.isLt]; simp

private lemma finrank_polyTupleSubmodule_le {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Module.finrank ℝ (polyTupleSubmodule Ξ) ≤ Ξ.numBasis := by
  have hle_dom := LinearMap.finrank_range_le (jumpParamMap Ξ)
  have hfin_dom : Module.finrank ℝ ((Fin (Ξ.degree + 1) → ℝ) ×
      (∀ j : Fin (Ξ.numIntervals - 1), Fin (Ξ.mult ⟨j.val + 1, by omega⟩) → ℝ)) =
      Ξ.numBasis := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
    have hm := h.isAdmissible.numIntervals_pos; have htot := h.totalKnots_eq_numBasis_add
    rw [totalKnots_def, Fin.sum_univ_succ] at htot
    have hcast : Ξ.numIntervals = (Ξ.numIntervals - 1) + 1 := by omega
    have hsplit : ∑ x : Fin Ξ.numIntervals, Ξ.mult x.succ =
        (∑ x : Fin (Ξ.numIntervals - 1), Ξ.mult ⟨x.val + 1, by omega⟩) +
          Ξ.mult (Fin.last Ξ.numIntervals) := by
      calc ∑ x : Fin Ξ.numIntervals, Ξ.mult x.succ
          = ∑ x : Fin ((Ξ.numIntervals - 1) + 1), Ξ.mult (Fin.cast hcast.symm x).succ :=
            Fintype.sum_equiv (finCongr hcast) _ _ fun x ↦
              congrArg Ξ.mult (Fin.ext (by simp))
        _ = (∑ x : Fin (Ξ.numIntervals - 1), Ξ.mult (Fin.cast hcast.symm x.castSucc).succ) +
              Ξ.mult (Fin.cast hcast.symm (Fin.last (Ξ.numIntervals - 1))).succ :=
            Fin.sum_univ_castSucc _
        _ = (∑ x : Fin (Ξ.numIntervals - 1), Ξ.mult ⟨x.val + 1, by omega⟩) +
              Ξ.mult (Fin.last Ξ.numIntervals) :=
            congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun _ _ ↦ rfl)
              (congrArg Ξ.mult (Fin.ext (by simp [Fin.last]; omega)))
    rw [hsplit, h.mult_zero, h.mult_last] at htot; omega
  exact (Submodule.finrank_mono (polyTupleSubmodule_le_range_jumpParamMap h)).trans
    (hle_dom.trans hfin_dom.le)

/-- **Curry–Schoenberg Characterization**: on any clamped knot grid `Ξ.IsClampedGrid`, a function
`f : ℝ → ℝ` belongs to `splineSpace Ξ` if and only if it is an `IsPiecewisePolySpline Ξ f`. -/
theorem mem_splineSpace_iff_isPiecewisePolySpline {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    (f : ℝ → ℝ) : f ∈ splineSpace Ξ ↔ IsPiecewisePolySpline Ξ f := by
  refine ⟨isPiecewisePolySpline_of_mem_splineSpace h, fun hf ↦ ?_⟩
  have hadm := h.isAdmissible
  obtain ⟨hf_out, P, hdeg, hIco, hlast, hderiv⟩ := hf
  let vP : polyTupleSubmodule Ξ := ⟨P, hdeg, hderiv⟩
  let bTuple : Fin Ξ.numBasis → polyTupleSubmodule Ξ := fun j ↦
    ⟨fun e ↦ basisPoly Ξ.expandedKnot (Ξ.knot e.castSucc) (Ξ.knot e.succ) Ξ.degree j.val,
      fun _ ↦ natDegree_basisPoly_le _ _ _ _ _,
      fun i hi_pos hi_lt k hk ↦
        eq_iteratedDeriv_across_knot_basisPoly_span hadm hi_pos hi_lt hk j.val⟩
  have heval_tuple (u : polyTupleSubmodule Ξ) (c : Fin Ξ.numBasis → ℝ)
      (hc : ∑ j : Fin Ξ.numBasis, c j • bTuple j = u) :
      (∀ x ∈ Ξ.paramInterval,
        (∀ x_lt : x < Ξ.lastKnot, ∀ e, x ∈ Set.Ico (Ξ.knot e.castSucc) (Ξ.knot e.succ) →
          (u.val e).eval x = ∑ j : Fin Ξ.numBasis, c j * clampedBasisFun Ξ j.val x) ∧
        (x = Ξ.lastKnot →
          (u.val ⟨Ξ.numIntervals - 1, Nat.sub_lt hadm.numIntervals_pos one_pos⟩).eval Ξ.lastKnot =
            ∑ j : Fin Ξ.numBasis, c j * clampedBasisFun Ξ j.val Ξ.lastKnot)) := by
    intro x _
    refine ⟨fun hx_lt e hx_e ↦ ?_, fun _ ↦ ?_⟩
    · have he := congrArg (fun w : polyTupleSubmodule Ξ ↦ (w.val e).eval x) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Polynomial.eval_finsetSum, bTuple] at he
      rw [← he]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          clampedBasisFun_eq_basis_of_lt h j.val hx_lt,
          basis_eq_eval_basisPoly_on_Ico hadm e Ξ.degree j.val hx_e]
    · let eLast : Fin Ξ.numIntervals :=
        ⟨Ξ.numIntervals - 1, Nat.sub_lt hadm.numIntervals_pos one_pos⟩
      have he := congrArg (fun w : polyTupleSubmodule Ξ ↦ (w.val eLast).eval Ξ.lastKnot) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Polynomial.eval_finsetSum, bTuple] at he
      rw [← he]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
        exact congrArg (c j * ·) (by
          simpa only using (clampedBasisFun_eq_eval_basisPoly_on_last h j.val).symm)
  have hli_tuple : LinearIndependent ℝ bTuple := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum_zero : ∑ j : Fin Ξ.numBasis, c j • clampedBasisFun Ξ j.val = 0 := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hx_mem : x ∈ Ξ.paramInterval
      · have hev := heval_tuple 0 c hc x hx_mem
        rw [paramInterval_def, Set.mem_Icc] at hx_mem
        rcases eq_or_lt_of_le hx_mem.2 with rfl | hx_lt
        · simpa using (hev.2 rfl).symm
        · obtain ⟨e, hx_e⟩ := exists_mem_Ico_knotSpan hadm ⟨hx_mem.1, hx_lt⟩
          simpa using (hev.1 hx_lt e hx_e).symm
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [clampedBasisFun_eq_zero_of_notMem h j.val hx_mem, mul_zero]
    exact Fintype.linearIndependent_iff.mp (linearIndependent_clampedBasisFun h) c hsum_zero
  have : Module.Finite ℝ (polyTupleSubmodule Ξ) :=
    Module.Finite.of_injective (Submodule.inclusion (polyTupleSubmodule_le_range_jumpParamMap h))
      (Submodule.inclusion_injective _)
  have hspan_top : Submodule.span ℝ (Set.range bTuple) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli_tuple).trans (by
      simp only [Fintype.card_fin]
      exact (le_antisymm (finrank_polyTupleSubmodule_le h) (by
        simpa only [Fintype.card_fin] using hli_tuple.fintype_card_le_finrank)).symm))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hspan_top.symm ▸ Submodule.mem_top (x := vP))
  rw [mem_splineSpace_iff]; refine ⟨c, funext fun x ↦ ?_⟩
  by_cases hx_mem : x ∈ Ξ.paramInterval
  · have hev := heval_tuple vP c hc x hx_mem
    rw [paramInterval_def, Set.mem_Icc] at hx_mem
    rcases eq_or_lt_of_le hx_mem.2 with rfl | hx_lt
    · rw [hlast hadm.numIntervals_pos]; exact hev.2 rfl
    · obtain ⟨e, hx_e⟩ := exists_mem_Ico_knotSpan hadm ⟨hx_mem.1, hx_lt⟩
      rw [hIco e x hx_e]; exact hev.1 hx_lt e hx_e
  · rw [hf_out x hx_mem]
    exact (Finset.sum_eq_zero fun j _ ↦ by
      rw [clampedBasisFun_eq_zero_of_notMem h j.val hx_mem, mul_zero]).symm

/-- Dimension formula `Module.finrank ℝ (splineSpace Ξ) = Ξ.numBasis` on any clamped grid. -/
theorem finrank_splineSpace {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Module.finrank ℝ (splineSpace Ξ) = Ξ.numBasis := by
  rw [splineSpace_def]
  simpa only [Fintype.card_fin] using finrank_span_eq_card (linearIndependent_clampedBasisFun h)

/-- Bundled `Module.Basis` for `splineSpace Ξ` on any clamped grid `Ξ.IsClampedGrid`. -/
noncomputable def splineSpaceBasis {Ξ : KnotVector} (h : Ξ.IsClampedGrid) :
    Module.Basis (Fin Ξ.numBasis) ℝ (splineSpace Ξ) :=
  (Module.Basis.span (linearIndependent_clampedBasisFun h)).map (LinearEquiv.ofEq _ _ rfl)

@[simp]
theorem splineSpaceBasis_apply {Ξ : KnotVector} (h : Ξ.IsClampedGrid) (i : Fin Ξ.numBasis) :
    ((splineSpaceBasis h i : splineSpace Ξ) : ℝ → ℝ) = clampedBasisFun Ξ i.val := by
  simp [splineSpaceBasis]; rfl

theorem eq_sum_splineSpaceBasis_repr {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    {f : ℝ → ℝ} (hf : f ∈ splineSpace Ξ) (x : ℝ) :
    f x = ∑ i : Fin Ξ.numBasis,
      (splineSpaceBasis h).repr ⟨f, hf⟩ i * clampedBasisFun Ξ i.val x := by
  have hrep := (splineSpaceBasis h).sum_repr ⟨f, hf⟩
  have hev := congrArg (fun v : splineSpace Ξ ↦ (v : ℝ → ℝ) x) hrep.symm
  simpa only [SetLike.val_smul, Submodule.coe_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, splineSpaceBasis_apply] using hev

end BSpline
