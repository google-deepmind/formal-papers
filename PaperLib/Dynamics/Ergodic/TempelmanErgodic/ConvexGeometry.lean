/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Euclidean Convex Geometry, Lattice Discretization, and Subgraph Lifts

Reusable Euclidean and integer-lattice geometry for Tempelman's ergodic theorem on
$(\mathbb{R}^m, \lambda_m)$ and $(\mathbb{Z}^m, \mu_{\mathrm{cnt}})$:

1. Universal difference-set doubling (`Fin m → ℝ` and `EuclideanSpace ℝ (Fin m)`) via a
   determinant-extremal simplex sandwich, without measurability hypotheses.
2. Radial Følner bounds for convex sets containing balls (plus growing balls and boxes).
3. $\mathbb{Z}^m$ lattice discretization (`unitCubeAt`, `latticePoints`, `latticeCubeUnion`),
   two-sided volume sandwiching, uniform doubling, and `IsAddFoelner` on `Fin m → ℤ`.
4. Homothetic dilates $c_n \cdot A$: scaling invariance, dyadic ball dominance, and `IsAddFoelner`.
5. Subgraph lifts (`subgraph`), uniform envelope and $L^1$ translation modulus for concave
   densities, and $L^1$ translation continuity of `rescaleDensity`.
6. Concrete `[Nontrivial]` Følner, non-Følner, and tent-concavity witnesses.

## Main declarations

- `PaperLib.MeasureTheory.volume_sub_self_le_of_convex`,
  `PaperLib.MeasureTheory.exists_volume_sub_self_le_of_convex`,
  `PaperLib.MeasureTheory.volume_sub_self_le_of_convex_euclidean`.
- `PaperLib.MeasureTheory.volume_vadd_symmDiff_le_of_convex_ball_subset`,
  `PaperLib.MeasureTheory.isAddFoelner_volume_of_convex_ball_subset`,
  `PaperLib.MeasureTheory.isAddFoelner_volume_of_convex_ball_subset_euclidean`.
- `PaperLib.MeasureTheory.unitCubeAt`, `PaperLib.MeasureTheory.latticePoints`,
  `PaperLib.MeasureTheory.latticeCubeUnion`,
  `PaperLib.MeasureTheory.count_latticePoints_sub_self_le_of_convex`,
  `PaperLib.MeasureTheory.isAddFoelner_count_latticePoints_of_convex`.
- `PaperLib.MeasureTheory.volume_smul_sub_self_le`,
  `PaperLib.MeasureTheory.isAddFoelner_volume_smul`.
- `PaperLib.MeasureTheory.subgraph`, `PaperLib.MeasureTheory.volume_subgraph`,
  `PaperLib.MeasureTheory.volume_subgraph_symmDiff`,
  `PaperLib.MeasureTheory.concave_density_le_of_integral_eq_one`,
  `PaperLib.MeasureTheory.integral_abs_indicator_sub_le_of_concave`,
  `PaperLib.MeasureTheory.rescaleDensity`,
  `PaperLib.MeasureTheory.tendsto_integral_abs_rescaleDensity_sub`.

## References

* A. A. Tempelman, *Ergodic theorems for general dynamical systems*, Trudy Moskov. Mat. Obšč.
  **26** (1972), 95–132.
* A. A. Tempelman, *Ergodic Theorems for Group Actions: Informational and Thermodynamical
  Aspects*, Mathematics and Its Applications, vol. 78, Kluwer Academic Publishers, 1992.
* U. Krengel, *Ergodic Theorems*, de Gruyter Studies in Mathematics, vol. 6, Walter de Gruyter,
  1985.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Euclidean Ball Bridge and Universal Convex Difference-Set Doubling -/

section BallBridge

/-- Pointwise coordinate bound from `Fin m → ℝ` into `EuclideanSpace ℝ (Fin m)`: the $L^2$ norm
is at least the sup norm. -/
theorem norm_le_norm_toLp {m : ℕ} (x : Fin m → ℝ) : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).mpr fun i ↦ by
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- Pointwise norm bound from `Fin m → ℝ` into `EuclideanSpace ℝ (Fin m)`: the $L^2$ norm is at
most $\sqrt{\max(m, 1)}$ times the sup norm. -/
theorem norm_toLp_le_sqrt_max_mul_norm {m : ℕ} (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ √(max m 1 : ℝ) * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_pi_norm x i) 2).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left (m : ℝ) 1) (sq_nonneg _)))).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg x)]

/-- Every open $L^2$-ball in `EuclideanSpace ℝ (Fin m)` contains the image of the sup-ball of
radius $r / \sqrt{\max(m, 1)}$ in `Fin m → ℝ`. -/
theorem ball_div_sqrt_max_subset_preimage_toLp_ball {m : ℕ} (c : Fin m → ℝ) (r : ℝ) :
    Metric.ball c (r / √(max m 1 : ℝ)) ⊆ WithLp.toLp 2 ⁻¹' Metric.ball (WithLp.toLp 2 c) r := by
  intro x hx; simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at hx ⊢
  rw [← WithLp.toLp_sub]
  calc ‖WithLp.toLp 2 (x - c)‖ ≤ √(max m 1 : ℝ) * ‖x - c‖ := norm_toLp_le_sqrt_max_mul_norm (x - c)
    _ < √(max m 1 : ℝ) * (r / √(max m 1 : ℝ)) := by gcongr
    _ = r := mul_div_cancel₀ r (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Every open sup-ball in `Fin m → ℝ` contains the `WithLp.ofLp` image of the same-radius
$L^2$-ball in `EuclideanSpace ℝ (Fin m)`. -/
theorem ball_toLp_subset_preimage_ofLp_ball {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Metric.ball c r ⊆ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp c) r := by
  intro x hx; simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at hx ⊢
  rw [← WithLp.ofLp_sub]; exact (norm_le_norm_toLp (WithLp.ofLp (x - c))).trans_lt hx

end BallBridge

private lemma volume_toLp_symm_image {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    volume (((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv) '' S) = volume S := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin m → ℝ)) ⁻¹' S =
      ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv) '' S := by
    ext x; exact ⟨fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
      simpa [show WithLp.toLp 2 x = y from by simpa using congrArg (WithLp.toLp 2) hyx.symm]
        using hy⟩
  rw [← hpre, ← (PiLp.volume_preserving_toLp (Fin m)).map_eq]
  exact ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).map_apply S).symm

private lemma isBounded_volume_ne_top {m : ℕ} {A : Set (Fin m → ℝ)} (hbdd : Bornology.IsBounded A) :
    volume A ≠ ⊤ :=
  let ⟨_, hR⟩ := hbdd.subset_closedBall (0 : Fin m → ℝ)
  ((measure_mono hR).trans_lt measure_closedBall_lt_top).ne

private lemma image_sub_cle {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (A : Set E) :
    e '' (A - A) = e '' A - e '' A := by
  ext z; simp only [Set.mem_image, Set.mem_sub]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
      ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, h ▸ (map_sub e x y).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x - y, ⟨x, hx, y, hy, rfl⟩, h ▸ map_sub e x y⟩⟩

section ConvexDoubling

private lemma abs_det_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {R : ℝ}
    (hM : ∀ i j, |M i j| ≤ R) : |M.det| ≤ (Nat.factorial m : ℝ) * R ^ m := by
  rw [Matrix.det_apply']; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ R ^ m) fun σ _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul])
  have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [abs_mul, hsign, one_mul, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hM (σ i) i).trans_eq (by simp)

private lemma exists_linearIndependent_mem_of_span_eq_top {m : ℕ} (A₀ : Set (Fin m → ℝ))
    (hspan : Submodule.span ℝ A₀ = ⊤) :
    ∃ v : Fin m → (Fin m → ℝ), (∀ i, v i ∈ A₀) ∧ LinearIndependent ℝ v := by
  obtain ⟨s, hsA, hs_span, hs_ind⟩ := exists_linearIndependent ℝ A₀
  have htop : Submodule.span ℝ (Set.range ((↑) : s → Fin m → ℝ)) = ⊤ := by
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hs_span.trans hspan
  let B' : Module.Basis s ℝ (Fin m → ℝ) := Module.Basis.mk hs_ind (le_of_eq htop.symm)
  have _ : Finite s :=
    Module.Basis.finite_index_of_rank_lt_aleph0 B' (Module.rank_lt_aleph0 ℝ (Fin m → ℝ))
  let e : Fin m ≃ s := (Finite.equivFinOfCardEq
    (by simpa using Module.finrank_eq_nat_card_basis B' : m = Nat.card s).symm).symm
  exact ⟨fun i ↦ (e i).val, fun i ↦ hsA (e i).property, hs_ind.comp e e.injective⟩

/-- Universal difference-set volume doubling for bounded positive-volume convex sets in
`Fin m → ℝ` (`m ≥ 1`), with explicit constant `(8 * m : ℝ) ^ m` and without measurability
hypotheses on `A`. -/
theorem volume_sub_self_le_of_convex_pos {m : ℕ} (hm : 0 < m) {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A) (hpos : 0 < volume A) :
    volume (A - A) ≤ ENNReal.ofReal ((8 * m : ℝ) ^ m) * volume A := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a₀, ha₀⟩ : A.Nonempty :=
    by_contra fun h ↦ hpos.ne' (Set.not_nonempty_iff_eq_empty.mp h ▸ measure_empty)
  let A₀ : Set (Fin m → ℝ) := (-a₀) +ᵥ A
  have h0A₀ : (0 : Fin m → ℝ) ∈ A₀ := ⟨a₀, ha₀, neg_add_cancel a₀⟩
  have hvol₀ : volume A₀ = volume A := measure_vadd volume (-a₀) A
  have hsub₀ : A₀ - A₀ = A - A := Set.ext fun z ↦ by
    simp only [A₀, Set.mem_sub, Set.mem_vadd_set, vadd_eq_add]; exact
      ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x, hx, y, hy, by rw [← h]; abel⟩,
        fun ⟨x, hx, y, hy, h⟩ ↦ ⟨-a₀ + x, ⟨x, hx, rfl⟩, -a₀ + y, ⟨y, hy, rfl⟩, by rw [← h]; abel⟩⟩
  rw [← hvol₀, ← hsub₀]
  let Sdet : Set ℝ :=
    {r : ℝ | ∃ v : Fin m → (Fin m → ℝ), (∀ i, v i ∈ A₀) ∧ r = |Matrix.det (Matrix.of v)|}
  have h0_mem : (0 : ℝ) ∈ Sdet := ⟨fun _ ↦ 0, fun _ ↦ h0A₀,
    by rw [show Matrix.of (fun _ : Fin m ↦ (0 : Fin m → ℝ)) = 0 by ext; simp, Matrix.det_zero,
      abs_zero]⟩
  have hSdet_bdd : BddAbove Sdet := by
    obtain ⟨R, hR⟩ := (hbdd.vadd (-a₀)).subset_closedBall (0 : Fin m → ℝ)
    exact ⟨(Nat.factorial m : ℝ) * R ^ m, fun _ ⟨v, hv, hrv⟩ ↦ hrv ▸
      abs_det_le_factorial_mul_pow (Matrix.of v) fun i j ↦ (norm_le_pi_norm (v i) j).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hv i))⟩
  set D : ℝ := sSup Sdet
  have hD_pos : 0 < D := lt_of_le_of_ne (le_csSup hSdet_bdd h0_mem) fun hD0 ↦ by
    have hspan_ne : Submodule.span ℝ A₀ ≠ ⊤ := fun hspan_top ↦ by
      obtain ⟨v, hvA, hv_ind⟩ := exists_linearIndependent_mem_of_span_eq_top A₀ hspan_top
      have hdet_ne : (Matrix.of v).det ≠ 0 := fun hdet0 ↦ by
        rw [← Matrix.det_transpose] at hdet0
        obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        exact hw_ne (funext ((Fintype.linearIndependent_iff.mp hv_ind) w (by
          ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw_mul j)))
      exact hdet_ne (abs_eq_zero.mp (le_antisymm
        (hD0 ▸ le_csSup hSdet_bdd ⟨v, hvA, rfl⟩) (abs_nonneg _)))
    rw [← hvol₀, measure_mono_null (Submodule.subset_span (R := ℝ))
      (Measure.addHaar_submodule volume (Submodule.span ℝ A₀) hspan_ne)] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨_, ⟨v, hvA, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (half_lt_self hD_pos)
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of v
  have hM_det_pos : 0 < |M.det| := lt_trans (half_pos hD_pos) hv_gt
  have hMt_unit : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]; exact (abs_pos.mp hM_det_pos).isUnit
  let L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := (LinearEquiv.ofLinearMap M.transpose.mulVecLin
    M.transpose⁻¹.mulVecLin (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ hMt_unit,
      Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ hMt_unit,
      Matrix.mulVecLin_one])).toContinuousLinearEquiv
  have hL_det : |LinearMap.det (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = |M.det| := by
    change |LinearMap.det M.transpose.mulVecLin| = |M.det|
    rw [Matrix.det_mulVecLin, Matrix.det_transpose]
  have hL_single : ∀ i : Fin m, L (Pi.single i (1 : ℝ)) = v i :=
    fun i ↦ by ext j; simp [L, Matrix.mulVec_single, M]
  have hL_apply : ∀ y : Fin m → ℝ, L y = ∑ i : Fin m, y i • M i := fun y ↦ by
    conv_lhs => rw [show y = ∑ i : Fin m, y i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hL_single]; rfl
  let B : Set (Fin m → ℝ) := L.symm '' A₀
  have hB_sub : B ⊆ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-2 : ℝ) 2) := by
    rintro _ ⟨x, hxA, rfl⟩ i _; let y0 := L.symm x
    have hM'_rows : ∀ k, Matrix.updateRow M i (L y0) k ∈ A₀ := fun k ↦ by
      by_cases hk : k = i
      · subst hk; rw [Matrix.updateRow_self]; simpa [y0] using hxA
      · rw [Matrix.updateRow_ne hk]; exact hvA k
    have hM'_eq : (Matrix.updateRow M i (L y0)).det = y0 i * M.det := by
      rw [show Matrix.updateRow M i (L y0) = Matrix.updateRow M i (∑ k, y0 k • M k) by
        rw [hL_apply y0], Matrix.det_updateRow_sum, smul_eq_mul]
    exact abs_le.mp (le_of_mul_le_mul_right (by rw [← abs_mul, ← hM'_eq]; exact
      (le_csSup hSdet_bdd ⟨_, hM'_rows, rfl⟩).trans (by linarith)) hM_det_pos)
  have hQ_sub : Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) (1 / (m : ℝ))) ⊆ B := by
    intro y hy; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies] at hy
    have hsum_le : ∑ i : Fin m, y i ≤ 1 := (Finset.sum_le_sum fun i _ ↦ (hy i).2).trans_eq
      (by simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'])
    let w : Option (Fin m) → ℝ | none => 1 - ∑ i : Fin m, y i | some i => y i
    let p : Option (Fin m) → (Fin m → ℝ) | none => 0 | some i => Pi.single i 1
    rw [show y = ∑ o : Option (Fin m), w o • p o by
      rw [Fintype.sum_option]; simp only [w, p, smul_zero, zero_add]
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    refine ((hconv.vadd (-a₀)).linear_image (L.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))).sum_mem
      (fun o _ ↦ by rcases o with i | i; exacts [sub_nonneg.mpr hsum_le, (hy i).1])
      (by rw [Fintype.sum_option]; simp [w]) (fun o _ ↦ by rcases o with i | i; exacts
        [⟨0, h0A₀, map_zero L.symm⟩, ⟨v i, hvA i, by dsimp [p]; rw [← hL_single i,
          L.symm_apply_apply]⟩])
  have hvol_BB : volume (B - B) ≤ ENNReal.ofReal ((8 : ℝ) ^ m) := (measure_mono (show B - B ⊆
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-4 : ℝ) 4) by
        rintro z ⟨y₁, hy₁, y₂, hy₂, hzy⟩ i _
        have h1 := hB_sub hy₁ i trivial; have h2 := hB_sub hy₂ i trivial
        simp only [Set.mem_Icc] at h1 h2 ⊢
        rw [← hzy]
        dsimp only
        simp only [Pi.sub_apply]
        constructor <;> linarith)).trans_eq <| by
    rw [volume_pi_pi]
    simp [Real.volume_Icc, ENNReal.ofReal_pow, show (4 : ℝ) - (-4) = 8 by norm_num]
  have hvol_Q : ENNReal.ofReal ((1 / (m : ℝ)) ^ m) ≤ volume B := (le_of_eq (by
    rw [volume_pi_pi]; simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; rw [← ENNReal.ofReal_pow (by positivity)])).trans (measure_mono hQ_sub)
  have hA₀_eq : A₀ = L '' B := by ext x; simp [B]
  calc volume (A₀ - A₀) = ENNReal.ofReal |M.det| * volume (B - B) := by
        rw [hA₀_eq, ← image_sub_cle L B, Measure.addHaar_image_continuousLinearEquiv volume L
          (B - B), hL_det]
    _ ≤ ENNReal.ofReal |M.det| * ENNReal.ofReal ((8 : ℝ) ^ m) := by gcongr
    _ = ENNReal.ofReal ((8 * m : ℝ) ^ m) * (ENNReal.ofReal |M.det| *
          ENNReal.ofReal ((1 / (m : ℝ)) ^ m)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [mul_pow, one_div, inv_pow]; field_simp [(Nat.cast_pos.mpr hm).ne']
    _ ≤ ENNReal.ofReal ((8 * m : ℝ) ^ m) * (ENNReal.ofReal |M.det| * volume B) := by gcongr
    _ = ENNReal.ofReal ((8 * m : ℝ) ^ m) * volume A₀ := by
        rw [hA₀_eq, Measure.addHaar_image_continuousLinearEquiv volume L B, hL_det]

/-- Universal difference-set volume doubling for bounded positive-volume convex sets in
`Fin m → ℝ` for all dimensions `m : ℕ`, with constant `(8 * (max m 1 : ℕ) : ℝ) ^ m`. -/
theorem volume_sub_self_le_of_convex {m : ℕ} {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A) (hpos : 0 < volume A) :
    volume (A - A) ≤ ENNReal.ofReal ((8 * (max m 1 : ℕ) : ℝ) ^ m) * volume A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (by_contra fun h ↦ hpos.ne' (Set.not_nonempty_iff_eq_empty.mp h ▸ measure_empty) :
      A.Nonempty).elim fun a ha ↦ by simp [Subsingleton.eq_univ_of_nonempty ⟨a, ha⟩]
  · rw [Nat.max_eq_left hm]; exact volume_sub_self_le_of_convex_pos hm hconv hbdd hpos

/-- Existential dimension-only difference-set doubling bound for bounded positive-volume convex
sets in `Fin m → ℝ`. -/
theorem exists_volume_sub_self_le_of_convex (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Set (Fin m → ℝ),
    Convex ℝ A → Bornology.IsBounded A → 0 < volume A →
      volume (A - A) ≤ ENNReal.ofReal C * volume A :=
  ⟨(8 * (max m 1 : ℕ) : ℝ) ^ m, one_le_pow₀ (by
      have : (1 : ℝ) ≤ (max m 1 : ℕ) := by exact_mod_cast Nat.le_max_right m 1
      linarith), fun _ ↦ volume_sub_self_le_of_convex⟩

/-- Universal difference-set volume doubling for bounded positive-volume convex sets in
`EuclideanSpace ℝ (Fin m)`. -/
theorem volume_sub_self_le_of_convex_euclidean {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A) (hpos : 0 < volume A) :
    volume (A - A) ≤ ENNReal.ofReal ((8 * (max m 1 : ℕ) : ℝ) ^ m) * volume A := by
  let eL := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv
  have hdoub := volume_sub_self_le_of_convex (A := eL '' A)
    (by simpa using hconv.linear_image (eL : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin m → ℝ)))
    ((eL : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ)).lipschitzWith.isBounded_image hbdd)
    ((volume_toLp_symm_image A).symm ▸ hpos)
  rwa [← image_sub_cle eL A, volume_toLp_symm_image (A - A), volume_toLp_symm_image A] at hdoub

end ConvexDoubling

/-! ### 2. Radial Følner Bounds for Convex Sets Containing Balls -/

section RadialFoelner

private lemma image_vadd_symmDiff_cle {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (g : E) (A : Set E) :
    e '' ((g +ᵥ A) ∆ A) = (e g +ᵥ e '' A) ∆ (e '' A) := by
  rw [Set.image_symmDiff e.injective]; congr 1; ext z
  simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, h ▸ (map_add e g x).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨g + x, ⟨x, hx, rfl⟩, h ▸ map_add e g x⟩⟩

private lemma ball_zero_subset_neg_vadd {E : Type*} [NormedAddCommGroup E]
    {A : Set E} {c : E} {r : ℝ} (hball : Metric.ball c r ⊆ A) :
    Metric.ball (0 : E) r ⊆ (-c) +ᵥ A := fun x hx ↦
  ⟨c + x, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hx),
    by dsimp only; rw [vadd_eq_add, neg_add_cancel_left]⟩

private lemma tendsto_one_add_div_pow {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (M : ℝ) (k : ℕ) : Tendsto (fun i ↦ (1 + M / r i) ^ k) l (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hr)).pow k

private lemma vadd_subset_smul_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A₀ : Set E} (hconv : Convex ℝ A₀) (h0 : (0 : E) ∈ A₀) {z : E} (hz : z ∈ A₀)
    {t : ℝ} (ht : 0 ≤ t) {g : E} (hg : g = t • z) :
    A₀ ⊆ (1 + t) • A₀ ∧ g +ᵥ A₀ ⊆ (1 + t) • A₀ := by
  have h1t : 0 < 1 + t := by linarith
  let lam : ℝ := 1 / (1 + t); have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) h1t.le)
  have hmul : (1 + t) * lam = 1 := by dsimp [lam]; field_simp [h1t.ne']
  refine ⟨fun x hx ↦ ⟨lam • x, by simpa using hconv hx h0 hlam0 hlam1 (by ring),
      by change (1 + t) • (lam • x) = x; rw [smul_smul, hmul, one_smul]⟩,
    fun y ⟨x, hx, hy⟩ ↦ ⟨lam • (g +ᵥ x), (show lam • (g +ᵥ x) = lam • x + (1 - lam) • z by
        rw [vadd_eq_add, smul_add, hg, smul_smul, show 1 - lam = lam * t by
          dsimp [lam]; field_simp [h1t.ne']; ring, add_comm]) ▸ hconv hx hz hlam0 hlam1 (by ring),
      by rw [← hy]; change (1 + t) • (lam • (g +ᵥ x)) = g +ᵥ x; rw [smul_smul, hmul, one_smul]⟩⟩

private lemma measure_sdiff_le_of_subset_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {A₀ B C : Set E} (hmeasB : MeasurableSet B)
    (hfinB : μ B ≠ ⊤) (hvolB : μ B = μ A₀) {s : ℝ} (hs : 1 ≤ s)
    (hBA : B ⊆ s • A₀) (hCA : C ⊆ s • A₀) :
    μ (C \ B) ≤ ENNReal.ofReal (s ^ Module.finrank ℝ E - 1) * μ A₀ := by
  refine (measure_mono (Set.sdiff_subset_sdiff_left hCA)).trans_eq ?_
  rw [measure_sdiff hBA hmeasB.nullMeasurableSet hfinB,
    Measure.addHaar_smul_of_nonneg μ (zero_le_one.trans hs) A₀, hvolB]
  nth_rw 2 [← one_mul (μ A₀)]
  rw [← ENNReal.ofReal_one, ← ENNReal.sub_mul (fun _ _ ↦ hvolB ▸ hfinB),
    ← ENNReal.ofReal_sub _ zero_le_one]

private lemma vadd_symmDiff_comm {E : Type*} [AddCommGroup E] (c g : E) (A : Set E) :
    c +ᵥ ((g +ᵥ A) ∆ A) = (g +ᵥ (c +ᵥ A)) ∆ (c +ᵥ A) := by
  change (c + ·) '' ((g +ᵥ A) ∆ A) = (g +ᵥ (c +ᵥ A)) ∆ (c +ᵥ A)
  rw [Set.image_symmDiff (add_right_injective c)]; congr 1; ext x
  simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨c + z, ⟨z, hz, rfl⟩, by rw [← h]; abel⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨g + z, ⟨z, hz, rfl⟩, by rw [← h]; abel⟩⟩

private lemma volume_vadd_symmDiff_le_of_subset_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {A : Set E} (hmeas : MeasurableSet A)
    (hfin : μ A ≠ ⊤) {c g : E} {s : ℝ} (hs : 1 ≤ s)
    (hA : (-c) +ᵥ A ⊆ s • ((-c) +ᵥ A)) (hgA : g +ᵥ ((-c) +ᵥ A) ⊆ s • ((-c) +ᵥ A)) :
    μ ((g +ᵥ A) ∆ A) ≤ ENNReal.ofReal (2 * (s ^ Module.finrank ℝ E - 1)) * μ A := by
  let A₀ : Set E := (-c) +ᵥ A; have hvol₀ : μ A₀ = μ A := measure_vadd μ (-c) A
  have h1 := measure_sdiff_le_of_subset_smul (hmeas.const_vadd (-c)) (hvol₀ ▸ hfin) rfl hs hA hgA
  have h2 := measure_sdiff_le_of_subset_smul ((hmeas.const_vadd (-c)).const_vadd g)
    (by rwa [measure_vadd, hvol₀]) (measure_vadd μ g A₀) hs hgA hA
  rw [← measure_vadd μ (-c) ((g +ᵥ A) ∆ A), vadd_symmDiff_comm, Set.symmDiff_def]
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), hvol₀]

/-- Quantitative radial Følner bound for any measurable finite-volume convex set `A` in
`Fin m → ℝ` containing an open ball `Metric.ball c r` (`0 < r`). -/
theorem volume_vadd_symmDiff_le_of_convex_ball_subset {m : ℕ} {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) (hmeas : MeasurableSet A) (hfin : volume A ≠ ⊤)
    {c : Fin m → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ A) (g : Fin m → ℝ) :
    volume ((g +ᵥ A) ∆ A) ≤ ENNReal.ofReal (2 * ((1 + 2 * ‖g‖ / r) ^ m - 1)) * volume A := by
  let A₀ : Set (Fin m → ℝ) := (-c) +ᵥ A
  have hball₀ : Metric.ball (0 : Fin m → ℝ) r ⊆ A₀ := ball_zero_subset_neg_vadd hball
  have hsub : A₀ ⊆ (1 + 2 * ‖g‖ / r) • A₀ ∧ g +ᵥ A₀ ⊆ (1 + 2 * ‖g‖ / r) • A₀ := by
    by_cases hg : g = 0
    · subst hg; simp
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      have hz_mem : (r / 2 / ‖g‖) • g ∈ A₀ := hball₀ <| by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2 / ‖g‖), div_mul_cancel₀ _ hg_pos.ne']
        linarith
      exact vadd_subset_smul_of_convex (hconv.vadd (-c)) (hball₀ (Metric.mem_ball_self hr)) hz_mem
        (by positivity) (by rw [smul_smul, show 2 * ‖g‖ / r * (r / 2 / ‖g‖) = 1 by
          field_simp [hr.ne', hg_pos.ne'], one_smul])
  simpa [Module.finrank_fin_fun] using volume_vadd_symmDiff_le_of_subset_smul hmeas hfin
    (le_add_of_nonneg_right (by positivity)) hsub.1 hsub.2

/-- Growing convex sets in `Fin m → ℝ` containing balls of radii tending to `∞` form an
additive Følner sequence `IsAddFoelner (Fin m → ℝ) volume l A`. -/
theorem isAddFoelner_volume_of_convex_ball_subset {m : ℕ} {ι : Type*} {l : Filter ι}
    {A : ι → Set (Fin m → ℝ)} {c : ι → Fin m → ℝ} {r : ι → ℝ}
    (hconv : ∀ᶠ i in l, Convex ℝ (A i)) (hmeas : ∀ᶠ i in l, MeasurableSet (A i))
    (hbdd : ∀ᶠ i in l, Bornology.IsBounded (A i))
    (hball : ∀ᶠ i in l, Metric.ball (c i) (r i) ⊆ A i) (hr : Tendsto r l atTop) :
    IsAddFoelner (Fin m → ℝ) volume l A where
  eventually_measurableSet := hmeas
  eventually_meas_ne_zero := (hball.and (hr.eventually_gt_atTop 0)).mono fun _ ⟨hb, hr0⟩ ↦
    ((Metric.measure_ball_pos volume _ hr0).trans_le (measure_mono hb)).ne'
  eventually_meas_ne_top := hbdd.mono fun _ hi ↦ isBounded_volume_ne_top hi
  tendsto_meas_vadd_symmDiff g := by
    have hlim : Tendsto (fun i ↦ ENNReal.ofReal (2 * ((1 + 2 * ‖g‖ / r i) ^ m - 1))) l (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_one_add_div_pow hr (2 * ‖g‖) m).sub (tendsto_const_nhds (x := (1 : ℝ)))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hconv, hmeas, hbdd, hball, hr.eventually_gt_atTop 0]
      with i hi_conv hi_meas hi_bdd hi_ball hi_r
    exact (ENNReal.div_le_iff ((Metric.measure_ball_pos volume (c i) hi_r).trans_le
      (measure_mono hi_ball)).ne' (isBounded_volume_ne_top hi_bdd)).mpr
      (volume_vadd_symmDiff_le_of_convex_ball_subset hi_conv hi_meas
        (isBounded_volume_ne_top hi_bdd) hi_r hi_ball g)

/-- Growing convex sets in `EuclideanSpace ℝ (Fin m)` containing $L^2$-balls of radii tending
to `∞` form an additive Følner sequence. -/
theorem isAddFoelner_volume_of_convex_ball_subset_euclidean {m : ℕ} {ι : Type*} {l : Filter ι}
    {A : ι → Set (EuclideanSpace ℝ (Fin m))} {c : ι → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hconv : ∀ᶠ i in l, Convex ℝ (A i)) (hmeas : ∀ᶠ i in l, MeasurableSet (A i))
    (hbdd : ∀ᶠ i in l, Bornology.IsBounded (A i))
    (hball : ∀ᶠ i in l, Metric.ball (c i) (r i) ⊆ A i) (hr : Tendsto r l atTop) :
    IsAddFoelner (EuclideanSpace ℝ (Fin m)) volume l A := by
  let eL := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv
  have hA' : IsAddFoelner (Fin m → ℝ) volume l (fun i ↦ eL '' A i) := by
    refine isAddFoelner_volume_of_convex_ball_subset (c := fun i ↦ eL (c i))
      (r := fun i ↦ r i / √(max m 1 : ℝ))
      (hconv.mono fun i hi ↦ by
        simpa using hi.linear_image (eL : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin m → ℝ)))
      (hmeas.mono fun i hi ↦ eL.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hi)
      (hbdd.mono fun i hi ↦
        (eL : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ)).lipschitzWith.isBounded_image hi)
      ?_ (hr.atTop_div_const (Real.sqrt_pos.mpr (by positivity)))
    filter_upwards [hball] with i hi x hx
    exact ⟨WithLp.toLp 2 x, hi (by
      simpa [eL] using ball_div_sqrt_max_subset_preimage_toLp_ball (eL (c i)) (r i) hx), rfl⟩
  refine ⟨hmeas, hA'.eventually_meas_ne_zero.mono fun i hi ↦ (volume_toLp_symm_image (A i)) ▸ hi,
    hA'.eventually_meas_ne_top.mono fun i hi ↦ (volume_toLp_symm_image (A i)) ▸ hi,
    fun g ↦ (hA'.tendsto_meas_vadd_symmDiff (eL g)).congr fun i ↦ by
      rw [← volume_toLp_symm_image ((g +ᵥ A i) ∆ A i), image_vadd_symmDiff_cle eL g (A i),
        ← volume_toLp_symm_image (A i)]⟩

/-- Growing open balls in `Fin m → ℝ` whose radii tend to `∞` form an additive Følner
sequence. -/
theorem isAddFoelner_volume_ball {m : ℕ} {ι : Type*} {l : Filter ι}
    (c : ι → Fin m → ℝ) {r : ι → ℝ} (hr : Tendsto r l atTop) :
    IsAddFoelner (Fin m → ℝ) volume l (fun i ↦ Metric.ball (c i) (r i)) :=
  isAddFoelner_volume_of_convex_ball_subset (Eventually.of_forall fun i ↦ convex_ball (c i) (r i))
    (Eventually.of_forall fun _ ↦ measurableSet_ball)
    (Eventually.of_forall fun _ ↦ Metric.isBounded_ball)
    (Eventually.of_forall fun _ ↦ Subset.rfl) hr

/-- Growing axis-aligned boxes in `Fin m → ℝ` whose minimum side length tends to `∞` form an
additive Følner sequence. -/
theorem isAddFoelner_volume_box {m : ℕ} {ι : Type*} {l : Filter ι}
    (a b : ι → Fin m → ℝ) (hab : ∀ᶠ i in l, ∀ j, a i j < b i j)
    (hwidth : ∀ j : Fin m, Tendsto (fun i ↦ b i j - a i j) l atTop) :
    IsAddFoelner (Fin m → ℝ) volume l
      (fun i ↦ Set.pi Set.univ (fun j ↦ Set.Icc (a i j) (b i j))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_rw [show ∀ i, Set.pi Set.univ (fun j : Fin 0 ↦ Set.Icc (a i j) (b i j)) = Set.univ from
      fun _ ↦ by ext x; simp]
    exact ⟨Eventually.of_forall fun _ ↦ MeasurableSet.univ,
      Eventually.of_forall fun _ ↦ by simp [NeZero.ne], Eventually.of_forall fun _ ↦ by simp,
      fun g ↦ by simp [Subsingleton.elim g 0, tendsto_const_nhds]⟩
  · refine isAddFoelner_volume_of_convex_ball_subset (c := fun i j ↦ (a i j + b i j) / 2)
      (r := fun i ↦ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ (b i j - a i j) / 2))
      (Eventually.of_forall fun i ↦ convex_pi fun j _ ↦ convex_Icc (a i j) (b i j))
      (Eventually.of_forall fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (Eventually.of_forall fun i ↦ isBounded_iff_forall_norm_le.mpr
        ⟨∑ j : Fin m, max |a i j| |b i j|, fun x hx ↦
          (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr fun j ↦ by
            have hj := hx j trivial; simp only [Set.mem_Icc] at hj
            exact (abs_le.mpr ⟨by linarith [neg_abs_le (a i j), le_max_left |a i j| |b i j|],
              hj.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩).trans
              (Finset.single_le_sum (f := fun k ↦ max |a i k| |b i k|) (fun k _ ↦ by positivity)
                (Finset.mem_univ j))⟩)
      ?_ (tendsto_atTop.mpr fun B ↦ (eventually_all.mpr fun j ↦
        ((hwidth j).atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop B).mono
          fun i hi ↦ Finset.le_inf' _ _ fun j _ ↦ hi j)
    filter_upwards [hab] with i _ x hx j _; simp only [Metric.mem_ball, dist_eq_norm] at hx
    have habs := abs_lt.mp (((norm_le_pi_norm (x - fun j ↦ (a i j + b i j) / 2) j).trans_lt
      hx).trans_le (Finset.inf'_le (fun k ↦ (b i k - a i k) / 2) (Finset.mem_univ j)))
    simp only [Set.mem_Icc, Pi.sub_apply] at habs ⊢; exact ⟨by linarith, by linarith⟩

end RadialFoelner

/-! ### 3. Integer Lattice Discretization (`unitCubeAt`, `latticePoints`, `latticeCubeUnion`) -/

section LatticeDiscretization

/-- Unit half-open cube `k + [0, 1)^m` in `Fin m → ℝ` anchored at `k : Fin m → ℤ`. -/
@[expose] def unitCubeAt {m : ℕ} (k : Fin m → ℤ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun i ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1))

lemma unitCubeAt_def {m : ℕ} (k : Fin m → ℤ) :
    unitCubeAt k = Set.pi Set.univ (fun i ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1)) := rfl

@[grind =]
lemma mem_unitCubeAt_iff {m : ℕ} (k : Fin m → ℤ) (x : Fin m → ℝ) :
    x ∈ unitCubeAt k ↔ ∀ i : Fin m, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1 := by
  simp [unitCubeAt]

lemma measurableSet_unitCubeAt {m : ℕ} (k : Fin m → ℤ) : MeasurableSet (unitCubeAt k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

@[simp]
lemma volume_unitCubeAt {m : ℕ} (k : Fin m → ℤ) : volume (unitCubeAt k) = 1 := by
  rw [unitCubeAt_def, volume_pi_pi]; simp [Real.volume_Ico]

lemma pairwise_disjoint_unitCubeAt {m : ℕ} : Pairwise (Disjoint on (unitCubeAt (m := m))) := by
  intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
  exact (Int.floor_eq_iff.mpr ((mem_unitCubeAt_iff k₁ x).mp hx₁ i)).symm.trans
    (Int.floor_eq_iff.mpr ((mem_unitCubeAt_iff k₂ x).mp hx₂ i))

lemma iUnion_unitCubeAt {m : ℕ} : (⋃ k : Fin m → ℤ, unitCubeAt k) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_unitCubeAt_iff, mem_univ, iff_true]
  exact ⟨fun i ↦ ⌊x i⌋, fun i ↦ Int.floor_eq_iff.mp rfl⟩

lemma unitCubeAt_add {m : ℕ} (g k : Fin m → ℤ) :
    unitCubeAt (g + k) = (fun i ↦ (g i : ℝ)) +ᵥ unitCubeAt k := by
  ext x; simp only [mem_unitCubeAt_iff, Pi.add_apply, Int.cast_add, mem_vadd_set, vadd_eq_add]
  exact ⟨fun hx ↦ ⟨fun i ↦ x i - g i, fun i ↦ ⟨by linarith [hx i], by linarith [hx i]⟩,
      by ext i; simp⟩,
    fun ⟨y, hy, hx⟩ i ↦ by
      have := congrFun hx i; simp only [Pi.add_apply] at this
      exact ⟨by linarith [hy i], by linarith [hy i]⟩⟩

lemma norm_sub_lt_one_of_mem_unitCubeAt {m : ℕ} {k : Fin m → ℤ} {x : Fin m → ℝ}
    (hx : x ∈ unitCubeAt k) : ‖x - (fun i ↦ (k i : ℝ))‖ < 1 :=
  (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ by
    have := (mem_unitCubeAt_iff k x).mp hx i
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Lattice restriction `S ∩ ℤ^m` viewed as a subset of `Fin m → ℤ`. -/
@[expose] def latticePoints {m : ℕ} (A : Set (Fin m → ℝ)) : Set (Fin m → ℤ) :=
  {k : Fin m → ℤ | (fun i ↦ (k i : ℝ)) ∈ A}

lemma latticePoints_def {m : ℕ} (A : Set (Fin m → ℝ)) :
    latticePoints A = {k : Fin m → ℤ | (fun i ↦ (k i : ℝ)) ∈ A} := rfl

@[simp, grind =]
lemma mem_latticePoints_iff {m : ℕ} (A : Set (Fin m → ℝ)) (k : Fin m → ℤ) :
    k ∈ latticePoints A ↔ (fun i ↦ (k i : ℝ)) ∈ A := Iff.rfl

lemma latticePoints_sub_subset {m : ℕ} (A : Set (Fin m → ℝ)) :
    latticePoints A - latticePoints A ⊆ latticePoints (A - A) :=
  fun _ ⟨k₁, hk₁, k₂, hk₂, h⟩ ↦ h ▸ ⟨_, hk₁, _, hk₂, by ext i; simp⟩

/-- Union of unit half-open cubes anchored at `S : Set (Fin m → ℤ)`. -/
@[expose] def latticeCubeUnion {m : ℕ} (S : Set (Fin m → ℤ)) : Set (Fin m → ℝ) :=
  ⋃ k ∈ S, unitCubeAt k

lemma latticeCubeUnion_def {m : ℕ} (S : Set (Fin m → ℤ)) :
    latticeCubeUnion S = ⋃ k ∈ S, unitCubeAt k := rfl

@[grind =]
lemma mem_latticeCubeUnion_iff {m : ℕ} (S : Set (Fin m → ℤ)) (x : Fin m → ℝ) :
    x ∈ latticeCubeUnion S ↔ ∃ k ∈ S, x ∈ unitCubeAt k := by simp [latticeCubeUnion]

lemma measurableSet_latticeCubeUnion {m : ℕ} (S : Set (Fin m → ℤ)) :
    MeasurableSet (latticeCubeUnion S) :=
  MeasurableSet.biUnion (Set.to_countable S) fun k _ ↦ measurableSet_unitCubeAt k

/-- Volume of the unit-cube union `latticeCubeUnion S` equals the counting measure of `S`. -/
@[simp]
theorem volume_latticeCubeUnion {m : ℕ} (S : Set (Fin m → ℤ)) :
    volume (latticeCubeUnion S) = Measure.count S := by
  rw [latticeCubeUnion_def, measure_biUnion (Set.to_countable S)
    (pairwise_disjoint_unitCubeAt.set_pairwise S) (fun k _ ↦ measurableSet_unitCubeAt k)]
  simp_rw [volume_unitCubeAt]; simp [Measure.count_apply .of_discrete]

lemma finite_latticePoints_of_isBounded {m : ℕ} {A : Set (Fin m → ℝ)}
    (hbdd : Bornology.IsBounded A) : (latticePoints A).Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin m → ℝ)
  refine (Finset.finite_toSet
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉)).subset fun k hk ↦ ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
  have habs : |(k i : ℝ)| ≤ R := (norm_le_pi_norm _ i).trans
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hk)
  exact ⟨by exact_mod_cast (by linarith [neg_abs_le (k i : ℝ), Int.le_ceil R] : -(⌈R⌉ : ℝ) ≤ k i),
    by exact_mod_cast ((le_abs_self _).trans (habs.trans (Int.le_ceil R)))⟩

lemma latticeCubeUnion_symmDiff {m : ℕ} (S₁ S₂ : Set (Fin m → ℤ)) :
    latticeCubeUnion (S₁ ∆ S₂) = latticeCubeUnion S₁ ∆ latticeCubeUnion S₂ := by
  ext x; simp only [mem_latticeCubeUnion_iff, Set.mem_symmDiff]
  have disj : ∀ {k k' : Fin m → ℤ}, x ∈ unitCubeAt k → x ∈ unitCubeAt k' → k = k' :=
    fun h1 h2 ↦ by_contra fun hne ↦ (pairwise_disjoint_unitCubeAt hne).notMem_of_mem_left h1 h2
  exact ⟨fun ⟨k, h, hxk⟩ ↦ h.elim
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨⟨k, h1, hxk⟩, fun ⟨_, hk', hxk'⟩ ↦ h2 (disj hxk hxk' ▸ hk')⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨⟨k, h1, hxk⟩, fun ⟨_, hk', hxk'⟩ ↦ h2 (disj hxk hxk' ▸ hk')⟩),
    fun h ↦ h.elim (fun ⟨⟨k, h1, hxk⟩, hn⟩ ↦ ⟨k, Or.inl ⟨h1, fun h2 ↦ hn ⟨k, h2, hxk⟩⟩, hxk⟩)
      (fun ⟨⟨k, h1, hxk⟩, hn⟩ ↦ ⟨k, Or.inr ⟨h1, fun h2 ↦ hn ⟨k, h2, hxk⟩⟩, hxk⟩)⟩

private lemma zero_int_norm_le {m : ℕ} {M : ℝ} (hM : 1 ≤ M) :
    1 + ‖fun i : Fin m ↦ ((0 : Fin m → ℤ) i : ℝ)‖ ≤ M := by
  rwa [show (fun i : Fin m ↦ ((0 : Fin m → ℤ) i : ℝ)) = 0 by ext; simp, norm_zero, add_zero]

private lemma latticeCubeUnion_vadd_subset_smul_of_convex {m : ℕ} {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) {c : Fin m → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ A)
    (g : Fin m → ℤ) {M : ℝ} (hM : 1 + ‖fun i ↦ (g i : ℝ)‖ ≤ M) :
    latticeCubeUnion (g +ᵥ latticePoints A) ⊆ c +ᵥ (1 + M / r) • ((-c) +ᵥ closure A) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let lam : ℝ := r / (r + M); have hlam0 : 0 ≤ lam := (div_pos hr (by linarith)).le
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_lt_one (by linarith)).mpr (by linarith)).le
  rintro x hx; rcases (mem_latticeCubeUnion_iff _ _).mp hx with ⟨_, ⟨k, hkA, rfl⟩, hxk⟩
  have hx_lt : ‖x - (fun i ↦ (g i : ℝ) + (k i : ℝ))‖ < 1 := by
    simpa [Pi.add_apply, Int.cast_add] using norm_sub_lt_one_of_mem_unitCubeAt hxk
  let u : Fin m → ℝ := x - (fun i ↦ (k i : ℝ))
  have hu_lt : ‖u‖ < M := (show u = (x - (fun i ↦ (g i : ℝ) + (k i : ℝ))) +
    (fun i ↦ (g i : ℝ)) by ext i; dsimp [u]; ring) ▸ (norm_add_le _ _).trans_lt (by linarith)
  have hru_ball : (r / M) • u ∈ (-c) +ᵥ A := ball_zero_subset_neg_vadd hball <| by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_lt_mul_of_pos_left hu_lt (div_pos hr hM_pos)).trans_eq (div_mul_cancel₀ r hM_pos.ne')
  have hmem := (hconv.vadd (-c)) ⟨fun i ↦ (k i : ℝ), hkA, rfl⟩ hru_ball hlam0 hlam1 (by ring)
  rw [show lam • ((-c) +ᵥ (fun i ↦ (k i : ℝ))) + (1 - lam) • ((r / M) • u) = lam • (x - c) by
    rw [show 1 - lam = M / (r + M) by dsimp [lam]; field_simp [(by linarith : r + M ≠ 0)]; ring,
      smul_smul, show M / (r + M) * (r / M) = lam by
        dsimp [lam]; field_simp [(by linarith : r + M ≠ 0), hM_pos.ne'], ← smul_add]
    congr 1; ext i; simp only [Pi.add_apply, vadd_eq_add, u, Pi.sub_apply, Pi.neg_apply]; ring]
    at hmem
  rcases hmem with ⟨a, ha, ha_eq⟩
  refine ⟨(1 + M / r) • (lam • (x - c)), ⟨lam • (x - c), ⟨a, subset_closure ha, ha_eq⟩, rfl⟩, ?_⟩
  change c + (1 + M / r) • (lam • (x - c)) = x
  rw [smul_smul, show (1 + M / r) * lam = 1 by dsimp [lam]; field_simp [hr.ne',
    (by linarith : r + M ≠ 0)], one_smul, add_sub_cancel]

private lemma smul_closure_subset_latticeCubeUnion_vadd_of_convex {m : ℕ} {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) {c : Fin m → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ A)
    (g : Fin m → ℤ) {M : ℝ} (hM : 1 + ‖fun i ↦ (g i : ℝ)‖ ≤ M) (hMr : M < r) :
    c +ᵥ (1 - M / r) • ((-c) +ᵥ closure A) ⊆ latticeCubeUnion (g +ᵥ latticePoints A) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  rintro x ⟨_, ⟨y, hy, rfl⟩, hx_eq⟩
  rw [show (-c) +ᵥ closure A = (Homeomorph.addLeft (-c)) '' closure A from rfl,
    (Homeomorph.addLeft (-c)).image_closure A] at hy
  let k0 : Fin m → ℤ := fun i ↦ ⌊x i⌋; let k : Fin m → ℤ := k0 - g
  have hx_cube : x ∈ unitCubeAt k0 := (mem_unitCubeAt_iff k0 x).mpr fun i ↦ Int.floor_eq_iff.mp rfl
  let u : Fin m → ℝ := (fun i ↦ (k i : ℝ)) - x
  have hu_lt : ‖u‖ < M := by
    rw [show u = ((fun i ↦ (k0 i : ℝ)) - x) - (fun i ↦ (g i : ℝ)) by
      ext i; simp only [u, k, Pi.sub_apply, Int.cast_sub]; ring]
    have := norm_sub_lt_one_of_mem_unitCubeAt hx_cube; rw [norm_sub_rev] at this
    exact (norm_sub_le _ _).trans_lt (by linarith)
  let w : Fin m → ℝ := (r / M) • u
  have hw_lt : ‖w‖ < r := by
    simp only [w, norm_smul, Real.norm_of_nonneg (div_pos hr hM_pos).le]
    exact (mul_lt_mul_of_pos_left hu_lt (div_pos hr hM_pos)).trans_eq (div_mul_cancel₀ r hM_pos.ne')
  obtain ⟨y', hy'A, hy'_dist⟩ := Metric.mem_closure_iff.mp hy (M / (r - M) * (r - ‖w‖))
    (mul_pos (div_pos hM_pos (sub_pos.mpr hMr)) (sub_pos.mpr hw_lt))
  let w' : Fin m → ℝ := w + ((r - M) / M) • (y - y')
  have hw'_ball : w' ∈ (-c) +ᵥ A := ball_zero_subset_neg_vadd hball <| by
    simp only [Metric.mem_ball, dist_zero_right]
    calc ‖w'‖ ≤ ‖w‖ + (r - M) / M * ‖y - y'‖ := (norm_add_le _ _).trans_eq (by simp [w, norm_smul,
        Real.norm_of_nonneg (div_pos hr hM_pos).le, Real.norm_of_nonneg
          (div_nonneg (sub_pos.mpr hMr).le hM_pos.le)])
      _ < ‖w‖ + (r - M) / M * (M / (r - M) * (r - ‖w‖)) := by gcongr; rwa [← dist_eq_norm]
      _ = r := by field_simp [hM_pos.ne', (sub_pos.mpr hMr).ne']; ring
  have hk_mem := (hconv.vadd (-c)) hy'A hw'_ball (sub_nonneg.mpr ((div_le_one hr).mpr hMr.le))
    (div_nonneg hM_pos.le hr.le) (by ring)
  rw [show (1 - M / r) • y' + (M / r) • w' = (fun i ↦ (k i : ℝ)) - c by
    rw [show (M / r) • w' = u + (1 - M / r) • (y - y') by simp only [w', w, smul_add, smul_smul,
      show M / r * (r / M) = 1 by field_simp [hr.ne', hM_pos.ne'], show M / r * ((r - M) / M) =
      1 - M / r by field_simp [hr.ne', hM_pos.ne'], one_smul], ← add_assoc, add_comm
      ((1 - M / r) • y') u, add_assoc, ← smul_add, add_sub_cancel, show (1 - M / r) • y = x - c
      from by rw [← hx_eq]; dsimp; exact (add_sub_cancel_left c _).symm]; dsimp only [u]; abel]
    at hk_mem
  rcases hk_mem with ⟨a, ha, ha_eq⟩
  have hkA : k ∈ latticePoints A := (mem_latticePoints_iff A k).mpr <|
    (show a = fun i ↦ (k i : ℝ) by
      simpa [vadd_eq_add, add_neg_cancel_left, add_sub_cancel] using congrArg (c + ·) ha_eq) ▸ ha
  exact (mem_latticeCubeUnion_iff _ _).mpr ⟨g + k, ⟨k, hkA, rfl⟩, by simpa [k] using hx_cube⟩

/-- Two-sided counting-measure sandwich for lattice points of a convex set `A ⊆ Fin m → ℝ`
containing an open ball `Metric.ball c r` (`1 < r`). -/
theorem count_latticePoints_sandwich {m : ℕ} {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) {c : Fin m → ℝ} {r : ℝ} (hr : 1 < r) (hball : Metric.ball c r ⊆ A) :
    ENNReal.ofReal ((1 - 1 / r) ^ m) * volume (closure A) ≤ Measure.count (latticePoints A) ∧
      Measure.count (latticePoints A) ≤ ENNReal.ofReal ((1 + 1 / r) ^ m) * volume (closure A) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hupper := latticeCubeUnion_vadd_subset_smul_of_convex hconv hr0 hball 0
    (zero_int_norm_le le_rfl)
  have hlower := smul_closure_subset_latticeCubeUnion_vadd_of_convex hconv hr0 hball 0
    (zero_int_norm_le le_rfl) hr
  rw [zero_vadd] at hupper hlower
  have hvol_cl : volume ((-c) +ᵥ closure A) = volume (closure A) := measure_vadd volume (-c) _
  exact ⟨(le_of_eq (by rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume
      (sub_nonneg.mpr ((div_le_one hr0).mpr hr.le)), Module.finrank_fin_fun, hvol_cl])).trans
      ((measure_mono hlower).trans_eq (volume_latticeCubeUnion _)),
    ((volume_latticeCubeUnion _).symm.le.trans (measure_mono hupper)).trans_eq (by
      rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume (by positivity),
        Module.finrank_fin_fun, hvol_cl])⟩

/-- Uniform difference-set doubling for lattice restrictions `latticePoints A` in `Fin m → ℤ`
of any bounded convex set `A ⊆ Fin m → ℝ` containing a ball of radius `r ≥ 2`. -/
theorem count_latticePoints_sub_self_le_of_convex {m : ℕ} {A : Set (Fin m → ℝ)}
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A) {c : Fin m → ℝ} {r : ℝ}
    (hr : 2 ≤ r) (hball : Metric.ball c r ⊆ A) :
    Measure.count (latticePoints A - latticePoints A) ≤
      ENNReal.ofReal ((24 * (max m 1 : ℕ) : ℝ) ^ m) * Measure.count (latticePoints A) := by
  have hAA_ball : Metric.ball (0 : Fin m → ℝ) (2 * r) ⊆ A - A := fun x hx ↦ by
    simp only [Metric.mem_ball, dist_zero_right] at hx
    have h12 : ∀ s : ℝ, |s| = 1 / 2 → c + s • x ∈ Metric.ball c r := fun s hs ↦ by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hs]; linarith
    exact ⟨c + (1 / 2 : ℝ) • x, hball (h12 (1 / 2) (by norm_num)), c + (-1 / 2 : ℝ) • x,
      hball (h12 (-1 / 2) (by norm_num)),
      by dsimp; rw [add_sub_add_left_eq_sub, ← sub_smul]; norm_num⟩
  have hdoub_cl := volume_sub_self_le_of_convex hconv.closure hbdd.closure
    ((Metric.measure_ball_pos volume c (by linarith)).trans_le
      (measure_mono (hball.trans subset_closure)))
  have hcl_AA_sub : closure (A - A) ⊆ closure A - closure A := closure_minimal
    (Set.sub_subset_sub subset_closure subset_closure) <| by
      rw [show closure A - closure A = closure A + (-closure A) by
        ext z; simp [Set.mem_add, sub_eq_add_neg]]
      exact ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).add
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).neg).isClosed
  have h1_le : 1 + 1 / (2 * r) ≤ 3 / 2 :=
    by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : 4 ≤ 2 * r)]
  have h2_le : (1 / 2 : ℝ) ≤ 1 - 1 / r :=
    by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr]
  calc Measure.count (latticePoints A - latticePoints A)
      ≤ ENNReal.ofReal ((1 + 1 / (2 * r)) ^ m) * volume (closure (A - A)) :=
          (measure_mono (latticePoints_sub_subset A)).trans
            (count_latticePoints_sandwich (hconv.sub hconv) (by linarith) hAA_ball).2
    _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ m) * volume (closure A - closure A) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h1_le m))
            (measure_mono hcl_AA_sub)
    _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ m) *
          (ENNReal.ofReal ((8 * (max m 1 : ℕ) : ℝ) ^ m) * volume (closure A)) := by gcongr
    _ = ENNReal.ofReal ((24 * (max m 1 : ℕ) : ℝ) ^ m) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume (closure A)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
            (by positivity), ← mul_pow, ← mul_pow]; congr 2; ring
    _ ≤ ENNReal.ofReal ((24 * (max m 1 : ℕ) : ℝ) ^ m) * Measure.count (latticePoints A) :=
          mul_le_mul_right ((mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (by positivity) h2_le m)) _).trans
            (count_latticePoints_sandwich hconv (by linarith : 1 < r) hball).1) _

/-- Lattice restrictions `latticePoints (A i)` of growing convex sets in `Fin m → ℝ` containing
balls of radii tending to `∞` form an additive Følner sequence on `(Fin m → ℤ, Measure.count)`. -/
theorem isAddFoelner_count_latticePoints_of_convex {m : ℕ} {ι : Type*} {l : Filter ι}
    {A : ι → Set (Fin m → ℝ)} {c : ι → Fin m → ℝ} {r : ι → ℝ}
    (hconv : ∀ᶠ i in l, Convex ℝ (A i)) (hbdd : ∀ᶠ i in l, Bornology.IsBounded (A i))
    (hball : ∀ᶠ i in l, Metric.ball (c i) (r i) ⊆ A i) (hr : Tendsto r l atTop) :
    IsAddFoelner (Fin m → ℤ) Measure.count l (fun i ↦ latticePoints (A i)) where
  eventually_measurableSet := Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete
  eventually_meas_ne_zero := by
    filter_upwards [hconv, hball, hr.eventually_gt_atTop 2] with i hi_conv hi_ball hi_r
    have hpow : (0 : ℝ) < (1 - 1 / r i) ^ m := pow_pos
      (by linarith [(div_lt_one (by linarith)).mpr (by linarith : 1 < r i)]) m
    have hvol : 0 < volume (closure (A i)) := (Metric.measure_ball_pos volume (c i)
      (by linarith)).trans_le (measure_mono (hi_ball.trans subset_closure))
    exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpow).ne' hvol.ne').trans_le
      (count_latticePoints_sandwich hi_conv (by linarith) hi_ball).1).ne'
  eventually_meas_ne_top := hbdd.mono fun _ hi ↦
    (Measure.count_apply_lt_top.mpr (finite_latticePoints_of_isBounded hi)).ne
  tendsto_meas_vadd_symmDiff g := by
    let M : ℝ := 1 + ‖fun j ↦ (g j : ℝ)‖; have hM_pos : 0 < M := by positivity
    have hlim : Tendsto (fun i ↦ ENNReal.ofReal
        (((1 + M / r i) ^ m - (1 - M / r i) ^ m) / (1 - 1 / r i) ^ m)) l (𝓝 0) := by
      simpa [ENNReal.ofReal_zero, Pi.div_def, neg_div, ← sub_eq_add_neg, one_div] using
        ENNReal.tendsto_ofReal (((tendsto_one_add_div_pow hr M m).sub
          (tendsto_one_add_div_pow hr (-M) m)).div
            (tendsto_one_add_div_pow hr (-1) m) one_ne_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hconv, hbdd, hball, hr.eventually_gt_atTop (max M 2)]
      with i hi_conv hi_bdd hi_ball hi_r
    have hi_rM : M < r i := (le_max_left M 2).trans_lt hi_r
    have hi_r2 : 2 < r i := (le_max_right M 2).trans_lt hi_r
    have hi_r0 : 0 < r i := zero_lt_two.trans hi_r2
    have hcl_fin : volume (closure (A i)) ≠ ⊤ := isBounded_volume_ne_top hi_bdd.closure
    have hcl_pos : 0 < volume (closure (A i)) := (Metric.measure_ball_pos volume (c i)
      hi_r0).trans_le (measure_mono (hi_ball.trans subset_closure))
    let S₁ := c i +ᵥ (1 + M / r i) • ((-c i) +ᵥ closure (A i))
    let S₀ := c i +ᵥ (1 - M / r i) • ((-c i) +ᵥ closure (A i))
    have hMr_le : M / r i ≤ 1 := (div_le_one hi_r0).mpr hi_rM.le
    have hS₀_sub_S₁ : S₀ ⊆ S₁ := by
      rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩; let θ := (1 - M / r i) / (1 + M / r i)
      have hden : 0 < 1 + M / r i := by positivity
      have hy_mem := (hi_conv.closure.vadd (-c i)) hy ⟨c i, subset_closure
        (hi_ball (Metric.mem_ball_self hi_r0)), neg_add_cancel (c i)⟩ (div_nonneg
        (sub_nonneg.mpr hMr_le) hden.le) (sub_nonneg.mpr ((div_le_one hden).mpr
        (by linarith [div_nonneg hM_pos.le hi_r0.le]))) (add_sub_cancel θ 1)
      rw [smul_zero, add_zero] at hy_mem
      refine ⟨(1 + M / r i) • (θ • y), ⟨θ • y, hy_mem, rfl⟩, ?_⟩
      change c i + (1 + M / r i) • (θ • y) = c i + (1 - M / r i) • y
      rw [smul_smul, show (1 + M / r i) * θ = 1 - M / r i by dsimp [θ]; field_simp [hden.ne']]
    have hsd_sub :
        latticeCubeUnion ((g +ᵥ latticePoints (A i)) ∆ latticePoints (A i)) ⊆ S₁ \ S₀ := by
      rw [latticeCubeUnion_symmDiff]
      have h0M : 1 + ‖fun i : Fin m ↦ ((0 : Fin m → ℤ) i : ℝ)‖ ≤ M :=
        zero_int_norm_le (le_add_of_nonneg_right (norm_nonneg (fun j ↦ (g j : ℝ))))
      have hU0 := latticeCubeUnion_vadd_subset_smul_of_convex hi_conv hi_r0 hi_ball 0 h0M
      have hS0 := smul_closure_subset_latticeCubeUnion_vadd_of_convex hi_conv hi_r0 hi_ball 0 h0M
        hi_rM
      rw [zero_vadd] at hU0 hS0; rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      exacts [⟨latticeCubeUnion_vadd_subset_smul_of_convex hi_conv hi_r0 hi_ball g le_rfl hx1,
        fun hx0 ↦ hx2 (hS0 hx0)⟩, ⟨hU0 hx1, fun hx0 ↦ hx2
        (smul_closure_subset_latticeCubeUnion_vadd_of_convex hi_conv hi_r0 hi_ball g le_rfl hi_rM
        hx0)⟩]
    have hvol_diff : volume (S₁ \ S₀) =
        ENNReal.ofReal ((1 + M / r i) ^ m - (1 - M / r i) ^ m) * volume (closure (A i)) := by
      have hS₀_fin : volume S₀ ≠ ⊤ := by
        dsimp only [S₀]; rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume
          (sub_nonneg.mpr hMr_le), measure_vadd]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          hcl_fin
      rw [measure_sdiff hS₀_sub_S₁ (((isClosed_closure.measurableSet.const_vadd (-c i)).const_smul₀
        (1 - M / r i)).const_vadd (c i)).nullMeasurableSet hS₀_fin]
      simp only [S₁, S₀, measure_vadd]; rw [Measure.addHaar_smul_of_nonneg volume (by positivity),
        Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hMr_le), Module.finrank_fin_fun,
        measure_vadd, ← ENNReal.sub_mul (fun _ _ ↦ hcl_fin),
        ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr hMr_le) m)]
    have hden_ge := (count_latticePoints_sandwich hi_conv (one_lt_two.trans hi_r2) hi_ball).1
    have hden_r_pos : 0 < (1 - 1 / r i) ^ m :=
      pow_pos (by linarith [(div_lt_one hi_r0).mpr (one_lt_two.trans hi_r2)]) m
    refine (ENNReal.div_le_iff ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hden_r_pos).ne'
      hcl_pos.ne').trans_le hden_ge).ne'
      (Measure.count_apply_lt_top.mpr (finite_latticePoints_of_isBounded hi_bdd)).ne).mpr ?_
    have hsub_nn : 0 ≤ (1 + M / r i) ^ m - (1 - M / r i) ^ m := sub_nonneg.mpr
      (pow_le_pow_left₀ (sub_nonneg.mpr hMr_le) (by linarith [div_nonneg hM_pos.le hi_r0.le]) m)
    calc Measure.count ((g +ᵥ latticePoints (A i)) ∆ latticePoints (A i))
        ≤ volume (S₁ \ S₀) := (volume_latticeCubeUnion _).symm.trans_le (measure_mono hsd_sub)
      _ = ENNReal.ofReal (((1 + M / r i) ^ m - (1 - M / r i) ^ m) / (1 - 1 / r i) ^ m) *
            (ENNReal.ofReal ((1 - 1 / r i) ^ m) * volume (closure (A i))) := by
          rw [hvol_diff, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hsub_nn hden_r_pos.le),
            div_mul_cancel₀ _ hden_r_pos.ne']
      _ ≤ ENNReal.ofReal (((1 + M / r i) ^ m - (1 - M / r i) ^ m) / (1 - 1 / r i) ^ m) *
            Measure.count (latticePoints (A i)) := by gcongr

end LatticeDiscretization

/-! ### 4. Homothetic Dilates `c_n • A` -/

section HomotheticDilates

private lemma smul_sub_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (A B : Set E) :
    c • A - c • B = c • (A - B) := by
  ext z; simp only [Set.mem_sub, Set.mem_smul_set]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
      ⟨a - b, ⟨a, ha, b, hb, rfl⟩, h ▸ smul_sub ..⟩,
    fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦
      ⟨c • a, ⟨a, ha, rfl⟩, c • b, ⟨b, hb, rfl⟩, h ▸ (smul_sub ..).symm⟩⟩

/-- Scaling invariance of the difference-set doubling ratio under positive homothety. -/
theorem volume_smul_sub_self_le {m : ℕ} {A : Set (Fin m → ℝ)}
    (hbdd : Bornology.IsBounded A) (hpos : 0 < volume A) {c : ℝ} (hc : 0 < c) :
    volume (c • A - c • A) ≤ (volume (A - A) / volume A) * volume (c • A) := by
  rw [smul_sub_smul, Measure.addHaar_smul_of_nonneg volume hc.le,
    Measure.addHaar_smul_of_nonneg volume hc.le, Module.finrank_fin_fun, mul_left_comm]
  exact mul_le_mul_right (ENNReal.div_mul_cancel hpos.ne' (isBounded_volume_ne_top hbdd)).symm.le _

/-- Preservation of an explicit difference-set doubling constant under positive homothety. -/
theorem volume_smul_sub_self_le_of_le {m : ℕ} {A : Set (Fin m → ℝ)} {C c : ℝ} (hc : 0 < c)
    (hC : volume (A - A) ≤ ENNReal.ofReal C * volume A) :
    volume (c • A - c • A) ≤ ENNReal.ofReal C * volume (c • A) := by
  rw [smul_sub_smul, Measure.addHaar_smul_of_nonneg volume hc.le,
    Measure.addHaar_smul_of_nonneg volume hc.le, Module.finrank_fin_fun, mul_left_comm]
  exact mul_le_mul_right hC _

/-- Dyadic ball dominance for homothetic dilates `c • A` of a bounded set `A ⊆ Metric.ball 0 R`
(`1 ≤ R`, `1 ≤ c`). -/
theorem exists_dyadic_ball_dominance_smul {m : ℕ} {A : Set (Fin m → ℝ)} {R c : ℝ}
    (hR1 : 1 ≤ R) (hA : A ⊆ Metric.ball (0 : Fin m → ℝ) R) (hc : 1 ≤ c) :
    ∃ k : ℕ, c • A ⊆ Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ k) ∧ (2 : ℝ) ^ k ≤ 2 * (c * R) ∧
      volume (Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ k)) * volume A ≤ ENNReal.ofReal ((2 * R) ^ m) *
        volume (Metric.ball (0 : Fin m → ℝ) 1) * volume (c • A) := by
  have hcR1 : 1 ≤ c * R := hc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hR1)
  let k : ℕ := Nat.clog 2 ⌈c * R⌉₊
  have hk_ge : c * R ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil (c * R)).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈c * R⌉₊)
  have hk_le : (2 : ℝ) ^ k ≤ 2 * (c * R) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simp only [hk0, pow_zero]; linarith
    · have hlt : 2 ^ (k - 1) < ⌈c * R⌉₊ := Nat.lt_of_not_ge fun hle ↦ by
        have h := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle; change k ≤ k - 1 at h; omega
      have hceil_lt := Nat.ceil_lt_add_one (zero_lt_one.trans_le hcR1).le
      have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) + 1 ≤ (⌈c * R⌉₊ : ℝ) := by exact_mod_cast hlt
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hkpos]
        _ ≤ 2 * (c * R) := by push_cast at hcast; linarith
  have hsub : c • A ⊆ Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ k) := fun _ ⟨a, ha, ha_eq⟩ ↦ by
    rw [← ha_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_zero_right] using hA ha)
      (zero_lt_one.trans_le hc)).trans_le hk_ge
  have hball_eq : volume (Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ k)) =
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ m) * volume (Metric.ball (0 : Fin m → ℝ) 1) := by
    have heq : Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ k) =
        ((2 : ℝ) ^ k) • Metric.ball (0 : Fin m → ℝ) 1 := Set.ext fun x ↦ by
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]; refine ⟨fun hx ↦
        ⟨((2 : ℝ) ^ k)⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, norm_smul, Real.norm_of_nonneg (by positivity)]; exact
          (mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (mul_one _)⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_lt_mul_of_pos_left hx (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
    rw [heq, Measure.addHaar_smul_of_nonneg volume (by positivity), Module.finrank_fin_fun]
  refine ⟨k, hsub, hk_le, ?_⟩
  rw [hball_eq, Measure.addHaar_smul_of_nonneg volume (by positivity), Module.finrank_fin_fun]
  calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ m) * volume (Metric.ball (0 : Fin m → ℝ) 1) * volume A
      ≤ ENNReal.ofReal ((2 * (c * R)) ^ m) * volume (Metric.ball (0 : Fin m → ℝ) 1) * volume A := by
        gcongr
    _ = ENNReal.ofReal ((2 * R) ^ m) * volume (Metric.ball (0 : Fin m → ℝ) 1) *
          (ENNReal.ofReal (c ^ m) * volume A) := by
        rw [show (2 * (c * R)) ^ m = (2 * R) ^ m * c ^ m by ring,
          ENNReal.ofReal_mul (by positivity)]; ring

/-- Homothetic dilates `c i • A` of a bounded measurable positive-volume set `A ⊆ Fin m → ℝ`
form an additive Følner sequence whenever `Tendsto c l atTop`. -/
theorem isAddFoelner_volume_smul {m : ℕ} {ι : Type*} {l : Filter ι}
    {A : Set (Fin m → ℝ)} (hmeas : MeasurableSet A) (hbdd : Bornology.IsBounded A)
    (hpos : 0 < volume A) {c : ι → ℝ} (hc : Tendsto c l atTop) :
    IsAddFoelner (Fin m → ℝ) volume l (fun i ↦ c i • A) where
  eventually_measurableSet := (hc.eventually_gt_atTop 0).mono fun i _ ↦ hmeas.const_smul₀ (c i)
  eventually_meas_ne_zero := (hc.eventually_gt_atTop 0).mono fun i hi ↦ by
    rw [Measure.addHaar_smul_of_nonneg volume hi.le, Module.finrank_fin_fun]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hi m)).ne' hpos.ne').ne'
  eventually_meas_ne_top := (hc.eventually_gt_atTop 0).mono fun i hi ↦ by
    rw [Measure.addHaar_smul_of_nonneg volume hi.le, Module.finrank_fin_fun]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isBounded_volume_ne_top hbdd)
  tendsto_meas_vadd_symmDiff g := by
    let φ : (Fin m → ℝ) → ℝ := A.indicator 1
    have hφ_int : Integrable φ volume := (integrableOn_const (C := (1 : ℝ))
      (hs := isBounded_volume_ne_top hbdd)).integrable_indicator hmeas
    have hL1 : Tendsto (fun i ↦ ∫ x, ‖φ (x - (c i)⁻¹ • g) - φ x‖) l (𝓝 0) := by
      simpa only [sub_zero] using hφ_int.tendsto_integral_norm_translate_sub (by
        simpa [Function.comp_def, zero_smul] using (tendsto_inv_atTop_zero.comp hc).smul_const g :
        Tendsto (fun i ↦ (c i)⁻¹ • g) l (𝓝 (0 : Fin m → ℝ)))
    have hlim : Tendsto (fun i ↦ ENNReal.ofReal (∫ x, ‖φ (x - (c i)⁻¹ • g) - φ x‖) / volume A)
        l (𝓝 0) := by
      simpa using ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hL1) (Or.inr hpos.ne')
    refine hlim.congr' ((hc.eventually_gt_atTop 0).mono fun i hi ↦ ?_); dsimp only
    have hset : (g +ᵥ (c i • A)) ∆ (c i • A) = c i • (((c i)⁻¹ • g +ᵥ A) ∆ A) := by
      change (g +ᵥ (c i • A)) ∆ (c i • A) = (fun x ↦ c i • x) '' (((c i)⁻¹ • g +ᵥ A) ∆ A)
      rw [Set.image_symmDiff (smul_right_injective (Fin m → ℝ) hi.ne')]; congr 1; ext x
      simp only [mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ ⟨(c i)⁻¹ • g + a, ⟨a, ha, rfl⟩,
          by rw [smul_add, smul_smul, mul_inv_cancel₀ hi.ne', one_smul, hx]⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ ⟨c i • a, ⟨a, ha, rfl⟩,
          by rw [← hx, smul_add, smul_smul, mul_inv_cancel₀ hi.ne', one_smul]⟩⟩
    have hvol_sd : volume (((c i)⁻¹ • g +ᵥ A) ∆ A) =
        ENNReal.ofReal (∫ x, ‖φ (x - (c i)⁻¹ • g) - φ x‖) := by
      rw [show (fun x ↦ ‖φ (x - (c i)⁻¹ • g) - φ x‖) =
          fun x ↦ ‖((fun t ↦ φ (t - (c i)⁻¹ • g)) - φ) x‖ from rfl,
        ofReal_integral_norm_eq_lintegral_eNorm ((hφ_int.comp_sub_right _).sub hφ_int),
        ← lintegral_indicator_one ((hmeas.const_vadd ((c i)⁻¹ • g)).symmDiff hmeas)]
      refine lintegral_congr fun x ↦ ?_
      have hx_mem : x ∈ (c i)⁻¹ • g +ᵥ A ↔ x - (c i)⁻¹ • g ∈ A := by
        simp only [mem_vadd_set, vadd_eq_add]; exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by simpa using ha,
          fun hx ↦ ⟨x - (c i)⁻¹ • g, hx, add_sub_cancel _ _⟩⟩
      by_cases hx1 : x - (c i)⁻¹ • g ∈ A <;> by_cases hx2 : x ∈ A <;>
        simp [φ, Set.indicator, Set.mem_symmDiff, hx_mem, hx1, hx2]
    rw [hset, Measure.addHaar_smul_of_nonneg volume hi.le, Measure.addHaar_smul_of_nonneg volume
      hi.le, Module.finrank_fin_fun, ENNReal.mul_div_mul_left _ _
        (ENNReal.ofReal_pos.mpr (pow_pos hi m)).ne' ENNReal.ofReal_ne_top, hvol_sd]

/-- Homothetic dilates `c i • A` of a bounded measurable positive-volume set in
`EuclideanSpace ℝ (Fin m)` form an additive Følner sequence whenever `Tendsto c l atTop`. -/
theorem isAddFoelner_volume_smul_euclidean {m : ℕ} {ι : Type*} {l : Filter ι}
    {A : Set (EuclideanSpace ℝ (Fin m))} (hmeas : MeasurableSet A) (hbdd : Bornology.IsBounded A)
    (hpos : 0 < volume A) {c : ι → ℝ} (hc : Tendsto c l atTop) :
    IsAddFoelner (EuclideanSpace ℝ (Fin m)) volume l (fun i ↦ c i • A) := by
  let eL := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv
  have hA' := isAddFoelner_volume_smul (A := eL '' A)
    (eL.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hmeas)
    ((eL : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ)).lipschitzWith.isBounded_image hbdd)
    ((volume_toLp_symm_image A).symm ▸ hpos) hc
  have himg_smul : ∀ r : ℝ, eL '' (r • A) = r • (eL '' A) := fun r ↦ Set.ext fun z ↦ by
    simp only [mem_image, mem_smul_set]; exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦
      ⟨eL a, ⟨a, ha, rfl⟩, h ▸ map_smul eL r a⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦
      ⟨r • a, ⟨a, ha, rfl⟩, h ▸ (map_smul eL r a).symm⟩⟩
  refine ⟨(hc.eventually_gt_atTop 0).mono fun i _ ↦ hmeas.const_smul₀ (c i),
    hA'.eventually_meas_ne_zero.mono fun i hi ↦ by rwa [← volume_toLp_symm_image (c i • A),
      himg_smul], hA'.eventually_meas_ne_top.mono fun i hi ↦ by
      rwa [← volume_toLp_symm_image (c i • A), himg_smul],
    fun g ↦ (hA'.tendsto_meas_vadd_symmDiff (eL g)).congr fun i ↦ by
      rw [← volume_toLp_symm_image ((g +ᵥ (c i • A)) ∆ (c i • A)),
        ← volume_toLp_symm_image (c i • A), image_vadd_symmDiff_cle eL g (c i • A),
        himg_smul (c i)]⟩

end HomotheticDilates

/-! ### 5. Subgraph Lifts, Concave Densities, and Rescaled Kernels -/

section SubgraphAndWeighted

/-- Subgraph `{(x, y) | x ∈ S ∧ 0 ≤ y ∧ y ≤ p x}` in `α × ℝ`. -/
@[expose] def subgraph {α : Type*} (S : Set α) (p : α → ℝ) : Set (α × ℝ) :=
  {z | z.1 ∈ S ∧ 0 ≤ z.2 ∧ z.2 ≤ p z.1}

lemma subgraph_def {α : Type*} (S : Set α) (p : α → ℝ) :
    subgraph S p = {z | z.1 ∈ S ∧ 0 ≤ z.2 ∧ z.2 ≤ p z.1} := rfl

@[grind =]
lemma mem_subgraph_iff {α : Type*} (S : Set α) (p : α → ℝ) (z : α × ℝ) :
    z ∈ subgraph S p ↔ z.1 ∈ S ∧ 0 ≤ z.2 ∧ z.2 ≤ p z.1 := Iff.rfl

lemma measurableSet_subgraph {α : Type*} [MeasurableSpace α] {S : Set α} {p : α → ℝ}
    (hS : MeasurableSet S) (hp : Measurable p) : MeasurableSet (subgraph S p) :=
  (hS.preimage measurable_fst).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hp.comp measurable_fst)))

lemma convex_subgraph {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {p : E → ℝ}
    (hconv : Convex ℝ S) (hconc : ConcaveOn ℝ S p) : Convex ℝ (subgraph S p) := by
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁0, hy₁p⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂0, hy₂p⟩ a b ha hb hab
  refine ⟨hconv hx₁ hx₂ ha hb hab, add_nonneg (mul_nonneg ha hy₁0) (mul_nonneg hb hy₂0), ?_⟩
  have hconc' := hconc.2 hx₁ hx₂ ha hb hab
  dsimp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hconc' ⊢
  exact (add_le_add (mul_le_mul_of_nonneg_left hy₁p ha)
    (mul_le_mul_of_nonneg_left hy₂p hb)).trans hconc'

private lemma preimage_subgraph_of_mem {α : Type*} {S : Set α} {p : α → ℝ} {x : α} (hx : x ∈ S) :
    Prod.mk x ⁻¹' subgraph S p = Set.Icc (0 : ℝ) (p x) := by ext y; simp [mem_subgraph_iff, hx]

private lemma preimage_subgraph_of_notMem {α : Type*} {S : Set α} {p : α → ℝ} {x : α}
    (hx : x ∉ S) : Prod.mk x ⁻¹' subgraph S p = ∅ := by ext y; simp [mem_subgraph_iff, hx]

/-- Tonelli volume formula for `subgraph S p` under a product measure `μ.prod volume`. -/
theorem volume_subgraph_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {p : α → ℝ} (hS : MeasurableSet S) (hp : Measurable p) :
    (μ.prod volume) (subgraph S p) = ∫⁻ x in S, ENNReal.ofReal (p x) ∂μ := by
  rw [Measure.prod_apply (measurableSet_subgraph hS hp), ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [preimage_subgraph_of_mem hx, Real.volume_Icc, sub_zero, Set.indicator_of_mem hx]
  · rw [preimage_subgraph_of_notMem hx, measure_empty, Set.indicator_of_notMem hx]

/-- Tonelli volume formula for `subgraph S p` in `(Fin m → ℝ) × ℝ`. -/
theorem volume_subgraph {m : ℕ} {S : Set (Fin m → ℝ)} {p : (Fin m → ℝ) → ℝ}
    (hS : MeasurableSet S) (hp : Measurable p) :
    volume (subgraph S p) = ∫⁻ x in S, ENNReal.ofReal (p x) :=
  volume_subgraph_prod (μ := (volume : Measure (Fin m → ℝ))) hS hp

/-- Tonelli $L^1$-symmetric-difference identity for subgraphs of nonnegative functions. -/
theorem volume_subgraph_symmDiff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S₁ S₂ : Set α} {p₁ p₂ : α → ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hnn₁ : ∀ x ∈ S₁, 0 ≤ p₁ x) (hnn₂ : ∀ x ∈ S₂, 0 ≤ p₂ x) :
    (μ.prod volume) (subgraph S₁ p₁ ∆ subgraph S₂ p₂) =
      ∫⁻ x, ENNReal.ofReal |S₁.indicator p₁ x - S₂.indicator p₂ x| ∂μ := by
  rw [Measure.prod_apply
    ((measurableSet_subgraph hS₁ hp₁).symmDiff (measurableSet_subgraph hS₂ hp₂))]
  refine lintegral_congr fun x ↦ ?_
  have hIcc_sd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      volume (Set.Icc (0 : ℝ) a ∆ Set.Icc (0 : ℝ) b) = ENNReal.ofReal |a - b| := by
    intro a b ha hb; wlog hab : a ≤ b generalizing a b
    · rw [symmDiff_comm, abs_sub_comm]; exact this b a hb ha (le_of_not_ge hab)
    have hs : Set.Icc (0 : ℝ) a ∆ Set.Icc (0 : ℝ) b = Set.Ioc a b := by
      rw [symmDiff_of_le (Set.Icc_subset_Icc_right hab)]; ext y; simp only [Set.mem_sdiff,
        Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨⟨h0, _⟩, hn⟩ ↦ ⟨lt_of_not_ge fun ha' ↦ hn ⟨h0, ha'⟩, by assumption⟩,
        fun ⟨hay, hyb⟩ ↦ ⟨⟨ha.trans hay.le, hyb⟩, fun h ↦ hay.not_ge h.2⟩⟩
    rw [hs, Real.volume_Ioc, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  rw [show Prod.mk x ⁻¹' (subgraph S₁ p₁ ∆ subgraph S₂ p₂) =
    (Prod.mk x ⁻¹' subgraph S₁ p₁) ∆ (Prod.mk x ⁻¹' subgraph S₂ p₂) by ext y; simp]
  by_cases hx₁ : x ∈ S₁ <;> by_cases hx₂ : x ∈ S₂
  · rw [preimage_subgraph_of_mem hx₁, preimage_subgraph_of_mem hx₂,
      hIcc_sd _ _ (hnn₁ x hx₁) (hnn₂ x hx₂), Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₂]
  · rw [preimage_subgraph_of_mem hx₁, preimage_subgraph_of_notMem hx₂,
      show Set.Icc (0 : ℝ) (p₁ x) ∆ ∅ = Set.Icc 0 (p₁ x) by simp [Set.symmDiff_def],
      Real.volume_Icc, sub_zero, Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂, sub_zero,
      abs_of_nonneg (hnn₁ x hx₁)]
  · rw [preimage_subgraph_of_notMem hx₁, preimage_subgraph_of_mem hx₂,
      show ∅ ∆ Set.Icc (0 : ℝ) (p₂ x) = Set.Icc 0 (p₂ x) by simp [Set.symmDiff_def],
      Real.volume_Icc, sub_zero, Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂, zero_sub,
      abs_neg, abs_of_nonneg (hnn₂ x hx₂)]
  · simp [preimage_subgraph_of_notMem hx₁, preimage_subgraph_of_notMem hx₂, hx₁, hx₂]

/-- Uniform pointwise envelope for a concave probability density on a bounded convex set `S`:
every `x₀ ∈ S` satisfies `p x₀ ≤ 2 ^ (m + 1) / (volume S).toReal`. -/
theorem concave_density_le_of_integral_eq_one {m : ℕ} {S : Set (Fin m → ℝ)} {p : (Fin m → ℝ) → ℝ}
    (hconv : Convex ℝ S) (hmeas : MeasurableSet S) (hbdd : Bornology.IsBounded S)
    (hconc : ConcaveOn ℝ S p) (hp_nn : ∀ x ∈ S, 0 ≤ p x) (hp_int : ∫ x in S, p x = 1)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ S) : p x₀ ≤ 2 ^ (m + 1) / (volume S).toReal := by
  have hp_intOn : IntegrableOn p S volume :=
    by_contra fun hnot ↦ by rw [integral_undef hnot] at hp_int; norm_num at hp_int
  have hvol_pos : 0 < volume S := by_contra fun h0 ↦ by
    rw [Measure.restrict_eq_zero.mpr (le_antisymm (le_of_not_gt h0) bot_le),
      integral_zero_measure] at hp_int; norm_num at hp_int
  have hvol_fin : volume S ≠ ⊤ := isBounded_volume_ne_top hbdd
  let S₁₂ : Set (Fin m → ℝ) := ((1 / 2 : ℝ) • x₀) +ᵥ ((1 / 2 : ℝ) • S)
  have hS₁₂_sub : S₁₂ ⊆ S := fun _ ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦
    hy ▸ hconv hx₀ hz (by norm_num) (by norm_num) (by norm_num)
  have hS₁₂_vol : volume S₁₂ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume S := by
    dsimp only [S₁₂]
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume (by norm_num), Module.finrank_fin_fun]
  have hp_low : ∀ y ∈ S₁₂, (1 / 2 : ℝ) * p x₀ ≤ p y := fun _ ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by
    have hc := hconc.2 hx₀ hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [← hy]; dsimp only [smul_eq_mul, vadd_eq_add] at hc ⊢; linarith [hp_nn z hz]
  have hint_le : ((1 / 2 : ℝ) * p x₀) * (volume S₁₂).toReal ≤ 1 :=
    calc ((1 / 2 : ℝ) * p x₀) * (volume S₁₂).toReal
        = ∫ _ in S₁₂, ((1 / 2 : ℝ) * p x₀) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ ∫ y in S₁₂, p y := setIntegral_mono_on
          (integrableOn_const (hs := hS₁₂_vol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_fin))
          (hp_intOn.mono_set hS₁₂_sub)
          ((hmeas.const_smul₀ (1 / 2 : ℝ)).const_vadd ((1 / 2 : ℝ) • x₀)) hp_low
      _ ≤ ∫ y in S, p y := setIntegral_mono_set hp_intOn
          (ae_restrict_of_forall_mem hmeas hp_nn) (Eventually.of_forall fun _ hx ↦ hS₁₂_sub hx)
      _ = 1 := hp_int
  rw [hS₁₂_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hint_le
  rw [le_div_iff₀ (ENNReal.toReal_pos hvol_pos.ne' hvol_fin)]
  have hpow : (2 ^ (m + 1) : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) = 1 := by
    rw [← pow_succ', one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)]

/-- Explicit $L^1$ translation modulus for a concave probability density supported on a convex set
`S ⊆ Fin m → ℝ` containing `Metric.ball c r` (`0 < r`), proved via subgraph lifting to
`(Fin m → ℝ) × ℝ`. -/
theorem integral_abs_indicator_sub_le_of_concave {m : ℕ} {S : Set (Fin m → ℝ)}
    {p : (Fin m → ℝ) → ℝ} (hconv : Convex ℝ S) (hmeas : MeasurableSet S)
    (hconc : ConcaveOn ℝ S p) (hp_meas : Measurable p) (hp_nn : ∀ x ∈ S, 0 ≤ p x)
    (hp_int : ∫ x in S, p x = 1) {c : Fin m → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ S) (h : Fin m → ℝ) :
    ∫ x, |S.indicator p (x - h) - S.indicator p x| ≤ 2 * ((1 + 2 * ‖h‖ / r) ^ (m + 1) - 1) := by
  have hp_intOn : IntegrableOn p S volume :=
    by_contra fun hnot ↦ by rw [integral_undef hnot] at hp_int; norm_num at hp_int
  have hp_ind : Integrable (S.indicator p) volume := (integrable_indicator_iff hmeas).mpr hp_intOn
  let s : ℝ := 1 + 2 * ‖h‖ / r; have hs_ge : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  let G : Set ((Fin m → ℝ) × ℝ) := subgraph S p
  have hG_vol : volume G = 1 := by
    rw [volume_subgraph hmeas hp_meas, ← ofReal_integral_eq_lintegral_ofReal hp_intOn
      (ae_restrict_of_forall_mem hmeas hp_nn), hp_int, ENNReal.ofReal_one]
  let c₀ : (Fin m → ℝ) × ℝ := (c, 0); let G₀ : Set ((Fin m → ℝ) × ℝ) := (-c₀) +ᵥ G
  have hG₀_sub : G₀ ⊆ s • G₀ ∧ ((h, (0 : ℝ)) +ᵥ G₀) ⊆ s • G₀ := by
    have h0G₀ : (0 : (Fin m → ℝ) × ℝ) ∈ G₀ := ⟨c₀, ⟨hball (Metric.mem_ball_self hr), le_rfl,
      hp_nn c (hball (Metric.mem_ball_self hr))⟩, neg_add_cancel c₀⟩
    by_cases hh : h = 0
    · subst hh; simp only [s, norm_zero, mul_zero, zero_div, add_zero]
      exact ⟨by simp, fun z ⟨w, hw, hzw⟩ ↦ by
        simpa only [one_smul, ← hzw, ← Prod.zero_eq_mk, zero_vadd] using hw⟩
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh; let u : Fin m → ℝ := (r / 2 / ‖h‖) • h
      have hu_ball : c + u ∈ S := hball <| by
        simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, u, norm_smul]
        rw [Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hh_pos.ne']; linarith
      have hz_mem : (u, (0 : ℝ)) ∈ G₀ := ⟨(c + u, 0), ⟨hu_ball, le_rfl, hp_nn _ hu_ball⟩,
        Prod.ext (by dsimp [c₀, vadd_eq_add]; rw [neg_add_cancel_left]) (by simp [c₀])⟩
      exact vadd_subset_smul_of_convex ((convex_subgraph hconv hconc).vadd (-c₀)) h0G₀ hz_mem
        (by positivity) (Prod.ext (funext fun i ↦ by dsimp [u]; field_simp [hr.ne', hh_pos.ne'])
          (by simp))
  let eME : ((Fin m → ℝ) × ℝ) ≃ᵐ (Fin (m + 1) → ℝ) := MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have he_mp : MeasurePreserving eME volume volume := ((volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ ℝ) 0).symm).comp Measure.measurePreserving_swap
  have he_app : ∀ x y, eME (x, y) = Fin.insertNth 0 y x := fun _ _ ↦ rfl
  have he_add : ∀ a b, eME (a + b) = eME a + eME b :=
    fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [he_app]
  have he_smul : ∀ (a : ℝ) b, eME (a • b) = a • eME b :=
    fun _ ⟨_, _⟩ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [he_app]
  have he_vadd : ∀ v (A : Set ((Fin m → ℝ) × ℝ)), eME '' (v +ᵥ A) = eME v +ᵥ (eME '' A) :=
    fun v A ↦ Set.ext fun z ↦ by simp only [mem_image, mem_vadd_set, vadd_eq_add]; exact
      ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨eME w, ⟨w, hw, rfl⟩, h ▸ (he_add v w).symm⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨v + w, ⟨w, hw, rfl⟩, h ▸ he_add v w⟩⟩
  have he_smul_set : ∀ (a : ℝ) (A : Set ((Fin m → ℝ) × ℝ)), eME '' (a • A) = a • (eME '' A) :=
    fun a A ↦ Set.ext fun z ↦ by simp only [mem_image, mem_smul_set]; exact
      ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨eME w, ⟨w, hw, rfl⟩, h ▸ (he_smul a w).symm⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨a • w, ⟨w, hw, rfl⟩, h ▸ he_smul a w⟩⟩
  have he_pre : ∀ B : Set ((Fin m → ℝ) × ℝ), eME '' B = eME.symm ⁻¹' B :=
    fun B ↦ congrFun (Set.image_eq_preimage_of_inverse eME.left_inv eME.right_inv) B
  have hG'_vol : volume (eME '' G) = 1 := by rw [he_pre]; exact (he_mp.symm.measure_preimage
    (measurableSet_subgraph hmeas hp_meas).nullMeasurableSet).trans hG_vol
  have he_G₀ : eME '' G₀ = (-eME c₀) +ᵥ (eME '' G) := by
    dsimp only [G₀]; rw [he_vadd]; congr 2; exact eq_neg_of_add_eq_zero_left (by
      rw [← he_add, neg_add_cancel]; ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [he_app])
  have hbound := volume_vadd_symmDiff_le_of_subset_smul
    (eME.measurableEmbedding.measurableSet_image.mpr (measurableSet_subgraph hmeas hp_meas))
    (hG'_vol ▸ ENNReal.one_ne_top) hs_ge
    (by rw [← he_G₀, ← he_smul_set]; exact Set.image_mono hG₀_sub.1)
    (by rw [← he_G₀, ← he_smul_set, ← he_vadd]; exact Set.image_mono hG₀_sub.2)
  rw [hG'_vol, mul_one, Module.finrank_fin_fun] at hbound
  have hG_vadd : (h, (0 : ℝ)) +ᵥ G = subgraph (h +ᵥ S) (fun x ↦ p (x - h)) := by
    ext ⟨x, y⟩; simp only [mem_vadd_set, mem_subgraph_iff, vadd_eq_add]; refine
      ⟨fun ⟨⟨a, y'⟩, ⟨ha, hy0, hyp⟩, hxy⟩ ↦ ?_, fun ⟨⟨a, ha, ha_eq⟩, hy0, hyp⟩ ↦ ⟨(a, y),
        ⟨ha, hy0, by rwa [← ha_eq, add_sub_cancel_left] at hyp⟩, Prod.ext ha_eq (zero_add y)⟩⟩
    have hx' : h + a = x := (Prod.ext_iff.mp hxy).1
    have hy' : y' = y := by simpa using (Prod.ext_iff.mp hxy).2
    exact ⟨⟨a, ha, hx'⟩, hy' ▸ hy0, by rw [← hx', add_sub_cancel_left, ← hy']; exact hyp⟩
  have hind' : (h +ᵥ S).indicator (fun z ↦ p (z - h)) = fun x ↦ S.indicator p (x - h) := by
    ext x; by_cases hx : x - h ∈ S
    · rw [Set.indicator_of_mem (Set.mem_vadd_set.mpr ⟨x - h, hx, add_sub_cancel h x⟩),
        Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem fun hxh ↦ let ⟨a, ha, ha_eq⟩ := Set.mem_vadd_set.mp hxh
        hx (by simpa [← ha_eq, add_sub_cancel_left] using ha), Set.indicator_of_notMem hx]
  have hsd_vol : volume ((eME (h, (0 : ℝ)) +ᵥ (eME '' G)) ∆ (eME '' G)) =
      ENNReal.ofReal (∫ x, |S.indicator p (x - h) - S.indicator p x|) := by
    rw [← he_vadd, ← Set.image_symmDiff eME.injective, he_pre, he_mp.symm.measure_preimage
      (((measurableSet_subgraph hmeas hp_meas).const_vadd (h, 0)).symmDiff
        (measurableSet_subgraph hmeas hp_meas)).nullMeasurableSet, hG_vadd]
    change ((volume : Measure (Fin m → ℝ)).prod volume)
      (subgraph (h +ᵥ S) (fun x ↦ p (x - h)) ∆ G) = _
    rw [volume_subgraph_symmDiff (p₁ := fun x ↦ p (x - h)) (hmeas.const_vadd h) hmeas
      (hp_meas.comp (measurable_id.sub measurable_const)) hp_meas
      (fun _ hxh ↦ let ⟨a, ha, ha_eq⟩ := Set.mem_vadd_set.mp hxh
        by simpa [← ha_eq, add_sub_cancel_left] using hp_nn a ha) hp_nn]
    simp_rw [congrFun hind']
    simpa only [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_eNorm ((hp_ind.comp_sub_right h).sub hp_ind)).symm
  rw [hsd_vol] at hbound; exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (one_le_pow₀ hs_ge)))).mp hbound

/-- Concave probability densities on growing convex bodies containing balls of radii `r i → ∞`
are $L^1$-asymptotically translation invariant. -/
theorem tendsto_integral_abs_indicator_sub_of_concave {m : ℕ} {ι : Type*} {l : Filter ι}
    {S : ι → Set (Fin m → ℝ)} {p : ι → (Fin m → ℝ) → ℝ} {c : ι → Fin m → ℝ} {r : ι → ℝ}
    (hconv : ∀ᶠ i in l, Convex ℝ (S i)) (hmeas : ∀ᶠ i in l, MeasurableSet (S i))
    (hconc : ∀ᶠ i in l, ConcaveOn ℝ (S i) (p i)) (hp_meas : ∀ᶠ i in l, Measurable (p i))
    (hp_nn : ∀ᶠ i in l, ∀ x ∈ S i, 0 ≤ p i x) (hp_int : ∀ᶠ i in l, ∫ x in S i, p i x = 1)
    (hball : ∀ᶠ i in l, Metric.ball (c i) (r i) ⊆ S i) (hr : Tendsto r l atTop) (h : Fin m → ℝ) :
    Tendsto (fun i ↦ ∫ x, |(S i).indicator (p i) (x - h) - (S i).indicator (p i) x|) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ 2 * ((1 + 2 * ‖h‖ / r i) ^ (m + 1) - 1)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_one_add_div_pow hr (2 * ‖h‖) (m + 1)).sub (tendsto_const_nhds (x := (1 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hconv, hmeas, hconc, hp_meas, hp_nn, hp_int, hball, hr.eventually_gt_atTop 0]
    with i hc hm hco hpm hnn hi hb hr0
  exact integral_abs_indicator_sub_le_of_concave hc hm hco hpm hnn hi hr0 hb h

/-- Rescaled density `x ↦ c⁻¹ ^ m * p (c⁻¹ • x)` on `Fin m → ℝ`. -/
@[expose] noncomputable def rescaleDensity {m : ℕ} (c : ℝ) (p : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  c⁻¹ ^ m * p (c⁻¹ • x)

lemma rescaleDensity_def {m : ℕ} (c : ℝ) (p : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    rescaleDensity c p x = c⁻¹ ^ m * p (c⁻¹ • x) := rfl

@[grind =]
lemma rescaleDensity_apply {m : ℕ} (c : ℝ) (p : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    rescaleDensity c p x = c⁻¹ ^ m * p (c⁻¹ • x) := rfl

/-- Total integral invariance for `rescaleDensity c p` when `0 < c`. -/
theorem integral_rescaleDensity {m : ℕ} {c : ℝ} (hc : 0 < c) (p : (Fin m → ℝ) → ℝ) :
    ∫ x, rescaleDensity c p x = ∫ x, p x := by
  change ∫ x, c⁻¹ ^ m * p (c⁻¹ • x) = ∫ x, p x
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume p hc.le,
    Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_pos hc m).ne', one_mul]

/-- Pointwise envelope scaling for `rescaleDensity c p`. -/
theorem rescaleDensity_le_of_le {m : ℕ} {c M : ℝ} (hc : 0 < c) {p : (Fin m → ℝ) → ℝ}
    (hp : ∀ x, p x ≤ M) (x : Fin m → ℝ) : rescaleDensity c p x ≤ c⁻¹ ^ m * M :=
  mul_le_mul_of_nonneg_left (hp _) (pow_nonneg (inv_nonneg.mpr hc.le) m)

/-- $L^1$ translation continuity of `rescaleDensity (c i) p` as `Tendsto c l atTop`. -/
theorem tendsto_integral_abs_rescaleDensity_sub {m : ℕ} {ι : Type*} {l : Filter ι}
    {p : (Fin m → ℝ) → ℝ} (hp : Integrable p volume) {c : ι → ℝ} (hc : Tendsto c l atTop)
    (h : Fin m → ℝ) :
    Tendsto (fun i ↦ ∫ x, |rescaleDensity (c i) p (x - h) - rescaleDensity (c i) p x|) l (𝓝 0) := by
  have hL1 : Tendsto (fun i ↦ ∫ u, ‖p (u - (c i)⁻¹ • h) - p u‖) l (𝓝 0) := by
    simpa only [sub_zero] using hp.tendsto_integral_norm_translate_sub (by
      simpa [Function.comp_def, zero_smul] using (tendsto_inv_atTop_zero.comp hc).smul_const h :
      Tendsto (fun i ↦ (c i)⁻¹ • h) l (𝓝 (0 : Fin m → ℝ)))
  refine hL1.congr' ((hc.eventually_gt_atTop 0).mono fun i hi ↦ ?_); dsimp only
  rw [show (fun x ↦ |rescaleDensity (c i) p (x - h) - rescaleDensity (c i) p x|) =
      fun x ↦ (c i)⁻¹ ^ m * |p ((c i)⁻¹ • x - (c i)⁻¹ • h) - p ((c i)⁻¹ • x)| from funext fun x ↦
    by simp only [rescaleDensity_apply, ← mul_sub, abs_mul, abs_of_nonneg
      (pow_nonneg (inv_nonneg.mpr hi.le) m), smul_sub], integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun u ↦ |p (u - (c i)⁻¹ • h) - p u|) hi.le,
    Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_pos hi m).ne', one_mul]; rfl

end SubgraphAndWeighted

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Growing symmetric hypercubes `[- (n + 1), n + 1]^m` form an additive Følner sequence in
`(Fin m → ℝ, volume)`. -/
theorem isAddFoelner_volume_hypercube (m : ℕ) :
    IsAddFoelner (Fin m → ℝ) volume atTop
      (fun n : ℕ ↦ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-(n + 1 : ℝ)) (n + 1))) :=
  isAddFoelner_volume_box _ _ (Eventually.of_forall fun _ _ ↦ by linarith) fun _ ↦ by
    rw [show (fun n : ℕ ↦ (n + 1 : ℝ) - -(n + 1 : ℝ)) = fun n : ℕ ↦ 2 * ((n : ℝ) + 1) by
      ext n; ring]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)

/-- Non-Følner counterexample in `Fin m → ℝ` (`0 < m`): constant unit hypercube `[-1, 1]^m`. -/
theorem not_isAddFoelner_volume_const_hypercube {m : ℕ} (hm : 0 < m) :
    ¬ IsAddFoelner (Fin m → ℝ) volume atTop
      (fun _ : ℕ ↦ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1)) := by
  intro hF; let i₀ : Fin m := ⟨0, hm⟩; let g : Fin m → ℝ := Pi.single i₀ 3
  let Q : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1)
  have hdisj : Disjoint (g +ᵥ Q) Q := Set.disjoint_left.mpr fun x ⟨y, hy, hyx⟩ hx ↦ by
    have h1 := hy i₀ trivial; have h2 := hx i₀ trivial; have h3 := congrFun hyx i₀
    simp only [Set.mem_Icc] at h1 h2
    simp only [g, vadd_eq_add, Pi.add_apply, Pi.single_eq_same] at h3
    linarith
  have hvolQ : volume Q = ENNReal.ofReal ((2 : ℝ) ^ m) := by
    rw [volume_pi_pi]; simp [Real.volume_Icc, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      show (1 : ℝ) - (-1) = 2 by norm_num]
  have hratio : volume ((g +ᵥ Q) ∆ Q) / volume Q = 2 := by
    rw [hdisj.symmDiff_eq_sup,
      measure_union hdisj (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      measure_vadd, ← two_mul, ENNReal.mul_div_cancel_right
        (hvolQ ▸ ENNReal.ofReal_pos.mpr (by positivity)).ne' (hvolQ ▸ ENNReal.ofReal_ne_top)]
  have hlim : Tendsto (fun _ : ℕ ↦ volume ((g +ᵥ Q) ∆ Q) / volume Q) atTop (𝓝 0) :=
    hF.tendsto_meas_vadd_symmDiff g
  simp only [hratio] at hlim
  exact absurd (tendsto_nhds_unique hlim tendsto_const_nhds) (by norm_num)

/-- Growing integer balls `latticePoints (Metric.ball 0 (n + 2))` form an additive Følner sequence
on `(Fin m → ℤ, Measure.count)`. -/
theorem isAddFoelner_count_latticeBall (m : ℕ) :
    IsAddFoelner (Fin m → ℤ) Measure.count atTop
      (fun n : ℕ ↦ latticePoints (Metric.ball (0 : Fin m → ℝ) (n + 2))) :=
  isAddFoelner_count_latticePoints_of_convex
    (Eventually.of_forall fun n ↦ convex_ball (0 : Fin m → ℝ) (n + 2))
    (Eventually.of_forall fun _ ↦ Metric.isBounded_ball) (Eventually.of_forall fun _ ↦ Subset.rfl)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- Non-Følner counterexample in `Fin m → ℤ` (`0 < m`): constant singleton `{0}`. -/
theorem not_isAddFoelner_count_const_singleton {m : ℕ} (hm : 0 < m) :
    ¬ IsAddFoelner (Fin m → ℤ) Measure.count atTop (fun _ : ℕ ↦ ({0} : Set (Fin m → ℤ))) := by
  intro hF; let g : Fin m → ℤ := Pi.single ⟨0, hm⟩ 1
  have hdisj : Disjoint (g +ᵥ ({0} : Set (Fin m → ℤ))) {0} :=
    Set.disjoint_left.mpr fun x ⟨y, hy, hyx⟩ hx ↦ by
      rw [Set.mem_singleton_iff] at hy hx; subst hy hx
      have := congrFun hyx ⟨0, hm⟩; simp [g] at this
  have hratio : Measure.count ((g +ᵥ ({0} : Set (Fin m → ℤ))) ∆ {0}) /
      Measure.count ({0} : Set (Fin m → ℤ)) = 2 := by
    rw [hdisj.symmDiff_eq_sup, measure_union hdisj .of_discrete, measure_vadd,
      Measure.count_singleton, ← two_mul, mul_one, div_one]
  have hlim := hF.tendsto_meas_vadd_symmDiff g; simp only [hratio] at hlim
  exact absurd (tendsto_nhds_unique hlim tendsto_const_nhds) (by norm_num)

/-- The symmetric tent density `x ↦ max (1 - |x 0|) 0` on `[-1, 1] ⊆ Fin 1 → ℝ` is concave and
nonnegative. -/
theorem concaveOn_tent_unitInterval :
    ConcaveOn ℝ (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1))
      (fun x : Fin 1 → ℝ ↦ max (1 - |x 0|) 0) := by
  refine ⟨convex_pi fun _ _ ↦ convex_Icc (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : ∀ z ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1),
      max (1 - |z 0|) 0 = 1 - |z 0| := fun z hz ↦
    max_eq_left (sub_nonneg.mpr (abs_le.mpr (hz 0 trivial)))
  dsimp only [smul_eq_mul]
  rw [hmem x hx, hmem y hy, hmem _ ((convex_pi fun _ _ ↦ convex_Icc (-1) 1) hx hy ha hb hab)]
  have htri : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

end Witnesses

end PaperLib.MeasureTheory
