module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.ArakInequality.Progressions
public import PaperLib.Probability.Concentration.CovarianceEllipsoid
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.NumberTheory.DiophantineApproximation.EllipsoidCounting
import PaperLib.Probability.Concentration.BohrSublattice
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Terminal Dual-Lattice Ellipsoid Covering for Bohr Sets

Isolates the terminal geometric covering argument of `BohrCovering` unconditionally under
standard Lean axioms: given a robustly full-rank sub-configuration `(B, z)` whose rational
regression vectors all belong to the dual lattice and satisfy the `L²`-covariance ellipsoid bound,
bounds `volume.real A` via Babai's ellipsoid lattice-point bound, fiber projection, and
cross-polytope / half-integer CGAP covering.

## Main definitions

None (all definitions are imported from `Progressions`, `CovarianceEllipsoid`, `BohrSublattice`,
and `EllipsoidCounting`).

## Main results

* `PaperLib.ProbabilityTheory.leb_le_of_dualLattice_covering`:
  Terminal dual-lattice ellipsoid covering bound on `volume.real A`.

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. I*,
  Theory Probab. Appl. 26 (1981), 219–239.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Submodule
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

section EllipsoidAndPolytope

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev qForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) : ℝ :=
  v.ofLp ⬝ᵥ Matrix.mulVec M v.ofLp

private abbrev td (x : ℝ) : ℝ := _root_.ProbabilityTheory.torusDist x

private abbrev roundSpan {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) : Submodule ℤ (Euc d) :=
  Submodule.span ℤ (Set.range fun u : B ↦ WithLp.toLp 2 (fun j ↦ (roundingVec z u.val j : ℝ)))

private abbrev unitBallVol (n : ℕ) : ℝ := volume.real (ConvexBody.euclideanUnitBall n : Set (Euc n))

private abbrev wVec {d : ℕ} (q : ℝ → Fin d → ℚ) (z : Fin d → ℝ) (y : ℝ) : Euc (d + 1) :=
  WithLp.toLp 2 (Fin.cons (y - ∑ j : Fin d, (q y j : ℝ) * z j) (fun j ↦ (q y j : ℝ)))

private abbrev torusSqAvg (A : Set ℝ) (y : ℝ) : ℝ := (volume.real A)⁻¹ * ∫ u in A, td (u * y) ^ 2

private abbrev cgapUncov (Y : Finset ℝ) (r m : ℕ) : Prop :=
  ∀ K : Set ℝ, _root_.ProbabilityTheory.IsCGAP r m K →
    ¬ ((Y : Set ℝ) ⊆ _root_.ProbabilityTheory.closedNhbd K (1 / 2))

private lemma r_nn (r : ℕ) : (0 : ℝ) ≤ r := Nat.cast_nonneg r

private lemma r1_ge1 (r : ℕ) : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [r_nn r]

private lemma ne_top_Icc {S : Set ℝ} (hS : S ⊆ Set.Icc (-1 : ℝ) 1) : volume S ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono hS) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

private lemma vol_union_le {X Y Z : Set ℝ} (hsub : X ⊆ Y ∪ Z) (hY : volume Y ≠ ⊤)
    (hZ : volume Z ≠ ⊤) : volume.real X ≤ volume.real Y + volume.real Z :=
  (measureReal_mono hsub (measure_union_lt_top hY.lt_top hZ.lt_top).ne).trans
    (measureReal_union_le Y Z)

private lemma vol_sdiff_triangle {A B C D : Set ℝ} (hA : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hB : B ⊆ A) (hC : C ⊆ A) :
    volume.real (B \ D) ≤ volume.real (B \ C) + volume.real (C \ D) :=
  vol_union_le
    (fun x hu ↦ by by_cases hc : x ∈ C <;> [exact Or.inr ⟨hc, hu.2⟩; exact Or.inl ⟨hu.1, hc⟩])
    (ne_top_Icc (Set.sdiff_subset.trans hB |>.trans hA))
    (ne_top_Icc (Set.sdiff_subset.trans hC |>.trans hA))

private lemma integrableOn_torusDist_mul_sq (y : ℝ) {S : Set ℝ} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun u ↦ td (u * y) ^ 2) S volume := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.lt_top⟩
  refine (integrable_const (1 / 4 : ℝ)).mono' ((_root_.ProbabilityTheory.continuous_torusDist.comp
    (continuous_id.mul continuous_const)).measurable.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [_root_.ProbabilityTheory.torusDist_le_half (u * y),
    _root_.ProbabilityTheory.torusDist_nonneg (u * y)]

private lemma finsupp_quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (xf : Fin n →₀ ℝ) :
    (xf.sum fun i xi ↦ xf.sum fun j xj ↦ star xi * M i j * xj) =
      (xf : Fin n → ℝ) ⬝ᵥ Matrix.mulVec M xf := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by change xf i * M i j * xf j = xf i * (M i j * xf j); ring

private lemma posDef_dotProduct_mulVec_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ Matrix.mulVec M x := by
  let xf : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hxf_ne : xf ≠ 0 :=
    fun h ↦ hx (by ext i; simpa [xf] using congrArg (fun f : Fin n →₀ ℝ ↦ f i) h)
  have hpos := hM.2 hxf_ne; rwa [finsupp_quad_eq] at hpos

private lemma posDef_diag_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    0 < M i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by have h0 := congrFun h i; simp at h0
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using posDef_dotProduct_mulVec_pos hM hne

private def schurVec {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i ↦ M i.succ 0

private def schurComp {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j ↦ M i.succ j.succ) - (M 0 0)⁻¹ • Matrix.vecMulVec (schurVec M) (schurVec M)

private lemma dotProduct_cons_eq_schur {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsHermitian) (ha : M 0 0 ≠ 0) (t : ℝ) (y : Fin m → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) t y ⬝ᵥ Matrix.mulVec M (Fin.cons (α := fun _ ↦ ℝ) t y) =
      M 0 0 * (t + (M 0 0)⁻¹ * (schurVec M ⬝ᵥ y)) ^ 2 + y ⬝ᵥ Matrix.mulVec (schurComp M) y := by
  have hsym : ∀ i : Fin m, M 0 i.succ = schurVec M i := fun i ↦ by
    simpa [schurVec] using (congrFun (congrFun hM.eq 0) i.succ).symm
  have h1 : Fin.cons (α := fun _ ↦ ℝ) t y ⬝ᵥ Matrix.mulVec M (Fin.cons (α := fun _ ↦ ℝ) t y) =
      M 0 0 * t ^ 2 + 2 * t * (schurVec M ⬝ᵥ y) +
        y ⬝ᵥ Matrix.mulVec (Matrix.of fun i j ↦ M i.succ j.succ) y := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec, hsym]
    have h0t : ∑ i : Fin m, y i * (M i.succ 0 * t + ∑ j : Fin m, M i.succ j.succ * y j) =
        t * (schurVec M ⬝ᵥ y) + y ⬝ᵥ Matrix.mulVec (Matrix.of fun i j ↦ M i.succ j.succ) y := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      rw [dotProduct,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [schurVec]; ring
    rw [h0t]; simp only [dotProduct, Matrix.mulVec]; ring
  have h2 : y ⬝ᵥ Matrix.mulVec ((M 0 0)⁻¹ • Matrix.vecMulVec (schurVec M) (schurVec M)) y =
      (M 0 0)⁻¹ * (schurVec M ⬝ᵥ y) ^ 2 := by
    have hvm : Matrix.mulVec (Matrix.vecMulVec (schurVec M) (schurVec M)) y =
        (schurVec M ⬝ᵥ y) • schurVec M := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hvm, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y (schurVec M), sq]
  rw [h1, schurComp, Matrix.sub_mulVec, dotProduct_sub, h2]; field_simp [ha]; ring

private lemma posDef_schurComp {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.PosDef) : (schurComp M).PosDef := by
  have ha : 0 < M 0 0 := posDef_diag_pos hM 0
  refine ⟨?_, fun xf hxf ↦ ?_⟩
  · ext i j; have h := congrFun (congrFun hM.isHermitian.eq i.succ) j.succ
    simp only [schurComp, schurVec, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial] at h ⊢; rw [h]; ring
  · rw [finsupp_quad_eq]; let t : ℝ := -(M 0 0)⁻¹ * (schurVec M ⬝ᵥ (xf : Fin m → ℝ))
    have hne : Fin.cons (α := fun _ ↦ ℝ) t (xf : Fin m → ℝ) ≠ 0 := fun h ↦
      hxf (Finsupp.ext fun i ↦ show (xf : Fin m → ℝ) i = 0 from congrFun h i.succ)
    have hpos := posDef_dotProduct_mulVec_pos hM hne
    rwa [dotProduct_cons_eq_schur hM.isHermitian ha.ne' t (xf : Fin m → ℝ),
      show t + (M 0 0)⁻¹ * (schurVec M ⬝ᵥ (xf : Fin m → ℝ)) = 0 from by dsimp [t]; ring,
      zero_pow two_ne_zero, mul_zero, zero_add] at hpos

private lemma spectrum_ellipsoid_equiv_and_vol {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) {r : ℝ} (hr : 0 < r) :
    ∃ T : Euc m ≃ₗ[ℝ] Euc m, (∀ v : Euc m, ‖T v‖ ≤ 1 ↔ qForm M v ≤ r ^ 2) ∧
      volume.real {v : Euc m | qForm M v ≤ r ^ 2} = r ^ m * unitBallVol m / Real.sqrt M.det := by
  let hH := hM.isHermitian; let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  have hμ_pos : ∀ i : Fin m, 0 < μ i := hM.eigenvalues_pos
  let D : Euc m ≃ₗ[ℝ] Euc m :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (μ i) / r) * x i)
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (r / Real.sqrt (μ i)) * x i)
      left_inv := fun x ↦ by ext i; field_simp [(Real.sqrt_pos.mpr (hμ_pos i)).ne', hr.ne']
      right_inv := fun x ↦ by ext i; field_simp [(Real.sqrt_pos.mpr (hμ_pos i)).ne', hr.ne']
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
  let T := b.repr.toLinearEquiv.trans (D.trans b.repr.symm.toLinearEquiv)
  have hnorm_sq : ∀ v : Euc m, ‖T v‖ ^ 2 = (1 / r ^ 2) * qForm M v := fun v ↦ by
    have hT_norm : ‖T v‖ ^ 2 = ∑ i : Fin m, (Real.sqrt (μ i) / r * b.repr v i) ^ 2 := by
      rw [show ‖T v‖ = ‖D (b.repr v)‖ from b.repr.symm.norm_map _, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
    have hspectral : Matrix.mulVec M (WithLp.ofLp v) =
        WithLp.ofLp (∑ i : Fin m, (μ i * b.repr v i) • b i) := by
      calc Matrix.mulVec M (WithLp.ofLp v)
          = Matrix.mulVec M (WithLp.ofLp (∑ i : Fin m, b.repr v i • b i)) := by
              congr 1; exact congrArg WithLp.ofLp (b.sum_repr v).symm
        _ = ∑ i : Fin m, b.repr v i • Matrix.mulVec M (WithLp.ofLp (b i)) := by
            simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = WithLp.ofLp (∑ i : Fin m, (μ i * b.repr v i) • b i) := by
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
    have hquad : qForm M v = ∑ i : Fin m, μ i * (b.repr v i) ^ 2 := by
      rw [qForm, hspectral, ← star_trivial (WithLp.ofLp _), dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, b.repr_apply_apply, real_inner_comm (b i) v]; ring
    rw [hT_norm, hquad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, div_pow, Real.sq_sqrt (hμ_pos i).le]; ring
  have hiff : ∀ v : Euc m, ‖T v‖ ≤ 1 ↔ qForm M v ≤ r ^ 2 := fun v ↦ by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg (T v)) zero_le_one two_ne_zero, hnorm_sq v, one_pow,
      one_div, inv_mul_le_iff₀ (sq_pos_of_pos hr), mul_one]
  refine ⟨T, hiff, ?_⟩
  have hdet_T : LinearMap.det T.toLinearMap = Real.sqrt M.det / r ^ m := by
    have h1 : LinearMap.det b.repr.symm.toLinearEquiv.toLinearMap *
        LinearMap.det b.repr.toLinearEquiv.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show b.repr.symm.toLinearEquiv.toLinearMap ∘ₗ
        b.repr.toLinearEquiv.toLinearMap = LinearMap.id from by ext x; simp, LinearMap.det_id]
    let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    have hdet_D : LinearMap.det D.toLinearMap = ∏ i : Fin m, (Real.sqrt (μ i) / r) := by
      rw [← LinearMap.det_toMatrix e D.toLinearMap, show LinearMap.toMatrix e e D.toLinearMap =
        Matrix.diagonal (fun i ↦ Real.sqrt (μ i) / r) from by
          ext i j; simp [LinearMap.toMatrix_apply, D, e, Matrix.diagonal_apply],
            Matrix.det_diagonal]
    have hsq_prod : (∏ i : Fin m, Real.sqrt (μ i)) ^ 2 = ∏ i : Fin m, μ i := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hμ_pos i).le
    rw [show T.toLinearMap = b.repr.symm.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ
        b.repr.toLinearEquiv.toLinearMap from rfl, LinearMap.det_comp, LinearMap.det_comp,
      mul_comm (LinearMap.det D.toLinearMap) _, ← mul_assoc, h1, one_mul, hdet_D,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show M.det = ∏ i : Fin m, μ i from by simpa [μ] using hH.det_eq_prod_eigenvalues,
      ← hsq_prod, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _)]
  have himg : Metric.closedBall (0 : Euc m) 1 =
    T.toLinearMap '' {v : Euc m | qForm M v ≤ r ^ 2} := by
    ext y; refine ⟨fun hy ↦ ⟨T.symm y, (hiff (T.symm y)).mp (by
      rw [Metric.mem_closedBall, dist_zero_right] at hy; rwa [T.apply_symm_apply]),
      T.apply_symm_apply y⟩, fun ⟨v, hv, h⟩ ↦ h ▸ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hiff v).mpr hv⟩
  have hvol_rel : volume.real (Metric.closedBall (0 : Euc m) 1) =
      |LinearMap.det T.toLinearMap| * volume.real {v : Euc m | qForm M v ≤ r ^ 2} := by
    rw [Measure.real, himg, Measure.addHaar_image_linearMap volume T.toLinearMap,
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  rw [unitBallVol, ConvexBody.coe_euclideanUnitBall, hvol_rel, abs_of_pos (hdet_T ▸
    div_pos (Real.sqrt_pos.mpr hM.det_pos) (pow_pos hr m)), hdet_T]
  field_simp [(Real.sqrt_pos.mpr hM.det_pos).ne', hr.ne']

private lemma ellipsoid_isCompact_convex_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (T : Euc m ≃ₗ[ℝ] Euc m) (hT : ∀ v : Euc m, ‖T v‖ ≤ 1 ↔ qForm M v ≤ r ^ 2) :
    let E : Set (Euc m) := {v | qForm M v ≤ r ^ 2}
    IsCompact E ∧ Convex ℝ E ∧ (∀ v ∈ E, -v ∈ E) := by
  intro E; let Tc := T.toContinuousLinearEquiv
  have hE_eq : E = Tc ⁻¹' Metric.closedBall (0 : Euc m) 1 := by
    ext v; simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right]
    exact (hT v).symm
  refine ⟨hE_eq ▸ Tc.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 1),
    hE_eq ▸ (convex_closedBall (0 : Euc m) 1).linear_preimage T.toLinearMap, fun v hv ↦ ?_⟩
  have hv' : qForm M v ≤ r ^ 2 := hv; change qForm M (-v) ≤ r ^ 2
  simpa [qForm, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg] using hv'

private lemma eucSuccSplit_measurePreserving (d : ℕ) :
    MeasurePreserving (fun v : Euc (d + 1) ↦
      (v 0, WithLp.toLp 2 (fun j : Fin d ↦ v j.succ))) volume volume := by
  have heq : (fun v : Euc (d + 1) ↦ (v 0, WithLp.toLp 2 (fun j : Fin d ↦ v j.succ))) =
      (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm := by
    ext v <;> [rfl; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]]
  rw [heq]; exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))))

private lemma ellipsoid_vol_ge_of_diag_and_vec {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hM : M.PosDef) {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    (hdiag : ∀ j : Fin r, M j.succ j.succ ≤ η / 4) {w : Euc (r + 1)} (hw : qForm M w ≤ R ^ 2) :
    (2 / ((r : ℝ) + 1)) ^ (r + 1) * (|w 0| / R * (4 / η) ^ ((r : ℝ) / 2)) ≤
      volume.real {v : Euc (r + 1) | qForm M v ≤ 1} := by
  obtain ⟨T, hT_iff, _⟩ := spectrum_ellipsoid_equiv_and_vol hM one_pos
  let E : Set (Euc (r + 1)) := {v | qForm M v ≤ 1}
  let v₀ : Euc (r + 1) := (1 / R) • w; let s : ℝ := Real.sqrt (4 / η)
  let v : Fin r → Euc (r + 1) := fun j ↦ s • WithLp.toLp 2 (Pi.single j.succ (1 : ℝ))
  have hv₀_norm : ‖T v₀‖ ≤ 1 := by
    rw [hT_iff, one_pow]
    have hq : qForm M v₀ = (1 / R) ^ 2 * qForm M w := by
      simp only [qForm, v₀, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]; ring
    rw [hq]; exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by field_simp [hR.ne'])
  have hv_norm : ∀ j : Fin r, ‖T (v j)‖ ≤ 1 := fun j ↦ by
    rw [hT_iff, one_pow]
    have hej : qForm M (WithLp.toLp 2 (Pi.single j.succ (1 : ℝ))) = M j.succ j.succ := by
      rw [qForm, WithLp.ofLp_toLp, dotProduct,
        Finset.sum_eq_single j.succ (fun _ _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul, Matrix.mulVec,
          dotProduct,
        Finset.sum_eq_single j.succ (fun _ _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Pi.single_eq_same, mul_one]
    have hq : qForm M (v j) = s ^ 2 * M j.succ j.succ := by
      simp only [qForm, v, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hej]; ring
    rw [hq, Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hdiag j) (by positivity)).trans_eq (by field_simp [hη.ne'])
  let A_lin : Euc (r + 1) →ₗ[ℝ] Euc (r + 1) :=
    { toFun := fun x ↦ x 0 • v₀ + ∑ j : Fin r, x j.succ • v j
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add,
          Finset.smul_sum] }
  let c : ℝ := 1 / ((r : ℝ) + 1); have hc_pos : 0 < c := by positivity
  let B_cube : Set (Euc (r + 1)) := {x | ∀ i : Fin (r + 1), x i ∈ Set.Icc (-c) c}
  have himg_sub : A_lin '' B_cube ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    have hT_norm : ‖T (A_lin x)‖ ≤ 1 ↔ qForm M (A_lin x) ≤ 1 := by
      simpa only [one_pow] using hT_iff (A_lin x)
    change qForm M (A_lin x) ≤ 1
    rw [← hT_norm, show T (A_lin x) = x 0 • T v₀ + ∑ j : Fin r, T (x j.succ • v j) from by
      change T (x 0 • v₀ + ∑ j : Fin r, x j.succ • v j) = _; rw [map_add, map_smul, map_sum]]
    calc ‖x 0 • T v₀ + ∑ j : Fin r, T (x j.succ • v j)‖
        ≤ ‖x 0 • T v₀‖ + ∑ j : Fin r, ‖T (x j.succ • v j)‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ = |x 0| * ‖T v₀‖ + ∑ j : Fin r, |x j.succ| * ‖T (v j)‖ := by
          simp only [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ |x 0| * 1 + ∑ j : Fin r, |x j.succ| * 1 := by gcongr; exact hv_norm _
      _ = ∑ i : Fin (r + 1), |x i| := by rw [Fin.sum_univ_succ]; simp
      _ ≤ ∑ _i : Fin (r + 1), c := Finset.sum_le_sum fun i _ ↦ abs_le.mpr (hx i)
      _ = 1 := by
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          simp [c, Finset.sum_const, nsmul_eq_mul]; field_simp [hr1]
  let e_b := (EuclideanSpace.basisFun (Fin (r + 1)) ℝ).toBasis
  let M_A := LinearMap.toMatrix e_b e_b A_lin
  have hMA_apply : ∀ i j : Fin (r + 1), M_A i j = (A_lin (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i :=
    fun i j ↦ by
    simp only [M_A, LinearMap.toMatrix_apply, e_b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    have hsingle : EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hsingle]; change (EuclideanSpace.basisFun (Fin (r + 1)) ℝ).repr
      (A_lin (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i = _; simp
  have hA_zero : A_lin (WithLp.toLp 2 (Pi.single (0 : Fin (r + 1)) (1 : ℝ))) = v₀ := by
    ext i; dsimp [A_lin]; simp [Fin.succ_ne_zero]
  have hA_succ : ∀ k : Fin r,
      A_lin (WithLp.toLp 2 (Pi.single (k.succ : Fin (r + 1)) (1 : ℝ))) = v k := fun k ↦ by
    ext i; dsimp [A_lin]
    simp only [Pi.single_apply, (Fin.succ_ne_zero k).symm, ↓reduceIte, zero_mul, zero_add,
      Fin.succ_inj]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have hMA_tri : M_A.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero _)) (fun k hjk ↦ ?_) j hij'
    rw [hMA_apply, hA_succ k]; simp [v, hjk.ne]
  have hdet_eq : |LinearMap.det A_lin| = |w 0| / R * (4 / η) ^ ((r : ℝ) / 2) := by
    rw [← LinearMap.det_toMatrix e_b A_lin, show LinearMap.toMatrix e_b e_b A_lin = M_A from rfl,
      Matrix.det_of_isLowerTriangular M_A hMA_tri, Fin.prod_univ_succ,
      show M_A 0 0 = (1 / R) * w 0 by rw [hMA_apply, hA_zero]; rfl]
    simp_rw [fun k : Fin r ↦ show M_A k.succ k.succ = s by rw [hMA_apply, hA_succ k]; simp [v],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hR, abs_pow,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((4 / η) ^ (1 / 2 : ℝ)) r, ← Real.rpow_mul (by positivity)]; ring_nf
  have hBcube_vol : volume.real B_cube = (2 / ((r : ℝ) + 1)) ^ (r + 1) := by
    let P_cube : Set (Fin (r + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-c) c
    have hpre : (MeasurableEquiv.toLp 2 (Fin (r + 1) → ℝ)).symm ⁻¹' P_cube = B_cube := by
      ext x; change (∀ i ∈ Set.univ, x i ∈ Set.Icc (-c) c) ↔ _; simp [B_cube]
    have hvol : volume B_cube = volume P_cube := by
      rw [← hpre]
      exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (r +
        1))).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, hvol]
    change (Measure.pi (fun _ : Fin (r + 1) ↦ (volume : Measure ℝ)) P_cube).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ c - -c)]; congr 1; dsimp [c]; ring
  have hE_fin : volume E ≠ ⊤ := by
    obtain ⟨T₁, hT₁, _⟩ := spectrum_ellipsoid_equiv_and_vol hM one_pos
    simpa only [E, one_pow] using (ellipsoid_isCompact_convex_symm T₁ hT₁).1.measure_lt_top.ne
  have hvol_img : volume.real (A_lin '' B_cube) = |LinearMap.det A_lin| * volume.real B_cube := by
    rw [Measure.real, Measure.addHaar_image_linearMap volume A_lin B_cube, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  calc (2 / ((r : ℝ) + 1)) ^ (r + 1) * (|w 0| / R * (4 / η) ^ ((r : ℝ) / 2))
      = |LinearMap.det A_lin| * volume.real B_cube := by rw [hBcube_vol, hdet_eq]; ring
    _ = volume.real (A_lin '' B_cube) := hvol_img.symm
    _ ≤ volume.real E := measureReal_mono himg_sub hE_fin

private lemma nat_add_one_pow_four_le (r : ℕ) : ((r : ℝ) + 1) ^ 4 ≤ 8 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r _ =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      calc (((r + 1 : ℕ) : ℝ) + 1) ^ 4 = ((r : ℝ) + 2) ^ 4 := by push_cast; ring
        _ ≤ ((3 / 2 : ℝ) * ((r : ℝ) + 1)) ^ 4 := by gcongr; linarith
        _ = (81 / 16 : ℝ) * ((r : ℝ) + 1) ^ 4 := by ring
        _ ≤ 8 * 8 ^ (r + 1) := by gcongr; norm_num
        _ = 8 ^ (r + 1 + 1) := by ring

end EllipsoidAndPolytope


private abbrev btcTargetRhs (C_cov : ℝ) (r m : ℕ) (η : ℝ) : ℝ :=
  (10 ^ 8 * C_cov ^ 2) ^ (r + 1) *
    (Real.sqrt η / (m : ℝ) + ((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2))

private lemma le_btcTargetRhs_of_sqrt {C_cov : ℝ} {r m : ℕ} {η μ : ℝ} (_hη : 0 ≤ η)
    (h : μ ≤ (10 ^ 8 * C_cov ^ 2) ^ (r + 1) * (Real.sqrt η / (m : ℝ))) :
    μ ≤ btcTargetRhs C_cov r m η :=
  h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

private lemma le_btcTargetRhs_of_pow {C_cov : ℝ} {r m : ℕ} {η μ : ℝ}
    (h : μ ≤ (10 ^ 8 * C_cov ^ 2) ^ (r + 1) *
      (((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2))) :
    μ ≤ btcTargetRhs C_cov r m η :=
  h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

/-! ### 3. Terminal Covering Argument -/

section TerminalCovering

private lemma card_int_mem_Icc_real_le (a b : ℝ) :
    ({k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}).Finite ∧
      (({k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}).ncard : ℝ) ≤ max (b - a) 0 + 1 := by
  let F : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
  have hsub : {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} ⊆ (F : Set ℤ) := fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2⟩)
  have hnc : (({k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}).ncard : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub F.finite_toSet).trans_eq (Set.ncard_coe_finset F)
  refine ⟨F.finite_toSet.subset hsub, hnc.trans ?_⟩
  by_cases hle : ⌈a⌉ ≤ ⌊b⌋
  · have hcast : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [show (F.card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 by
      dsimp only [F]; rw [Int.card_Icc, hcast]; push_cast; ring]
    linarith [Int.le_ceil a, Int.floor_le b, le_max_left (b - a) 0]
  · dsimp only [F]
    rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero]
    linarith [le_max_right (b - a) 0]

private lemma exists_zBasis_fin {d : ℕ} (L : Submodule ℤ (Euc d)) [DiscreteTopology L]
    [IsZLattice ℝ L] : Nonempty (Basis (Fin d) ℤ L) := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b0 := Module.Free.chooseBasis ℤ L; let b0R := b0.ofZLatticeBasis ℝ L
  let instFin : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    FiniteDimensional.fintypeBasisIndex b0R
  have hcard : @Fintype.card (Module.Free.ChooseBasisIndex ℤ L) instFin = d := by
    simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis b0R).symm
  exact ⟨b0.reindex ((@Fintype.equivFinOfCardEq _ instFin d hcard).symm).symm⟩

private lemma avg_roundingErrVec_sq_le {A B : Set ℝ} (_hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A) (hB_sub : B ⊆ A)
    (hB_vol : (3 / 4 : ℝ) * volume.real A ≤ volume.real B) {η : ℝ} (_hη_pos : 0 < η) {d : ℕ}
    (z : Fin d → ℝ) (hz_avg : ∀ j : Fin d, torusSqAvg A (z j) ≤ η / 8) (j : Fin d) :
    (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η / 4 := by
  have hint_eq : (fun u : ℝ ↦ (roundingErrVec z u j) ^ 2) = fun u ↦ td (u * z j) ^ 2 :=
    funext fun u ↦ by
      rw [roundingErrVec_apply, roundingVec_apply, td, _root_.ProbabilityTheory.torusDist_def,
        sq_abs]
  rw [hint_eq]
  have hint_mono := setIntegral_mono_set (integrableOn_torusDist_mul_sq (z j) (ne_top_Icc hA_sub))
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall fun _ hu ↦ hB_sub hu)
  have hint_A_le : ∫ u in A, td (u * z j) ^ 2 ≤ volume.real A * (η / 8) := by
    have h := mul_le_mul_of_nonneg_left (hz_avg j) hA_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at h
  have _hB_pos : 0 < volume.real B := by linarith
  calc (volume.real B)⁻¹ * ∫ u in B, td (u * z j) ^ 2
      ≤ ((3 / 4 : ℝ) * volume.real A)⁻¹ * (volume.real A * (η / 8)) := by
        gcongr; exact hint_mono.trans hint_A_le
    _ = η / 6 := by field_simp [hA_pos.ne']; ring
    _ ≤ η / 4 := by linarith

private lemma terminal_d_lt_r_cgap_card {d r m : ℕ} (_hd : 1 ≤ d) (hdr : d < r)
    {Y : Finset ℝ} (hY_ncov : cgapUncov Y r m)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hM : M.PosDef) {R : ℝ} (hR : 0 < R)
    (hM00 : 0 < M 0 0) (z : Fin d → ℝ) (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (E_R : Set (Euc (d + 1))) (hER_eq : E_R = {v | qForm M v ≤ R ^ 2})
    (hER_compact : IsCompact E_R) (hER_conv : Convex ℝ E_R) (hER_symm : ∀ v ∈ E_R, -v ∈ E_R)
    (q : ℝ → Fin d → ℚ)
    (hq_dual : ∀ y ∈ Y, WithLp.toLp 2 (fun j ↦ (q y j : ℝ)) ∈ ZLattice.dual Λ)
    (hq_cov : ∀ y ∈ Y, wVec q z y ∈ E_R) (S_proj : Set (Euc d))
    (hS_proj_eq : S_proj = {y : Euc d | qForm (schurComp M) y ≤ R ^ 2} ∩ (ZLattice.dual Λ : Set _))
    (hS_proj_fin : S_proj.Finite) :
    (m : ℝ) < (4 * (R / Real.sqrt (M 0 0)) + 2) * (S_proj.ncard : ℝ) := by
  classical
  obtain ⟨b⟩ := exists_zBasis_fin (ZLattice.dual Λ); let bR := b.ofZLatticeBasis ℝ (ZLattice.dual Λ)
  let bR_tot_fn : Fin (d + 1) → Euc (d + 1) :=
    Fin.cases (WithLp.toLp 2 (Fin.cons (1 / 2 : ℝ) 0))
      (fun j ↦ WithLp.toLp 2 (Fin.cons (0 : ℝ) (WithLp.ofLp (bR j))))
  have hsum_lp : ∀ {m k : ℕ} (f : Fin m → Euc k) (i : Fin k), (∑ j, f j) i = ∑ j, (f j) i :=
    fun f i ↦ by change WithLp.ofLp (∑ j, f j) i = _; rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hb_li : LinearIndependent ℝ bR_tot_fn := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 = 0 := by
      have hc0 := congrArg (fun v : Euc (d + 1) ↦ v 0) hc
      rw [hsum_lp, Fin.sum_univ_succ] at hc0
      simp [bR_tot_fn, PiLp.smul_apply, smul_eq_mul] at hc0; linarith
    have htail : ∑ j : Fin d, c j.succ • bR j = 0 := by
      ext k; have hck := congrArg (fun v : Euc (d + 1) ↦ v k.succ) hc
      rw [hsum_lp, Fin.sum_univ_succ] at hck
      rw [hsum_lp]
      simpa [bR_tot_fn, PiLp.smul_apply, smul_eq_mul] using hck
    exact Fin.cases h0 ((Fintype.linearIndependent_iff.mp bR.linearIndependent) _ htail)
  have hb_span : ⊤ ≤ Submodule.span ℝ (Set.range bR_tot_fn) := by
    intro v _; let v_tail : Euc d := WithLp.toLp 2 (fun j ↦ v j.succ)
    have hv_eq : v =
        (2 * v 0) • bR_tot_fn 0 + ∑ j : Fin d, bR.repr v_tail j • bR_tot_fn j.succ := by
      ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
      · rw [PiLp.add_apply, PiLp.smul_apply, hsum_lp]
        simp only [PiLp.smul_apply, smul_eq_mul, bR_tot_fn, Fin.cases_zero, Fin.cases_succ,
          WithLp.ofLp_toLp, Fin.cons_zero, mul_zero, Finset.sum_const_zero, add_zero]; ring
      · have hrep := congrArg (fun u : Euc d ↦ u k) (bR.sum_repr v_tail)
        rw [hsum_lp] at hrep; rw [PiLp.add_apply, PiLp.smul_apply, hsum_lp]
        simp only [PiLp.smul_apply, smul_eq_mul, bR_tot_fn, Fin.cases_zero, Fin.cases_succ,
          WithLp.ofLp_toLp, Fin.cons_succ, Pi.zero_apply, mul_zero, zero_add]
        exact hrep.symm.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hv_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
  let bR_tot : Basis (Fin (d + 1)) ℝ (Euc (d + 1)) := Basis.mk hb_li hb_span
  let L_tot : Submodule ℤ (Euc (d + 1)) := Submodule.span ℤ (Set.range bR_tot)
  have hLtot_disc : DiscreteTopology L_tot := inferInstance
  have hLtot_lat : IsZLattice ℝ L_tot := ⟨ZSpan.span_top bR_tot⟩
  have hLtot_mem_of : ∀ (k : ℤ) (qE : Euc d), qE ∈ ZLattice.dual Λ →
      WithLp.toLp 2 (Fin.cons ((k : ℝ) / 2) (WithLp.ofLp qE)) ∈ L_tot := by
    intro k qE hqE; let ν : Fin d → ℤ := fun j ↦ b.repr ⟨qE, hqE⟩ j
    have hq_sum : qE = ∑ j : Fin d, (ν j : ℝ) • bR j := by
      have h2 := congrArg (fun x : ZLattice.dual Λ ↦ (x : Euc d)) (b.sum_repr ⟨qE, hqE⟩)
      change ((ZLattice.dual Λ).subtype (∑ j : Fin d, ν j • b j)) = qE at h2
      rw [map_sum] at h2; rw [← h2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul (ZLattice.dual Λ).subtype, ← Int.cast_smul_eq_zsmul ℝ]
      exact congrArg ((ν j : ℝ) • ·) (b.ofZLatticeBasis_apply ℝ (ZLattice.dual Λ) j).symm
    have hvec_eq : WithLp.toLp 2 (Fin.cons ((k : ℝ) / 2) (WithLp.ofLp qE)) =
        k • bR_tot 0 + ∑ j : Fin d, ν j • bR_tot j.succ := by
      ext i; refine Fin.cases ?_ (fun m ↦ ?_) i
      · rw [PiLp.add_apply, hsum_lp, ← Int.cast_smul_eq_zsmul ℝ]
        simp [bR_tot, Basis.coe_mk, bR_tot_fn, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
      · have hm := congrArg (fun u : Euc d ↦ u m) hq_sum
        rw [hsum_lp] at hm; rw [PiLp.add_apply, hsum_lp, ← Int.cast_smul_eq_zsmul ℝ]
        simp only [bR_tot, Basis.coe_mk, bR_tot_fn, Fin.cases_zero, Fin.cases_succ, PiLp.smul_apply,
          smul_eq_mul, Fin.cons_succ, Pi.zero_apply, mul_zero, zero_add, ← Int.cast_smul_eq_zsmul ℝ]
        exact hm.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hvec_eq]; exact L_tot.add_mem (L_tot.smul_mem k (Submodule.subset_span ⟨0, rfl⟩))
      (L_tot.sum_mem fun j _ ↦ L_tot.smul_mem (ν j) (Submodule.subset_span ⟨j.succ, rfl⟩))
  have hLtot_mem_to : ∀ p ∈ L_tot, (∃ k : ℤ, p 0 = (k : ℝ) / 2) ∧
      WithLp.toLp 2 (fun j : Fin d ↦ p j.succ) ∈ ZLattice.dual Λ := by
    intro p hp; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hp
    refine ⟨⟨c 0, ?_⟩, ?_⟩
    · rw [← hc, hsum_lp, Fin.sum_univ_succ]
      simp [← Int.cast_smul_eq_zsmul ℝ, bR_tot, Basis.coe_mk, bR_tot_fn, div_eq_mul_inv]
    · have hptail : WithLp.toLp 2 (fun j : Fin d ↦ p j.succ) =
          ((∑ j : Fin d, c j.succ • b j : ZLattice.dual Λ) : Euc d) := by
        ext m; rw [← hc, hsum_lp, Fin.sum_univ_succ]
        change (c 0 • bR_tot 0) m.succ + ∑ j : Fin d, (c j.succ • bR_tot j.succ) m.succ =
          ((ZLattice.dual Λ).subtype (∑ j : Fin d, c j.succ • b j)) m
        rw [map_sum, hsum_lp]; simp only [← Int.cast_smul_eq_zsmul ℝ, bR_tot, Basis.coe_mk,
          bR_tot_fn, Fin.cases_zero, Fin.cases_succ, PiLp.smul_apply, smul_eq_mul, Fin.cons_succ,
          map_zsmul]
        rw [show (c 0 : ℝ) * (0 : Fin d → ℝ) m = 0 by simp, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change (c j.succ : ℝ) * bR j m = (c j.succ : ℝ) * ((b j : ZLattice.dual Λ) : Euc d) m
          rw [b.ofZLatticeBasis_apply ℝ (ZLattice.dual Λ) j]
      rw [hptail]; exact (∑ j : Fin d, c j.succ • b j).property
  let I_0 : Set (Euc (d + 1)) := {v | |v 0| ≤ 1 / 4 ∧ ∀ j : Fin d, v j.succ = 0}
  have hI0_closed : IsClosed I_0 :=
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const).inter
      ((by ext v; simp : {v : Euc (d + 1) | ∀ j : Fin d, v j.succ = 0} =
        ⋂ j : Fin d, {v : Euc (d + 1) | v j.succ = 0}) ▸
        isClosed_iInter fun j : Fin d ↦
          isClosed_eq (EuclideanSpace.proj j.succ).continuous continuous_const)
  have hI0_compact : IsCompact I_0 :=
    (isCompact_closedBall (0 : Euc (d + 1)) 1).of_isClosed_subset hI0_closed fun v ⟨hv0, hvj⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun j _ ↦ by simp [hvj j], add_zero, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _)]; linarith
  have hI0_conv : Convex ℝ I_0 := fun x ⟨hx0, hxj⟩ y ⟨hy0, hyj⟩ a b ha hb hab ↦ ⟨by
    calc |(a • x + b • y) 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 4) + b * (1 / 4) := by gcongr
      _ = 1 / 4 := by rw [← add_mul, hab, one_mul], fun j ↦ by simp [hxj j, hyj j]⟩
  let V : Set (Euc (d + 1)) := E_R + I_0
  have hV_closed : IsClosed V := (hER_compact.add hI0_compact).isClosed
  have hV_conv : Convex ℝ V := hER_conv.add hI0_conv
  have hV_symm : ∀ x ∈ V, -x ∈ V := fun _ ⟨u, hu, w, hw, h⟩ ↦
    h ▸ ⟨-u, hER_symm u hu, -w, ⟨by simpa using hw.1, fun j ↦ by simp [hw.2 j]⟩, (neg_add u w).symm⟩
  have hV_0 : (0 : Euc (d + 1)) ∈ V :=
    ⟨0, hER_eq ▸ by simp [qForm, sq_nonneg R], 0, ⟨by simp, fun _ ↦ rfl⟩, add_zero 0⟩
  let ℓ_fiber : ℝ := R / Real.sqrt (M 0 0)
  let fibSet : Euc d → Set ℤ :=
    fun qE ↦ {k : ℤ | WithLp.toLp 2 (Fin.cons ((k : ℝ) / 2) (WithLp.ofLp qE)) ∈ V}
  have hfib_bound : ∀ qE : Euc d, (fibSet qE).Finite ∧ ((fibSet qE).ncard : ℝ) ≤ 4 * ℓ_fiber + 2 :=
    fun qE ↦ by
      let shift : ℝ := (M 0 0)⁻¹ * (schurVec M ⬝ᵥ WithLp.ofLp qE)
      let a := 2 * (-shift - ℓ_fiber - 1 / 4); let b_end := 2 * (-shift + ℓ_fiber + 1 / 4)
      have hsub : fibSet qE ⊆ {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b_end} := by
        rintro k ⟨u, huE, d₀, hd₀, hud⟩
        have hu_cons : WithLp.ofLp u = Fin.cons (u 0) (WithLp.ofLp qE) := by
          ext i; refine Fin.cases rfl (fun j ↦ ?_) i
          simpa [hd₀.2 j] using congrArg (fun v : Euc (d + 1) ↦ v j.succ) hud
        have hu_quad : qForm M u ≤ R ^ 2 := by rwa [hER_eq] at huE
        rw [qForm, hu_cons, dotProduct_cons_eq_schur hM.isHermitian hM00.ne'] at hu_quad
        have hschur_nn : 0 ≤ qForm (schurComp M) qE := by
          by_cases hq0 : WithLp.ofLp qE = 0
          · simp [qForm, hq0]
          · exact (posDef_dotProduct_mulVec_pos (posDef_schurComp hM) hq0).le
        have hsq_le : M 0 0 * (u 0 + shift) ^ 2 ≤ R ^ 2 := by
          dsimp only [shift, qForm] at *; linarith
        have habs_u : |u 0 + shift| ≤ ℓ_fiber := (sq_le_sq.mp (by
          simpa [sq_abs] using show (u 0 + shift) ^ 2 ≤ ℓ_fiber ^ 2 by
            dsimp only [ℓ_fiber]; rw [div_pow, Real.sq_sqrt hM00.le]
            exact (le_div_iff₀' hM00).mpr hsq_le)).trans (abs_of_nonneg (by positivity)).le
        have hk0 : (k : ℝ) / 2 = u 0 + d₀ 0 := (congrArg (fun v : Euc (d + 1) ↦ v 0) hud).symm
        have habs_k : |(k : ℝ) / 2 + shift| ≤ ℓ_fiber + 1 / 4 :=
          (show |(k : ℝ) / 2 + shift| = |(u 0 + shift) + d₀ 0| by rw [hk0]; ring_nf).symm ▸
            (abs_add_le _ _).trans (add_le_add habs_u hd₀.1)
        have h1 := abs_le.mp habs_k; dsimp only [a, b_end]; exact ⟨by linarith, by linarith⟩
      obtain ⟨hfin_int, hcard_int⟩ := card_int_mem_Icc_real_le a b_end
      refine ⟨hfin_int.subset hsub, ?_⟩
      have hle1 : ((fibSet qE).ncard : ℝ) ≤ ({k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b_end}).ncard := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin_int
      rw [show b_end - a = 4 * ℓ_fiber + 1 by dsimp only [a, b_end]; ring,
        max_eq_left (by positivity : (0 : ℝ) ≤ 4 * ℓ_fiber + 1)] at hcard_int; linarith
  let F_proj := hS_proj_fin.toFinset
  let U_fin : Finset (Euc (d + 1)) := F_proj.biUnion fun qE ↦ (hfib_bound qE).1.toFinset.image
    fun k : ℤ ↦ WithLp.toLp 2 (Fin.cons ((k : ℝ) / 2) (WithLp.ofLp qE))
  have hVL_sub : V ∩ (L_tot : Set (Euc (d + 1))) ⊆ (U_fin : Set _) := by
    intro p ⟨hpV, hpL⟩; obtain ⟨⟨k, hk⟩, hptail⟩ := hLtot_mem_to p hpL
    let qE : Euc d := WithLp.toLp 2 (fun j : Fin d ↦ p j.succ)
    have hp_eq : p = WithLp.toLp 2 (Fin.cons ((k : ℝ) / 2) (WithLp.ofLp qE)) := by
      ext i; exact Fin.cases hk (fun _ ↦ rfl) i
    have hq_mem_proj : qE ∈ S_proj := by
      rw [hS_proj_eq]; refine ⟨?_, hptail⟩; rcases hpV with ⟨u, huE, d₀, hd₀, hud⟩
      have hu_cons : WithLp.ofLp u = Fin.cons (u 0) (WithLp.ofLp qE) := by
        ext i; refine Fin.cases rfl (fun j ↦ ?_) i
        simpa [qE, hd₀.2 j] using congrArg (fun v : Euc (d + 1) ↦ v j.succ) hud
      have hu_quad : qForm M u ≤ R ^ 2 := by rwa [hER_eq] at huE
      rw [qForm, hu_cons, dotProduct_cons_eq_schur hM.isHermitian hM00.ne'] at hu_quad
      change qForm (schurComp M) qE ≤ R ^ 2
      linarith [mul_nonneg hM00.le (sq_nonneg (u 0 + (M 0 0)⁻¹ * (schurVec M ⬝ᵥ WithLp.ofLp qE)))]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨qE, hS_proj_fin.mem_toFinset.mpr hq_mem_proj, Finset.mem_image.mpr ⟨k,
      (hfib_bound qE).1.mem_toFinset.mpr (by
        change WithLp.toLp 2 (Fin.cons ((k : ℝ) / 2) (WithLp.ofLp qE)) ∈ V
        rw [← hp_eq]; exact hpV), hp_eq.symm⟩⟩
  have hVL_fin := U_fin.finite_toSet.subset hVL_sub
  have hVL_card_le : ((V ∩ (L_tot : Set (Euc (d + 1)))).ncard : ℝ) ≤
      (4 * ℓ_fiber + 2) * (S_proj.ncard : ℝ) := by
    have h1 : ((V ∩ (L_tot : Set (Euc (d + 1)))).ncard : ℝ) ≤ (U_fin.card : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hVL_sub U_fin.finite_toSet).trans_eq
        (Set.ncard_coe_finset U_fin)
    have h2 : (U_fin.card : ℝ) ≤ ∑ qE ∈ F_proj, ((hfib_bound qE).1.toFinset.card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    have h3 : ∑ qE ∈ F_proj, ((hfib_bound qE).1.toFinset.card : ℝ) ≤
        ∑ _qE ∈ F_proj, (4 * ℓ_fiber + 2) := Finset.sum_le_sum fun qE _ ↦
      (Set.ncard_eq_toFinset_card (fibSet qE) (hfib_bound qE).1) ▸ (hfib_bound qE).2
    have h4 : ∑ _qE ∈ F_proj, (4 * ℓ_fiber + 2) = (4 * ℓ_fiber + 2) * (S_proj.ncard : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS_proj_fin, mul_comm]
    exact h1.trans (h2.trans (h3.trans_eq h4))
  by_contra! hm_ge
  have hVL_le_m : (V ∩ (L_tot : Set (Euc (d + 1)))).ncard ≤ m := by
    exact_mod_cast hVL_card_le.trans hm_ge
  let z_tot : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) z
  refine hY_ncov {x : ℝ | ∃ p ∈ V ∩ (L_tot : Set _), x = ∑ j : Fin (d + 1), p j * z_tot j}
    (isCGAP_of_dualLattice_convex (by omega : 1 ≤ d + 1) (by omega : d + 1 ≤ r)
      L_tot hV_closed hV_conv hV_symm hV_0 hVL_fin hVL_le_m z_tot) fun y hy ↦ ?_
  rw [_root_.ProbabilityTheory.mem_closedNhbd_iff]
  let α₀ : ℝ := y - ∑ j : Fin d, (q y j : ℝ) * z j; let k₀ : ℤ := round (2 * α₀)
  let qE : Euc d := WithLp.toLp 2 (fun j : Fin d ↦ (q y j : ℝ))
  let p_y : Euc (d + 1) := WithLp.toLp 2 (Fin.cons ((k₀ : ℝ) / 2) (WithLp.ofLp qE))
  have hp_mem_V : p_y ∈ V := by
    let d_y : Euc (d + 1) := WithLp.toLp 2 (Fin.cons ((k₀ : ℝ) / 2 - α₀) 0)
    have hp_eq : p_y = wVec q z y + d_y := by
      ext i; refine Fin.cases (by simp [p_y, wVec, d_y, α₀]) (fun j ↦ by simp [p_y, wVec, d_y,
        qE]) i
    rw [hp_eq]; refine ⟨wVec q z y, hq_cov y hy, d_y, ⟨?_, fun j ↦ by simp [d_y]⟩, rfl⟩
    change |(k₀ : ℝ) / 2 - α₀| ≤ 1 / 4
    rw [show (k₀ : ℝ) / 2 - α₀ = -(2 * α₀ - k₀) / 2 by ring, abs_div, abs_neg, abs_two]
    linarith [abs_sub_round (2 * α₀)]
  refine ⟨∑ j : Fin (d + 1), p_y j * z_tot j,
    ⟨p_y, ⟨hp_mem_V, hLtot_mem_of k₀ qE (hq_dual y hy)⟩, rfl⟩, ?_⟩
  rw [Fin.sum_univ_succ]
  have hy_eq : |y - (p_y 0 * z_tot 0 + ∑ j : Fin d, p_y j.succ * z_tot j.succ)| =
      |2 * α₀ - (k₀ : ℝ)| / 2 := by
    change |y - ((k₀ : ℝ) / 2 * 1 + ∑ j : Fin d, (q y j : ℝ) * z j)| = _
    rw [show y - ((k₀ : ℝ) / 2 * 1 + ∑ j : Fin d, (q y j : ℝ) * z j) = (2 * α₀ - k₀) / 2 by
      dsimp only [α₀]; ring, abs_div, abs_two]
  rw [hy_eq]; linarith [abs_sub_round (2 * α₀)]

private lemma terminal_big_alpha_bound {C_cov : ℝ} (hC_cov : 1 ≤ C_cov) {d m : ℕ}
    {η μ D R : ℝ} (hη_pos : 0 < η) (hA_pos : 0 < μ) (hD_ge1 : 1 ≤ D) (hR_pos : 0 < R)
    (hR_le : R ≤ 2 * ((d : ℝ) + 1) * Real.sqrt η)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hM_posDef : M.PosDef)
    (hdiag : ∀ j : Fin d, M j.succ j.succ ≤ η / 4) {w₀ : Euc (d + 1)} (hw₀ : qForm M w₀ ≤ R ^ 2)
    (hα₀ : 1 / 4 ≤ |w₀ 0|)
    (hω_clean : unitBallVol (d + 1) / Real.sqrt M.det ≤ 2 * C_cov ^ (d + 1) *
      (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((d : ℝ) + 1) ^ (d + 1) / (D * μ)) :
    μ ≤ btcTargetRhs C_cov d m η := by
  set C₀ : ℝ := 10 ^ 8 * C_cov ^ 2
  have hvol_ge := ellipsoid_vol_ge_of_diag_and_vec hM_posDef hR_pos hη_pos hdiag hw₀
  obtain ⟨_, _, hE_vol⟩ := spectrum_ellipsoid_equiv_and_vol hM_posDef one_pos
  rw [show volume.real {v : Euc (d + 1) | qForm M v ≤ 1} = unitBallVol (d + 1) / Real.sqrt M.det
      from by simpa only [one_pow, one_mul, unitBallVol] using hE_vol] at hvol_ge
  have hpow_eta : η ^ (-(d : ℝ) / 2) ≤ (4 / η) ^ ((d : ℝ) / 2) := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [neg_div, Real.rpow_neg hη_pos.le, div_eq_mul_inv (4 : ℝ) η,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hη_pos.le]
    exact le_mul_of_one_le_left (by positivity) h4
  have hLHS_ge : (1 : ℝ) / (8 * ((d : ℝ) + 1) ^ (d + 2) * η ^ (((d : ℝ) + 1) / 2)) ≤
      unitBallVol (d + 1) / Real.sqrt M.det := by
    have hcube_ge : (1 / ((d : ℝ) + 1)) ^ (d + 1) ≤ (2 / ((d : ℝ) + 1)) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) _
    have h1 : 1 / ((d : ℝ) + 1) ^ (d + 1) *
          ((1 / 4) / (2 * ((d : ℝ) + 1) * Real.sqrt η) * η ^ (-(d : ℝ) / 2)) ≤
        (2 / ((d : ℝ) + 1)) ^ (d + 1) * (|w₀ 0| / R * (4 / η) ^ ((d : ℝ) / 2)) := by
      rw [← one_div_pow]; gcongr
    have hη_exp : Real.sqrt η * η ^ ((d : ℝ) / 2) = η ^ (((d : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη_pos]; congr 1; ring
    have h2 : (1 : ℝ) / (8 * ((d : ℝ) + 1) ^ (d + 2) * η ^ (((d : ℝ) + 1) / 2)) =
        1 / ((d : ℝ) + 1) ^ (d + 1) *
          ((1 / 4) / (2 * ((d : ℝ) + 1) * Real.sqrt η) * η ^ (-(d : ℝ) / 2)) := by
      rw [neg_div, Real.rpow_neg hη_pos.le, ← hη_exp, pow_succ]
      field_simp [(Real.sqrt_pos.mpr hη_pos).ne']; ring
    exact h2.symm ▸ h1.trans hvol_ge
  have h1000_le : (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (1000 : ℝ) ^ (d + 1) := by
    rw [← Real.rpow_natCast (1000 : ℝ) (d + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hD1 : (D * μ)⁻¹ ≤ μ⁻¹ := inv_anti₀ hA_pos (le_mul_of_one_le_left hA_pos.le hD_ge1)
  have hmul : (1 : ℝ) / (8 * ((d : ℝ) + 1) ^ (d + 2) * η ^ (((d : ℝ) + 1) / 2)) ≤
      2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 1) / μ := by
    have h1 := hLHS_ge.trans hω_clean
    have hnum : 2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((d : ℝ) + 1) ^ (d + 1) ≤
        2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 1) := by gcongr
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1 ⊢
    exact h1.trans (mul_le_mul hnum hD1 (by positivity) (by positivity))
  rw [div_le_div_iff₀ (by positivity) hA_pos] at hmul
  have hpow_eq : ((d : ℝ) + 1) ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 2) =
      ((d : ℝ) + 1) ^ 3 * ((d : ℝ) + 1) ^ (2 * d) := by
    rw [← pow_add, ← pow_add, show d + 1 + (d + 2) = 3 + 2 * d by omega]
  have hμ_le1 : μ ≤ 16 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) ^ 3 *
      (((d : ℝ) + 1) ^ (2 * d) * η ^ (((d : ℝ) + 1) / 2)) :=
    calc μ = 1 * μ := (one_mul μ).symm
      _ ≤ _ := hmul
      _ = 16 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) *
            (((d : ℝ) + 1) ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 2)) * η ^ (((d : ℝ) + 1) / 2) := by ring
      _ = _ := by rw [hpow_eq]; ring
  have hpow4 : ((d : ℝ) + 1) ^ 3 ≤ 8 ^ (d + 1) :=
    (pow_le_pow_right₀ (r1_ge1 d) (by omega : 3 ≤ 4)).trans (nat_add_one_pow_four_le d)
  have h16 : (16 : ℝ) ≤ 16 ^ (d + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hC₀_bound : 16 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (d + 1) ≤ C₀ ^ (d + 1) :=
    calc 16 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (d + 1)
        ≤ 16 ^ (d + 1) * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (d + 1) := by gcongr
      _ = (128000 * C_cov) ^ (d + 1) := by rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ C₀ ^ (d + 1) := by gcongr; nlinarith [hC_cov]
  have hμ_le2 : μ ≤ C₀ ^ (d + 1) * (((d : ℝ) + 1) ^ (2 * d) * η ^ (((d : ℝ) + 1) / 2)) :=
    hμ_le1.trans (by
      calc 16 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) ^ 3 *
            (((d : ℝ) + 1) ^ (2 * d) * η ^ (((d : ℝ) + 1) / 2))
          ≤ 16 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (d + 1) *
              (((d : ℝ) + 1) ^ (2 * d) * η ^ (((d : ℝ) + 1) / 2)) := by gcongr
        _ ≤ C₀ ^ (d + 1) * (((d : ℝ) + 1) ^ (2 * d) * η ^ (((d : ℝ) + 1) / 2)) := by gcongr)
  exact le_btcTargetRhs_of_pow hμ_le2

private lemma terminal_ellipsoid_proj_card {d r m : ℕ} (hd_pos : 1 ≤ d) (hdr : d ≤ r)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hB_meas : MeasurableSet B) (hB_sub : B ⊆ A)
    (hB_pos : 0 < volume.real B) {Y : Finset ℝ} (hY_ncov : cgapUncov Y r m) (z : Fin d → ℝ)
    {η R : ℝ} (hR_pos : 0 < R) (hR_le_one : R ≤ 1) (hR_sq : R ^ 2 = 3 * ((d : ℝ) + 1) * η)
    (hη₁ : ∀ j : Fin d, (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η / 4)
    (hM_posDef : (covMatrix B z).PosDef)
    (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ_eq : Λ = roundSpan B z) (hD_pos : 0 < ZLattice.covolume Λ volume) (q : ℝ → Fin d → ℚ)
    (hq_dual : ∀ y ∈ Y, WithLp.toLp 2 (fun j ↦ (q y j : ℝ)) ∈ ZLattice.dual Λ)
    (hq_cov : ∀ y ∈ Y, qForm (covMatrix B z) (wVec q z y) ≤ R ^ 2)
    (h_small_if_eq : d = r → ∀ y ∈ Y, |y - ∑ j : Fin d, (q y j : ℝ) * z j| < 1 / 4) :
    (m : ℝ) < 3 * (1 + Real.sqrt d / 2) ^ d * ((d : ℝ) + 1) * R ^ d *
      ZLattice.covolume Λ volume * (unitBallVol (d + 1) / Real.sqrt (covMatrix B z).det) := by
  obtain ⟨T_E, hT_E_iff, hE_vol⟩ := spectrum_ellipsoid_equiv_and_vol hM_posDef hR_pos
  let Φ_split : Euc (d + 1) ≃L[ℝ] (ℝ × Euc d) :=
    { toFun := fun v ↦ (v 0, WithLp.toLp 2 (fun j : Fin d ↦ v j.succ))
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2))
      left_inv := fun v ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦ ((continuous_apply j).comp
          (EuclideanSpace.equiv (Fin d) ℝ).continuous).comp continuous_snd) i) }
  let E_R : Set (Euc (d + 1)) := {v | qForm (covMatrix B z) v ≤ R ^ 2}
  obtain ⟨hER_compact, hER_conv, hER_symm⟩ := ellipsoid_isCompact_convex_symm T_E hT_E_iff
  let K_ell : Set (ℝ × Euc d) := Φ_split '' E_R
  have hK_compact := hER_compact.image Φ_split.continuous
  have hK_conv := hER_conv.linear_image Φ_split.toLinearMap
  have hK_symm : ∀ p ∈ K_ell, -p ∈ K_ell :=
    fun _ ⟨v, hv, h⟩ ↦ h ▸ ⟨-v, hER_symm v hv, map_neg Φ_split v⟩
  have hK_mem : ∀ p : ℝ × Euc d, p ∈ K_ell ↔
      Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2) ⬝ᵥ Matrix.mulVec (covMatrix B z)
        (Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2)) ≤ R ^ 2 := fun p ↦
    ⟨by rintro ⟨v, hv, rfl⟩; rw [show Fin.cons (α := fun _ ↦ ℝ) (Φ_split v).1
        (WithLp.ofLp (Φ_split v).2) = WithLp.ofLp v from by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i]; exact hv,
     fun hle ↦ ⟨WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2)),
       hle, Prod.ext rfl (by ext j; rfl)⟩⟩
  have hK_vol : volume.real K_ell =
      R ^ (d + 1) * (unitBallVol (d + 1) / Real.sqrt (covMatrix B z).det) := by
    have hmeas : MeasurableSet (Φ_split '' E_R) :=
      Φ_split.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
        hER_compact.isClosed.measurableSet
    have h1 : volume (Φ_split '' E_R) = volume E_R := by
      rw [← (eucSuccSplit_measurePreserving d).measure_preimage hmeas.nullMeasurableSet]
      exact congrArg volume (Set.preimage_image_eq E_R Φ_split.injective)
    dsimp only [K_ell]; rw [Measure.real, h1, ← Measure.real, hE_vol]; ring
  have hM00 : 0 < covMatrix B z 0 0 := posDef_diag_pos hM_posDef 0
  have hM00_le : covMatrix B z 0 0 ≤ 1 := by
    simp only [covMatrix_apply, Fin.cons_zero]
    have hB_fin := ne_top_Icc (hB_sub.trans hA_sub)
    have hint_u2 : IntegrableOn (fun u : ℝ ↦ u * u) B volume := by
      have : IsFiniteMeasure (volume.restrict B) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_id.mul continuous_id).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hB_meas] with u hu
      have := abs_le.mpr (hA_sub (hB_sub hu)); rw [Real.norm_eq_abs,
        abs_mul]; nlinarith [abs_nonneg u]
    have hint_le : ∫ u in B, u * u ≤ ∫ _ in B, (1 : ℝ) :=
      setIntegral_mono_on hint_u2 (integrableOn_const hB_fin) hB_meas fun u hu ↦ by
        have := abs_le.mpr (hA_sub (hB_sub hu)); nlinarith [abs_nonneg u, sq_abs u]
    rw [setIntegral_const, smul_eq_mul, mul_one] at hint_le
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hB_pos.le)).trans_eq
      (inv_mul_cancel₀ hB_pos.ne')
  let ℓ_fiber : ℝ := R / Real.sqrt (covMatrix B z 0 0)
  have hℓ_ge_R : R ≤ ℓ_fiber := (le_div_iff₀ (Real.sqrt_pos.mpr hM00)).mpr
    (mul_le_of_le_one_right hR_pos.le (Real.sqrt_le_one.mpr hM00_le))
  have hℓ_pos : 0 < ℓ_fiber := lt_of_lt_of_le hR_pos hℓ_ge_R
  have hℓ_mem : (ℓ_fiber, (0 : Euc d)) ∈ K_ell := by
    rw [hK_mem, show Fin.cons (α := fun _ ↦ ℝ) ℓ_fiber (WithLp.ofLp (0 : Euc d)) =
        Fin.cons (α := fun _ ↦ ℝ) ℓ_fiber 0 from rfl,
      dotProduct_cons_eq_schur hM_posDef.isHermitian hM00.ne']
    simp [ℓ_fiber, div_pow, Real.sq_sqrt hM00.le, mul_div_cancel₀ _ hM00.ne']
  have hcone := PaperLib.ZLattice.volume_convex_symm_ge_fiber_proj
    hK_compact hK_conv hK_symm hℓ_pos.le hℓ_mem
  let E_proj : Set (Euc d) := Prod.snd '' K_ell
  have hEproj_eq : E_proj = {y : Euc d | qForm (schurComp (covMatrix B z)) y ≤ R ^ 2} := by
    ext y; constructor
    · rintro ⟨⟨t, y'⟩, hmem, rfl⟩
      rw [hK_mem, dotProduct_cons_eq_schur hM_posDef.isHermitian hM00.ne'] at hmem
      change qForm (schurComp (covMatrix B z)) y' ≤ R ^ 2
      linarith [mul_nonneg hM00.le
        (sq_nonneg (t + (covMatrix B z 0 0)⁻¹ * (schurVec (covMatrix B z) ⬝ᵥ WithLp.ofLp y')))]
    · intro hy
      refine ⟨(-(covMatrix B z 0 0)⁻¹ * (schurVec (covMatrix B z) ⬝ᵥ WithLp.ofLp y), y), ?_, rfl⟩
      rw [hK_mem, dotProduct_cons_eq_schur hM_posDef.isHermitian hM00.ne']
      have hy' : qForm (schurComp (covMatrix B z)) y ≤ R ^ 2 := hy
      simpa [qForm, add_neg_cancel, mul_assoc] using hy'
  obtain ⟨T_P, hT_P_iff, _⟩ := spectrum_ellipsoid_equiv_and_vol (posDef_schurComp hM_posDef) hR_pos
  let e_vec : Fin d → Euc d := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he_li : LinearIndependent ℝ e_vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h := congrArg (fun v : Euc d ↦ v j) hc; change WithLp.ofLp (∑ i, c i • e_vec i) j = 0 at h
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j (fun m _ hm ↦ by simp [e_vec, hm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at h; simpa [e_vec] using h
  have he_dual : ∀ j : Fin d, e_vec j ∈ ZLattice.dual Λ := fun j ↦ by
    rw [ZLattice.mem_dual]; intro u hu; rw [hΛ_eq] at hu
    obtain ⟨n, hn⟩ := (Matrix.mem_euclideanColLattice_iff _ _).mp
      (span_roundingVec_le_euclideanColLattice_one B z hu)
    refine ⟨n j, ?_⟩
    have hcoord : u j = (n j : ℝ) := by
      have := congrArg (fun v : Euc d ↦ v j) hn; simpa using this.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_eq_single j
      (fun m _ hm ↦ by simp [e_vec, hm]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [e_vec, hcoord]
  have he_proj : ∀ j : Fin d, ‖T_P (e_vec j)‖ ≤ 1 := fun j ↦ by
    rw [hT_P_iff]; change e_vec j ∈ {y : Euc d | qForm (schurComp (covMatrix B z)) y ≤ R ^ 2}
    rw [← hEproj_eq]; refine ⟨(0, e_vec j), (hK_mem _).mpr ?_, rfl⟩
    have hq : Fin.cons (α := fun _ ↦ ℝ) 0 (WithLp.ofLp (e_vec j)) ⬝ᵥ
        Matrix.mulVec (covMatrix B z) (Fin.cons (α := fun _ ↦ ℝ) 0 (WithLp.ofLp (e_vec j))) =
        covMatrix B z j.succ j.succ := by
      rw [dotProduct, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, zero_mul,
        zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_zero, e_vec, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
        Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    rw [hq, show covMatrix B z j.succ j.succ =
      (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2
      by simp [covMatrix_apply, sq]]
    exact (hη₁ j).trans (by rw [hR_sq]; nlinarith [r1_ge1 d])
  obtain ⟨hPL_fin, hPL_card⟩ := PaperLib.ZLattice.card_ellipsoid_inter_le_babai hd_pos T_P
    (ZLattice.dual Λ) he_li he_dual he_proj
  have hE_ball : {x : Euc d | ‖T_P x‖ ≤ 1} =
    {y : Euc d | qForm (schurComp (covMatrix B z)) y ≤ R ^ 2} :=
    by ext y; exact hT_P_iff y
  rw [hE_ball] at hPL_fin hPL_card
  let S_proj := {y : Euc d | qForm (schurComp (covMatrix B z)) y ≤ R ^ 2} ∩
    (ZLattice.dual Λ : Set (Euc d))
  rw [ZLattice.covolume_dual Λ, div_inv_eq_mul] at hPL_card
  have hEproj_vol : volume.real {y : Euc d | qForm (schurComp (covMatrix B z)) y ≤ R ^ 2} ≤
      ((d : ℝ) + 1) / (2 * ℓ_fiber) * volume.real K_ell := by
    rw [← hEproj_eq]
    have h := mul_le_mul_of_nonneg_left hcone (by positivity : 0 ≤ ((d : ℝ) + 1) / (2 * ℓ_fiber))
    rwa [← mul_assoc, show ((d : ℝ) + 1) / (2 * ℓ_fiber) * (2 * ℓ_fiber / ((d : ℝ) + 1)) = 1 by
      field_simp [hℓ_pos.ne'], one_mul] at h
  have hfin_bound : ∀ c : ℝ, 0 ≤ c → (m : ℝ) < c * (S_proj.ncard : ℝ) →
      c * (((d : ℝ) + 1) / (2 * ℓ_fiber)) * R ^ (d + 1) ≤ 3 * ((d : ℝ) + 1) * R ^ d →
      (m : ℝ) < 3 * (1 + Real.sqrt d / 2) ^ d * ((d : ℝ) + 1) * R ^ d *
        ZLattice.covolume Λ volume * (unitBallVol (d + 1) / Real.sqrt (covMatrix B z).det) :=
    fun c hc hm_lt hcR ↦
      calc (m : ℝ) < c * (S_proj.ncard : ℝ) := hm_lt
        _ ≤ c * ((1 + Real.sqrt d / 2) ^ d * (((d : ℝ) + 1) / (2 * ℓ_fiber) * volume.real K_ell) *
              ZLattice.covolume Λ volume) := by
            gcongr; exact hPL_card.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hEproj_vol (by positivity)) hD_pos.le)
        _ = (1 + Real.sqrt d / 2) ^ d * ZLattice.covolume Λ volume *
              (c * (((d : ℝ) + 1) / (2 * ℓ_fiber)) * R ^ (d + 1)) *
              (unitBallVol (d + 1) / Real.sqrt (covMatrix B z).det) := by rw [hK_vol]; ring
        _ ≤ (1 + Real.sqrt d / 2) ^ d * ZLattice.covolume Λ volume * (3 * ((d : ℝ) + 1) * R ^ d) *
              (unitBallVol (d + 1) / Real.sqrt (covMatrix B z).det) := by gcongr
        _ = _ := by ring
  rcases hdr.lt_or_eq with hdr_lt | rfl
  · refine hfin_bound (4 * ℓ_fiber + 2) (by positivity) (terminal_d_lt_r_cgap_card hd_pos hdr_lt
      hY_ncov hM_posDef hR_pos hM00 z Λ E_R rfl hER_compact hER_conv hER_symm q hq_dual hq_cov
      S_proj rfl hPL_fin) ?_
    have h2 : 4 * ℓ_fiber + 2 ≤ (4 + 2 / R) * ℓ_fiber := by
      have _hinv : 1 / ℓ_fiber ≤ 1 / R := one_div_le_one_div_of_le hR_pos hℓ_ge_R
      nlinarith [mul_div_cancel₀ (2 : ℝ) hℓ_pos.ne', mul_div_cancel₀ (2 : ℝ) hR_pos.ne']
    have hR_pow : R ^ (d + 1) ≤ R ^ d := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_pos.le d) hR_le_one
    have h3 : (4 + 2 / R) * R ^ (d + 1) / 2 ≤ 3 * R ^ d := by
      rw [show (4 + 2 / R) * R ^ (d + 1) / 2 = 2 * R ^ (d + 1) + R ^ d by
        rw [pow_succ]; field_simp [hR_pos.ne']; ring]; linarith
    calc (4 * ℓ_fiber + 2) * (((d : ℝ) + 1) / (2 * ℓ_fiber)) * R ^ (d + 1)
        ≤ (4 + 2 / R) * ℓ_fiber * (((d : ℝ) + 1) / (2 * ℓ_fiber)) * R ^ (d + 1) := by gcongr
      _ = ((d : ℝ) + 1) * ((4 + 2 / R) * R ^ (d + 1) / 2) := by field_simp [hℓ_pos.ne']
      _ ≤ 3 * ((d : ℝ) + 1) * R ^ d := by nlinarith [show (0 : ℝ) < (d : ℝ) + 1 by positivity]
  · have hα_small := h_small_if_eq rfl; refine hfin_bound 1 zero_le_one ?_ ?_
    · by_contra! hm_le
      have hS_le_m : S_proj.ncard ≤ m := by exact_mod_cast (by linarith : (S_proj.ncard : ℝ) ≤ m)
      obtain ⟨hEc, hEconv, hEsym⟩ := ellipsoid_isCompact_convex_symm T_P hT_P_iff
      have hEproj_0 : (0 : Euc d) ∈ {y : Euc d | qForm (schurComp (covMatrix B z)) y ≤ R ^ 2} := by
        simp [qForm, sq_nonneg R]
      refine hY_ncov {x : ℝ | ∃ qE ∈ S_proj, x = ∑ j : Fin d, qE j * z j}
        (isCGAP_of_dualLattice_convex hd_pos le_rfl (ZLattice.dual Λ)
          hEc.isClosed hEconv hEsym hEproj_0 hPL_fin hS_le_m z) fun y hy ↦ ?_
      rw [_root_.ProbabilityTheory.mem_closedNhbd_iff]
      let qE : Euc d := WithLp.toLp 2 (fun j : Fin d ↦ (q y j : ℝ))
      refine ⟨∑ j : Fin d, qE j * z j, ⟨qE, ⟨?_, hq_dual y hy⟩, rfl⟩,
        (hα_small y hy).le.trans (by norm_num)⟩
      rw [← hEproj_eq]
      exact ⟨(y - ∑ j : Fin d, (q y j : ℝ) * z j, qE), (hK_mem _).mpr (hq_cov y hy), rfl⟩
    · have h1 : R ^ (d + 1) / (2 * ℓ_fiber) ≤ R ^ d := by
        rw [pow_succ, mul_div_assoc]
        exact mul_le_of_le_one_right (pow_nonneg hR_pos.le d)
          ((div_le_one (by positivity)).mpr (by linarith))
      calc 1 * (((d : ℝ) + 1) / (2 * ℓ_fiber)) * R ^ (d + 1) =
          ((d : ℝ) + 1) * (R ^ (d + 1) / (2 * ℓ_fiber)) := by ring
        _ ≤ ((d : ℝ) + 1) * R ^ d := by gcongr
        _ ≤ 3 * ((d : ℝ) + 1) * R ^ d := by nlinarith [pow_nonneg hR_pos.le d]

private lemma terminal_small_alpha_bound {C_cov : ℝ} (hC_cov : 1 ≤ C_cov) {d r m : ℕ} (hd_pos : 1 ≤
    d) (hdr : d ≤ r) (hm : 1 ≤ m)
    {η μ R D detM : ℝ} (hη_pos : 0 < η) (hA_pos : 0 < μ) (hR_pos : 0 < R) (hD_pos : 0 < D)
    (hηr4_le : ((r : ℝ) + 1) ^ 4 * η ≤ 1) (hR_le : R ≤ Real.sqrt (3 * ((r : ℝ) + 1) * η))
    (hω_clean : unitBallVol (d + 1) / Real.sqrt detM ≤ 2 * C_cov ^ (d + 1) *
      (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (d + 1) / (D * μ))
    (hm_bound : (m : ℝ) < 3 * (1 + Real.sqrt d / 2) ^ d * ((d : ℝ) + 1) * R ^ d * D *
      (unitBallVol (d + 1) / Real.sqrt detM)) : μ ≤ btcTargetRhs C_cov r m η := by
  set C₀ : ℝ := 10 ^ 8 * C_cov ^ 2
  have hbabai_le : (1 + Real.sqrt d / 2) ^ d ≤ 2 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) := by
    have h1 : 1 + Real.sqrt d / 2 ≤ 2 * Real.sqrt ((r : ℝ) + 1) := by
      have hsd := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : d ≤ r + 1) : (d : ℝ) ≤ r + 1)
      have hs1 : (1 : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (r1_ge1 r)
      linarith
    calc (1 + Real.sqrt d / 2) ^ d ≤ (2 * Real.sqrt ((r : ℝ) + 1)) ^ d :=
          pow_le_pow_left₀ (by positivity) h1 d
      _ = 2 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) := by
          rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (((r : ℝ) + 1) ^ (1 / 2 : ℝ)) d,
            ← Real.rpow_mul (by positivity)]; ring_nf
  have hRd_le : R ^ d ≤ 3 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) * η ^ ((d : ℝ) / 2) := by
    have h1 : R ≤ Real.sqrt 3 * Real.sqrt ((r : ℝ) + 1) * Real.sqrt η :=
      hR_le.trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)])
    calc R ^ d ≤ (3 * Real.sqrt ((r : ℝ) + 1) * Real.sqrt η) ^ d := by
          refine pow_le_pow_left₀ hR_pos.le (h1.trans ?_) d
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      _ = 3 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) * η ^ ((d : ℝ) / 2) := by
          rw [mul_pow, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast (((r : ℝ) + 1) ^ (1 / 2 : ℝ)) d,
            ← Real.rpow_natCast (η ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul hη_pos.le]; ring_nf
  have hpow_eta_r : ((r : ℝ) + 1) ^ (2 * d + 2) * η ^ ((d : ℝ) / 2) ≤
    8 ^ (r + 1) * Real.sqrt η := by
    have hr_pow : (((r : ℝ) + 1) ^ 4) ^ (((d : ℝ) - 1) / 2) * ((r : ℝ) + 1) ^ 4 =
        ((r : ℝ) + 1) ^ (2 * d + 2) := by
      rw [← Real.rpow_natCast ((r : ℝ) + 1) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((r : ℝ) + 1) (2 * d + 2), ← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have heta_pow : η ^ (((d : ℝ) - 1) / 2) * η ^ (1 / 2 : ℝ) = η ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hη_pos]; congr 1; ring
    have hsplit : ((r : ℝ) + 1) ^ (2 * d + 2) * η ^ ((d : ℝ) / 2) =
        (((r : ℝ) + 1) ^ 4 * η) ^ (((d : ℝ) - 1) / 2) * ((r : ℝ) + 1) ^ 4 * Real.sqrt η := by
      rw [Real.mul_rpow (by positivity) hη_pos.le, Real.sqrt_eq_rpow, ← hr_pow, ← heta_pow]; ring
    rw [hsplit]
    have hle1 : (((r : ℝ) + 1) ^ 4 * η) ^ (((d : ℝ) - 1) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity)
      hηr4_le (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd_pos)) (by norm_num))
    have h4le : ((r : ℝ) + 1) ^ 4 ≤ 8 ^ (r + 1) := nat_add_one_pow_four_le r
    calc (((r : ℝ) + 1) ^ 4 * η) ^ (((d : ℝ) - 1) / 2) * ((r : ℝ) + 1) ^ 4 * Real.sqrt η
        ≤ 1 * 8 ^ (r + 1) * Real.sqrt η := by gcongr
      _ = 8 ^ (r + 1) * Real.sqrt η := by ring
  have h1000_le : (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (1000 : ℝ) ^ (d + 1) := by
    rw [← Real.rpow_natCast (1000 : ℝ) (d + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hdd1 : (d : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : d + 1 ≤ r + 1)
  have hω_r : unitBallVol (d + 1) / Real.sqrt detM ≤
      2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((r : ℝ) + 1) ^ (d + 1) / (D * μ) :=
    hω_clean.trans (div_le_div_of_nonneg_right (by gcongr) (by positivity))
  have h1 : 3 * (1 + Real.sqrt d / 2) ^ d * ((d : ℝ) + 1) * R ^ d * D *
        (unitBallVol (d + 1) / Real.sqrt detM) ≤
      3 * (2 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2)) * ((r : ℝ) + 1) *
        (3 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) * η ^ ((d : ℝ) / 2)) * D *
        (2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((r : ℝ) + 1) ^ (d + 1) / (D * μ)) := by
    gcongr
  have hcomb_r : ((r : ℝ) + 1) ^ ((d : ℝ) / 2) * ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) *
      ((r : ℝ) + 1) ^ (d + 1) = ((r : ℝ) + 1) ^ (2 * d + 2) := by
    nth_rw 2 [← Real.rpow_one ((r : ℝ) + 1)]
    rw [← Real.rpow_natCast ((r : ℝ) + 1) (2 * d + 2), ← Real.rpow_natCast ((r : ℝ) + 1) (d + 1),
      ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  have heq_rhs : 3 * (2 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2)) * ((r : ℝ) + 1) *
        (3 ^ d * ((r : ℝ) + 1) ^ ((d : ℝ) / 2) * η ^ ((d : ℝ) / 2)) * D *
        (2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * ((r : ℝ) + 1) ^ (d + 1) / (D * μ)) =
      6 * 2 ^ d * 3 ^ d * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) *
        (((r : ℝ) + 1) ^ (2 * d + 2) * η ^ ((d : ℝ) / 2)) / μ := by
    rw [← hcomb_r]; field_simp [hD_pos.ne', hA_pos.ne']; ring
  have hm1 : (m : ℝ) < 6 * 2 ^ d * 3 ^ d * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) *
      (((r : ℝ) + 1) ^ (2 * d + 2) * η ^ ((d : ℝ) / 2)) / μ :=
        hm_bound.trans_le (h1.trans_eq heq_rhs)
  have h6 : (6 : ℝ) ≤ 6 ^ (r + 1) := le_self_pow₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ d ≤ 2 ^ (r + 1) := pow_le_pow_right₀ one_le_two (by omega)
  have h3 : (3 : ℝ) ^ d ≤ 3 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : C_cov ^ (d + 1) ≤ C_cov ^ (r + 1) := pow_le_pow_right₀ hC_cov (by omega)
  have h1000' : (1000 : ℝ) ^ (d + 1) ≤ (1000 : ℝ) ^ (r + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hconst : 6 * 2 ^ d * 3 ^ d * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (r + 1) ≤
      C₀ ^ (r + 1) :=
    calc 6 * 2 ^ d * 3 ^ d * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (r + 1)
        ≤ 6 ^ (r + 1) * 2 ^ (r + 1) * 3 ^ (r + 1) * C_cov ^ (r + 1) * (1000 : ℝ) ^ (r + 1) *
            8 ^ (r + 1) := by gcongr
      _ = (288000 * C_cov) ^ (r + 1) := by
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ C₀ ^ (r + 1) := by gcongr; nlinarith [hC_cov]
  have hm_clean : (m : ℝ) < C₀ ^ (r + 1) * Real.sqrt η / μ :=
    calc (m : ℝ) < _ := hm1
      _ ≤ 6 * 2 ^ d * 3 ^ d * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) *
            (8 ^ (r + 1) * Real.sqrt η) / μ := by gcongr
      _ = (6 * 2 ^ d * 3 ^ d * C_cov ^ (d + 1) * (1000 : ℝ) ^ (d + 1) * 8 ^ (r + 1)) *
            Real.sqrt η / μ := by ring
      _ ≤ C₀ ^ (r + 1) * Real.sqrt η / μ := by gcongr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle_m : μ ≤ C₀ ^ (r + 1) * (Real.sqrt η / (m : ℝ)) := by
    have h1 : (m : ℝ) * μ ≤ C₀ ^ (r + 1) * Real.sqrt η := ((lt_div_iff₀ hA_pos).mp hm_clean).le
    rw [← mul_div_assoc, le_div_iff₀ hm_pos]; linarith
  exact le_btcTargetRhs_of_sqrt hη_pos.le hle_m

/-- **Terminal Dual-Lattice Ellipsoid Covering Bound**:
given a robustly full-rank sub-configuration `(B, z)` of dimension `1 ≤ d ≤ r` on which every
rational regression vector `q y` lies in the dual lattice `(roundSpan B z)^*` and satisfies the
`L²`-covariance ellipsoid bound `qForm (covMatrix B z) (wVec q z y) ≤ 3 * (d + 1) * η`,
bounds `volume.real A` in terms of `√η / m` and `(r + 1) ^ (2 * r) * η ^ ((r + 1) / 2)`. -/
theorem leb_le_of_dualLattice_covering
    {C_cov C₁ : ℝ} (hC_cov : 1 ≤ C_cov) (hC₁ : 200 ≤ C₁) {r m d : ℕ} (_hr : 1 ≤ r)
    (hm : 1 ≤ m) (hd_pos : 1 ≤ d) (hdr : d ≤ r) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / (C₁ * ((r : ℝ) + 1) ^ 4))
    {A B : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hA_pos : 0 < volume.real A) (hB_meas : MeasurableSet B) (hB_sub : B ⊆ A)
    (hB_vol : (3 / 4 : ℝ) * volume.real A ≤ volume.real B)
    {Y : Finset ℝ}
    (hY_avg : ∀ y ∈ Y,
      (volume.real A)⁻¹ * ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 ≤ η / 8)
    (hY_ncov : ∀ K : Set ℝ, _root_.ProbabilityTheory.IsCGAP r m K →
      ¬ ((Y : Set ℝ) ⊆ _root_.ProbabilityTheory.closedNhbd K (1 / 2)))
    (z : Fin d → ℝ) (hz_Y : ∀ i : Fin d, z i ∈ Y)
    {ϑ : ℝ} (hϑ_ge : (1 / (1000 * ((r : ℝ) + 1) ^ 2)) * volume.real A ≤ ϑ)
    (hϑ_le : ϑ ≤ (2 / (1000 * ((r : ℝ) + 1) ^ 2)) * volume.real A)
    (hfull : IsRobustFullRank B z ϑ) (hM_posDef : (covMatrix B z).PosDef)
    (hω_le : volume.real (ConvexBody.euclideanUnitBall (d + 1) : Set (EuclideanSpace ℝ (Fin (d +
      1)))) /
        Real.sqrt (covMatrix B z).det ≤
      C_cov ^ (d + 1) /
        (ZLattice.covolume (Submodule.span ℤ (Set.range fun u : B ↦
          WithLp.toLp 2 (fun j ↦ (roundingVec z u.val j : ℝ)))) volume * volume.real B) *
        (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2))
    (q : ℝ → Fin d → ℚ)
    (hq_dual : ∀ y ∈ Y, WithLp.toLp 2 (fun j ↦ (q y j : ℝ)) ∈
      ZLattice.dual (Submodule.span ℤ (Set.range fun u : B ↦
        WithLp.toLp 2 (fun j ↦ (roundingVec z u.val j : ℝ)))))
    (hq_cov : ∀ y ∈ Y,
      (WithLp.toLp 2 (Fin.cons (y - ∑ j : Fin d, (q y j : ℝ) * z j) (fun j ↦ (q y j : ℝ))) :
          EuclideanSpace ℝ (Fin (d + 1))).ofLp ⬝ᵥ
        Matrix.mulVec (covMatrix B z)
          (WithLp.toLp 2 (Fin.cons (y - ∑ j : Fin d, (q y j : ℝ) * z j) (fun j ↦ (q y j : ℝ))) :
            EuclideanSpace ℝ (Fin (d + 1))).ofLp ≤
        3 * ((d : ℝ) + 1) * η) :
    volume.real A ≤
      (10 ^ 8 * C_cov ^ 2) ^ (r + 1) *
        (Real.sqrt η / (m : ℝ) + ((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2)) := by
  set μ : ℝ := volume.real A
  have hB_le_μ : volume.real B ≤ μ := measureReal_mono hB_sub (ne_top_Icc hA_sub)
  have hB_pos : 0 < volume.real B := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by positivity) hϑ_ge
  have hϑ_lt : ϑ < volume.real B := by
    have h1 : (2 / (1000 * ((r : ℝ) + 1) ^ 2)) ≤ 2 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [r_nn r])
    have h2 : ϑ ≤ (2 / 1000) * μ := hϑ_le.trans (mul_le_mul_of_nonneg_right h1 hA_pos.le)
    nlinarith
  have hη₁ : ∀ j : Fin d, (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η / 4 :=
    avg_roundingErrVec_sq_le hA_meas hA_sub hA_pos hB_sub hB_vol hη_pos z
      (fun j ↦ hY_avg (z j) (hz_Y j))
  let Λ := roundSpan B z; let M := covMatrix B z
  have hΛ_disc := discreteTopology_span_roundingVec B z
  have hΛ_lat := isZLattice_span_roundingVec hϑ_pos.le hfull
  have hD_ge1 : 1 ≤ ZLattice.covolume Λ volume := one_le_covolume_span_roundingVec hϑ_pos.le hfull
  have hD_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hω_clean : unitBallVol (d + 1) / Real.sqrt M.det ≤
      2 * C_cov ^ (d + 1) * (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (d + 1) /
        (ZLattice.covolume Λ volume * μ) := by
    have hratio : volume.real B / ϑ ≤ 1000 * ((r : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ hϑ_pos]; calc volume.real B ≤ μ := hB_le_μ
        _ = (1000 * ((r : ℝ) + 1) ^ 2 * (1 / (1000 * ((r : ℝ) + 1) ^ 2))) * μ := by
            have hne : 1000 * ((r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ 1000 * ((r : ℝ) + 1) ^ 2 * ϑ := by
            nlinarith [show (0 : ℝ) < 1000 * ((r : ℝ) + 1) ^ 2 by positivity, hϑ_ge]
    have hpow_ratio : (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) ≤
        (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (d + 1) :=
      calc (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2)
          ≤ (1000 * ((r : ℝ) + 1) ^ 2) ^ (((d : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow (by positivity) hratio (by positivity)
        _ = (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (d + 1) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((r : ℝ) + 1) 2,
              ← Real.rpow_mul (by positivity), show (2 : ℕ) * (((d : ℝ) + 1) / 2) =
                ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hinv_B : (ZLattice.covolume Λ volume * volume.real B)⁻¹ ≤
        2 * (ZLattice.covolume Λ volume * μ)⁻¹ := by
      have hmul : ZLattice.covolume Λ volume * μ ≤
        2 * (ZLattice.covolume Λ volume * volume.real B) :=
        by nlinarith [hD_pos, hB_vol, hA_pos]
      calc (ZLattice.covolume Λ volume * volume.real B)⁻¹
          = 2 * (2 * (ZLattice.covolume Λ volume * volume.real B))⁻¹ := by
              field_simp [hD_pos.ne', hB_pos.ne']
        _ ≤ 2 * (ZLattice.covolume Λ volume * μ)⁻¹ := by gcongr
    have hω_le' : unitBallVol (d + 1) / Real.sqrt M.det ≤
        C_cov ^ (d + 1) * (ZLattice.covolume Λ volume * volume.real B)⁻¹ *
          (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) := by
      simpa [unitBallVol, M, Λ, roundSpan, div_eq_mul_inv] using hω_le
    calc unitBallVol (d + 1) / Real.sqrt M.det
        ≤ C_cov ^ (d + 1) * (ZLattice.covolume Λ volume * volume.real B)⁻¹ *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) := hω_le'
      _ ≤ C_cov ^ (d + 1) * (2 * (ZLattice.covolume Λ volume * μ)⁻¹) *
            ((1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (d + 1)) := by gcongr
      _ = _ := by ring
  let R : ℝ := Real.sqrt (3 * ((d : ℝ) + 1) * η)
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 = 3 * ((d : ℝ) + 1) * η := Real.sq_sqrt (by positivity)
  have hR_le_one : R ≤ 1 := (Real.sqrt_le_sqrt (by
    have hdr' : ((d : ℝ) + 1) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : d + 1 ≤ r + 1)
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpow1 : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 4 := le_self_pow₀ (r1_ge1 r) (by omega)
    calc 3 * ((d : ℝ) + 1) * η ≤ 3 * ((r : ℝ) + 1) * (1 / (C₁ * ((r : ℝ) + 1) ^ 4)) := by gcongr
      _ ≤ 3 * ((r : ℝ) + 1) * (1 / (200 * ((r : ℝ) + 1))) := by gcongr
      _ = 3 / 200 := by field_simp [hr_pos.ne']
      _ ≤ 1 := by norm_num)).trans_eq Real.sqrt_one
  have hηr4_le : ((r : ℝ) + 1) ^ 4 * η ≤ 1 := by
    have h1 : C₁ * ((r : ℝ) + 1) ^ 4 * η ≤ 1 := (le_div_iff₀' (by positivity)).mp hη_le
    nlinarith [show (0 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 * η by positivity]
  by_cases h_big : d = r ∧ ∃ y₀ ∈ Y, (1 / 4 : ℝ) ≤ |y₀ - ∑ j : Fin d, (q y₀ j : ℝ) * z j|
  · rcases h_big with ⟨rfl, y₀, hy₀, hα₀⟩
    have hR_le_bound : R ≤ 2 * ((d : ℝ) + 1) * Real.sqrt η :=
      calc R = Real.sqrt (3 * ((d : ℝ) + 1) * η) := rfl
        _ ≤ Real.sqrt ((2 * ((d : ℝ) + 1)) ^ 2 * η) :=
            Real.sqrt_le_sqrt (by nlinarith [r1_ge1 d])
        _ = 2 * ((d : ℝ) + 1) * Real.sqrt η := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    exact terminal_big_alpha_bound hC_cov (m := m) hη_pos hA_pos hD_ge1 hR_pos hR_le_bound hM_posDef
      (fun j ↦ by simpa only [M, covMatrix_apply, Fin.cons_succ, ← sq] using hη₁ j)
      (by simpa only [hR_sq] using hq_cov y₀ hy₀) hα₀ hω_clean
  · have hm_bound := terminal_ellipsoid_proj_card hd_pos hdr hA_sub hB_meas hB_sub hB_pos
      hY_ncov z hR_pos hR_le_one hR_sq hη₁ hM_posDef Λ rfl hD_pos q hq_dual
      (fun y hy ↦ by simpa only [hR_sq] using hq_cov y hy)
      (fun hdr_eq y hy ↦ by by_contra! hle; exact h_big ⟨hdr_eq, y, hy, hle⟩)
    have hdr' : (d : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : d + 1 ≤ r + 1)
    exact terminal_small_alpha_bound hC_cov hd_pos hdr hm hη_pos hA_pos hR_pos hD_pos hηr4_le
      (Real.sqrt_le_sqrt (by gcongr)) hω_clean hm_bound

end TerminalCovering

end PaperLib.ProbabilityTheory

end
