module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Hermite's Constant, Minkowski's Second Theorem, Mahler Attainment, and Blichfeldt's Bound

Scale-invariant shortest-vector theory for full discrete `ℤ`-lattices in
`EuclideanSpace ℝ (Fin n)`: Hermite's constant $\gamma_n$, its exact Hermite-constant refinement
of Minkowski's second theorem via anisotropic Gram–Schmidt scaling, attainment of $\gamma_n$ across
all $n$ successive minima simultaneously by a unimodular lattice via Mahler compactness,
Blichfeldt's sphere-packing upper bound $\gamma_n \le (2 / \pi) \, \Gamma(n / 2 + 2)^{2/n}$ with
its explicit linear consequence $\gamma_n \le n / 8 + 6 / 5$, and the four-dimensional $D_4$ root
lattice bounds $\sqrt{2} \le \gamma_4$ and $\gamma_4^4 < 6$.

## Main declarations

- **Hermite's constant and basic bounds**: `ZLattice.hermiteConstant`,
  `ZLattice.hermiteConstant_def`, `ZLattice.hermiteConstant_zero`,
  `ZLattice.one_le_hermiteConstant`, `ZLattice.hermiteConstant_pos`,
  `ZLattice.hermiteConstant_le_nat`,
  `ZLattice.successiveMin_zero_sq_le_hermiteConstant_mul_covolume`,
  `ZLattice.hermiteConstant_one`.
- **Minkowski's second theorem in Hermite-constant form**:
  `ZLattice.prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq`.
- **Extremal attainment via Mahler compactness**:
  `ZLattice.exists_covolume_one_and_successiveMin_sq_eq_hermiteConstant`.
- **Blichfeldt's sphere-packing bound and linear upper bound**:
  `ZLattice.hermiteConstant_le_blichfeldt`,
  `ZLattice.hermiteConstant_le_div_eight_add_six_fifths`.
- **Four-dimensional $D_4$ witness and separation**:
  `ZLattice.sqrt_two_le_hermiteConstant_four`,
  `ZLattice.hermiteConstant_four_pow_four_lt_six`.

## References

* Christian Porter, *Strongly Reduced Lattice Bases*, arXiv:2304.12135 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Module Set Submodule
open scoped ENNReal Matrix Pointwise RealInnerProductSpace Topology

namespace ZLattice

/-! ## Definition and Elementary Bounds for Hermite's Constant -/

/-- **Hermite's constant** $\gamma_n$ in dimension `n`: for `0 < n`, the supremum of the
scale-invariant ratio $\lambda_0(L, B_n)^2 / \mathrm{covol}(L)^{2/n}$ over all full discrete
`ℤ`-lattices `L` in `EuclideanSpace ℝ (Fin n)`, and `1` at `n = 0`. -/
noncomputable def hermiteConstant (n : ℕ) : ℝ :=
  if hn : 0 < n then
    sSup {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L),
      r = successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 /
        covolume L volume ^ ((2 : ℝ) / n)}
  else 1

/-- Definitional unfolding of `ZLattice.hermiteConstant`. -/
theorem hermiteConstant_def (n : ℕ) :
    hermiteConstant n =
      if hn : 0 < n then
        sSup {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
          (_ : IsZLattice ℝ L),
          r = successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 /
            covolume L volume ^ ((2 : ℝ) / n)}
      else 1 := (rfl)

/-- By convention, Hermite's constant in dimension `0` equals `1`. -/
@[simp, grind =]
theorem hermiteConstant_zero : hermiteConstant 0 = 1 := by
  simp [hermiteConstant_def]

private def hermiteRatioSet {n : ℕ} (hn : 0 < n) : Set ℝ :=
  {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L),
    r = successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 /
      covolume L volume ^ ((2 : ℝ) / n)}

private lemma hermiteConstant_eq_sSup {n : ℕ} (hn : 0 < n) :
    hermiteConstant n = sSup (hermiteRatioSet hn) := by
  rw [hermiteConstant_def, dite_eq_left hn]
  rfl

private lemma one_mem_hermiteRatioSet {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) ∈ hermiteRatioSet hn := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by simp
  let L₀ := (1 : Matrix (Fin n) (Fin n) ℝ).euclideanColLattice
  have hdisc : DiscreteTopology L₀ := Matrix.discreteTopology_euclideanColLattice h1
  have hlat : IsZLattice ℝ L₀ := Matrix.isZLattice_euclideanColLattice h1
  refine ⟨L₀, hdisc, hlat, ?_⟩
  rw [Matrix.successiveMin_zero_euclideanColLattice_one hn,
    Matrix.covolume_euclideanColLattice_one n, Real.one_rpow, one_pow, div_one]

private lemma hermiteRatio_le_nat {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 /
      covolume L volume ^ ((2 : ℝ) / n) ≤ n := by
  set lam := successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩
  set C := covolume L volume
  have hC : 0 < C := covolume_pos L volume
  have hlam_nn : 0 ≤ lam := successiveMin_nonneg L (ConvexBody.euclideanUnitBall n) _
  have hle := successiveMin_zero_euclideanUnitBall_le_sqrt_mul_covolume L hn
  have hsq : lam ^ 2 ≤ (Real.sqrt n * C ^ ((1 : ℝ) / n)) ^ 2 :=
    pow_le_pow_left₀ hlam_nn hle 2
  have hrhs : (Real.sqrt n * C ^ ((1 : ℝ) / n)) ^ 2 = (n : ℝ) * C ^ ((2 : ℝ) / n) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Real.rpow_natCast (C ^ ((1 : ℝ) / n)) 2,
      ← Real.rpow_mul hC.le]
    congr 2
    ring
  rw [hrhs] at hsq
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hC _)).mpr hsq

private lemma bddAbove_hermiteRatioSet {n : ℕ} (hn : 0 < n) :
    BddAbove (hermiteRatioSet hn) := by
  refine ⟨n, ?_⟩
  rintro r ⟨L, hdisc, hlat, rfl⟩
  exact @hermiteRatio_le_nat n hn L hdisc hlat

/-- Every dimension satisfies `1 ≤ hermiteConstant n`, witnessed for `0 < n` by the standard
integer lattice `ℤ^n`. -/
theorem one_le_hermiteConstant (n : ℕ) : 1 ≤ hermiteConstant n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [hermiteConstant_eq_sSup hn]
    exact le_csSup (bddAbove_hermiteRatioSet hn) (one_mem_hermiteRatioSet hn)

/-- Hermite's constant is strictly positive in every dimension. -/
theorem hermiteConstant_pos (n : ℕ) : 0 < hermiteConstant n :=
  zero_lt_one.trans_le (one_le_hermiteConstant n)

/-- Minkowski's classical $\sqrt{n}$ bound implies `hermiteConstant n ≤ n` for every `0 < n`. -/
theorem hermiteConstant_le_nat {n : ℕ} (hn : 0 < n) : hermiteConstant n ≤ n := by
  rw [hermiteConstant_eq_sSup hn]
  refine csSup_le ⟨1, one_mem_hermiteRatioSet hn⟩ ?_
  rintro r ⟨L, hdisc, hlat, rfl⟩
  exact @hermiteRatio_le_nat n hn L hdisc hlat

/-- Fundamental shortest-vector inequality for Hermite's constant: for `0 < n` and any full
discrete lattice `L` in `EuclideanSpace ℝ (Fin n)`,
$\lambda_0(L, B_n)^2 \le \gamma_n \, \mathrm{covol}(L)^{2/n}$. -/
theorem successiveMin_zero_sq_le_hermiteConstant_mul_covolume {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 ≤
      hermiteConstant n * covolume L volume ^ ((2 : ℝ) / n) := by
  have hC : 0 < covolume L volume ^ ((2 : ℝ) / n) :=
    Real.rpow_pos_of_pos (covolume_pos L volume) _
  rw [← div_le_iff₀ hC, hermiteConstant_eq_sSup hn]
  exact le_csSup (bddAbove_hermiteRatioSet hn) ⟨L, inferInstance, inferInstance, rfl⟩

/-- Exact value of Hermite's constant in dimension `1`: $\gamma_1 = 1$. -/
@[simp, grind =]
theorem hermiteConstant_one : hermiteConstant 1 = 1 :=
  le_antisymm (by simpa using hermiteConstant_le_nat Nat.one_pos) (one_le_hermiteConstant 1)

/-! ## Minkowski's Second Theorem in Exact Hermite-Constant Form -/

section MinkowskiSecondHermite

private noncomputable def euclideanDiagEquiv {n : ℕ} (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ d j * x.ofLp j
      invFun := fun x ↦ WithLp.toLp 2 fun j ↦ (d j)⁻¹ * x.ofLp j
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm]
      left_inv := fun x ↦ by ext j; simp [← mul_assoc, inv_mul_cancel₀ (hd j)]
      right_inv := fun x ↦ by ext j; simp [← mul_assoc, mul_inv_cancel₀ (hd j)] }

private lemma det_euclideanDiagEquiv {n : ℕ} (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) :
    (euclideanDiagEquiv d hd).toLinearMap.det = ∏ j : Fin n, d j := by
  have heq : (euclideanDiagEquiv d hd).toLinearMap.det = (Matrix.diagonal d).det := by
    rw [← Matrix.det_mulVecLin (Matrix.diagonal d),
      ← LinearMap.det_conj (Matrix.diagonal d).mulVecLin
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm]
    congr 1
    ext x i
    simp [euclideanDiagEquiv, Matrix.mulVec_diagonal]
  rw [heq, Matrix.det_diagonal]

private noncomputable def gsoScaleEquiv {n : ℕ}
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  u.repr.toContinuousLinearEquiv.trans
    ((euclideanDiagEquiv d hd).trans u.repr.symm.toContinuousLinearEquiv)

private lemma repr_gsoScaleEquiv_apply {n : ℕ}
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (u.repr (gsoScaleEquiv u d hd y)).ofLp j = d j * (u.repr y).ofLp j := by
  simp [gsoScaleEquiv, euclideanDiagEquiv]

private lemma det_gsoScaleEquiv {n : ℕ}
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) :
    (gsoScaleEquiv u d hd).toLinearMap.det = ∏ j : Fin n, d j := by
  have heq : (gsoScaleEquiv u d hd).toLinearMap.det =
      (euclideanDiagEquiv d hd).toLinearMap.det := by
    rw [← LinearMap.det_conj (euclideanDiagEquiv d hd).toLinearMap u.repr.symm.toLinearEquiv]
    congr 1
  rw [heq, det_euclideanDiagEquiv]

private lemma covolume_sq_fin_zero (L : Submodule ℤ (EuclideanSpace ℝ (Fin 0)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    covolume L volume ^ 2 = 1 := by
  let b : Basis (Fin 0) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin,
        Fintype.card_fin]))
  rw [ZLattice.covolume_sq_eq_det_gram L b]
  simp

/-- **Minkowski's second theorem in exact Hermite-constant form**: for every `n : ℕ` and every full
discrete `ℤ`-lattice `L` in `EuclideanSpace ℝ (Fin n)`, the product of the squared Euclidean
successive minima satisfies
$\prod_{i=0}^{n-1} \lambda_i(L, B_n)^2 \le \gamma_n^n \, \mathrm{covol}(L)^2$. -/
theorem prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq (n : ℕ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      successiveMin L (ConvexBody.euclideanUnitBall n) i ^ 2) ≤
      hermiteConstant n ^ n * covolume L volume ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [covolume_sq_fin_zero L, pow_zero, one_mul]
    have : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
      ⟨fun i ↦ by have := i.isLt; simp at this⟩
    simp
  · set B := ConvexBody.euclideanUnitBall n
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior (B : Set (EuclideanSpace ℝ (Fin n))) :=
      ConvexBody.zero_mem_interior_euclideanUnitBall n
    let φ : Fin n ≃o Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      Fin.castOrderIso hdim.symm
    let lam : Fin n → ℝ := fun j ↦ successiveMin L B (φ j)
    have hlam_pos : ∀ j, 0 < lam j := fun j ↦ successiveMin_pos L h0 (φ j)
    have hlam_ne : ∀ j, lam j ≠ 0 := fun j ↦ (hlam_pos j).ne'
    have hlam_mono : Monotone lam := (monotone_successiveMin L h0).comp φ.monotone
    obtain ⟨v, hv, hvL⟩ := exists_linearIndependent_gauge_eq_successiveMin L h0
    let a : Fin n → EuclideanSpace ℝ (Fin n) := v ∘ φ
    have ha : LinearIndependent ℝ a := hv.comp φ φ.injective
    have hgap : ∀ (k : Fin n) {x : EuclideanSpace ℝ (Fin n)}, x ∈ L → ‖x‖ < lam k →
        x ∈ Submodule.span ℝ (a '' Set.Iio k) := by
      intro k x hxL hxnorm
      have hxgauge : gauge (B : Set (EuclideanSpace ℝ (Fin n))) x <
          successiveMin L B (φ k) := by
        rwa [ConvexBody.gauge_euclideanUnitBall]
      have hmem := mem_span_image_Iio_of_gauge_lt_successiveMin h0 hv
        (fun i ↦ (hvL i).1) (fun i ↦ (hvL i).2.le) hxL hxgauge
      have himg : v '' Set.Iio (φ k) = a '' Set.Iio k := by
        ext w
        simp only [Set.mem_image, Set.mem_Iio, a, Function.comp_apply]
        refine ⟨fun ⟨i, hi, hwi⟩ ↦ ⟨φ.symm i, ?_, by simp [hwi]⟩,
          fun ⟨j, hj, hwj⟩ ↦ ⟨φ j, φ.lt_iff_lt.mpr hj, hwj⟩⟩
        exact (φ.lt_iff_lt).mp (by simpa using hi)
      rwa [← himg]
    -- Normalized Gram-Schmidt orthonormal basis `u` preserving all prefix spans of `a`.
    let b_u : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      basisOfLinearIndependentOfCardEqFinrank' (InnerProductSpace.gramSchmidtNormed ℝ a)
        (InnerProductSpace.gramSchmidtNormed_linearIndependent ha) (by simp)
    have hb_u : ⇑b_u = InnerProductSpace.gramSchmidtNormed ℝ a :=
      coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    let u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      b_u.toOrthonormalBasis (hb_u ▸ InnerProductSpace.gramSchmidtNormed_orthonormal ha)
    have hu_coe : ⇑u = InnerProductSpace.gramSchmidtNormed ℝ a := by
      rw [Module.Basis.coe_toOrthonormalBasis, hb_u]
    have hspan_u : ∀ k : Fin n,
        Submodule.span ℝ (u '' Set.Iio k) = Submodule.span ℝ (a '' Set.Iio k) := by
      intro k
      rw [hu_coe, InnerProductSpace.span_gramSchmidtNormed,
        InnerProductSpace.span_gramSchmidt_Iio]
    -- Pull back `L` along the diagonal scaling `S (u j) = lam j • u j`.
    let S : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      gsoScaleEquiv u lam hlam_ne
    let L' : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := ZLattice.comap ℝ L S.toLinearMap
    -- Every nonzero vector in `L'` has Euclidean norm at least `1`.
    have hnorm_ge_one : ∀ y ∈ L', y ≠ 0 → 1 ≤ ‖y‖ := by
      intro y hyL' hy0
      let c : Fin n → ℝ := fun j ↦ (u.repr y).ofLp j
      have hc_ex : ∃ j : Fin n, c j ≠ 0 := by
        by_contra! hall
        apply hy0
        apply u.repr.injective
        ext j
        simpa [c] using hall j
      classical
      let supp : Finset (Fin n) := Finset.univ.filter fun j ↦ c j ≠ 0
      obtain ⟨j₀, hj₀⟩ := hc_ex
      have hsupp : supp.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      let k : Fin n := supp.max' hsupp
      have hck : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp)).2
      have hc_gt : ∀ j : Fin n, k < j → c j = 0 := by
        intro j hkj
        by_contra hcj
        exact hkj.not_ge (Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩))
      let x : EuclideanSpace ℝ (Fin n) := S y
      have hxL : x ∈ L := hyL'
      have hx_not_span : x ∉ Submodule.span ℝ (a '' Set.Iio k) := by
        rw [← hspan_u k]
        intro hx_mem
        have hker : Submodule.span ℝ (u '' Set.Iio k) ≤
            LinearMap.ker (innerSL ℝ (u k)).toLinearMap := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi : i < k, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
          exact u.orthonormal.2 hi.ne'
        have hinner0 : ⟪u k, x⟫ = 0 := hker hx_mem
        have hinner_eq : ⟪u k, x⟫ = lam k * c k := by
          rw [← u.repr_apply_apply x k]
          exact repr_gsoScaleEquiv_apply u lam hlam_ne y k
        exact mul_ne_zero (hlam_ne k) hck (hinner_eq ▸ hinner0)
      have hlamk_le : lam k ≤ ‖x‖ := by
        by_contra! hlt
        exact hx_not_span (hgap k hxL hlt)
      have hnorm_y_sq : ‖y‖ ^ 2 = ∑ j : Fin n, c j ^ 2 := by
        rw [← u.repr.norm_map y, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [c, Real.norm_eq_abs, sq_abs]
      have hnorm_x_sq : ‖x‖ ^ 2 = ∑ j : Fin n, (lam j * c j) ^ 2 := by
        rw [← u.repr.norm_map x, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact congrArg (· ^ 2) (repr_gsoScaleEquiv_apply u lam hlam_ne y j)
      have hsq_le : lam k ^ 2 ≤ lam k ^ 2 * ‖y‖ ^ 2 := by
        calc lam k ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (hlam_pos k).le hlamk_le 2
          _ = ∑ j : Fin n, (lam j * c j) ^ 2 := hnorm_x_sq
          _ ≤ ∑ j : Fin n, lam k ^ 2 * c j ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rcases le_or_gt j k with hjk | hkj
              · rw [mul_pow]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (hlam_pos j).le (hlam_mono hjk) 2) (sq_nonneg (c j))
              · simp [hc_gt j hkj]
          _ = lam k ^ 2 * ‖y‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_y_sq]
      have hy_sq : 1 ≤ ‖y‖ ^ 2 :=
        le_of_mul_le_mul_left (by simpa using hsq_le) (sq_pos_of_pos (hlam_pos k))
      nlinarith [norm_nonneg y]
    -- Apply Hermite's inequality to `L'`.
    obtain ⟨y₀, hy₀L', hy₀0, hy₀norm⟩ :=
      exists_norm_eq_successiveMin_zero_euclideanUnitBall L' hn
    have hmin_ge_one : 1 ≤ successiveMin L' B ⟨0, by simpa using hn⟩ :=
      hy₀norm ▸ hnorm_ge_one y₀ hy₀L' hy₀0
    have hherm := successiveMin_zero_sq_le_hermiteConstant_mul_covolume hn L'
    have hone_le : 1 ≤ hermiteConstant n * covolume L' volume ^ ((2 : ℝ) / n) :=
      (by nlinarith : 1 ≤ successiveMin L' B ⟨0, by simpa using hn⟩ ^ 2).trans hherm
    have hP_pos : 0 < ∏ j : Fin n, lam j := Finset.prod_pos fun j _ ↦ hlam_pos j
    have hcovL' : covolume L' volume = (∏ j : Fin n, lam j)⁻¹ * covolume L volume := by
      rw [ZLattice.covolume_comap_continuousLinearEquiv L S volume,
        det_gsoScaleEquiv u lam hlam_ne, abs_of_pos hP_pos]
    have hpow := pow_le_pow_left₀ zero_le_one hone_le n
    rw [one_pow, mul_pow, ← Real.rpow_natCast (_ ^ ((2 : ℝ) / n)) n,
      ← Real.rpow_mul (covolume_pos L' volume).le,
      div_mul_cancel₀ 2 (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_two, hcovL', mul_pow,
      inv_pow, ← Finset.prod_pow] at hpow
    have hprod_sq_pos : 0 < ∏ j : Fin n, lam j ^ 2 :=
      Finset.prod_pos fun j _ ↦ sq_pos_of_pos (hlam_pos j)
    have hmul := mul_le_mul_of_nonneg_right hpow hprod_sq_pos.le
    rw [one_mul, mul_assoc, mul_comm ((∏ j : Fin n, lam j ^ 2)⁻¹), mul_assoc,
      inv_mul_cancel₀ hprod_sq_pos.ne', mul_one] at hmul
    have hreindex : (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        successiveMin L B i ^ 2) = ∏ j : Fin n, lam j ^ 2 :=
      (Equiv.prod_comp φ.toEquiv fun i ↦ successiveMin L B i ^ 2).symm
    exact hreindex ▸ hmul

end MinkowskiSecondHermite

/-! ## Attainment of Hermite's Constant via Mahler Compactness -/

section MahlerAttainment

private noncomputable def matrixColSystole {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ z : {z : Fin n → ℤ // z ≠ 0}, ‖WithLp.toLp 2 (A *ᵥ fun j ↦ (z.val j : ℝ))‖

private lemma upperSemicontinuous_matrixColSystole (n : ℕ) :
    UpperSemicontinuous (matrixColSystole (n := n)) := by
  refine upperSemicontinuous_ciInf (fun A ↦ ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩)
    fun z ↦ Continuous.upperSemicontinuous ?_
  refine Continuous.norm <|
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp <|
      continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply_apply i j).mul continuous_const

private lemma matrixColSystole_nonneg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixColSystole A := by
  let z₀ : {z : Fin n → ℤ // z ≠ 0} :=
    ⟨Pi.single ⟨0, hn⟩ (1 : ℤ), fun h ↦ by
      have := congrFun h ⟨0, hn⟩
      rw [Pi.single_eq_same] at this
      exact Int.one_ne_zero this⟩
  have _ : Nonempty {z : Fin n → ℤ // z ≠ 0} := ⟨z₀⟩
  exact le_ciInf fun _ ↦ norm_nonneg _

private lemma matrixColSystole_eq_successiveMin_zero {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    matrixColSystole A =
      successiveMin A.euclideanColLattice (ConvexBody.euclideanUnitBall n)
        ⟨0, by simpa using hn⟩ := by
  have _ : DiscreteTopology A.euclideanColLattice := Matrix.discreteTopology_euclideanColLattice hA
  have _ : IsZLattice ℝ A.euclideanColLattice := Matrix.isZLattice_euclideanColLattice hA
  let z₀ : {z : Fin n → ℤ // z ≠ 0} :=
    ⟨Pi.single ⟨0, hn⟩ (1 : ℤ), fun h ↦ by
      have := congrFun h ⟨0, hn⟩
      rw [Pi.single_eq_same] at this
      exact Int.one_ne_zero this⟩
  have _ : Nonempty {z : Fin n → ℤ // z ≠ 0} := ⟨z₀⟩
  rw [matrixColSystole]
  apply le_antisymm
  · obtain ⟨v, hvL, hv0, hvnorm⟩ :=
      exists_norm_eq_successiveMin_zero_euclideanUnitBall A.euclideanColLattice hn
    obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff A v).mp hvL
    have hz0 : z ≠ 0 := fun h0 ↦ hv0 (by subst h0; ext i; simp [Matrix.mulVec])
    rw [← hvnorm]
    exact ciInf_le (f := fun u : {z : Fin n → ℤ // z ≠ 0} ↦
      ‖WithLp.toLp 2 (A *ᵥ fun j ↦ (u.val j : ℝ))‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz0⟩
  · refine le_ciInf fun ⟨z, hz0⟩ ↦ ?_
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ fun j ↦ (z j : ℝ))
    have hvL : v ∈ A.euclideanColLattice := (Matrix.mem_euclideanColLattice_iff A v).mpr ⟨z, rfl⟩
    have hv0 : v ≠ 0 := by
      intro h0
      have hlin := Matrix.linearIndependent_cols_of_det_ne_zero hA
      have hsum : ∑ j : Fin n, (z j : ℝ) • A.col j = 0 := by
        ext i
        simpa [v, Matrix.mulVec, dotProduct, mul_comm] using
          congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp i) h0
      exact hz0 (funext fun j ↦ Int.cast_injective (α := ℝ)
        (by simpa using Fintype.linearIndependent_iff.mp hlin _ hsum j))
    exact successiveMin_zero_euclideanUnitBall_le_norm A.euclideanColLattice hn hvL hv0

private lemma exists_bounded_matrix_of_covolume_one_and_one_le {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : covolume L volume = 1)
    (hmin : 1 ≤ successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.euclideanColLattice = L ∧ |A.det| = 1 ∧
        ∀ i j : Fin n, |A i j| ≤ ((n : ℝ) + 1) / 2 * (Real.sqrt n) ^ n := by
  set B := ConvexBody.euclideanUnitBall n
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (B : Set (EuclideanSpace ℝ (Fin n))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall n
  have hsymm : ∀ v ∈ B, -v ∈ B := fun _ hv ↦ ConvexBody.neg_mem_euclideanUnitBall hv
  have h1_le : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      1 ≤ successiveMin L B j := fun j ↦
    hmin.trans (monotone_successiveMin L h0 (Fin.mk_le_mk.mpr (Nat.zero_le j.val)))
  have hprod_le : (∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      successiveMin L B j ^ 2) ≤ ((Real.sqrt n) ^ n) ^ 2 := by
    calc (∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), successiveMin L B j ^ 2)
        ≤ hermiteConstant n ^ n * covolume L volume ^ 2 :=
          prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq n L
      _ = hermiteConstant n ^ n := by rw [hcov, one_pow, mul_one]
      _ ≤ (n : ℝ) ^ n :=
          pow_le_pow_left₀ (hermiteConstant_pos n).le (hermiteConstant_le_nat hn) n
      _ = ((Real.sqrt n) ^ n) ^ 2 := by
          rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hlam_ub : ∀ idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      successiveMin L B idx ≤ (Real.sqrt n) ^ n := fun idx ↦ by
    have herase : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase idx, successiveMin L B j ^ 2 := by
      calc (1 : ℝ) = ∏ _j ∈ Finset.univ.erase idx, 1 := by simp
        _ ≤ ∏ j ∈ Finset.univ.erase idx, successiveMin L B j ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
            have := h1_le j
            nlinarith
    have hsq : successiveMin L B idx ^ 2 ≤ ((Real.sqrt n) ^ n) ^ 2 := by
      calc successiveMin L B idx ^ 2
          ≤ successiveMin L B idx ^ 2 *
              ∏ j ∈ Finset.univ.erase idx, successiveMin L B j ^ 2 :=
            le_mul_of_one_le_right (sq_nonneg _) herase
        _ = ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
              successiveMin L B j ^ 2 :=
            Finset.mul_prod_erase Finset.univ (fun j ↦ successiveMin L B j ^ 2)
              (Finset.mem_univ idx)
        _ ≤ ((Real.sqrt n) ^ n) ^ 2 := hprod_le
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  obtain ⟨b, hb⟩ := exists_basis_mem_smul_successiveMin L h0 hsymm
  let b' : Basis (Fin n) ℤ L := b.reindex (finCongr hdim)
  let bR : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b'.ofZLatticeBasis ℝ L
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (bR j).ofLp i
  have hA_col : ∀ j : Fin n, WithLp.toLp 2 (A.col j) = bR j := fun j ↦ by ext i; rfl
  have hAL : A.euclideanColLattice = L := by
    rw [Matrix.euclideanColLattice_def, show (fun j : Fin n ↦ WithLp.toLp 2 (A.col j)) = ⇑bR from
      funext hA_col, b'.ofZLatticeBasis_span ℝ L]
  have hAdet_ne : A.det ≠ 0 := by
    have hcol : LinearIndependent ℝ A.col := by
      have hfun : A.col = fun j : Fin n ↦ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (bR j) := by
        ext j i; rfl
      rw [hfun]
      exact bR.linearIndependent.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
        (LinearEquiv.ker _)
    intro h0
    have hpos := Matrix.det_transpose_mul_self_pos hcol
    simp [Matrix.det_mul, h0] at hpos
  have hAdet_abs : |A.det| = 1 := by
    rw [← Matrix.covolume_euclideanColLattice hAdet_ne, hAL, hcov]
  refine ⟨A, hAL, hAdet_abs, fun i j ↦ ?_⟩
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := (finCongr hdim).symm j
  obtain ⟨u, huB, hueq⟩ := Set.mem_smul_set.mp (hb idx)
  have hu_norm : ‖u‖ ≤ 1 := ConvexBody.mem_euclideanUnitBall.mp huB
  have hfac_nn : 0 ≤ max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * successiveMin L B idx :=
    mul_nonneg (le_max_of_le_left zero_le_one) (successiveMin_nonneg L B idx)
  have hbj_eq : bR j = (max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * successiveMin L B idx) • u := by
    rw [b'.ofZLatticeBasis_apply ℝ L j]
    simpa [b', idx, Basis.reindex_apply] using hueq.symm
  have hnorm_le : ‖bR j‖ ≤ ((n : ℝ) + 1) / 2 * (Real.sqrt n) ^ n := by
    rw [hbj_eq, norm_smul, Real.norm_of_nonneg hfac_nn]
    have hidx_le : ((idx : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by have := idx.isLt; omega : (idx : ℕ) ≤ n)
    have h1_le_n : (1 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hmax_le : max 1 ((((idx : ℕ) : ℝ) + 1) / 2) ≤ ((n : ℝ) + 1) / 2 :=
      max_le h1_le_n (by linarith)
    calc (max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * successiveMin L B idx) * ‖u‖
        ≤ max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * successiveMin L B idx * 1 :=
          mul_le_mul_of_nonneg_left hu_norm hfac_nn
      _ = max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * successiveMin L B idx := mul_one _
      _ ≤ ((n : ℝ) + 1) / 2 * (Real.sqrt n) ^ n :=
          mul_le_mul hmax_le (hlam_ub idx) (successiveMin_nonneg L B idx) (by positivity)
  have hcoord : |A i j| ≤ ‖bR j‖ := by
    simpa [A, Real.norm_eq_abs] using PiLp.norm_apply_le (bR j) i
  exact hcoord.trans hnorm_le

private lemma hermiteRatio_eq_rescaled_successiveMin_sq {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L₁)
      (_ : IsZLattice ℝ L₁),
      covolume L₁ volume = 1 ∧
        successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 /
          covolume L volume ^ ((2 : ℝ) / n) =
        successiveMin L₁ (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2 := by
  set B := ConvexBody.euclideanUnitBall n
  have hC_pos : 0 < covolume L volume := covolume_pos L volume
  let c : ℝ := covolume L volume ^ ((1 : ℝ) / n)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hC_pos _
  have hc_ne : ∀ _j : Fin n, c ≠ 0 := fun _ ↦ hc_pos.ne'
  let S : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    euclideanDiagEquiv (fun _ ↦ c) hc_ne
  let L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := ZLattice.comap ℝ L S.toLinearMap
  have hS_smul : ∀ x : EuclideanSpace ℝ (Fin n), S x = c • x := fun x ↦ by
    ext j; simp [S, euclideanDiagEquiv]
  have hcov₁ : covolume L₁ volume = 1 := by
    rw [ZLattice.covolume_comap_continuousLinearEquiv L S volume, det_euclideanDiagEquiv]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcn : c ^ n = covolume L volume := by
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hC_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    rw [hcn, abs_of_pos hC_pos, inv_mul_cancel₀ hC_pos.ne']
  have hlam_eq : successiveMin L B ⟨0, by simpa using hn⟩ =
      c * successiveMin L₁ B ⟨0, by simpa using hn⟩ := by
    apply le_antisymm
    · obtain ⟨y, hyL₁, hy0, hynorm⟩ :=
        exists_norm_eq_successiveMin_zero_euclideanUnitBall L₁ hn
      have hxL : S y ∈ L := hyL₁
      have hx0 : S y ≠ 0 := (map_ne_zero_iff S S.injective).mpr hy0
      calc successiveMin L B ⟨0, by simpa using hn⟩
          ≤ ‖S y‖ := successiveMin_zero_euclideanUnitBall_le_norm L hn hxL hx0
        _ = c * ‖y‖ := by rw [hS_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
        _ = c * successiveMin L₁ B ⟨0, by simpa using hn⟩ := by rw [hynorm]
    · obtain ⟨x, hxL, hx0, hxnorm⟩ :=
        exists_norm_eq_successiveMin_zero_euclideanUnitBall L hn
      let y : EuclideanSpace ℝ (Fin n) := S.symm x
      have hyL₁ : y ∈ L₁ := by change S y ∈ L; simpa [y] using hxL
      have hy0 : y ≠ 0 := (map_ne_zero_iff S.symm S.symm.injective).mpr hx0
      have hx_eq : x = c • y := by rw [← hS_smul, S.apply_symm_apply]
      have hle := successiveMin_zero_euclideanUnitBall_le_norm L₁ hn hyL₁ hy0
      calc c * successiveMin L₁ B ⟨0, by simpa using hn⟩
          ≤ c * ‖y‖ := mul_le_mul_of_nonneg_left hle hc_pos.le
        _ = ‖x‖ := by rw [hx_eq, norm_smul, Real.norm_of_nonneg hc_pos.le]
        _ = successiveMin L B ⟨0, by simpa using hn⟩ := hxnorm
  refine ⟨L₁, inferInstance, inferInstance, hcov₁, ?_⟩
  have hcsq : c ^ 2 = covolume L volume ^ ((2 : ℝ) / n) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hC_pos.le]
    congr 1; ring
  rw [hlam_eq, mul_pow, hcsq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hC_pos _).ne']

/-- **Extremal attainment of Hermite's constant**: for every `0 < n`, there exists a full discrete
`ℤ`-lattice `L` in `EuclideanSpace ℝ (Fin n)` of covolume `1` all of whose `n` Euclidean
successive minima satisfy $\lambda_i(L, B_n)^2 = \gamma_n$. -/
theorem exists_covolume_one_and_successiveMin_sq_eq_hermiteConstant {n : ℕ} (hn : 0 < n) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      covolume L volume = 1 ∧
        ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          successiveMin L (ConvexBody.euclideanUnitBall n) i ^ 2 = hermiteConstant n := by
  let M_bound : ℝ := ((n : ℝ) + 1) / 2 * (Real.sqrt n) ^ n
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-M_bound) M_bound
  let K_mat : Set (Matrix (Fin n) (Fin n) ℝ) := box ∩ {A | |A.det| = 1}
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdet_closed : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | |A.det| = 1} :=
    isClosed_eq continuous_id.matrix_det.abs continuous_const
  have hK_comp : IsCompact K_mat := hbox_comp.inter_right hdet_closed
  have h1_le_M : (1 : ℝ) ≤ M_bound := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by linarith
    have h2 : (1 : ℝ) ≤ (Real.sqrt n) ^ n :=
      one_le_pow₀ (Real.le_sqrt_of_sq_le (by linarith))
    simpa [M_bound] using mul_le_mul h1 h2 zero_le_one (by positivity)
  have h1_mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ K_mat := by
    refine ⟨fun i _ j _ ↦ abs_le.mp ?_, by simp⟩
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, abs_one]
      exact h1_le_M
    · rw [Matrix.one_apply_ne hij, abs_zero]
      positivity
  obtain ⟨A_max, hA_max_mem, hA_max⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨1, h1_mem⟩ hK_comp
    ((upperSemicontinuous_matrixColSystole n).upperSemicontinuousOn K_mat)
  have hA_max_det : A_max.det ≠ 0 := fun h0 ↦ by
    have := hA_max_mem.2
    simp [h0] at this
  have h1_det : (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by simp
  have h1_sys : matrixColSystole (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [matrixColSystole_eq_successiveMin_zero hn h1_det,
      Matrix.successiveMin_zero_euclideanColLattice_one hn]
  have h1_le_max : 1 ≤ matrixColSystole A_max := h1_sys ▸ hA_max h1_mem
  let L_max := A_max.euclideanColLattice
  have hdisc : DiscreteTopology L_max := Matrix.discreteTopology_euclideanColLattice hA_max_det
  have hlat : IsZLattice ℝ L_max := Matrix.isZLattice_euclideanColLattice hA_max_det
  have hcov : covolume L_max volume = 1 := by
    rw [Matrix.covolume_euclideanColLattice hA_max_det, hA_max_mem.2]
  set B := ConvexBody.euclideanUnitBall n
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, by simpa using hn⟩
  have hlam0_eq : successiveMin L_max B i₀ ^ 2 = hermiteConstant n := by
    apply le_antisymm
    · simpa [hcov] using successiveMin_zero_sq_le_hermiteConstant_mul_covolume hn L_max
    · rw [hermiteConstant_eq_sSup hn, ← matrixColSystole_eq_successiveMin_zero hn hA_max_det]
      refine csSup_le ⟨1, one_mem_hermiteRatioSet hn⟩ ?_
      rintro r ⟨L, hLdisc, hLlat, rfl⟩
      obtain ⟨L₁, hL₁disc, hL₁lat, hcov₁, hratio⟩ :=
        @hermiteRatio_eq_rescaled_successiveMin_sq n hn L hLdisc hLlat
      let _ : DiscreteTopology L₁ := hL₁disc
      let _ : IsZLattice ℝ L₁ := hL₁lat
      rw [hratio]
      by_cases hge1 : 1 ≤ successiveMin L₁ B i₀
      · obtain ⟨A, hAL₁, hAdet, hAbound⟩ :=
          exists_bounded_matrix_of_covolume_one_and_one_le hn L₁ hcov₁ hge1
        have hAK : A ∈ K_mat := ⟨fun i _ j _ ↦ abs_le.mp (hAbound i j), hAdet⟩
        have hAdet_ne : A.det ≠ 0 := fun h0 ↦ by simp [h0] at hAdet
        have hsysA : matrixColSystole A = successiveMin L₁ B i₀ := by
          simpa [hAL₁] using matrixColSystole_eq_successiveMin_zero hn hAdet_ne
        rw [← hsysA]
        exact pow_le_pow_left₀ (matrixColSystole_nonneg hn A) (hA_max hAK) 2
      · have hlt1 : successiveMin L₁ B i₀ ≤ 1 := le_of_not_ge hge1
        exact (pow_le_pow_left₀ (successiveMin_nonneg L₁ B i₀) hlt1 2).trans
          (by nlinarith [h1_le_max])
  refine ⟨L_max, hdisc, hlat, hcov, fun i ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (B : Set (EuclideanSpace ℝ (Fin n))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall n
  have hge_all : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      hermiteConstant n ≤ successiveMin L_max B j ^ 2 := by
    intro j
    rw [← hlam0_eq]
    exact pow_le_pow_left₀ (successiveMin_nonneg L_max B i₀)
      (monotone_successiveMin L_max h0 (Fin.mk_le_mk.mpr (Nat.zero_le j.val))) 2
  have hprod_le : (∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      successiveMin L_max B j ^ 2) ≤ hermiteConstant n ^ n := by
    simpa [hcov] using prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq n L_max
  by_contra hne
  have hlt : hermiteConstant n < successiveMin L_max B i ^ 2 :=
    (hge_all i).lt_of_ne' hne
  have hγ_pos : 0 < hermiteConstant n := hermiteConstant_pos n
  have herase_pos : 0 < ∏ _j ∈ Finset.univ.erase i, hermiteConstant n :=
    Finset.prod_pos fun _ _ ↦ hγ_pos
  have herase_le : (∏ _j ∈ Finset.univ.erase i, hermiteConstant n) ≤
      ∏ j ∈ Finset.univ.erase i, successiveMin L_max B j ^ 2 :=
    Finset.prod_le_prod₀ (fun _ _ ↦ hγ_pos.le) fun j _ ↦ hge_all j
  have hprod_gt : hermiteConstant n ^ n <
      ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), successiveMin L_max B j ^ 2 := by
    have hconst : hermiteConstant n ^ n =
        ∏ _j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), hermiteConstant n := by
      simp
    rw [hconst, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ successiveMin L_max B j ^ 2)
        (Finset.mem_univ i)]
    calc hermiteConstant n * ∏ _j ∈ Finset.univ.erase i, hermiteConstant n
        < successiveMin L_max B i ^ 2 * ∏ _j ∈ Finset.univ.erase i, hermiteConstant n :=
          mul_lt_mul_of_pos_right hlt herase_pos
      _ ≤ successiveMin L_max B i ^ 2 *
            ∏ j ∈ Finset.univ.erase i, successiveMin L_max B j ^ 2 :=
          mul_le_mul_of_nonneg_left herase_le (sq_nonneg _)
  exact hprod_le.not_gt hprod_gt

end MahlerAttainment

/-! ## Blichfeldt's Sphere-Packing Bound and Explicit Linear Bound -/

section BlichfeldtBound

private lemma blichfeldt_double_sum_eq {n : ℕ} {α : Type*} (S : Finset α)
    (u : α → EuclideanSpace ℝ (Fin n)) :
    (∑ g ∈ S, ∑ h ∈ S, ‖u g - u h‖ ^ 2) =
      2 * (S.card : ℝ) * (∑ g ∈ S, ‖u g‖ ^ 2) - 2 * ‖∑ g ∈ S, u g‖ ^ 2 := by
  have hexp : ∀ g h : α, ‖u g - u h‖ ^ 2 = ‖u g‖ ^ 2 - 2 * ⟪u g, u h⟫ + ‖u h‖ ^ 2 :=
    fun g h ↦ norm_sub_sq_real (u g) (u h)
  simp_rw [hexp, sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hinner : (∑ g ∈ S, ∑ h ∈ S, ⟪u g, u h⟫) = ‖∑ g ∈ S, u g‖ ^ 2 := by
    simp_rw [← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  rw [hinner]
  ring

private lemma blichfeldt_tsum_weight_le_one {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : ℝ} (hR : 0 < R)
    (hR_sq : 2 * R ^ 2 =
      successiveMin L (ConvexBody.euclideanUnitBall n) ⟨0, by simpa using hn⟩ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' g : L, ENNReal.ofReal (1 - ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ^ 2 / R ^ 2)) ≤ 1 := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  let S' := S.filter fun g : L ↦ ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ≤ R
  have hfilter :
      (∑ g ∈ S, ENNReal.ofReal (1 - ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ^ 2 / R ^ 2)) =
      ∑ g ∈ S', ENNReal.ofReal (1 - ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ^ 2 / R ^ 2) := by
    refine (Finset.sum_subset (Finset.filter_subset _ S) fun g hgS hgnot ↦ ?_).symm
    have hgt : R < ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ := by
      simpa [S', hgS] using hgnot
    have hneg : 1 - ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ^ 2 / R ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (sq_pos_of_pos hR)]
      exact pow_le_pow_left₀ hR.le hgt.le 2
    exact ENNReal.ofReal_of_nonpos hneg
  rw [hfilter]
  have hterm_nn : ∀ g ∈ S', 0 ≤ 1 - ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ^ 2 / R ^ 2 := by
    intro g hg
    have hle : ‖(g : EuclideanSpace ℝ (Fin n)) + x‖ ≤ R := (Finset.mem_filter.mp hg).2
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hR)]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases S'.eq_empty_or_nonempty with hS'_emp | hS'_ne
  · simp [hS'_emp]
  · let m : ℕ := S'.card
    have hm_pos : 1 ≤ m := Finset.one_le_card.mpr hS'_ne
    have hmR_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let u : L → EuclideanSpace ℝ (Fin n) := fun g ↦ (g : EuclideanSpace ℝ (Fin n)) + x
    have hoff_le : (m : ℝ) * ((m : ℝ) - 1) * (2 * R ^ 2) ≤
        ∑ g ∈ S', ∑ h ∈ S', ‖u g - u h‖ ^ 2 := by
      have hinner_ge : ∀ g ∈ S', ((m : ℝ) - 1) * (2 * R ^ 2) ≤ ∑ h ∈ S', ‖u g - u h‖ ^ 2 := by
        intro g hg
        rw [← Finset.add_sum_erase S' (fun h ↦ ‖u g - u h‖ ^ 2) hg]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add]
        have hcard : ((S'.erase g).card : ℝ) = (m : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hg, Nat.cast_sub hm_pos, Nat.cast_one]
        calc ((m : ℝ) - 1) * (2 * R ^ 2)
            = ∑ _h ∈ S'.erase g, (2 * R ^ 2) := by simp [hcard]
          _ ≤ ∑ h ∈ S'.erase g, ‖u g - u h‖ ^ 2 := by
                refine Finset.sum_le_sum fun h hh ↦ ?_
                have hne : g ≠ h := (Finset.ne_of_mem_erase hh).symm
                have hdiff_mem : (g : EuclideanSpace ℝ (Fin n)) - h ∈ L :=
                    L.sub_mem g.property h.property
                have hdiff_ne : (g : EuclideanSpace ℝ (Fin n)) - h ≠ 0 :=
                  sub_ne_zero.mpr fun heq ↦ hne (Subtype.ext heq)
                have hsub_eq : u g - u h = (g : EuclideanSpace ℝ (Fin n)) - h := by simp [u]
                rw [hsub_eq, hR_sq]
                exact pow_le_pow_left₀
                  (successiveMin_nonneg L (ConvexBody.euclideanUnitBall n) _)
                  (successiveMin_zero_euclideanUnitBall_le_norm L hn hdiff_mem hdiff_ne) 2
      calc (m : ℝ) * ((m : ℝ) - 1) * (2 * R ^ 2)
          = ∑ _g ∈ S', ((m : ℝ) - 1) * (2 * R ^ 2) := by
              simp [m, mul_assoc]
        _ ≤ ∑ g ∈ S', ∑ h ∈ S', ‖u g - u h‖ ^ 2 := Finset.sum_le_sum hinner_ge
    have hupper : (∑ g ∈ S', ∑ h ∈ S', ‖u g - u h‖ ^ 2) ≤
        2 * (m : ℝ) * ∑ g ∈ S', ‖u g‖ ^ 2 := by
      rw [blichfeldt_double_sum_eq S' u]
      linarith [sq_nonneg ‖∑ g ∈ S', u g‖]
    have hcomb : (m : ℝ) * ((m : ℝ) - 1) * (2 * R ^ 2) ≤
        2 * (m : ℝ) * ∑ g ∈ S', ‖u g‖ ^ 2 := hoff_le.trans hupper
    have hdiv : (m : ℝ) - 1 ≤ (∑ g ∈ S', ‖u g‖ ^ 2) / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith
    calc (∑ g ∈ S', (1 - ‖u g‖ ^ 2 / R ^ 2))
        = (m : ℝ) - (∑ g ∈ S', ‖u g‖ ^ 2) / R ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_div]
      _ ≤ 1 := by linarith

private lemma lintegral_parabolicWeight_eq {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (1 - ‖y‖ ^ 2 / R ^ 2) ∂volume) =
      ENNReal.ofReal (R ^ n * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 2)) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max 0 (1 - ‖y‖ ^ 2 / R ^ 2)
  have hf_meas : Measurable f :=
    measurable_const.max (measurable_const.sub ((continuous_norm.measurable.pow_const 2).div_const
      (R ^ 2)))
  have hw_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (1 - ‖y‖ ^ 2 / R ^ 2) = ENNReal.ofReal (f y) := by
    intro y
    simp [f, ENNReal.ofReal_max]
  simp_rw [hw_eq]
  rw [MeasureTheory.lintegral_eq_lintegral_meas_le volume
    (ae_of_all _ fun y ↦ le_max_left 0 _) hf_meas.aemeasurable]
  have h_empty : ∀ t : ℝ, 1 < t → volume {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} = 0 := by
    intro t ht
    have hempty : {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, f]
      exact max_lt (by linarith) (by linarith [div_nonneg (sq_nonneg ‖y‖) (sq_nonneg R)])
    simp [hempty]
  have hsub : ∫⁻ t in Set.Ioi (0 : ℝ), volume {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, volume {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} := by
    calc ∫⁻ t in Set.Ioi (0 : ℝ), volume {y : EuclideanSpace ℝ (Fin n) | t ≤ f y}
        = ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator
            (fun s ↦ volume {y : EuclideanSpace ℝ (Fin n) | s ≤ f y}) t := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
              have ht0 : 0 < t := Set.mem_Ioi.mp ht
              by_cases ht1 : t ≤ 1
              · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0, ht1⟩)]
              · rw [Set.indicator_of_notMem (fun h ↦ ht1 (Set.mem_Ioc.mp h).2),
                  h_empty t (lt_of_not_ge ht1)]
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, volume {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} := by
            rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.Ioc_inter_Ioi, max_self]
  rw [hsub]
  let B := ConvexBody.euclideanUnitBall n
  let V := volume.real (B : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V := ConvexBody.volume_real_euclideanUnitBall_pos n
  have hball_vol : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      volume {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} =
        ENNReal.ofReal ((1 - t) ^ ((n : ℝ) / 2) * (R ^ n * V)) := by
    intro t ⟨ht0, ht1⟩
    let r : ℝ := Real.sqrt (1 - t) * R
    have hr_nn : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) hR.le
    have hset : {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} =
        r • (B : Set (EuclideanSpace ℝ (Fin n))) := by
      have hcb : {y : EuclideanSpace ℝ (Fin n) | t ≤ f y} =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
        ext y
        simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, f]
        have ht_max : t ≤ max 0 (1 - ‖y‖ ^ 2 / R ^ 2) ↔ t ≤ 1 - ‖y‖ ^ 2 / R ^ 2 :=
          ⟨fun h ↦ h.trans_eq (max_eq_right (ht0.le.trans (by
            rcases max_choice 0 (1 - ‖y‖ ^ 2 / R ^ 2) with h0 | h1 <;> linarith))),
           fun h ↦ h.trans (le_max_right _ _)⟩
        rw [ht_max, le_sub_comm, div_le_iff₀ (sq_pos_of_pos hR)]
        have hr_sq : r ^ 2 = (1 - t) * R ^ 2 := by
          simp only [r, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1)]
        rw [← hr_sq]
        exact ⟨fun h ↦ nonneg_le_nonneg_of_sq_le_sq hr_nn (by simpa only [sq] using h),
          fun h ↦ pow_le_pow_left₀ (norm_nonneg y) h 2⟩
      rw [hcb]
      rcases hr_nn.eq_or_lt with hr0 | hr_pos
      · rw [← hr0, Metric.closedBall_zero, Set.zero_smul_set B.nonempty]
        exact Set.singleton_zero
      · ext y
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', ConvexBody.coe_euclideanUnitBall,
          Metric.mem_closedBall, dist_zero_right, Metric.mem_closedBall, dist_zero_right,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos,
          mul_one]
    rw [hset, Measure.addHaar_smul_of_nonneg volume hr_nn, finrank_euclideanSpace_fin]
    have hBvol : volume (B : Set (EuclideanSpace ℝ (Fin n))) = ENNReal.ofReal V :=
      (ENNReal.ofReal_toReal B.isCompact.measure_lt_top.ne).symm
    rw [hBvol, ← ENNReal.ofReal_mul (pow_nonneg hr_nn n)]
    congr 1
    simp only [r, mul_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((1 - t) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul (sub_nonneg.mpr ht1), one_div_mul_eq_div, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioc hball_vol]
  -- Evaluate the 1D integral `∫ t in 0..1, (1 - t) ^ (n / 2) * (R ^ n * V)`.
  have hn2_nn : 0 ≤ (n : ℝ) / 2 := by positivity
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) / 2) * (R ^ n * V)) (Set.Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
      Or.inr hn2_nn).mul continuousOn_const
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) / 2) * (R ^ n * V))
      (Set.Ioc 0 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) / 2) * (R ^ n * V) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨_, ht1⟩
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht1) _) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ ((n : ℝ) / 2)) 1]
  simp only [sub_self, sub_zero]
  have hp : -1 < (n : ℝ) / 2 := by linarith
  have hp1 : (n : ℝ) / 2 + 1 ≠ 0 := by linarith
  rw [integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow hp1, sub_zero]
  dsimp only [V, B]
  rw [ConvexBody.volume_real_euclideanUnitBall,
    show (n : ℝ) / 2 + 2 = ((n : ℝ) / 2 + 1) + 1 by ring, Real.Gamma_add_one hp1]
  field_simp [hp1, (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) / 2 + 1)).ne']

/-- **Blichfeldt's sphere-packing upper bound for Hermite's constant**: for every `0 < n`,
$\gamma_n \le \frac{2}{\pi} \, \Gamma(n / 2 + 2)^{2/n}$. -/
theorem hermiteConstant_le_blichfeldt {n : ℕ} (hn : 0 < n) :
    hermiteConstant n ≤ (2 / Real.pi) * Real.Gamma ((n : ℝ) / 2 + 2) ^ ((2 : ℝ) / n) := by
  rw [hermiteConstant_eq_sSup hn]
  refine csSup_le ⟨1, one_mem_hermiteRatioSet hn⟩ ?_
  rintro r ⟨L, hdisc, hlat, rfl⟩
  let _ : DiscreteTopology L := hdisc
  let _ : IsZLattice ℝ L := hlat
  have _ : MeasurableVAdd L (EuclideanSpace ℝ (Fin n)) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup _)
  have _ : VAddInvariantMeasure L (EuclideanSpace ℝ (Fin n)) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup _ volume)
  set B := ConvexBody.euclideanUnitBall n
  set lam := successiveMin L B ⟨0, by simpa using hn⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (B : Set (EuclideanSpace ℝ (Fin n))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall n
  have hlam_pos : 0 < lam := successiveMin_pos L h0 _
  let R : ℝ := lam / Real.sqrt 2
  have hR_pos : 0 < R := by positivity
  have hR_sq : 2 * R ^ 2 = lam ^ 2 := by
    simp only [R, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (1 - ‖y‖ ^ 2 / R ^ 2)
  have hw_meas : Measurable w :=
    (measurable_const.sub ((continuous_norm.measurable.pow_const 2).div_const
      (R ^ 2))).ennreal_ofReal
  have hlint_le : (∫⁻ y, w y ∂volume) ≤ ENNReal.ofReal (covolume L volume) := by
    calc ∫⁻ y, w y ∂volume
        = ∑' g : L, ∫⁻ x in F, w (g +ᵥ x) ∂volume := hF.lintegral_eq_tsum'' w
      _ = ∫⁻ x in F, (∑' g : L, w (g +ᵥ x)) ∂volume :=
            (lintegral_tsum fun g ↦ (hw_meas.comp (measurable_const_vadd g)).aemeasurable).symm
      _ ≤ ∫⁻ _x in F, 1 ∂volume :=
            lintegral_mono fun x ↦ blichfeldt_tsum_weight_le_one hn L hR_pos hR_sq x
      _ = volume F := by simp
      _ = ENNReal.ofReal (covolume L volume) := by
            rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF, measureReal_def,
              ENNReal.ofReal_toReal
                (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top.ne]
  rw [lintegral_parabolicWeight_eq hR_pos] at hlint_le
  have hC_pos : 0 < covolume L volume := covolume_pos L volume
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hreal_le : R ^ n * Real.pi ^ ((n : ℝ) / 2) ≤
      Real.Gamma ((n : ℝ) / 2 + 2) * covolume L volume := by
    have h1 := (div_le_iff₀ hG_pos).mp ((ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp hlint_le)
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrpow := Real.rpow_le_rpow (by positivity) hreal_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) / n)
  rw [Real.mul_rpow (pow_nonneg hR_pos.le n) (Real.rpow_nonneg Real.pi_nonneg _),
    Real.mul_rpow hG_pos.le hC_pos.le,
    ← Real.rpow_natCast R n, ← Real.rpow_mul hR_pos.le, mul_div_cancel₀ _ hn_ne, Real.rpow_two,
    ← Real.rpow_mul Real.pi_nonneg,
    show ((n : ℝ) / 2) * ((2 : ℝ) / n) = 1 by field_simp [hn_ne], Real.rpow_one] at hrpow
  have hlam_sq_eq : R ^ 2 * Real.pi = lam ^ 2 * (Real.pi / 2) := by
    nlinarith [hR_sq, Real.pi_pos]
  rw [hlam_sq_eq] at hrpow
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hC_pos _)]
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ 2 / Real.pi)
  have hcancel : (2 / Real.pi) * (lam ^ 2 * (Real.pi / 2)) = lam ^ 2 := by
    field_simp [Real.pi_pos.ne']
  linarith

/-! ### Explicit Linear Upper Bound $\gamma_n \le n / 8 + 6 / 5$ -/

private def gammaHalfSqUpper : ℕ → ℚ
  | 0 => 1
  | 1 => (9 / 16) * (3927 / 1250)
  | n + 2 => ((n : ℚ) / 2 + 2) ^ 2 * gammaHalfSqUpper n

private lemma gamma_half_add_two_sq_le_upper :
    ∀ n : ℕ, Real.Gamma ((n : ℝ) / 2 + 2) ^ 2 ≤ (gammaHalfSqUpper n : ℝ)
  | 0 => by
    rw [show ((0 : ℕ) : ℝ) / 2 + 2 = ((1 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num [gammaHalfSqUpper]
  | 1 => by
    have h1 : ((1 : ℕ) : ℝ) / 2 + 2 = (3 : ℝ) / 2 + 1 := by norm_num
    have h2 : (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, mul_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    simp only [gammaHalfSqUpper, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
    linarith
  | n + 2 => by
    have hexp : ((n + 2 : ℕ) : ℝ) / 2 + 2 = ((n : ℝ) / 2 + 2) + 1 := by push_cast; ring
    have hpos : (n : ℝ) / 2 + 2 ≠ 0 := by positivity
    rw [hexp, Real.Gamma_add_one hpos, mul_pow]
    have ih := gamma_half_add_two_sq_le_upper n
    simp only [gammaHalfSqUpper, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

private lemma gammaHalfSqUpper_le_small {n : ℕ} (hn1 : 1 ≤ n) (hn33 : n ≤ 33) :
    (gammaHalfSqUpper n : ℝ) ≤ ((157 / 100 : ℝ) * ((n : ℝ) / 8 + 6 / 5)) ^ n := by
  have hq : gammaHalfSqUpper n ≤ ((157 / 100 : ℚ) * ((n : ℚ) / 8 + 6 / 5)) ^ n := by
    interval_cases n <;> simp only [gammaHalfSqUpper] <;> norm_num
  simpa using (Rat.cast_le (K := ℝ)).mpr hq

private noncomputable def quarticBinom (m u : ℝ) : ℝ :=
  1 + m * u + m * (m - 1) / 2 * u ^ 2 + m * (m - 1) * (m - 2) / 6 * u ^ 3 +
    m * (m - 1) * (m - 2) * (m - 3) / 24 * u ^ 4

private lemma quarticBinom_le_one_add_pow (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    quarticBinom (n : ℝ) u ≤ (1 + u) ^ n := by
  induction n with
  | zero =>
    simp [quarticBinom]
  | succ k ih =>
    have hfall : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
      rcases lt_or_ge k 4 with hk4 | hk4
      · interval_cases k <;> norm_num
      · have hk : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk4
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          (by linarith)
    have hstep : quarticBinom ((k + 1 : ℕ) : ℝ) u ≤ (1 + u) * quarticBinom (k : ℝ) u := by
      have hid : (1 + u) * quarticBinom (k : ℝ) u - quarticBinom ((k + 1 : ℕ) : ℝ) u =
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 * u ^ 5 := by
        simp only [quarticBinom, Nat.cast_add, Nat.cast_one]
        ring
      have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 * u ^ 5 :=
        mul_nonneg (div_nonneg hfall (by norm_num)) (pow_nonneg hu 5)
      linarith
    rw [pow_succ']
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma gamma_step_ge_32 {n : ℕ} (hn32 : 32 ≤ n) :
    ((n : ℝ) / 2 + 2) ^ 2 ≤
      (157 / 100 : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) / 8 + 6 / 5) ^ 2 *
        ((((n + 2 : ℕ) : ℝ) / 8 + 6 / 5) / ((n : ℝ) / 8 + 6 / 5)) ^ n := by
  set a : ℝ := (n : ℝ) / 8 + 6 / 5
  have ha_pos : 0 < a := by positivity
  let u : ℝ := (1 / 4 : ℝ) / a
  have hu_nn : 0 ≤ u := by positivity
  have hratio : (((n + 2 : ℕ) : ℝ) / 8 + 6 / 5) / a = 1 + u := by
    have ha2 : ((n + 2 : ℕ) : ℝ) / 8 + 6 / 5 = a + 1 / 4 := by
      simp only [a, Nat.cast_add, Nat.cast_ofNat]; ring
    rw [ha2, add_div, div_self ha_pos.ne']
  rw [hratio]
  have hbinom := quarticBinom_le_one_add_pow n hu_nn
  suffices hpoly : ((n : ℝ) / 2 + 2) ^ 2 ≤
      (157 / 100 : ℝ) ^ 2 * (a + 1 / 4) ^ 2 * quarticBinom (n : ℝ) u by
    have ha2 : ((n + 2 : ℕ) : ℝ) / 8 + 6 / 5 = a + 1 / 4 := by
      simp only [a, Nat.cast_add, Nat.cast_ofNat]; ring
    rw [ha2]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hbinom (by positivity))
  let m : ℝ := (n : ℝ) - 32
  have hm : 0 ≤ m := sub_nonneg.mpr (Nat.cast_le.mpr hn32)
  have hs_pos : 0 < (5 * (n : ℝ) + 48) ^ 4 := by positivity
  have hu_eq : u = 10 / (5 * (n : ℝ) + 48) := by
    simp only [u, a]
    field_simp [show (5 * (n : ℝ) + 48) ≠ 0 by positivity]
    ring
  have ha_eq : a + 1 / 4 = (5 * (n : ℝ) + 58) / 40 := by
    simp only [a]; ring
  have hn_eq : (n : ℝ) = m + 32 := by simp [m]
  have hid : ((157 / 100 : ℝ) ^ 2 * (a + 1 / 4) ^ 2 * quarticBinom (n : ℝ) u -
      ((n : ℝ) / 2 + 2) ^ 2) * (5 * (n : ℝ) + 48) ^ 4 =
      12010231052303 / 31250 +
      184008135373171 / 200000 * m +
      9712621607291 / 80000 * m ^ 2 +
      208100691627 / 32000 * m ^ 3 +
      445105139 / 2560 * m ^ 4 +
      5922741 / 2560 * m ^ 5 +
      12543 / 1024 * m ^ 6 := by
    rw [ha_eq, hu_eq, quarticBinom, hn_eq]
    field_simp [show (5 * (m + 32) + 48) ≠ 0 by positivity]
    ring
  have hprod_nn : 0 ≤ ((157 / 100 : ℝ) ^ 2 * (a + 1 / 4) ^ 2 * quarticBinom (n : ℝ) u -
      ((n : ℝ) / 2 + 2) ^ 2) * (5 * (n : ℝ) + 48) ^ 4 := by
    rw [hid]
    positivity
  have hdiff_nn : 0 ≤ (157 / 100 : ℝ) ^ 2 * (a + 1 / 4) ^ 2 * quarticBinom (n : ℝ) u -
      ((n : ℝ) / 2 + 2) ^ 2 :=
    nonneg_of_mul_nonneg_left hprod_nn hs_pos
  linarith

private lemma gamma_sq_le_pow_rat (n : ℕ) (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) / 2 + 2) ^ 2 ≤ ((157 / 100 : ℝ) * ((n : ℝ) / 8 + 6 / 5)) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases le_or_gt n 33 with hn33 | hn34
    · exact (gamma_half_add_two_sq_le_upper n).trans (gammaHalfSqUpper_le_small hn hn33)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk32 : 32 ≤ k := by omega
      have ihk := ih k (by omega) (by omega)
      have hexp : ((k + 2 : ℕ) : ℝ) / 2 + 2 = ((k : ℝ) / 2 + 2) + 1 := by push_cast; ring
      rw [hexp, Real.Gamma_add_one (by positivity), mul_pow]
      have hstep := gamma_step_ge_32 hk32
      have ha_pos : 0 < (k : ℝ) / 8 + 6 / 5 := by positivity
      have hmul_k : (((((k + 2 : ℕ) : ℝ) / 8 + 6 / 5) / ((k : ℝ) / 8 + 6 / 5)) ^ k) *
          ((157 / 100 : ℝ) * ((k : ℝ) / 8 + 6 / 5)) ^ k =
          ((157 / 100 : ℝ) * (((k + 2 : ℕ) : ℝ) / 8 + 6 / 5)) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp [ha_pos.ne']
      calc ((k : ℝ) / 2 + 2) ^ 2 * Real.Gamma ((k : ℝ) / 2 + 2) ^ 2
          ≤ ((157 / 100 : ℝ) ^ 2 * (((k + 2 : ℕ) : ℝ) / 8 + 6 / 5) ^ 2 *
              ((((k + 2 : ℕ) : ℝ) / 8 + 6 / 5) / ((k : ℝ) / 8 + 6 / 5)) ^ k) *
            ((157 / 100 : ℝ) * ((k : ℝ) / 8 + 6 / 5)) ^ k :=
              mul_le_mul hstep ihk (sq_nonneg _) (by positivity)
        _ = ((157 / 100 : ℝ) * (((k + 2 : ℕ) : ℝ) / 8 + 6 / 5)) ^ (k + 2) := by
              rw [mul_assoc, hmul_k, ← mul_pow, ← pow_add, add_comm 2 k]

/-- **Explicit linear upper bound for Hermite's constant**: for every `n : ℕ`,
$\gamma_n \le n / 8 + 6 / 5$. -/
theorem hermiteConstant_le_div_eight_add_six_fifths (n : ℕ) :
    hermiteConstant n ≤ (n : ℝ) / 8 + 6 / 5 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    norm_num
  · refine (hermiteConstant_le_blichfeldt hn).trans ?_
    have hpi_gt : (157 / 100 : ℝ) < Real.pi / 2 := by
      have h := Real.pi_gt_d2
      linarith
    have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
    have hsq : Real.Gamma ((n : ℝ) / 2 + 2) ^ 2 ≤
        ((Real.pi / 2) * ((n : ℝ) / 8 + 6 / 5)) ^ n := by
      calc Real.Gamma ((n : ℝ) / 2 + 2) ^ 2
          ≤ ((157 / 100 : ℝ) * ((n : ℝ) / 8 + 6 / 5)) ^ n := gamma_sq_le_pow_rat n hn
        _ ≤ ((Real.pi / 2) * ((n : ℝ) / 8 + 6 / 5)) ^ n := by
              gcongr
    have hpow_eq : (Real.Gamma ((n : ℝ) / 2 + 2) ^ ((2 : ℝ) / n)) ^ n =
        Real.Gamma ((n : ℝ) / 2 + 2) ^ 2 := by
      rw [← Real.rpow_natCast (_ ^ ((2 : ℝ) / n)) n, ← Real.rpow_mul hG_pos.le,
        div_mul_cancel₀ 2 (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_two]
    rw [← hpow_eq] at hsq
    have hrpow_le : Real.Gamma ((n : ℝ) / 2 + 2) ^ ((2 : ℝ) / n) ≤
        (Real.pi / 2) * ((n : ℝ) / 8 + 6 / 5) :=
      (pow_le_pow_iff_left₀ (Real.rpow_nonneg hG_pos.le _) (by positivity) hn.ne').mp hsq
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ 2 / Real.pi)
    have hcancel : (2 / Real.pi) * ((Real.pi / 2) * ((n : ℝ) / 8 + 6 / 5)) =
        (n : ℝ) / 8 + 6 / 5 := by
      field_simp [Real.pi_pos.ne']
    linarith

end BlichfeldtBound

/-! ## Four-Dimensional $D_4$ Root-Lattice Witness and Separation -/

section D4Witness

private def d4BasisMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if i = j then 1 else 0)

private lemma det_d4BasisMatrix : d4BasisMatrix.det = 2 := by
  have htri : d4BasisMatrix.BlockTriangular id := by
    intro i j hij
    have hi0 : i ≠ 0 := by
      intro h
      subst h
      exact Nat.not_lt_zero j.val hij
    have hij_ne : i ≠ j := hij.ne'
    simp [d4BasisMatrix, hi0, hij_ne]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
  simp [d4BasisMatrix]

private lemma d4_even_int_sum_sq_ge_two {m : Fin 4 → ℤ} (hm0 : m ≠ 0)
    (heven : ∃ k : ℤ, m 0 + m 1 + m 2 + m 3 = 2 * k) :
    (2 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
  obtain ⟨k, hk⟩ := heven
  have hpos : (1 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
    have hex : ∃ i : Fin 4, m i ≠ 0 := by
      by_contra! hall
      exact hm0 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi_sq : (1 : ℤ) ≤ m i ^ 2 := by
      obtain hlt | hgt := lt_or_gt_of_ne hi <;> nlinarith
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi_sq <;>
      linarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2), sq_nonneg (m 3)]
  by_contra hlt
  set a0 := m 0
  set a1 := m 1
  set a2 := m 2
  set a3 := m 3
  have heq1 : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1 := by omega
  have h0l : -1 ≤ a0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
  have h0u : a0 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
  have h1l : -1 ≤ a1 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3]
  have h1u : a1 ≤ 1 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3]
  have h2l : -1 ≤ a2 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3]
  have h2u : a2 ≤ 1 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3]
  have h3l : -1 ≤ a3 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
  have h3u : a3 ≤ 1 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
  interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> omega

/-- The $D_4$ checkerboard root lattice in $\mathbb{R}^4$ has covolume `2` and minimum nonzero
norm $\sqrt{2}$, establishing $\sqrt{2} \le \gamma_4$. -/
theorem sqrt_two_le_hermiteConstant_four : Real.sqrt 2 ≤ hermiteConstant 4 := by
  have hdet_ne : d4BasisMatrix.det ≠ 0 := by rw [det_d4BasisMatrix]; norm_num
  let L := d4BasisMatrix.euclideanColLattice
  have _ : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice hdet_ne
  have _ : IsZLattice ℝ L := Matrix.isZLattice_euclideanColLattice hdet_ne
  have hcov : covolume L volume = 2 := by
    rw [Matrix.covolume_euclideanColLattice hdet_ne, det_d4BasisMatrix]
    norm_num
  have h4 : 0 < 4 := by decide
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_successiveMin_zero_euclideanUnitBall L h4
  obtain ⟨z, rfl⟩ := Matrix.mem_euclideanColLattice_iff d4BasisMatrix v |>.mp hvL
  let m : Fin 4 → ℤ := ![2 * z 0 + z 1 + z 2 + z 3, z 1, z 2, z 3]
  have hv_coords : ∀ i : Fin 4, (d4BasisMatrix *ᵥ fun j ↦ (z j : ℝ)) i = (m i : ℝ) := by
    intro i
    fin_cases i <;> simp [d4BasisMatrix, m, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hm0 : m ≠ 0 := by
    intro h0
    apply hv0
    ext i
    simp [hv_coords i, h0]
  have heven : ∃ k : ℤ, m 0 + m 1 + m 2 + m 3 = 2 * k :=
    ⟨z 0 + z 1 + z 2 + z 3, by simp [m]; ring⟩
  have hsq_ge_two : (2 : ℝ) ≤ ‖WithLp.toLp 2 (d4BasisMatrix *ᵥ fun j ↦ (z j : ℝ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_four]
    simp only [hv_coords, Real.norm_eq_abs, sq_abs]
    exact_mod_cast d4_even_int_sum_sq_ge_two hm0 heven
  have hlam_sq_ge : 2 ≤
      successiveMin L (ConvexBody.euclideanUnitBall 4) ⟨0, by simp⟩ ^ 2 :=
    hvnorm ▸ hsq_ge_two
  have hherm := successiveMin_zero_sq_le_hermiteConstant_mul_covolume h4 L
  rw [hcov, show (2 : ℝ) / (4 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hherm
  have h2_le : 2 ≤ hermiteConstant 4 * Real.sqrt 2 := hlam_sq_ge.trans hherm
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  nlinarith [Real.sqrt_pos.mpr zero_lt_two]

/-- Blichfeldt's bound in dimension `4` gives $\gamma_4^4 \le 576 / \pi^4 < 6$. -/
theorem hermiteConstant_four_pow_four_lt_six : hermiteConstant 4 ^ 4 < 6 := by
  have h4 : 0 < 4 := by decide
  have hbl := hermiteConstant_le_blichfeldt h4
  have hG4 : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 2) = 6 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 2 = ((3 : ℕ) + 1 : ℝ) by norm_num,
      Real.Gamma_nat_eq_factorial 3]
    norm_num
  rw [hG4, show (2 : ℝ) / (4 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hbl
  have hpow := pow_le_pow_left₀ (hermiteConstant_pos 4).le hbl 4
  have hrhs_eq : ((2 / Real.pi) * Real.sqrt 6) ^ 4 = 576 / Real.pi ^ 4 := by
    have h6 : Real.sqrt 6 ^ 4 = 36 := by
      calc Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
        _ = 36 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [mul_pow, div_pow, h6]
    ring
  rw [hrhs_eq] at hpow
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi4 : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ hpi (by norm_num) (by decide)
  have h576 : (576 : ℝ) / Real.pi ^ 4 < 6 := by
    rw [div_lt_iff₀ (pow_pos Real.pi_pos 4)]
    calc (576 : ℝ) < 6 * (3.14 : ℝ) ^ 4 := by norm_num
      _ < 6 * Real.pi ^ 4 := by gcongr
  exact hpow.trans_lt h576

end D4Witness

end ZLattice
