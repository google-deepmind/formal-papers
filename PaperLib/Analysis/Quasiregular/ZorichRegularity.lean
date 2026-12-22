module

public import PaperLib.Analysis.Quasiregular.Zorich

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Regularity, Openness, Local Lifting, and Quasiregularity of Zorich Maps

This module establishes the analytical and topological regularity properties of spatial Zorich maps
$\mathcal{Z}_h : \mathbb{R}^3 \to \mathbb{R}^3 \setminus \{0\}$ constructed in
`PaperLib.Analysis.Quasiregular.Zorich`: global local Lipschitz regularity, branch-set
characterization of local injectivity, openness via Brouwer invariance of domain and explicit
equator-folding lifts, local Lipschitz right inverses on spherical annulus wedges, almost-everywhere
invertible Fréchet differentiability with uniform linear-dilatation bounds, and analytic
$K_{\mathcal{Z}}(h)$-quasiregularity on $\mathbb{R}^3$.

## Main declarations

- `MeasureTheory.locallyLipschitzOn_zorichMap`, `MeasureTheory.continuous_zorichMap`: local
  Lipschitz regularity and continuity of spatial Zorich maps.
- `MeasureTheory.not_injOn_nhds_of_mem_zorichBranchSet`,
  `MeasureTheory.exists_nhds_injOn_of_notMem_zorichBranchSet`,
  `MeasureTheory.isOpenMap_zorichMap`: branch-set characterization and openness.
- `MeasureTheory.exists_lift_dist_le`: Lipschitz right inverses on upper and lower closed annulus
  wedges.
- `MeasureTheory.zorichMap_ae_fderiv_equiv`, `MeasureTheory.isQuasiregularOn_zorichMap`:
  almost-everywhere invertible Fréchet derivative with uniform dilatation bounds and analytic
  $K_{\mathcal{Z}}(h)$-quasiregularity on $\mathbb{R}^3$.

## References

* Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks, *Interpolating quasiregular power
  mappings*, arXiv:2411.10190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul]
  simpa [mul_comm] using (Even.neg_one_zpow (n := 2 * k) ⟨k, by ring⟩ : (-1 : ℝ) ^ (2 * k) = 1)

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

private lemma neg_one_zpow_add_one (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]

private lemma det_diag_fin3 {T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (d : Fin 3 → ℝ) (hT : ∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), T x i = d i * x i) :
    T.det = d 0 * d 1 * d 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (T (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
    rw [hT, EuclideanSpace.basisFun_apply]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma det_fin3_eq_det3 (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    T.det = det3 (T (EuclideanSpace.single 0 1)) (T (EuclideanSpace.single 1 1))
      (T (EuclideanSpace.single 2 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three, det3_def]
  have hmat : ∀ i j : Fin 3,
      LinearMap.toMatrix b b T i j = (T (EuclideanSpace.single j 1)) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    change (T (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
    rw [EuclideanSpace.basisFun_apply]
  simp only [hmat]
  ring

end Helpers

section ZorichRegularityAndOpenness

variable (h : ZorichBaseMap)

private lemma abs_coord_sub_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private lemma dist_zorichUnit_le (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (zorichUnit h x) (zorichUnit h y) ≤ 2 * h.lipConst * dist x y := by
  have h1D : ∀ (i : Fin 2) (a b : EuclideanSpace ℝ (Fin 3)),
      (∀ j : Fin 3, j ≠ i.castSucc → a j = b j) →
      dist (zorichUnit h a) (zorichUnit h b) ≤ h.lipConst * |a i.castSucc - b i.castSucc| := by
    intro i a b hfix
    have hdist_ab : ∀ p q : EuclideanSpace ℝ (Fin 3),
        (∀ j : Fin 3, j ≠ i.castSucc → p j = q j) → dist p q = |p i.castSucc - q i.castSucc| := by
      intro p q hpq
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin 3, ‖(p - q) j‖ ^ 2 = |p i.castSucc - q i.castSucc| ^ 2 := by
        fin_cases i
        · rw [Fin.sum_univ_three]
          simp [hpq 1 (by decide), hpq 2 (by decide), Real.norm_eq_abs]
        · rw [Fin.sum_univ_three]
          simp [hpq 0 (by decide), hpq 2 (by decide), Real.norm_eq_abs]
      rw [hsum, Real.sqrt_sq (abs_nonneg _)]
    have hbeam : ∀ p q : EuclideanSpace ℝ (Fin 3),
        (∀ j : Fin 3, j ≠ i.castSucc → p j = q j) →
        (∃ k : ℤ, p i.castSucc ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) ∧
          q i.castSucc ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)) →
        dist (zorichUnit h p) (zorichUnit h q) ≤ h.lipConst * |p i.castSucc - q i.castSucc| := by
      intro p q hpq ⟨k, hp, hq⟩
      have heq_u : ∀ w : EuclideanSpace ℝ (Fin 3),
          w i.castSucc ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) →
          zorichUnit h w = WithLp.toLp 2 ![h (zorichFold2D w) 0, h (zorichFold2D w) 1,
            (-1 : ℝ) ^ (if i = 0 then k + zorichBeamIdx (w 1) else zorichBeamIdx (w 0) + k) *
              h (zorichFold2D w) 2] := fun w hw ↦ by
        fin_cases i
        · simpa using zorichUnit_of_mem_beam h hw
            ⟨(zorichBeamIdx_bounds (w 1)).1, (zorichBeamIdx_bounds (w 1)).2.le⟩
        · simpa using zorichUnit_of_mem_beam h
            ⟨(zorichBeamIdx_bounds (w 0)).1, (zorichBeamIdx_bounds (w 0)).2.le⟩ hw
      have hsign : (if i = 0 then k + zorichBeamIdx (p 1) else zorichBeamIdx (p 0) + k) =
          (if i = 0 then k + zorichBeamIdx (q 1) else zorichBeamIdx (q 0) + k) := by
        fin_cases i
        · simp [hpq 1 (by decide)]
        · simp [hpq 0 (by decide)]
      have hd : dist (zorichUnit h p) (zorichUnit h q) =
          dist (h (zorichFold2D p)) (h (zorichFold2D q)) := by
        rw [heq_u p hp, heq_u q hq, hsign, dist_eq_norm, dist_eq_norm]
        set s := (-1 : ℝ) ^ (if i = 0 then k + zorichBeamIdx (q 1) else zorichBeamIdx (q 0) + k)
        have hsq : ‖(WithLp.toLp 2 ![h (zorichFold2D p) 0, h (zorichFold2D p) 1,
              s * h (zorichFold2D p) 2] : EuclideanSpace ℝ (Fin 3)) -
            WithLp.toLp 2 ![h (zorichFold2D q) 0, h (zorichFold2D q) 1,
              s * h (zorichFold2D q) 2]‖ ^ 2 =
            ‖h (zorichFold2D p) - h (zorichFold2D q)‖ ^ 2 := by
          rw [norm_sq_fin3, norm_sq_fin3]
          change (h (zorichFold2D p) 0 - h (zorichFold2D q) 0) ^ 2 +
              (h (zorichFold2D p) 1 - h (zorichFold2D q) 1) ^ 2 +
              (s * h (zorichFold2D p) 2 - s * h (zorichFold2D q) 2) ^ 2 = _
          rw [← mul_sub, mul_pow, neg_one_zpow_sq, one_mul]; rfl
        nlinarith [norm_nonneg ((WithLp.toLp 2 ![h (zorichFold2D p) 0, h (zorichFold2D p) 1,
            s * h (zorichFold2D p) 2] : EuclideanSpace ℝ (Fin 3)) -
          WithLp.toLp 2 ![h (zorichFold2D q) 0, h (zorichFold2D q) 1, s * h (zorichFold2D q) 2]),
          norm_nonneg (h (zorichFold2D p) - h (zorichFold2D q))]
      rw [hd, ← hdist_ab p q hpq]
      exact ((h.biLipschitz _ (zorichFold2D_mem p) _ (zorichFold2D_mem q)).2).trans
        (mul_le_mul_of_nonneg_left (dist_zorichFold2D_le p q) h.lipConst_pos.le)
    have hord : ∀ p q : EuclideanSpace ℝ (Fin 3),
        (∀ j : Fin 3, j ≠ i.castSucc → p j = q j) → p i.castSucc ≤ q i.castSucc →
        dist (zorichUnit h p) (zorichUnit h q) ≤ h.lipConst * (q i.castSucc - p i.castSucc) := by
      intro p q hpq hle
      have hkm : zorichBeamIdx (p i.castSucc) ≤ zorichBeamIdx (q i.castSucc) :=
        Int.floor_mono (by linarith)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkm)
      have hdiff : zorichBeamIdx (q i.castSucc) = zorichBeamIdx (p i.castSucc) + n := by omega
      clear hkm hn
      induction n generalizing p with
      | zero =>
        have hk : zorichBeamIdx (q i.castSucc) = zorichBeamIdx (p i.castSucc) := by omega
        have hb := hbeam p q hpq ⟨zorichBeamIdx (p i.castSucc),
          ⟨(zorichBeamIdx_bounds _).1, (zorichBeamIdx_bounds _).2.le⟩,
          ⟨hk ▸ (zorichBeamIdx_bounds _).1, hk ▸ (zorichBeamIdx_bounds _).2.le⟩⟩
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hb
      | succ n ih =>
        set k := zorichBeamIdx (p i.castSucc); set c : ℝ := 2 * (k : ℝ) + 1
        let m : EuclideanSpace ℝ (Fin 3) :=
          WithLp.toLp 2 fun j : Fin 3 ↦ if j = i.castSucc then c else q j
        have hmi : m i.castSucc = c := by simp [m]
        have hpc : p i.castSucc ≤ c := (zorichBeamIdx_bounds _).2.le
        have hcq : c ≤ q i.castSucc := by
          have hk1 : ((k + 1 : ℤ) : ℝ) ≤ (zorichBeamIdx (q i.castSucc) : ℝ) := by
            exact_mod_cast (by omega : k + 1 ≤ zorichBeamIdx (q i.castSucc))
          push_cast at hk1; linarith [(zorichBeamIdx_bounds (q i.castSucc)).1]
        have hidx_c : zorichBeamIdx (m i.castSucc) = k + 1 := by
          rw [hmi, zorichBeamIdx_def, show (c + 1) / 2 = ((k + 1 : ℤ) : ℝ) by simp [c]; ring,
            Int.floor_intCast]
        have hd1 := hbeam p m (fun j hj ↦ by simp [m, hj, hpq j hj])
          ⟨k, ⟨(zorichBeamIdx_bounds _).1, hpc⟩, ⟨by rw [hmi]; linarith, by rw [hmi]⟩⟩
        rw [hmi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpc)] at hd1
        have hd2 := ih m (fun j hj ↦ by simp [m, hj]) (hmi.symm ▸ hcq) (by omega)
        rw [hmi] at hd2
        exact (dist_triangle _ (zorichUnit h m) _).trans
          ((add_le_add hd1 hd2).trans_eq (by ring))
    rcases le_total (a i.castSucc) (b i.castSucc) with hab | hba
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hord a b hfix hab
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hord b a (fun j hj ↦ (hfix j hj).symm) hba
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, x 1, x 2]
  have hd0 : dist (zorichUnit h x) (zorichUnit h z) ≤ h.lipConst * |x 0 - y 0| := by
    simpa [z] using h1D 0 x z (fun j hj ↦ by fin_cases j <;> simp [z] at hj ⊢)
  have hd1 : dist (zorichUnit h z) (zorichUnit h y) ≤ h.lipConst * |x 1 - y 1| := by
    rw [show zorichUnit h z = zorichUnit h (WithLp.toLp 2 ![y 0, x 1, y 2]) by
      simp [zorichUnit_def, zorichFold2D_def, zorichParity_def, z]]
    simpa using h1D 1 (WithLp.toLp 2 ![y 0, x 1, y 2]) y
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
  calc dist (zorichUnit h x) (zorichUnit h y)
      ≤ dist (zorichUnit h x) (zorichUnit h z) + dist (zorichUnit h z) (zorichUnit h y) :=
        dist_triangle _ _ _
    _ ≤ h.lipConst * |x 0 - y 0| + h.lipConst * |x 1 - y 1| := add_le_add hd0 hd1
    _ ≤ h.lipConst * dist x y + h.lipConst * dist x y :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_coord_sub_le_dist x y 0) h.lipConst_pos.le)
          (mul_le_mul_of_nonneg_left (abs_coord_sub_le_dist x y 1) h.lipConst_pos.le)
    _ = 2 * h.lipConst * dist x y := by ring

private lemma dist_zorichMap_le_of_z_le {B : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 ≤ B) (hy : y 2 ≤ B) :
    dist (zorichMap h x) (zorichMap h y) ≤
      Real.exp B * (1 + 2 * h.lipConst) * dist x y := by
  have hexp_lip : |Real.exp (x 2) - Real.exp (y 2)| ≤ Real.exp B * |x 2 - y 2| := by
    let C : ℝ≥0 := ⟨Real.exp B, (Real.exp_pos B).le⟩
    have hmv : LipschitzOnWith C Real.exp (Iic B) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ Real.differentiableAt_exp) (fun t ht ↦ ?_) (convex_Iic B)
      rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht
    have hdist := hmv.dist_le_mul (x 2) hx (y 2) hy
    rwa [Real.dist_eq, Real.dist_eq] at hdist
  rw [dist_eq_norm, zorichMap_eq_exp_smul_unit, zorichMap_eq_exp_smul_unit,
    show Real.exp (x 2) • zorichUnit h x - Real.exp (y 2) • zorichUnit h y =
      (Real.exp (x 2) - Real.exp (y 2)) • zorichUnit h x +
        Real.exp (y 2) • (zorichUnit h x - zorichUnit h y) by rw [sub_smul, smul_sub]; abel]
  calc ‖(Real.exp (x 2) - Real.exp (y 2)) • zorichUnit h x +
          Real.exp (y 2) • (zorichUnit h x - zorichUnit h y)‖
      ≤ ‖(Real.exp (x 2) - Real.exp (y 2)) • zorichUnit h x‖ +
          ‖Real.exp (y 2) • (zorichUnit h x - zorichUnit h y)‖ := norm_add_le _ _
    _ = |Real.exp (x 2) - Real.exp (y 2)| +
          Real.exp (y 2) * dist (zorichUnit h x) (zorichUnit h y) := by
        rw [norm_smul, norm_zorichUnit, mul_one, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), dist_eq_norm]
    _ ≤ Real.exp B * dist x y + Real.exp B * (2 * h.lipConst * dist x y) :=
        add_le_add (hexp_lip.trans (mul_le_mul_of_nonneg_left (abs_coord_sub_le_dist x y 2)
          (Real.exp_pos B).le))
          (mul_le_mul (Real.exp_le_exp.mpr hy) (dist_zorichUnit_le h x y) dist_nonneg
            (Real.exp_pos B).le)
    _ = Real.exp B * (1 + 2 * h.lipConst) * dist x y := by ring

/-- Every Zorich map is locally Lipschitz on $\mathbb{R}^3$. -/
theorem locallyLipschitzOn_zorichMap : LocallyLipschitzOn univ (zorichMap h) := by
  intro x _
  let B := x 2 + 1
  refine ⟨⟨Real.exp B * (1 + 2 * h.lipConst),
    mul_nonneg (Real.exp_pos B).le (by linarith [h.lipConst_pos])⟩, ball x 1,
    nhdsWithin_le_nhds (ball_mem_nhds x one_pos),
    lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
  have hbnd : ∀ w ∈ ball x 1, w 2 ≤ B := fun w hw ↦ by
    linarith [(abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist w x 2) (mem_ball.mp hw))).2]
  exact dist_zorichMap_le_of_z_le h (hbnd a ha) (hbnd b hb)

/-- Every Zorich map is continuous on $\mathbb{R}^3$. -/
theorem continuous_zorichMap : Continuous (zorichMap h) :=
  continuousOn_univ.mp (locallyLipschitzOn_zorichMap h).continuousOn

/-- At every point of `zorichBranchSet`, `zorichMap h` fails to be locally injective. -/
theorem not_injOn_nhds_of_mem_zorichBranchSet {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ zorichBranchSet) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 x) :
    ¬ InjOn (zorichMap h) U := by
  rcases hx with ⟨⟨m, hm, hx0⟩, ⟨n, hn, hx1⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let y : EuclideanSpace ℝ (Fin 3) := x + WithLp.toLp 2 ![r / 2, 0, 0]
  let z : EuclideanSpace ℝ (Fin 3) := (zorichReflect 0 m * zorichReflect 1 n) y
  have hy_ball : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖(WithLp.toLp 2 ![r / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (r / 2) ^ 2 := by
      rw [norm_sq_fin3]; simp
    have hnorm : ‖(WithLp.toLp 2 ![r / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = r / 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![r / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))]
    rw [hnorm]; linarith
  have hfix : (zorichReflect 0 m * zorichReflect 1 n) x = x := by
    ext j; fin_cases j <;> simp [AffineIsometryEquiv.coe_mul, hx0, hx1] <;> ring
  have hz_ball : z ∈ ball x r := by
    rw [mem_ball, ← hfix, AffineIsometryEquiv.dist_map]
    exact mem_ball.mp hy_ball
  have hyz_ne : y ≠ z := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp only [y, z, AffineIsometryEquiv.coe_mul, Function.comp_apply, zorichReflect_apply,
      Fin.castSucc_zero, show (0 : Fin 3) ≠ Fin.castSucc 1 by decide, ↓reduceIte,
      PiLp.add_apply, Matrix.cons_val_zero, hx0] at h0
    linarith
  exact fun hinj ↦ hyz_ne (hinj (hball hy_ball) (hball hz_ball)
    (zorichMap_comp_zorichGroup h (mem_zorichGroup_mul_reflect hm hn) y).symm)

private lemma zorichGroup_coord_mod_two
    {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup) :
    ∃ a₀ a₁ : ℤ,
      (Even a₀ ∧ Even a₁ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
        R x 0 = x 0 + 2 * (a₀ : ℝ) ∧ R x 1 = x 1 + 2 * (a₁ : ℝ)) ∨
      (Odd a₀ ∧ Odd a₁ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
        R x 0 = -x 0 + 2 * (a₀ : ℝ) ∧ R x 1 = -x 1 + 2 * (a₁ : ℝ)) := by
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  induction hR using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨i, j, m, n, ⟨km, rfl⟩, ⟨kn, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · refine ⟨2 * (km - kn), 0, .inl ⟨⟨km - kn, by ring⟩, hev0, fun x ↦ ⟨?_, ?_⟩⟩⟩
      · simp [AffineIsometryEquiv.coe_mul]; ring
      · simp [AffineIsometryEquiv.coe_mul]
    · refine ⟨2 * km + 1, 2 * kn + 1, .inr ⟨⟨km, rfl⟩, ⟨kn, rfl⟩, fun x ↦ ⟨?_, ?_⟩⟩⟩ <;>
        (simp [AffineIsometryEquiv.coe_mul]; ring)
    · refine ⟨2 * kn + 1, 2 * km + 1, .inr ⟨⟨kn, rfl⟩, ⟨km, rfl⟩, fun x ↦ ⟨?_, ?_⟩⟩⟩ <;>
        (simp [AffineIsometryEquiv.coe_mul]; ring)
    · refine ⟨0, 2 * (km - kn), .inl ⟨hev0, ⟨km - kn, by ring⟩, fun x ↦ ⟨?_, ?_⟩⟩⟩
      · simp [AffineIsometryEquiv.coe_mul]
      · simp [AffineIsometryEquiv.coe_mul]; ring
  | one => exact ⟨0, 0, .inl ⟨hev0, hev0, fun x ↦ by simp⟩⟩
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₀, a₁, ⟨ha₀, ha₁, h₁⟩ | ⟨ha₀, ha₁, h₁⟩⟩ <;>
      rcases ih₂ with ⟨b₀, b₁, ⟨hb₀, hb₁, h₂⟩ | ⟨hb₀, hb₁, h₂⟩⟩
    · refine ⟨a₀ + b₀, a₁ + b₁, .inl ⟨ha₀.add hb₀, ha₁.add hb₁, fun x ↦ ⟨?_, ?_⟩⟩⟩ <;>
        (simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, (h₁ _).1, (h₁ _).2,
          (h₂ _).1, (h₂ _).2]; push_cast; ring)
    · refine ⟨a₀ + b₀, a₁ + b₁, .inr ⟨ha₀.add_odd hb₀, ha₁.add_odd hb₁, fun x ↦ ⟨?_, ?_⟩⟩⟩ <;>
        (simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, (h₁ _).1, (h₁ _).2,
          (h₂ _).1, (h₂ _).2]; push_cast; ring)
    · refine ⟨a₀ - b₀, a₁ - b₁, .inr ⟨ha₀.sub_even hb₀, ha₁.sub_even hb₁, fun x ↦ ⟨?_, ?_⟩⟩⟩ <;>
        (simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, (h₁ _).1, (h₁ _).2,
          (h₂ _).1, (h₂ _).2]; push_cast; ring)
    · refine ⟨a₀ - b₀, a₁ - b₁, .inl ⟨ha₀.sub_odd hb₀, ha₁.sub_odd hb₁, fun x ↦ ⟨?_, ?_⟩⟩⟩ <;>
        (simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, (h₁ _).1, (h₁ _).2,
          (h₂ _).1, (h₂ _).2]; push_cast; ring)
  | inv R _ ih =>
    rcases ih with ⟨a₀, a₁, ⟨⟨p₀, rfl⟩, ⟨p₁, rfl⟩, hR_eq⟩ | ⟨ha₀, ha₁, hR_eq⟩⟩
    · refine ⟨-(p₀ + p₀), -(p₁ + p₁), .inl ⟨⟨-p₀, by ring⟩, ⟨-p₁, by ring⟩, fun x ↦ ?_⟩⟩
      obtain ⟨h0, h1⟩ := hR_eq (R⁻¹ x)
      have h0' : x 0 = (R⁻¹ x) 0 + 2 * ((p₀ + p₀ : ℤ) : ℝ) := by
        simpa [AffineIsometryEquiv.coe_inv] using h0
      have h1' : x 1 = (R⁻¹ x) 1 + 2 * ((p₁ + p₁ : ℤ) : ℝ) := by
        simpa [AffineIsometryEquiv.coe_inv] using h1
      exact ⟨by push_cast at h0' ⊢; linarith, by push_cast at h1' ⊢; linarith⟩
    · refine ⟨a₀, a₁, .inr ⟨ha₀, ha₁, fun x ↦ ?_⟩⟩
      obtain ⟨h0, h1⟩ := hR_eq (R⁻¹ x)
      have h0' : x 0 = -(R⁻¹ x) 0 + 2 * (a₀ : ℝ) := by simpa [AffineIsometryEquiv.coe_inv] using h0
      have h1' : x 1 = -(R⁻¹ x) 1 + 2 * (a₁ : ℝ) := by simpa [AffineIsometryEquiv.coe_inv] using h1
      exact ⟨by linarith, by linarith⟩

/-- Every point outside `zorichBranchSet` admits an open neighborhood on which `zorichMap h` is
injective. -/
theorem exists_nhds_injOn_of_notMem_zorichBranchSet {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ zorichBranchSet) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ x ∈ U ∧ InjOn (zorichMap h) U := by
  have hnot_odd : ∀ t : ℝ, (¬ ∃ m : ℤ, Odd m ∧ t = m) →
      ∃ δ > 0, ∀ a b : ℝ, |a - t| < δ → |b - t| < δ → ∀ m : ℤ, Odd m → a + b ≠ 2 * (m : ℝ) := by
    intro t ht
    set k := ⌊(t - 1) / 2⌋
    have hk1 : (k : ℝ) ≤ (t - 1) / 2 := Int.floor_le _
    have hk2 : (t - 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : 2 * (k : ℝ) + 1 < t :=
      lt_of_le_of_ne (by linarith) fun heq ↦ ht ⟨2 * k + 1, ⟨k, rfl⟩, by push_cast; linarith⟩
    have hhi : t < 2 * (k : ℝ) + 3 := by linarith
    set δ := min ((t - (2 * (k : ℝ) + 1)) / 2) ((2 * (k : ℝ) + 3 - t) / 2)
    refine ⟨δ, lt_min (by linarith) (by linarith), fun a b ha hb m ⟨qm, hqm⟩ hab ↦ ?_⟩
    subst hqm
    have ha1 := abs_lt.mp (lt_of_lt_of_le ha (min_le_left _ _))
    have hb1 := abs_lt.mp (lt_of_lt_of_le hb (min_le_left _ _))
    have ha2 := abs_lt.mp (lt_of_lt_of_le ha (min_le_right _ _))
    have hb2 := abs_lt.mp (lt_of_lt_of_le hb (min_le_right _ _))
    push_cast at hab
    have hqm1 : k < qm := by exact_mod_cast (by linarith : (k : ℝ) < (qm : ℝ))
    have hqm2 : qm < k + 1 := by exact_mod_cast (by linarith : (qm : ℝ) < (k : ℝ) + 1)
    omega
  have hinj_coord : ∀ (i : Fin 2), (¬ ∃ m : ℤ, Odd m ∧ x i.castSucc = m) →
      ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ x ∈ U ∧ InjOn (zorichMap h) U := by
    intro i hi_not
    obtain ⟨δ, hδ, hδ_prop⟩ := hnot_odd (x i.castSucc) hi_not
    let r := min δ 1
    have hr : 0 < r := lt_min hδ zero_lt_one
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr, fun y hy z hz hyz ↦ ?_⟩
    obtain ⟨R, hR, rfl⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp hyz
    have hcoord_lt : ∀ (w : EuclideanSpace ℝ (Fin 3)) (j : Fin 3), w ∈ ball x r →
        |w j - x j| < r := fun w j hw ↦
      lt_of_le_of_lt (abs_coord_sub_le_dist w x j) (mem_ball.mp hw)
    rcases zorichGroup_coord_mod_two hR with ⟨a₀, a₁, ⟨_, _, htr⟩ | ⟨ha₀, ha₁, href⟩⟩
    · have hzero : ∀ (j : Fin 3) (a : ℤ), (R z) j = z j + 2 * (a : ℝ) → a = 0 := fun j a hja ↦ by
        have hyj := abs_lt.mp (lt_of_lt_of_le (hcoord_lt (R z) j hy) (min_le_right _ _))
        have hzj := abs_lt.mp (lt_of_lt_of_le (hcoord_lt z j hz) (min_le_right _ _))
        have h2a : |2 * (a : ℝ)| < 2 := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2a
        have ha_int := abs_lt.mp (by exact_mod_cast (by linarith : |(a : ℝ)| < 1) : |a| < 1)
        omega
      ext j; fin_cases j
      · simp [(htr z).1, hzero 0 a₀ (htr z).1]
      · simp [(htr z).2, hzero 1 a₁ (htr z).2]
      · exact zorichGroup_third_eq hR z
    · exfalso
      fin_cases i
      · exact hδ_prop ((R z) 0) (z 0)
          (lt_of_lt_of_le (hcoord_lt (R z) 0 hy) (min_le_left _ _))
          (lt_of_lt_of_le (hcoord_lt z 0 hz) (min_le_left _ _)) a₀ ha₀
          (by linarith [(href z).1])
      · exact hδ_prop ((R z) 1) (z 1)
          (lt_of_lt_of_le (hcoord_lt (R z) 1 hy) (min_le_left _ _))
          (lt_of_lt_of_le (hcoord_lt z 1 hz) (min_le_left _ _)) a₁ ha₁
          (by linarith [(href z).2])
  by_cases h0 : ∃ m : ℤ, Odd m ∧ x 0 = m
  · exact hinj_coord 1 fun h1 ↦ hx ⟨h0, h1⟩
  · exact hinj_coord 0 h0

private lemma exists_preimage_near_odd {p : ℤ} (hp : Odd p) {v : ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hdv : |v - zorichFold1D (p : ℝ)| < 2) (b : Bool) :
    ∃ a : ℝ, |a - (p : ℝ)| = |v - zorichFold1D (p : ℝ)| ∧ zorichFold1D a = v ∧
      (v ≠ zorichFold1D (p : ℝ) →
        zorichBeamIdx a = (p - 1) / 2 + if b then 1 else 0) := by
  obtain ⟨qp, rfl⟩ := hp
  have hfp : zorichFold1D ((2 * qp + 1 : ℤ) : ℝ) = (-1 : ℝ) ^ qp := by
    rw [zorichFold1D_of_mem_Icc (k := qp) ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring
  rw [hfp] at hdv ⊢
  set d := |v - (-1 : ℝ) ^ qp|
  have hv_eq : v = (-1 : ℝ) ^ qp * (1 - d) := by
    rcases Int.emod_two_eq_zero_or_one qp with hq | hq
    · have hp1 : (-1 : ℝ) ^ qp = 1 := Even.neg_one_zpow ⟨qp / 2, by omega⟩
      have hd1 : d = 1 - v := by
        simp only [d, hp1]; rw [abs_of_nonpos (by linarith [hv.2])]; ring
      rw [hp1, hd1]; ring
    · have hp1 : (-1 : ℝ) ^ qp = -1 := Odd.neg_one_zpow ⟨qp / 2, by omega⟩
      have hd1 : d = v + 1 := by
        simp only [d, hp1, sub_neg_eq_add]; rw [abs_of_nonneg (by linarith [hv.1])]
      rw [hp1, hd1]; ring
  have hd_nonneg : 0 ≤ d := abs_nonneg _
  rw [show (2 * qp + 1 - 1) / 2 = qp by omega]
  cases b with
  | false =>
    refine ⟨((2 * qp + 1 : ℤ) : ℝ) - d,
      by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd_nonneg], ?_, fun hne ↦ ?_⟩
    · rw [zorichFold1D_of_mem_Icc (k := qp) ⟨by push_cast; linarith, by push_cast; linarith⟩,
        hv_eq]
      push_cast; ring
    · have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  | true =>
    refine ⟨((2 * qp + 1 : ℤ) : ℝ) + d,
      by rw [add_sub_cancel_left, abs_of_nonneg hd_nonneg], ?_, fun _ ↦ ?_⟩
    · rw [zorichFold1D_of_mem_Icc (k := qp + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩,
        neg_one_zpow_add_one, hv_eq]
      push_cast; ring
    · simp only [↓reduceIte]
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Every Zorich map is an open mapping $\mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem isOpenMap_zorichMap : IsOpenMap (zorichMap h) := by
  rw [isOpenMap_iff_nhds_le]
  intro x s hs
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hs
  by_cases hxB : x ∈ zorichBranchSet
  · rcases hxB with ⟨⟨m, hm, hx0⟩, ⟨n, hn, hx1⟩⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    let δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
    set u₀ := zorichFold2D x
    have hu₀0 : u₀ 0 = zorichFold1D (m : ℝ) := by simp [u₀, zorichFold2D_def, hx0]
    have hu₀1 : u₀ 1 = zorichFold1D (n : ℝ) := by simp [u₀, zorichFold2D_def, hx1]
    have hfold_odd_abs : ∀ {p : ℤ}, Odd p → |zorichFold1D (p : ℝ)| = 1 := fun {p} ⟨qp, hqp⟩ ↦ by
      subst hqp
      rw [zorichFold1D_of_mem_Icc (k := qp) ⟨by push_cast; linarith, by push_cast; linarith⟩]
      have : ((2 * qp + 1 : ℤ) : ℝ) - 2 * (qp : ℝ) = 1 := by push_cast; ring
      rw [this, mul_one, abs_neg_one_zpow]
    have hmax₀ : max |u₀ 0| |u₀ 1| = 1 := by
      rw [hu₀0, hu₀1, hfold_odd_abs hm, hfold_odd_abs hn, max_self]
    have hz₀ : (h u₀) 2 = 0 := (h.equator_iff u₀ (zorichFold2D_mem x)).mpr hmax₀
    have hw₀ : zorichUnit h x = h u₀ := by ext j; fin_cases j <;> simp [zorichUnit_def, u₀, hz₀]
    let y₀ := zorichMap h x
    have hy₀_ne : y₀ ≠ 0 := zorichMap_ne_zero h x
    have hny₀ : ‖y₀‖ = Real.exp (x 2) := norm_zorichMap h x
    have hunit_y₀ : ‖y₀‖⁻¹ • y₀ = h u₀ := by
      rw [hny₀]; change (Real.exp (x 2))⁻¹ • (Real.exp (x 2) • zorichUnit h x) = h u₀
      rw [inv_smul_smul₀ (Real.exp_pos _).ne', hw₀]
    let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
      WithLp.toLp 2 ![(‖y‖⁻¹ • y) 0, (‖y‖⁻¹ • y) 1, |(‖y‖⁻¹ • y) 2|]
    have hφ_mem : ∀ {y : EuclideanSpace ℝ (Fin 3)}, y ≠ 0 → φ y ∈ upperHemisphere := fun {y} hy ↦ by
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hn1 : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hny, inv_mul_cancel₀ hny.ne']
      refine ⟨?_, abs_nonneg _⟩
      have hsq : ‖φ y‖ ^ 2 = 1 := by
        rw [norm_sq_fin3]; change (‖y‖⁻¹ • y) 0 ^ 2 + (‖y‖⁻¹ • y) 1 ^ 2 + |(‖y‖⁻¹ • y) 2| ^ 2 = 1
        rw [sq_abs, ← norm_sq_fin3, hn1, one_pow]
      nlinarith [norm_nonneg (φ y)]
    have hφ_y₀ : φ y₀ = h u₀ := by
      ext j; fin_cases j
      · simpa [φ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hunit_y₀
      · simpa [φ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hunit_y₀
      · have h2 : (‖y₀‖⁻¹ • y₀) 2 = 0 := by
          rw [congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hunit_y₀, hz₀]
        change |(‖y₀‖⁻¹ • y₀) 2| = (h u₀) 2
        rw [h2, hz₀, abs_zero]
    have hφ_cont : ContinuousAt φ y₀ := by
      have hsc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹ • y) y₀ :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy₀_ne)).smul continuousAt_id
      have hc0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖⁻¹ • y) 0) y₀ :=
        (EuclideanSpace.proj 0).continuous.continuousAt.comp hsc
      have hc1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖⁻¹ • y) 1) y₀ :=
        (EuclideanSpace.proj 1).continuous.continuousAt.comp hsc
      have hc2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ |(‖y‖⁻¹ • y) 2|) y₀ :=
        continuous_abs.continuousAt.comp ((EuclideanSpace.proj 2).continuous.continuousAt.comp hsc)
      have heq_φ : φ = fun y ↦
          ((‖y‖⁻¹ • y) 0) • EuclideanSpace.single 0 1 +
          ((‖y‖⁻¹ • y) 1) • EuclideanSpace.single 1 1 +
          |(‖y‖⁻¹ • y) 2| • EuclideanSpace.single 2 1 := by
        ext y j; fin_cases j <;> simp [φ]
      rw [heq_φ]
      exact ((hc0.smul continuousAt_const).add (hc1.smul continuousAt_const)).add
        (hc2.smul continuousAt_const)
    have hcomp_cont : ContinuousAt (fun y ↦ h.invFun (φ y)) y₀ :=
      (h.continuousOn_invFun.continuousWithinAt (hφ_mem hy₀_ne)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hφ_cont,
          eventually_of_mem (isOpen_ne.mem_nhds hy₀_ne) fun _ hy ↦ hφ_mem hy⟩)
    have hcomp_y₀ : h.invFun (φ y₀) = u₀ := by rw [hφ_y₀, h.invFun_left (zorichFold2D_mem x)]
    have hlog_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.log ‖y‖) y₀ :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hy₀_ne)).comp continuous_norm.continuousAt
    have hV₁ : ∀ᶠ y in 𝓝 y₀, y ≠ 0 := isOpen_ne.mem_nhds hy₀_ne
    have hV₂ : ∀ᶠ y in 𝓝 y₀, dist (h.invFun (φ y)) u₀ < δ / 2 := by
      simpa only [mem_preimage, mem_ball, hcomp_y₀] using
        hcomp_cont.eventually (ball_mem_nhds (h.invFun (φ y₀)) (half_pos hδ))
    have hV₃ : ∀ᶠ y in 𝓝 y₀, |Real.log ‖y‖ - x 2| < δ / 2 := by
      have hlog_y₀ : Real.log ‖y₀‖ = x 2 := by rw [hny₀, Real.log_exp]
      simpa only [mem_preimage, mem_ball, Real.dist_eq, hlog_y₀] using
        hlog_cont.eventually (ball_mem_nhds (Real.log ‖y₀‖) (half_pos hδ))
    refine Filter.mem_of_superset (hV₁.and (hV₂.and hV₃)) ?_
    rintro y ⟨hy_ne, hy_u, hy_t⟩
    set u := h.invFun (φ y)
    have hu_sq : u ∈ zorichSquare := h.invFun_mem (hφ_mem hy_ne)
    have hφ_eq : h u = φ y := h.invFun_right (hφ_mem hy_ne)
    have hdu0 : |u 0 - zorichFold1D (m : ℝ)| < δ / 2 :=
      hu₀0 ▸ lt_of_le_of_lt (abs_coord_sub_le_dist u u₀ 0) hy_u
    have hdu1 : |u 1 - zorichFold1D (n : ℝ)| < δ / 2 :=
      hu₀1 ▸ lt_of_le_of_lt (abs_coord_sub_le_dist u u₀ 1) hy_u
    have hδ_lt2 : δ / 2 < 2 := by have : δ ≤ 1 := min_le_right _ _; linarith
    set basePar : ℤ := (m - 1) / 2 + (n - 1) / 2
    let wantNeg : Bool := decide (y 2 < 0)
    let baseNeg : Bool := decide ((-1 : ℝ) ^ basePar < 0)
    let b₀ : Bool := xor wantNeg baseNeg
    obtain ⟨a₀, ha₀_dist, ha₀_fold, ha₀_idx⟩ :=
      exists_preimage_near_odd hm hu_sq.1 (hdu0.trans hδ_lt2) b₀
    obtain ⟨a₁, ha₁_dist, ha₁_fold, ha₁_idx⟩ :=
      exists_preimage_near_odd hn hu_sq.2 (hdu1.trans hδ_lt2) false
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a₀, a₁, Real.log ‖y‖]
    have hp_ball : p ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖p - x‖ ^ 2 < r ^ 2 := by
        rw [norm_sq_fin3]
        have h0_lt : (a₀ - x 0) ^ 2 < (δ / 2) ^ 2 := by
          rw [← sq_abs, hx0, ha₀_dist]; exact pow_lt_pow_left₀ hdu0 (abs_nonneg _) (by norm_num)
        have h1_lt : (a₁ - x 1) ^ 2 < (δ / 2) ^ 2 := by
          rw [← sq_abs, hx1, ha₁_dist]; exact pow_lt_pow_left₀ hdu1 (abs_nonneg _) (by norm_num)
        have h2_lt : (Real.log ‖y‖ - x 2) ^ 2 < (δ / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_lt_pow_left₀ hy_t (abs_nonneg _) (by norm_num)
        have hδr : δ ≤ r / 2 := min_le_left _ _
        change (a₀ - x 0) ^ 2 + (a₁ - x 1) ^ 2 + (Real.log ‖y‖ - x 2) ^ 2 < r ^ 2
        nlinarith
      nlinarith [norm_nonneg (p - x)]
    have hZp : zorichMap h p = y := by
      have hfold_p : zorichFold2D p = u := by
        ext j; fin_cases j <;> simp [p, zorichFold2D_def, ha₀_fold, ha₁_fold]
      have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      rw [zorichMap_def, hfold_p, show p 2 = Real.log ‖y‖ from rfl, Real.exp_log hny_pos, hφ_eq]
      ext j; fin_cases j
      · simp [φ, mul_inv_cancel_left₀ hny_pos.ne']
      · simp [φ, mul_inv_cancel_left₀ hny_pos.ne']
      · change ‖y‖ * (zorichParity p * |(‖y‖⁻¹ • y) 2|) = y 2
        rcases eq_or_ne (y 2) 0 with hy2_0 | hy2_ne
        · simp [hy2_0]
        · have hu2_pos : 0 < |(‖y‖⁻¹ • y) 2| := by
            simp only [PiLp.smul_apply, smul_eq_mul, abs_pos]
            exact mul_ne_zero (inv_ne_zero hny_pos.ne') hy2_ne
          have hmax_ne : max |u 0| |u 1| ≠ 1 :=
            mt (h.equator_iff u hu_sq).mpr (hφ_eq.symm ▸ hu2_pos.ne')
          have hu0_ne : u 0 ≠ zorichFold1D (m : ℝ) := fun heq ↦
            hmax_ne (le_antisymm (max_le (abs_le.mpr hu_sq.1) (abs_le.mpr hu_sq.2))
              (by rw [heq, hfold_odd_abs hm]; exact le_max_left _ _))
          have hu1_ne : u 1 ≠ zorichFold1D (n : ℝ) := fun heq ↦
            hmax_ne (le_antisymm (max_le (abs_le.mpr hu_sq.1) (abs_le.mpr hu_sq.2))
              (by rw [heq, hfold_odd_abs hn]; exact le_max_right _ _))
          have hpar_p : zorichParity p = (-1 : ℝ) ^ basePar * (if b₀ then -1 else 1) := by
            rw [zorichParity_def, show p 0 = a₀ from rfl, show p 1 = a₁ from rfl,
              ha₀_idx hu0_ne, ha₁_idx hu1_ne]
            cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_one]
            · rfl
            · rw [show (m - 1) / 2 + 1 + (n - 1) / 2 = basePar + 1 by simp [basePar]; ring,
                neg_one_zpow_add_one]; ring
          have hpar_sign : zorichParity p = if y 2 < 0 then -1 else 1 := by
            rw [hpar_p]
            rcases Int.emod_two_eq_zero_or_one basePar with hbp | hbp
            · have hbp1 : (-1 : ℝ) ^ basePar = 1 := Even.neg_one_zpow ⟨basePar / 2, by omega⟩
              have hbn : baseNeg = false := by simp [baseNeg, hbp1]
              by_cases hy2_lt : y 2 < 0 <;> simp [b₀, wantNeg, hbn, hbp1, hy2_lt]
            · have hbp1 : (-1 : ℝ) ^ basePar = -1 := Odd.neg_one_zpow ⟨basePar / 2, by omega⟩
              have hbn : baseNeg = true := by simp [baseNeg, hbp1]
              by_cases hy2_lt : y 2 < 0 <;> simp [b₀, wantNeg, hbn, hbp1, hy2_lt]
          simp only [PiLp.smul_apply, smul_eq_mul, hpar_sign, abs_mul, abs_inv,
            abs_of_pos hny_pos]
          rcases lt_trichotomy (y 2) 0 with hy_lt | hy_eq | hy_gt
          · simp [hy_lt, abs_of_neg hy_lt, mul_inv_cancel_left₀ hny_pos.ne']
          · exact absurd hy_eq hy2_ne
          · simp [not_lt.mpr hy_gt.le, abs_of_pos hy_gt, mul_inv_cancel_left₀ hny_pos.ne']
    exact hZp ▸ hU_sub (hball hp_ball)
  · obtain ⟨V, hV_open, hxV, hinjV⟩ := exists_nhds_injOn_of_notMem_zorichBranchSet h hxB
    have himg_open : IsOpen (zorichMap h '' (U ∩ V)) :=
      (hU_open.inter hV_open).image_of_continuousOn_of_injOn
        (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3))
        (continuous_zorichMap h).continuousOn (hinjV.mono inter_subset_right) rfl
    have hsub : zorichMap h '' (U ∩ V) ⊆ s := by
      rintro _ ⟨w, ⟨hwU, _⟩, rfl⟩; exact hU_sub hwU
    exact Filter.mem_of_superset (himg_open.mem_nhds ⟨x, ⟨hxU, hxV⟩, rfl⟩) hsub

/-- Local Lipschitz lifting on spherical annuli: on any closed upper or lower wedge in an annulus
$\{y \mid r_1 \le \lVert y \rVert \le r_2\}$ ($0 < r_1$), `zorichMap h` admits a Lipschitz right
inverse. -/
theorem exists_lift_dist_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (b_up : Bool) :
    ∃ (L : ℝ) (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      0 < L ∧
      (∀ y, r₁ ≤ ‖y‖ → ‖y‖ ≤ r₂ → (if b_up then 0 ≤ y 2 else y 2 ≤ 0) →
        zorichMap h (g y) = y) ∧
      (∀ y₁ y₂, r₁ ≤ ‖y₁‖ → ‖y₁‖ ≤ r₂ → (if b_up then 0 ≤ y₁ 2 else y₁ 2 ≤ 0) →
        r₁ ≤ ‖y₂‖ → ‖y₂‖ ≤ r₂ → (if b_up then 0 ≤ y₂ 2 else y₂ 2 ≤ 0) →
        dist (g y₁) (g y₂) ≤ L * dist y₁ y₂) := by
  -- Unit radial projection y ↦ ‖y‖⁻¹ • y is (2 / r₁)-Lipschitz on {‖y‖ ≥ r₁}, and log ‖y‖ is
  -- r₁⁻¹-Lipschitz on {‖y‖ ≥ r₁}.
  let L : ℝ := r₁⁻¹ * Real.sqrt (4 * h.bilipConst⁻¹ ^ 2 + 1)
  have hL_pos : 0 < L :=
    mul_pos (inv_pos.mpr hr₁) (Real.sqrt_pos.mpr (by positivity))
  let g_up : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    let u := h.invFun (‖y‖⁻¹ • y)
    WithLp.toLp 2 ![u 0, u 1, Real.log ‖y‖]
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    if b_up then g_up else fun y ↦ zorichReflect 0 (1 : ℤ) (g_up (reflectZ y))
  have hunit_lip : ∀ a b : EuclideanSpace ℝ (Fin 3), r₁ ≤ ‖a‖ → r₁ ≤ ‖b‖ →
      dist (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) ≤ 2 * r₁⁻¹ * dist a b := by
    intro a b ha hb
    have hna : 0 < ‖a‖ := hr₁.trans_le ha
    have hnb : 0 < ‖b‖ := hr₁.trans_le hb
    rw [dist_eq_norm]
    have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
        ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ r₁⁻¹ * dist a b := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hna), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₁ ha) dist_nonneg
    have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ r₁⁻¹ * dist a b := by
      have hcalc : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ = ‖a‖⁻¹ * |‖b‖ - ‖a‖| := by
        rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hna.ne' hnb.ne', abs_div, abs_mul,
          abs_of_pos hna, abs_of_pos hnb]
        field_simp [hna.ne', hnb.ne']
      rw [hcalc]
      exact mul_le_mul (inv_anti₀ hr₁ ha)
        ((abs_sub_comm ‖b‖ ‖a‖).trans_le (abs_norm_sub_norm_le a b)
          |>.trans_eq (dist_eq_norm a b).symm)
        (abs_nonneg _) (inv_pos.mpr hr₁).le
    linarith [norm_add_le (‖a‖⁻¹ • (a - b)) ((‖a‖⁻¹ - ‖b‖⁻¹) • b)]
  have hlog_lip : ∀ a b : EuclideanSpace ℝ (Fin 3), r₁ ≤ ‖a‖ → r₁ ≤ ‖b‖ →
      |Real.log ‖a‖ - Real.log ‖b‖| ≤ r₁⁻¹ * dist a b := by
    intro a b ha hb
    let C : ℝ≥0 := ⟨r₁⁻¹, (inv_pos.mpr hr₁).le⟩
    have hmv : LipschitzOnWith C Real.log (Ici r₁) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun t ht ↦ Real.differentiableAt_log (hr₁.trans_le ht).ne') (fun t ht ↦ ?_)
        (convex_Ici r₁)
      rw [Real.deriv_log, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr₁.trans_le ht))]
      exact inv_anti₀ hr₁ ht
    have hd := hmv.dist_le_mul ‖a‖ ha ‖b‖ hb
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      ((abs_norm_sub_norm_le a b).trans_eq (dist_eq_norm a b).symm) (inv_pos.mpr hr₁).le)
  have hg_up_right : ∀ y : EuclideanSpace ℝ (Fin 3), r₁ ≤ ‖y‖ → 0 ≤ y 2 →
      zorichMap h (g_up y) = y := by
    intro y hy hy2
    have hny : 0 < ‖y‖ := hr₁.trans_le hy
    have hw : ‖y‖⁻¹ • y ∈ upperHemisphere := ⟨by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hny, inv_mul_cancel₀ hny.ne'],
      mul_nonneg (inv_nonneg.mpr hny.le) hy2⟩
    have hu := h.invFun_mem hw
    rw [zorichMap_eq_on_beam h hu.1 hu.2]
    have hp : WithLp.toLp 2 ![(g_up y) 0, (g_up y) 1] = h.invFun (‖y‖⁻¹ • y) := by
      ext j; fin_cases j <;> rfl
    rw [hp, h.invFun_right hw]
    change Real.exp (Real.log ‖y‖) • (‖y‖⁻¹ • y) = y
    rw [Real.exp_log hny, smul_inv_smul₀ hny.ne']
  have hg_up_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 3),
      r₁ ≤ ‖y₁‖ → 0 ≤ y₁ 2 → r₁ ≤ ‖y₂‖ → 0 ≤ y₂ 2 →
      dist (g_up y₁) (g_up y₂) ≤ L * dist y₁ y₂ := by
    intro y₁ y₂ h1 h1z h2 h2z
    have hw1 : ‖y₁‖⁻¹ • y₁ ∈ upperHemisphere := ⟨by
      have hn := hr₁.trans_le h1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne'],
      mul_nonneg (inv_nonneg.mpr (hr₁.trans_le h1).le) h1z⟩
    have hw2 : ‖y₂‖⁻¹ • y₂ ∈ upperHemisphere := ⟨by
      have hn := hr₁.trans_le h2
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne'],
      mul_nonneg (inv_nonneg.mpr (hr₁.trans_le h2).le) h2z⟩
    have hdu : dist (h.invFun (‖y₁‖⁻¹ • y₁)) (h.invFun (‖y₂‖⁻¹ • y₂)) ≤
        (2 * h.bilipConst⁻¹ * r₁⁻¹) * dist y₁ y₂ :=
      (h.dist_invFun_le hw1 hw2).trans
        ((mul_le_mul_of_nonneg_left (hunit_lip y₁ y₂ h1 h2)
          (inv_nonneg.mpr h.bilipConst_pos.le)).trans_eq (by ring))
    have hdt := hlog_lip y₁ y₂ h1 h2
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_pos.le dist_nonneg),
      norm_sq_fin3]
    have hdu_sq : (h.invFun (‖y₁‖⁻¹ • y₁) 0 - h.invFun (‖y₂‖⁻¹ • y₂) 0) ^ 2 +
        (h.invFun (‖y₁‖⁻¹ • y₁) 1 - h.invFun (‖y₂‖⁻¹ • y₂) 1) ^ 2 ≤
        (2 * h.bilipConst⁻¹ * r₁⁻¹ * dist y₁ y₂) ^ 2 := by
      have := pow_le_pow_left₀ dist_nonneg hdu 2
      rwa [dist_eq_norm, norm_sq_fin2] at this
    have hdt_sq : (Real.log ‖y₁‖ - Real.log ‖y₂‖) ^ 2 ≤ (r₁⁻¹ * dist y₁ y₂) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdt 2
    have hL_sq : (L * dist y₁ y₂) ^ 2 =
        (2 * h.bilipConst⁻¹ * r₁⁻¹ * dist y₁ y₂) ^ 2 + (r₁⁻¹ * dist y₁ y₂) ^ 2 := by
      simp only [L, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * h.bilipConst⁻¹ ^ 2 + 1)]
      ring
    rw [hL_sq]
    exact add_le_add hdu_sq hdt_sq
  refine ⟨L, g, hL_pos, fun y hy1 _ hyz ↦ ?_, fun y₁ y₂ h1 _ h1z h2 _ h2z ↦ ?_⟩
  · cases b_up
    · simp only [Bool.false_eq_true, ↓reduceIte, g] at hyz ⊢
      rw [zorichMap_reflect_odd h 0 ⟨0, by ring⟩,
        hg_up_right (reflectZ y) (by rwa [reflectZ.norm_map]) (by simp; linarith),
        reflectZ_involutive]
    · simp only [↓reduceIte, g] at hyz ⊢
      exact hg_up_right y hy1 hyz
  · cases b_up
    · simp only [Bool.false_eq_true, ↓reduceIte, g] at h1z h2z ⊢
      rw [AffineIsometryEquiv.dist_map]
      exact (hg_up_lip (reflectZ y₁) (reflectZ y₂) (by rwa [reflectZ.norm_map])
        (by simp; linarith) (by rwa [reflectZ.norm_map]) (by simp; linarith)).trans_eq
        (by rw [reflectZ.isometry.dist_eq])
    · simp only [↓reduceIte, g] at h1z h2z ⊢
      exact hg_up_lip y₁ y₂ h1 h1z h2 h2z

private lemma zorichDilatation_ge_one : 1 ≤ zorichDilatation h := by
  rw [zorichDilatation_def]
  have h1 : 1 ≤ Real.sqrt (h.lipConst ^ 2 + 1) := by
    have hsq : (1 : ℝ) ≤ h.lipConst ^ 2 + 1 := by linarith [sq_nonneg h.lipConst]
    simpa using Real.sqrt_le_sqrt hsq
  exact one_le_pow₀ (h1.trans (le_max_left _ _))

private noncomputable def zorichBeamLin (p : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![(-1 : ℝ) ^ p.1 * x 0, (-1 : ℝ) ^ p.2 * x 1, x 2]
  invFun x := WithLp.toLp 2 ![(-1 : ℝ) ^ p.1 * x 0, (-1 : ℝ) ^ p.2 * x 1, x 2]
  left_inv x := by ext j; fin_cases j <;> simp [← mul_assoc, ← sq, neg_one_zpow_sq]
  right_inv x := by ext j; fin_cases j <;> simp [← mul_assoc, ← sq, neg_one_zpow_sq]
  map_add' x y := by ext j; fin_cases j <;> simp [mul_add]
  map_smul' c x := by ext j; fin_cases j <;> simp [mul_left_comm]
  norm_map' x := by
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![(-1 : ℝ) ^ p.1 * x 0, (-1 : ℝ) ^ p.2 * x 1, x 2]
    change ‖v‖ = ‖x‖
    have hsq : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_fin3, norm_sq_fin3]
      change ((-1 : ℝ) ^ p.1 * x 0) ^ 2 + ((-1 : ℝ) ^ p.2 * x 1) ^ 2 + x 2 ^ 2 = _
      rw [mul_pow, mul_pow, neg_one_zpow_sq, neg_one_zpow_sq, one_mul, one_mul]
    nlinarith [norm_nonneg v, norm_nonneg x]

private noncomputable def zorichBeamOut (p : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 ![y 0, y 1, (-1 : ℝ) ^ (p.1 + p.2) * y 2]
  invFun y := WithLp.toLp 2 ![y 0, y 1, (-1 : ℝ) ^ (p.1 + p.2) * y 2]
  left_inv y := by ext j; fin_cases j <;> simp [← mul_assoc, ← sq, neg_one_zpow_sq]
  right_inv y := by ext j; fin_cases j <;> simp [← mul_assoc, ← sq, neg_one_zpow_sq]
  map_add' x y := by ext j; fin_cases j <;> simp; ring
  map_smul' c x := by ext j; fin_cases j <;> simp; ring
  norm_map' y := by
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![y 0, y 1, (-1 : ℝ) ^ (p.1 + p.2) * y 2]
    change ‖v‖ = ‖y‖
    have hsq : ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_fin3, norm_sq_fin3]
      change y 0 ^ 2 + y 1 ^ 2 + ((-1 : ℝ) ^ (p.1 + p.2) * y 2) ^ 2 = _
      rw [mul_pow, neg_one_zpow_sq, one_mul]
    nlinarith [norm_nonneg v, norm_nonneg y]

private noncomputable def zorichBeamAff (p : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineIsometryEquiv.mk'
    (fun x ↦ zorichBeamLin p (x - WithLp.toLp 2 ![2 * (p.1 : ℝ), 2 * (p.2 : ℝ), 0]))
    (zorichBeamLin p) (WithLp.toLp 2 ![2 * (p.1 : ℝ), 2 * (p.2 : ℝ), 0]) fun x ↦ by
      simp [vsub_eq_sub]

private lemma zorichOpenBeam_ae_fderiv :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 →
      ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasFDerivAt (zorichMap h) (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x ∧
        0 < (e : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
        e.outerDilatation ≤ zorichDilatation h ∧
        e.innerDilatation ≤ zorichDilatation h := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E2 := EuclideanSpace ℝ (Fin 2)
  set K := zorichDilatation h
  let B₀ : Set E3 := {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}
  have hB₀_open : IsOpen B₀ :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  let π₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1]
        map_add' := fun x y ↦ by ext j; fin_cases j <;> simp
        map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp }
  have hπ₂_norm : ∀ v : E3, ‖π₂ v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ norm_sq_fin2 _
  have h_lip_int : LocallyLipschitzOn (interior zorichSquare) h := fun u hu ↦
    ⟨⟨h.lipConst, h.lipConst_pos.le⟩, zorichSquare,
      nhdsWithin_le_nhds (Filter.mem_of_superset (isOpen_interior.mem_nhds hu) interior_subset),
      h.lipschitzOnWith⟩
  have h_diff_ae2 : ∀ᵐ u ∂(volume : Measure E2), u ∈ interior zorichSquare →
      DifferentiableAt ℝ h u :=
    h_lip_int.ae_differentiableAt_of_mem isOpen_interior
  have h_orient_ae2 : ∀ᵐ u ∂(volume : Measure E2), u ∈ interior zorichSquare →
      0 ≤ det3 (fderiv ℝ h u (EuclideanSpace.single 0 1))
        (fderiv ℝ h u (EuclideanSpace.single 1 1)) (h u) :=
    (ae_restrict_iff' isOpen_interior.measurableSet).mp h.orient_pos
  let e_lin : E3 ≃ₗᵢ[ℝ] WithLp 2 (E2 × ℝ) :=
    { toFun := fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 ![x 0, x 1], x 2)
      invFun := fun p ↦ WithLp.toLp 2 ![p.ofLp.1 0, p.ofLp.1 1, p.ofLp.2]
      left_inv := fun x ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective; refine Prod.ext ?_ rfl; ext j; fin_cases j <;> rfl
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective; refine Prod.ext ?_ rfl; ext j; fin_cases j <;> rfl
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective; refine Prod.ext ?_ rfl; ext j; fin_cases j <;> rfl
      norm_map' := fun x ↦ by
        let w : WithLp 2 (E2 × ℝ) := WithLp.toLp 2 (WithLp.toLp 2 ![x 0, x 1], x 2)
        change ‖w‖ = ‖x‖
        have hsq : ‖w‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖(WithLp.toLp 2 ![x 0, x 1] : E2)‖ ^ 2 + ‖x 2‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_sq_fin2, Real.norm_eq_abs, sq_abs, norm_sq_fin3]; simp
        nlinarith [norm_nonneg w, norm_nonneg x] }
  have hmp_fst : QuasiMeasurePreserving π₂ (volume : Measure E3) (volume : Measure E2) :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst.comp
      (((WithLp.volume_preserving_ofLp E2 ℝ).comp e_lin.measurePreserving).quasiMeasurePreserving)
  filter_upwards [hmp_fst.ae (h_diff_ae2.and h_orient_ae2)] with x ⟨hd, ho⟩ hxB
  set u := π₂ x
  have hu_int : u ∈ interior zorichSquare := by rw [interior_zorichSquare]; exact ⟨hxB.1, hxB.2⟩
  have hu_sq : u ∈ zorichSquare := interior_subset hu_int
  have hdiff : DifferentiableAt ℝ h u := hd hu_int
  have horient := ho hu_int
  let p_z : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  let g_loc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ Real.exp (p_z y) • h (π₂ y)
  have heq_nhds : zorichMap h =ᶠ[𝓝 x] g_loc := by
    filter_upwards [hB₀_open.mem_nhds hxB] with y hy
    exact zorichMap_eq_on_beam h (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hy.2)
  have hexp_d : HasFDerivAt (Real.exp ∘ p_z) (Real.exp (p_z x) • p_z) x :=
    (Real.hasDerivAt_exp (p_z x)).comp_hasFDerivAt x p_z.hasFDerivAt
  have hg_d : HasFDerivAt g_loc
      (Real.exp (p_z x) • ((fderiv ℝ h u).comp π₂) +
        (Real.exp (p_z x) • p_z).smulRight (h u)) x :=
    hexp_d.smul (hdiff.hasFDerivAt.comp x π₂.hasFDerivAt)
  let T₀ : E3 →L[ℝ] E3 := (fderiv ℝ h u).comp π₂ + p_z.smulRight (h u)
  have hfderiv_eq : fderiv ℝ (zorichMap h) x = Real.exp (x 2) • T₀ := by
    rw [(hg_d.congr_of_eventuallyEq heq_nhds).fderiv]
    ext v j
    change Real.exp (x 2) * (fderiv ℝ h u (π₂ v)) j + (Real.exp (x 2) * v 2) * (h u) j =
      Real.exp (x 2) * ((fderiv ℝ h u (π₂ v)) j + v 2 * (h u) j)
    ring
  have horth : ∀ w : E2, @inner ℝ E3 _ (fderiv ℝ h u w) (h u) = 0 := fun w ↦ by
    have hconst : (fun y : E2 ↦ @inner ℝ E3 _ (h y) (h y)) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds hu_int] with y hy
      rw [real_inner_self_eq_norm_sq, h.norm_apply (interior_subset hy), one_pow]
    have hf_in := fderiv_inner_apply (𝕜 := ℝ) hdiff hdiff w
    rw [hconst.fderiv_eq, fderiv_const_apply, _root_.zero_apply] at hf_in
    rw [real_inner_comm] at hf_in
    linarith
  have hT₀_norm_sq : ∀ v : E3, ‖T₀ v‖ ^ 2 = ‖fderiv ℝ h u (π₂ v)‖ ^ 2 + v 2 ^ 2 := fun v ↦ by
    change ‖fderiv ℝ h u (π₂ v) + v 2 • h u‖ ^ 2 = _
    rw [@norm_add_sq_real E3, inner_smul_right, horth (π₂ v), mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h.norm_apply hu_sq, one_pow, mul_one]
  have hdh_up : ‖fderiv ℝ h u‖ ≤ h.lipConst :=
    norm_fderiv_le_of_lipschitzOn ℝ
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hu_int) interior_subset) h.lipschitzOnWith
  have hdh_low : ∀ w : E2, h.bilipConst * ‖w‖ ≤ ‖fderiv ℝ h u w‖ := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp
    · have hline : HasDerivAt (fun t : ℝ ↦ h (u + t • w)) (fderiv ℝ h u w) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
        have hdiff0 : HasFDerivAt h (fderiv ℝ h u) (u + (0 : ℝ) • w) := by
          simpa using hdiff.hasFDerivAt
        exact hdiff0.comp_hasDerivAt 0 h1
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
      have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h.bilipConst * ‖w‖ ≤ ‖t⁻¹ • (h (u + t • w) - h u)‖ := by
        filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (norm_pos_iff.mpr hw_ne))] with t ht
        have hut_mem : u + t • w ∈ zorichSquare := interior_subset (hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht.1]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hw_ne)).mp ht.2))
        have hbl := (h.biLipschitz (u + t • w) hut_mem u hu_sq).1
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht.1] at hbl
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1]
        exact (by field_simp [ht.1.ne'] : h.bilipConst * ‖w‖ =
          t⁻¹ * (h.bilipConst * (t * ‖w‖))).trans_le
          (mul_le_mul_of_nonneg_left hbl (inv_nonneg.mpr ht.1.le))
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (h (u + t • w) - h u))
          (𝓝[>] 0) (𝓝 (fderiv ℝ h u w)) := by
        simpa [slope_def_module] using hline.tendsto_slope_zero_right
      exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hslope) hle_ev
  set M_up : ℝ := Real.sqrt (h.lipConst ^ 2 + 1)
  set m_lo : ℝ := min (h.bilipConst / Real.sqrt 2) 1
  have hM_up_pos : 0 < M_up := Real.sqrt_pos.mpr (by positivity)
  have hm_lo_pos : 0 < m_lo :=
    lt_min (div_pos h.bilipConst_pos (Real.sqrt_pos.mpr two_pos)) zero_lt_one
  have hT₀_upper : ‖T₀‖ ≤ M_up := by
    refine ContinuousLinearMap.opNorm_le_bound T₀ hM_up_pos.le fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_up_pos.le (norm_nonneg _)),
      hT₀_norm_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ h.lipConst ^ 2 + 1),
      norm_sq_fin3 v]
    have h1 : ‖fderiv ℝ h u (π₂ v)‖ ^ 2 ≤ h.lipConst ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      have hb := pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ h u).le_opNorm (π₂ v)).trans
        (mul_le_mul_of_nonneg_right hdh_up (norm_nonneg _))) 2
      rwa [mul_pow, hπ₂_norm] at hb
    set A_norm := ‖fderiv ℝ h u (π₂ v)‖ ^ 2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg h.lipConst]
  have hT₀_lower : ∀ v : E3, m_lo * ‖v‖ ≤ ‖T₀ v‖ := fun v ↦ by
    rw [← sq_le_sq₀ (mul_nonneg hm_lo_pos.le (norm_nonneg _)) (norm_nonneg _),
      hT₀_norm_sq, mul_pow, norm_sq_fin3]
    have h1 : h.bilipConst ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤ ‖fderiv ℝ h u (π₂ v)‖ ^ 2 := by
      have hb := pow_le_pow_left₀ (mul_nonneg h.bilipConst_pos.le (norm_nonneg _))
        (hdh_low (π₂ v)) 2
      rwa [mul_pow, hπ₂_norm] at hb
    have hm1 : m_lo ^ 2 ≤ h.bilipConst ^ 2 := by
      have hsq := pow_le_pow_left₀ hm_lo_pos.le (min_le_left _ _ : m_lo ≤ _) 2
      rw [div_pow, Real.sq_sqrt two_pos.le] at hsq
      linarith [sq_nonneg h.bilipConst]
    have hm2 : m_lo ^ 2 ≤ 1 := by have := (min_le_right _ _ : m_lo ≤ 1); nlinarith
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hT₀_inj : Function.Injective T₀ := fun v₁ v₂ hv ↦ by
    have hle := hT₀_lower (v₁ - v₂)
    rw [map_sub, hv, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hm_lo_pos))
  let e₀ : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.ofBijective T₀.toLinearMap
      ⟨hT₀_inj, LinearMap.surjective_of_injective hT₀_inj⟩).toContinuousLinearEquiv
  have he₀_clm : (e₀ : E3 →L[ℝ] E3) = T₀ := ContinuousLinearMap.ext fun _ ↦ rfl
  have he₀_lm : (e₀ : E3 →ₗ[ℝ] E3) = T₀.toLinearMap := LinearMap.ext fun _ ↦ rfl
  have hdet_nonneg : 0 ≤ T₀.toLinearMap.det := by
    rw [det_fin3_eq_det3]
    have hp0 : π₂ (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      ext j; fin_cases j <;> simp [π₂]
    have hp1 : π₂ (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp [π₂]
    have hp2 : π₂ (EuclideanSpace.single 2 1) = 0 := by ext j; fin_cases j <;> simp [π₂]
    have he0 : T₀.toLinearMap (EuclideanSpace.single 0 1) =
        fderiv ℝ h u (EuclideanSpace.single 0 1) := by
      change fderiv ℝ h u (π₂ (EuclideanSpace.single 0 1)) +
        ((EuclideanSpace.single 0 1 : E3) 2) • h u = _
      simp [hp0]
    have he1 : T₀.toLinearMap (EuclideanSpace.single 1 1) =
        fderiv ℝ h u (EuclideanSpace.single 1 1) := by
      change fderiv ℝ h u (π₂ (EuclideanSpace.single 1 1)) +
        ((EuclideanSpace.single 1 1 : E3) 2) • h u = _
      simp [hp1]
    have he2 : T₀.toLinearMap (EuclideanSpace.single 2 1) = h u := by
      change fderiv ℝ h u (π₂ (EuclideanSpace.single 2 1)) +
        ((EuclideanSpace.single 2 1 : E3) 2) • h u = _
      simp [hp2]
    rwa [he0, he1, he2]
  have hdet_ne : T₀.toLinearMap.det ≠ 0 := by
    intro h0
    have h1 : ((e₀.symm : E3 →ₗ[ℝ] E3).comp T₀.toLinearMap).det = 1 := by
      have hid : (e₀.symm : E3 →ₗ[ℝ] E3).comp T₀.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ e₀.symm_apply_apply v
      rw [hid, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdet_pos : 0 < T₀.toLinearMap.det := lt_of_le_of_ne hdet_nonneg hdet_ne.symm
  have he₀_pos : 0 < (e₀ : E3 →ₗ[ℝ] E3).det := he₀_lm ▸ hdet_pos
  have he₀_lin : e₀.linearDilatation ≤ (max M_up m_lo⁻¹) ^ 2 := by
    have hmin_eq : ‖(e₀.symm : E3 →L[ℝ] E3)‖ = ((e₀ : E3 →L[ℝ] E3).minNorm)⁻¹ := by
      rw [ContinuousLinearMap.minNorm_coe_continuousLinearEquiv, inv_inv]
    rw [e₀.linearDilatation_def, hmin_eq, ← div_eq_mul_inv, he₀_clm]
    exact (div_le_div₀ hM_up_pos.le hT₀_upper hm_lo_pos
      (T₀.le_minNorm_of_forall_mul_norm_le hT₀_lower)).trans
      (by rw [div_eq_mul_inv, sq]
          exact mul_le_mul (le_max_left _ _) (le_max_right _ _)
            (inv_nonneg.mpr hm_lo_pos.le) (hM_up_pos.le.trans (le_max_left _ _)))
  have hrank3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have h2le : 2 ≤ finrank ℝ E3 := by rw [hrank3]; norm_num
  have hK_eq : ((max M_up m_lo⁻¹) ^ 2) ^ 2 = K := by
    simp only [K, zorichDilatation_def, M_up, m_lo]; ring
  have hout_e₀ : e₀.outerDilatation ≤ K := by
    calc e₀.outerDilatation ≤ e₀.linearDilatation ^ (finrank ℝ E3 - 1) :=
          e₀.outerDilatation_le_linearDilatation_pow h2le
      _ = e₀.linearDilatation ^ 2 := by rw [hrank3]
      _ ≤ ((max M_up m_lo⁻¹) ^ 2) ^ 2 := pow_le_pow_left₀ e₀.linearDilatation_nonneg he₀_lin 2
      _ = K := hK_eq
  have hin_e₀ : e₀.innerDilatation ≤ K := by
    calc e₀.innerDilatation ≤ e₀.linearDilatation ^ (finrank ℝ E3 - 1) :=
          e₀.innerDilatation_le_linearDilatation_pow h2le
      _ = e₀.linearDilatation ^ 2 := by rw [hrank3]
      _ ≤ ((max M_up m_lo⁻¹) ^ 2) ^ 2 := pow_le_pow_left₀ e₀.linearDilatation_nonneg he₀_lin 2
      _ = K := hK_eq
  have hc_pos : 0 < Real.exp (x 2) := Real.exp_pos (x 2)
  let c_u : ℝˣ := Units.mk0 (Real.exp (x 2)) hc_pos.ne'
  let e : E3 ≃L[ℝ] E3 := e₀.trans (ContinuousLinearEquiv.smulLeft c_u)
  have he_clm : (e : E3 →L[ℝ] E3) = Real.exp (x 2) • T₀ := by
    ext v j
    change Real.exp (x 2) * (e₀ v) j = Real.exp (x 2) * (T₀ v) j
    rfl
  have he_det : 0 < (e : E3 →ₗ[ℝ] E3).det := by
    have hdet_eq : (e : E3 →ₗ[ℝ] E3).det = Real.exp (x 2) ^ 3 * T₀.toLinearMap.det := by
      have hlm : (e : E3 →ₗ[ℝ] E3) = Real.exp (x 2) • T₀.toLinearMap :=
        LinearMap.ext fun v ↦ congrArg (fun L : E3 →L[ℝ] E3 ↦ L v) he_clm
      rw [hlm, LinearMap.det_smul, hrank3]
    rw [hdet_eq]; exact mul_pos (pow_pos hc_pos 3) hdet_pos
  have he_out : e.outerDilatation ≤ K := by
    have h1 : e.outerDilatation = e₀.outerDilatation := e₀.outerDilatation_trans_smulLeft c_u
    exact h1.le.trans hout_e₀
  have he_in : e.innerDilatation ≤ K := by
    have h1 : e.innerDilatation = e₀.innerDilatation := e₀.innerDilatation_trans_smulLeft c_u
    exact h1.le.trans hin_e₀
  refine ⟨e, ?_, he_det, he_out, he_in⟩
  rw [he_clm, ← hfderiv_eq]
  exact (hg_d.congr_of_eventuallyEq heq_nhds).differentiableAt.hasFDerivAt

/-- Almost-everywhere invertible Fréchet differentiability of `zorichMap h` on $\mathbb{R}^3$ with
positive Jacobian determinant and outer and inner linear dilatations bounded by
`zorichDilatation h`. -/
theorem zorichMap_ae_fderiv_equiv :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasFDerivAt (zorichMap h) (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x ∧
        0 < (e : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
        e.outerDilatation ≤ zorichDilatation h ∧
        e.innerDilatation ≤ zorichDilatation h := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  set K := zorichDilatation h
  have hmp_aff : ∀ S : E3 ≃ᵃⁱ[ℝ] E3, MeasurePreserving S (volume : Measure E3) volume := fun S ↦ by
    have hS : (S : E3 → E3) = (· + S 0) ∘ S.linearIsometryEquiv := by
      ext x : 1; change S x = S.linearIsometryEquiv x + S 0
      simpa [vsub_eq_sub, sub_eq_iff_eq_add] using (S.map_vsub x 0).symm
    rw [hS]
    exact (measurePreserving_add_right volume (S 0)).comp S.linearIsometryEquiv.measurePreserving
  have hall_beams : ∀ᵐ x ∂(volume : Measure E3), ∀ p : ℤ × ℤ,
      (zorichBeamAff p x) 0 ∈ Ioo (-1 : ℝ) 1 ∧ (zorichBeamAff p x) 1 ∈ Ioo (-1 : ℝ) 1 →
      ∃ e : E3 ≃L[ℝ] E3,
        HasFDerivAt (zorichMap h) (e : E3 →L[ℝ] E3) (zorichBeamAff p x) ∧
        0 < (e : E3 →ₗ[ℝ] E3).det ∧
        e.outerDilatation ≤ K ∧
        e.innerDilatation ≤ K :=
    ae_all_iff.mpr fun p ↦
      (hmp_aff (zorichBeamAff p)).quasiMeasurePreserving.ae (zorichOpenBeam_ae_fderiv h)
  have hgrid_ae : ∀ᵐ x ∂(volume : Measure E3),
      (∀ k : ℤ, x 0 ≠ 2 * (k : ℝ) - 1) ∧ (∀ k : ℤ, x 1 ≠ 2 * (k : ℝ) - 1) := by
    have hplane : ∀ (i : Fin 3) (c : ℝ), ∀ᵐ x ∂(volume : Measure E3), x i ≠ c := fun i c ↦ by
      rw [ae_iff]; push Not
      let A : AffineSubspace ℝ E3 :=
        AffineSubspace.mk' (c • EuclideanSpace.single i 1)
          (LinearMap.ker (EuclideanSpace.proj i).toLinearMap)
      have hsub : {x : E3 | x i = c} ⊆ (A : Set E3) := fun x hx ↦ by
        change x ∈ A
        rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
        have hx' : x i = c := hx
        change (EuclideanSpace.proj i) (x - c • EuclideanSpace.single i (1 : ℝ)) = 0
        rw [map_sub, map_smul]; simp [hx']
      refine measure_mono_null hsub (Measure.addHaar_affineSubspace volume A fun htop ↦ ?_)
      have hmem : (c + 1) • EuclideanSpace.single i (1 : ℝ) ∈ A := htop ▸ trivial
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hmem
      change (EuclideanSpace.proj i) ((c + 1) • EuclideanSpace.single i (1 : ℝ) -
        c • EuclideanSpace.single i (1 : ℝ)) = 0 at hmem
      rw [map_sub, map_smul, map_smul] at hmem
      simp at hmem
    exact (ae_all_iff.mpr fun k : ℤ ↦ hplane 0 (2 * (k : ℝ) - 1)).and
      (ae_all_iff.mpr fun k : ℤ ↦ hplane 1 (2 * (k : ℝ) - 1))
  have habs_lt : ∀ (k : ℤ) (t : ℝ), t ∈ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) →
      (-1 : ℝ) ^ k * (t - 2 * (k : ℝ)) ∈ Ioo (-1 : ℝ) 1 := fun k t ht ↦ by
    change -1 < (-1 : ℝ) ^ k * (t - 2 * (k : ℝ)) ∧ (-1 : ℝ) ^ k * (t - 2 * (k : ℝ)) < 1
    rw [← abs_lt, abs_mul, abs_neg_one_zpow, one_mul, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [hall_beams, hgrid_ae] with x hbeams ⟨h0_ne, h1_ne⟩
  set k₀ := zorichBeamIdx (x 0); set k₁ := zorichBeamIdx (x 1)
  let p : ℤ × ℤ := (k₀, k₁)
  have hx0_oo : x 0 ∈ Ioo (2 * (k₀ : ℝ) - 1) (2 * (k₀ : ℝ) + 1) :=
    ⟨lt_of_le_of_ne (zorichBeamIdx_bounds (x 0)).1 (h0_ne k₀).symm,
      (zorichBeamIdx_bounds (x 0)).2⟩
  have hx1_oo : x 1 ∈ Ioo (2 * (k₁ : ℝ) - 1) (2 * (k₁ : ℝ) + 1) :=
    ⟨lt_of_le_of_ne (zorichBeamIdx_bounds (x 1)).1 (h1_ne k₁).symm,
      (zorichBeamIdx_bounds (x 1)).2⟩
  have hSp0 : ∀ y : E3, (zorichBeamAff p y) 0 = (-1 : ℝ) ^ k₀ * (y 0 - 2 * (k₀ : ℝ)) :=
    fun y ↦ by simp [zorichBeamAff, zorichBeamLin, p]
  have hSp1 : ∀ y : E3, (zorichBeamAff p y) 1 = (-1 : ℝ) ^ k₁ * (y 1 - 2 * (k₁ : ℝ)) :=
    fun y ↦ by simp [zorichBeamAff, zorichBeamLin, p]
  have hSp2 : ∀ y : E3, (zorichBeamAff p y) 2 = y 2 :=
    fun y ↦ by simp [zorichBeamAff, zorichBeamLin, p]
  have hSp_mem : (zorichBeamAff p x) 0 ∈ Ioo (-1 : ℝ) 1 ∧
      (zorichBeamAff p x) 1 ∈ Ioo (-1 : ℝ) 1 := by
    rw [hSp0, hSp1]; exact ⟨habs_lt k₀ (x 0) hx0_oo, habs_lt k₁ (x 1) hx1_oo⟩
  obtain ⟨eS, hdS, hdetS, houtS, hinS⟩ := hbeams p hSp_mem
  have heq_nhds : zorichMap h =ᶠ[𝓝 x]
      fun y ↦ zorichBeamOut p (zorichMap h (zorichBeamAff p y)) := by
    have hU_open : IsOpen {y : E3 | y 0 ∈ Ioo (2 * (k₀ : ℝ) - 1) (2 * (k₀ : ℝ) + 1) ∧
        y 1 ∈ Ioo (2 * (k₁ : ℝ) - 1) (2 * (k₁ : ℝ) + 1)} :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
    filter_upwards [hU_open.mem_nhds ⟨hx0_oo, hx1_oo⟩] with y ⟨hy0, hy1⟩
    have hSy0 : (zorichBeamAff p y) 0 ∈ Icc (-1 : ℝ) 1 :=
      Ioo_subset_Icc_self (hSp0 y ▸ habs_lt k₀ (y 0) hy0)
    have hSy1 : (zorichBeamAff p y) 1 ∈ Icc (-1 : ℝ) 1 :=
      Ioo_subset_Icc_self (hSp1 y ▸ habs_lt k₁ (y 1) hy1)
    have hZ_Sy := zorichMap_eq_on_beam h hSy0 hSy1
    have hidx0 : zorichBeamIdx (y 0) = k₀ :=
      Int.floor_eq_iff.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    have hidx1 : zorichBeamIdx (y 1) = k₁ :=
      Int.floor_eq_iff.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
    have hfold_eq : zorichFold2D y =
        WithLp.toLp 2 ![(zorichBeamAff p y) 0, (zorichBeamAff p y) 1] := by
      ext j; fin_cases j <;> simp [zorichFold2D_def, zorichFold1D_def, hidx0, hidx1, hSp0, hSp1]
    rw [hZ_Sy, ← hfold_eq, hSp2, map_smul, zorichMap_def]
    congr 1; ext j; fin_cases j <;> simp [zorichBeamOut, p, zorichParity_def, hidx0, hidx1]
  have hS_fderiv : HasFDerivAt (zorichBeamAff p) (zorichBeamLin p : E3 →L[ℝ] E3) x := by
    let c_vec : E3 := WithLp.toLp 2 ![2 * (p.1 : ℝ), 2 * (p.2 : ℝ), 0]
    have h1 : (zorichBeamAff p : E3 → E3) = fun y ↦
        (zorichBeamLin p : E3 →L[ℝ] E3) y - (zorichBeamLin p : E3 →L[ℝ] E3) c_vec := by
      ext y j; change (zorichBeamLin p (y - c_vec)) j = _
      rw [map_sub]; rfl
    rw [h1]
    exact (zorichBeamLin p : E3 →L[ℝ] E3).hasFDerivAt.sub_const _
  let e : E3 ≃L[ℝ] E3 :=
    (zorichBeamLin p).toContinuousLinearEquiv.trans
      (eS.trans (zorichBeamOut p).toContinuousLinearEquiv)
  have he_clm : (e : E3 →L[ℝ] E3) =
      (zorichBeamOut p : E3 →L[ℝ] E3).comp
        ((eS : E3 →L[ℝ] E3).comp (zorichBeamLin p : E3 →L[ℝ] E3)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hcomp_d : HasFDerivAt (zorichMap h) (e : E3 →L[ℝ] E3) x := by
    rw [he_clm]
    exact ((zorichBeamOut p : E3 →L[ℝ] E3).hasFDerivAt.comp x
      (hdS.comp x hS_fderiv)).congr_of_eventuallyEq heq_nhds
  have hdet_prod : ((zorichBeamOut p).toLinearEquiv : E3 →ₗ[ℝ] E3).det *
      ((zorichBeamLin p).toLinearEquiv : E3 →ₗ[ℝ] E3).det = 1 := by
    have hdO := det_diag_fin3 (T := ((zorichBeamOut p).toLinearEquiv : E3 →ₗ[ℝ] E3))
      ![1, 1, (-1 : ℝ) ^ (k₀ + k₁)] fun v j ↦ by fin_cases j <;> simp [zorichBeamOut, p]
    have hdL := det_diag_fin3 (T := ((zorichBeamLin p).toLinearEquiv : E3 →ₗ[ℝ] E3))
      ![(-1 : ℝ) ^ k₀, (-1 : ℝ) ^ k₁, 1] fun v j ↦ by fin_cases j <;> simp [zorichBeamLin, p]
    rw [hdO, hdL]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    linear_combination ((-1 : ℝ) ^ k₁) ^ 2 * neg_one_zpow_sq k₀ + neg_one_zpow_sq k₁
  have hdet_e : 0 < (e : E3 →ₗ[ℝ] E3).det := by
    have hlm : (e : E3 →ₗ[ℝ] E3) =
        ((zorichBeamOut p).toLinearEquiv : E3 →ₗ[ℝ] E3).comp
          ((eS : E3 →ₗ[ℝ] E3).comp ((zorichBeamLin p).toLinearEquiv : E3 →ₗ[ℝ] E3)) :=
      LinearMap.ext fun _ ↦ rfl
    rw [hlm, LinearMap.det_comp, LinearMap.det_comp]
    have hmul : ((zorichBeamOut p).toLinearEquiv : E3 →ₗ[ℝ] E3).det *
        ((eS : E3 →ₗ[ℝ] E3).det * ((zorichBeamLin p).toLinearEquiv : E3 →ₗ[ℝ] E3).det) =
        (eS : E3 →ₗ[ℝ] E3).det := by
      linear_combination (eS : E3 →ₗ[ℝ] E3).det * hdet_prod
    rwa [hmul]
  have hout_e : e.outerDilatation ≤ K := by
    simp only [e, ContinuousLinearEquiv.outerDilatation_toContinuousLinearEquiv_trans,
      ContinuousLinearEquiv.outerDilatation_trans_toContinuousLinearEquiv]
    exact houtS
  have hin_e : e.innerDilatation ≤ K := by
    simp only [e, ContinuousLinearEquiv.innerDilatation_toContinuousLinearEquiv_trans,
      ContinuousLinearEquiv.innerDilatation_trans_toContinuousLinearEquiv]
    exact hinS
  exact ⟨e, hcomp_d, hdet_e, hout_e, hin_e⟩

/-- Main quasiregularity theorem for Zorich maps: for every `h : ZorichBaseMap`, `zorichMap h` is
`zorichDilatation h`-quasiregular on $\mathbb{R}^3$, with dilatation depending only on the
bi-Lipschitz constants of `h`. -/
theorem isQuasiregularOn_zorichMap :
    IsKQuasiregularOn (zorichDilatation h) (zorichMap h) univ := by
  set K := zorichDilatation h
  have hK1 : 1 ≤ K := zorichDilatation_ge_one h
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ‖fderiv ℝ (zorichMap h) x‖ ^ 3 ≤ K * (fderiv ℝ (zorichMap h) x).toLinearMap.det ∧
        (fderiv ℝ (zorichMap h) x).toLinearMap.det ≤
          K * (fderiv ℝ (zorichMap h) x).minNorm ^ 3 := by
    filter_upwards [zorichMap_ae_fderiv_equiv h] with x ⟨e, hd, hdet, hout, hin⟩
    rw [hd.fderiv]
    refine ⟨(e.opNorm_pow_le_outerDilatation_mul_det hdet).trans
        (mul_le_mul_of_nonneg_right hout hdet.le),
      (e.det_le_innerDilatation_mul_minNorm_pow hdet).trans
        (mul_le_mul_of_nonneg_right hin (pow_nonneg (ContinuousLinearMap.minNorm_nonneg _) 3))⟩
  refine isQuasiregularOn_of_locallyLipschitzOn hK1 hK1 isOpen_univ
    (locallyLipschitzOn_zorichMap h) ?_ ?_
  · rw [Measure.restrict_univ]; exact hae.mono fun _ hx ↦ hx.1
  · rw [Measure.restrict_univ]; exact hae.mono fun _ hx ↦ hx.2

end ZorichRegularityAndOpenness

end MeasureTheory
