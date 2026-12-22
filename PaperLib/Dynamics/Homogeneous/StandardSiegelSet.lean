module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SiegelReduction
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import PaperLib.GroupTheory.ArithmeticLattice.Lattice
import Mathlib.Data.Int.GCD
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Standard HKZ–Siegel Set and Borel Right Fundamental Domain in $\mathrm{SL}(d, \mathbb{R})$

This module defines the closed standard Siegel (HKZ/Lovász-reduced) set in
$\mathrm{SL}(d, \mathbb{R})$ and establishes its basic topological, determinant, covering, and
Borel fundamental-domain properties under standard Lean axioms.

1. **Standard Siegel set and Gram–Schmidt determinant identity**: we define
   `Dynamics.standardSiegelSet d` via the classical size-reduction inequalities
   $|u_{jk}| \le 1/2$ ($j < k$) and consecutive Gram–Schmidt norm ratios
   $\|w_k\|^2 \le 2 \|w_{k+1}\|^2$, prove that it is closed (hence Borel measurable) in
   $\mathrm{SL}(d, \mathbb{R})$, and prove the general determinant identity
   $|\det A| = \prod_k \|w_k\|$ together with its unimodular specialization
   $\prod_k \|w_k\| = 1$ for $g \in \mathrm{SL}(d, \mathbb{R})$.
2. **Exact HKZ reduction**: by induction on dimension using shortest nonzero lattice vectors
   (`Dynamics.exists_norm_eq_cosetMinkowskiSystole`), unimodular completion of primitive integer
   vectors via embedded $\mathrm{SL}(2, \mathbb{Z})$ Bézout sweeps, orthogonal projection onto
   $v_0^\perp$, and upper-unitriangular integer size reduction, every $g \in \mathrm{SL}(d,
   \mathbb{R})$ ($d \ge 1$) admits $\gamma \in \mathrm{SL}(d, \mathbb{Z})$ with
   $g \gamma \in \mathrm{standardSiegelSet}\ d$ (satisfying the sharper HKZ/Lovász constant
   $4/3 \le 2$).
3. **Borel right fundamental domain**: intersecting a Borel right fundamental domain for the
   discrete subgroup $\mathrm{SL}(d, \mathbb{Z}) \le \mathrm{SL}(d, \mathbb{R})$ with countable
   translates into `Dynamics.standardSiegelSet d` and disjointifying yields a Borel strict right
   fundamental domain $\Omega \subseteq \mathrm{standardSiegelSet}\ d$.

## Main declarations

- `Dynamics.standardSiegelSet`, `Dynamics.standardSiegelSet_def`,
  `Dynamics.mem_standardSiegelSet_iff`: the standard closed Siegel set in
  $\mathrm{SL}(d, \mathbb{R})$.
- `Dynamics.isClosed_standardSiegelSet`, `Dynamics.measurableSet_standardSiegelSet`: closedness
  and Borel measurability of `Dynamics.standardSiegelSet d`.
- `Dynamics.abs_det_eq_prod_norm_gramSchmidt_matrixCols`,
  `Dynamics.prod_norm_gramSchmidt_matrixCols_eq_one`: Gram–Schmidt determinant identities.
- `Dynamics.exists_mul_slInt_mem_standardSiegelSet`: right HKZ–Siegel covering of
  $\mathrm{SL}(d, \mathbb{R})$ by `Dynamics.specialLinearIntSubgroup d`.
- `Dynamics.exists_borel_rightFundamentalDomain_subset_standardSiegelSet`: existence of a Borel
  strict right fundamental domain for $\mathrm{SL}(d, \mathbb{Z})$ contained in
  `Dynamics.standardSiegelSet d`.

## References

* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixGroups RealInnerProductSpace

namespace Dynamics

/-! ### 1. Standard Siegel Set, Closedness, and Gram–Schmidt Determinant Identity -/

/-- The standard closed Siegel (HKZ/Lovász-reduced) set in $\mathrm{SL}(d, \mathbb{R})$:
matrices whose columns satisfy the Gram–Schmidt size-reduction bounds $|u_{jk}| \le 1/2$
($j < k$) and the consecutive norm inequalities $\|w_k\|^2 \le 2 \|w_{k+1}\|^2$. -/
def standardSiegelSet (d : ℕ) : Set SL(d, ℝ) :=
  {g : SL(d, ℝ) |
    (∀ j k : Fin d, j < k →
      |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
        ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| ≤ 1 / 2) ∧
    (∀ (k : Fin d) (hk : k.val + 1 < d),
      ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ 2 ≤
        2 * ‖gramSchmidt ℝ (matrixCols g.val) ⟨k.val + 1, hk⟩‖ ^ 2)}

/-- Definitional equation for `Dynamics.standardSiegelSet`. -/
theorem standardSiegelSet_def (d : ℕ) :
    standardSiegelSet d =
      {g : SL(d, ℝ) |
        (∀ j k : Fin d, j < k →
          |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| ≤ 1 / 2) ∧
        (∀ (k : Fin d) (hk : k.val + 1 < d),
          ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ 2 ≤
            2 * ‖gramSchmidt ℝ (matrixCols g.val) ⟨k.val + 1, hk⟩‖ ^ 2)} := by
  rfl

/-- Membership characterization for `Dynamics.standardSiegelSet`. -/
@[simp, grind =]
theorem mem_standardSiegelSet_iff {d : ℕ} {g : SL(d, ℝ)} :
    g ∈ standardSiegelSet d ↔
      (∀ j k : Fin d, j < k →
        |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| ≤ 1 / 2) ∧
      (∀ (k : Fin d) (hk : k.val + 1 < d),
        ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ 2 ≤
          2 * ‖gramSchmidt ℝ (matrixCols g.val) ⟨k.val + 1, hk⟩‖ ^ 2) := by
  rfl

section MatrixGramSchmidtHelpers

private lemma matrixCols_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    matrixCols (A * B) j = ∑ k : Fin d, B k j • matrixCols A k := by
  ext i
  simp only [matrixCols_apply_ofLp, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma linearIndependent_matrixCols {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) : LinearIndependent ℝ (matrixCols A) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : A.mulVec c = 0 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, matrixCols_apply_ofLp] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hA hmul) i

private lemma det_mul_map_slInt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (γ : SL(d, ℤ)) :
    (A * (Int.castRingHom ℝ).mapMatrix γ.val).det = A.det := by
  rw [Matrix.det_mul, ← RingHom.map_det, γ.property, map_one, mul_one]

private lemma mulVec_int_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {w : Fin d → ℤ} (hw : w ≠ 0) :
    WithLp.toLp 2 (A.mulVec fun i ↦ (w i : ℝ)) ≠ 0 := fun h0 ↦ by
  apply hw
  have hmul : A.mulVec (fun i ↦ (w i : ℝ)) = 0 := by
    ext i; exact congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) h0
  ext i; exact Int.cast_eq_zero.mp (congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hA hmul) i)

private lemma gramSchmidt_comp_linearIsometry {ι E F : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (f : ι → E) (k : ι) :
    gramSchmidt ℝ (U ∘ f) k = U (gramSchmidt ℝ f k) := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  rw [gramSchmidt_def, gramSchmidt_def, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Function.comp_apply, ih j (Finset.mem_Iio.mp hj), Submodule.starProjection_singleton,
    map_smul, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
    RCLike.ofReal_real_eq_id, id_eq]

private noncomputable def orthoMatrix {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (U (EuclideanSpace.basisFun (Fin d) ℝ j)).ofLp i

private lemma matrixCols_orthoMatrix_mul {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    matrixCols (orthoMatrix U * M) j = U (matrixCols M j) := by
  have hdecomp : matrixCols M j =
      ∑ k : Fin d, M k j • EuclideanSpace.basisFun (Fin d) ℝ k := by
    ext i
    simp [matrixCols_def, WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.basisFun_apply,
      Pi.single_apply]
  rw [hdecomp, map_sum]
  ext i
  rw [matrixCols_apply_ofLp, Matrix.mul_apply]
  simp only [WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, orthoMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma abs_det_orthoMatrix {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    |(orthoMatrix U).det| = 1 := by
  have horth : (orthoMatrix U)ᵀ * orthoMatrix U = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply, orthoMatrix, Matrix.of_apply]
    have hinner := U.inner_map_map (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ j)
    rw [PiLp.inner_apply] at hinner
    have hlhs : ∑ k : Fin d,
        (U (EuclideanSpace.basisFun (Fin d) ℝ i)).ofLp k *
          (U (EuclideanSpace.basisFun (Fin d) ℝ j)).ofLp k =
        ⟪EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ := by
      simpa [RCLike.inner_apply, mul_comm] using hinner
    rw [hlhs, OrthonormalBasis.inner_eq_ite, eq_comm]
  have hsq : (orthoMatrix U).det ^ 2 = 1 := by
    calc (orthoMatrix U).det ^ 2
        = (orthoMatrix U).det * (orthoMatrix U).det := sq _
      _ = (orthoMatrix U)ᵀ.det * (orthoMatrix U).det := by rw [Matrix.det_transpose]
      _ = ((orthoMatrix U)ᵀ * orthoMatrix U).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [horth, Matrix.det_one]
  nlinarith [sq_abs (orthoMatrix U).det, abs_nonneg (orthoMatrix U).det]

end MatrixGramSchmidtHelpers

/-- The standard Siegel set `Dynamics.standardSiegelSet d` is closed in
$\mathrm{SL}(d, \mathbb{R})$. -/
theorem isClosed_standardSiegelSet (d : ℕ) : IsClosed (standardSiegelSet d) := by
  have hcol_cont : ∀ j : Fin d, Continuous (fun g : SL(d, ℝ) ↦ matrixCols g.val j) := fun j ↦ by
    simp_rw [matrixCols_def]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply_apply i j).comp continuous_subtypeVal)
  have hgs_cont : ∀ k : Fin d,
      Continuous (fun g : SL(d, ℝ) ↦ gramSchmidt ℝ (matrixCols g.val) k) := fun k ↦
    continuous_iff_continuousAt.mpr fun g ↦
      (ContinuousWithinAt.gramSchmidt (s := Set.univ) k
        (fun i _ ↦ (hcol_cont i).continuousWithinAt)
        ((linearIndependent_matrixCols (A :=
            g.val) (by simp [g.property])).linearIndepOn _)).continuousAt
        Filter.univ_mem
  have h1 : IsClosed {g : SL(d, ℝ) | ∀ j k : Fin d, j < k →
      |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
        ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| ≤ 1 / 2} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
    refine ((hgs_cont j).inner (hcol_cont k) |>.div ((hgs_cont j).norm.pow 2) fun g ↦ ?_).abs
    have hne := gramSchmidt_ne_zero j (linearIndependent_matrixCols (A :=
        g.val) (by simp [g.property]))
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have h2 : IsClosed {g : SL(d, ℝ) | ∀ (k : Fin d) (hk : k.val + 1 < d),
      ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ 2 ≤
        2 * ‖gramSchmidt ℝ (matrixCols g.val) ⟨k.val + 1, hk⟩‖ ^ 2} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦
      isClosed_le ((hgs_cont k).norm.pow 2)
        (continuous_const.mul ((hgs_cont ⟨k.val + 1, hk⟩).norm.pow 2))
  rw [standardSiegelSet_def]
  exact h1.inter h2

/-- The standard Siegel set `Dynamics.standardSiegelSet d` is Borel measurable in
$\mathrm{SL}(d, \mathbb{R})$. -/
theorem measurableSet_standardSiegelSet (d : ℕ) : MeasurableSet (standardSiegelSet d) :=
  (isClosed_standardSiegelSet d).measurableSet

/-- **Gram–Schmidt determinant identity**: for every real $d \times d$ matrix $A$, the absolute
value of $\det A$ equals the product of the norms of the Gram–Schmidt orthogonalization of its
columns. -/
theorem abs_det_eq_prod_norm_gramSchmidt_matrixCols {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    |A.det| = ∏ k : Fin d, ‖gramSchmidt ℝ (matrixCols A) k‖ := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
  let b := gramSchmidtOrthonormalBasis hdim (matrixCols A)
  have htoMat : b.toBasis.toMatrix (matrixCols A) = orthoMatrix b.repr * A := by
    ext i j
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      (matrixCols_orthoMatrix_mul b.repr A j)
    simpa [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      matrixCols_apply_ofLp] using hcol.symm
  have hdet_eq : (orthoMatrix b.repr).det * A.det =
      ∏ k : Fin d, ⟪b k, matrixCols A k⟫_ℝ := by
    calc (orthoMatrix b.repr).det * A.det
        = (orthoMatrix b.repr * A).det := (Matrix.det_mul _ _).symm
      _ = (b.toBasis.toMatrix (matrixCols A)).det := by rw [htoMat]
      _ = b.toBasis.det (matrixCols A) := (b.toBasis.det_apply (matrixCols A)).symm
      _ = ∏ k : Fin d, ⟪b k, matrixCols A k⟫_ℝ := gramSchmidtOrthonormalBasis_det hdim _
  have hterm : ∀ k : Fin d,
      ⟪b k, matrixCols A k⟫_ℝ = ‖gramSchmidt ℝ (matrixCols A) k‖ := fun k ↦ by
    by_cases h0 : gramSchmidtNormed ℝ (matrixCols A) k = 0
    · have hw0 : gramSchmidt ℝ (matrixCols A) k = 0 := by
        rw [gramSchmidtNormed] at h0
        rcases smul_eq_zero.mp h0 with hinv | hw
        · exact norm_eq_zero.mp (inv_eq_zero.mp hinv)
        · exact hw
      rw [inner_gramSchmidtOrthonormalBasis_eq_zero hdim h0 k, hw0, norm_zero]
    · rw [gramSchmidtOrthonormalBasis_apply hdim h0,
        inner_gramSchmidtNormed_eq_norm (matrixCols A) k, RCLike.ofReal_real_eq_id, id_eq]
  simp_rw [hterm] at hdet_eq
  calc |A.det| = |(orthoMatrix b.repr).det| * |A.det| := by rw [abs_det_orthoMatrix, one_mul]
    _ = |(orthoMatrix b.repr).det * A.det| := (abs_mul _ _).symm
    _ = |∏ k : Fin d, ‖gramSchmidt ℝ (matrixCols A) k‖| := by rw [hdet_eq]
    _ = ∏ k : Fin d, ‖gramSchmidt ℝ (matrixCols A) k‖ :=
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- For every $g \in \mathrm{SL}(d, \mathbb{R})$, the Gram–Schmidt orthogonalization of its
columns has product of norms equal to $1$. -/
theorem prod_norm_gramSchmidt_matrixCols_eq_one {d : ℕ} (g : SL(d, ℝ)) :
    ∏ k : Fin d, ‖gramSchmidt ℝ (matrixCols g.val) k‖ = 1 := by
  have h := abs_det_eq_prod_norm_gramSchmidt_matrixCols g.val
  rw [g.property, abs_one] at h
  exact h.symm

/-! ### 2. Exact HKZ Reduction for $\mathrm{SL}(d, \mathbb{R})$ -/

section HKZReductionHelpers

private def bezoutSL2 (x y : ℤ) : SL(2, ℤ) :=
  if h : x = 0 ∧ y = 0 then 1
  else
    let d : ℤ := (Int.gcd x y : ℤ)
    ⟨!![Int.gcdA x y, Int.gcdB x y; -(y / d), x / d], by
      have hd_ne : d ≠ 0 := Int.natCast_ne_zero.mpr fun h0 ↦
        h ⟨(Int.gcd_eq_zero_iff.mp h0).1, (Int.gcd_eq_zero_iff.mp h0).2⟩
      have hdp : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := x) (b := y))
      have hdq : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := x) (b := y))
      have hdet : Int.gcdA x y * (x / d) + Int.gcdB x y * (y / d) = 1 :=
        mul_left_cancel₀ hd_ne <| by
          calc d * (Int.gcdA x y * (x / d) + Int.gcdB x y * (y / d))
              = (d * (x / d)) * Int.gcdA x y + (d * (y / d)) * Int.gcdB x y := by ring
            _ = x * Int.gcdA x y + y * Int.gcdB x y := by rw [hdp, hdq]
            _ = d * 1 := by rw [← Int.gcd_eq_gcd_ab x y, mul_one]
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith⟩

private lemma bezoutSL2_mulVec (x y : ℤ) :
    (bezoutSL2 x y).val.mulVec ![x, y] 0 = (Int.gcd x y : ℤ) ∧
      (bezoutSL2 x y).val.mulVec ![x, y] 1 = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; simp [bezoutSL2, Matrix.mulVec, dotProduct]
  · set d : ℤ := (Int.gcd x y : ℤ)
    have hb : (bezoutSL2 x y).val = !![Int.gcdA x y, Int.gcdB x y; -(y / d), x / d] := by
      simp [bezoutSL2, h, d]
    have hdp : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := x) (b := y))
    have hdq : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := x) (b := y))
    rw [hb]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [Int.gcd_eq_gcd_ab x y], by
      calc -(y / d) * x + (x / d) * y
          = -(y / d) * (d * (x / d)) + (x / d) * (d * (y / d)) := by rw [hdp, hdq]
        _ = 0 := by ring⟩

private def embedSL2Equiv {m : ℕ} (j : Fin (m + 2)) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))).trans (Equiv.swap ⟨1, by omega⟩ j)

private def embedSL2 {m : ℕ} (j : Fin (m + 2)) (M : SL(2, ℤ)) : SL(m + 2, ℤ) :=
  ⟨(Matrix.fromBlocks M.val (0 : Matrix (Fin 2) (Fin m) ℤ) 0 1).submatrix
      (embedSL2Equiv j).symm (embedSL2Equiv j).symm, by
    rw [Matrix.det_submatrix_equiv_self (embedSL2Equiv j).symm, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, M.property]⟩

private lemma embedSL2Equiv_inl {m : ℕ} {j : Fin (m + 2)} (hj : j ≠ 0) :
    embedSL2Equiv j (Sum.inl 0) = 0 ∧ embedSL2Equiv j (Sum.inl 1) = j := by
  have hi1 : (1 : Fin (m + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  have h0 : (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))) (Sum.inl (0 : Fin 2)) =
      (0 : Fin (m + 2)) := by ext; simp [finSumFinEquiv]
  have h1 : (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))) (Sum.inl (1 : Fin 2)) =
      ⟨1, by omega⟩ := by ext; simp [finSumFinEquiv]
  refine ⟨?_, by simp [embedSL2Equiv, h1]⟩
  simp only [embedSL2Equiv, Equiv.trans_apply, h0]
  exact Equiv.swap_apply_of_ne_of_ne hi1.symm hj.symm

private lemma embedSL2_mulVec_apply {m : ℕ} (j : Fin (m + 2)) (M : SL(2, ℤ))
    (v : Fin (m + 2) → ℤ) (x : Fin 2 ⊕ Fin m) :
    (embedSL2 j M).val.mulVec v (embedSL2Equiv j x) =
      (Matrix.fromBlocks M.val (0 : Matrix (Fin 2) (Fin m) ℤ) 0 1).mulVec
        (v ∘ embedSL2Equiv j) x := by
  simp only [embedSL2, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (embedSL2Equiv j)]
  simp

private lemma embedSL2_mulVec {m : ℕ} {j : Fin (m + 2)} (hj : j ≠ 0) (M : SL(2, ℤ))
    (v : Fin (m + 2) → ℤ) :
    (embedSL2 j M).val.mulVec v 0 = M.val.mulVec ![v 0, v j] 0 ∧
      (embedSL2 j M).val.mulVec v j = M.val.mulVec ![v 0, v j] 1 ∧
      ∀ i : Fin (m + 2), i ≠ 0 → i ≠ j → (embedSL2 j M).val.mulVec v i = v i := by
  obtain ⟨he0, he1⟩ := embedSL2Equiv_inl hj
  have hinl : ∀ a : Fin 2,
      (embedSL2 j M).val.mulVec v (embedSL2Equiv j (Sum.inl a)) = M.val.mulVec ![v 0, v j] a :=
    fun a ↦ by
      rw [embedSL2_mulVec_apply]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, he0, he1]
  refine ⟨by simpa [he0] using hinl 0, by simpa [he1] using hinl 1, fun i hi0 hij ↦ ?_⟩
  rcases h : (embedSL2Equiv j).symm i with a | k
  · have hi : embedSL2Equiv j (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
    fin_cases a
    · exact absurd (he0.symm.trans hi).symm hi0
    · exact absurd (he1.symm.trans hi).symm hij
  · have hi : embedSL2Equiv j (Sum.inr k) = i := by rw [← h, Equiv.apply_symm_apply]
    rw [← hi, embedSL2_mulVec_apply]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma exists_slInt_mulVec_eq_single_zero {m : ℕ} (z : Fin (m + 2) → ℤ) (hz0 : z ≠ 0)
    (hprim : ∀ p : ℕ, 2 ≤ p → ¬ ∀ i : Fin (m + 2), (p : ℤ) ∣ z i) :
    ∃ γ : SL(m + 2, ℤ), γ.val.mulVec (Pi.single 0 1) = z := by
  have hsweep : ∀ k : ℕ, k ≤ m + 1 →
      ∃ U : SL(m + 2, ℤ),
        (1 ≤ k → 0 ≤ U.val.mulVec z 0) ∧
        ∀ i : Fin (m + 2), 0 < i.val → i.val ≤ k → U.val.mulVec z i = 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨1, fun h ↦ absurd h (by omega), fun i hi hle ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨U₀, _, hU₀⟩ := ih (by omega)
      let v : Fin (m + 2) → ℤ := U₀.val.mulVec z
      let j : Fin (m + 2) := ⟨k + 1, by omega⟩
      have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
      let M : SL(2, ℤ) := bezoutSL2 (v 0) (v j)
      obtain ⟨hm0, hmj, hmo⟩ := embedSL2_mulVec hj M v
      obtain ⟨hb0, hb1⟩ := bezoutSL2_mulVec (v 0) (v j)
      refine ⟨embedSL2 j M * U₀, fun _ ↦ ?_, fun i hi0 hile ↦ ?_⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hm0, hb0]
        exact Int.natCast_nonneg _
      · rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
        by_cases hij : i = j
        · subst hij; rw [hmj, hb1]
        · have hi0' : i ≠ 0 := by intro h; subst h; simp at hi0
          rw [hmo i hi0' hij]
          have hne : i.val ≠ k + 1 := fun hv ↦ hij (Fin.ext hv)
          exact hU₀ i hi0 (by omega)
  obtain ⟨U, hpos, hzero⟩ := hsweep (m + 1) le_rfl
  set d : ℤ := U.val.mulVec z 0
  have hd_nn : 0 ≤ d := hpos (by omega)
  have hUz : U.val.mulVec z = Pi.single 0 d := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [d]
    · have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
      simp [hi, hzero i hi0 (by have := i.isLt; omega)]
  have hz_eq : z = U⁻¹.val.mulVec (Pi.single 0 d) := by
    rw [← hUz, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hd_dvd : ∀ i : Fin (m + 2), (d.toNat : ℤ) ∣ z i := fun i ↦ by
    rw [Int.toNat_of_nonneg hd_nn, hz_eq]
    exact ⟨U⁻¹.val i 0, by simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]⟩
  have hd_ne0 : d ≠ 0 := fun hd0 ↦
    hz0 (by rw [hz_eq, hd0, Pi.single_zero, Matrix.mulVec_zero])
  have hd_lt2 : d.toNat < 2 := by
    by_contra hge; exact hprim d.toNat (Nat.le_of_not_lt hge) hd_dvd
  have hd_eq1 : d = 1 := by omega
  exact ⟨U⁻¹, by rw [hz_eq, hd_eq1]⟩

private lemma gramSchmidt_blockUpper_zero {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0) :
    gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 ∧
      ‖gramSchmidt ℝ (matrixCols M) 0‖ = |M 0 0| := by
  have hg0 : gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 :=
    gramSchmidt_bot ℝ (matrixCols M)
  refine ⟨hg0, ?_⟩
  rw [hg0, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have htail : ∑ i : Fin (m + 1), ‖(matrixCols M 0).ofLp i.succ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
  rw [htail, add_zero, matrixCols_apply_ofLp, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma gramSchmidt_blockUpper_succ {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM00 : M 0 0 ≠ 0) (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ i j : Fin (m + 1), B i j = M i.succ j.succ) :
    ∀ k : Fin (m + 1),
      (gramSchmidt ℝ (matrixCols M) k.succ).ofLp 0 = 0 ∧
      ∀ i : Fin (m + 1),
        (gramSchmidt ℝ (matrixCols M) k.succ).ofLp i.succ =
          (gramSchmidt ℝ (matrixCols B) k).ofLp i := by
  intro k
  induction k using WellFoundedLT.induction with | ind k ih =>
  have hg0 : gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 := gramSchmidt_bot ℝ (matrixCols M)
  have hnorm0 : ‖gramSchmidt ℝ (matrixCols M) 0‖ ^ 2 = M 0 0 ^ 2 := by
    rw [(gramSchmidt_blockUpper_zero M h0).2, sq_abs]
  have hinner0 : ∀ v : EuclideanSpace ℝ (Fin (m + 2)),
      ⟪gramSchmidt ℝ (matrixCols M) 0, v⟫_ℝ = M 0 0 * v.ofLp 0 := fun v ↦ by
    rw [hg0, PiLp.inner_apply, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ ↦ by simp [h0 i]), add_zero, matrixCols_apply_ofLp,
      RCLike.inner_apply, conj_trivial, mul_comm]
  have hIio_eq : Finset.Iio k.succ = insert 0 ((Finset.Iio k).image Fin.succ) := by
    ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image]
    exact Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_lt_succ_iff]) j
  have hgs : gramSchmidt ℝ (matrixCols M) k.succ =
      matrixCols M k.succ - (M 0 k.succ / M 0 0) • matrixCols M 0 -
      ∑ j ∈ Finset.Iio k,
        (⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2) • gramSchmidt ℝ (matrixCols M) j.succ := by
    rw [gramSchmidt_def, hIio_eq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h), sub_add_eq_sub_sub]
    congr 1
    · congr 1
      rw [Submodule.starProjection_singleton, hinner0, hnorm0, hg0, matrixCols_apply_ofLp,
        RCLike.ofReal_real_eq_id, id_eq]
      congr 1; field_simp [hM00]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.starProjection_singleton]; rfl
  have hinner_eq : ∀ j ∈ Finset.Iio k,
      ⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ =
        ⟪gramSchmidt ℝ (matrixCols B) j, matrixCols B k⟫_ℝ := fun j hj ↦ by
    have hjlt : j < k := Finset.mem_Iio.mp hj
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, (ih j hjlt).1,
      inner_zero_left, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(ih j hjlt).2 i, matrixCols_apply_ofLp, matrixCols_apply_ofLp, hB i k]
  have hnorm_eq : ∀ j ∈ Finset.Iio k,
      ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2 = ‖gramSchmidt ℝ (matrixCols B) j‖ ^ 2 :=
    fun j hj ↦ by
    have hjlt : j < k := Finset.mem_Iio.mp hj
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      (ih j hjlt).1, norm_zero, zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(ih j hjlt).2 i]
  constructor
  · rw [hgs, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
      matrixCols_apply_ofLp]
    rw [Finset.sum_eq_zero (fun j hj ↦ by rw [(ih j (Finset.mem_Iio.mp hj)).1, mul_zero]),
      sub_zero, div_mul_cancel₀ _ hM00, sub_self]
  · intro i
    rw [hgs, gramSchmidt_def, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
      matrixCols_apply_ofLp, h0 i, mul_zero, sub_zero, hB i k]
    refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Submodule.starProjection_singleton, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hinner_eq j hj, hnorm_eq j hj, (ih j (Finset.mem_Iio.mp hj)).2 i]
    rfl

private lemma gramSchmidt_blockUpper_norm_succ {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM00 : M 0 0 ≠ 0) (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ i j : Fin (m + 1), B i j = M i.succ j.succ) (k : Fin (m + 1)) :
    ‖gramSchmidt ℝ (matrixCols M) k.succ‖ = ‖gramSchmidt ℝ (matrixCols B) k‖ := by
  have h := gramSchmidt_blockUpper_succ M hM00 h0 B hB k
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ, h.1, norm_zero,
    zero_pow two_ne_zero, zero_add]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by rw [h.2 i])

private lemma starProjection_sum_self_of_mem_span {d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin d)) (k : Fin d)
    (hli : ∀ j < k, gramSchmidt ℝ f j ≠ 0)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Submodule.span ℝ (f '' Set.Iio k)) :
    ∑ j ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ f j).starProjection v = v := by
  rw [← span_gramSchmidt_Iio ℝ f k] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by simp only [map_add, Finset.sum_add_distrib, hx, hy])
    (fun _ _ _ hx ↦ by simp only [map_smul, ← Finset.smul_sum, hx]) hv
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.sum_eq_single i]
  · rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id,
      id_eq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hli i hi))), one_smul]
  · intro j _ hji
    rw [Submodule.starProjection_singleton, gramSchmidt_orthogonal ℝ f hji, zero_div, zero_smul]
  · intro hi'; exact absurd (Finset.mem_Iio.mpr hi) hi'

private lemma gramSchmidt_mul_upperUnitriangular {d : ℕ}
    (A U : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (hdiag : ∀ i : Fin d, U i i = 1) (hlow : ∀ i j : Fin d, j < i → U i j = 0) :
    ∀ k : Fin d, gramSchmidt ℝ (matrixCols (A * U)) k = gramSchmidt ℝ (matrixCols A) k := by
  have hli := linearIndependent_matrixCols hA
  intro k
  induction k using WellFoundedLT.induction with | ind k ih =>
  have hcol : matrixCols (A * U) k =
      matrixCols A k + ∑ i ∈ Finset.Iio k, U i k • matrixCols A i := by
    rw [matrixCols_mul, ← one_smul ℝ (matrixCols A k), ← hdiag k,
      ← Finset.sum_insert (f := fun i : Fin d ↦ U i k • matrixCols A i)
        (Finset.notMem_Iio_self (b := k))]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_Iio, not_or, not_lt] at hi
    rw [hlow i k (lt_of_le_of_ne hi.2 (Ne.symm hi.1)), zero_smul]
  have hmem : ∑ i ∈ Finset.Iio k, U i k • matrixCols A i ∈
      Submodule.span ℝ (matrixCols A '' Set.Iio k) :=
    Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
  rw [gramSchmidt_def, gramSchmidt_def,
    Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_Iio.mp hj), hcol]]
  simp_rw [map_add, Finset.sum_add_distrib]
  rw [starProjection_sum_self_of_mem_span (matrixCols A) k (fun j _ ↦ gramSchmidt_ne_zero j hli)
    hmem, hcol, add_sub_add_right_eq_sub]

private def rowShearSLInt {d : ℕ} (r : Fin d) (m : Fin d → ℤ) : SL(d, ℤ) :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else if i = r ∧ r < j then m j else 0, by
    rw [Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬ (i = r ∧ r < j) := fun ⟨hir, hrj⟩ ↦ by
        subst hir; exact not_lt.mpr hij.le hrj
      simp [hne, hnot]⟩

private lemma exists_upperUnitriangular_size_reduced {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    ∃ U : SL(d, ℤ),
      (∀ k : Fin d,
        gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) k =
          gramSchmidt ℝ (matrixCols A) k) ∧
      (∀ j k : Fin d, j < k →
        |⟪gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) j,
          matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val) k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) j‖ ^ 2| ≤
          1 / 2) := by
  let act (U : SL(d, ℤ)) : Matrix (Fin d) (Fin d) ℝ := A * (Int.castRingHom ℝ).mapMatrix U.val
  have hstep : ∀ s : ℕ, s ≤ d → ∃ U : SL(d, ℤ),
      (∀ k : Fin d, gramSchmidt ℝ (matrixCols (act U)) k = gramSchmidt ℝ (matrixCols A) k) ∧
      (∀ j k : Fin d, d - s ≤ j.val → j < k →
        |⟪gramSchmidt ℝ (matrixCols (act U)) j, matrixCols (act U) k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols (act U)) j‖ ^ 2| ≤ 1 / 2) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨1, fun k ↦ by simp [act], fun j _ hj _ ↦ by have := j.isLt; omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨U₀, hgs₀, hred₀⟩ := ih (by omega)
      have hH₀_det : (act U₀).det ≠ 0 := by rw [det_mul_map_slInt]; exact hA
      let r : Fin d := ⟨d - (s + 1), by omega⟩
      let m : Fin d → ℤ := fun k ↦
        -round (⟪gramSchmidt ℝ (matrixCols (act U₀)) r, matrixCols (act U₀) k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols (act U₀)) r‖ ^ 2)
      let T : SL(d, ℤ) := rowShearSLInt r m
      let TR : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix T.val
      have hT_diag : ∀ i : Fin d, TR i i = 1 := fun i ↦ by
        simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply]
      have hT_low : ∀ i j : Fin d, j < i → TR i j = 0 := fun i j hij ↦ by
        have hne : i ≠ j := ne_of_gt hij
        have hnot : ¬ (i = r ∧ r < j) := fun ⟨hir, hrj⟩ ↦ by
          subst hir; exact not_lt.mpr hij.le hrj
        simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply, hne, hnot]
      have hH_eq : act (U₀ * T) = act U₀ * TR := by
        dsimp only [act, TR]
        rw [Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
      have hgs_T : ∀ k : Fin d,
          gramSchmidt ℝ (matrixCols (act U₀ * TR)) k = gramSchmidt ℝ (matrixCols (act U₀)) k :=
        gramSchmidt_mul_upperUnitriangular (act U₀) TR hH₀_det hT_diag hT_low
      have hcol_T : ∀ k : Fin d, r < k →
          matrixCols (act U₀ * TR) k =
            matrixCols (act U₀) k + (m k : ℝ) • matrixCols (act U₀) r :=
        fun k hrk ↦ by
        rw [matrixCols_mul, Finset.sum_eq_add k r (ne_of_gt hrk)
          (fun i _ ⟨hik, hir⟩ ↦ by simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply, hik, hir])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim),
          hT_diag k, one_smul]
        simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply, ne_of_lt hrk, hrk]
      refine ⟨U₀ * T, fun k ↦ by rw [hH_eq, hgs_T, hgs₀], fun j k hj hjk ↦ ?_⟩
      rw [hH_eq, hgs_T j]
      by_cases hjr : j = r
      · subst hjr
        rw [hcol_T k hjk, inner_add_right, inner_smul_right, add_div]
        have hnorm_ne : ‖gramSchmidt ℝ (matrixCols (act U₀)) r‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (gramSchmidt_ne_zero r (linearIndependent_matrixCols hH₀_det)))
        rw [inner_gramSchmidt_eq_norm_sq (matrixCols (act U₀)) r, RCLike.ofReal_real_eq_id, id_eq,
          mul_div_cancel_right₀ _ hnorm_ne]
        simpa [m, sub_eq_add_neg] using
          abs_sub_round (⟪gramSchmidt ℝ (matrixCols (act U₀)) r, matrixCols (act U₀) k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols (act U₀)) r‖ ^ 2)
      · have hgt : r < j := by
          have : j.val ≠ r.val := fun hv ↦ hjr (Fin.ext hv)
          change r.val < j.val; dsimp only [r] at this ⊢; omega
        rw [hcol_T k (lt_trans hgt hjk), inner_add_right, inner_smul_right,
          gramSchmidt_inv_triangular ℝ (matrixCols (act U₀)) hgt, mul_zero, add_zero]
        exact hred₀ j k (by have hlt : r.val < j.val := hgt; dsimp only [r] at hlt; omega) hjk
  obtain ⟨U, hgs, hred⟩ := hstep d le_rfl
  exact ⟨U, hgs, fun j k hjk ↦ hred j k (by simp) hjk⟩

private def blockOneSLInt {m : ℕ} (γ : SL(m + 1, ℤ)) : SL(m + 2, ℤ) :=
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ γ.val i' j') j) i
  ⟨M, by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ ↦ by simp [M]), add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, M, Matrix.of_apply, Fin.cases_zero]
    have hsub : M.submatrix (0 : Fin (m + 2)).succAbove Fin.succ = γ.val := by
      ext i j; simp [M, Fin.succAbove_zero]
    rw [hsub, γ.property]⟩

private lemma exists_shortest_primitive_gl {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      (∀ p : ℕ, 2 ≤ p → ¬ ∀ i : Fin d, (p : ℤ) ∣ z i) ∧
      ∀ w : Fin d → ℤ, w ≠ 0 →
        ‖WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ))‖ ≤
          ‖WithLp.toLp 2 (A.mulVec fun i ↦ (w i : ℝ))‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hdet_pos : 0 < |A.det| := abs_pos.mpr hA
  let s : ℝ := |A.det| ^ (-((m + 1 : ℕ) : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hdet_pos _
  let sgn : Fin (m + 1) → ℤ := Fin.cases (if A.det < 0 then -1 else 1) fun _ ↦ 1
  have hsgn_sq : ∀ i : Fin (m + 1), sgn i * sgn i = 1 :=
    Fin.cases (by dsimp only [sgn]; split_ifs <;> norm_num) fun _ ↦ by simp [sgn]
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal fun i ↦ (sgn i : ℝ)
  have hdet_AD : (A * D).det = |A.det| := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
    by_cases hneg : A.det < 0
    · simp [sgn, hneg, abs_of_neg hneg]
    · simp [sgn, hneg, abs_of_nonneg (not_lt.mp hneg)]
  have hs_pow : s ^ (m + 1) = |A.det|⁻¹ := by
    rw [← Real.rpow_natCast s (m + 1), ← Real.rpow_mul hdet_pos.le,
      neg_mul, inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one]
  let g' : SL(m + 1, ℝ) := ⟨s • (A * D), by
    rw [Matrix.det_smul, Fintype.card_fin, hdet_AD, hs_pow, inv_mul_cancel₀ hdet_pos.ne']⟩
  have hg'_mul : ∀ v : Fin (m + 1) → ℤ,
      WithLp.toLp 2 (g'.val.mulVec fun i ↦ ((sgn i * v i : ℤ) : ℝ)) =
        s • WithLp.toLp 2 (A.mulVec fun i ↦ (v i : ℝ)) := fun v ↦ by
    have hg'1 : g'.val = s • (A * D) := rfl
    ext i; rw [hg'1]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.mul_apply, D, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : (sgn j : ℝ) * (sgn j : ℝ) = 1 := by exact_mod_cast hsgn_sq j
    rw [Int.cast_mul]; linear_combination s * A i j * (v j : ℝ) * hsq
  obtain ⟨v', hv'_mem, hv'_ne, hv'_eq⟩ :=
    exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g')
  obtain ⟨z', hz'⟩ := mem_unimodularLatticeOfMatrix_iff.mp
    (unimodularLatticeOfCoset_mk g' ▸ hv'_mem)
  let z : Fin (m + 1) → ℤ := fun i ↦ sgn i * z' i
  have hAz_eq : v' = s • WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) := by
    have hzz' : ∀ i : Fin (m + 1), sgn i * z i = z' i := fun i ↦ by
      dsimp only [z]; rw [← mul_assoc, hsgn_sq i, one_mul]
    rw [← hz', ← hg'_mul z]; congr 1; ext i; simp [Matrix.mulVec, dotProduct, hzz']
  have hz_ne0 : z ≠ 0 := fun h0 ↦ hv'_ne <| by
    have hzero : (fun i : Fin (m + 1) ↦ ((0 : Fin (m + 1) → ℤ) i : ℝ)) = 0 := by ext i; simp
    rw [hAz_eq, h0, hzero, Matrix.mulVec_zero]; simp
  have hmin : ∀ w : Fin (m + 1) → ℤ, w ≠ 0 →
      ‖WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ))‖ ≤
        ‖WithLp.toLp 2 (A.mulVec fun i ↦ (w i : ℝ))‖ := by
    intro w hw0
    let w' : Fin (m + 1) → ℤ := fun i ↦ sgn i * w i
    let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (g'.val.mulVec fun i ↦ (w' i : ℝ))
    have hu_eq : u = s • WithLp.toLp 2 (A.mulVec fun i ↦ (w i : ℝ)) := hg'_mul w
    have hle : ‖v'‖ ≤ ‖u‖ := by
      rw [hv'_eq, cosetMinkowskiSystole_mk]
      exact minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff.mpr ⟨w', rfl⟩)
        (hu_eq ▸ smul_ne_zero hs_pos.ne' (mulVec_int_ne_zero hA hw0))
    rw [hAz_eq, hu_eq, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le] at hle
    exact le_of_mul_le_mul_left hle hs_pos
  have hprim : ∀ p : ℕ, 2 ≤ p → ¬ ∀ i : Fin (m + 1), (p : ℤ) ∣ z i := by
    intro p hp hdiv
    let w : Fin (m + 1) → ℤ := fun i ↦ z i / (p : ℤ)
    have hpw : ∀ i, (p : ℤ) * w i = z i := fun i ↦ Int.mul_ediv_cancel' (hdiv i)
    have hw_ne : w ≠ 0 := fun h0 ↦ hz_ne0 (funext fun i ↦ by rw [← hpw i, h0]; simp)
    have hAz_pw : WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) =
        (p : ℝ) • WithLp.toLp 2 (A.mulVec fun i ↦ (w i : ℝ)) := by
      ext i
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hpw j, Int.cast_mul, Int.cast_natCast]; ring
    have hAw_pos : 0 < ‖WithLp.toLp 2 (A.mulVec fun i ↦ (w i : ℝ))‖ :=
      norm_pos_iff.mpr (mulVec_int_ne_zero hA hw_ne)
    have hle := hmin w hw_ne
    rw [hAz_pw, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg p)] at hle
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith
  exact ⟨z, hz_ne0, hprim, hmin⟩

private lemma exists_slInt_hkz_reduced : ∀ d : ℕ, 1 ≤ d →
    ∀ A : Matrix (Fin d) (Fin d) ℝ, A.det ≠ 0 →
      ∃ γ : SL(d, ℤ),
        (∀ j k : Fin d, j < k →
          |⟪gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) j,
            matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val) k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) j‖ ^ 2| ≤
            1 / 2) ∧
        (∀ (k : Fin d) (hk : k.val + 1 < d),
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) k‖ ^ 2 ≤
            (4 / 3 : ℝ) *
              ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val))
                ⟨k.val + 1, hk⟩‖ ^ 2) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ m ih =>
    intro _ A hA
    rcases m with _ | m
    · exact ⟨1, fun j k hjk ↦ by omega, fun k hk ↦ by omega⟩
    · obtain ⟨z, hz0, hprim, hmin⟩ := exists_shortest_primitive_gl (by omega) A hA
      obtain ⟨γ₁, hγ₁⟩ := exists_slInt_mulVec_eq_single_zero z hz0 hprim
      let A₁ := A * (Int.castRingHom ℝ).mapMatrix γ₁.val
      have hA₁_det : A₁.det = A.det := det_mul_map_slInt A γ₁
      have hcol0 : matrixCols A₁ 0 = WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) := by
        ext i
        simp only [matrixCols_apply_ofLp, A₁, Matrix.mul_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show γ₁.val k 0 = z k by
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hγ₁ k]
      let v₀ := matrixCols A₁ 0
      have hv₀_pos : 0 < ‖v₀‖ :=
        norm_pos_iff.mpr ((linearIndependent_matrixCols (hA₁_det.symm ▸ hA)).ne_zero 0)
      have hu₀_orth :
          Orthonormal ℝ (({0} : Set (Fin (m + 2))).domRestrict fun _ ↦ ‖v₀‖⁻¹ • v₀) := by
        rw [orthonormal_iff_ite]; intro i j
        obtain rfl : i = j := Subtype.ext (i.property.trans j.property.symm)
        simp only [Set.domRestrict_apply, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, ↓reduceIte]
        field_simp [hv₀_pos.ne']
      obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (E := EuclideanSpace ℝ (Fin (m + 2))) (by simp) hu₀_orth
      let U := b.repr
      let Q := orthoMatrix U
      let M₁ := Q * A₁
      have hUv0 : U v₀ = ‖v₀‖ • EuclideanSpace.basisFun (Fin (m + 2)) ℝ 0 := by
        have hv0_eq : v₀ = ‖v₀‖ • b 0 := by
          rw [hb0 0 rfl, smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
        conv_lhs => rw [hv0_eq, map_smul]
        exact congrArg (‖v₀‖ • ·) (by
          ext i; simp [U, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_self])
      have hM₁_00 : M₁ 0 0 = ‖v₀‖ := by
        simpa [M₁, Q, v₀, hUv0, EuclideanSpace.basisFun_apply] using
          congrArg (·.ofLp 0) (matrixCols_orthoMatrix_mul U A₁ 0)
      have hM₁_col0 : ∀ i : Fin (m + 1), M₁ i.succ 0 = 0 := fun i ↦ by
        simpa [M₁, Q, v₀, hUv0, EuclideanSpace.basisFun_apply] using
          congrArg (·.ofLp i.succ) (matrixCols_orthoMatrix_mul U A₁ 0)
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦ M₁ i.succ j.succ
      have hM₁_det : M₁.det = ‖v₀‖ * B.det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
          Finset.sum_eq_zero (fun i _ ↦ by simp [hM₁_col0 i]), add_zero, hM₁_00]
        simp only [Fin.val_zero, pow_zero, one_mul]
        exact congrArg (‖v₀‖ * Matrix.det ·) (by ext i j; simp [B, Fin.succAbove_zero])
      have hB_det : B.det ≠ 0 := fun h0 ↦ by
        have h1 : |M₁.det| = |A.det| := by
          rw [show M₁.det = Q.det * A₁.det from Matrix.det_mul Q A₁, abs_mul,
            abs_det_orthoMatrix, one_mul, hA₁_det]
        rw [hM₁_det, h0, mul_zero, abs_zero] at h1
        exact hA (abs_eq_zero.mp h1.symm)
      obtain ⟨γ', _, hγ'_ratio⟩ := ih (by omega) B hB_det
      let γ₂ := blockOneSLInt γ'
      let A₂ := A * (Int.castRingHom ℝ).mapMatrix (γ₁ * γ₂).val
      let M₂ := M₁ * (Int.castRingHom ℝ).mapMatrix γ₂.val
      have hM₂_00 : M₂ 0 0 = ‖v₀‖ := by
        dsimp only [M₂]; rw [Matrix.mul_apply, Fin.sum_univ_succ,
          Finset.sum_eq_zero (fun i _ ↦ by simp [γ₂, blockOneSLInt]), add_zero, hM₁_00]
        simp [γ₂, blockOneSLInt]
      have hM₂_col0 : ∀ i : Fin (m + 1), M₂ i.succ 0 = 0 := fun i ↦ by
        dsimp only [M₂]; rw [Matrix.mul_apply, Fin.sum_univ_succ,
          Finset.sum_eq_zero (fun k _ ↦ by simp [γ₂, blockOneSLInt]), add_zero, hM₁_col0 i,
          zero_mul]
      have hM₂_block : ∀ i j : Fin (m + 1),
          (B * (Int.castRingHom ℝ).mapMatrix γ'.val) i j = M₂ i.succ j.succ := fun i j ↦ by
        dsimp only [M₂]; symm
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hM₁_col0 i, zero_mul, zero_add, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [B, γ₂, blockOneSLInt]
      have hnorm_Q : ∀ k : Fin (m + 2),
          ‖gramSchmidt ℝ (matrixCols A₂) k‖ = ‖gramSchmidt ℝ (matrixCols M₂) k‖ := fun k ↦ by
        have hM₂_eq : M₂ = Q * A₂ := by
          simp only [M₂, M₁, A₂, A₁, Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
        have hfun : matrixCols M₂ = U ∘ matrixCols A₂ :=
          funext fun j ↦ by rw [hM₂_eq, matrixCols_orthoMatrix_mul]; rfl
        rw [hfun, gramSchmidt_comp_linearIsometry, LinearIsometryEquiv.norm_map]
      obtain ⟨U_int, hU_gs, hU_red⟩ :=
        exists_upperUnitriangular_size_reduced A₂ (by rw [det_mul_map_slInt]; exact hA)
      let γ : SL(m + 2, ℤ) := γ₁ * γ₂ * U_int
      have hH_eq : A * (Int.castRingHom ℝ).mapMatrix γ.val =
          A₂ * (Int.castRingHom ℝ).mapMatrix U_int.val := by
        simp only [γ, A₂, Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
      let H := A * (Int.castRingHom ℝ).mapMatrix γ.val
      have hgs_eq : ∀ k : Fin (m + 2),
          gramSchmidt ℝ (matrixCols H) k = gramSchmidt ℝ (matrixCols A₂) k := fun k ↦ by
        dsimp only [H]; rw [hH_eq, hU_gs k]
      have hnorm0 : ‖gramSchmidt ℝ (matrixCols H) 0‖ = ‖v₀‖ := by
        rw [hgs_eq 0, hnorm_Q 0, (gramSchmidt_blockUpper_zero M₂ hM₂_col0).2, hM₂_00,
          abs_of_pos hv₀_pos]
      have hnorm_succ : ∀ k : Fin (m + 1),
          ‖gramSchmidt ℝ (matrixCols H) k.succ‖ =
            ‖gramSchmidt ℝ (matrixCols (B * (Int.castRingHom ℝ).mapMatrix γ'.val)) k‖ := fun k ↦ by
        rw [hgs_eq k.succ, hnorm_Q k.succ]
        exact gramSchmidt_blockUpper_norm_succ M₂ (hM₂_00.symm ▸ hv₀_pos.ne') hM₂_col0 _
          hM₂_block k
      refine ⟨γ, fun j k hjk ↦ by simpa only [hH_eq] using hU_red j k hjk, fun k hk ↦ ?_⟩
      refine Fin.cases ?_ ?_ k hk
      · intro hk0
        let i1 : Fin (m + 2) := ⟨1, hk0⟩
        have h0lt1 : (0 : Fin (m + 2)) < i1 := by simp [i1]
        have hIio1 : Finset.Iio i1 = {0} := by
          ext x; simp only [Finset.mem_Iio, Finset.mem_singleton, i1, Fin.lt_def, Fin.ext_iff,
            Fin.val_zero]; omega
        let w0 := gramSchmidt ℝ (matrixCols H) 0
        let w1 := gramSchmidt ℝ (matrixCols H) i1
        let μ : ℝ := ⟪w0, matrixCols H i1⟫_ℝ / ‖w0‖ ^ 2
        have hc1_eq : matrixCols H i1 = w1 + μ • w0 := by
          have := gramSchmidt_def'' ℝ (matrixCols H) i1
          rw [hIio1, Finset.sum_singleton] at this
          simpa only [w0, w1, μ, RCLike.ofReal_real_eq_id, id_eq] using this
        have hμ_le : |μ| ≤ 1 / 2 := by simpa only [H, hH_eq, μ, w0] using hU_red 0 i1 h0lt1
        have hμ_sq : μ ^ 2 ≤ 1 / 4 := by
          have h1 : |μ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg μ]
          rw [sq_abs] at h1; linarith
        have horth : ⟪w1, w0⟫_ℝ = 0 :=
          gramSchmidt_orthogonal ℝ (matrixCols H) (ne_of_gt h0lt1)
        have hpyth : ‖matrixCols H i1‖ ^ 2 = ‖w1‖ ^ 2 + μ ^ 2 * ‖w0‖ ^ 2 := by
          rw [hc1_eq, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        let z1 : Fin (m + 2) → ℤ := fun i ↦ γ.val i i1
        have hc1_lat : matrixCols H i1 = WithLp.toLp 2 (A.mulVec fun i ↦ (z1 i : ℝ)) := by
          ext i
          simp only [H, matrixCols_apply_ofLp, Matrix.mul_apply, RingHom.mapMatrix_apply,
            Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct, z1]
        have hz1_ne : z1 ≠ 0 := fun h0 ↦ by
          have hc1_zero : matrixCols H i1 = 0 := by
            rw [hc1_lat, h0, show (fun i : Fin (m + 2) ↦ ((0 : Fin (m + 2) → ℤ) i : ℝ)) = 0 by
              ext i; simp, Matrix.mulVec_zero]; rfl
          exact (linearIndependent_matrixCols (by rw [det_mul_map_slInt]; exact hA)).ne_zero i1
            hc1_zero
        have hw0_sq_le : ‖w0‖ ^ 2 ≤ ‖matrixCols H i1‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (by rw [hnorm0, show v₀ = WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) from hcol0,
              hc1_lat]; exact hmin z1 hz1_ne) 2
        change ‖w0‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖w1‖ ^ 2
        nlinarith [sq_nonneg ‖w0‖]
      · intro k' hk'
        have hk'' : k'.val + 1 < m + 1 := by simp at hk'; omega
        have hidx : (⟨k'.succ.val + 1, hk'⟩ : Fin (m + 2)) =
            (⟨k'.val + 1, hk''⟩ : Fin _).succ := Fin.ext (by simp)
        change ‖gramSchmidt ℝ (matrixCols H) k'.succ‖ ^ 2 ≤
          (4 / 3 : ℝ) * ‖gramSchmidt ℝ (matrixCols H) ⟨k'.succ.val + 1, hk'⟩‖ ^ 2
        rw [hidx, hnorm_succ k', hnorm_succ ⟨k'.val + 1, hk''⟩]
        exact hγ'_ratio k' hk''

end HKZReductionHelpers

/-- **HKZ–Siegel reduction theorem for $\mathrm{SL}(d, \mathbb{R})$.**
For every $d \ge 1$ and every $g \in \mathrm{SL}(d, \mathbb{R})$, there exists
$\gamma \in \mathrm{SL}(d, \mathbb{Z})$ such that $g \gamma \in \mathrm{standardSiegelSet}\ d$. -/
theorem exists_mul_slInt_mem_standardSiegelSet {d : ℕ} (hd : 1 ≤ d) (g : SL(d, ℝ)) :
    ∃ γ ∈ specialLinearIntSubgroup d, g * γ ∈ standardSiegelSet d := by
  obtain ⟨γ₀, hshear, hratio⟩ := exists_slInt_hkz_reduced d hd g.val (by simp [g.property])
  refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀,
    (mem_specialLinearIntSubgroup_iff _).mpr ⟨γ₀, rfl⟩, ?_⟩
  have hcoe : (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val =
      g.val * (Int.castRingHom ℝ).mapMatrix γ₀.val := by
    rw [Matrix.SpecialLinearGroup.coe_mul]; rfl
  rw [mem_standardSiegelSet_iff, hcoe]
  refine ⟨hshear, fun k hk ↦ ?_⟩
  have h43 := hratio k hk
  nlinarith [sq_nonneg ‖gramSchmidt ℝ (matrixCols (g.val * (Int.castRingHom ℝ).mapMatrix γ₀.val))
    ⟨k.val + 1, hk⟩‖]

/-! ### 3. Borel Right Fundamental Domain Inside `standardSiegelSet d` -/

/-- Every $\mathrm{SL}(d, \mathbb{R})$ ($d \ge 1$) admits a Borel strict right fundamental domain
for `Dynamics.specialLinearIntSubgroup d` contained in `Dynamics.standardSiegelSet d`. -/
theorem exists_borel_rightFundamentalDomain_subset_standardSiegelSet {d : ℕ} (hd : 1 ≤ d) :
    ∃ Ω ⊆ standardSiegelSet d, MeasurableSet Ω ∧
      ∀ g : SL(d, ℝ), ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ Ω := by
  have _ : DiscreteTopology (specialLinearIntSubgroup d) :=
    discreteTopology_specialLinearIntSubgroup d
  have _ : Countable (specialLinearIntSubgroup d) :=
    (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology
      (specialLinearIntSubgroup d))
  obtain ⟨FL, hFL_meas, hFL_uniq, -, -, -⟩ :=
    (specialLinearIntSubgroup d).exists_borel_fundamentalDomain_of_discreteTopology
  let F : Set SL(d, ℝ) := Inv.inv ⁻¹' FL
  have hF_meas : MeasurableSet F := continuous_inv.measurable hFL_meas
  have hF_uniq : ∀ g : SL(d, ℝ), ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ F := by
    intro g
    obtain ⟨γ₀, hγ₀, hγ₀_uniq⟩ := hFL_uniq g⁻¹
    refine ⟨γ₀⁻¹, ?_, fun γ₁ hγ₁ ↦ ?_⟩
    · change (g * ((γ₀⁻¹ : specialLinearIntSubgroup d) : SL(d, ℝ)))⁻¹ ∈ FL
      rw [Subgroup.coe_inv, mul_inv_rev, inv_inv]
      simpa [Subgroup.smul_def, smul_eq_mul] using hγ₀
    · have heq : γ₁⁻¹ = γ₀ := hγ₀_uniq γ₁⁻¹ <| by
        dsimp only
        rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv]
        simpa [F, mul_inv_rev] using hγ₁
      rw [← inv_inv γ₁, heq]
  obtain ⟨e, he⟩ := (Set.countable_univ :
    (Set.univ : Set (specialLinearIntSubgroup d)).Countable).exists_eq_range ⟨1, trivial⟩
  have he_surj : Surjective e := fun γ ↦ by rw [← Set.mem_range, ← he]; trivial
  let S : ℕ → Set SL(d, ℝ) := fun k ↦
    F ∩ (fun ω : SL(d, ℝ) ↦ ω * (e k : SL(d, ℝ))) ⁻¹' standardSiegelSet d
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    hF_meas.inter ((continuous_mul_const (e k : SL(d, ℝ))).measurable
      (measurableSet_standardSiegelSet d))
  let D : ℕ → Set SL(d, ℝ) := disjointed S
  let Ω : Set SL(d, ℝ) := ⋃ k : ℕ, (fun g : SL(d, ℝ) ↦ g * (e k : SL(d, ℝ))⁻¹) ⁻¹' D k
  refine ⟨Ω, fun g hg ↦ ?_,
    MeasurableSet.iUnion fun k ↦
      (continuous_mul_const (e k : SL(d, ℝ))⁻¹).measurable (MeasurableSet.disjointed hS_meas k),
    fun g ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hg
    simpa [S, mul_assoc] using (disjointed_subset S k hk).2
  · obtain ⟨γ₀, hγ₀F, hγ₀_uniq⟩ := hF_uniq g
    obtain ⟨δ, hδ_mem, hδ_siegel⟩ :=
      exists_mul_slInt_mem_standardSiegelSet hd (g * (γ₀ : SL(d, ℝ)))
    obtain ⟨k₀, hk₀⟩ := he_surj ⟨δ, hδ_mem⟩
    have hmem_iUnion : g * (γ₀ : SL(d, ℝ)) ∈ ⋃ k, D k := by
      rw [iUnion_disjointed]
      exact Set.mem_iUnion.mpr ⟨k₀, hγ₀F, by simpa [S, hk₀] using hδ_siegel⟩
    obtain ⟨k, hk_mem⟩ := Set.mem_iUnion.mp hmem_iUnion
    refine ⟨γ₀ * e k, Set.mem_iUnion.mpr ⟨k, ?_⟩, fun γ₁ hγ₁ ↦ ?_⟩
    · change g * ((γ₀ * e k : specialLinearIntSubgroup d) : SL(d, ℝ)) * (e k : SL(d, ℝ))⁻¹ ∈ D k
      rw [Subgroup.coe_mul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      exact hk_mem
    · obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hγ₁
      have hγ₁D : g * ((γ₁ * (e k₁)⁻¹ : specialLinearIntSubgroup d) : SL(d, ℝ)) ∈ D k₁ := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using hk₁
      have huniq : γ₁ * (e k₁)⁻¹ = γ₀ := hγ₀_uniq _ (disjointed_subset S k₁ hγ₁D).1
      have hk_eq : k₁ = k := (disjoint_disjointed S).eq
        (Set.not_disjoint_iff.mpr ⟨g * (γ₀ : SL(d, ℝ)), huniq ▸ hγ₁D, hk_mem⟩)
      subst hk_eq
      calc γ₁ = γ₁ * (e k₁)⁻¹ * e k₁ := by group
        _ = γ₀ * e k₁ := by rw [huniq]

end Dynamics
