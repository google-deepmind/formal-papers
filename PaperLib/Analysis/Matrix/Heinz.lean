module

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity
import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Heinz Operator Means, Schur Multiplier Contractions, and Harmonic–Primary Power Calculi

For finite-dimensional matrices over `[RCLike 𝕜]`, this module develops PSD Schur multiplier
contractions in Ky Fan and unitarily invariant seminorms, positive semidefiniteness of
`Matrix.cauchyAgmMatrix`, Bhatia's operator arithmetic–geometric mean norm inequality, convexity
and two-sided norm bounds for `Matrix.heinzMean`, Hilbert–Schmidt multiplicative convexity, the
weighted matrix harmonic mean `Matrix.weightedHarmonicMean`, primary real powers
`Matrix.primaryRpow` via Lagrange spectral interpolation, and `Fin 2` witnesses and sharpness.

## Main declarations

- `Matrix.PosSemidef.kyFanSum_hadamard_le`, `Matrix.PosSemidef.unitarilyInvariant_hadamard_le`,
  `Matrix.cauchyAgmMatrix`, `Matrix.posSemidef_cauchyAgmMatrix`,
  `Matrix.PosSemidef.two_mul_unitarilyInvariant_rpow_half_le`.
- `Matrix.heinzMean`, `Matrix.PosSemidef.convexOn_unitarilyInvariant_heinzMean`,
  `Matrix.PosSemidef.unitarilyInvariant_heinzMean_bounds`,
  `Matrix.PosSemidef.frobenius_heinzMean_geom_le`.
- `Matrix.weightedHarmonicMean`, `Matrix.weightedHarmonicMean_congruence`,
  `Matrix.PosDef.weightedHarmonicMean_posDef`, `Matrix.PosDef.weightedHarmonicMean_one_cfc`,
  `Matrix.PosDef.weightedHarmonicMean_mono`,
  `Matrix.PosDef.weightedHarmonicMean_le_weightedGeometricMean`,
  `Matrix.PosDef.weightedHarmonicMean_le_add`.
- `Matrix.primaryRpow`, `Matrix.PosSemidef.primaryRpow_eq_rpow`, `Matrix.primaryRpow_conj_isUnit`,
  `Matrix.PosDef.mul_primaryRpow_inv_mul_eq_weightedGeometricMean`.
- `Matrix.exists_noncommuting_heinz_harmonic_primaryRpow_fin_two`,
  `Matrix.exists_not_posSemidef_hadamard_frobenius_gt_fin_two`,
  `Matrix.exists_posDef_diag_gt_one_hadamard_frobenius_gt_fin_two`.

## References

* Mohammad Sababheh, *Means refinements via convexity*, arXiv:1606.06845 (2016) (source licensed
  under CC0 1.0).
-/

public section
noncomputable section
open Finset Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### PSD Schur Multiplier Contractions and Bhatia's Arithmetic–Geometric Mean Inequality -/

section SchurContraction
private lemma sum_comm_three {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β]
    [Fintype γ] (f : α → β → γ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma norm_sum_inner_family_le_kyFanSum {𝕜 E ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] [Fintype κ]
    (T : E →ₗ[𝕜] E) {D : ι → E →ₗ[𝕜] E} (hD : ∀ r, (D r).IsSymmetric)
    (hDnorm : ∀ x : E, ∑ r : ι, ‖D r x‖ ^ 2 ≤ ‖x‖ ^ 2) {u w : κ → E}
    (hu : Orthonormal 𝕜 u) (hw : Orthonormal 𝕜 w) :
    ‖∑ l : κ, ⟪u l, (∑ r : ι, D r ∘ₗ T ∘ₗ D r) (w l)⟫_𝕜‖ ≤ T.kyFanSum (Fintype.card κ) := by
  let a : Fin (Module.finrank 𝕜 E) → ℝ :=
    fun s ↦ ∑ r : ι, ∑ l : κ, ‖⟪T.rightSingularBasis s, D r (w l)⟫_𝕜‖ ^ 2
  let b : Fin (Module.finrank 𝕜 E) → ℝ :=
    fun s ↦ ∑ r : ι, ∑ l : κ, ‖⟪T.leftSingularVector s, D r (u l)⟫_𝕜‖ ^ 2
  have hexp : ∑ l : κ, ⟪u l, (∑ r : ι, D r ∘ₗ T ∘ₗ D r) (w l)⟫_𝕜 =
      ∑ s : Fin (Module.finrank 𝕜 E), (T.singularValues s : 𝕜) * ∑ r : ι, ∑ l : κ,
        ⟪T.rightSingularBasis s, D r (w l)⟫_𝕜 * ⟪D r (u l), T.leftSingularVector s⟫_𝕜 := by
    calc ∑ l : κ, ⟪u l, (∑ r : ι, D r ∘ₗ T ∘ₗ D r) (w l)⟫_𝕜
        = ∑ l : κ, ∑ r : ι, ⟪D r (u l), T (D r (w l))⟫_𝕜 := Finset.sum_congr rfl fun l _ ↦ by
          simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, inner_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (hD r (u l) _).symm
      _ = ∑ r : ι, ∑ l : κ, ∑ s : Fin (Module.finrank 𝕜 E), (T.singularValues s : 𝕜) *
            (⟪T.rightSingularBasis s, D r (w l)⟫_𝕜 * ⟪D r (u l), T.leftSingularVector s⟫_𝕜) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [T.apply_eq_sum_singularValues_smul (D r (w l)), inner_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [inner_smul_right, inner_smul_right]
      _ = _ := (sum_comm_three _).trans (Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum])
  have hbound : ‖∑ l : κ, ⟪u l, (∑ r : ι, D r ∘ₗ T ∘ₗ D r) (w l)⟫_𝕜‖ ≤
      ∑ s : Fin (Module.finrank 𝕜 E), T.singularValues s * ((a s + b s) / 2) := by
    rw [hexp]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (T.singularValues_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (T.singularValues_nonneg _)
    simp only [a, b, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_mul, norm_inner_symm (D r (u l))]
    linarith [two_mul_le_add_sq ‖⟪T.rightSingularBasis s, D r (w l)⟫_𝕜‖
      ‖⟪T.leftSingularVector s, D r (u l)⟫_𝕜‖]
  have ha1 : ∀ s, a s ≤ 1 := fun s ↦
    (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [← hD r (T.rightSingularBasis s) (w l), norm_inner_symm]).trans_le <|
      (Finset.sum_le_sum fun r _ ↦ hw.sum_inner_products_le _).trans <|
        (hDnorm (T.rightSingularBasis s)).trans_eq (by simp)
  have hb1 : ∀ s, b s ≤ 1 := fun s ↦
    (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [← hD r (T.leftSingularVector s) (u l), norm_inner_symm]).trans_le <|
      (Finset.sum_le_sum fun r _ ↦ hu.sum_inner_products_le _).trans <|
        (hDnorm _).trans (pow_le_one₀ (norm_nonneg _) (T.norm_leftSingularVector_le_one s))
  have hasum : ∑ s, a s ≤ Fintype.card κ :=
    ((sum_comm_three _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans_le <|
      (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦
        T.rightSingularBasis.sum_sq_norm_inner_right (D r (w l))).trans_le <|
        (Finset.sum_le_sum fun l _ ↦ hDnorm (w l)).trans_eq (by simp [hw.1])
  have hbsum : ∑ s, b s ≤ Fintype.card κ :=
    ((sum_comm_three _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans_le <|
      (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun r _ ↦
        T.sum_norm_inner_leftSingularVector_sq_le (D r (u l))).trans <|
        (Finset.sum_le_sum fun l _ ↦ hDnorm (u l)).trans_eq (by simp [hu.1])
  exact hbound.trans (T.sum_singularValues_mul_le_kyFanSum
    (fun s ↦ by dsimp only [a, b]; positivity) (fun s ↦ by linarith [ha1 s, hb1 s])
    (by rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith))

/-- **Ky Fan Schur multiplier contraction**: if `C : Matrix m m ℝ` is positive semidefinite with
diagonal entries `C i i ≤ 1`, then Hadamard multiplication by `C.map (algebraMap ℝ 𝕜)` does not
increase any Ky Fan singular-value sum. -/
theorem PosSemidef.kyFanSum_hadamard_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {C : Matrix m m ℝ} (hC : C.PosSemidef) (hdiag : ∀ i, C i i ≤ 1) (Y : Matrix m m 𝕜) (k : ℕ) :
    (toEuclideanLin ((C.map (algebraMap ℝ 𝕜)) ⊙ Y)).kyFanSum k ≤
      (toEuclideanLin Y).kyFanSum k := by
  set U : Matrix m m ℝ := (hC.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  set d : m → ℝ := hC.isHermitian.eigenvalues
  let v : m → m → ℝ := fun r i ↦ Real.sqrt (d r) * U i r
  have hspec : C = U * diagonal d * Uᴴ := by
    have h0 := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0; simpa [U, d, star_eq_conjTranspose] using h0
  have hC_entry : ∀ i j : m, C i j = ∑ r : m, v r i * v r j := fun i j ↦ by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hd0 : 0 ≤ d r := hC.eigenvalues_nonneg r
    rw [Matrix.mul_diagonal, conjTranspose_apply, star_trivial, ← Real.mul_self_sqrt hd0]
    dsimp only [v]; ring
  have hv_sq : ∀ i : m, ∑ r : m, v r i ^ 2 ≤ 1 := fun i ↦
    ((Finset.sum_congr rfl fun r _ ↦ sq (v r i)).trans (hC_entry i i).symm).trans_le (hdiag i)
  have hhad : (C.map (algebraMap ℝ 𝕜)) ⊙ Y =
      ∑ r : m, diagonal (fun i ↦ (v r i : 𝕜)) * Y * diagonal (fun j ↦ (v r j : 𝕜)) := by
    ext i j
    simp only [hadamard_apply, map_apply, RCLike.algebraMap_eq_ofReal, hC_entry i j,
      RCLike.ofReal_sum, RCLike.ofReal_mul, Finset.sum_mul, Matrix.sum_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  let D : m → EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m :=
    fun r ↦ toEuclideanLin (diagonal fun i ↦ (v r i : 𝕜))
  have hlin : toEuclideanLin ((C.map (algebraMap ℝ 𝕜)) ⊙ Y) =
      ∑ r : m, D r ∘ₗ toEuclideanLin Y ∘ₗ D r := by
    rw [hhad, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp [D, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_assoc]
  have hDsym : ∀ r : m, (D r).IsSymmetric := fun r ↦
    isSymmetric_toEuclideanLin_iff.mpr <| by ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hDnorm : ∀ x : EuclideanSpace 𝕜 m, ∑ r : m, ‖D r x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    have hcoord : ∀ r i : m, ‖(D r x) i‖ ^ 2 = v r i ^ 2 * ‖x i‖ ^ 2 := fun r i ↦ by
      have happ : (D r x) i = (v r i : 𝕜) * x i := by simp [D, toLpLin_apply, mulVec_diagonal]
      rw [happ, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
    simp_rw [EuclideanSpace.norm_sq_eq, hcoord]; rw [Finset.sum_comm]
    exact ((Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm).trans_le
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv_sq i) (sq_nonneg _))).trans_eq
      (by simp)
  rw [hlin]
  exact (LinearMap.kyFanSum_le_iff _).mpr fun p hp u w hu hw ↦
    (norm_sum_inner_family_le_kyFanSum (toEuclideanLin Y) hDsym hDnorm hu hw).trans
      (by simpa using (toEuclideanLin Y).kyFanSum_mono hp)

/-- **Unitarily invariant Schur multiplier contraction**: if `C : Matrix m m ℝ` is positive
semidefinite with diagonal entries `C i i ≤ 1`, then Hadamard multiplication by
`C.map (algebraMap ℝ 𝕜)` is a contraction in every unitarily invariant seminorm `N`. -/
theorem PosSemidef.unitarilyInvariant_hadamard_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {C : Matrix m m ℝ} (hC : C.PosSemidef) (hdiag : ∀ i, C i i ≤ 1)
    (Y : Matrix m m 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 m)) :
    N (toEuclideanLin ((C.map (algebraMap ℝ 𝕜)) ⊙ Y)) ≤ N (toEuclideanLin Y) :=
  N.map_le_of_kyFanSum_le (hC.kyFanSum_hadamard_le hdiag Y)

/-- The Cauchy–AGM matrix `Matrix.of fun i j ↦ 2 * √(h i * h j) / (h i + h j)`. -/
def cauchyAgmMatrix {d : Type*} (h : d → ℝ) : Matrix d d ℝ :=
  Matrix.of fun i j ↦ 2 * Real.sqrt (h i * h j) / (h i + h j)

/-- Definitional expansion of `Matrix.cauchyAgmMatrix`. -/
lemma cauchyAgmMatrix_def {d : Type*} (h : d → ℝ) :
    cauchyAgmMatrix h = Matrix.of fun i j ↦ 2 * Real.sqrt (h i * h j) / (h i + h j) := by rfl

@[simp, grind =] lemma cauchyAgmMatrix_apply {d : Type*} (h : d → ℝ) (i j : d) :
    cauchyAgmMatrix h i j = 2 * Real.sqrt (h i * h j) / (h i + h j) := by rfl

/-- At positive parameters `h i > 0`, every diagonal entry of `cauchyAgmMatrix h` equals `1`. -/
@[grind =] theorem cauchyAgmMatrix_apply_same {d : Type*} {h : d → ℝ} {i : d} (hi : 0 < h i) :
    cauchyAgmMatrix h i i = 1 := by
  rw [cauchyAgmMatrix_apply, Real.sqrt_mul_self hi.le]
  have hne : h i + h i ≠ 0 := by linarith
  field_simp [hne]; ring

/-- `cauchyAgmMatrix h` is real symmetric (Hermitian) for every `h : d → ℝ`. -/
theorem isHermitian_cauchyAgmMatrix {d : Type*} (h : d → ℝ) : (cauchyAgmMatrix h).IsHermitian := by
  ext i j; simp [cauchyAgmMatrix_apply, mul_comm (h j) (h i), add_comm (h j) (h i)]

/-- For any positive tuple `h : d → ℝ` on a finite index type `d`, `cauchyAgmMatrix h` is PSD. -/
theorem posSemidef_cauchyAgmMatrix {d : Type*} [Finite d] {h : d → ℝ} (hh : ∀ i, 0 < h i) :
    (cauchyAgmMatrix h).PosSemidef := by
  cases nonempty_fintype d
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_cauchyAgmMatrix h) fun x ↦ ?_
  let g : d → d → ℝ → ℝ := fun i j t ↦
    2 * x i * x j * Real.sqrt (h i) * Real.sqrt (h j) * Real.exp (-(h i + h j) * t)
  have hint : ∀ i j : d, IntegrableOn (g i j) (Ioi (0 : ℝ)) := fun i j ↦
    (integrableOn_exp_mul_Ioi (by linarith [hh i, hh j]) 0).const_mul _
  have hval : ∀ i j : d, x i * (cauchyAgmMatrix h i j * x j) = ∫ t in Ioi (0 : ℝ), g i j t :=
    fun i j ↦ by
      have hsum_ne : h i + h j ≠ 0 := (add_pos (hh i) (hh j)).ne'
      have hexp_int : ∫ t in Ioi (0 : ℝ), Real.exp (-(h i + h j) * t) = 1 / (h i + h j) := by
        rw [integral_exp_mul_Ioi (by linarith [hh i, hh j]) 0, mul_zero, Real.exp_zero]
        field_simp [hsum_ne]
      simp only [g]
      rw [integral_const_mul, hexp_int, cauchyAgmMatrix_apply, Real.sqrt_mul (hh i).le]; ring
  have hquad : star x ⬝ᵥ cauchyAgmMatrix h *ᵥ x =
      ∫ t in Ioi (0 : ℝ), 2 * (∑ i : d, x i * Real.sqrt (h i) * Real.exp (-h i * t)) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    simp_rw [hval, ← integral_finsetSum Finset.univ fun j _ ↦ hint _ j,
      ← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]; rw [show -(h i + h j) * t = -h i * t + -h j * t by ring, Real.exp_add]; ring
  rw [hquad]; exact integral_nonneg fun t ↦ by positivity

private lemma posDef_add_smul_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n] {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) : (M + ε • (1 : Matrix n n 𝕜)).PosDef :=
  PosDef.posSemidef_add hM ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε)

private lemma tendsto_add_smul_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n] (M : Matrix n n 𝕜) :
    Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
  have h0 : Continuous fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜) := by fun_prop
  simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
end SchurContraction

section BhatiaAgmAndHeinz
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
private lemma continuous_unitarilyInvariant_toEuclideanLin
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    Continuous fun M : Matrix n n 𝕜 ↦ N (toEuclideanLin M) := by
  let S : Seminorm 𝕜 (Matrix n n 𝕜) := N.toSeminorm.comp toEuclideanLin.toLinearMap
  have hdom : ∀ D : Matrix n n 𝕜, S D ≤ ∑ i : n, ∑ j : n, ‖D i j‖ * S (single i j 1) := fun D ↦ by
    have hD : D = ∑ i : n, ∑ j : n, D i j • single i j (1 : 𝕜) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, single, of_apply, smul_ite, smul_zero]
      rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hia])
          (by simp), Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (by simp)]; simp
    conv_lhs => rw [hD]
    exact (Finset.le_sum_of_subadditive S (map_zero S).le (map_add_le_add S) _ _).trans
      (Finset.sum_le_sum fun i _ ↦
        (Finset.le_sum_of_subadditive S (map_zero S).le (map_add_le_add S) _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by rw [map_smul_eq_mul]))
  refine continuous_iff_continuousAt.mpr fun M₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let g : Matrix n n 𝕜 → ℝ := fun M ↦ ∑ i : n, ∑ j : n, ‖M i j - M₀ i j‖ * S (single i j 1)
  have hg_lim : Tendsto g (𝓝 M₀) (𝓝 0) := by
    have hg_cont : Continuous g := by fun_prop
    simpa [g] using hg_cont.tendsto M₀
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hg_lim
  change |S M - S M₀| ≤ g M
  have h1 := map_add_le_add S (M₀ - M) M; have h2 := map_add_le_add S (M - M₀) M₀
  have h3 : S (M₀ - M) = S (M - M₀) := by rw [← neg_sub M M₀, map_neg_eq_map]
  have h4 : S (M - M₀) ≤ g M := by simpa only [g, Matrix.sub_apply] using hdom (M - M₀)
  rw [sub_add_cancel] at h1 h2; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma kyFanSum_fromBlocks_topRight (M : Matrix n n 𝕜) (p : ℕ) :
    (toEuclideanLin (fromBlocks (0 : Matrix n n 𝕜) M (0 : Matrix n n 𝕜) 0)).kyFanSum p =
      (toEuclideanLin M).kyFanSum p := by
  let ι₁ : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 (n ⊕ n) :=
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 ⟨Sum.inl, Sum.inl_injective⟩
  let ι₂ : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 (n ⊕ n) :=
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 ⟨Sum.inr, Sum.inr_injective⟩
  let π₂ : EuclideanSpace 𝕜 (n ⊕ n) →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun j ↦ z (Sum.inr j))
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
  have hadj : LinearMap.adjoint ι₂.toLinearMap = π₂ := LinearMap.ext fun z ↦
    ext_inner_left 𝕜 fun y ↦ by
      rw [LinearMap.adjoint_inner_right]
      simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_sum_type, π₂,
        LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : ∀ i : n, (ι₂ y) (Sum.inl i) = 0 := fun i ↦
        LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) y
      have h1 : ∀ j : n, (ι₂ y) (Sum.inr j) = y j := fun j ↦
        LinearIsometry.piLpExtendByZero_apply_apply ⟨Sum.inr, Sum.inr_injective⟩ y j
      simp [h0, h1]
  have hcomp : toEuclideanLin (fromBlocks (0 : Matrix n n 𝕜) M (0 : Matrix n n 𝕜) 0) =
      (ι₁.toLinearMap ∘ₗ toEuclideanLin M) ∘ₗ LinearMap.adjoint ι₂.toLinearMap := by
    rw [hadj]; refine LinearMap.ext fun z ↦ WithLp.ofLp_injective 2 <| funext fun s ↦ ?_
    cases s with
    | inl i =>
      have h1 : (ι₁ (toEuclideanLin M (π₂ z))) (Sum.inl i) = (toEuclideanLin M (π₂ z)) i :=
        LinearIsometry.piLpExtendByZero_apply_apply ⟨(Sum.inl : n → n ⊕ n), Sum.inl_injective⟩ _ i
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap]
      change (fromBlocks (0 : Matrix n n 𝕜) M (0 : Matrix n n 𝕜) 0 *ᵥ z.ofLp) (Sum.inl i) = _
      rw [h1]; simp [mulVec, dotProduct, Fintype.sum_sum_type, π₂, toLpLin_apply]
    | inr i =>
      have h0 : (ι₁ (toEuclideanLin M (π₂ z))) (Sum.inr i) = 0 :=
        LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) _
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap]
      change (fromBlocks (0 : Matrix n n 𝕜) M (0 : Matrix n n 𝕜) 0 *ᵥ z.ofLp) (Sum.inr i) = _
      rw [h0]; simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hcomp, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def,
    LinearMap.singularValues_comp_adjoint_linearIsometry,
    LinearMap.singularValues_linearIsometry_comp]

private lemma unitarilyInvariant_mul_unitary_conj {U V : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (hV : V ∈ unitaryGroup n 𝕜) (M : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (toEuclideanLin (U * M * Vᴴ)) = N (toEuclideanLin M) := by
  have hVs : Vᴴ ∈ unitaryGroup n 𝕜 := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  let uL := UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  let vL := UnitaryGroup.toLinearIsometryEquiv ⟨Vᴴ, hVs⟩
  have hcomp : toEuclideanLin (U * M * Vᴴ) =
      (uL : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) ∘ₗ toEuclideanLin M ∘ₗ
        (vL : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) :=
    LinearMap.ext fun x ↦ by simp [uL, vL, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  rw [hcomp, N.map_linearIsometryEquiv_comp_comp]

private lemma tendsto_add_smul_one_rpow {M : Matrix n n 𝕜} (hM : M.PosSemidef) {q : ℝ}
    (hq : 0 ≤ q) : Tendsto (fun ε : ℝ ↦ (M + ε • (1 : Matrix n n 𝕜)) ^ q) (𝓝[>] 0) (𝓝 (M ^ q)) := by
  rcases eq_or_lt_of_le hq with rfl | hq0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [CFC.rpow_zero M hM.nonneg, CFC.rpow_zero _ (posDef_add_smul_one hM hε).posSemidef.nonneg]
  · rw [CFC.rpow_eq_cfc_real hM.nonneg]
    refine (((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜)
      (Real.continuous_rpow_const hq0.le)) M hM.isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_smul_one M)
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
          (posDef_add_smul_one hM hε).isHermitian))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (CFC.rpow_eq_cfc_real (posDef_add_smul_one hM hε).posSemidef.nonneg).symm

private lemma posDef_rpow_half_spectral {P : Matrix n n 𝕜} (hP : P.PosDef) :
    let U : Matrix n n 𝕜 := (hP.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    let ev : n → ℝ := hP.isHermitian.eigenvalues
    U ∈ unitaryGroup n 𝕜 ∧ U * Uᴴ = 1 ∧ P = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ ∧
      P ^ ((1 : ℝ) / 2) = U * diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜)) * Uᴴ := by
  intro U ev; have hU : U ∈ unitaryGroup n 𝕜 := hP.isHermitian.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hspec : P = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := by
    have h0 := hP.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hev0 : ∀ i, 0 ≤ ev i := fun i ↦ (hP.eigenvalues_pos i).le
  have hD : (diagonal fun i ↦ (ev i : 𝕜)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hev0 i, by simp⟩
  refine ⟨hU, hUU, hspec, ?_⟩; conv_lhs => rw [hspec]
  rw [hD.rpow_unitary_conj hU, rpow_diagonal_ofReal hev0]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Real.sqrt_eq_rpow]

private lemma two_mul_unitarilyInvariant_rpow_half_le_posDef {H K : Matrix n n 𝕜} (hH : H.PosDef)
    (hK : K.PosDef) (X : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    2 * N (toEuclideanLin (H ^ ((1 : ℝ) / 2) * X * K ^ ((1 : ℝ) / 2))) ≤
      N (toEuclideanLin (H * X + X * K)) := by
  set U : Matrix n n 𝕜 := (hH.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  set V : Matrix n n 𝕜 := (hK.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  set h : n → ℝ := hH.isHermitian.eigenvalues; set κ : n → ℝ := hK.isHermitian.eigenvalues
  obtain ⟨hU, hUU, hH_spec, hH_half⟩ := posDef_rpow_half_spectral hH
  obtain ⟨hV, hVV, hK_spec, hK_half⟩ := posDef_rpow_half_spectral hK
  set W : Matrix n n 𝕜 := Uᴴ * X * V
  set Y : Matrix n n 𝕜 := diagonal (fun i ↦ (h i : 𝕜)) * W + W * diagonal (fun j ↦ (κ j : 𝕜))
  set Z : Matrix n n 𝕜 := (2 : 𝕜) •
    (diagonal (fun i ↦ (Real.sqrt (h i) : 𝕜)) * W * diagonal fun j ↦ (Real.sqrt (κ j) : 𝕜))
  have hUYV : U * Y * Vᴴ = H * X + X * K := by
    simp only [Y, W, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
    rw [← hH_spec, Matrix.mul_assoc (H * X), hVV, Matrix.mul_one, hUU, Matrix.one_mul,
      Matrix.mul_assoc X, Matrix.mul_assoc X, ← hK_spec]
  have hUZV : U * Z * Vᴴ = (2 : 𝕜) • (H ^ ((1 : ℝ) / 2) * X * K ^ ((1 : ℝ) / 2)) := by
    simp only [Z, W, hH_half, hK_half, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; simp only [Matrix.mul_assoc]; rfl
  let g : n ⊕ n → ℝ := Sum.elim h κ
  have hg : ∀ s : n ⊕ n, 0 < g s := fun s ↦ by
    cases s with | inl i => exact hH.eigenvalues_pos i | inr j => exact hK.eigenvalues_pos j
  have hblock_had : ((cauchyAgmMatrix g).map (algebraMap ℝ 𝕜)) ⊙
      fromBlocks (0 : Matrix n n 𝕜) Y (0 : Matrix n n 𝕜) 0 =
      fromBlocks (0 : Matrix n n 𝕜) Z (0 : Matrix n n 𝕜) 0 := by
    ext s t; match s, t with
    | .inl _, .inl _ | .inr _, .inl _ | .inr _, .inr _ => simp
    | .inl i, .inr j =>
      simp only [hadamard_apply, map_apply, RCLike.algebraMap_eq_ofReal, fromBlocks_apply₁₂,
        cauchyAgmMatrix_apply, g, Sum.elim_inl, Sum.elim_inr, Y, Z, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
      have hpos : (h i : 𝕜) + (κ j : 𝕜) ≠ 0 := by
        rw [← RCLike.ofReal_add]
        exact RCLike.ofReal_ne_zero.mpr (add_pos (hH.eigenvalues_pos i) (hK.eigenvalues_pos j)).ne'
      rw [Real.sqrt_mul (hH.eigenvalues_pos i).le]; push_cast; field_simp [hpos]; ring
  have hky : ∀ p : ℕ, (toEuclideanLin Z).kyFanSum p ≤ (toEuclideanLin Y).kyFanSum p := fun p ↦ by
    rw [← kyFanSum_fromBlocks_topRight Z p, ← kyFanSum_fromBlocks_topRight Y p, ← hblock_had]
    exact (posSemidef_cauchyAgmMatrix hg).kyFanSum_hadamard_le
      (fun s ↦ (cauchyAgmMatrix_apply_same (hg s)).le) _ p
  calc 2 * N (toEuclideanLin (H ^ ((1 : ℝ) / 2) * X * K ^ ((1 : ℝ) / 2)))
      = N (toEuclideanLin ((2 : 𝕜) • (H ^ ((1 : ℝ) / 2) * X * K ^ ((1 : ℝ) / 2)))) := by
        rw [map_smul, map_smul_eq_mul, RCLike.norm_ofNat]
    _ = N (toEuclideanLin Z) := by rw [← hUZV, unitarilyInvariant_mul_unitary_conj hU hV Z N]
    _ ≤ N (toEuclideanLin Y) := N.map_le_of_kyFanSum_le hky
    _ = N (toEuclideanLin (H * X + X * K)) := by
        rw [← hUYV, unitarilyInvariant_mul_unitary_conj hU hV Y N]

/-- **Bhatia's operator arithmetic–geometric mean norm inequality**: for positive semidefinite
matrices `H, K`, arbitrary `X`, and any unitarily invariant seminorm `N`,
`2 * N (toEuclideanLin (H ^ (1 / 2) * X * K ^ (1 / 2))) ≤ N (toEuclideanLin (H * X + X * K))`. -/
theorem PosSemidef.two_mul_unitarilyInvariant_rpow_half_le {H K : Matrix n n 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) (X : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    2 * N (toEuclideanLin (H ^ ((1 : ℝ) / 2) * X * K ^ ((1 : ℝ) / 2))) ≤
      N (toEuclideanLin (H * X + X * K)) := by
  have hN_cont := continuous_unitarilyInvariant_toEuclideanLin N
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul ((hN_cont.tendsto _).comp
      (((tendsto_add_smul_one_rpow hH (by positivity)).mul tendsto_const_nhds).mul
        (tendsto_add_smul_one_rpow hK (by positivity)))))
    ((hN_cont.tendsto _).comp (((tendsto_add_smul_one H).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul (tendsto_add_smul_one K)))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact two_mul_unitarilyInvariant_rpow_half_le_posDef
    (posDef_add_smul_one hH hε) (posDef_add_smul_one hK hε) X N

/-! ### Heinz Operator Mean, Norm Convexity, and Hilbert–Schmidt Multiplicative Convexity -/

/-- The **Heinz operator mean** `A ^ ν * X * B ^ (1 - ν) + A ^ (1 - ν) * X * B ^ ν`. -/
def heinzMean (ν : ℝ) (A X B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  A ^ ν * X * B ^ (1 - ν) + A ^ (1 - ν) * X * B ^ ν

/-- Definitional expansion of `Matrix.heinzMean`. -/
lemma heinzMean_def (ν : ℝ) (A X B : Matrix n n 𝕜) :
    heinzMean ν A X B = A ^ ν * X * B ^ (1 - ν) + A ^ (1 - ν) * X * B ^ ν := by rfl

/-- Parameter reflection symmetry of `Matrix.heinzMean` around `1 / 2`. -/
@[simp, grind =] theorem heinzMean_one_sub (ν : ℝ) (A X B : Matrix n n 𝕜) :
    heinzMean (1 - ν) A X B = heinzMean ν A X B := by
  rw [heinzMean_def, heinzMean_def, sub_sub_cancel, add_comm]

/-- At `ν = 0`, the Heinz mean of positive semidefinite `A, B` equals `A * X + X * B`. -/
@[simp, grind =] theorem PosSemidef.heinzMean_zero {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜) : heinzMean 0 A X B = A * X + X * B := by
  rw [heinzMean_def, sub_zero, CFC.rpow_zero A hA.nonneg, CFC.rpow_zero B hB.nonneg,
    CFC.rpow_one A hA.nonneg, CFC.rpow_one B hB.nonneg, Matrix.one_mul, Matrix.mul_one, add_comm]

/-- At `ν = 1`, the Heinz mean of positive semidefinite `A, B` equals `A * X + X * B`. -/
@[simp, grind =] theorem PosSemidef.heinzMean_one {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (X : Matrix n n 𝕜) : heinzMean 1 A X B = A * X + X * B := by
  rw [← sub_zero (1 : ℝ), heinzMean_one_sub, hA.heinzMean_zero hB X]

/-- At the midpoint `ν = 1 / 2`, `heinzMean (1 / 2) A X B = 2 • (A ^ (1 / 2) * X * B ^ (1 / 2))`. -/
theorem heinzMean_half (A X B : Matrix n n 𝕜) :
    heinzMean (1 / 2) A X B = (2 : ℝ) • (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2)) := by
  rw [heinzMean_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_smul ℝ]

private lemma tendsto_unitarilyInvariant_heinzMean_add_smul_one {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ N (toEuclideanLin (heinzMean ν (A + ε • (1 : Matrix n n 𝕜)) X
      (B + ε • (1 : Matrix n n 𝕜))))) (𝓝[>] 0) (𝓝 (N (toEuclideanLin (heinzMean ν A X B)))) :=
  ((continuous_unitarilyInvariant_toEuclideanLin N).tendsto _).comp
    ((((tendsto_add_smul_one_rpow hA hν.1).mul tendsto_const_nhds).mul
        (tendsto_add_smul_one_rpow hB (sub_nonneg.mpr hν.2))).add
      (((tendsto_add_smul_one_rpow hA (sub_nonneg.mpr hν.2)).mul tendsto_const_nhds).mul
        (tendsto_add_smul_one_rpow hB hν.1)))

private lemma convexOn_unitarilyInvariant_heinzMean_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (X : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    ConvexOn ℝ (Icc 0 1) (fun ν ↦ N (toEuclideanLin (heinzMean ν A X B))) := by
  set f : ℝ → ℝ := fun ν ↦ N (toEuclideanLin (heinzMean ν A X B))
  have hf_cont : Continuous f := (continuous_unitarilyInvariant_toEuclideanLin N).comp <| by
    have hA_cont := hA.continuous_const_rpow; have hB_cont := hB.continuous_const_rpow
    simp only [heinzMean_def]
    exact ((hA_cont.mul continuous_const).mul (hB_cont.comp (by fun_prop))).add
      (((hA_cont.comp (by fun_prop)).mul continuous_const).mul hB_cont)
  refine TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hf_cont.continuousOn.upperSemicontinuousOn
    fun u _ v _ ↦ ?_
  rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
  set m : ℝ := (u + v) / 2; set d : ℝ := (u - v) / 2
  let P : ℝ → ℝ → Matrix n n 𝕜 := fun s t ↦ A ^ s * X * B ^ t
  have hP : ∀ p q r s : ℝ, A ^ p * P q r * B ^ s = P (p + q) (r + s) := fun p q r s ↦ by
    dsimp only [P]; simp only [← Matrix.mul_assoc, ← CFC.rpow_add hA.isUnit]
    simp only [Matrix.mul_assoc, ← CFC.rpow_add hB.isUnit]
  set G : Matrix n n 𝕜 := P v (1 - u) + P (1 - u) v
  have hmid_eq : (A ^ (u - v)) ^ ((1 : ℝ) / 2) * G * (B ^ (u - v)) ^ ((1 : ℝ) / 2) =
      heinzMean m A X B := by
    rw [CFC.rpow_rpow A (u - v) (1 / 2) hA.isStrictlyPositive,
      CFC.rpow_rpow B (u - v) (1 / 2) hB.isStrictlyPositive,
      show (u - v) * (1 / 2) = d by dsimp [d]; ring]
    simp only [G, Matrix.mul_add, Matrix.add_mul, hP, heinzMean_def, P]
    rw [show d + v = m by dsimp [d, m]; ring, show 1 - u + d = 1 - m by dsimp [d, m]; ring,
      show d + (1 - u) = 1 - m by dsimp [d, m]; ring, show v + d = m by dsimp [d, m]; ring]
  have hsum_eq : A ^ (u - v) * G + G * B ^ (u - v) = heinzMean u A X B + heinzMean v A X B := by
    have h1 : A ^ (u - v) * G = P u (1 - u) + P (1 - v) v := by
      rw [← Matrix.mul_one (A ^ (u - v) * G), ← CFC.rpow_zero B hB.posSemidef.nonneg]
      simp only [G, Matrix.mul_add, Matrix.add_mul, hP, add_zero]
      rw [show u - v + v = u by ring, show u - v + (1 - u) = 1 - v by ring]
    have h2 : G * B ^ (u - v) = P v (1 - v) + P (1 - u) u := by
      rw [← Matrix.one_mul G, ← CFC.rpow_zero A hA.posSemidef.nonneg]
      simp only [G, Matrix.mul_add, Matrix.add_mul, hP, zero_add]
      rw [show 1 - u + (u - v) = 1 - v by ring, show v + (u - v) = u by ring]
    rw [h1, h2, heinzMean_def, heinzMean_def]; dsimp only [P]; abel
  have hstep := (hA.rpow_posDef (u - v)).posSemidef.two_mul_unitarilyInvariant_rpow_half_le
    (hB.rpow_posDef (u - v)).posSemidef G N
  rw [hmid_eq, hsum_eq, map_add] at hstep
  have htri := map_add_le_add N (toEuclideanLin (heinzMean u A X B))
    (toEuclideanLin (heinzMean v A X B))
  dsimp only [f, m] at hstep ⊢; linarith

/-- **Convexity of the Heinz operator mean**: for positive semidefinite `A, B`, arbitrary `X`,
and any unitarily invariant seminorm `N`, `ν ↦ N (toEuclideanLin (heinzMean ν A X B))` is convex
on `[0, 1]`. -/
theorem PosSemidef.convexOn_unitarilyInvariant_heinzMean {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    ConvexOn ℝ (Icc 0 1) (fun ν ↦ N (toEuclideanLin (heinzMean ν A X B))) := by
  refine TauCeti.convexOn_of_tendsto (l := 𝓝[>] (0 : ℝ))
    (F := fun ε ν ↦ N (toEuclideanLin
      (heinzMean ν (A + ε • (1 : Matrix n n 𝕜)) X (B + ε • (1 : Matrix n n 𝕜))))) ?_
    fun _ hν ↦ tendsto_unitarilyInvariant_heinzMean_add_smul_one hA hB X N hν
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact convexOn_unitarilyInvariant_heinzMean_posDef
    (posDef_add_smul_one hA hε) (posDef_add_smul_one hB hε) X N

/-- **Heinz–Bhatia–Davis two-sided norm bounds**: for `ν ∈ [0, 1]` and positive semidefinite
`A, B`, `heinzMean ν A X B` interpolates in every unitarily invariant seminorm `N` between
`2 * N (A ^ (1 / 2) * X * B ^ (1 / 2))` and `N (A * X + X * B)`. -/
theorem PosSemidef.unitarilyInvariant_heinzMean_bounds {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    2 * N (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) ≤
        N (toEuclideanLin (heinzMean ν A X B)) ∧
      N (toEuclideanLin (heinzMean ν A X B)) ≤ N (toEuclideanLin (A * X + X * B)) := by
  have hconv := hA.convexOn_unitarilyInvariant_heinzMean hB X N
  have h1ν : 1 - ν ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, sub_le_self _ hν.1⟩
  refine ⟨?_, ?_⟩
  · have hmid := hconv.2 hν h1ν (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 : ℝ) / 2 * ν + 1 / 2 * (1 - ν) = 1 / 2 by ring, heinzMean_half,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_pos (by positivity : (0 : ℝ) < 2), heinzMean_one_sub] at hmid; linarith
  · have hchord := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      h1ν.1 hν.1 (sub_add_cancel 1 ν)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hA.heinzMean_zero hB X,
      hA.heinzMean_one hB X] at hchord; linarith

private lemma sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∑ i ∈ s, f i ^ a * g i ^ b ≤ (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ b := by
  have ha1 : 1 < a⁻¹ := by rw [lt_inv_comm₀ zero_lt_one ha]; linarith
  have hpq : a⁻¹.HolderConjugate b⁻¹ := Real.holderConjugate_iff.mpr ⟨ha1, by simp [hab]⟩
  have hstep := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (fun i hi ↦ Real.rpow_nonneg (hf i hi) a) (fun i hi ↦ Real.rpow_nonneg (hg i hi) b)
  have h1 : ∀ {c : ℝ}, c ≠ 0 → ∀ x : ℝ, 0 ≤ x → (x ^ c) ^ c⁻¹ = x := fun hc x hx ↦ by
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hc, Real.rpow_one]
  rwa [Finset.sum_congr rfl (fun i hi ↦ h1 ha.ne' (f i) (hf i hi)),
    Finset.sum_congr rfl (fun i hi ↦ h1 hb.ne' (g i) (hg i hi)),
    one_div, inv_inv, one_div, inv_inv] at hstep

private lemma heinz_scalar_geom_le_of_pos {α β u v a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    let φ : ℝ → ℝ := fun μ ↦ α ^ μ * β ^ (1 - μ) + α ^ (1 - μ) * β ^ μ
    φ (a * u + b * v) ≤ φ u ^ a * φ v ^ b := by
  intro φ
  have hterm : ∀ p q : ℝ, α ^ (a * p + b * q) * β ^ (1 - (a * p + b * q)) =
      (α ^ p * β ^ (1 - p)) ^ a * (α ^ q * β ^ (1 - q)) ^ b := fun p q ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le _),
      Real.mul_rpow (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le _),
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hα.le, ← Real.rpow_mul hβ.le]
    calc α ^ (a * p + b * q) * β ^ (1 - (a * p + b * q))
        = (α ^ (p * a) * α ^ (q * b)) * (β ^ ((1 - p) * a) * β ^ ((1 - q) * b)) := by
          rw [← Real.rpow_add hα, ← Real.rpow_add hβ]; congr 2 <;> linarith
      _ = _ := by ring
  have hterm2 : α ^ (1 - (a * u + b * v)) * β ^ (a * u + b * v) =
      (α ^ (1 - u) * β ^ u) ^ a * (α ^ (1 - v) * β ^ v) ^ b := by
    have h0 := hterm (1 - u) (1 - v)
    rwa [show a * (1 - u) + b * (1 - v) = 1 - (a * u + b * v) by linarith, sub_sub_cancel,
      sub_sub_cancel, sub_sub_cancel] at h0
  let f2 : Bool → ℝ := fun p ↦ if p then α ^ u * β ^ (1 - u) else α ^ (1 - u) * β ^ u
  let g2 : Bool → ℝ := fun p ↦ if p then α ^ v * β ^ (1 - v) else α ^ (1 - v) * β ^ v
  have hstep := sum_rpow_mul_rpow_le (Finset.univ : Finset Bool)
    (f := f2) (g := g2) (fun p _ ↦ by cases p <;> dsimp only [f2] <;> positivity)
    (fun p _ ↦ by cases p <;> dsimp only [g2] <;> positivity) ha hb hab
  simpa [Fintype.sum_bool, f2, g2, φ, hterm u v, hterm2] using hstep

private lemma frobenius_heinzMean_geom_le_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (X : Matrix n n 𝕜) (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    let F : ℝ → ℝ := fun ν ↦
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin (heinzMean ν A X B))
    F (a * u + b * v) ≤ F u ^ a * F v ^ b := by
  intro F; have hF_nonneg : ∀ μ : ℝ, 0 ≤ F μ := fun _ ↦ apply_nonneg _ _
  have heig : ∀ {P : Matrix n n 𝕜} (hP : P.PosSemidef) (s : ℝ) (i : n),
      toEuclideanLin (P ^ s) (hP.isHermitian.eigenvectorBasis i) =
        ((hP.isHermitian.eigenvalues i ^ s : ℝ) : 𝕜) • hP.isHermitian.eigenvectorBasis i := by
    intro P hP s i; rw [CFC.rpow_eq_cfc_real hP.nonneg]
    exact hP.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ s)
      (WithLp.ofLp_injective 2 <| by
        simpa only [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hP.isHermitian.mulVec_eigenvectorBasis i)
  let eA := hA.posSemidef.isHermitian.eigenvectorBasis
  let eB := hB.posSemidef.isHermitian.eigenvectorBasis
  let α := hA.posSemidef.isHermitian.eigenvalues; let β := hB.posSemidef.isHermitian.eigenvalues
  let φ : n → n → ℝ → ℝ := fun i j μ ↦ α i ^ μ * β j ^ (1 - μ) + α i ^ (1 - μ) * β j ^ μ
  let w : n → n → ℝ := fun i j ↦ ‖⟪eA i, toEuclideanLin X (eB j)⟫_𝕜‖ ^ 2
  have hmul_lin : ∀ P Q : Matrix n n 𝕜,
      toEuclideanLin (P * Q) = toEuclideanLin P ∘ₗ toEuclideanLin Q :=
    fun P Q ↦ by simp [toEuclideanLin, toLpLin_mul_same]
  have hAs : ∀ s : ℝ, (toEuclideanLin (A ^ s)).IsSymmetric := fun s ↦
    isSymmetric_toEuclideanLin_iff.mpr
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := s))).isHermitian
  have hF_sq : ∀ μ : ℝ, F μ ^ 2 = ∑ p : n × n, φ p.1 p.2 μ ^ 2 * w p.1 p.2 := fun μ ↦ by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq eB eA,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoeff : ⟪eA i, toEuclideanLin (heinzMean μ A X B) (eB j)⟫_𝕜 =
        (φ i j μ : 𝕜) * ⟪eA i, toEuclideanLin X (eB j)⟫_𝕜 := by
      rw [heinzMean_def, map_add, LinearMap.add_apply, hmul_lin, hmul_lin, hmul_lin, hmul_lin]
      simp only [LinearMap.comp_apply, inner_add_right]
      rw [← hAs μ (eA i), ← hAs (1 - μ) (eA i), heig hA.posSemidef μ i,
        heig hA.posSemidef (1 - μ) i, heig hB.posSemidef (1 - μ) j, heig hB.posSemidef μ j]
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, φ, α, β,
        RCLike.ofReal_add, RCLike.ofReal_mul]; ring
    rw [hcoeff, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  have hφ0 : ∀ (i j : n) (μ : ℝ), 0 ≤ φ i j μ := fun i j _ ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg (hA.posSemidef.eigenvalues_nonneg i) _)
      (Real.rpow_nonneg (hB.posSemidef.eigenvalues_nonneg j) _))
      (mul_nonneg (Real.rpow_nonneg (hA.posSemidef.eigenvalues_nonneg i) _)
      (Real.rpow_nonneg (hB.posSemidef.eigenvalues_nonneg j) _))
  have hsq_rpow : ∀ {x : ℝ}, 0 ≤ x → ∀ c : ℝ, (x ^ 2) ^ c = (x ^ c) ^ 2 := fun hx c ↦ by
    rw [sq, Real.mul_rpow hx hx, ← sq]
  have hsq_le : F (a * u + b * v) ^ 2 ≤ (F u ^ a * F v ^ b) ^ 2 := by
    have hterm_le : ∀ p : n × n, φ p.1 p.2 (a * u + b * v) ^ 2 * w p.1 p.2 ≤
        (φ p.1 p.2 u ^ 2 * w p.1 p.2) ^ a * (φ p.1 p.2 v ^ 2 * w p.1 p.2) ^ b := fun p ↦ by
      have hφ_le := heinz_scalar_geom_le_of_pos (hA.eigenvalues_pos p.1) (hB.eigenvalues_pos p.2)
        ha hb hab (u := u) (v := v)
      have hw0 : 0 ≤ w p.1 p.2 := sq_nonneg _
      have hw_split : w p.1 p.2 = w p.1 p.2 ^ a * w p.1 p.2 ^ b := by
        rcases eq_or_lt_of_le hw0 with hwz | hwp
        · rw [← hwz, Real.zero_rpow ha.ne', zero_mul]
        · rw [← Real.rpow_add hwp, hab, Real.rpow_one]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hφ0 p.1 p.2 _) hφ_le 2) hw0).trans_eq ?_
      rw [mul_pow, ← hsq_rpow (hφ0 p.1 p.2 u) a, ← hsq_rpow (hφ0 p.1 p.2 v) b,
        Real.mul_rpow (sq_nonneg _) hw0, Real.mul_rpow (sq_nonneg _) hw0]
      (conv_lhs => rw [hw_split]); ring
    calc F (a * u + b * v) ^ 2
        ≤ ∑ p : n × n, (φ p.1 p.2 u ^ 2 * w p.1 p.2) ^ a * (φ p.1 p.2 v ^ 2 * w p.1 p.2) ^ b :=
          (hF_sq _).trans_le (Finset.sum_le_sum fun p _ ↦ hterm_le p)
      _ ≤ (∑ p : n × n, φ p.1 p.2 u ^ 2 * w p.1 p.2) ^ a *
            (∑ p : n × n, φ p.1 p.2 v ^ 2 * w p.1 p.2) ^ b :=
          sum_rpow_mul_rpow_le Finset.univ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
            ha hb hab
      _ = (F u ^ a * F v ^ b) ^ 2 := by
          rw [← hF_sq u, ← hF_sq v, hsq_rpow (hF_nonneg u) a, hsq_rpow (hF_nonneg v) b, mul_pow]
  exact (pow_le_pow_iff_left₀ (hF_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (hF_nonneg u) a) (Real.rpow_nonneg (hF_nonneg v) b))
    two_ne_zero).mp hsq_le

/-- **Hilbert–Schmidt multiplicative convexity of the Heinz operator mean**: for positive
semidefinite `A, B`, arbitrary `X`, `u, v ∈ [0, 1]`, and `a, b ≥ 0` with `a + b = 1`, the
Frobenius norm `F ν = ‖heinzMean ν A X B‖_F` satisfies `F (a * u + b * v) ≤ F u ^ a * F v ^ b`. -/
theorem PosSemidef.frobenius_heinzMean_geom_le {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix n n 𝕜)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let F : ℝ → ℝ := fun ν ↦
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin (heinzMean ν A X B))
    F (a * u + b * v) ≤ F u ^ a * F v ^ b := by
  intro F
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · (obtain rfl : b = 1 := by linarith); simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · (obtain rfl : a = 1 := by linarith); simp
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
  have hlim : ∀ {μ : ℝ}, μ ∈ Icc (0 : ℝ) 1 → _ :=
    fun hμ ↦ tendsto_unitarilyInvariant_heinzMean_add_smul_one hA hB X N hμ
  refine le_of_tendsto_of_tendsto (hlim ((convex_Icc 0 1) hu hv ha_pos.le hb_pos.le hab))
    ((((Real.continuous_rpow_const ha_pos.le).tendsto _).comp (hlim hu)).mul
      (((Real.continuous_rpow_const hb_pos.le).tendsto _).comp (hlim hv))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact frobenius_heinzMean_geom_le_posDef
    (posDef_add_smul_one hA hε) (posDef_add_smul_one hB hε) X u v ha_pos hb_pos hab

end BhatiaAgmAndHeinz

/-! ### Weighted Matrix Harmonic Mean and Primary Real Powers -/

section WeightedHarmonicAndPrimaryRpow
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The `t`-weighted matrix harmonic mean `((1 - t) • A⁻¹ + t • B⁻¹)⁻¹` of `A` and `B`. -/
def weightedHarmonicMean (t : ℝ) (A B : Matrix n n 𝕜) : Matrix n n 𝕜 := ((1 - t) • A⁻¹ + t • B⁻¹)⁻¹

/-- Definitional expansion of `Matrix.weightedHarmonicMean`. -/
lemma weightedHarmonicMean_def (t : ℝ) (A B : Matrix n n 𝕜) :
    weightedHarmonicMean t A B = ((1 - t) • A⁻¹ + t • B⁻¹)⁻¹ := by rfl

/-- Weight-reversal symmetry `weightedHarmonicMean t A B = weightedHarmonicMean (1 - t) B A`. -/
theorem weightedHarmonicMean_comm (t : ℝ) (A B : Matrix n n 𝕜) :
    weightedHarmonicMean t A B = weightedHarmonicMean (1 - t) B A := by
  rw [weightedHarmonicMean_def, weightedHarmonicMean_def, sub_sub_cancel, add_comm]

/-- Congruence equivariance of `weightedHarmonicMean` under any invertible matrix `C`. -/
theorem weightedHarmonicMean_congruence {C : Matrix n n 𝕜} (hC : IsUnit C) (t : ℝ)
    (A B : Matrix n n 𝕜) :
    C * weightedHarmonicMean t A B * Cᴴ = weightedHarmonicMean t (C * A * Cᴴ) (C * B * Cᴴ) := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCstardet : IsUnit Cᴴ.det :=
    (Matrix.isUnit_iff_isUnit_det Cᴴ).mp (by rw [← star_eq_conjTranspose]; exact hC.star)
  have hinv_conj : ∀ M : Matrix n n 𝕜, (C * M * Cᴴ)⁻¹ = Cᴴ⁻¹ * M⁻¹ * C⁻¹ := fun M ↦ by
    rw [Matrix.mul_assoc C M Cᴴ, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hcomb : (1 - t) • (Cᴴ⁻¹ * A⁻¹ * C⁻¹) + t • (Cᴴ⁻¹ * B⁻¹ * C⁻¹) =
      Cᴴ⁻¹ * (((1 - t) • A⁻¹ + t • B⁻¹) * C⁻¹) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [weightedHarmonicMean_def, weightedHarmonicMean_def, hinv_conj A, hinv_conj B, hcomb,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv C hCdet,
    Matrix.nonsing_inv_nonsing_inv Cᴴ hCstardet, Matrix.mul_assoc]

/-- The weighted harmonic mean of two Hermitian matrices is Hermitian for every `t : ℝ`. -/
theorem IsHermitian.weightedHarmonicMean {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) : (Matrix.weightedHarmonicMean t A B).IsHermitian := by
  have hsmul : ∀ (c : ℝ) {M : Matrix n n 𝕜}, M.IsHermitian → (c • M).IsHermitian :=
    fun c {M} hM ↦ by
      rw [IsHermitian, RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_smul, RCLike.star_def,
        RCLike.conj_ofReal, hM.eq]
  exact ((hsmul (1 - t) hA.inv).add (hsmul t hB.inv)).inv

/-- The weighted harmonic mean of two positive definite matrices is Hermitian for every `t : ℝ`. -/
theorem PosDef.isHermitian_weightedHarmonicMean {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (t : ℝ) : (Matrix.weightedHarmonicMean t A B).IsHermitian :=
  hA.isHermitian.weightedHarmonicMean hB.isHermitian t

/-- At `t = 0`, `weightedHarmonicMean 0 A B = A` for positive definite `A`. -/
@[simp, grind =] theorem PosDef.weightedHarmonicMean_zero {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) : Matrix.weightedHarmonicMean 0 A B = A := by
  rw [weightedHarmonicMean_def, sub_zero, one_smul, zero_smul, add_zero]
  exact Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

/-- At `t = 1`, `weightedHarmonicMean 1 A B = B` for positive definite `B`. -/
@[simp, grind =] theorem PosDef.weightedHarmonicMean_one {B : Matrix n n 𝕜} (hB : B.PosDef)
    (A : Matrix n n 𝕜) : Matrix.weightedHarmonicMean 1 A B = B := by
  rw [weightedHarmonicMean_comm, sub_self]; exact hB.weightedHarmonicMean_zero A

/-- Idempotence `weightedHarmonicMean t A A = A` on positive definite matrices. -/
@[simp, grind =] theorem PosDef.weightedHarmonicMean_self {A : Matrix n n 𝕜} (hA : A.PosDef)
    (t : ℝ) : Matrix.weightedHarmonicMean t A A = A := by
  rw [weightedHarmonicMean_def, ← add_smul, sub_add_cancel, one_smul]
  exact Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

/-- For `t ∈ [0, 1]` and positive definite `A, B`, `weightedHarmonicMean t A B` is `PosDef`. -/
theorem PosDef.weightedHarmonicMean_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (Matrix.weightedHarmonicMean t A B).PosDef := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · rw [hA.weightedHarmonicMean_zero B]; exact hA
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · rw [hB.weightedHarmonicMean_one A]; exact hB
  exact ((hA.inv.smul (sub_pos.mpr ht1)).add (hB.inv.smul ht0)).inv

/-- Functional-calculus formula for `weightedHarmonicMean t 1 X` when `X` is `PosDef` and
`t ∈ [0, 1]`. -/
theorem PosDef.weightedHarmonicMean_one_cfc {X : Matrix n n 𝕜} (hX : X.PosDef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean t 1 X = cfc (fun y : ℝ ↦ ((1 - t) + t * y⁻¹)⁻¹) X := by
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn
  have hy_pos : ∀ y ∈ spectrum ℝ X, 0 < y := fun y hy ↦ hX.isStrictlyPositive.spectrum_pos hy
  have hden : ∀ y ∈ spectrum ℝ X, (1 - t) + t * y⁻¹ ≠ 0 := fun y hy ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2)
        (mul_pos ht0 (inv_pos.mpr (hy_pos y hy)))).ne'
  have hXinv : X⁻¹ = cfc (fun y : ℝ ↦ y⁻¹) X := by
    have hid : X = cfc (fun y : ℝ ↦ y) X := (cfc_id' ℝ X hX.isHermitian.isSelfAdjoint).symm
    conv_lhs => rw [Matrix.nonsing_inv_eq_ringInverse, hid]
    exact (cfc_inv (fun y : ℝ ↦ y) X (fun y hy ↦ (hy_pos y hy).ne') (hcont _)
      hX.isHermitian.isSelfAdjoint).symm
  have hinner : (1 - t) • (1 : Matrix n n 𝕜)⁻¹ + t • X⁻¹ =
      cfc (fun y : ℝ ↦ (1 - t) + t * y⁻¹) X := by
    rw [inv_one, hXinv, cfc_add X (fun _ : ℝ ↦ 1 - t) (fun y : ℝ ↦ t * y⁻¹) (hcont _) (hcont _),
      cfc_const (1 - t) X hX.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul t (fun y : ℝ ↦ y⁻¹) X (hcont _)]
  rw [weightedHarmonicMean_def, Matrix.nonsing_inv_eq_ringInverse, hinner,
    cfc_inv (fun y : ℝ ↦ (1 - t) + t * y⁻¹) X hden (hcont _) hX.isHermitian.isSelfAdjoint]

/-- Joint Loewner monotonicity of `weightedHarmonicMean t` on `PosDef` matrices for `t ∈ [0, 1]`. -/
theorem PosDef.weightedHarmonicMean_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef)
    (hB₂ : B₂.PosDef) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    Matrix.weightedHarmonicMean t A₁ B₁ ≤ Matrix.weightedHarmonicMean t A₂ B₂ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rwa [hA₁.weightedHarmonicMean_zero, hA₂.weightedHarmonicMean_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rwa [hB₁.weightedHarmonicMean_one, hB₂.weightedHarmonicMean_one]
  exact ((hA₂.inv.smul (sub_pos.mpr ht1)).add (hB₂.inv.smul ht0)).inv_le_inv
    (add_le_add (smul_le_smul_of_nonneg_left (hA₁.inv_le_inv hA) (sub_nonneg.mpr ht.2))
      (smul_le_smul_of_nonneg_left (hB₁.inv_le_inv hB) ht.1))

/-- **Weighted operator harmonic–geometric mean inequality** on positive definite matrices. -/
theorem PosDef.weightedHarmonicMean_le_weightedGeometricMean {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean t A B ≤ weightedGeometricMean t A B :=
  hA.inv_add_inv_le_weightedGeometricMean ht hB

/-- **Weighted operator harmonic–arithmetic mean inequality** on positive definite matrices. -/
theorem PosDef.weightedHarmonicMean_le_add {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean t A B ≤ (1 - t) • A + t • B :=
  (hA.weightedHarmonicMean_le_weightedGeometricMean hB ht).trans
    (hA.weightedGeometricMean_le_add ht hB.posSemidef)

/-- The **primary real power** `M.primaryRpow r` of `M : Matrix n n 𝕜`, evaluating at `M` the
Lagrange polynomial interpolating `x ↦ x ^ r` on `spectrum ℝ M`. -/
def primaryRpow (M : Matrix n n 𝕜) (r : ℝ) : Matrix n n 𝕜 :=
  Polynomial.aeval M ((Lagrange.interpolate M.finite_real_spectrum.toFinset id
    (fun x : ℝ ↦ x ^ r)).map (algebraMap ℝ 𝕜))

/-- Definitional expansion of `Matrix.primaryRpow`. -/
lemma primaryRpow_def (M : Matrix n n 𝕜) (r : ℝ) :
    M.primaryRpow r = Polynomial.aeval M ((Lagrange.interpolate M.finite_real_spectrum.toFinset id
      (fun x : ℝ ↦ x ^ r)).map (algebraMap ℝ 𝕜)) := by rfl

/-- On positive semidefinite matrices, `M.primaryRpow r` agrees with `M ^ r`. -/
theorem PosSemidef.primaryRpow_eq_rpow {M : Matrix n n 𝕜} (hM : M.PosSemidef) (r : ℝ) :
    M.primaryRpow r = M ^ r := by
  set s : Finset ℝ := M.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id (fun x : ℝ ↦ x ^ r)
  have hq : ∀ t ∈ s, q.eval t = t ^ r := fun t ht ↦
    Lagrange.eval_interpolate_at_node (fun x : ℝ ↦ x ^ r) (Set.injOn_id _) ht
  rw [primaryRpow_def, aeval_map_algebraMap, ← cfc_polynomial q M hM.isHermitian.isSelfAdjoint,
    CFC.rpow_eq_cfc_real hM.nonneg]
  exact cfc_congr fun t ht ↦ hq t (M.finite_real_spectrum.mem_toFinset.mpr ht)

/-- **Similarity equivariance of `primaryRpow`** under any invertible matrix `S`. -/
theorem primaryRpow_conj_isUnit {M S : Matrix n n 𝕜} (hS : IsUnit S) (r : ℝ) :
    (S * M * S⁻¹).primaryRpow r = S * M.primaryRpow r * S⁻¹ := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hS'S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hspec : spectrum ℝ (S * M * S⁻¹) = spectrum ℝ M := by
    ext x; simp only [spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det]
    have hsub : algebraMap ℝ (Matrix n n 𝕜) x - S * M * S⁻¹ =
        S * (algebraMap ℝ (Matrix n n 𝕜) x - M) * S⁻¹ := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hSS]
    rw [hsub, det_mul, det_mul, mul_right_comm, ← det_mul, hSS, det_one, one_mul]
  have hfin : (S * M * S⁻¹).finite_real_spectrum.toFinset = M.finite_real_spectrum.toFinset := by
    ext x; simp [Set.Finite.mem_toFinset, hspec]
  set p : 𝕜[X] := (Lagrange.interpolate M.finite_real_spectrum.toFinset id
    (fun x : ℝ ↦ x ^ r)).map (algebraMap ℝ 𝕜)
  rw [primaryRpow_def, primaryRpow_def, hfin]
  have hinter : Polynomial.aeval (S * M * S⁻¹) p * S = S * Polynomial.aeval M p :=
    Matrix.aeval_mul_eq_mul_aeval (by rw [Matrix.mul_assoc, hS'S, Matrix.mul_one]) p
  calc Polynomial.aeval (S * M * S⁻¹) p
      = Polynomial.aeval (S * M * S⁻¹) p * (S * S⁻¹) := by rw [hSS, Matrix.mul_one]
    _ = (Polynomial.aeval (S * M * S⁻¹) p * S) * S⁻¹ := by rw [← Matrix.mul_assoc]
    _ = S * Polynomial.aeval M p * S⁻¹ := by rw [hinter]

/-- **Kubo–Ando primary-power representation**: `A * (A⁻¹ * B).primaryRpow t = A #_t B`. -/
theorem PosDef.mul_primaryRpow_inv_mul_eq_weightedGeometricMean {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) (t : ℝ) :
    A * (A⁻¹ * B).primaryRpow t = weightedGeometricMean t A B := by
  set S : Matrix n n 𝕜 := A ^ (-((1 : ℝ) / 2))
  have hS_pd : S.PosDef := hA.rpow_posDef (-((1 : ℝ) / 2))
  have hcancel : ∀ s : ℝ, A ^ s * A ^ (-s) = 1 := fun s ↦ by
    rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have hShalf : A ^ ((1 : ℝ) / 2) * S = 1 := hcancel ((1 : ℝ) / 2)
  have hShalf' : S * A ^ ((1 : ℝ) / 2) = 1 := by
    simpa only [S, neg_neg] using hcancel (-((1 : ℝ) / 2))
  have hS_inv : S⁻¹ = A ^ ((1 : ℝ) / 2) := Matrix.inv_eq_right_inv hShalf'
  have hAhalf_sq : A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2) = A := by
    rw [← CFC.rpow_add hA.isUnit, add_halves, CFC.rpow_one A hA.posSemidef.nonneg]
  have hA_inv : S * S = A⁻¹ := (Matrix.inv_eq_right_inv <| by
    calc A * (S * S) = (A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) * (S * S) := by rw [hAhalf_sq]
      _ = A ^ ((1 : ℝ) / 2) * (A ^ ((1 : ℝ) / 2) * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hShalf, Matrix.mul_one, hShalf]).symm
  set Q : Matrix n n 𝕜 := S * B * S
  have hQ_psd : Q.PosSemidef := by
    simpa only [hS_pd.isHermitian.eq] using hB.mul_mul_conjTranspose_same S
  have hsim : A⁻¹ * B = S * Q * S⁻¹ := by
    rw [hS_inv, ← hA_inv, ← Matrix.mul_one (S * S * B), ← hShalf']
    dsimp only [Q]; simp only [Matrix.mul_assoc]
  rw [hsim, primaryRpow_conj_isUnit hS_pd.isUnit t, hQ_psd.primaryRpow_eq_rpow t, hS_inv]
  calc A * (S * Q ^ t * A ^ ((1 : ℝ) / 2))
      = (A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) * (S * Q ^ t * A ^ ((1 : ℝ) / 2)) := by
        rw [hAhalf_sq]
    _ = A ^ ((1 : ℝ) / 2) * (A ^ ((1 : ℝ) / 2) * S) * Q ^ t * A ^ ((1 : ℝ) / 2) := by
        simp only [Matrix.mul_assoc]
    _ = weightedGeometricMean t A B := by
        rw [hShalf, Matrix.mul_one, weightedGeometricMean_def]; dsimp only [Q, S]; rw [neg_div]

end WeightedHarmonicAndPrimaryRpow

/-! ### Concrete `Fin 2` Witnesses and Sharpness Counterexamples -/

section WitnessesFinTwo
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Concrete non-commuting positive definite `Fin 2` witness instantiating `Matrix.heinzMean`,
`Matrix.weightedHarmonicMean`, and `Matrix.primaryRpow`, where `A⁻¹ * B` is non-Hermitian while
`A * (A⁻¹ * B).primaryRpow (1 / 2) = weightedGeometricMean (1 / 2) A B`. -/
theorem exists_noncommuting_heinz_harmonic_primaryRpow_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧ ¬ (A⁻¹ * B).IsHermitian ∧
      (∀ (X : Matrix (Fin 2) (Fin 2) 𝕜) (N : TauCeti.UnitarilyInvariantSeminorm 𝕜
          (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))),
        2 * N (toEuclideanLin (A ^ ((1 : ℝ) / 2) * X * B ^ ((1 : ℝ) / 2))) ≤
            N (toEuclideanLin (heinzMean (1 / 4) A X B)) ∧
          N (toEuclideanLin (heinzMean (1 / 4) A X B)) ≤ N (toEuclideanLin (A * X + X * B))) ∧
      (weightedHarmonicMean (1 / 2) A B).PosDef ∧
      weightedHarmonicMean (1 / 2) A B ≤ weightedGeometricMean (1 / 2) A B ∧
      A * (A⁻¹ * B).primaryRpow (1 / 2) = weightedGeometricMean (1 / 2) A B := by
  intro A B
  have h2 := not_sq_le_sq_fin_two (𝕜 := 𝕜); dsimp only at h2; obtain ⟨hB, hA, _, _, _⟩ := h2
  have hnoncomm : A * B ≠ B * A := fun heq ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 1)) heq
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hnotHerm : ¬ (A⁻¹ * B).IsHermitian := fun hherm ↦ by
    have h1 : B * A⁻¹ = A⁻¹ * B := by
      have h0 : (A⁻¹ * B)ᴴ = A⁻¹ * B := hherm.eq
      rwa [conjTranspose_mul, hA.isHermitian.inv.eq, hB.isHermitian.eq] at h0
    have hAinv := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    have hAinv' := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    refine hnoncomm ?_
    calc A * B = A * (B * (A⁻¹ * A)) := by rw [hAinv', Matrix.mul_one]
      _ = A * (B * A⁻¹) * A := by simp only [Matrix.mul_assoc]
      _ = (A * A⁻¹) * B * A := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = B * A := by rw [hAinv, Matrix.one_mul]
  have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  exact ⟨hA, hB, hnoncomm, hnotHerm,
    fun X N ↦ hA.posSemidef.unitarilyInvariant_heinzMean_bounds hB.posSemidef X N h14,
    hA.weightedHarmonicMean_posDef hB h12, hA.weightedHarmonicMean_le_weightedGeometricMean hB h12,
    hA.mul_primaryRpow_inv_mul_eq_weightedGeometricMean hB.posSemidef (1 / 2)⟩

private lemma frobenius_fin_two_lt_of_two_smul {Y Z : Matrix (Fin 2) (Fin 2) 𝕜}
    (hZ : Z = (2 : 𝕜) • Y)
    (hY : (‖Y 0 0‖ ^ 2 + ‖Y 1 0‖ ^ 2) + (‖Y 0 1‖ ^ 2 + ‖Y 1 1‖ ^ 2) = 2) :
    let F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))
    F (toEuclideanLin Y) < F (toEuclideanLin Z) := by
  intro F; let b := EuclideanSpace.basisFun (Fin 2) 𝕜
  have hentry : ∀ i j : Fin 2, ⟪b j, toEuclideanLin Y (b i)⟫_𝕜 = Y j i := fun i j ↦ by
    simp [b, EuclideanSpace.basisFun_apply, PiLp.inner_apply, toLpLin_apply]
  have hsq : F (toEuclideanLin Y) ^ 2 = 2 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq b b]
    simp_rw [hentry, Fin.sum_univ_two]; exact hY
  have hpos : 0 < F (toEuclideanLin Y) := by nlinarith [apply_nonneg F (toEuclideanLin Y)]
  rw [hZ, map_smul, map_smul_eq_mul, RCLike.norm_ofNat]; linarith

/-- Sharpness witness for `PosSemidef.unitarilyInvariant_hadamard_le`: a real symmetric `2 × 2`
matrix `C` with diagonal `0 ≤ 1` that is not PSD strictly expands the Frobenius seminorm. -/
theorem exists_not_posSemidef_hadamard_frobenius_gt_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![2, 0]]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
    let F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))
    C.IsHermitian ∧ (∀ i, C i i ≤ 1) ∧ ¬ C.PosSemidef ∧
      F (toEuclideanLin Y) < F (toEuclideanLin ((C.map (algebraMap ℝ 𝕜)) ⊙ Y)) := by
  intro C Y F
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [C],
    fun i ↦ by fin_cases i <;> simp [C], fun hpsd ↦ ?_,
    frobenius_fin_two_lt_of_two_smul
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [C, Y, map_ofNat]) (by simp [Y]; norm_num)⟩
  have hq := hpsd.re_dotProduct_nonneg ![1, -1]
  simp [C, dotProduct, mulVec, Fin.sum_univ_two] at hq; norm_num at hq

/-- Sharpness witness for `∀ i, C i i ≤ 1` in `PosSemidef.unitarilyInvariant_hadamard_le`:
`C = 2 • 1` is positive definite with diagonal `2 > 1` and strictly expands the Frobenius norm. -/
theorem exists_posDef_diag_gt_one_hadamard_frobenius_gt_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    let F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))
    C.PosDef ∧ ¬ (∀ i, C i i ≤ 1) ∧
      F (toEuclideanLin Y) < F (toEuclideanLin ((C.map (algebraMap ℝ 𝕜)) ⊙ Y)) := by
  intro C Y F
  exact ⟨(Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by positivity),
    fun h ↦ by have h0 := h 0; simp [C] at h0,
    frobenius_fin_two_lt_of_two_smul
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [C, Y, map_ofNat]) (by simp [Y]; norm_num)⟩
end WitnessesFinTwo

end Matrix
