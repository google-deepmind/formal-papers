module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.Order

/-!
# Multi-Block Semidefinite Cones, Product Cone Projections, and Moreau Envelope Gradients

This module develops polar and metric projection formulas for `PiLp 2` product cones
(`ProperCone.piLp`), smooth squared-projection Moreau gradients on general proper cones, and
multi-block real symmetric positive semidefinite cones with spectral Rayleigh–trace lower bounds:

1. **Polar and metric projections on `ProperCone.piLp`**: coordinatewise polar factorization and
   orthogonal and polar metric projections onto `ProperCone.piLp K`.
2. **Smooth Moreau squared-projection gradients**: self-dual Moreau reflection identities and the
   Fréchet derivative and Hilbert gradient of $\frac{1}{2}\lVert P_K(w) \rVert^2$ and
   $\frac{1}{2}\lVert w - P_K(w) \rVert^2$ for arbitrary proper cones in complete real inner
   product spaces (Moreau, *Bull. Soc. Math. France* 93 (1965), 273–299).
3. **Multi-block positive semidefinite cones (`ProperCone.multiBlockPsdCone`) and Rayleigh–trace
   bounds**: block-diagonal symmetric positive semidefinite cones via `ProperCone.piLp`, blockwise
   spectral projections, complementary-slackness product orthogonality, minimum-eigenvalue
   Rayleigh–trace lower bounds on `Matrix.SymmFrobenius` via `Matrix.IsSymm.minEigenvalue`, and a
   concrete two-block Slater and Karush–Kuhn–Tucker witness.

## Main declarations

- `ProperCone.polar_piLp`, `ProperCone.proj_piLp_def`, `ProperCone.ofLp_proj_piLp`,
  `ProperCone.polar_proj_piLp_def`, `ProperCone.ofLp_polar_proj_piLp`.
- `ProperCone.proj_add_proj_neg_of_isSelfDual`, `ProperCone.inner_proj_proj_neg_of_isSelfDual`,
  `ProperCone.hasFDerivAt_half_norm_proj_sq`, `ProperCone.hasGradientAt_half_norm_proj_sq`,
  `ProperCone.hasGradientAt_half_norm_sub_proj_sq`.
- `ProperCone.multiBlockPsdCone`, `ProperCone.mem_interior_multiBlockPsdCone_iff`,
  `ProperCone.isSelfDual_multiBlockPsdCone`, `ProperCone.ofLp_proj_multiBlockPsdCone`,
  `ProperCone.inner_eq_zero_iff_of_mem_multiBlockPsdCone`.
- `Matrix.SymmFrobenius.minEigenvalue_of_isEmpty`,
  `Matrix.SymmFrobenius.minEigenvalue_le_eigenvalues`,
  `Matrix.SymmFrobenius.minEigenvalue_eq_inf'`,
  `Matrix.SymmFrobenius.exists_unit_eigenvector_minEigenvalue`,
  `Matrix.SymmFrobenius.minEigenvalue_mul_trace_le_inner`,
  `Matrix.SymmFrobenius.min_zero_minEigenvalue_mul_le_inner`,
  `ProperCone.sum_minEigenvalue_mul_trace_le_inner`,
  `ProperCone.sum_min_zero_minEigenvalue_mul_le_inner`, `ProperCone.twoBlockSlaterWitness`.

## References

* Heng Yang, Luca Carlone, *Certifiably Optimal Outlier-Robust Geometric Perception:
  Semidefinite Relaxations and Scalable Global Optimization*, arXiv:2109.03349 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace ProperCone

/-! ### Polar and metric projections on `ProperCone.piLp` -/

section PiLpHilbert
variable {B : Type*} [Fintype B] {E : B → Type*}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)]

/-- The polar cone of `ProperCone.piLp K` equals the `PiLp 2` product of the coordinatewise polar
cones. -/
theorem polar_piLp (K : ∀ b, ProperCone ℝ (E b)) :
    (ProperCone.piLp K).polar = ProperCone.piLp (fun b ↦ (K b).polar) := by
  ext z
  rw [mem_polar_iff_neg_mem_innerDual, innerDual_piLp, mem_piLp_iff, mem_piLp_iff]
  exact forall_congr' fun _ ↦ mem_polar_iff_neg_mem_innerDual.symm

/-- Explicit coordinatewise formula for the metric projection onto `ProperCone.piLp K`. -/
theorem proj_piLp_def (K : ∀ b, ProperCone ℝ (E b)) (z : PiLp 2 E) :
    (ProperCone.piLp K).proj z = WithLp.toLp 2 (fun b ↦ (K b).proj (z.ofLp b)) := by
  symm; refine eq_proj_iff_inner_le_zero.mpr ⟨fun b ↦ (K b).proj_mem (z.ofLp b), fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]; exact Finset.sum_nonpos fun b _ ↦ (K b).inner_sub_proj_le_zero (hy b)

/-- Coordinate evaluation of the metric projection onto `ProperCone.piLp K`. -/
@[simp, grind =] theorem ofLp_proj_piLp (K : ∀ b, ProperCone ℝ (E b)) (z : PiLp 2 E) (b : B) :
    ((ProperCone.piLp K).proj z).ofLp b = (K b).proj (z.ofLp b) := by
  rw [proj_piLp_def, WithLp.ofLp_toLp]

/-- Explicit coordinatewise formula for the metric projection onto `(ProperCone.piLp K).polar`. -/
theorem polar_proj_piLp_def (K : ∀ b, ProperCone ℝ (E b)) (z : PiLp 2 E) :
    (ProperCone.piLp K).polar.proj z = WithLp.toLp 2 (fun b ↦ (K b).polar.proj (z.ofLp b)) := by
  rw [polar_piLp, proj_piLp_def]

/-- Coordinate evaluation of the metric projection onto `(ProperCone.piLp K).polar`. -/
@[simp, grind =] theorem ofLp_polar_proj_piLp (K : ∀ b, ProperCone ℝ (E b)) (z : PiLp 2 E)
    (b : B) : ((ProperCone.piLp K).polar.proj z).ofLp b = (K b).polar.proj (z.ofLp b) := by
  rw [polar_piLp, ofLp_proj_piLp]
end PiLpHilbert

/-! ### Self-dual Moreau reflection and squared-projection gradients -/

section MoreauGradient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a self-dual proper cone `K`, the polar projection equals `z ↦ -K.proj (-z)`. -/
theorem polar_proj_of_isSelfDual {K : ProperCone ℝ H} (hK : K.IsSelfDual) (z : H) :
    K.polar.proj z = -K.proj (-z) := by rw [polar_proj_eq_neg_innerDual_proj_neg, hK.innerDual_eq]

/-- Self-dual Moreau decomposition identity `K.proj (-z) + z = K.proj z`. -/
theorem proj_add_proj_neg_of_isSelfDual {K : ProperCone ℝ H} (hK : K.IsSelfDual) (z : H) :
    K.proj (-z) + z = K.proj z := by
  calc K.proj (-z) + z
      = K.proj (-z) + (K.proj z + K.polar.proj z) := by rw [K.add_polar_proj_eq_self z]
    _ = K.proj (-z) + (K.proj z + (-K.proj (-z))) := by rw [polar_proj_of_isSelfDual hK z]
    _ = K.proj z := by abel

/-- Self-dual Moreau orthogonality `⟪K.proj z, K.proj (-z)⟫ = 0`. -/
theorem inner_proj_proj_neg_of_isSelfDual {K : ProperCone ℝ H} (hK : K.IsSelfDual) (z : H) :
    inner ℝ (K.proj z) (K.proj (-z)) = 0 := by
  have h := K.inner_proj_polar_proj z
  rwa [polar_proj_of_isSelfDual hK z, inner_neg_right, neg_eq_zero] at h

private lemma half_norm_proj_sq_sub_nonneg (K : ProperCone ℝ H) (z w : H) :
    0 ≤ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      inner ℝ (K.proj z) (w - z) := by
  have hself : inner ℝ (K.proj z) z = ‖K.proj z‖ ^ 2 := by
    have h0 := K.inner_sub_proj_self z
    rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero, real_inner_comm] at h0
  have hpol : inner ℝ (K.proj z) w ≤ inner ℝ (K.proj z) (K.proj w) := by
    have h0 := mem_polar_iff.mp (K.sub_proj_mem_polar w) (K.proj z) (K.proj_mem z)
    rwa [inner_sub_right, sub_nonpos] at h0
  have hsq : 2 * inner ℝ (K.proj z) (K.proj w) ≤ ‖K.proj z‖ ^ 2 + ‖K.proj w‖ ^ 2 := by
    have h0 : 0 ≤ ‖K.proj z - K.proj w‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at h0; linarith
  rw [inner_sub_right, hself]; linarith

private lemma half_norm_proj_sq_sub_le (K : ProperCone ℝ H) (z w : H) :
    (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      inner ℝ (K.proj z) (w - z) ≤ ‖w - z‖ ^ 2 := by
  have hswap := half_norm_proj_sq_sub_nonneg K w z
  have hneg : inner ℝ (K.proj w) (z - w) = -inner ℝ (K.proj w) (w - z) := by
    rw [← neg_sub w z, inner_neg_right]
  have hdiff : (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      inner ℝ (K.proj z) (w - z) ≤ inner ℝ (K.proj w - K.proj z) (w - z) := by
    rw [inner_sub_left]; linarith
  have hlip : ‖K.proj w - K.proj z‖ ≤ ‖w - z‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      K.lipschitzWith_one_proj.dist_le_mul w z
  exact hdiff.trans <| (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq (sq _).symm

/-- Moreau's squared-projection gradient identity: `w ↦ (1 / 2) * ‖K.proj w‖ ^ 2` has Hilbert
gradient `K.proj z` at every `z : H`. -/
theorem hasGradientAt_half_norm_proj_sq (K : ProperCone ℝ H) (z : H) :
    HasGradientAt (fun w : H ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) (K.proj z) z := by
  rw [hasGradientAt_iff_tendsto]
  have hbound : ∀ w : H, ‖w - z‖⁻¹ *
      ‖(1 / 2 : ℝ) * ‖K.proj w‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
        inner ℝ (K.proj z) (w - z)‖ ≤ ‖w - z‖ := fun w ↦ by
    set r : ℝ := (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      inner ℝ (K.proj z) (w - z)
    have hnorm : ‖r‖ ≤ ‖w - z‖ ^ 2 := by
      rw [Real.norm_of_nonneg (half_norm_proj_sq_sub_nonneg K z w)]
      exact half_norm_proj_sq_sub_le K z w
    rcases eq_or_ne ‖w - z‖ 0 with h0 | hne
    · simp [h0]
    · exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (norm_nonneg _))).trans_eq
        (by rw [sq, inv_mul_cancel_left₀ hne])
  exact squeeze_zero (fun w ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hbound
    (((continuous_id.sub (continuous_const (y := z))).norm).tendsto' z 0 (by simp))

/-- Fréchet derivative of `w ↦ (1 / 2) * ‖K.proj w‖ ^ 2` at `z` equals `innerSL ℝ (K.proj z)`. -/
theorem hasFDerivAt_half_norm_proj_sq (K : ProperCone ℝ H) (z : H) :
    HasFDerivAt (fun w : H ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) (innerSL ℝ (K.proj z)) z :=
  (K.hasGradientAt_half_norm_proj_sq z).hasFDerivAt

/-- Global Fréchet differentiability of `w ↦ (1 / 2) * ‖K.proj w‖ ^ 2` on `H`. -/
theorem differentiable_half_norm_proj_sq (K : ProperCone ℝ H) :
    Differentiable ℝ (fun w : H ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) :=
  fun z ↦ (K.hasFDerivAt_half_norm_proj_sq z).differentiableAt

/-- The Hilbert gradient of `w ↦ (1 / 2) * ‖K.proj w‖ ^ 2` at `z` equals `K.proj z`. -/
theorem gradient_half_norm_proj_sq (K : ProperCone ℝ H) (z : H) :
    gradient (fun w : H ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) z = K.proj z :=
  (K.hasGradientAt_half_norm_proj_sq z).gradient

/-- Moreau envelope gradient for the squared distance to `K`: `w ↦ (1 / 2) * ‖w - K.proj w‖ ^ 2`
has Hilbert gradient `z - K.proj z` at every `z : H`. -/
theorem hasGradientAt_half_norm_sub_proj_sq (K : ProperCone ℝ H) (z : H) :
    HasGradientAt (fun w : H ↦ (1 / 2 : ℝ) * ‖w - K.proj w‖ ^ 2) (z - K.proj z) z := by
  have hEq : (fun w : H ↦ (1 / 2 : ℝ) * ‖w - K.proj w‖ ^ 2) =
      (fun w : H ↦ (1 / 2 : ℝ) * ‖K.polar.proj w‖ ^ 2) := by
    funext w; rw [sub_eq_iff_eq_add'.mpr (K.add_polar_proj_eq_self w).symm]
  rw [hEq, sub_eq_iff_eq_add'.mpr (K.add_polar_proj_eq_self z).symm]
  exact K.polar.hasGradientAt_half_norm_proj_sq z
end MoreauGradient

/-! ### Multi-block symmetric positive semidefinite cone -/

section MultiBlockPSD
variable {B : Type*} {Idx : B → Type*} [∀ b, Fintype (Idx b)]

/-- Multi-block real symmetric positive semidefinite cone
$\prod_{b \in B} \mathbb{S}_+^{\mathrm{Idx}(b)}$ on
`PiLp 2 (fun b ↦ Matrix.SymmFrobenius (Idx b))`. -/
noncomputable def multiBlockPsdCone (Idx : B → Type*) [∀ b, Fintype (Idx b)] :
    ProperCone ℝ (PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)) :=
  ProperCone.piLp fun b ↦ ProperCone.psdCone (Idx b)

/-- Definitional equality of `ProperCone.multiBlockPsdCone` via `ProperCone.piLp`. -/
lemma multiBlockPsdCone_def (Idx : B → Type*) [∀ b, Fintype (Idx b)] :
    multiBlockPsdCone Idx = ProperCone.piLp fun b ↦ ProperCone.psdCone (Idx b) := by rfl

/-- Membership in `ProperCone.multiBlockPsdCone Idx` holds iff every block is PSD. -/
@[simp, grind =] theorem mem_multiBlockPsdCone_iff
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)} :
    X ∈ multiBlockPsdCone Idx ↔ ∀ b, (X.ofLp b).toMatrix.PosSemidef := by
  simp [multiBlockPsdCone_def]

/-- `ProperCone.multiBlockPsdCone Idx` is salient. -/
theorem isSalient_multiBlockPsdCone : (multiBlockPsdCone Idx).IsSalient := by
  rw [multiBlockPsdCone_def, isSalient_piLp_iff]; exact fun b ↦ isSalient_psdCone (Idx b)

/-- On finite `B`, the interior of `multiBlockPsdCone Idx` is blockwise `Matrix.PosDef`. -/
@[simp] theorem mem_interior_multiBlockPsdCone_iff [Finite B]
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)} :
    X ∈ interior (multiBlockPsdCone Idx :
      Set (PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b))) ↔
      ∀ b, (X.ofLp b).toMatrix.PosDef := by
  rw [multiBlockPsdCone_def, mem_interior_piLp_iff]
  exact forall_congr' fun _ ↦ mem_interior_psdCone_iff

/-- On a finite block index type `B`, `ProperCone.multiBlockPsdCone Idx` is solid. -/
theorem isSolid_multiBlockPsdCone [Finite B] : (multiBlockPsdCone Idx).IsSolid := by
  rw [multiBlockPsdCone_def, isSolid_piLp_iff]; exact fun b ↦ isSolid_psdCone (Idx b)

/-- On a finite block index type `B`, `ProperCone.multiBlockPsdCone Idx` is regular. -/
theorem isRegular_multiBlockPsdCone [Finite B] : (multiBlockPsdCone Idx).IsRegular :=
  ⟨isSalient_multiBlockPsdCone, isSolid_multiBlockPsdCone⟩
end MultiBlockPSD

section MultiBlockPSDHilbert
variable {B : Type*} [Fintype B] {Idx : B → Type*} [∀ b, Fintype (Idx b)]

/-- `ProperCone.multiBlockPsdCone Idx` equals its own inner dual cone. -/
@[simp] theorem innerDual_multiBlockPsdCone :
    ProperCone.innerDual (multiBlockPsdCone Idx :
      Set (PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b))) = multiBlockPsdCone Idx := by
  rw [multiBlockPsdCone_def, innerDual_piLp]; simp only [innerDual_psdCone]

/-- `ProperCone.multiBlockPsdCone Idx` is self-dual under the $\ell^2$-Frobenius inner product. -/
theorem isSelfDual_multiBlockPsdCone : (multiBlockPsdCone Idx).IsSelfDual :=
  innerDual_multiBlockPsdCone

/-- Coordinatewise metric projection onto `multiBlockPsdCone Idx` equals `(X.ofLp b).posPart`. -/
@[simp, grind =] theorem ofLp_proj_multiBlockPsdCone
    (X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)) (b : B) :
    ((multiBlockPsdCone Idx).proj X).ofLp b = (X.ofLp b).posPart := by
  rw [multiBlockPsdCone_def, ofLp_proj_piLp, psdCone_proj_eq_posPart]

/-- Coordinatewise polar projection onto `(multiBlockPsdCone Idx).polar` equals `negPart`. -/
@[simp, grind =] theorem ofLp_polar_proj_multiBlockPsdCone
    (X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)) (b : B) :
    ((multiBlockPsdCone Idx).polar.proj X).ofLp b = (X.ofLp b).negPart := by
  rw [multiBlockPsdCone_def, ofLp_polar_proj_piLp, polar_psdCone_proj_eq_negPart]

/-- Nonnegativity of the $\ell^2$-Frobenius inner product on `ProperCone.multiBlockPsdCone Idx`. -/
theorem inner_nonneg_of_mem_multiBlockPsdCone
    {X S : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)}
    (hX : X ∈ multiBlockPsdCone Idx) (hS : S ∈ multiBlockPsdCone Idx) : 0 ≤ inner ℝ X S :=
  (isSelfDual_multiBlockPsdCone.mem_iff_forall_inner_nonneg.mp hX) S hS

/-- Complementary slackness on `multiBlockPsdCone Idx`: `⟪X, S⟫ = 0` iff every block matrix
product `(X.ofLp b).toMatrix * (S.ofLp b).toMatrix` vanishes. -/
theorem inner_eq_zero_iff_of_mem_multiBlockPsdCone
    {X S : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)}
    (hX : X ∈ multiBlockPsdCone Idx) (hS : S ∈ multiBlockPsdCone Idx) :
    inner ℝ X S = 0 ↔ ∀ b, (X.ofLp b).toMatrix * (S.ofLp b).toMatrix = 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    inner_nonneg_of_mem_psdCone (mem_multiBlockPsdCone_iff.mp hX b)
      (mem_multiBlockPsdCone_iff.mp hS b)]
  exact ⟨fun h b ↦ (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (mem_multiBlockPsdCone_iff.mp hX b) (mem_multiBlockPsdCone_iff.mp hS b)).mp
      (h b (Finset.mem_univ b)),
    fun h b _ ↦ (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (mem_multiBlockPsdCone_iff.mp hX b) (mem_multiBlockPsdCone_iff.mp hS b)).mpr (h b)⟩
end MultiBlockPSDHilbert

end ProperCone

/-! ### Minimum eigenvalue and Rayleigh–trace lower bounds on `Matrix.SymmFrobenius` -/

namespace Matrix.SymmFrobenius

section RayleighTrace
variable {n : Type*} [Fintype n]

/-- When the index type `n` is empty, `A.isSymm_toMatrix.minEigenvalue = 0`. -/
@[simp] lemma minEigenvalue_of_isEmpty [IsEmpty n] (A : SymmFrobenius n) :
    A.isSymm_toMatrix.minEigenvalue = 0 := by
  rw [Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

/-- Every spectral eigenvalue `A.isHermitian_toMatrix.eigenvalues i` is
`≥ A.isSymm_toMatrix.minEigenvalue`. -/
theorem minEigenvalue_le_eigenvalues [DecidableEq n] (A : SymmFrobenius n) (i : n) :
    A.isSymm_toMatrix.minEigenvalue ≤ A.isHermitian_toMatrix.eigenvalues i := by
  rw [Matrix.IsSymm.minEigenvalue_def]
  have hEq : (by classical exact (Matrix.isHermitian_iff_isSymm.mpr A.isSymm_toMatrix).eigenvalues :
      n → ℝ) = A.isHermitian_toMatrix.eigenvalues := by congr!
  rw [hEq]; exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩

/-- On nonempty `n`, `A.isSymm_toMatrix.minEigenvalue` equals `Finset.univ.inf'` of its
eigenvalues. -/
theorem minEigenvalue_eq_inf' [Nonempty n] [DecidableEq n] (A : SymmFrobenius n) :
    A.isSymm_toMatrix.minEigenvalue =
      Finset.univ.inf' Finset.univ_nonempty A.isHermitian_toMatrix.eigenvalues := by
  have hEq : (by classical exact (Matrix.isHermitian_iff_isSymm.mpr A.isSymm_toMatrix).eigenvalues :
      n → ℝ) = A.isHermitian_toMatrix.eigenvalues := by congr!
  refine le_antisymm ?_ (by
    rw [Matrix.IsSymm.minEigenvalue_def, hEq]
    exact le_csInf (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦
      hi ▸ Finset.inf'_le _ (Finset.mem_univ i))
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty A.isHermitian_toMatrix.eigenvalues
  exact hi ▸ A.minEigenvalue_le_eigenvalues i

/-- Rayleigh quotient lower bound
`A.isSymm_toMatrix.minEigenvalue * ‖v‖ ^ 2 ≤ inner ℝ A (outerSelf v)`. -/
theorem minEigenvalue_mul_norm_sq_le_inner (A : SymmFrobenius n) (v : EuclideanSpace ℝ n) :
    A.isSymm_toMatrix.minEigenvalue * ‖v‖ ^ 2 ≤ inner ℝ A (outerSelf v) := by
  rw [EuclideanSpace.real_norm_sq_eq, show (∑ i, v.ofLp i ^ 2) = v.ofLp ⬝ᵥ v.ofLp by
    simp [dotProduct, sq], inner_outerSelf_right]
  exact A.isSymm_toMatrix.minEigenvalue_mul_dotProduct_le v.ofLp

/-- Attainment of `A.isSymm_toMatrix.minEigenvalue` on nonempty `n` by a unit eigenvector `v`. -/
theorem exists_unit_eigenvector_minEigenvalue [Nonempty n] (A : SymmFrobenius n) :
    ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧
      A.toMatrix *ᵥ v.ofLp = A.isSymm_toMatrix.minEigenvalue • v.ofLp ∧
      inner ℝ A (outerSelf v) = A.isSymm_toMatrix.minEigenvalue := by
  obtain ⟨v₀, hv₀_dot, hv₀_eig⟩ := A.isSymm_toMatrix.exists_unit_eigenvector_minEigenvalue
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 v₀
  have hv_sq : ‖v‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]; simpa [v, dotProduct, sq] using hv₀_dot
  have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp hv_sq
  have hv_eig : A.toMatrix *ᵥ v.ofLp = A.isSymm_toMatrix.minEigenvalue • v.ofLp := hv₀_eig
  refine ⟨v, hv_norm, hv_eig, ?_⟩
  rw [inner_outerSelf_right, hv_eig, dotProduct_smul, smul_eq_mul,
    show v.ofLp ⬝ᵥ v.ofLp = 1 from hv₀_dot, mul_one]

/-- Rayleigh–trace lower bound
`A.isSymm_toMatrix.minEigenvalue * B.toMatrix.trace ≤ inner ℝ A B` for PSD `B`. -/
theorem minEigenvalue_mul_trace_le_inner (A : SymmFrobenius n) {B : SymmFrobenius n}
    (hB : B.toMatrix.PosSemidef) :
    A.isSymm_toMatrix.minEigenvalue * B.toMatrix.trace ≤ inner ℝ A B := by
  classical
  open scoped MatrixOrder in
  rw [inner_eq_trace_mul]
  let R : Matrix n n ℝ := CFC.sqrt B.toMatrix
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B.toMatrix)).isHermitian
  have hRR : R * R = B.toMatrix := CFC.sqrt_mul_sqrt_self B.toMatrix hB.nonneg
  have hRi : ∀ i j : n, R i j = R j i := fun i j ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hR j) i
  have htrB : B.toMatrix.trace = ∑ i : n, (fun j ↦ R j i) ⬝ᵥ (fun j ↦ R j i) := by
    rw [← hRR]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hRi i j]
  have htrAB : (A.toMatrix * B.toMatrix).trace =
      ∑ i : n, (fun j ↦ R j i) ⬝ᵥ (A.toMatrix *ᵥ fun j ↦ R j i) := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_cycle A.toMatrix R R]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum, hRi i]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htrB, htrAB, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    A.isSymm_toMatrix.minEigenvalue_mul_dotProduct_le (fun j ↦ R j i)

/-- Trace-bounded Rayleigh bound
`M * min A.isSymm_toMatrix.minEigenvalue 0 ≤ inner ℝ A B` (all finite `n`). -/
theorem min_zero_minEigenvalue_mul_le_inner (A : SymmFrobenius n) {B : SymmFrobenius n}
    (hB : B.toMatrix.PosSemidef) {M : ℝ} (hM : B.toMatrix.trace ≤ M) :
    M * min A.isSymm_toMatrix.minEigenvalue 0 ≤ inner ℝ A B :=
  (mul_le_mul_of_nonpos_right hM (min_le_right _ _)).trans <|
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.trace_nonneg).trans <|
      (mul_comm _ _).trans_le (A.minEigenvalue_mul_trace_le_inner hB)
end RayleighTrace

end Matrix.SymmFrobenius

namespace ProperCone

/-! ### Multi-block Rayleigh–trace bounds and concrete two-block Slater/KKT witness -/

section MultiBlockRayleighAndWitness

/-- Multi-block Rayleigh–trace lower bound for `X ∈ ProperCone.multiBlockPsdCone Idx`. -/
theorem sum_minEigenvalue_mul_trace_le_inner {B : Type*} [Fintype B] {Idx : B → Type*}
    [∀ b, Fintype (Idx b)] (C : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b))
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)} (hX : X ∈ multiBlockPsdCone Idx) :
    ∑ b, (C.ofLp b).isSymm_toMatrix.minEigenvalue * (X.ofLp b).toMatrix.trace ≤ inner ℝ C X := by
  rw [PiLp.inner_apply]; exact Finset.sum_le_sum fun b _ ↦
    (C.ofLp b).minEigenvalue_mul_trace_le_inner (mem_multiBlockPsdCone_iff.mp hX b)

/-- Blockwise trace-bounded multi-block Rayleigh lower bound on `multiBlockPsdCone Idx`. -/
theorem sum_min_zero_minEigenvalue_mul_le_inner {B : Type*} [Fintype B] {Idx : B → Type*}
    [∀ b, Fintype (Idx b)] (C : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b))
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (Idx b)} (hX : X ∈ multiBlockPsdCone Idx)
    {M : B → ℝ} (hM : ∀ b, (X.ofLp b).toMatrix.trace ≤ M b) :
    ∑ b, M b * min (C.ofLp b).isSymm_toMatrix.minEigenvalue 0 ≤ inner ℝ C X := by
  rw [PiLp.inner_apply]; exact Finset.sum_le_sum fun b _ ↦
    (C.ofLp b).min_zero_minEigenvalue_mul_le_inner (mem_multiBlockPsdCone_iff.mp hX b) (hM b)

/-- Continuous linear map extracting the `(0, 0)` entries of the two blocks in
`PiLp 2 (fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2))`. -/
noncomputable def twoBlockDiagZeroMap :
    (PiLp 2 fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (WithLp.toLp 2
      (Pi.single (0 : Fin 2) (Matrix.SymmFrobenius.symmSingle 0 0)))).smulRight !₂[1, 0] +
    (innerSL ℝ (WithLp.toLp 2
      (Pi.single (1 : Fin 2) (Matrix.SymmFrobenius.symmSingle 0 0)))).smulRight !₂[0, 1]

/-- Definitional formula for `ProperCone.twoBlockDiagZeroMap`. -/
lemma twoBlockDiagZeroMap_def :
    twoBlockDiagZeroMap =
      (innerSL ℝ (WithLp.toLp 2
          (Pi.single (0 : Fin 2) (Matrix.SymmFrobenius.symmSingle 0 0)))).smulRight !₂[1, 0] +
        (innerSL ℝ (WithLp.toLp 2
          (Pi.single (1 : Fin 2) (Matrix.SymmFrobenius.symmSingle 0 0)))).smulRight !₂[0, 1] := by
  rfl

/-- Evaluation formula for `ProperCone.twoBlockDiagZeroMap`. -/
@[simp, grind =] theorem twoBlockDiagZeroMap_apply
    (X : PiLp 2 fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2)) :
    twoBlockDiagZeroMap X = !₂[(X.ofLp 0).toMatrix 0 0, (X.ofLp 1).toMatrix 0 0] := by
  ext k; fin_cases k <;> simp [twoBlockDiagZeroMap_def, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.SymmFrobenius.inner_symmSingle_self_left]

/-- Adjoint evaluation formula for `ProperCone.twoBlockDiagZeroMap`. -/
@[simp] theorem adjoint_twoBlockDiagZeroMap_apply (y : EuclideanSpace ℝ (Fin 2)) (b : Fin 2) :
    (twoBlockDiagZeroMap.adjoint y).ofLp b =
      y.ofLp b • Matrix.SymmFrobenius.symmSingle 0 0 := by
  have hadj : ∀ X : PiLp 2 fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2),
      inner ℝ X (twoBlockDiagZeroMap.adjoint y) =
        inner ℝ X (WithLp.toLp 2 fun k : Fin 2 ↦
          y.ofLp k • Matrix.SymmFrobenius.symmSingle 0 0) := fun X ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, twoBlockDiagZeroMap_apply]
    simp [PiLp.inner_apply, Fin.sum_univ_two, inner_smul_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_right]
  rw [ext_inner_left ℝ hadj, WithLp.ofLp_toLp]

private lemma posDef_two_diag {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (a • (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix +
      d • (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((a • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
      d • Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).isHermitian_toMatrix) fun x hx ↦ ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0; exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
  have hquad : star x ⬝ᵥ (a • (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix +
      d • (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix).mulVec x =
      a * x 0 ^ 2 + d * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; ring
  rw [hquad]; rcases hx01 with h0 | h1
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h0))
      (mul_nonneg hd.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos hd (sq_pos_of_ne_zero h1))

/-- Concrete non-degenerate two-block semidefinite program on `Fin 2 → Fin 2` satisfying both
primal and dual Slater conditions and attaining primal-dual Karush–Kuhn–Tucker optimality at
distinct boundary rank-one blocks with zero duality gap `(7 : EReal)`. -/
theorem twoBlockSlaterWitness :
    let K := multiBlockPsdCone (fun _ : Fin 2 ↦ Fin 2)
    let e00 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let e11 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let c : PiLp 2 fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2) :=
      WithLp.toLp 2 ![e00 + e11, (3 : ℝ) • e00 + (2 : ℝ) • e11]
    let xOpt : PiLp 2 fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2) :=
      WithLp.toLp 2 ![e00, (2 : ℝ) • e00]
    let yOpt : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
    K.HasPrimalSlater twoBlockDiagZeroMap b ∧ K.HasDualSlater twoBlockDiagZeroMap c ∧
      K.IsPrimalOptimal twoBlockDiagZeroMap b c xOpt ∧
      K.IsDualOptimal twoBlockDiagZeroMap b c yOpt ∧
      K.primalOptVal twoBlockDiagZeroMap b c = (7 : EReal) ∧
      K.dualOptVal twoBlockDiagZeroMap b c = (7 : EReal) := by
  intro K e00 e11 b c xOpt yOpt
  have hP : K.HasPrimalSlater twoBlockDiagZeroMap b :=
    ⟨WithLp.toLp 2 ![e00 + e11, (2 : ℝ) • e00 + e11],
      mem_interior_multiBlockPsdCone_iff.mpr <| Fin.forall_fin_two.mpr
        ⟨by simpa [e00, e11] using posDef_two_diag zero_lt_one zero_lt_one,
          by simpa [e00, e11] using posDef_two_diag zero_lt_two zero_lt_one⟩,
      by rw [twoBlockDiagZeroMap_apply]; ext k
         fin_cases k <;> simp [b, e00, e11, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]⟩
  have hD : K.HasDualSlater twoBlockDiagZeroMap c :=
    ⟨0, by rw [isSelfDual_multiBlockPsdCone.innerDual_eq, map_zero, sub_zero,
             mem_interior_multiBlockPsdCone_iff, Fin.forall_fin_two]
           exact ⟨by simpa [c, e00, e11] using posDef_two_diag zero_lt_one zero_lt_one,
             by simpa [c, e00, e11] using posDef_two_diag (by norm_num) zero_lt_two⟩⟩
  have hx_feas : xOpt ∈ K.primalFeasible twoBlockDiagZeroMap b :=
    ⟨mem_multiBlockPsdCone_iff.mpr <| Fin.forall_fin_two.mpr
        ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0,
          (Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0).smul (by norm_num)⟩,
      by rw [twoBlockDiagZeroMap_apply]; ext k; fin_cases k <;> simp [xOpt, b, e00]⟩
  have h0 : (c - twoBlockDiagZeroMap.adjoint yOpt).ofLp 0 = e11 := by
    change c.ofLp 0 - (twoBlockDiagZeroMap.adjoint yOpt).ofLp 0 = e11
    rw [adjoint_twoBlockDiagZeroMap_apply]; simp [c, yOpt, e00, e11]
  have h1 : (c - twoBlockDiagZeroMap.adjoint yOpt).ofLp 1 = (2 : ℝ) • e11 := by
    change c.ofLp 1 - (twoBlockDiagZeroMap.adjoint yOpt).ofLp 1 = (2 : ℝ) • e11
    rw [adjoint_twoBlockDiagZeroMap_apply]; simp [c, yOpt, e00, e11]
  have hy_feas : yOpt ∈ K.dualFeasible twoBlockDiagZeroMap c := by
    rw [mem_dualFeasible_iff, isSelfDual_multiBlockPsdCone.innerDual_eq,
      mem_multiBlockPsdCone_iff, Fin.forall_fin_two, h0, h1]
    exact ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1,
      (Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1).smul (by norm_num)⟩
  have hcompl : inner ℝ xOpt (c - twoBlockDiagZeroMap.adjoint yOpt) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
    simp [xOpt, e00, e11, inner_smul_left, inner_smul_right,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  obtain ⟨hxOpt, hyOpt, hvalEq⟩ :=
    isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr ⟨hx_feas, hy_feas, hcompl⟩
  have hdualVal : K.dualOptVal twoBlockDiagZeroMap b c = (7 : EReal) := by
    rw [(isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2,
      show inner ℝ b yOpt = 7 by simp [b, yOpt, PiLp.inner_apply, Fin.sum_univ_two]; norm_num]
    rfl
  exact ⟨hP, hD, hxOpt, hyOpt, hvalEq.trans hdualVal, hdualVal⟩

end MultiBlockRayleighAndWitness

end ProperCone
