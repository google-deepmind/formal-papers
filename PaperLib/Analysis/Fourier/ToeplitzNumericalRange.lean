module

public import PaperLib.Analysis.InnerProductSpace.MaximalNumericalRange
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Unilateral Shift Identities and Numerical Range Convexity for Toeplitz Tuples

For symbols `φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))` on the unit circle, this module
develops the unilateral shift calculus for Toeplitz operators `TauCeti.toeplitz (φ j)` on the
boundary Hardy Hilbert space `TauCeti.HardySpace` (`H²(𝕋)`) and proves convexity of both the
closure of the joint numerical range `closure (W(T))` and the joint maximal numerical range
`W₀(T)`, under standard Lean axioms.

## Main declarations

- `HardyToeplitz.nontrivial_hardySpace`, `HardyToeplitz.unilateralShift`,
  `HardyToeplitz.isometry_unilateralShift`, `HardyToeplitz.norm_unilateralShift_pow_apply`:
  nontriviality of `TauCeti.HardySpace` and isometric properties of the unilateral shift `S = T_z`
  and its powers `S^m`.
- `HardyToeplitz.unilateralShift_comp_adjoint_ne_adjoint_comp`,
  `HardyToeplitz.toeplitz_fourierLp_one_comp_neg_one_ne`: explicit non-commuting Toeplitz pair
  `(T_z, T_{z⁻¹})`.
- `HardyToeplitz.toeplitz_add_smul_id`, `HardyToeplitz.toeplitz_sub_smul_id`: scalar-shift
  covariance `T_a ± c • id = T_{a ± c}`.
- `HardyToeplitz.adjoint_unilateralShift_comp_toeplitz_comp`,
  `HardyToeplitz.inner_unilateralShift_pow_toeplitz`,
  `HardyToeplitz.norm_toeplitz_unilateralShift_apply_sq`,
  `HardyToeplitz.norm_toeplitz_le_unilateralShift_apply`,
  `HardyToeplitz.norm_columnOp_toeplitz_le_unilateralShift_pow_apply`,
  `HardyToeplitz.tendsto_adjoint_unilateralShift_pow_apply`: Brown–Halmos shift compression
  `S* T_a S = T_a`, Pythagorean norm monotonicity `‖T_a f‖ ≤ ‖T_a (S f)‖`, column-operator norm
  monotonicity under `S^m`, and strong operator decay `(S*)^m w → 0`.
- `HardyToeplitz.convex_closure_jointNumericalRange_toeplitz`,
  `HardyToeplitz.convex_jointMaximalNumericalRange_toeplitz`,
  `HardyToeplitz.convex_jointMaximalNumericalRange_toeplitz_add_smul_id`,
  `HardyToeplitz.convex_jointMaximalNumericalRange_toeplitz_sub_smul_id`: convexity of
  `closure (W(T))` (for arbitrary index types) and of `W₀(T)` (and its scalar translates) for
  finite tuples of Toeplitz operators.

## References

* Priyanka Grover, Sushil Singla, *A distance formula for tuples of operators*, arXiv:2206.01503
  (2022) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace HardyToeplitz

/-! ### Nontriviality and the Unilateral Shift on Hardy Space -/

/-- Boundary Hardy space `HardySpace` is nontrivial. -/
theorem nontrivial_hardySpace : Nontrivial HardySpace :=
  ⟨⟨hardyBasis 0, 0, hardyBasis_ne_zero 0⟩⟩

/-- Scoped nontriviality instance on `HardySpace`. -/
scoped instance instNontrivialHardySpace : Nontrivial HardySpace :=
  nontrivial_hardySpace

/-- The *unilateral shift* `S = T_{e₁}` on `HardySpace`, given by the Toeplitz operator of the
fundamental Fourier mode `fourierLp ∞ 1`. -/
noncomputable def unilateralShift : HardySpace →L[ℂ] HardySpace :=
  toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)

theorem unilateralShift_def : unilateralShift = toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) := by
    rfl

/-- The `m`-th power of `unilateralShift` is the Toeplitz operator of the Fourier mode `e_m`. -/
theorem unilateralShift_pow (m : ℕ) :
    unilateralShift ^ m = toeplitz (AddCircle.fourierLp (T := 1) ∞ (m : ℤ)) :=
  (toeplitz_fourierLp_natCast m).symm

/-- `unilateralShift` shifts the Hardy Hilbert basis forward by `1`. -/
@[simp]
theorem unilateralShift_hardyBasis (n : ℕ) :
    unilateralShift (hardyBasis n) = hardyBasis (n + 1) :=
  toeplitz_fourierLp_one_hardyBasis n

/-- `unilateralShift ^ m` shifts the Hardy Hilbert basis forward by `m`. -/
@[simp]
theorem unilateralShift_pow_hardyBasis (m n : ℕ) :
    (unilateralShift ^ m) (hardyBasis n) = hardyBasis (m + n) := by
  rw [unilateralShift_pow, toeplitz_fourierLp_natCast_hardyBasis]

/-- The Hilbert-space adjoint of `unilateralShift` is the Toeplitz operator of `e_{-1}`. -/
theorem adjoint_unilateralShift :
    unilateralShift.adjoint = toeplitz (AddCircle.fourierLp (T := 1) ∞ (-1)) :=
  (toeplitz_fourierLp_neg 1).symm

/-- `unilateralShift` is an isometry of `HardySpace`. -/
theorem isometry_unilateralShift : Isometry unilateralShift := by
  simpa [unilateralShift_def] using isometry_toeplitz_fourierLp_natCast 1

/-- Every power `unilateralShift ^ m` is an isometry of `HardySpace`. -/
theorem isometry_unilateralShift_pow (m : ℕ) : Isometry (unilateralShift ^ m) := by
  rw [unilateralShift_pow]
  exact isometry_toeplitz_fourierLp_natCast m

/-- `unilateralShift` preserves Hardy norms. -/
theorem norm_unilateralShift_apply (f : HardySpace) : ‖unilateralShift f‖ = ‖f‖ :=
  isometry_unilateralShift.norm_map_of_map_zero (map_zero _) f

/-- Every power `unilateralShift ^ m` preserves Hardy norms. -/
theorem norm_unilateralShift_pow_apply (m : ℕ) (f : HardySpace) :
    ‖(unilateralShift ^ m) f‖ = ‖f‖ :=
  (isometry_unilateralShift_pow m).norm_map_of_map_zero (map_zero _) f

/-- `unilateralShift ^ m` preserves inner products on `HardySpace`. -/
theorem inner_unilateralShift_pow_apply (m : ℕ) (f g : HardySpace) :
    ⟪(unilateralShift ^ m) f, (unilateralShift ^ m) g⟫_ℂ = ⟪f, g⟫_ℂ :=
  ((LinearMap.norm_map_iff_inner_map_map (unilateralShift ^ m).toLinearMap).mp
    (norm_unilateralShift_pow_apply m)) f g

/-- `unilateralShift` preserves inner products on `HardySpace`. -/
theorem inner_unilateralShift_apply (f g : HardySpace) :
    ⟪unilateralShift f, unilateralShift g⟫_ℂ = ⟪f, g⟫_ℂ := by
  simpa only [pow_one] using inner_unilateralShift_pow_apply 1 f g

/-- `unilateralShift` is left-invertible by its adjoint: `S* S = id`. -/
@[simp]
theorem adjoint_unilateralShift_comp_self :
    unilateralShift.adjoint ∘L unilateralShift = ContinuousLinearMap.id ℂ HardySpace := by
  ext g : 1
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_unilateralShift_apply, id_apply]

/-- The backward shift `unilateralShift.adjoint` annihilates `hardyBasis 0`. -/
@[simp]
theorem adjoint_unilateralShift_hardyBasis_zero :
    unilateralShift.adjoint (hardyBasis 0) = 0 := by
  rw [← hardyBasis.repr.map_eq_zero_iff]
  apply lp.ext
  funext n
  rw [FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, adjoint_inner_right,
    unilateralShift_hardyBasis]
  exact orthonormal_iff_ite.mp hardyBasis.orthonormal (n + 1) 0 |>.trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n))

/-- The backward shift `unilateralShift.adjoint` lowers `hardyBasis (n + 1)` to `hardyBasis n`. -/
@[simp]
theorem adjoint_unilateralShift_hardyBasis_succ (n : ℕ) :
    unilateralShift.adjoint (hardyBasis (n + 1)) = hardyBasis n := by
  rw [← unilateralShift_hardyBasis n, ← comp_apply, adjoint_unilateralShift_comp_self, id_apply]

/-- `unilateralShift` and its adjoint do not commute: `S S* ≠ S* S`. -/
theorem unilateralShift_comp_adjoint_ne_adjoint_comp :
    unilateralShift ∘L unilateralShift.adjoint ≠ unilateralShift.adjoint ∘L unilateralShift := by
  intro h
  have h0 := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (hardyBasis 0)) h
  simp only [comp_apply, adjoint_unilateralShift_hardyBasis_zero, map_zero,
    adjoint_unilateralShift_comp_self, id_apply] at h0
  exact hardyBasis_ne_zero 0 h0.symm

/-- Explicit non-commuting pair of Toeplitz operators:
`T_{e₁} ∘L T_{e_{-1}} ≠ T_{e_{-1}} ∘L T_{e₁}`. -/
theorem toeplitz_fourierLp_one_comp_neg_one_ne :
    toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) ∘L toeplitz (AddCircle.fourierLp (T := 1) ∞ (-1)) ≠
      toeplitz (AddCircle.fourierLp (T := 1) ∞ (-1)) ∘L toeplitz (AddCircle.fourierLp (T :=
          1) ∞ 1) := by
  rw [← unilateralShift_def, ← adjoint_unilateralShift]
  exact unilateralShift_comp_adjoint_ne_adjoint_comp

/-! ### Scalar-Shift Covariance of Toeplitz Operators -/

/-- Adding `c • id` to `toeplitz a` produces the Toeplitz operator of `a + c`. -/
theorem toeplitz_add_smul_id (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ) :
    toeplitz a + c • ContinuousLinearMap.id ℂ HardySpace =
      toeplitz (a + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) := by
  rw [map_add, toeplitz_algebraMap]

/-- Subtracting `c • id` from `toeplitz a` produces the Toeplitz operator of `a - c`. -/
theorem toeplitz_sub_smul_id (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ) :
    toeplitz a - c • ContinuousLinearMap.id ℂ HardySpace =
      toeplitz (a - algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) := by
  rw [map_sub, toeplitz_algebraMap]

/-! ### Brown–Halmos Shift Compression, Norm Monotonicity, and Strong Adjoint Decay -/

private lemma adjoint_pow_eq (T : HardySpace →L[ℂ] HardySpace) (m : ℕ) :
    (T ^ m).adjoint = T.adjoint ^ m := by
  induction m with
  | zero =>
    change (ContinuousLinearMap.id ℂ HardySpace).adjoint = ContinuousLinearMap.id ℂ HardySpace
    exact adjoint_id
  | succ m ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      adjoint_comp, ih]

/-- **Iterated Brown–Halmos inner-product invariance**: for every symbol `a ∈ L^∞(𝕋)`, `m : ℕ`,
and `f, g : HardySpace`, `⟪S^m f, T_a (S^m g)⟫ = ⟪f, T_a g⟫`. -/
theorem inner_unilateralShift_pow_toeplitz
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (m : ℕ) (f g : HardySpace) :
    ⟪(unilateralShift ^ m) f, toeplitz a ((unilateralShift ^ m) g)⟫_ℂ =
      ⟪f, toeplitz a g⟫_ℂ := by
  rw [unilateralShift_pow, inner_toeplitz_apply, inner_toeplitz_apply,
    coe_toeplitz_fourierLp_natCast_apply, coe_toeplitz_fourierLp_natCast_apply]
  have hu := ae_norm_fourierLp_eq_one (T := 1) ∞ (m : ℤ)
  have hcomm := congrArg (· (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
    (Lp.commute_multiplicationOperator (E := ℂ) (AddCircle.fourierLp (T := 1) ∞ (m : ℤ)) a).eq
  simp only [ContinuousLinearMap.mul_def, comp_apply, Lp.multiplicationOperator_apply] at hcomm
  rw [← hcomm]
  simp only [← Lp.multiplicationOperator_apply]
  exact ((LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ)
    (Lp.multiplicationOperator (E := ℂ) (p := 2)
      (AddCircle.fourierLp (T := 1) ∞ (m : ℤ)))).mp
      (Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu))
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        (Lp.multiplicationOperator a (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))

/-- Single-step Brown–Halmos inner-product invariance: `⟪S f, T_a (S g)⟫ = ⟪f, T_a g⟫`. -/
theorem inner_unilateralShift_toeplitz
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f g : HardySpace) :
    ⟪unilateralShift f, toeplitz a (unilateralShift g)⟫_ℂ = ⟪f, toeplitz a g⟫_ℂ := by
  simpa using inner_unilateralShift_pow_toeplitz a 1 f g

/-- **Brown–Halmos identity**: `S* ∘L T_a ∘L S = T_a` for every symbol `a ∈ L^∞(𝕋)`. -/
theorem adjoint_unilateralShift_comp_toeplitz_comp
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    unilateralShift.adjoint ∘L toeplitz a ∘L unilateralShift = toeplitz a := by
  ext g : 1
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_right, inner_unilateralShift_toeplitz]

/-- Iterated Brown–Halmos identity: `(S*)^m ∘L T_a ∘L S^m = T_a`. -/
theorem adjoint_unilateralShift_pow_comp_toeplitz_comp
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (m : ℕ) :
    (unilateralShift.adjoint ^ m) ∘L toeplitz a ∘L (unilateralShift ^ m) = toeplitz a := by
  ext g : 1
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [← adjoint_pow_eq, comp_apply, comp_apply, adjoint_inner_right,
    inner_unilateralShift_pow_toeplitz]

private lemma hasSum_norm_hardyBasis_repr_sq (g : HardySpace) :
    HasSum (fun k : ℕ ↦ ‖hardyBasis.repr g k‖ ^ 2) (‖g‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hardyBasis.hasSum_inner_mul_inner g g)
  have hfun : (fun k : ℕ ↦ Complex.reCLM (⟪g, hardyBasis k⟫_ℂ * ⟪hardyBasis k, g⟫_ℂ)) =
      fun k : ℕ ↦ ‖hardyBasis.repr g k‖ ^ 2 := by
    funext k
    rw [Complex.reCLM_apply, HilbertBasis.repr_apply_apply, ← inner_conj_symm g (hardyBasis k),
      RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hval : Complex.reCLM ⟪g, g⟫_ℂ = ‖g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, Complex.reCLM_apply, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [hfun, hval] at h

private lemma hardyBasis_repr_toeplitz_unilateralShift_succ
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (toeplitz a (unilateralShift f)) (k + 1) =
      hardyBasis.repr (toeplitz a f) k := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← unilateralShift_hardyBasis k, inner_unilateralShift_toeplitz]

/-- **Pythagorean shift identity** for Toeplitz operators:
`‖T_a (S f)‖² = ‖T_a f‖² + ‖(hardyBasis.repr (T_a (S f))) 0‖²`. -/
theorem norm_toeplitz_unilateralShift_apply_sq
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    ‖toeplitz a (unilateralShift f)‖ ^ 2 =
      ‖toeplitz a f‖ ^ 2 + ‖hardyBasis.repr (toeplitz a (unilateralShift f)) 0‖ ^ 2 := by
  have h₁ := hasSum_norm_hardyBasis_repr_sq (toeplitz a f)
  have h₂ := (hasSum_nat_add_iff' 1).mpr
    (hasSum_norm_hardyBasis_repr_sq (toeplitz a (unilateralShift f)))
  simp only [Finset.sum_range_one, hardyBasis_repr_toeplitz_unilateralShift_succ] at h₂
  linarith [h₁.unique h₂]

/-- **Norm monotonicity** of Toeplitz operators under `unilateralShift`:
`‖T_a f‖ ≤ ‖T_a (S f)‖`. -/
theorem norm_toeplitz_le_unilateralShift_apply
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    ‖toeplitz a f‖ ≤ ‖toeplitz a (unilateralShift f)‖ := by
  have hsq : ‖toeplitz a f‖ ^ 2 ≤ ‖toeplitz a (unilateralShift f)‖ ^ 2 := by
    rw [norm_toeplitz_unilateralShift_apply_sq]
    linarith [sq_nonneg ‖hardyBasis.repr (toeplitz a (unilateralShift f)) 0‖]
  nlinarith [norm_nonneg (toeplitz a f), norm_nonneg (toeplitz a (unilateralShift f))]

/-- Iterated norm monotonicity of Toeplitz operators under `unilateralShift ^ m`:
`‖T_a f‖ ≤ ‖T_a (S^m f)‖`. -/
theorem norm_toeplitz_le_unilateralShift_pow_apply
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (m : ℕ) (f : HardySpace) :
    ‖toeplitz a f‖ ≤ ‖toeplitz a ((unilateralShift ^ m) f)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih.trans (norm_toeplitz_le_unilateralShift_apply a ((unilateralShift ^ m) f))

/-- Column-operator norm monotonicity under `unilateralShift` for finite Toeplitz tuples. -/
theorem norm_columnOp_toeplitz_le_unilateralShift_apply {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    ‖columnOp (fun j ↦ toeplitz (φ j)) f‖ ≤
      ‖columnOp (fun j ↦ toeplitz (φ j)) (unilateralShift f)‖ := by
  have hsq : ‖columnOp (fun j ↦ toeplitz (φ j)) f‖ ^ 2 ≤
      ‖columnOp (fun j ↦ toeplitz (φ j)) (unilateralShift f)‖ ^ 2 := by
    rw [norm_columnOp_apply_sq, norm_columnOp_apply_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toeplitz_le_unilateralShift_apply (φ j) f) 2
  nlinarith [norm_nonneg (columnOp (fun j ↦ toeplitz (φ j)) f),
    norm_nonneg (columnOp (fun j ↦ toeplitz (φ j)) (unilateralShift f))]

/-- Iterated column-operator norm monotonicity under `unilateralShift ^ m` for finite Toeplitz
tuples. -/
theorem norm_columnOp_toeplitz_le_unilateralShift_pow_apply {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (m : ℕ) (f : HardySpace) :
    ‖columnOp (fun j ↦ toeplitz (φ j)) f‖ ≤
      ‖columnOp (fun j ↦ toeplitz (φ j)) ((unilateralShift ^ m) f)‖ := by
  have hsq : ‖columnOp (fun j ↦ toeplitz (φ j)) f‖ ^ 2 ≤
      ‖columnOp (fun j ↦ toeplitz (φ j)) ((unilateralShift ^ m) f)‖ ^ 2 := by
    rw [norm_columnOp_apply_sq, norm_columnOp_apply_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toeplitz_le_unilateralShift_pow_apply (φ j) m f) 2
  nlinarith [norm_nonneg (columnOp (fun j ↦ toeplitz (φ j)) f),
    norm_nonneg (columnOp (fun j ↦ toeplitz (φ j)) ((unilateralShift ^ m) f))]

private lemma hardyBasis_repr_adjoint_unilateralShift_pow (w : HardySpace) (m k : ℕ) :
    hardyBasis.repr ((unilateralShift.adjoint ^ m) w) k = hardyBasis.repr w (k + m) := by
  rw [HilbertBasis.repr_apply_apply, ← adjoint_pow_eq, adjoint_inner_right,
    unilateralShift_pow_hardyBasis, add_comm m k, ← HilbertBasis.repr_apply_apply]

/-- **Strong operator decay** of powers of the backward shift: `(S*)^m w → 0` as `m → ∞` for every
`w ∈ HardySpace`. -/
theorem tendsto_adjoint_unilateralShift_pow_apply (w : HardySpace) :
    Tendsto (fun m : ℕ ↦ (unilateralShift.adjoint ^ m) w) atTop (𝓝 0) := by
  have hsq_eq : ∀ m : ℕ, ‖(unilateralShift.adjoint ^ m) w‖ ^ 2 =
      ∑' k : ℕ, ‖hardyBasis.repr w (k + m)‖ ^ 2 := fun m ↦ by
    have hm := (hasSum_norm_hardyBasis_repr_sq ((unilateralShift.adjoint ^ m) w)).tsum_eq.symm
    simp only [hardyBasis_repr_adjoint_unilateralShift_pow] at hm
    exact hm
  have hsq : Tendsto (fun m : ℕ ↦ ‖(unilateralShift.adjoint ^ m) w‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq_eq]
    exact tendsto_sum_nat_add (fun k : ℕ ↦ ‖hardyBasis.repr w k‖ ^ 2)
  have hnorm : Tendsto (fun m : ℕ ↦ ‖(unilateralShift.adjoint ^ m) w‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (‖(unilateralShift.adjoint ^ m) w‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Weak convergence `⟪u, S^m v⟫ → 0` as `m → ∞` for all `u, v ∈ HardySpace`. -/
theorem tendsto_inner_unilateralShift_pow_right (u v : HardySpace) :
    Tendsto (fun m : ℕ ↦ ⟪u, (unilateralShift ^ m) v⟫_ℂ) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ ↦ ⟪(unilateralShift.adjoint ^ m) u, v⟫_ℂ) atTop
      (𝓝 ⟪(0 : HardySpace), v⟫_ℂ) :=
    (tendsto_adjoint_unilateralShift_pow_apply u).inner tendsto_const_nhds
  rw [inner_zero_left] at h
  exact h.congr fun m ↦ by rw [← adjoint_pow_eq, adjoint_inner_left]

/-- Weak convergence `⟪S^m u, v⟫ → 0` as `m → ∞` for all `u, v ∈ HardySpace`. -/
theorem tendsto_inner_unilateralShift_pow_left (u v : HardySpace) :
    Tendsto (fun m : ℕ ↦ ⟪(unilateralShift ^ m) u, v⟫_ℂ) atTop (𝓝 0) := by
  have h := (tendsto_inner_unilateralShift_pow_right v u).star
  rw [star_zero] at h
  exact h.congr fun m ↦ inner_conj_symm _ _

/-! ### Convexity of Joint and Maximal Numerical Ranges for Toeplitz Tuples -/

private lemma norm_smul_add_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u w : H) :
    ‖(Real.sqrt t₁ : ℂ) • u + (Real.sqrt t₂ : ℂ) • w‖ ^ 2 =
      t₁ * ‖u‖ ^ 2 + t₂ * ‖w‖ ^ 2 +
        2 * (Real.sqrt t₁ * Real.sqrt t₂ * RCLike.re ⟪u, w⟫_ℂ) := by
  have hadd := @norm_add_sq ℂ H _ _ _ ((Real.sqrt t₁ : ℂ) • u) ((Real.sqrt t₂ : ℂ) • w)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t₁), abs_of_nonneg (Real.sqrt_nonneg t₂),
    mul_pow, mul_pow, Real.sq_sqrt ht₁, Real.sq_sqrt ht₂, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hadd
  rw [RCLike.re_to_complex]
  linarith

private lemma inner_map_smul_add_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u w : H) :
    ⟪(Real.sqrt t₁ : ℂ) • u + (Real.sqrt t₂ : ℂ) • w,
        A ((Real.sqrt t₁ : ℂ) • u + (Real.sqrt t₂ : ℂ) • w)⟫_ℂ =
      ((t₁ : ℂ) * ⟪u, A u⟫_ℂ + (t₂ : ℂ) * ⟪w, A w⟫_ℂ) +
      ((Real.sqrt t₁ * Real.sqrt t₂ : ℝ) : ℂ) * ⟪A.adjoint u, w⟫_ℂ +
      ((Real.sqrt t₂ * Real.sqrt t₁ : ℝ) : ℂ) * ⟪w, A u⟫_ℂ := by
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    Complex.conj_ofReal, Complex.conj_ofReal, ← adjoint_inner_left A w u]
  have h₁ : (Real.sqrt t₁ : ℂ) * (Real.sqrt t₁ : ℂ) = (t₁ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt ht₁]
  have h₂ : (Real.sqrt t₂ : ℂ) * (Real.sqrt t₂ : ℂ) = (t₂ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt ht₂]
  push_cast
  linear_combination ⟪u, A u⟫_ℂ * h₁ + ⟪w, A w⟫_ℂ * h₂

private noncomputable def shiftComboVec (t₁ t₂ : ℝ) (u v : HardySpace) (m : ℕ) : HardySpace :=
  (Real.sqrt t₁ : ℂ) • u + (Real.sqrt t₂ : ℂ) • (unilateralShift ^ m) v

private noncomputable def unitNormalize (z : HardySpace) : HardySpace :=
  ((‖z‖ : ℂ)⁻¹) • z

private lemma norm_unitNormalize {z : HardySpace} (hz : z ≠ 0) : ‖unitNormalize z‖ = 1 := by
  dsimp only [unitNormalize]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma tendsto_toLp_iff_coord {ι : Type*} {f : ℕ → ι → ℂ} {w : EuclideanSpace ℂ ι} :
    Tendsto (fun m ↦ WithLp.toLp 2 (f m)) atTop (𝓝 w) ↔
      ∀ j, Tendsto (fun m ↦ f m j) atTop (𝓝 (w j)) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)
  ⟨fun h j ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) j).continuousAt.tendsto.comp h,
    fun h ↦ (show w = e.symm w.ofLp from rfl) ▸
      e.symm.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)⟩

private lemma tendsto_norm_shiftComboVec {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht : t₁ + t₂ = 1) {u v : HardySpace} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Tendsto (fun m : ℕ ↦ ‖shiftComboVec t₁ t₂ u v m‖) atTop (𝓝 1) := by
  have hsq_eq : ∀ m : ℕ, ‖shiftComboVec t₁ t₂ u v m‖ ^ 2 =
      1 + 2 * (Real.sqrt t₁ * Real.sqrt t₂ * RCLike.re ⟪u, (unilateralShift ^ m) v⟫_ℂ) := by
    intro m
    dsimp only [shiftComboVec]
    rw [norm_smul_add_smul_sq ht₁ ht₂, norm_unilateralShift_pow_apply, hu, hv]
    linear_combination ht
  have hre : Tendsto (fun m : ℕ ↦ RCLike.re ⟪u, (unilateralShift ^ m) v⟫_ℂ) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_inner_unilateralShift_pow_right u v)
  have hcross : Tendsto
      (fun m : ℕ ↦ 2 * (Real.sqrt t₁ * Real.sqrt t₂ * RCLike.re ⟪u, (unilateralShift ^ m) v⟫_ℂ))
      atTop (𝓝 0) := by
    have hc := (hre.const_mul (Real.sqrt t₁ * Real.sqrt t₂)).const_mul 2
    rwa [mul_zero, mul_zero] at hc
  have hsq : Tendsto (fun m : ℕ ↦ ‖shiftComboVec t₁ t₂ u v m‖ ^ 2) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hcross
    rw [add_zero] at h1
    exact h1.congr fun m ↦ (hsq_eq m).symm
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (‖shiftComboVec t₁ t₂ u v m‖ ^ 2))
      atTop (𝓝 (Real.sqrt 1)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_inner_toeplitz_shiftComboVec (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u v : HardySpace) :
    Tendsto (fun m : ℕ ↦ ⟪shiftComboVec t₁ t₂ u v m, toeplitz a (shiftComboVec t₁ t₂ u v m)⟫_ℂ)
      atTop (𝓝 ((t₁ : ℂ) * ⟪u, toeplitz a u⟫_ℂ + (t₂ : ℂ) * ⟪v, toeplitz a v⟫_ℂ)) := by
  set L : ℂ := (t₁ : ℂ) * ⟪u, toeplitz a u⟫_ℂ + (t₂ : ℂ) * ⟪v, toeplitz a v⟫_ℂ
  have heq : ∀ m : ℕ, ⟪shiftComboVec t₁ t₂ u v m, toeplitz a (shiftComboVec t₁ t₂ u v m)⟫_ℂ =
      L + ((Real.sqrt t₁ * Real.sqrt t₂ : ℝ) : ℂ) *
        ⟪(toeplitz a).adjoint u, (unilateralShift ^ m) v⟫_ℂ +
      ((Real.sqrt t₂ * Real.sqrt t₁ : ℝ) : ℂ) *
        ⟪(unilateralShift ^ m) v, toeplitz a u⟫_ℂ := by
    intro m
    dsimp only [shiftComboVec, L]
    rw [inner_map_smul_add_smul (toeplitz a) ht₁ ht₂, inner_unilateralShift_pow_toeplitz]
  have hc₁ : Tendsto (fun m : ℕ ↦ ((Real.sqrt t₁ * Real.sqrt t₂ : ℝ) : ℂ) *
      ⟪(toeplitz a).adjoint u, (unilateralShift ^ m) v⟫_ℂ) atTop (𝓝 0) := by
    have h := (tendsto_inner_unilateralShift_pow_right ((toeplitz a).adjoint u) v).const_mul
      ((Real.sqrt t₁ * Real.sqrt t₂ : ℝ) : ℂ)
    rwa [mul_zero] at h
  have hc₂ : Tendsto (fun m : ℕ ↦ ((Real.sqrt t₂ * Real.sqrt t₁ : ℝ) : ℂ) *
      ⟪(unilateralShift ^ m) v, toeplitz a u⟫_ℂ) atTop (𝓝 0) := by
    have h := (tendsto_inner_unilateralShift_pow_left v (toeplitz a u)).const_mul
      ((Real.sqrt t₂ * Real.sqrt t₁ : ℝ) : ℂ)
    rwa [mul_zero] at h
  have hsum := ((tendsto_const_nhds (x := L)).add hc₁).add hc₂
  rw [add_zero, add_zero] at hsum
  exact hsum.congr fun m ↦ (heq m).symm

private lemma tendsto_inner_toeplitz_unitNormalize_shiftComboVec
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1)
    {u v : HardySpace} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Tendsto (fun m : ℕ ↦ ⟪unitNormalize (shiftComboVec t₁ t₂ u v m),
        toeplitz a (unitNormalize (shiftComboVec t₁ t₂ u v m))⟫_ℂ)
      atTop (𝓝 ((t₁ : ℂ) * ⟪u, toeplitz a u⟫_ℂ + (t₂ : ℂ) * ⟪v, toeplitz a v⟫_ℂ)) := by
  have hnorm := tendsto_norm_shiftComboVec ht₁ ht₂ ht hu hv
  have hc : Tendsto (fun m : ℕ ↦ (‖shiftComboVec t₁ t₂ u v m‖ : ℂ)) atTop (𝓝 1) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hinv : Tendsto (fun m : ℕ ↦ (‖shiftComboVec t₁ t₂ u v m‖ : ℂ)⁻¹) atTop (𝓝 1) := by
    have hi := hc.inv₀ one_ne_zero
    rwa [inv_one] at hi
  have hinv_sq : Tendsto (fun m : ℕ ↦ ((‖shiftComboVec t₁ t₂ u v m‖ : ℂ)⁻¹) *
      ((‖shiftComboVec t₁ t₂ u v m‖ : ℂ)⁻¹)) atTop (𝓝 1) := by
    have hm := hinv.mul hinv
    rwa [mul_one] at hm
  have hmul := hinv_sq.mul (tendsto_inner_toeplitz_shiftComboVec a ht₁ ht₂ u v)
  rw [one_mul] at hmul
  refine hmul.congr fun m ↦ ?_
  dsimp only [unitNormalize]
  rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, mul_assoc]

/-- **Convexity of the closure of the joint numerical range** for an arbitrary tuple of Toeplitz
operators on `HardySpace` (cf. Dash 1972, Theorem 2.6). -/
theorem convex_closure_jointNumericalRange_toeplitz {ι : Type*}
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Convex ℝ (closure (jointNumericalRange (fun j ↦ toeplitz (φ j)))) := by
  set S : Set (EuclideanSpace ℂ ι) := jointNumericalRange (fun j ↦ toeplitz (φ j))
  intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ ht
  have hmem_of_mem : ∀ y₁ ∈ S, ∀ y₂ ∈ S, t₁ • y₁ + t₂ • y₂ ∈ closure S := by
    intro y₁ hy₁_mem y₂ hy₂_mem
    obtain ⟨u, hu, hy₁⟩ := mem_jointNumericalRange_iff.mp hy₁_mem
    obtain ⟨v, hv, hy₂⟩ := mem_jointNumericalRange_iff.mp hy₂_mem
    have hnorm := tendsto_norm_shiftComboVec ht₁ ht₂ ht hu hv
    have hev_ne : ∀ᶠ m : ℕ in atTop, shiftComboVec t₁ t₂ u v m ≠ 0 := by
      filter_upwards [hnorm.eventually (Ioi_mem_nhds zero_lt_one)] with m hm hz0
      rw [hz0, norm_zero] at hm
      exact lt_irrefl 0 hm
    have hlim : Tendsto (fun m : ℕ ↦ WithLp.toLp 2 (fun j ↦
        ⟪unitNormalize (shiftComboVec t₁ t₂ u v m),
          toeplitz (φ j) (unitNormalize (shiftComboVec t₁ t₂ u v m))⟫_ℂ))
        atTop (𝓝 (t₁ • y₁ + t₂ • y₂)) := by
      refine tendsto_toLp_iff_coord.mpr fun j ↦ ?_
      have hj := tendsto_inner_toeplitz_unitNormalize_shiftComboVec (φ j) ht₁ ht₂ ht hu hv
      have hval : (t₁ : ℂ) * ⟪u, toeplitz (φ j) u⟫_ℂ + (t₂ : ℂ) * ⟪v, toeplitz (φ j) v⟫_ℂ =
          (t₁ • y₁ + t₂ • y₂) j := by
        rw [← hy₁ j, ← hy₂ j, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          Complex.real_smul, Complex.real_smul]
      rwa [hval] at hj
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hev_ne] with m hm
    exact mem_jointNumericalRange_iff.mpr
      ⟨unitNormalize (shiftComboVec t₁ t₂ u v m), norm_unitNormalize hm, fun _ ↦ rfl⟩
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)
  let f : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun p ↦ e.symm (t₁ • e p.1 + t₂ • e p.2)
  have hf_eq : ∀ y₁ y₂ : EuclideanSpace ℂ ι, f (y₁, y₂) = t₁ • y₁ + t₂ • y₂ := fun y₁ y₂ ↦ by
    ext j
    rfl
  have hf_cont : Continuous f :=
    e.symm.continuous.comp
      (((e.continuous.comp continuous_fst).const_smul t₁).add
        ((e.continuous.comp continuous_snd).const_smul t₂))
  have hsub : closure S ×ˢ closure S ⊆ f ⁻¹' closure S := by
    rw [← closure_prod_eq]
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_closure.preimage hf_cont)
    rw [Set.mem_preimage, hf_eq]
    exact hmem_of_mem p.1 hp.1 p.2 hp.2
  simpa only [Set.mem_preimage, hf_eq] using hsub (mk_mem_prod hw₁ hw₂)

private lemma exists_unit_shiftCombo_approx {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1)
    {u v : HardySpace} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let T : ι → HardySpace →L[ℂ] HardySpace := fun j ↦ toeplitz (φ j)
    ∃ y : HardySpace, ‖y‖ = 1 ∧
      t₁ * ‖columnOp T u‖ ^ 2 + t₂ * ‖columnOp T v‖ ^ 2 - ε ≤ ‖columnOp T y‖ ^ 2 ∧
      dist (WithLp.toLp 2 (fun j ↦ ⟪y, T j y⟫_ℂ))
        (WithLp.toLp 2 (fun j ↦ (t₁ : ℂ) * ⟪u, T j u⟫_ℂ + (t₂ : ℂ) * ⟪v, T j v⟫_ℂ)) < ε := by
  intro T
  set z : ℕ → HardySpace := shiftComboVec t₁ t₂ u v
  set c₀ : ℝ := t₁ * ‖columnOp T u‖ ^ 2 + t₂ * ‖columnOp T v‖ ^ 2
  set cross : ℕ → ℝ := fun m ↦ 2 * (Real.sqrt t₁ * Real.sqrt t₂ *
    RCLike.re ⟪columnOp T u, columnOp T ((unilateralShift ^ m) v)⟫_ℂ)
  have hcross_lim : Tendsto cross atTop (𝓝 0) := by
    have hsum_lim : Tendsto
        (fun m : ℕ ↦ ⟪columnOp T u, columnOp T ((unilateralShift ^ m) v)⟫_ℂ) atTop (𝓝 0) :=
      (tendsto_inner_unilateralShift_pow_right ((columnOp T).adjoint (columnOp T u)) v).congr
        fun m ↦ adjoint_inner_left (columnOp T) ((unilateralShift ^ m) v) (columnOp T u)
    have hre : Tendsto
        (fun m : ℕ ↦ RCLike.re ⟪columnOp T u, columnOp T ((unilateralShift ^ m) v)⟫_ℂ)
        atTop (𝓝 0) :=
      Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have hc := (hre.const_mul (Real.sqrt t₁ * Real.sqrt t₂)).const_mul 2
    rwa [mul_zero, mul_zero] at hc
  have hcol_ge : ∀ m : ℕ, c₀ + cross m ≤ ‖columnOp T (z m)‖ ^ 2 := by
    intro m
    have hmap : columnOp T (z m) = (Real.sqrt t₁ : ℂ) • columnOp T u +
        (Real.sqrt t₂ : ℂ) • columnOp T ((unilateralShift ^ m) v) := by
      dsimp only [z, shiftComboVec]
      rw [map_add, map_smul, map_smul]
    rw [hmap, norm_smul_add_smul_sq ht₁ ht₂]
    have hmono : ‖columnOp T v‖ ^ 2 ≤ ‖columnOp T ((unilateralShift ^ m) v)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_columnOp_toeplitz_le_unilateralShift_pow_apply φ m v) 2
    dsimp only [c₀, cross]
    nlinarith
  have hnorm_z : Tendsto (fun m : ℕ ↦ ‖z m‖) atTop (𝓝 1) :=
    tendsto_norm_shiftComboVec ht₁ ht₂ ht hu hv
  have hquot_lim : Tendsto (fun m : ℕ ↦ (c₀ + cross m) / ‖z m‖ ^ 2) atTop (𝓝 c₀) := by
    have hnum := (tendsto_const_nhds (x := c₀)).add hcross_lim
    have hden := hnorm_z.pow 2
    rw [add_zero] at hnum
    rw [one_pow] at hden
    have hdiv := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  have hcoord_lim : Tendsto (fun m : ℕ ↦ WithLp.toLp 2 (fun j ↦
      ⟪unitNormalize (z m), T j (unitNormalize (z m))⟫_ℂ)) atTop
      (𝓝 (WithLp.toLp 2 (fun j ↦ (t₁ : ℂ) * ⟪u, T j u⟫_ℂ + (t₂ : ℂ) * ⟪v, T j v⟫_ℂ))) :=
    tendsto_toLp_iff_coord.mpr fun j ↦
      tendsto_inner_toeplitz_unitNormalize_shiftComboVec (φ j) ht₁ ht₂ ht hu hv
  have hev : ∀ᶠ m : ℕ in atTop, 0 < ‖z m‖ ∧ c₀ - ε < (c₀ + cross m) / ‖z m‖ ^ 2 ∧
      dist (WithLp.toLp 2 (fun j ↦ ⟪unitNormalize (z m), T j (unitNormalize (z m))⟫_ℂ))
        (WithLp.toLp 2 (fun j ↦ (t₁ : ℂ) * ⟪u, T j u⟫_ℂ + (t₂ : ℂ) * ⟪v, T j v⟫_ℂ)) < ε :=
    (hnorm_z.eventually (Ioi_mem_nhds zero_lt_one)).and <|
      (hquot_lim.eventually (Ioi_mem_nhds (sub_lt_self c₀ hε))).and <|
        (Metric.tendsto_nhds.mp hcoord_lim) ε hε
  obtain ⟨m, hm_pos, hm_low, hm_dist⟩ := hev.exists
  have hzm_ne : z m ≠ 0 := norm_pos_iff.mp hm_pos
  refine ⟨unitNormalize (z m), norm_unitNormalize hzm_ne, ?_, hm_dist⟩
  have hcol_norm : ‖columnOp T (unitNormalize (z m))‖ ^ 2 =
      ‖columnOp T (z m)‖ ^ 2 / ‖z m‖ ^ 2 := by
    dsimp only [unitNormalize]
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos,
      inv_mul_eq_div, div_pow]
  rw [hcol_norm]
  exact hm_low.le.trans (div_le_div_of_nonneg_right (hcol_ge m) (sq_nonneg _))

/-- **Convexity of the joint maximal numerical range** `W₀(T)` for every finite tuple of Toeplitz
operators on `HardySpace`. -/
theorem convex_jointMaximalNumericalRange_toeplitz {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Convex ℝ (jointMaximalNumericalRange (fun j ↦ toeplitz (φ j))) := by
  set T : ι → HardySpace →L[ℂ] HardySpace := fun j ↦ toeplitz (φ j)
  intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ ht
  obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := mem_jointMaximalNumericalRange_iff.mp hw₁
  obtain ⟨v, hv_unit, hv_norm, hv_inner⟩ := mem_jointMaximalNumericalRange_iff.mp hw₂
  have hex : ∀ n : ℕ, ∃ y : HardySpace, ‖y‖ = 1 ∧
      t₁ * ‖columnOp T (u n)‖ ^ 2 + t₂ * ‖columnOp T (v n)‖ ^ 2 - 1 / ((n : ℝ) + 1) ≤
        ‖columnOp T y‖ ^ 2 ∧
      dist (WithLp.toLp 2 (fun j ↦ ⟪y, T j y⟫_ℂ))
        (WithLp.toLp 2 (fun j ↦ (t₁ : ℂ) * ⟪u n, T j (u n)⟫_ℂ +
          (t₂ : ℂ) * ⟪v n, T j (v n)⟫_ℂ)) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_unit_shiftCombo_approx φ ht₁ ht₂ ht (hu_unit n) (hv_unit n) (by positivity)
  choose y hy_unit hy_low hy_dist using hex
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_jointMaximalNumericalRange_iff.mpr ⟨y, hy_unit, ?_, tendsto_toLp_iff_coord.mp ?_⟩
  · have hlow_lim : Tendsto (fun n : ℕ ↦
        t₁ * ‖columnOp T (u n)‖ ^ 2 + t₂ * ‖columnOp T (v n)‖ ^ 2 - 1 / ((n : ℝ) + 1))
        atTop (𝓝 (‖columnOp T‖ ^ 2)) := by
      have htarget : t₁ * ‖columnOp T‖ ^ 2 + t₂ * ‖columnOp T‖ ^ 2 - 0 = ‖columnOp T‖ ^ 2 := by
        linear_combination ‖columnOp T‖ ^ 2 * ht
      rw [← htarget]
      exact (((hu_norm.pow 2).const_mul t₁).add ((hv_norm.pow 2).const_mul t₂)).sub hinv
    have hsq_lim : Tendsto (fun n : ℕ ↦ ‖columnOp T (y n)‖ ^ 2) atTop (𝓝 (‖columnOp T‖ ^ 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hy_low fun n ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [hy_unit n] using (columnOp T).le_opNorm (y n)) 2
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖columnOp T (y n)‖ ^ 2))
        atTop (𝓝 (Real.sqrt (‖columnOp T‖ ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    rw [Real.sqrt_sq (norm_nonneg (columnOp T))] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  · have hmid_lim : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 (fun j ↦
        (t₁ : ℂ) * ⟪u n, T j (u n)⟫_ℂ + (t₂ : ℂ) * ⟪v n, T j (v n)⟫_ℂ))
        atTop (𝓝 (t₁ • w₁ + t₂ • w₂)) := by
      refine tendsto_toLp_iff_coord.mpr fun j ↦ ?_
      have hj := ((hu_inner j).const_mul (t₁ : ℂ)).add ((hv_inner j).const_mul (t₂ : ℂ))
      have hval : (t₁ : ℂ) * w₁ j + (t₂ : ℂ) * w₂ j = (t₁ • w₁ + t₂ • w₂) j := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, Complex.real_smul, Complex.real_smul]
      rwa [hval] at hj
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hinv.eventually (Iio_mem_nhds (half_pos hε)),
      (Metric.tendsto_nhds.mp hmid_lim) (ε / 2) (half_pos hε)] with n hn1 hn2
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add ((hy_dist n).trans hn1) hn2).trans_eq (add_halves ε))

/-- Scalar-addition shifts of Toeplitz tuples have convex joint maximal numerical range. -/
theorem convex_jointMaximalNumericalRange_toeplitz_add_smul_id {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ι → ℂ) :
    Convex ℝ (jointMaximalNumericalRange
      (fun j ↦ toeplitz (φ j) + c j • ContinuousLinearMap.id ℂ HardySpace)) := by
  have heq : (fun j ↦ toeplitz (φ j) + c j • ContinuousLinearMap.id ℂ HardySpace) =
      fun j ↦ toeplitz (φ j + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c j)) := by
    funext j
    exact toeplitz_add_smul_id (φ j) (c j)
  rw [heq]
  exact convex_jointMaximalNumericalRange_toeplitz _

/-- Scalar-subtraction shifts of Toeplitz tuples have convex joint maximal numerical range. -/
theorem convex_jointMaximalNumericalRange_toeplitz_sub_smul_id {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ι → ℂ) :
    Convex ℝ (jointMaximalNumericalRange
      (fun j ↦ toeplitz (φ j) - c j • ContinuousLinearMap.id ℂ HardySpace)) := by
  have heq : (fun j ↦ toeplitz (φ j) - c j • ContinuousLinearMap.id ℂ HardySpace) =
      fun j ↦ toeplitz (φ j - algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c j)) := by
    funext j
    exact toeplitz_sub_smul_id (φ j) (c j)
  rw [heq]
  exact convex_jointMaximalNumericalRange_toeplitz _

/-- The joint numerical range of any Toeplitz tuple on `HardySpace` is nonempty. -/
theorem jointNumericalRange_toeplitz_nonempty {ι : Type*}
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (jointNumericalRange (fun j ↦ toeplitz (φ j))).Nonempty :=
  jointNumericalRange_nonempty _

/-- The joint maximal numerical range of any finite Toeplitz tuple on `HardySpace` is nonempty. -/
theorem jointMaximalNumericalRange_toeplitz_nonempty {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (jointMaximalNumericalRange (fun j ↦ toeplitz (φ j))).Nonempty :=
  jointMaximalNumericalRange_nonempty _

end HardyToeplitz
