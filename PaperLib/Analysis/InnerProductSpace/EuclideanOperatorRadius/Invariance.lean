module

public import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Multivariable Euclidean Operator Radius and Norm: Seminorm Laws, Symmetries, and `C*`-Bounds

This module establishes the seminorm structure, coordinate and `ℓ²` comparison bounds, reindexing
and isometric/unitary/adjoint symmetries, Popescu's `C*`-algebraic operator-modulus bounds, and
complex adjoint-pair and Cartesian numerical-radius identities for the multivariable Euclidean
operator radius `w_e(T)` and Euclidean operator norm `‖T‖_e` over `RCLike 𝕜` (`ℝ` or `ℂ`),
together with their binary pair specializations, proved under standard Lean axioms:

1. **Seminorm laws, coordinate bounds, and domination**: zero values and definiteness
   (`euclideanOpNorm_eq_zero_iff`, and `euclideanOpRadius_eq_zero_iff` over `ℂ`), absolute
   homogeneity and unit-phase right-slot invariance, subadditivity via Minkowski's inequality on
   `EuclideanSpace 𝕜 ι`, coordinate lower bounds, `ℓ²` upper bounds, and domination
   `euclideanOpRadius T ≤ euclideanOpNorm T`.
2. **Reindexing, reductions, and isometric, unitary, and adjoint invariance**: bijection
   reindexing along `κ ≃ ι`, empty- and singleton-index reductions, binary symmetry and zero-slot
   reductions, conjugation/composition invariance under surjective linear isometries and unitary
   operators, and componentwise and binary Hilbert-space adjoint invariance.
3. **Popescu `C*`-bounds and complex adjoint-pair and Cartesian identities**: on complete Hilbert
   spaces, `euclideanOpNorm T ^ 2 ≤ ‖∑ i, (T i).modulus ^ 2‖`,
   `euclideanOpNorm T ^ 2 ≤ ‖∑ i, ((T i)†).modulus ^ 2‖`, and
   `euclideanOpRadius T ^ 2 ≤ min ‖∑ i, (T i).modulus ^ 2‖ ‖∑ i, ((T i)†).modulus ^ 2‖` (with
   binary pair forms), and over `ℂ`, `euclideanOpRadiusPair T (T†) = √2 * T.numericalRadius` and
   `euclideanOpRadiusPair (ℜ T) (ℑ T) = T.numericalRadius`.

## Main declarations

* `ContinuousLinearMap.euclideanOpRadius_zero`, `ContinuousLinearMap.euclideanOpNorm_zero`,
  `ContinuousLinearMap.euclideanOpNorm_eq_zero_iff`,
  `ContinuousLinearMap.euclideanOpRadius_eq_zero_iff`,
  `ContinuousLinearMap.euclideanOpRadius_smul`, `ContinuousLinearMap.euclideanOpNorm_smul`,
  `ContinuousLinearMap.euclideanOpRadius_add_le`, `ContinuousLinearMap.euclideanOpNorm_add_le`:
  zero, definiteness, homogeneity, and triangle inequalities for `euclideanOpRadius` and
  `euclideanOpNorm` (with binary pair counterparts).
* `ContinuousLinearMap.numericalRadius_le_euclideanOpRadius`,
  `ContinuousLinearMap.euclideanOpRadius_le_sqrt_sum_sq`,
  `ContinuousLinearMap.opNorm_le_euclideanOpNorm`,
  `ContinuousLinearMap.euclideanOpNorm_le_sqrt_sum_sq`,
  `ContinuousLinearMap.euclideanOpRadius_le_euclideanOpNorm`: coordinate lower bounds, `ℓ²` upper
  bounds, and domination of the Euclidean operator radius by the Euclidean operator norm.
* `ContinuousLinearMap.euclideanOpRadius_comp_equiv`,
  `ContinuousLinearMap.euclideanOpNorm_comp_equiv`,
  `ContinuousLinearMap.euclideanOpRadius_of_unique`,
  `ContinuousLinearMap.euclideanOpNorm_of_unique`,
  `ContinuousLinearMap.euclideanOpRadius_conj_linearIsometryEquiv`,
  `ContinuousLinearMap.euclideanOpNorm_comp_linearIsometryEquiv`,
  `ContinuousLinearMap.euclideanOpRadius_unitary_conj`,
  `ContinuousLinearMap.euclideanOpNorm_unitary_conj`,
  `ContinuousLinearMap.euclideanOpRadius_adjoint`,
  `ContinuousLinearMap.euclideanOpNorm_adjoint`: reindexing, index reductions, binary symmetries,
  and isometric, unitary, and adjoint invariance.
* `ContinuousLinearMap.euclideanOpNorm_sq_le_norm_sum_modulus_sq`,
  `ContinuousLinearMap.euclideanOpNorm_sq_le_norm_sum_modulus_adjoint_sq`,
  `ContinuousLinearMap.euclideanOpRadius_sq_le_min_norm_sum_modulus_sq`,
  `ContinuousLinearMap.euclideanOpRadiusPair_self_adjoint`,
  `ContinuousLinearMap.euclideanOpRadiusPair_realPart_imaginaryPart`: Popescu `C*`-upper bounds
  and complex adjoint-pair and Cartesian numerical-radius identities.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *Numerical Radius Bounds via the Euclidean Operator
  Radius and Norm*, arXiv:2310.03966 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace ContinuousLinearMap

/-! ### Seminorm Laws, Coordinate Bounds, Reindexing, and Invariance -/

section SeminormRadius

variable {𝕜 E E' ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E']

/-- The zero family has Euclidean operator radius `0`. -/
@[simp] theorem euclideanOpRadius_zero : euclideanOpRadius (0 : ι → E →L[𝕜] E) = 0 :=
  le_antisymm ((euclideanOpRadius_le_iff le_rfl).mpr fun _ _ ↦ by simp)
    (euclideanOpRadius_nonneg 0)

/-- The zero pair `(0, 0)` has binary Euclidean operator radius `0`. -/
theorem euclideanOpRadiusPair_zero_zero : euclideanOpRadiusPair (0 : E →L[𝕜] E) 0 = 0 :=
  le_antisymm ((euclideanOpRadiusPair_le_iff le_rfl).mpr fun _ _ ↦ by simp)
    (euclideanOpRadiusPair_nonneg 0 0)

/-- Absolute homogeneity: `euclideanOpRadius (c • T) = ‖c‖ * euclideanOpRadius T`. -/
theorem euclideanOpRadius_smul (c : 𝕜) (T : ι → E →L[𝕜] E) :
    euclideanOpRadius (c • T) = ‖c‖ * euclideanOpRadius T := by
  by_cases hc : c = 0
  · subst hc; simp
  have hle : ∀ (a : 𝕜) (S : ι → E →L[𝕜] E),
      euclideanOpRadius (a • S) ≤ ‖a‖ * euclideanOpRadius S := fun a S ↦ by
    rw [euclideanOpRadius_le_iff (mul_nonneg (norm_nonneg a) (euclideanOpRadius_nonneg S))]
    intro x hx
    have hsq : ∀ i : ι, ‖⟪x, (a • S) i x⟫_𝕜‖ ^ 2 = ‖a‖ ^ 2 * ‖⟪x, S i x⟫_𝕜‖ ^ 2 := fun i ↦ by
      simp [Pi.smul_apply, smul_apply, inner_smul_right, norm_mul, mul_pow]
    simp_rw [hsq, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg a)]
    exact mul_le_mul_of_nonneg_left
      ((euclideanOpRadius_le_iff (euclideanOpRadius_nonneg S)).mp le_rfl x hx) (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  have hinv := hle c⁻¹ (c • T)
  rw [inv_smul_smul₀ hc, norm_inv] at hinv
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Binary absolute homogeneity: `euclideanOpRadiusPair (c • A) (c • B) = ‖c‖ * ...`. -/
theorem euclideanOpRadiusPair_smul (c : 𝕜) (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair (c • A) (c • B) = ‖c‖ * euclideanOpRadiusPair A B := by
  rw [euclideanOpRadiusPair_def, euclideanOpRadiusPair_def, ← euclideanOpRadius_smul]
  congr 1; ext i; fin_cases i <;> rfl

/-- Unit-phase invariance in the right slot of `euclideanOpRadiusPair` when `‖u‖ = 1`. -/
theorem euclideanOpRadiusPair_smul_right_of_norm_eq_one {u : 𝕜} (hu : ‖u‖ = 1)
    (A B : E →L[𝕜] E) : euclideanOpRadiusPair A (u • B) = euclideanOpRadiusPair A B := by
  simp only [euclideanOpRadiusPair_eq_sSup, smul_apply, inner_smul_right, norm_mul, hu, one_mul]

/-- Subadditivity: `euclideanOpRadius (S + T) ≤ euclideanOpRadius S + euclideanOpRadius T`. -/
theorem euclideanOpRadius_add_le (S T : ι → E →L[𝕜] E) :
    euclideanOpRadius (S + T) ≤ euclideanOpRadius S + euclideanOpRadius T := by
  rw [euclideanOpRadius_le_iff
    (add_nonneg (euclideanOpRadius_nonneg S) (euclideanOpRadius_nonneg T))]
  intro x hx
  let u : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ ⟪x, S i x⟫_𝕜)
  let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ ⟪x, T i x⟫_𝕜)
  have huv : ‖u + v‖ = √(∑ i : ι, ‖⟪x, (S + T) i x⟫_𝕜‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, v, Pi.add_apply, add_apply, inner_add_right]
  calc √(∑ i : ι, ‖⟪x, (S + T) i x⟫_𝕜‖ ^ 2)
      = ‖u + v‖ := huv.symm
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = √(∑ i : ι, ‖⟪x, S i x⟫_𝕜‖ ^ 2) + √(∑ i : ι, ‖⟪x, T i x⟫_𝕜‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    _ ≤ euclideanOpRadius S + euclideanOpRadius T :=
        add_le_add ((euclideanOpRadius_le_iff (euclideanOpRadius_nonneg S)).mp le_rfl x hx)
          ((euclideanOpRadius_le_iff (euclideanOpRadius_nonneg T)).mp le_rfl x hx)

/-- Subadditivity of the binary Euclidean operator radius. -/
theorem euclideanOpRadiusPair_add_le (A₁ A₂ B₁ B₂ : E →L[𝕜] E) :
    euclideanOpRadiusPair (A₁ + A₂) (B₁ + B₂) ≤
      euclideanOpRadiusPair A₁ B₁ + euclideanOpRadiusPair A₂ B₂ := by
  rw [euclideanOpRadiusPair_def, euclideanOpRadiusPair_def, euclideanOpRadiusPair_def]
  have hsum : ![A₁ + A₂, B₁ + B₂] = ![A₁, B₁] + ![A₂, B₂] := by ext i; fin_cases i <;> rfl
  exact hsum ▸ euclideanOpRadius_add_le ![A₁, B₁] ![A₂, B₂]

/-- Coordinate lower bound: `(T j).numericalRadius ≤ euclideanOpRadius T` for every `j : ι`. -/
theorem numericalRadius_le_euclideanOpRadius (T : ι → E →L[𝕜] E) (j : ι) :
    (T j).numericalRadius ≤ euclideanOpRadius T := by
  rw [numericalRadius_def, norm_image_numericalRange_eq]
  refine Real.sSup_le ?_ (euclideanOpRadius_nonneg T)
  rintro _ ⟨x, hx, rfl⟩
  exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖⟪x, T i x⟫_𝕜‖)
    (Finset.mem_univ j))).trans
    ((euclideanOpRadius_le_iff (euclideanOpRadius_nonneg T)).mp le_rfl x (by simpa using hx))

/-- `ℓ²` upper bound: `euclideanOpRadius T ≤ √(∑ i, (T i).numericalRadius ^ 2)`. -/
theorem euclideanOpRadius_le_sqrt_sum_sq (T : ι → E →L[𝕜] E) :
    euclideanOpRadius T ≤ √(∑ i : ι, (T i).numericalRadius ^ 2) := by
  rw [euclideanOpRadius_le_iff (Real.sqrt_nonneg _)]; intro x hx
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [(T i).numericalRadius_def]
  exact le_csSup (T i).bddAbove_norm_image_numericalRange
    ⟨⟪x, T i x⟫_𝕜, (T i).inner_apply_self_mem_numericalRange hx, rfl⟩

/-- Binary coordinate lower bound for `euclideanOpRadiusPair`. -/
theorem max_numericalRadius_le_euclideanOpRadiusPair (A B : E →L[𝕜] E) :
    max A.numericalRadius B.numericalRadius ≤ euclideanOpRadiusPair A B :=
  max_le
    (by simpa [euclideanOpRadiusPair_def] using numericalRadius_le_euclideanOpRadius ![A, B] 0)
    (by simpa [euclideanOpRadiusPair_def] using numericalRadius_le_euclideanOpRadius ![A, B] 1)

/-- Binary `ℓ²` upper bound for `euclideanOpRadiusPair`. -/
theorem euclideanOpRadiusPair_le_sqrt_add_sq (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B ≤ √(A.numericalRadius ^ 2 + B.numericalRadius ^ 2) := by
  simpa [euclideanOpRadiusPair_def, Fin.sum_univ_two] using
    euclideanOpRadius_le_sqrt_sum_sq ![A, B]

/-- Domination: `euclideanOpRadius T ≤ euclideanOpNorm T`. -/
theorem euclideanOpRadius_le_euclideanOpNorm (T : ι → E →L[𝕜] E) :
    euclideanOpRadius T ≤ euclideanOpNorm T :=
  (euclideanOpRadius_le_iff (euclideanOpNorm_nonneg T)).mpr fun x hx ↦
    (euclideanOpNorm_le_iff (euclideanOpNorm_nonneg T)).mp le_rfl x x hx hx

/-- Binary domination: `euclideanOpRadiusPair A B ≤ euclideanOpNormPair A B`. -/
theorem euclideanOpRadiusPair_le_euclideanOpNormPair (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B ≤ euclideanOpNormPair A B := by
  rw [euclideanOpRadiusPair_def, euclideanOpNormPair_def]
  exact euclideanOpRadius_le_euclideanOpNorm ![A, B]

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `euclideanOpRadius`. -/
theorem euclideanOpRadius_comp_equiv {κ : Type*} [Fintype κ] (T : ι → E →L[𝕜] E) (e : κ ≃ ι) :
    euclideanOpRadius (T ∘ e) = euclideanOpRadius T := by
  simp only [euclideanOpRadius_def]
  congr 2; ext x; congr 1; exact e.sum_comp fun i ↦ ‖⟪x, T i x⟫_𝕜‖ ^ 2

/-- Empty-index-set reduction: when `IsEmpty ι`, `euclideanOpRadius T = 0`. -/
@[simp] theorem euclideanOpRadius_of_isEmpty [IsEmpty ι] (T : ι → E →L[𝕜] E) :
    euclideanOpRadius T = 0 :=
  le_antisymm ((euclideanOpRadius_le_iff le_rfl).mpr fun _ _ ↦ by simp)
    (euclideanOpRadius_nonneg T)

/-- Singleton-index-set reduction: `euclideanOpRadius T = (T default).numericalRadius`. -/
theorem euclideanOpRadius_of_unique [Unique ι] (T : ι → E →L[𝕜] E) :
    euclideanOpRadius T = (T default).numericalRadius := by
  rw [euclideanOpRadius_def, numericalRadius_def, norm_image_numericalRange_eq]
  congr 2; ext x; simp

/-- Symmetry: `euclideanOpRadiusPair A B = euclideanOpRadiusPair B A`. -/
theorem euclideanOpRadiusPair_comm (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B = euclideanOpRadiusPair B A := by
  simp only [euclideanOpRadiusPair_eq_sSup, add_comm]

/-- Right-zero reduction for the binary Euclidean operator radius. -/
@[simp] theorem euclideanOpRadiusPair_zero_right (A : E →L[𝕜] E) :
    euclideanOpRadiusPair A 0 = A.numericalRadius := by
  simp only [euclideanOpRadiusPair_eq_sSup, zero_apply, inner_zero_right, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg _), numericalRadius_def, norm_image_numericalRange_eq]

/-- Left-zero reduction for the binary Euclidean operator radius. -/
@[simp] theorem euclideanOpRadiusPair_zero_left (B : E →L[𝕜] E) :
    euclideanOpRadiusPair 0 B = B.numericalRadius := by
  rw [euclideanOpRadiusPair_comm, euclideanOpRadiusPair_zero_right]

/-- Surjective linear-isometry conjugation preserves `euclideanOpRadius`. -/
theorem euclideanOpRadius_conj_linearIsometryEquiv (U : E' ≃ₗᵢ[𝕜] E) (T : ι → E →L[𝕜] E) :
    euclideanOpRadius (fun i ↦ (U.symm : E →L[𝕜] E') ∘L T i ∘L (U : E' →L[𝕜] E)) =
      euclideanOpRadius T := by
  rw [euclideanOpRadius_def, euclideanOpRadius_def]
  congr 1; ext r; constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨U x', by simpa [Metric.mem_sphere, dist_zero_right, U.norm_map] using hx', ?_⟩
    dsimp only; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [comp_apply, LinearIsometryEquiv.coe_coe'', ← U.inner_map_map, U.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨U.symm x, by simpa [Metric.mem_sphere, dist_zero_right, U.symm.norm_map] using hx, ?_⟩
    dsimp only; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [comp_apply, LinearIsometryEquiv.coe_coe'', ← U.inner_map_map, U.apply_symm_apply]

end SeminormRadius

section SeminormOpNorm

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The zero family has Euclidean operator norm `0`. -/
@[simp] theorem euclideanOpNorm_zero : euclideanOpNorm (0 : ι → E →L[𝕜] F) = 0 :=
  le_antisymm ((euclideanOpNorm_le_iff_of_closedBall le_rfl).mpr fun _ _ ↦ by simp)
    (euclideanOpNorm_nonneg 0)

/-- The zero pair `(0, 0)` has binary Euclidean operator norm `0`. -/
theorem euclideanOpNormPair_zero_zero : euclideanOpNormPair (0 : E →L[𝕜] F) 0 = 0 := by
  rw [euclideanOpNormPair_def]
  exact le_antisymm ((euclideanOpNorm_le_iff_of_closedBall le_rfl).mpr fun _ _ ↦ by
    simp [Fin.sum_univ_two]) (euclideanOpNorm_nonneg _)

/-- Absolute homogeneity: `euclideanOpNorm (c • T) = ‖c‖ * euclideanOpNorm T`. -/
theorem euclideanOpNorm_smul (c : 𝕜) (T : ι → E →L[𝕜] F) :
    euclideanOpNorm (c • T) = ‖c‖ * euclideanOpNorm T := by
  by_cases hc : c = 0
  · subst hc; simp
  have hle : ∀ (a : 𝕜) (S : ι → E →L[𝕜] F),
      euclideanOpNorm (a • S) ≤ ‖a‖ * euclideanOpNorm S := fun a S ↦ by
    rw [euclideanOpNorm_le_iff_of_closedBall
      (mul_nonneg (norm_nonneg a) (euclideanOpNorm_nonneg S))]
    intro d hd
    have hpull : ∑ i : ι, d.ofLp i • (a • S) i = a • ∑ i : ι, d.ofLp i • S i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_comm]
    rw [hpull, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_sum_smul_le_euclideanOpNorm S hd) (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  have hinv := hle c⁻¹ (c • T)
  rw [inv_smul_smul₀ hc, norm_inv] at hinv
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Binary absolute homogeneity: `euclideanOpNormPair (c • A) (c • B) = ‖c‖ * ...`. -/
theorem euclideanOpNormPair_smul (c : 𝕜) (A B : E →L[𝕜] F) :
    euclideanOpNormPair (c • A) (c • B) = ‖c‖ * euclideanOpNormPair A B := by
  rw [euclideanOpNormPair_def, euclideanOpNormPair_def, ← euclideanOpNorm_smul]
  congr 1; ext i; fin_cases i <;> rfl

/-- Unit-phase invariance in the right slot of `euclideanOpNormPair` when `‖u‖ = 1`. -/
theorem euclideanOpNormPair_smul_right_of_norm_eq_one {u : 𝕜} (hu : ‖u‖ = 1)
    (A B : E →L[𝕜] F) : euclideanOpNormPair A (u • B) = euclideanOpNormPair A B := by
  rw [euclideanOpNormPair_eq_sSup_ball, euclideanOpNormPair_eq_sSup_ball]
  congr 1; ext r; constructor
  · rintro ⟨c₁, c₂, hc, rfl⟩
    exact ⟨c₁, c₂ * u, by simpa [norm_mul, hu] using hc, by rw [smul_smul]⟩
  · rintro ⟨c₁, c₂, hc, rfl⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    refine ⟨c₁, c₂ * u⁻¹, by simpa [norm_mul, norm_inv, hu] using hc, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]

/-- Subadditivity: `euclideanOpNorm (S + T) ≤ euclideanOpNorm S + euclideanOpNorm T`. -/
theorem euclideanOpNorm_add_le (S T : ι → E →L[𝕜] F) :
    euclideanOpNorm (S + T) ≤ euclideanOpNorm S + euclideanOpNorm T := by
  rw [euclideanOpNorm_le_iff_of_closedBall
    (add_nonneg (euclideanOpNorm_nonneg S) (euclideanOpNorm_nonneg T))]
  intro c hc
  have hsplit : ∑ i : ι, c.ofLp i • (S + T) i =
      (∑ i : ι, c.ofLp i • S i) + ∑ i : ι, c.ofLp i • T i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, smul_add]
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sum_smul_le_euclideanOpNorm S hc) (norm_sum_smul_le_euclideanOpNorm T hc))

/-- Subadditivity of the binary Euclidean operator norm. -/
theorem euclideanOpNormPair_add_le (A₁ A₂ B₁ B₂ : E →L[𝕜] F) :
    euclideanOpNormPair (A₁ + A₂) (B₁ + B₂) ≤
      euclideanOpNormPair A₁ B₁ + euclideanOpNormPair A₂ B₂ := by
  rw [euclideanOpNormPair_def, euclideanOpNormPair_def, euclideanOpNormPair_def]
  have hsum : ![A₁ + A₂, B₁ + B₂] = ![A₁, B₁] + ![A₂, B₂] := by ext i; fin_cases i <;> rfl
  exact hsum ▸ euclideanOpNorm_add_le ![A₁, B₁] ![A₂, B₂]

/-- Coordinate lower bound: `‖T j‖ ≤ euclideanOpNorm T` for every `j : ι`. -/
theorem opNorm_le_euclideanOpNorm (T : ι → E →L[𝕜] F) (j : ι) :
    ‖T j‖ ≤ euclideanOpNorm T := by
  classical
  let c : EuclideanSpace 𝕜 ι := EuclideanSpace.single j (1 : 𝕜)
  have hc : ∑ i : ι, ‖c.ofLp i‖ ^ 2 ≤ 1 := by
    rw [← mem_closedBall_euclideanSpace_one_iff, Metric.mem_closedBall, dist_zero_right,
      (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := ι)).1 j]
  have hsum : ∑ i : ι, c.ofLp i • T i = T j := by
    have hterm : ∀ i : ι, c.ofLp i • T i = if i = j then T j else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [c]
      · simp [c, hij]
    simp_rw [hterm]; simp
  exact hsum ▸ norm_sum_smul_le_euclideanOpNorm T hc

/-- `ℓ²` upper bound: `euclideanOpNorm T ≤ √(∑ i, ‖T i‖ ^ 2)`. -/
theorem euclideanOpNorm_le_sqrt_sum_sq (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T ≤ √(∑ i : ι, ‖T i‖ ^ 2) := by
  rw [euclideanOpNorm_le_iff_of_closedBall (Real.sqrt_nonneg _)]; intro c hc
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖∑ i : ι, c.ofLp i • T i‖ ^ 2
      ≤ (∑ i : ι, ‖c.ofLp i‖ * ‖T i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul _ _).le)) 2
    _ ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖T i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖c.ofLp i‖) (fun i ↦ ‖T i‖)
    _ ≤ 1 * ∑ i : ι, ‖T i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∑ i : ι, ‖T i‖ ^ 2 := one_mul _

/-- Binary coordinate lower bound: `max ‖A‖ ‖B‖ ≤ euclideanOpNormPair A B`. -/
theorem max_opNorm_le_euclideanOpNormPair (A B : E →L[𝕜] F) :
    max ‖A‖ ‖B‖ ≤ euclideanOpNormPair A B :=
  max_le (by simpa [euclideanOpNormPair_def] using opNorm_le_euclideanOpNorm ![A, B] 0)
    (by simpa [euclideanOpNormPair_def] using opNorm_le_euclideanOpNorm ![A, B] 1)

/-- Binary `ℓ²` upper bound: `euclideanOpNormPair A B ≤ √(‖A‖ ^ 2 + ‖B‖ ^ 2)`. -/
theorem euclideanOpNormPair_le_sqrt_add_sq (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B ≤ √(‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  simpa [euclideanOpNormPair_def, Fin.sum_univ_two] using euclideanOpNorm_le_sqrt_sum_sq ![A, B]

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `euclideanOpNorm`. -/
theorem euclideanOpNorm_comp_equiv {κ : Type*} [Fintype κ] (T : ι → E →L[𝕜] F) (e : κ ≃ ι) :
    euclideanOpNorm (T ∘ e) = euclideanOpNorm T := by
  simp only [euclideanOpNorm_def]
  congr 1; ext r; constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ d.ofLp (e.symm i)), ?_, ?_⟩
    · rw [mem_closedBall_euclideanSpace_one_iff] at hd ⊢
      simpa using (e.symm.sum_comp fun k ↦ ‖d.ofLp k‖ ^ 2).trans_le hd
    · dsimp only; congr 1; simpa using (e.sum_comp fun i ↦ d.ofLp (e.symm i) • T i).symm
  · rintro ⟨c, hc, rfl⟩
    refine ⟨WithLp.toLp 2 (fun k ↦ c.ofLp (e k)), ?_, ?_⟩
    · rw [mem_closedBall_euclideanSpace_one_iff] at hc ⊢
      simpa using (e.sum_comp fun i ↦ ‖c.ofLp i‖ ^ 2).trans_le hc
    · dsimp only; congr 1; exact e.sum_comp fun i ↦ c.ofLp i • T i

/-- Composition with surjective linear isometries preserves `euclideanOpNorm`. -/
theorem euclideanOpNorm_comp_linearIsometryEquiv {E' F' : Type*}
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (U : E' ≃ₗᵢ[𝕜] E) (V : F ≃ₗᵢ[𝕜] F') (T : ι → E →L[𝕜] F) :
    euclideanOpNorm (fun i ↦ (V : F →L[𝕜] F') ∘L T i ∘L (U : E' →L[𝕜] E)) =
      euclideanOpNorm T := by
  have hnorm : ∀ c : EuclideanSpace 𝕜 ι,
      ‖∑ i : ι, c.ofLp i • ((V : F →L[𝕜] F') ∘L T i ∘L (U : E' →L[𝕜] E))‖ =
        ‖∑ i : ι, c.ofLp i • T i‖ := fun c ↦ by
    set S : E →L[𝕜] F := ∑ i : ι, c.ofLp i • T i
    set W : E' →L[𝕜] F' := ∑ i : ι, c.ofLp i • ((V : F →L[𝕜] F') ∘L T i ∘L (U : E' →L[𝕜] E))
    have hW_apply : ∀ x' : E', W x' = V (S (U x')) := fun x' ↦ by
      simp [W, S, sum_apply, map_sum, map_smul]
    have hS_apply : ∀ x : E, V.symm (W (U.symm x)) = S x := fun x ↦ by
      rw [hW_apply, U.apply_symm_apply, V.symm_apply_apply]
    refine le_antisymm (opNorm_le_bound W (norm_nonneg S) fun x' ↦ ?_)
      (opNorm_le_bound S (norm_nonneg W) fun x ↦ ?_)
    · rw [hW_apply, V.norm_map, ← U.norm_map x']; exact S.le_opNorm (U x')
    · rw [← hS_apply, V.symm.norm_map, ← U.symm.norm_map x]; exact W.le_opNorm (U.symm x)
  simp only [euclideanOpNorm_def]
  congr 1; ext r; simp only [Set.mem_image]
  exact ⟨fun ⟨c, hc, hr⟩ ↦ ⟨c, hc, (hnorm c).symm.trans hr⟩,
    fun ⟨c, hc, hr⟩ ↦ ⟨c, hc, (hnorm c).trans hr⟩⟩

/-- Empty-index-set reduction: when `IsEmpty ι`, `euclideanOpNorm T = 0`. -/
@[simp] theorem euclideanOpNorm_of_isEmpty [IsEmpty ι] (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T = 0 :=
  le_antisymm ((euclideanOpNorm_le_iff_of_closedBall le_rfl).mpr fun _ _ ↦ by simp)
    (euclideanOpNorm_nonneg T)

/-- Singleton-index-set reduction: when `Unique ι`, `euclideanOpNorm T = ‖T default‖`. -/
theorem euclideanOpNorm_of_unique [Unique ι] (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T = ‖T default‖ := by
  refine le_antisymm ?_ (opNorm_le_euclideanOpNorm T default)
  rw [euclideanOpNorm_le_iff_of_closedBall (norm_nonneg _)]; intro c hc
  rw [Fintype.sum_unique] at hc ⊢; rw [norm_smul]
  have hnorm : ‖c.ofLp default‖ ≤ 1 := by
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg (c.ofLp default)]
  exact mul_le_of_le_one_left (norm_nonneg _) hnorm

/-- Symmetry: `euclideanOpNormPair A B = euclideanOpNormPair B A`. -/
theorem euclideanOpNormPair_comm (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B = euclideanOpNormPair B A := by
  simp only [euclideanOpNormPair_eq_sSup_ball]
  congr 1; ext r; constructor <;>
    · rintro ⟨c₁, c₂, hc, rfl⟩
      exact ⟨c₂, c₁, by rwa [add_comm], by rw [add_comm]⟩

/-- Right-zero reduction for the binary Euclidean operator norm. -/
@[simp] theorem euclideanOpNormPair_zero_right (A : E →L[𝕜] F) :
    euclideanOpNormPair A 0 = ‖A‖ := by
  refine le_antisymm ?_
    (by simpa using (max_opNorm_le_euclideanOpNormPair A 0).trans' (le_max_left _ _))
  rw [euclideanOpNormPair_eq_sSup_ball]
  refine Real.sSup_le ?_ (norm_nonneg A)
  rintro _ ⟨c₁, c₂, hc, rfl⟩
  rw [smul_zero, add_zero, norm_smul]
  have hc₁ : ‖c₁‖ ≤ 1 := by
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg c₁, sq_nonneg ‖c₂‖]
  exact mul_le_of_le_one_left (norm_nonneg A) hc₁

/-- Left-zero reduction for the binary Euclidean operator norm. -/
@[simp] theorem euclideanOpNormPair_zero_left (B : E →L[𝕜] F) :
    euclideanOpNormPair 0 B = ‖B‖ := by
  rw [euclideanOpNormPair_comm, euclideanOpNormPair_zero_right]

end SeminormOpNorm

section NormedZero

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Definiteness of `euclideanOpNorm`: `euclideanOpNorm T = 0` iff `T i = 0` for every `i`. -/
theorem euclideanOpNorm_eq_zero_iff {T : ι → E →L[𝕜] F} :
    euclideanOpNorm T = 0 ↔ ∀ i : ι, T i = 0 := by
  refine ⟨fun h i ↦ ContinuousLinearMap.ext fun x ↦ norm_le_zero_iff.mp ?_, fun h ↦ ?_⟩
  · calc ‖T i x‖
        ≤ ‖T i‖ * ‖x‖ := (T i).le_opNorm x
      _ ≤ euclideanOpNorm T * ‖x‖ :=
          mul_le_mul_of_nonneg_right (opNorm_le_euclideanOpNorm T i) (norm_nonneg x)
      _ = 0 := by rw [h, zero_mul]
  · have hT : T = 0 := funext h; rw [hT, euclideanOpNorm_zero]

/-- Definiteness of `euclideanOpNormPair`: `euclideanOpNormPair A B = 0` iff `A = 0 ∧ B = 0`. -/
@[simp] theorem euclideanOpNormPair_eq_zero_iff {A B : E →L[𝕜] F} :
    euclideanOpNormPair A B = 0 ↔ A = 0 ∧ B = 0 := by
  rw [euclideanOpNormPair_def, euclideanOpNorm_eq_zero_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hA, hB⟩ i ↦ by fin_cases i <;> assumption⟩

end NormedZero

section ComplexRadiusZero

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Over `ℂ`, `euclideanOpRadius T = 0` iff `T i = 0` for every `i`. -/
theorem euclideanOpRadius_eq_zero_iff {T : ι → E →L[ℂ] E} :
    euclideanOpRadius T = 0 ↔ ∀ i : ι, T i = 0 := by
  refine ⟨fun h i ↦ (numericalRadius_eq_zero_iff (T i)).mp ?_, fun h ↦ ?_⟩
  · exact le_antisymm ((numericalRadius_le_euclideanOpRadius T i).trans_eq h)
      (T i).numericalRadius_nonneg
  · have hT : T = 0 := funext h; rw [hT, euclideanOpRadius_zero]

/-- Over `ℂ`, `euclideanOpRadiusPair A B = 0` iff `A = 0 ∧ B = 0`. -/
@[simp] theorem euclideanOpRadiusPair_eq_zero_iff {A B : E →L[ℂ] E} :
    euclideanOpRadiusPair A B = 0 ↔ A = 0 ∧ B = 0 := by
  rw [euclideanOpRadiusPair_def, euclideanOpRadius_eq_zero_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hA, hB⟩ i ↦ by fin_cases i <;> assumption⟩

end ComplexRadiusZero

section CompleteUnitaryAndAdjoint

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Unitary conjugation `T i ↦ W† ∘L T i ∘L W` preserves `euclideanOpRadius`. -/
theorem euclideanOpRadius_unitary_conj (W : E →L[𝕜] E) (hW : W ∈ unitary (E →L[𝕜] E))
    (T : ι → E →L[𝕜] E) :
    euclideanOpRadius (fun i ↦ W† ∘L T i ∘L W) = euclideanOpRadius T := by
  let U : E ≃ₗᵢ[𝕜] E := Unitary.linearIsometryEquiv ⟨W, hW⟩
  have hU : (U : E →L[𝕜] E) = W := rfl
  have hUsymm : (U.symm : E →L[𝕜] E) = W† := by rw [← U.adjoint_eq_symm, hU]
  simpa only [hU, hUsymm] using euclideanOpRadius_conj_linearIsometryEquiv U T

/-- Unitary conjugation `T i ↦ W† ∘L T i ∘L W` preserves `euclideanOpNorm`. -/
theorem euclideanOpNorm_unitary_conj (W : E →L[𝕜] E) (hW : W ∈ unitary (E →L[𝕜] E))
    (T : ι → E →L[𝕜] E) :
    euclideanOpNorm (fun i ↦ W† ∘L T i ∘L W) = euclideanOpNorm T := by
  let U : E ≃ₗᵢ[𝕜] E := Unitary.linearIsometryEquiv ⟨W, hW⟩
  have hU : (U : E →L[𝕜] E) = W := rfl
  have hUsymm : (U.symm : E →L[𝕜] E) = W† := by rw [← U.adjoint_eq_symm, hU]
  simpa only [hU, hUsymm] using euclideanOpNorm_comp_linearIsometryEquiv U U.symm T

/-- On a complete Hilbert space, taking adjoints componentwise preserves `euclideanOpRadius`. -/
@[simp] theorem euclideanOpRadius_adjoint (T : ι → E →L[𝕜] E) :
    euclideanOpRadius (fun i ↦ (T i)†) = euclideanOpRadius T := by
  simp only [euclideanOpRadius_def]; congr 2; ext x; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_inner_right, ← inner_conj_symm, ← RCLike.star_def, norm_star]

/-- On complete Hilbert spaces, taking adjoints componentwise preserves `euclideanOpNorm`. -/
@[simp] theorem euclideanOpNorm_adjoint (T : ι → E →L[𝕜] F) :
    euclideanOpNorm (fun i ↦ (T i)†) = euclideanOpNorm T := by
  simp only [euclideanOpNorm_def]; congr 1; ext r
  have hconj : ∀ c : EuclideanSpace 𝕜 ι,
      ‖∑ i : ι, c.ofLp i • (T i)†‖ = ‖∑ i : ι, star (c.ofLp i) • T i‖ := fun c ↦ by
    have hadj : (∑ i : ι, star (c.ofLp i) • T i)† = ∑ i : ι, c.ofLp i • (T i)† := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [adjoint.map_smulₛₗ, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [← hadj, LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ star (c.ofLp i)), ?_, (hconj c).symm⟩
    rw [mem_closedBall_euclideanSpace_one_iff] at hc ⊢; simpa using hc
  · rintro ⟨c, hc, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ star (c.ofLp i)), ?_, ?_⟩
    · rw [mem_closedBall_euclideanSpace_one_iff] at hc ⊢; simpa using hc
    · dsimp only; simpa [star_star] using hconj (WithLp.toLp 2 (fun i ↦ star (c.ofLp i)))

/-- On a complete Hilbert space, taking adjoints preserves `euclideanOpRadiusPair`. -/
@[simp] theorem euclideanOpRadiusPair_adjoint (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair (A†) (B†) = euclideanOpRadiusPair A B := by
  have h : (fun i : Fin 2 ↦ (![A, B] i)†) = ![A†, B†] := by ext i; fin_cases i <;> rfl
  rw [euclideanOpRadiusPair_def, euclideanOpRadiusPair_def, ← h]
  exact euclideanOpRadius_adjoint ![A, B]

/-- On complete Hilbert spaces, taking adjoints preserves `euclideanOpNormPair`. -/
@[simp] theorem euclideanOpNormPair_adjoint (A B : E →L[𝕜] F) :
    euclideanOpNormPair (A†) (B†) = euclideanOpNormPair A B := by
  have h : (fun i : Fin 2 ↦ (![A, B] i)†) = ![A†, B†] := by ext i; fin_cases i <;> rfl
  rw [euclideanOpNormPair_def, euclideanOpNormPair_def, ← h]
  exact euclideanOpNorm_adjoint ![A, B]

end CompleteUnitaryAndAdjoint

/-! ### Popescu `C*`-Bounds and Complex Adjoint and Cartesian Identities -/

section PopescuBounds

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Popescu `C*`-upper bound**: `euclideanOpNorm T ^ 2 ≤ ‖∑ i, (T i).modulus ^ 2‖`. -/
theorem euclideanOpNorm_sq_le_norm_sum_modulus_sq (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T ^ 2 ≤ ‖∑ i : ι, (T i).modulus ^ 2‖ := by
  set M : E →L[𝕜] E := ∑ i : ι, (T i).modulus ^ 2
  have hM_eq : M = ∑ i : ι, (T i)† ∘L T i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sq, mul_def, (T i).modulus_comp_modulus]
  have hle_sqrt : euclideanOpNorm T ≤ √‖M‖ := by
    rw [euclideanOpNorm_le_iff_of_closedBall (Real.sqrt_nonneg _)]; intro c hc
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt (norm_nonneg M)]
    have hnorm_sum : ‖(∑ i : ι, c.ofLp i • T i) x‖ ^ 2 ≤
        (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖T i x‖ ^ 2 := by
      rw [sum_apply]
      calc ‖∑ i : ι, c.ofLp i • T i x‖ ^ 2
          ≤ (∑ i : ι, ‖c.ofLp i‖ * ‖T i x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul _ _).le)) 2
        _ ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖T i x‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hquad : ∑ i : ι, ‖T i x‖ ^ 2 = RCLike.re ⟪x, M x⟫_𝕜 := by
      rw [hM_eq, sum_apply, inner_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (T i).apply_norm_sq_eq_inner_adjoint_right x
    have hM_bound : RCLike.re ⟪x, M x⟫_𝕜 ≤ ‖M‖ * ‖x‖ ^ 2 :=
      calc RCLike.re ⟪x, M x⟫_𝕜
          ≤ ‖⟪x, M x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖M x‖ := norm_inner_le_norm x (M x)
        _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg x)
        _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    calc ‖(∑ i : ι, c.ofLp i • T i) x‖ ^ 2
        ≤ (∑ i : ι, ‖c.ofLp i‖ ^ 2) * ∑ i : ι, ‖T i x‖ ^ 2 := hnorm_sum
      _ ≤ 1 * RCLike.re ⟪x, M x⟫_𝕜 := by
          rw [hquad]
          exact mul_le_mul_of_nonneg_right hc (hquad ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = RCLike.re ⟪x, M x⟫_𝕜 := one_mul _
      _ ≤ ‖M‖ * ‖x‖ ^ 2 := hM_bound
  have hsq := pow_le_pow_left₀ (euclideanOpNorm_nonneg T) hle_sqrt 2
  rwa [Real.sq_sqrt (norm_nonneg M)] at hsq

/-- Adjoint **Popescu `C*`-upper bound** for the Euclidean operator norm. -/
theorem euclideanOpNorm_sq_le_norm_sum_modulus_adjoint_sq (T : ι → E →L[𝕜] F) :
    euclideanOpNorm T ^ 2 ≤ ‖∑ i : ι, ((T i)†).modulus ^ 2‖ := by
  rw [← euclideanOpNorm_adjoint T]
  exact euclideanOpNorm_sq_le_norm_sum_modulus_sq (fun i ↦ (T i)†)

/-- **Popescu `C*`-upper bound** for the Euclidean operator radius. -/
theorem euclideanOpRadius_sq_le_min_norm_sum_modulus_sq (T : ι → E →L[𝕜] E) :
    euclideanOpRadius T ^ 2 ≤
      min ‖∑ i : ι, (T i).modulus ^ 2‖ ‖∑ i : ι, ((T i)†).modulus ^ 2‖ := by
  have hrad : euclideanOpRadius T ^ 2 ≤ euclideanOpNorm T ^ 2 :=
    pow_le_pow_left₀ (euclideanOpRadius_nonneg T) (euclideanOpRadius_le_euclideanOpNorm T) 2
  exact le_min (hrad.trans (euclideanOpNorm_sq_le_norm_sum_modulus_sq T))
    (hrad.trans (euclideanOpNorm_sq_le_norm_sum_modulus_adjoint_sq T))

/-- Binary **Popescu `C*`-upper bound** for `euclideanOpNormPair`. -/
theorem euclideanOpNormPair_sq_le_norm_modulus_sq_add (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B ^ 2 ≤ ‖A.modulus ^ 2 + B.modulus ^ 2‖ := by
  simpa [euclideanOpNormPair_def, Fin.sum_univ_two] using
    euclideanOpNorm_sq_le_norm_sum_modulus_sq ![A, B]

/-- Binary adjoint **Popescu `C*`-upper bound** for `euclideanOpNormPair`. -/
theorem euclideanOpNormPair_sq_le_norm_modulus_adjoint_sq_add (A B : E →L[𝕜] F) :
    euclideanOpNormPair A B ^ 2 ≤ ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖ := by
  simpa [euclideanOpNormPair_def, Fin.sum_univ_two] using
    euclideanOpNorm_sq_le_norm_sum_modulus_adjoint_sq ![A, B]

/-- Binary **Popescu `C*`-upper bound** for `euclideanOpRadiusPair`. -/
theorem euclideanOpRadiusPair_sq_le_norm_modulus_sq_add (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B ^ 2 ≤ ‖A.modulus ^ 2 + B.modulus ^ 2‖ :=
  (pow_le_pow_left₀ (euclideanOpRadiusPair_nonneg A B)
    (euclideanOpRadiusPair_le_euclideanOpNormPair A B) 2).trans
    (euclideanOpNormPair_sq_le_norm_modulus_sq_add A B)

/-- Binary adjoint **Popescu `C*`-upper bound** for `euclideanOpRadiusPair`. -/
theorem euclideanOpRadiusPair_sq_le_norm_modulus_adjoint_sq_add (A B : E →L[𝕜] E) :
    euclideanOpRadiusPair A B ^ 2 ≤ ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖ :=
  (pow_le_pow_left₀ (euclideanOpRadiusPair_nonneg A B)
    (euclideanOpRadiusPair_le_euclideanOpNormPair A B) 2).trans
    (euclideanOpNormPair_sq_le_norm_modulus_adjoint_sq_add A B)

end PopescuBounds

section ComplexCartesianIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Adjoint-pair Euclidean operator radius identity** over `ℂ`:
`euclideanOpRadiusPair T (T†) = √2 * T.numericalRadius`. -/
theorem euclideanOpRadiusPair_self_adjoint (T : E →L[ℂ] E) :
    euclideanOpRadiusPair T (T†) = √2 * T.numericalRadius := by
  have hpt : ∀ x : E,
      √(‖⟪x, T x⟫_ℂ‖ ^ 2 + ‖⟪x, (T†) x⟫_ℂ‖ ^ 2) = √2 * ‖⟪x, T x⟫_ℂ‖ := fun x ↦ by
    rw [adjoint_inner_right, ← inner_conj_symm, ← RCLike.star_def, norm_star, ← two_mul,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [euclideanOpRadiusPair_le_iff (mul_nonneg (Real.sqrt_nonneg 2) T.numericalRadius_nonneg)]
    intro x hx
    rw [hpt]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x) (Real.sqrt_nonneg 2)
  · rw [mul_comm, ← le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two),
      numericalRadius_le_iff
        (div_nonneg (euclideanOpRadiusPair_nonneg T (T†)) (Real.sqrt_nonneg 2))]
    intro x hx
    rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm, ← hpt x]
    exact (euclideanOpRadiusPair_le_iff (euclideanOpRadiusPair_nonneg T (T†))).mp le_rfl x hx

/-- **Cartesian Euclidean operator radius identity** over `ℂ`:
`euclideanOpRadiusPair (ℜ T : E →L[ℂ] E) (ℑ T : E →L[ℂ] E) = T.numericalRadius`. -/
theorem euclideanOpRadiusPair_realPart_imaginaryPart (T : E →L[ℂ] E) :
    euclideanOpRadiusPair (ℜ T : E →L[ℂ] E) (ℑ T : E →L[ℂ] E) = T.numericalRadius := by
  have him_zero : ∀ {S : E →L[ℂ] E}, IsSelfAdjoint S → ∀ x : E, (⟪x, S x⟫_ℂ).im = 0 :=
    fun {S} hS x ↦ Complex.conj_eq_iff_im.mp <|
      (inner_conj_symm (S x) x).trans (hS.isSymmetric.apply_clm x x)
  have hpt : ∀ x : E,
      √(‖⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ‖ ^ 2 + ‖⟪x, (ℑ T : E →L[ℂ] E) x⟫_ℂ‖ ^ 2) =
        ‖⟪x, T x⟫_ℂ‖ := fun x ↦ by
    have hT : T = (ℜ T : E →L[ℂ] E) + Complex.I • (ℑ T : E →L[ℂ] E) :=
      (realPart_add_I_smul_imaginaryPart T).symm
    have hre_im : (⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ).im = 0 := him_zero (ℜ T).property x
    have him_im : (⟪x, (ℑ T : E →L[ℂ] E) x⟫_ℂ).im = 0 := him_zero (ℑ T).property x
    have hinner : ⟪x, T x⟫_ℂ =
        ⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ + Complex.I * ⟪x, (ℑ T : E →L[ℂ] E) x⟫_ℂ := by
      conv_lhs => rw [hT]
      rw [add_apply, smul_apply, inner_add_right, inner_smul_right]
    have hre_part : (⟪x, T x⟫_ℂ).re = (⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ).re := by
      rw [hinner]; simp [him_im]
    have him_part : (⟪x, T x⟫_ℂ).im = (⟪x, (ℑ T : E →L[ℂ] E) x⟫_ℂ).re := by
      rw [hinner]; simp [hre_im]
    have hnorm_re : ‖⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ‖ ^ 2 = (⟪x, T x⟫_ℂ).re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre_im, hre_part]; ring
    have hnorm_im : ‖⟪x, (ℑ T : E →L[ℂ] E) x⟫_ℂ‖ ^ 2 = (⟪x, T x⟫_ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, him_im, him_part]; ring
    rw [hnorm_re, hnorm_im, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm,
      Real.sqrt_sq (norm_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [euclideanOpRadiusPair_le_iff T.numericalRadius_nonneg]
    intro x hx
    rw [hpt]
    simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x
  · rw [numericalRadius_le_iff (euclideanOpRadiusPair_nonneg _ _)]
    intro x hx
    rw [← hpt x]
    exact (euclideanOpRadiusPair_le_iff (euclideanOpRadiusPair_nonneg _ _)).mp le_rfl x hx

end ComplexCartesianIdentities

end ContinuousLinearMap
