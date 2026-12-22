module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.EnergyCompletion
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Semi-Hilbertian Operator Theory

Given a bounded positive operator `A : H →L[𝕜] H` (`0 ≤ A`) on a Hilbert space `H` over `𝕜`
(`[RCLike 𝕜]`), `A.deformedInner x y = ⟪x, A y⟫_𝕜` and `A.deformedNorm x = √(RCLike.re ⟪x, A x⟫_𝕜)`
equip `H` with a semi-Hilbertian structure. Following Arias--Corach--Gonzalez (2008),
Baklouti--Fakhfakh--Saddi (2012), Moslehian--Xu--Zamani (2020), and Feki (2020), we develop
`A^{1/2}`-bounded (`IsSemiBounded`) and `A`-adjointable (`HasSemiAdjoint`) subalgebras, the reduced
Douglas `A`-adjoint (`semiAdjoint`) with double-adjoint compression onto `overline{ran A}`,
`A`-self-adjoint (`IsSemiSelfAdjoint`) and `A`-positive (`IsSemiPositive`) operators, the canonical
induced operator (`semiInduced`) on `EnergySpace A`, the `A`-numerical range and radius
(`semiNumericalRange`, `semiNumericalRadius`), and `2 × 2` witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `ContinuousLinearMap.IsSemiBounded`, `ContinuousLinearMap.semiBoundedSubalgebra`,
  `ContinuousLinearMap.HasSemiAdjoint`, `ContinuousLinearMap.semiAdjointSubalgebra`
* `ContinuousLinearMap.semiAdjoint`, `ContinuousLinearMap.hasSemiAdjoint_semiAdjoint`,
  `ContinuousLinearMap.semiAdjoint_semiAdjoint`, `ContinuousLinearMap.IsSemiSelfAdjoint`,
  `ContinuousLinearMap.IsSemiPositive`
* `ContinuousLinearMap.semiInduced`, `ContinuousLinearMap.norm_semiInduced`,
  `ContinuousLinearMap.adjoint_semiInduced`, `ContinuousLinearMap.isSelfAdjoint_semiInduced_iff`,
  `ContinuousLinearMap.nonneg_semiInduced_iff`,
  `ContinuousLinearMap.deformedOpSeminorm_semiAdjoint_comp_self`,
  `ContinuousLinearMap.deformedOpSeminorm_eq_sSup_unit`,
  `ContinuousLinearMap.deformedOpSeminorm_eq_sSup_inner`
* `ContinuousLinearMap.semiNumericalRange`, `ContinuousLinearMap.semiNumericalRadius`,
  `ContinuousLinearMap.semiNumericalRadius_eq_numericalRadius_semiInduced`,
  `ContinuousLinearMap.semiNumericalRadius_le_deformedOpSeminorm`,
  `ContinuousLinearMap.half_deformedOpSeminorm_le_semiNumericalRadius`,
  `ContinuousLinearMap.IsSemiSelfAdjoint.semiNumericalRadius_eq_deformedOpSeminorm`,
  `ContinuousLinearMap.semiNumericalRadius_semiAdjoint`
* `ContinuousLinearMap.exists_hasSemiAdjoint_not_isSelfAdjoint_finTwo`,
  `ContinuousLinearMap.exists_not_isSemiBounded_finTwo`

## References

* M. H. M. Rashid, *Certain Upper Bounds on the $A$-Numerical Radius of Operators in
  Semi-Hilbertian Spaces and Their Applications*, arXiv:2507.05398 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section
open scoped ComplexConjugate InnerProduct InnerProductSpace Pointwise
namespace ContinuousLinearMap

/-! ### `A^{1/2}`-Bounded Operators and `A`-Positivity -/
section SemiBounded
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem norm_inv_ofReal_pos {r : ℝ} (hr : 0 < r) : ‖((r : 𝕜)⁻¹)‖ = r⁻¹ := by
  rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hr]

private noncomputable def semiNormalize (A : H →L[𝕜] H) (x : H) : H :=
  ((A.deformedNorm x : 𝕜)⁻¹) • x

private theorem deformedNorm_semiNormalize {A : H →L[𝕜] H} {x : H} (hr : 0 < A.deformedNorm x) :
    A.deformedNorm (semiNormalize A x) = 1 := by
  rw [semiNormalize, deformedNorm_smul, norm_inv_ofReal_pos hr, inv_mul_cancel₀ hr.ne']

/-- Norm Cauchy--Schwarz inequality `‖⟪x, A y⟫_𝕜‖ ≤ A.deformedNorm x * A.deformedNorm y`. -/
theorem norm_deformedInner_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y : H) :
    ‖⟪x, A y⟫_𝕜‖ ≤ A.deformedNorm x * A.deformedNorm y := by
  have hsq := sq_norm_deformedInner_le hA x y
  rw [← sq_deformedNorm hA x, ← sq_deformedNorm hA y, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (deformedNorm_nonneg A x) (deformedNorm_nonneg A y))

/-- Triangle inequality for `A.deformedNorm` when `0 ≤ A`. -/
theorem deformedNorm_add_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y : H) :
    A.deformedNorm (x + y) ≤ A.deformedNorm x + A.deformedNorm y := by
  have hsymm : ⟪y, A x⟫_𝕜 = conj ⟪x, A y⟫_𝕜 := by
    rw [inner_conj_symm, (nonneg_iff_isPositive.mp hA).inner_left_eq_inner_right]
  have hre : RCLike.re ⟪x, A y⟫_𝕜 + RCLike.re ⟪y, A x⟫_𝕜 ≤
      2 * (A.deformedNorm x * A.deformedNorm y) := by
    rw [hsymm, RCLike.conj_re]
    linarith [(RCLike.re_le_norm ⟪x, A y⟫_𝕜).trans (norm_deformedInner_le hA x y)]
  have hsq : A.deformedNorm (x + y) ^ 2 ≤ (A.deformedNorm x + A.deformedNorm y) ^ 2 := by
    rw [sq_deformedNorm hA (x + y)]
    simp only [map_add, inner_add_left, inner_add_right, ← sq_deformedNorm hA]; linarith
  exact le_of_sq_le_sq hsq (add_nonneg (deformedNorm_nonneg A x) (deformedNorm_nonneg A y))

@[simp, grind =] theorem deformedNorm_neg (A : H →L[𝕜] H) (x : H) :
    A.deformedNorm (-x) = A.deformedNorm x := by
  rw [← neg_one_smul 𝕜 x, deformedNorm_smul, norm_neg, norm_one, one_mul]

/-- For `0 ≤ A`, `A.deformedNorm x = 0` if and only if `A x = 0`. -/
theorem deformedNorm_eq_zero_iff {A : H →L[𝕜] H} (hA : 0 ≤ A) (x : H) :
    A.deformedNorm x = 0 ↔ A x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [deformedNorm_def, hx]⟩
  have hre : RCLike.re ⟪x, A x⟫_𝕜 = 0 := by rw [← sq_deformedNorm hA x, hx, sq, zero_mul]
  have hcs := sq_norm_deformedInner_le hA (A x) x; rw [hre, mul_zero] at hcs
  exact inner_self_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ⟪A x, A x⟫_𝕜]))

/-- An operator `T : H →L[𝕜] H` is **`A^{1/2}`-bounded** (`A.IsSemiBounded T`) if there exists
`c ≥ 0` such that `A.deformedNorm (T x) ≤ c * A.deformedNorm x` for all `x : H`. -/
def IsSemiBounded (A T : H →L[𝕜] H) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : H, A.deformedNorm (T x) ≤ c * A.deformedNorm x

theorem isSemiBounded_def (A T : H →L[𝕜] H) :
    A.IsSemiBounded T ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ x : H, A.deformedNorm (T x) ≤ c * A.deformedNorm x :=
  Iff.rfl

/-- The zero operator is `A^{1/2}`-bounded for every `A`. -/
theorem IsSemiBounded.zero (A : H →L[𝕜] H) : A.IsSemiBounded 0 := ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- The unit endomorphism `1` is `A^{1/2}`-bounded for every `A`. -/
theorem IsSemiBounded.one (A : H →L[𝕜] H) : A.IsSemiBounded 1 := ⟨1, zero_le_one, fun _ ↦ by simp⟩

/-- The identity operator is `A^{1/2}`-bounded for every `A`. -/
theorem IsSemiBounded.id (A : H →L[𝕜] H) : A.IsSemiBounded (ContinuousLinearMap.id 𝕜 H) :=
  IsSemiBounded.one A

/-- Scalar multiples of an `A^{1/2}`-bounded operator remain `A^{1/2}`-bounded. -/
theorem IsSemiBounded.smul {A T : H →L[𝕜] H} (c : 𝕜) (hT : A.IsSemiBounded T) :
    A.IsSemiBounded (c • T) := by
  rcases hT with ⟨M, hM, hTM⟩; refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, fun x ↦ ?_⟩
  rw [smul_apply, deformedNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hTM x) (norm_nonneg c)

/-- The negation of an `A^{1/2}`-bounded operator is `A^{1/2}`-bounded. -/
theorem IsSemiBounded.neg {A T : H →L[𝕜] H} (hT : A.IsSemiBounded T) : A.IsSemiBounded (-T) :=
  neg_one_smul 𝕜 T ▸ hT.smul (-1)

/-- Sums of `A^{1/2}`-bounded operators are `A^{1/2}`-bounded when `0 ≤ A`. -/
theorem IsSemiBounded.add {A T S : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.IsSemiBounded T)
    (hS : A.IsSemiBounded S) : A.IsSemiBounded (T + S) := by
  rcases hT with ⟨c₁, hc₁, hTc⟩; rcases hS with ⟨c₂, hc₂, hSc⟩
  exact ⟨c₁ + c₂, add_nonneg hc₁ hc₂, fun x ↦ (deformedNorm_add_le hA (T x) (S x)).trans
    ((add_le_add (hTc x) (hSc x)).trans_eq (add_mul c₁ c₂ _).symm)⟩

/-- Differences of `A^{1/2}`-bounded operators are `A^{1/2}`-bounded when `0 ≤ A`. -/
theorem IsSemiBounded.sub {A T S : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.IsSemiBounded T)
    (hS : A.IsSemiBounded S) : A.IsSemiBounded (T - S) := sub_eq_add_neg T S ▸ hT.add hA hS.neg

/-- Compositions of `A^{1/2}`-bounded operators are `A^{1/2}`-bounded. -/
theorem IsSemiBounded.comp {A T S : H →L[𝕜] H} (hT : A.IsSemiBounded T)
    (hS : A.IsSemiBounded S) : A.IsSemiBounded (T ∘L S) := by
  rcases hT with ⟨c₁, hc₁, hTc⟩; rcases hS with ⟨c₂, hc₂, hSc⟩
  exact ⟨c₁ * c₂, mul_nonneg hc₁ hc₂, fun x ↦
    (hTc (S x)).trans ((mul_le_mul_of_nonneg_left (hSc x) hc₁).trans_eq (mul_assoc c₁ c₂ _).symm)⟩

/-- Natural powers of an `A^{1/2}`-bounded operator are `A^{1/2}`-bounded. -/
theorem IsSemiBounded.pow {A T : H →L[𝕜] H} (hT : A.IsSemiBounded T) (n : ℕ) :
    A.IsSemiBounded (T ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using IsSemiBounded.one A
  | succ n ih => simpa only [pow_succ, mul_def] using ih.comp hT

/-- For `0 ≤ A`, the subalgebra `B_{A^{1/2}}(H)` of `A^{1/2}`-bounded operators on `H`. -/
def semiBoundedSubalgebra (A : H →L[𝕜] H) (hA : 0 ≤ A) : Subalgebra 𝕜 (H →L[𝕜] H) where
  carrier := {T | A.IsSemiBounded T}
  mul_mem' hT hS := hT.comp hS
  one_mem' := IsSemiBounded.one A
  add_mem' hT hS := hT.add hA hS
  zero_mem' := IsSemiBounded.zero A
  algebraMap_mem' c :=
    Algebra.algebraMap_eq_smul_one (A := H →L[𝕜] H) c ▸ (IsSemiBounded.one A).smul c

@[simp, grind =] theorem mem_semiBoundedSubalgebra_iff {A : H →L[𝕜] H} (hA : 0 ≤ A)
    {T : H →L[𝕜] H} : T ∈ A.semiBoundedSubalgebra hA ↔ A.IsSemiBounded T := Iff.rfl

/-- Pointwise `A`-seminorm bound for an `A^{1/2}`-bounded operator `T`. -/
theorem deformedNorm_apply_le {A T : H →L[𝕜] H} (hT : A.IsSemiBounded T) (x : H) :
    A.deformedNorm (T x) ≤ A.deformedOpSeminorm T * A.deformedNorm x :=
  deformedNorm_map_le_deformedOpSeminorm hT x

/-- If `A.IsSemiBounded T` and `0 ≤ A`, then `T` preserves `ker A`: `A x = 0 → A (T x) = 0`. -/
theorem IsSemiBounded.map_eq_zero_of_map_eq_zero {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) {x : H} (hx : A x = 0) : A (T x) = 0 := by
  rw [← deformedNorm_eq_zero_iff hA] at hx ⊢
  exact le_antisymm (by simpa [hx] using deformedNorm_apply_le hT x) (deformedNorm_nonneg A (T x))

private theorem norm_deformedInner_unit_le {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.IsSemiBounded T)
    {x y : H} (hx : A.deformedNorm x = 1) (hy : A.deformedNorm y = 1) :
    ‖⟪x, A (T y)⟫_𝕜‖ ≤ A.deformedOpSeminorm T := by
  calc ‖⟪x, A (T y)⟫_𝕜‖
      ≤ A.deformedNorm x * A.deformedNorm (T y) := norm_deformedInner_le hA x (T y)
    _ ≤ 1 * (A.deformedOpSeminorm T * 1) := by
        rw [hx]; gcongr; simpa [hy] using deformedNorm_apply_le hT y
    _ = A.deformedOpSeminorm T := by ring

@[simp, grind =] theorem deformedOpSeminorm_zero (A : H →L[𝕜] H) : A.deformedOpSeminorm 0 = 0 :=
  le_antisymm (deformedOpSeminorm_le le_rfl fun _ ↦ by simp) (deformedOpSeminorm_nonneg A 0)

/-- Subadditivity of `A.deformedOpSeminorm` on `A^{1/2}`-bounded operators when `0 ≤ A`. -/
theorem deformedOpSeminorm_add_le {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) :
    A.deformedOpSeminorm (T + S) ≤ A.deformedOpSeminorm T + A.deformedOpSeminorm S :=
  deformedOpSeminorm_le
    (add_nonneg (deformedOpSeminorm_nonneg A T) (deformedOpSeminorm_nonneg A S)) fun x ↦
    (deformedNorm_add_le hA (T x) (S x)).trans
      ((add_le_add (deformedNorm_apply_le hT x) (deformedNorm_apply_le hS x)).trans_eq
        (add_mul _ _ _).symm)

/-- Absolute scalar homogeneity of `A.deformedOpSeminorm` on `A^{1/2}`-bounded operators. -/
theorem deformedOpSeminorm_smul {A T : H →L[𝕜] H} (c : 𝕜) (hT : A.IsSemiBounded T) :
    A.deformedOpSeminorm (c • T) = ‖c‖ * A.deformedOpSeminorm T := by
  have hle : ∀ (a : 𝕜) {S : H →L[𝕜] H}, A.IsSemiBounded S →
      A.deformedOpSeminorm (a • S) ≤ ‖a‖ * A.deformedOpSeminorm S := fun a {S} hS ↦
    deformedOpSeminorm_le (mul_nonneg (norm_nonneg a) (deformedOpSeminorm_nonneg A S)) fun x ↦ by
      rw [smul_apply, deformedNorm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (deformedNorm_apply_le hS x) (norm_nonneg a)
  refine le_antisymm (hle c hT) ?_; by_cases hc : c = 0
  · simp [hc]
  · have hinv := hle c⁻¹ (hT.smul c); rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Submultiplicativity of `A.deformedOpSeminorm` on `A^{1/2}`-bounded operators. -/
theorem deformedOpSeminorm_comp_le {A T S : H →L[𝕜] H} (hT : A.IsSemiBounded T)
    (hS : A.IsSemiBounded S) :
    A.deformedOpSeminorm (T ∘L S) ≤ A.deformedOpSeminorm T * A.deformedOpSeminorm S :=
  deformedOpSeminorm_le
    (mul_nonneg (deformedOpSeminorm_nonneg A T) (deformedOpSeminorm_nonneg A S)) fun x ↦
    (deformedNorm_apply_le hT (S x)).trans ((mul_le_mul_of_nonneg_left (deformedNorm_apply_le hS x)
      (deformedOpSeminorm_nonneg A T)).trans_eq (mul_assoc _ _ _).symm)

/-- **Unit-sphere variational characterization of `deformedOpSeminorm`**. -/
theorem deformedOpSeminorm_eq_sSup_unit {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) :
    A.deformedOpSeminorm T = sSup {A.deformedNorm (T x) | (x : H) (_ : A.deformedNorm x = 1)} := by
  set S := {A.deformedNorm (T x) | (x : H) (_ : A.deformedNorm x = 1)}
  have hS_nonneg : 0 ≤ sSup S :=
    Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact deformedNorm_nonneg A _)
  have hupper : ∀ r ∈ S, r ≤ A.deformedOpSeminorm T := by
    rintro _ ⟨x, hx, rfl⟩; simpa [hx] using deformedNorm_apply_le hT x
  refine le_antisymm (deformedOpSeminorm_le hS_nonneg fun x ↦ ?_)
    (Real.sSup_le hupper (deformedOpSeminorm_nonneg A T))
  by_cases hx : A.deformedNorm x = 0
  · have hTx := hT.map_eq_zero_of_map_eq_zero hA ((deformedNorm_eq_zero_iff hA x).mp hx)
    rw [(deformedNorm_eq_zero_iff hA (T x)).mpr hTx, hx, mul_zero]
  · have hr : 0 < A.deformedNorm x := lt_of_le_of_ne (deformedNorm_nonneg A x) (Ne.symm hx)
    have hle : A.deformedNorm (T (semiNormalize A x)) ≤ sSup S :=
      le_csSup ⟨A.deformedOpSeminorm T, hupper⟩ ⟨_, deformedNorm_semiNormalize hr, rfl⟩
    rw [semiNormalize, map_smul, deformedNorm_smul, norm_inv_ofReal_pos hr] at hle
    exact mul_comm (A.deformedNorm x) (sSup S) ▸ (inv_mul_le_iff₀ hr).mp hle

/-- **Sesquilinear variational characterization of `deformedOpSeminorm`**. -/
theorem deformedOpSeminorm_eq_sSup_inner {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) :
    A.deformedOpSeminorm T = sSup {‖⟪x, A (T y)⟫_𝕜‖ | (x : H) (y : H)
      (_ : A.deformedNorm x = 1) (_ : A.deformedNorm y = 1)} := by
  set S := {‖⟪x, A (T y)⟫_𝕜‖ | (x : H) (y : H)
    (_ : A.deformedNorm x = 1) (_ : A.deformedNorm y = 1)}
  have hS_nonneg : 0 ≤ sSup S :=
    Real.sSup_nonneg (by rintro _ ⟨x, y, -, -, rfl⟩; exact norm_nonneg _)
  have hupper : ∀ r ∈ S, r ≤ A.deformedOpSeminorm T := by
    rintro _ ⟨x, y, hx, hy, rfl⟩; exact norm_deformedInner_unit_le hA hT hx hy
  refine le_antisymm (deformedOpSeminorm_le hS_nonneg fun y ↦ ?_)
    (Real.sSup_le hupper (deformedOpSeminorm_nonneg A T))
  by_cases hTy : A.deformedNorm (T y) = 0
  · rw [hTy]; exact mul_nonneg hS_nonneg (deformedNorm_nonneg A y)
  · have hpos : 0 < A.deformedNorm (T y) := lt_of_le_of_ne (deformedNorm_nonneg A _) (Ne.symm hTy)
    have hy0 : A.deformedNorm y ≠ 0 := fun hy ↦ hTy <| (deformedNorm_eq_zero_iff hA _).mpr <|
      hT.map_eq_zero_of_map_eq_zero hA ((deformedNorm_eq_zero_iff hA y).mp hy)
    have hry : 0 < A.deformedNorm y := lt_of_le_of_ne (deformedNorm_nonneg A y) (Ne.symm hy0)
    have hle : ‖⟪semiNormalize A (T y), A (T (semiNormalize A y))⟫_𝕜‖ ≤ sSup S :=
      le_csSup ⟨A.deformedOpSeminorm T, hupper⟩
        ⟨_, _, deformedNorm_semiNormalize hpos, deformedNorm_semiNormalize hry, rfl⟩
    rw [semiNormalize, semiNormalize, map_smul, map_smul, inner_smul_left, inner_smul_right,
      norm_mul, norm_mul, RCLike.norm_conj, norm_inv_ofReal_pos hpos,
      norm_inv_ofReal_pos hry] at hle
    have hsq : A.deformedNorm (T y) ^ 2 ≤ ‖⟪T y, A (T y)⟫_𝕜‖ :=
      sq_deformedNorm hA (T y) ▸ RCLike.re_le_norm _
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg hpos.le hry.le)
    have hcancel : (A.deformedNorm (T y) * A.deformedNorm y) *
        ((A.deformedNorm (T y))⁻¹ * ((A.deformedNorm y)⁻¹ * ‖⟪T y, A (T y)⟫_𝕜‖)) =
        ‖⟪T y, A (T y)⟫_𝕜‖ := by field_simp [hpos.ne', hry.ne']
    rw [hcancel] at hmul; nlinarith

/-- An operator `T : H →L[𝕜] H` is **`A`-positive** (`A.IsSemiPositive T`) if `0 ≤ A ∘L T`. -/
def IsSemiPositive (A T : H →L[𝕜] H) : Prop := 0 ≤ A ∘L T

theorem isSemiPositive_def (A T : H →L[𝕜] H) : A.IsSemiPositive T ↔ 0 ≤ A ∘L T := Iff.rfl
end SemiBounded

/-! ### `A`-Adjointable Operators and Reduced Douglas `A`-Adjoint -/

section SemiAdjoint
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private theorem adjoint_smul_eq (c : 𝕜) (T : H →L[𝕜] H) : (c • T).adjoint = star c • T.adjoint := by
  rw [← star_eq_adjoint, ← star_eq_adjoint, star_smul]

/-- An operator `T : H →L[𝕜] H` on a complete Hilbert space `H` is **`A`-adjointable**
(`A.HasSemiAdjoint T`) if `ran(T† ∘L A) ≤ ran A`. -/
def HasSemiAdjoint (A T : H →L[𝕜] H) : Prop :=
  LinearMap.range ((T.adjoint ∘L A) : H →ₗ[𝕜] H) ≤ LinearMap.range (A : H →ₗ[𝕜] H)

theorem hasSemiAdjoint_def (A T : H →L[𝕜] H) :
    A.HasSemiAdjoint T ↔
      LinearMap.range ((T.adjoint ∘L A) : H →ₗ[𝕜] H) ≤ LinearMap.range (A : H →ₗ[𝕜] H) := Iff.rfl

/-- **Douglas's characterization of `A`-adjointability**: for `0 ≤ A`, `A.HasSemiAdjoint T` holds
if and only if `T` admits a bounded `A`-deformed adjoint `S` (`A.IsDeformedAdjoint T S`). -/
theorem hasSemiAdjoint_iff_exists_isDeformedAdjoint {A T : H →L[𝕜] H} (hA : 0 ≤ A) :
    A.HasSemiAdjoint T ↔ ∃ S : H →L[𝕜] H, A.IsDeformedAdjoint T S := by
  rw [hasSemiAdjoint_def, range_le_iff_exists_comp_eq]
  exact exists_congr fun S ↦ (isDeformedAdjoint_iff hA).symm

/-- Every `A`-adjointable operator is `A^{1/2}`-bounded when `0 ≤ A`, by Krein's inequality. -/
theorem HasSemiAdjoint.isSemiBounded {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    A.IsSemiBounded T := by
  obtain ⟨S, hTS⟩ := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mp hT
  exact ⟨Real.sqrt (‖T‖ * ‖S‖), Real.sqrt_nonneg _, deformedNorm_map_le hA hTS⟩

/-- The zero operator is `A`-adjointable for every `A`. -/
theorem HasSemiAdjoint.zero (A : H →L[𝕜] H) : A.HasSemiAdjoint 0 := by
  rintro _ ⟨x, rfl⟩; exact ⟨0, by simp⟩

/-- The unit endomorphism `1` is `A`-adjointable for every `A`. -/
theorem HasSemiAdjoint.one (A : H →L[𝕜] H) : A.HasSemiAdjoint 1 := by
  rintro _ ⟨x, rfl⟩; refine ⟨x, ?_⟩
  simp only [coe_coe, comp_apply, ← star_eq_adjoint, star_one]; rfl

/-- The identity operator is `A`-adjointable for every `A`. -/
theorem HasSemiAdjoint.id (A : H →L[𝕜] H) : A.HasSemiAdjoint (ContinuousLinearMap.id 𝕜 H) :=
  HasSemiAdjoint.one A

/-- Scalar multiples of an `A`-adjointable operator remain `A`-adjointable. -/
theorem HasSemiAdjoint.smul {A T : H →L[𝕜] H} (c : 𝕜) (hT : A.HasSemiAdjoint T) :
    A.HasSemiAdjoint (c • T) := by
  rintro _ ⟨x, rfl⟩; obtain ⟨y, hy⟩ := hT ⟨x, rfl⟩; refine ⟨star c • y, ?_⟩
  simp only [coe_coe, comp_apply, adjoint_smul_eq, smul_apply] at hy ⊢; rw [map_smul, hy]

/-- The negation of an `A`-adjointable operator is `A`-adjointable. -/
theorem HasSemiAdjoint.neg {A T : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) : A.HasSemiAdjoint (-T) :=
  neg_one_smul 𝕜 T ▸ hT.smul (-1)

/-- Sums of `A`-adjointable operators are `A`-adjointable. -/
theorem HasSemiAdjoint.add {A T S : H →L[𝕜] H} (hT : A.HasSemiAdjoint T)
    (hS : A.HasSemiAdjoint S) : A.HasSemiAdjoint (T + S) := by
  rintro _ ⟨x, rfl⟩; obtain ⟨y₁, hy₁⟩ := hT ⟨x, rfl⟩; obtain ⟨y₂, hy₂⟩ := hS ⟨x, rfl⟩
  refine ⟨y₁ + y₂, ?_⟩; simp only [coe_coe, comp_apply] at hy₁ hy₂ ⊢
  rw [map_add, hy₁, hy₂, map_add, add_apply]

/-- Differences of `A`-adjointable operators are `A`-adjointable. -/
theorem HasSemiAdjoint.sub {A T S : H →L[𝕜] H} (hT : A.HasSemiAdjoint T)
    (hS : A.HasSemiAdjoint S) : A.HasSemiAdjoint (T - S) := sub_eq_add_neg T S ▸ hT.add hS.neg

/-- Compositions of `A`-adjointable operators are `A`-adjointable. -/
theorem HasSemiAdjoint.comp {A T S : H →L[𝕜] H} (hT : A.HasSemiAdjoint T)
    (hS : A.HasSemiAdjoint S) : A.HasSemiAdjoint (T ∘L S) := by
  rintro _ ⟨x, rfl⟩; obtain ⟨y, hy⟩ := hT ⟨x, rfl⟩; obtain ⟨z, hz⟩ := hS ⟨y, rfl⟩
  refine ⟨z, ?_⟩; simp only [coe_coe, adjoint_comp, comp_apply] at hy hz ⊢; rw [hz, hy]

/-- Natural powers of an `A`-adjointable operator are `A`-adjointable. -/
theorem HasSemiAdjoint.pow {A T : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) (n : ℕ) :
    A.HasSemiAdjoint (T ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using HasSemiAdjoint.one A
  | succ n ih => simpa only [pow_succ, mul_def] using ih.comp hT

/-- The subalgebra `B_A(H)` of `A`-adjointable operators on a complete Hilbert space `H`. -/
def semiAdjointSubalgebra (A : H →L[𝕜] H) : Subalgebra 𝕜 (H →L[𝕜] H) where
  carrier := {T | A.HasSemiAdjoint T}
  mul_mem' hT hS := hT.comp hS
  one_mem' := HasSemiAdjoint.one A
  add_mem' hT hS := hT.add hS
  zero_mem' := HasSemiAdjoint.zero A
  algebraMap_mem' c :=
    Algebra.algebraMap_eq_smul_one (A := H →L[𝕜] H) c ▸ (HasSemiAdjoint.one A).smul c

@[simp, grind =] theorem mem_semiAdjointSubalgebra_iff {A T : H →L[𝕜] H} :
    T ∈ A.semiAdjointSubalgebra ↔ A.HasSemiAdjoint T := Iff.rfl

/-- The **reduced Douglas `A`-adjoint** `A.semiAdjoint T` (`T^{\sharp_A}`) of `T : H →L[𝕜] H`. -/
noncomputable def semiAdjoint (A T : H →L[𝕜] H) : H →L[𝕜] H :=
  ContinuousLinearMap.rightFactorThru (T.adjoint ∘L A) A

theorem semiAdjoint_def (A T : H →L[𝕜] H) :
    A.semiAdjoint T = ContinuousLinearMap.rightFactorThru (T.adjoint ∘L A) A := rfl

private theorem semiAdjoint_eq_of_comp {A T D : H →L[𝕜] H} (hT : A.HasSemiAdjoint T)
    (hAD : A ∘L D = T.adjoint ∘L A) (hrange : ∀ x : H, D x ∈ A.kerᗮ) : A.semiAdjoint T = D :=
  ((eq_rightFactorThru_iff hT).mpr ⟨hAD, by rintro _ ⟨x, rfl⟩; exact hrange x⟩).symm

@[simp, grind =] theorem semiAdjoint_zero (A : H →L[𝕜] H) : A.semiAdjoint 0 = 0 := by
  simp [semiAdjoint_def]

@[simp, grind =] theorem semiAdjoint_zero_left (T : H →L[𝕜] H) :
    (0 : H →L[𝕜] H).semiAdjoint T = 0 := by simp [semiAdjoint_def]

@[simp] theorem semiAdjoint_one (A : H →L[𝕜] H) : A.semiAdjoint 1 = (A.kerᗮ).starProjection := by
  rw [semiAdjoint_def, ← star_eq_adjoint, star_one, one_def, id_comp, rightFactorThru_self]

@[simp] theorem semiAdjoint_one_left (T : H →L[𝕜] H) : (1 : H →L[𝕜] H).semiAdjoint T = T.adjoint :=
  semiAdjoint_eq_of_comp (fun _ ⟨x, hx⟩ ↦ ⟨T.adjoint x, by simpa using hx⟩)
    (by rw [one_def, id_comp, comp_id]) fun _ ↦
    (Submodule.mem_orthogonal' _ _).mpr fun y hy ↦ by
      have hy0 : y = 0 := hy; rw [hy0, inner_zero_right]

/-- Under `A.HasSemiAdjoint T`, `A ∘L A.semiAdjoint T = T† ∘L A`. -/
theorem comp_semiAdjoint {A T : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) :
    A ∘L A.semiAdjoint T = T.adjoint ∘L A := comp_rightFactorThru hT

private theorem adjoint_semiAdjoint_comp_eq {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) : (A.semiAdjoint T).adjoint ∘L A = A ∘L T := by
  have h := congrArg adjoint (comp_semiAdjoint hT)
  rwa [adjoint_comp, adjoint_comp, adjoint_adjoint,
    (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq] at h

/-- For `0 ≤ A` and `A.HasSemiAdjoint T`, `A.semiAdjoint T` is an `A`-deformed adjoint of `T`. -/
theorem isDeformedAdjoint_semiAdjoint {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    A.IsDeformedAdjoint T (A.semiAdjoint T) := (isDeformedAdjoint_iff hA).mpr (comp_semiAdjoint hT)

/-- Left `A`-adjoint pairing identity `⟪A.semiAdjoint T x, A y⟫_𝕜 = ⟪x, A (T y)⟫_𝕜`. -/
theorem deformedInner_semiAdjoint_left {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T)
    (x y : H) : ⟪A.semiAdjoint T x, A y⟫_𝕜 = ⟪x, A (T y)⟫_𝕜 :=
  isDeformedAdjoint_semiAdjoint hA hT x y

/-- Right `A`-adjoint pairing identity `⟪x, A (A.semiAdjoint T y)⟫_𝕜 = ⟪T x, A y⟫_𝕜`. -/
theorem deformedInner_semiAdjoint_right {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T)
    (x y : H) : ⟪x, A (A.semiAdjoint T y)⟫_𝕜 = ⟪T x, A y⟫_𝕜 :=
  ((isDeformedAdjoint_semiAdjoint hA hT).symm (nonneg_iff_isPositive.mp hA).isSymmetric x y).symm

/-- For `0 ≤ A`, the range of `A.semiAdjoint T` lies in `overline{ran A}`. -/
theorem range_semiAdjoint_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (T : H →L[𝕜] H) :
    LinearMap.range (A.semiAdjoint T : H →ₗ[𝕜] H) ≤
      (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure := by
  have h := range_rightFactorThru_le_topologicalClosure_range_adjoint (T.adjoint ∘L A) A
  rwa [(nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq] at h

/-- Under `A.HasSemiAdjoint T`, `ker (A.semiAdjoint T) = ker (T† ∘L A)`. -/
theorem ker_semiAdjoint {A T : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) :
    LinearMap.ker (A.semiAdjoint T : H →ₗ[𝕜] H) = LinearMap.ker ((T.adjoint ∘L A) : H →ₗ[𝕜] H) :=
  ker_rightFactorThru hT

private theorem ker_orthogonal_eq_topologicalClosure_range {A : H →L[𝕜] H} (hA : 0 ≤ A) :
    A.kerᗮ = (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure := by
  rw [A.orthogonal_ker, (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq]

private theorem comp_starProjection_topologicalClosure_range {A : H →L[𝕜] H} (hA : 0 ≤ A) :
    A ∘L (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure.starProjection = A := by
  have : CompleteSpace ↥A.ker := A.isClosed_ker.completeSpace_coe
  set M := (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure
  have hM : Mᗮ = A.ker := by
    rw [show M = (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure from rfl,
      ← ker_orthogonal_eq_topologicalClosure_range hA, A.ker.orthogonal_orthogonal]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hmem : x - M.starProjection x ∈ A.ker := hM ▸ M.sub_starProjection_mem_orthogonal x
  have hA0 : A (x - M.starProjection x) = 0 := hmem
  rw [map_sub, sub_eq_zero] at hA0; exact hA0.symm

/-- If `0 ≤ A` and `A.HasSemiAdjoint T`, then `A.semiAdjoint T` is itself `A`-adjointable. -/
theorem hasSemiAdjoint_semiAdjoint {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    A.HasSemiAdjoint (A.semiAdjoint T) := by
  rintro _ ⟨x, rfl⟩; exact ⟨T x, (DFunLike.congr_fun (adjoint_semiAdjoint_comp_eq hA hT) x).symm⟩

/-- **Double `A`-adjoint compression formula**:
`A.semiAdjoint (A.semiAdjoint T) = P_A ∘L T ∘L P_A`. -/
theorem semiAdjoint_semiAdjoint {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    A.semiAdjoint (A.semiAdjoint T) =
      (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure.starProjection ∘L T ∘L
        (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure.starProjection := by
  set P := (LinearMap.range (A : H →ₗ[𝕜] H)).topologicalClosure.starProjection
  have hAP : A ∘L P = A := comp_starProjection_topologicalClosure_range hA
  have hATP : A ∘L (T ∘L P) = A ∘L T := ContinuousLinearMap.ext fun x ↦ by
    have hz : A (x - P x) = 0 := by rw [map_sub, ← comp_apply, hAP, sub_self]
    have hTz : A (T (x - P x)) = 0 := (hT.isSemiBounded hA).map_eq_zero_of_map_eq_zero hA hz
    rw [map_sub, map_sub, sub_eq_zero] at hTz; exact hTz.symm
  exact semiAdjoint_eq_of_comp (hasSemiAdjoint_semiAdjoint hA hT)
    (by rw [← comp_assoc, hAP, hATP, adjoint_semiAdjoint_comp_eq hA hT]) fun _ ↦
    ker_orthogonal_eq_topologicalClosure_range hA ▸ Submodule.starProjection_apply_mem _ _

/-- Additivity of `A.semiAdjoint` on `A`-adjointable operators. -/
theorem semiAdjoint_add {A T S : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiAdjoint (T + S) = A.semiAdjoint T + A.semiAdjoint S :=
  semiAdjoint_eq_of_comp (hT.add hS)
    (by rw [comp_add, comp_semiAdjoint hT, comp_semiAdjoint hS, map_add, add_comp]) fun x ↦
    Submodule.add_mem _ (rightFactorThru_apply_mem_orthogonal_ker _ A x)
      (rightFactorThru_apply_mem_orthogonal_ker _ A x)

/-- Conjugate-linear homogeneity of `A.semiAdjoint` on `A`-adjointable operators. -/
theorem semiAdjoint_smul {A T : H →L[𝕜] H} (c : 𝕜) (hT : A.HasSemiAdjoint T) :
    A.semiAdjoint (c • T) = star c • A.semiAdjoint T :=
  semiAdjoint_eq_of_comp (hT.smul c)
    (by rw [comp_smul, comp_semiAdjoint hT, adjoint_smul_eq, smul_comp]) fun x ↦
    Submodule.smul_mem _ (star c) (rightFactorThru_apply_mem_orthogonal_ker _ A x)

/-- Negation commutes with `A.semiAdjoint` on `A`-adjointable operators. -/
theorem semiAdjoint_neg {A T : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) :
    A.semiAdjoint (-T) = -A.semiAdjoint T := by
  rw [← neg_one_smul 𝕜 T, semiAdjoint_smul (-1) hT, star_neg, star_one, neg_one_smul]

/-- Subtraction commutes with `A.semiAdjoint` on `A`-adjointable operators. -/
theorem semiAdjoint_sub {A T S : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiAdjoint (T - S) = A.semiAdjoint T - A.semiAdjoint S := by
  rw [sub_eq_add_neg, semiAdjoint_add hT hS.neg, semiAdjoint_neg hS, sub_eq_add_neg]

/-- Antimultiplicativity `A.semiAdjoint (T ∘L S) = A.semiAdjoint S ∘L A.semiAdjoint T`. -/
theorem semiAdjoint_comp {A T S : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiAdjoint (T ∘L S) = A.semiAdjoint S ∘L A.semiAdjoint T :=
  semiAdjoint_eq_of_comp (hT.comp hS)
    (by rw [← comp_assoc, comp_semiAdjoint hS, comp_assoc, comp_semiAdjoint hT, adjoint_comp,
      comp_assoc]) fun x ↦ rightFactorThru_apply_mem_orthogonal_ker _ A (A.semiAdjoint T x)

/-- For every nonzero natural power `n ≠ 0`, `A.semiAdjoint (T ^ n) = A.semiAdjoint T ^ n`. -/
theorem semiAdjoint_pow {A T : H →L[𝕜] H} (hT : A.HasSemiAdjoint T) {n : ℕ} (hn : n ≠ 0) :
    A.semiAdjoint (T ^ n) = A.semiAdjoint T ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ T (k + 1), mul_def, semiAdjoint_comp (hT.pow (k + 1)) hT,
      ih (Nat.succ_ne_zero k), ← mul_def, ← pow_succ']

/-- An operator `T : H →L[𝕜] H` is **`A`-self-adjoint** (`A.IsSemiSelfAdjoint T`) if `A ∘L T` is
self-adjoint. -/
def IsSemiSelfAdjoint (A T : H →L[𝕜] H) : Prop := IsSelfAdjoint (A ∘L T)

theorem isSemiSelfAdjoint_def (A T : H →L[𝕜] H) :
    A.IsSemiSelfAdjoint T ↔ IsSelfAdjoint (A ∘L T) := Iff.rfl

/-- Every `A`-positive operator is `A`-self-adjoint. -/
theorem IsSemiPositive.isSemiSelfAdjoint {A T : H →L[𝕜] H} (h : A.IsSemiPositive T) :
    A.IsSemiSelfAdjoint T := (nonneg_iff_isPositive.mp h).isSelfAdjoint

/-- Quadratic-form identity for `A.semiAdjoint T ∘L T`. -/
theorem re_deformedInner_semiAdjoint_comp_self {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (x : H) :
    RCLike.re ⟪x, A ((A.semiAdjoint T ∘L T) x)⟫_𝕜 = A.deformedNorm (T x) ^ 2 := by
  rw [comp_apply, deformedInner_semiAdjoint_right hA hT x (T x), sq_deformedNorm hA (T x)]

/-- Quadratic-form identity for `T ∘L A.semiAdjoint T`. -/
theorem re_deformedInner_self_comp_semiAdjoint {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (x : H) :
    RCLike.re ⟪x, A ((T ∘L A.semiAdjoint T) x)⟫_𝕜 = A.deformedNorm (A.semiAdjoint T x) ^ 2 := by
  rw [comp_apply, ← deformedInner_semiAdjoint_left hA hT x (A.semiAdjoint T x),
    sq_deformedNorm hA (A.semiAdjoint T x)]

private theorem nonneg_adjoint_comp_mul {A : H →L[𝕜] H} (hA : 0 ≤ A) (B : H →L[𝕜] H) :
    0 ≤ B.adjoint ∘L (A ∘L B) := by
  rw [nonneg_iff_isPositive, isPositive_def']; refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint,
      (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq, comp_assoc]
  · rw [reApplyInnerSelf, comp_apply, adjoint_inner_left, comp_apply, inner_re_symm]
    exact re_deformedInner_self_nonneg hA (B x)

/-- For `0 ≤ A` and `A.HasSemiAdjoint T`, `A.semiAdjoint T ∘L T` is `A`-positive. -/
theorem isSemiPositive_semiAdjoint_comp_self {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) : A.IsSemiPositive (A.semiAdjoint T ∘L T) := by
  rw [isSemiPositive_def, ← comp_assoc, comp_semiAdjoint hT, comp_assoc]
  exact nonneg_adjoint_comp_mul hA T

/-- For `0 ≤ A` and `A.HasSemiAdjoint T`, `T ∘L A.semiAdjoint T` is `A`-positive. -/
theorem isSemiPositive_self_comp_semiAdjoint {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) : A.IsSemiPositive (T ∘L A.semiAdjoint T) := by
  rw [isSemiPositive_def, ← comp_assoc, (adjoint_semiAdjoint_comp_eq hA hT).symm, comp_assoc]
  exact nonneg_adjoint_comp_mul hA (A.semiAdjoint T)

/-- Reduced `A`-self-adjointness `A.semiAdjoint (A.semiAdjoint T ∘L T) = A.semiAdjoint T ∘L T`. -/
theorem semiAdjoint_semiAdjoint_comp_self {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    A.semiAdjoint (A.semiAdjoint T ∘L T) = A.semiAdjoint T ∘L T := by
  have hsa : IsSelfAdjoint (A ∘L (A.semiAdjoint T ∘L T)) :=
    (isSemiSelfAdjoint_def A _).mp (isSemiPositive_semiAdjoint_comp_self hA hT).isSemiSelfAdjoint
  refine semiAdjoint_eq_of_comp ((hasSemiAdjoint_semiAdjoint hA hT).comp hT) ?_ fun x ↦
    rightFactorThru_apply_mem_orthogonal_ker _ A (T x)
  calc A ∘L (A.semiAdjoint T ∘L T) = (A ∘L (A.semiAdjoint T ∘L T)).adjoint := hsa.adjoint_eq.symm
    _ = (A.semiAdjoint T ∘L T).adjoint ∘L A := by
        rw [adjoint_comp, (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq]

/-! ### Canonical Induced Operator on `EnergySpace A` -/

private theorem energySpace_le_of_forall_energyEmbedding {A : H →L[𝕜] H}
    {f g : EnergySpace A → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : H, f (energyEmbedding A x) ≤ g (energyEmbedding A x)) (u : EnergySpace A) :
    f u ≤ g u := by
  have hsub : Set.range (energyEmbedding A) ⊆ {w : EnergySpace A | f w ≤ g w} := by
    rintro _ ⟨x, rfl⟩; exact h x
  exact closure_minimal hsub (isClosed_le hf hg) (denseRange_energyEmbedding A u)

/-- For `0 ≤ A`, `‖energyEmbedding A x‖ = A.deformedNorm x`. -/
theorem norm_energyEmbedding_eq_deformedNorm {A : H →L[𝕜] H} (hA : 0 ≤ A) (x : H) :
    ‖energyEmbedding A x‖ = A.deformedNorm x :=
  (sq_eq_sq₀ (norm_nonneg _) (deformedNorm_nonneg A x)).mp
    ((norm_energyEmbedding_sq hA x).trans (sq_deformedNorm hA x).symm)

/-- Pointwise energy-embedding norm bound for an `A^{1/2}`-bounded operator `T`. -/
theorem norm_energyEmbedding_map_le {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (x : H) :
    ‖energyEmbedding A (T x)‖ ≤ A.deformedOpSeminorm T * ‖energyEmbedding A x‖ := by
  rw [norm_energyEmbedding_eq_deformedNorm hA, norm_energyEmbedding_eq_deformedNorm hA]
  exact deformedNorm_apply_le hT x

/-- The **canonical induced operator** `A.semiInduced hA T hT : EnergySpace A →L[𝕜] EnergySpace A`
obtained by continuous linear extension along `energyEmbedding A`. -/
noncomputable def semiInduced (A : H →L[𝕜] H) (hA : 0 ≤ A) (T : H →L[𝕜] H)
    (hT : A.IsSemiBounded T) : EnergySpace A →L[𝕜] EnergySpace A :=
  LinearMap.mkContinuous
    (((energyEmbedding A ∘L T : H →L[𝕜] EnergySpace A) : H →ₗ[𝕜] EnergySpace A).extendOfNorm
      (energyEmbedding A : H →ₗ[𝕜] EnergySpace A)).toLinearMap
    (A.deformedOpSeminorm T) fun u ↦
      ((energyEmbedding A ∘L T : H →L[𝕜] EnergySpace A).toLinearMap.extendOfNorm
        (energyEmbedding A : H →ₗ[𝕜] EnergySpace A)).le_of_opNorm_le
        (LinearMap.opNorm_extendOfNorm_le
          (f := (energyEmbedding A ∘L T : H →L[𝕜] EnergySpace A).toLinearMap)
          (e := (energyEmbedding A : H →ₗ[𝕜] EnergySpace A))
          (denseRange_energyEmbedding A) (deformedOpSeminorm_nonneg A T)
          (norm_energyEmbedding_map_le hA hT)) u

@[simp, grind =] theorem semiInduced_energyEmbedding {A : H →L[𝕜] H} (hA : 0 ≤ A) (T : H →L[𝕜] H)
    (hT : A.IsSemiBounded T) (x : H) :
    A.semiInduced hA T hT (energyEmbedding A x) = energyEmbedding A (T x) :=
  LinearMap.extendOfNorm_eq (f := (energyEmbedding A ∘L T : H →L[𝕜] EnergySpace A).toLinearMap)
    (e := (energyEmbedding A : H →ₗ[𝕜] EnergySpace A))
    (denseRange_energyEmbedding A) ⟨A.deformedOpSeminorm T, norm_energyEmbedding_map_le hA hT⟩ x

/-- Uniqueness of `A.semiInduced` from intertwining with `energyEmbedding A`. -/
theorem eq_semiInduced_of_comp {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) {L : EnergySpace A →L[𝕜] EnergySpace A}
    (hL : L ∘L energyEmbedding A = energyEmbedding A ∘L T) : L = A.semiInduced hA T hT :=
  ContinuousLinearMap.ext fun u ↦
    congrFun ((denseRange_energyEmbedding A).equalizer L.continuous
      (A.semiInduced hA T hT).continuous (funext fun x ↦ by
        change L (energyEmbedding A x) = A.semiInduced hA T hT (energyEmbedding A x)
        simpa only [comp_apply, semiInduced_energyEmbedding hA T hT] using
          DFunLike.congr_fun hL x)) u

private theorem semiInduced_eq_of_forall {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) {L : EnergySpace A →L[𝕜] EnergySpace A}
    (h : ∀ x : H, L (energyEmbedding A x) = energyEmbedding A (T x)) : A.semiInduced hA T hT = L :=
  (eq_semiInduced_of_comp hA hT (ContinuousLinearMap.ext h)).symm

@[simp] theorem semiInduced_zero {A : H →L[𝕜] H} (hA : 0 ≤ A) (h0 : A.IsSemiBounded 0) :
    A.semiInduced hA 0 h0 = 0 :=
  semiInduced_eq_of_forall hA h0 fun _ ↦ by simp only [zero_apply, map_zero]

@[simp] theorem semiInduced_one {A : H →L[𝕜] H} (hA : 0 ≤ A) (h1 : A.IsSemiBounded 1) :
    A.semiInduced hA 1 h1 = 1 :=
  semiInduced_eq_of_forall hA h1 fun _ ↦ by simp only [one_def, id_apply]

@[simp] theorem semiInduced_id {A : H →L[𝕜] H} (hA : 0 ≤ A)
    (hid : A.IsSemiBounded (ContinuousLinearMap.id 𝕜 H)) :
    A.semiInduced hA (ContinuousLinearMap.id 𝕜 H) hid = ContinuousLinearMap.id 𝕜 (EnergySpace A) :=
  semiInduced_one hA hid

/-- Additivity of `A.semiInduced` on `A^{1/2}`-bounded operators. -/
theorem semiInduced_add {A : H →L[𝕜] H} (hA : 0 ≤ A) {T S : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) (hTS : A.IsSemiBounded (T + S)) :
    A.semiInduced hA (T + S) hTS = A.semiInduced hA T hT + A.semiInduced hA S hS :=
  semiInduced_eq_of_forall hA hTS fun _ ↦ by
    simp only [add_apply, semiInduced_energyEmbedding, map_add]

/-- Scalar linearity of `A.semiInduced` on `A^{1/2}`-bounded operators. -/
theorem semiInduced_smul {A : H →L[𝕜] H} (hA : 0 ≤ A) (c : 𝕜) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (hcT : A.IsSemiBounded (c • T)) :
    A.semiInduced hA (c • T) hcT = c • A.semiInduced hA T hT :=
  semiInduced_eq_of_forall hA hcT fun _ ↦ by
    simp only [smul_apply, semiInduced_energyEmbedding, map_smul]

/-- Negation commutes with `A.semiInduced` on `A^{1/2}`-bounded operators. -/
theorem semiInduced_neg {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (hnT : A.IsSemiBounded (-T)) :
    A.semiInduced hA (-T) hnT = -A.semiInduced hA T hT :=
  semiInduced_eq_of_forall hA hnT fun _ ↦ by
    simp only [neg_apply, semiInduced_energyEmbedding, map_neg]

/-- Subtraction commutes with `A.semiInduced` on `A^{1/2}`-bounded operators. -/
theorem semiInduced_sub {A : H →L[𝕜] H} (hA : 0 ≤ A) {T S : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) (hTS : A.IsSemiBounded (T - S)) :
    A.semiInduced hA (T - S) hTS = A.semiInduced hA T hT - A.semiInduced hA S hS :=
  semiInduced_eq_of_forall hA hTS fun _ ↦ by
    simp only [sub_apply, semiInduced_energyEmbedding, map_sub]

/-- Multiplicativity of `A.semiInduced` under composition of `A^{1/2}`-bounded operators. -/
theorem semiInduced_comp {A : H →L[𝕜] H} (hA : 0 ≤ A) {T S : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) (hTS : A.IsSemiBounded (T ∘L S)) :
    A.semiInduced hA (T ∘L S) hTS = A.semiInduced hA T hT ∘L A.semiInduced hA S hS :=
  semiInduced_eq_of_forall hA hTS fun _ ↦ by simp only [comp_apply, semiInduced_energyEmbedding]

/-- Compatibility of `A.semiInduced` with natural operator powers. -/
theorem semiInduced_pow {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) (n : ℕ) (hTn : A.IsSemiBounded (T ^ n)) :
    A.semiInduced hA (T ^ n) hTn = A.semiInduced hA T hT ^ n := by
  induction n with
  | zero => simpa only [_root_.pow_zero] using semiInduced_one hA hTn
  | succ n ih =>
    refine semiInduced_eq_of_forall hA hTn fun x ↦ ?_
    simp only [_root_.pow_succ, mul_def, comp_apply, semiInduced_energyEmbedding]
    rw [← ih (hT.pow n), semiInduced_energyEmbedding]

/-- Sesquilinear pairing identity for `A.semiInduced` on `energyEmbedding A`. -/
theorem inner_semiInduced_energyEmbedding {A : H →L[𝕜] H} (hA : 0 ≤ A) (T : H →L[𝕜] H)
    (hT : A.IsSemiBounded T) (x y : H) :
    ⟪energyEmbedding A x, A.semiInduced hA T hT (energyEmbedding A y)⟫_𝕜 = ⟪x, A (T y)⟫_𝕜 := by
  rw [semiInduced_energyEmbedding hA T hT y, inner_energyEmbedding hA]

/-- **Isometric norm bridge**: `‖A.semiInduced hA T hT‖ = A.deformedOpSeminorm T`. -/
theorem norm_semiInduced {A : H →L[𝕜] H} (hA : 0 ≤ A) (T : H →L[𝕜] H) (hT : A.IsSemiBounded T) :
    ‖A.semiInduced hA T hT‖ = A.deformedOpSeminorm T := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (deformedOpSeminorm_nonneg A T) _) ?_
  refine deformedOpSeminorm_le (norm_nonneg _) fun x ↦ ?_
  rw [← norm_energyEmbedding_eq_deformedNorm hA (T x),
    ← norm_energyEmbedding_eq_deformedNorm hA x, ← semiInduced_energyEmbedding hA T hT x]
  exact (A.semiInduced hA T hT).le_opNorm (energyEmbedding A x)

/-- **Adjoint intertwining** between `EnergySpace A` adjoint and `A.semiAdjoint T`. -/
theorem adjoint_semiInduced {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.HasSemiAdjoint T) :
    (A.semiInduced hA T (hT.isSemiBounded hA)).adjoint =
      A.semiInduced hA (A.semiAdjoint T) ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA) := by
  refine eq_semiInduced_of_comp hA ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA) ?_
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun w ↦ ?_
  set L := A.semiInduced hA T (hT.isSemiBounded hA)
  have hbase (y : H) : ⟪(L.adjoint ∘L energyEmbedding A) x, energyEmbedding A y⟫_𝕜 =
      ⟪(energyEmbedding A ∘L A.semiAdjoint T) x, energyEmbedding A y⟫_𝕜 := by
    simp only [L, comp_apply, adjoint_inner_left, semiInduced_energyEmbedding,
      inner_energyEmbedding hA]; exact (deformedInner_semiAdjoint_left hA hT x y).symm
  exact congrFun ((denseRange_energyEmbedding A).equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) (funext hbase)) w

/-- **`A`-self-adjointness equivalence**: `IsSelfAdjoint (A.semiInduced hA T hT)` iff
`A.IsSemiSelfAdjoint T`. -/
theorem isSelfAdjoint_semiInduced_iff {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) : IsSelfAdjoint (A.semiInduced hA T hT) ↔ A.IsSemiSelfAdjoint T := by
  rw [isSemiSelfAdjoint_def, isSelfAdjoint_iff_isSymmetric, isSelfAdjoint_iff_isSymmetric]
  set L := A.semiInduced hA T hT; have hAsymm := (nonneg_iff_isPositive.mp hA).isSymmetric
  have hpair (x y : H) : ⟪L (energyEmbedding A x), energyEmbedding A y⟫_𝕜 = ⟪(A ∘L T) x, y⟫_𝕜 ∧
      ⟪energyEmbedding A x, L (energyEmbedding A y)⟫_𝕜 = ⟪x, (A ∘L T) y⟫_𝕜 :=
    ⟨by rw [semiInduced_energyEmbedding, inner_energyEmbedding hA, comp_apply, hAsymm.apply_clm],
      by rw [semiInduced_energyEmbedding, inner_energyEmbedding hA, comp_apply]⟩
  refine ⟨fun hL x y ↦ ?_, fun hAT u v ↦ ?_⟩
  · change ⟪(A ∘L T) x, y⟫_𝕜 = ⟪x, (A ∘L T) y⟫_𝕜
    rw [← (hpair x y).1, ← (hpair x y).2]; exact hL (energyEmbedding A x) (energyEmbedding A y)
  · have hright (x : H) (w : EnergySpace A) :
        ⟪L (energyEmbedding A x), w⟫_𝕜 = ⟪energyEmbedding A x, L w⟫_𝕜 :=
      congrFun ((denseRange_energyEmbedding A).equalizer
        (continuous_const.inner continuous_id) (continuous_const.inner L.continuous)
        (funext fun y ↦ by
          dsimp only [Function.comp_def, id_eq]
          rw [(hpair x y).1, (hpair x y).2]; exact hAT x y)) w
    exact congrFun ((denseRange_energyEmbedding A).equalizer
      (L.continuous.inner continuous_const) (continuous_id.inner continuous_const)
      (funext fun x ↦ by dsimp only [Function.comp_def, id_eq]; exact hright x v)) u

/-- **`A`-positivity equivalence**: `0 ≤ A.semiInduced hA T hT` iff `A.IsSemiPositive T`. -/
theorem nonneg_semiInduced_iff {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.IsSemiBounded T) : 0 ≤ A.semiInduced hA T hT ↔ A.IsSemiPositive T := by
  rw [isSemiPositive_def, nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def',
    isPositive_def', isSelfAdjoint_semiInduced_iff hA hT, isSemiSelfAdjoint_def]
  set L := A.semiInduced hA T hT; have hAsymm := (nonneg_iff_isPositive.mp hA).isSymmetric
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
  · have hx := h (energyEmbedding A x)
    rwa [reApplyInnerSelf, semiInduced_energyEmbedding, inner_energyEmbedding hA,
      ← hAsymm.apply_clm (T x) x] at hx
  · simp only [reApplyInnerSelf] at h ⊢
    refine energySpace_le_of_forall_energyEmbedding (f := fun _ ↦ 0)
      (g := fun w ↦ RCLike.re ⟪L w, w⟫_𝕜) continuous_const
      (RCLike.continuous_re.comp (L.continuous.inner continuous_id)) (fun x ↦ ?_) u
    rw [semiInduced_energyEmbedding, inner_energyEmbedding hA, ← hAsymm.apply_clm (T x) x]
    exact h x

/-- **`C^*`-adjoint seminorm invariance** for `A.semiAdjoint T`. -/
theorem deformedOpSeminorm_semiAdjoint {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.HasSemiAdjoint T) :
    A.deformedOpSeminorm (A.semiAdjoint T) = A.deformedOpSeminorm T := by
  rw [← norm_semiInduced hA (A.semiAdjoint T) ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA),
    ← adjoint_semiInduced hA hT, LinearIsometryEquiv.norm_map,
    norm_semiInduced hA T (hT.isSemiBounded hA)]

/-- **`C^*`-seminorm identity** for `A.semiAdjoint T ∘L T`. -/
theorem deformedOpSeminorm_semiAdjoint_comp_self {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.HasSemiAdjoint T) :
    A.deformedOpSeminorm (A.semiAdjoint T ∘L T) = A.deformedOpSeminorm T ^ 2 := by
  rw [← norm_semiInduced hA _ (((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA).comp
      (hT.isSemiBounded hA)),
    semiInduced_comp hA ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA) (hT.isSemiBounded hA),
    ← adjoint_semiInduced hA hT, norm_adjoint_comp_self, ← sq,
    norm_semiInduced hA T (hT.isSemiBounded hA)]

/-- **`C^*`-seminorm identity** for `T ∘L A.semiAdjoint T`. -/
theorem deformedOpSeminorm_self_comp_semiAdjoint {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.HasSemiAdjoint T) :
    A.deformedOpSeminorm (T ∘L A.semiAdjoint T) = A.deformedOpSeminorm T ^ 2 := by
  set L := A.semiInduced hA T (hT.isSemiBounded hA)
  have hnorm : ‖L ∘L L.adjoint‖ = ‖L‖ ^ 2 := by
    calc ‖L ∘L L.adjoint‖ = ‖L.adjoint.adjoint ∘L L.adjoint‖ := by rw [adjoint_adjoint]
      _ = ‖L.adjoint‖ * ‖L.adjoint‖ := norm_adjoint_comp_self L.adjoint
      _ = ‖L‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
  rw [← norm_semiInduced hA _ ((hT.isSemiBounded hA).comp
      ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA)),
    semiInduced_comp hA (hT.isSemiBounded hA) ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA),
    ← adjoint_semiInduced hA hT, hnorm, norm_semiInduced hA T (hT.isSemiBounded hA)]
end SemiAdjoint

/-! ### `A`-Numerical Range and `A`-Numerical Radius -/
section SemiNumericalRange
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The **`A`-numerical range** `A.semiNumericalRange T` of `T`, defined on `A`-unit vectors. -/
def semiNumericalRange (A T : H →L[𝕜] H) : Set 𝕜 :=
  {⟪x, A (T x)⟫_𝕜 | (x : H) (_ : A.deformedNorm x = 1)}

theorem semiNumericalRange_def (A T : H →L[𝕜] H) :
    A.semiNumericalRange T = {⟪x, A (T x)⟫_𝕜 | (x : H) (_ : A.deformedNorm x = 1)} := rfl

@[simp, grind =] theorem mem_semiNumericalRange_iff {A T : H →L[𝕜] H} {z : 𝕜} :
    z ∈ A.semiNumericalRange T ↔ ∃ x : H, A.deformedNorm x = 1 ∧ ⟪x, A (T x)⟫_𝕜 = z := by
  simp [semiNumericalRange_def]

/-- The **`A`-numerical radius** `sSup (norm '' A.semiNumericalRange T)` of `T`. -/
noncomputable def semiNumericalRadius (A T : H →L[𝕜] H) : ℝ := sSup (norm '' A.semiNumericalRange T)

theorem semiNumericalRadius_def (A T : H →L[𝕜] H) :
    A.semiNumericalRadius T = sSup (norm '' A.semiNumericalRange T) := rfl

@[simp] theorem semiNumericalRange_one (T : H →L[𝕜] H) :
    (1 : H →L[𝕜] H).semiNumericalRange T = T.numericalRange := by
  ext z; simp [mem_semiNumericalRange_iff, mem_numericalRange_iff]

@[simp] theorem semiNumericalRadius_one_left (T : H →L[𝕜] H) :
    (1 : H →L[𝕜] H).semiNumericalRadius T = T.numericalRadius := by
  rw [semiNumericalRadius_def, semiNumericalRange_one, numericalRadius_def]

/-- The `A`-numerical radius `A.semiNumericalRadius T` is always nonnegative. -/
theorem semiNumericalRadius_nonneg (A T : H →L[𝕜] H) : 0 ≤ A.semiNumericalRadius T :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

@[simp] theorem semiNumericalRadius_zero_right (A : H →L[𝕜] H) : A.semiNumericalRadius 0 = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; simp) le_rfl)
    (semiNumericalRadius_nonneg A 0)

@[simp] theorem semiNumericalRadius_zero_left (T : H →L[𝕜] H) :
    (0 : H →L[𝕜] H).semiNumericalRadius T = 0 := by
  have hemp : (0 : H →L[𝕜] H).semiNumericalRange T = ∅ := by
    ext z; simp [mem_semiNumericalRange_iff, deformedNorm_def]
  simp [semiNumericalRadius_def, hemp]

/-- Scalar multiplication scales `A.semiNumericalRange T` pointwise by `c`. -/
theorem semiNumericalRange_smul (A : H →L[𝕜] H) (c : 𝕜) (T : H →L[𝕜] H) :
    A.semiNumericalRange (c • T) = (c * ·) '' A.semiNumericalRange T := by
  ext z; simp only [mem_semiNumericalRange_iff, smul_apply, map_smul, inner_smul_right,
    Set.mem_image]
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨⟪x, A (T x)⟫_𝕜, ⟨x, hx, rfl⟩, hz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ ⟨x, hx, hz⟩⟩

@[simp] theorem semiNumericalRange_neg (A T : H →L[𝕜] H) :
    A.semiNumericalRange (-T) = -A.semiNumericalRange T := by
  ext z; simp only [mem_semiNumericalRange_iff, neg_apply, map_neg, inner_neg_right, Set.mem_neg,
    neg_eq_iff_eq_neg]

/-- Absolute scalar homogeneity of `A.semiNumericalRadius`. -/
theorem semiNumericalRadius_smul (A : H →L[𝕜] H) (c : 𝕜) (T : H →L[𝕜] H) :
    A.semiNumericalRadius (c • T) = ‖c‖ * A.semiNumericalRadius T := by
  have heq : (fun x : 𝕜 ↦ ‖c * x‖) '' A.semiNumericalRange T =
      ‖c‖ • (norm '' A.semiNumericalRange T) := by
    ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, norm_mul]
    exact ⟨fun ⟨z, hz, hr⟩ ↦ ⟨‖z‖, ⟨z, hz, rfl⟩, hr⟩, fun ⟨_, ⟨z, hz, rfl⟩, hr⟩ ↦ ⟨z, hz, hr⟩⟩
  rw [semiNumericalRadius_def, semiNumericalRange_smul, Set.image_image, heq,
    Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul, ← semiNumericalRadius_def]

@[simp] theorem semiNumericalRadius_neg (A T : H →L[𝕜] H) :
    A.semiNumericalRadius (-T) = A.semiNumericalRadius T := by
  rw [← neg_one_smul 𝕜 T, semiNumericalRadius_smul, norm_neg, norm_one, one_mul]

/-- For `0 ≤ A` and `A.IsSemiBounded T`, `norm '' A.semiNumericalRange T` is bounded above. -/
theorem bddAbove_norm_semiNumericalRange {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.IsSemiBounded T) :
    BddAbove (norm '' A.semiNumericalRange T) :=
  ⟨A.deformedOpSeminorm T, by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact norm_deformedInner_unit_le hA hT hx hx⟩

/-- Unit-vector quadratic bound `‖⟪x, A (T x)⟫_𝕜‖ ≤ A.semiNumericalRadius T`. -/
theorem norm_deformedInner_self_le_semiNumericalRadius {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) {x : H} (hx : A.deformedNorm x = 1) :
    ‖⟪x, A (T x)⟫_𝕜‖ ≤ A.semiNumericalRadius T :=
  le_csSup (bddAbove_norm_semiNumericalRange hA hT)
    ⟨⟪x, A (T x)⟫_𝕜, mem_semiNumericalRange_iff.mpr ⟨x, hx, rfl⟩, rfl⟩

/-- Homogeneous quadratic bound of `‖⟪x, A (T x)⟫_𝕜‖` by `w_A(T) * ‖x‖_A ^ 2`. -/
theorem norm_deformedInner_self_le_semiNumericalRadius_mul_sq {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) (x : H) :
    ‖⟪x, A (T x)⟫_𝕜‖ ≤ A.semiNumericalRadius T * A.deformedNorm x ^ 2 := by
  by_cases hx : A.deformedNorm x = 0
  · have h0 := norm_deformedInner_le hA x (T x); rw [hx, zero_mul, norm_le_zero_iff] at h0
    simp [h0, hx]
  · have hr : 0 < A.deformedNorm x := lt_of_le_of_ne (deformedNorm_nonneg A x) (Ne.symm hx)
    have hle := norm_deformedInner_self_le_semiNumericalRadius hA hT (deformedNorm_semiNormalize hr)
    rw [semiNormalize, map_smul, map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      RCLike.norm_conj, norm_inv_ofReal_pos hr] at hle
    calc ‖⟪x, A (T x)⟫_𝕜‖ = ((A.deformedNorm x)⁻¹ * ((A.deformedNorm x)⁻¹ * ‖⟪x, A (T x)⟫_𝕜‖)) *
          A.deformedNorm x ^ 2 := by field_simp [hr.ne']
      _ ≤ A.semiNumericalRadius T * A.deformedNorm x ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)

theorem semiNumericalRadius_le_iff {A T : H →L[𝕜] H} (hA : 0 ≤ A) (hT : A.IsSemiBounded T)
    {c : ℝ} (hc : 0 ≤ c) :
    A.semiNumericalRadius T ≤ c ↔ ∀ x : H, A.deformedNorm x = 1 → ‖⟪x, A (T x)⟫_𝕜‖ ≤ c := by
  refine ⟨fun h x hx ↦ (norm_deformedInner_self_le_semiNumericalRadius hA hT hx).trans h,
    fun h ↦ Real.sSup_le ?_ hc⟩
  rintro _ ⟨_, hz, rfl⟩; obtain ⟨x, hx, rfl⟩ := mem_semiNumericalRange_iff.mp hz; exact h x hx

/-- Subadditivity of `A.semiNumericalRadius` on `A^{1/2}`-bounded operators when `0 ≤ A`. -/
theorem semiNumericalRadius_add_le {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) :
    A.semiNumericalRadius (T + S) ≤ A.semiNumericalRadius T + A.semiNumericalRadius S := by
  rw [semiNumericalRadius_le_iff hA (hT.add hA hS)
    (add_nonneg (semiNumericalRadius_nonneg A T) (semiNumericalRadius_nonneg A S))]
  intro x hx; rw [add_apply, map_add, inner_add_right]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_deformedInner_self_le_semiNumericalRadius hA hT hx)
      (norm_deformedInner_self_le_semiNumericalRadius hA hS hx))

/-- Upper bound `A.semiNumericalRadius T ≤ A.deformedOpSeminorm T`. -/
theorem semiNumericalRadius_le_deformedOpSeminorm {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) : A.semiNumericalRadius T ≤ A.deformedOpSeminorm T :=
  (semiNumericalRadius_le_iff hA hT (deformedOpSeminorm_nonneg A T)).mpr fun _ hx ↦
    norm_deformedInner_unit_le hA hT hx hx

section CompleteBridge
variable [CompleteSpace H]
/-- **Master Energy-Space Numerical Radius Bridge**:
`A.semiNumericalRadius T = (A.semiInduced hA T hT).numericalRadius`. -/
theorem semiNumericalRadius_eq_numericalRadius_semiInduced {A : H →L[𝕜] H} (hA : 0 ≤ A)
    (T : H →L[𝕜] H) (hT : A.IsSemiBounded T) :
    A.semiNumericalRadius T = (A.semiInduced hA T hT).numericalRadius := by
  set L := A.semiInduced hA T hT; refine le_antisymm ?_ ?_
  · rw [semiNumericalRadius_le_iff hA hT L.numericalRadius_nonneg]; intro x hx
    have hnorm : ‖energyEmbedding A x‖ = 1 := (norm_energyEmbedding_eq_deformedNorm hA x).trans hx
    have hb := L.norm_inner_apply_self_le_numericalRadius (energyEmbedding A x)
    rwa [inner_semiInduced_energyEmbedding hA T hT x x, hnorm, one_pow, mul_one] at hb
  · rw [numericalRadius_le_iff (semiNumericalRadius_nonneg A T)]; intro u hu
    have hall : ‖⟪u, L u⟫_𝕜‖ ≤ A.semiNumericalRadius T * ‖u‖ ^ 2 :=
      energySpace_le_of_forall_energyEmbedding
        (f := fun w ↦ ‖⟪w, L w⟫_𝕜‖) (g := fun w ↦ A.semiNumericalRadius T * ‖w‖ ^ 2)
        (continuous_id.inner L.continuous).norm
        (continuous_const.mul (continuous_norm.pow 2)) (fun x ↦ by
          rw [inner_semiInduced_energyEmbedding hA T hT x x,
            norm_energyEmbedding_eq_deformedNorm hA x]
          exact norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hT x) u
    simpa only [hu, one_pow, mul_one] using hall

/-- For `A`-self-adjoint `A^{1/2}`-bounded `T` with `0 ≤ A`, `w_A(T) = ‖T‖_A`. -/
theorem IsSemiSelfAdjoint.semiNumericalRadius_eq_deformedOpSeminorm {A T : H →L[𝕜] H}
    (hTsa : A.IsSemiSelfAdjoint T) (hA : 0 ≤ A) (hT : A.IsSemiBounded T) :
    A.semiNumericalRadius T = A.deformedOpSeminorm T := by
  rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA T hT,
    ((isSelfAdjoint_semiInduced_iff hA hT).mpr hTsa).numericalRadius_eq_opNorm,
    norm_semiInduced hA T hT]

/-- Adjoint invariance of `A.semiNumericalRadius` for `0 ≤ A` and `A.HasSemiAdjoint T`. -/
theorem semiNumericalRadius_semiAdjoint {A : H →L[𝕜] H} (hA : 0 ≤ A) {T : H →L[𝕜] H}
    (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius (A.semiAdjoint T) = A.semiNumericalRadius T := by
  rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA (A.semiAdjoint T)
      ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA),
    ← adjoint_semiInduced hA hT, numericalRadius_adjoint,
    ← semiNumericalRadius_eq_numericalRadius_semiInduced hA T (hT.isSemiBounded hA)]
end CompleteBridge
end SemiNumericalRange
section ComplexSemiNumericalRadius
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- **Complex lower `A`-numerical radius bound**: `(1 / 2) * A.deformedOpSeminorm T ≤ w_A(T)`. -/
theorem half_deformedOpSeminorm_le_semiNumericalRadius {A T : H →L[ℂ] H}
    (hA : 0 ≤ A) (hT : A.IsSemiBounded T) :
    (1 / 2) * A.deformedOpSeminorm T ≤ A.semiNumericalRadius T := by
  rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA T hT, ← norm_semiInduced hA T hT]
  linarith [(A.semiInduced hA T hT).half_opNorm_le_numericalRadius]
end ComplexSemiNumericalRadius
/-! ### Concrete `2 × 2` Semi-Hilbertian Witnesses -/
section Witnesses
private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def finTwoCLM (a b c d : ℂ) : E2 →L[ℂ] E2 :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private theorem finTwoCLM_apply_zero (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 0 = a * x 0 + b * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem finTwoCLM_apply_one (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 1 = c * x 0 + d * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem inner_finTwoCLM_right (a b c d : ℂ) (x y : E2) :
    ⟪x, finTwoCLM a b c d y⟫_ℂ =
      (a * y 0 + b * y 1) * conj (x 0) + (c * y 0 + d * y 1) * conj (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private theorem inner_finTwoCLM_left (a b c d : ℂ) (x y : E2) :
    ⟪finTwoCLM a b c d x, y⟫_ℂ =
      y 0 * conj (a * x 0 + b * x 1) + y 1 * conj (c * x 0 + d * x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private theorem conj_mul_eq_ofReal_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl

/-- **Positive separation witness on `EuclideanSpace ℂ (Fin 2)`**: for
`A = [[1, -1], [-1, 2]]` (`0 ≤ A`) and `T = [[1, 0], [1, 1]]`, `A.HasSemiAdjoint T` and
`A.IsSemiPositive (A.semiAdjoint T ∘L T)` hold while `A.semiAdjoint T ≠ T.adjoint` and
`¬ IsSelfAdjoint (A.semiAdjoint T ∘L T)`. -/
theorem exists_hasSemiAdjoint_not_isSelfAdjoint_finTwo :
    ∃ A T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A.HasSemiAdjoint T ∧ A.semiAdjoint T ≠ T.adjoint ∧
        ¬ IsSelfAdjoint (A.semiAdjoint T ∘L T) ∧ A.IsSemiPositive (A.semiAdjoint T ∘L T) := by
  let A := finTwoCLM 1 (-1) (-1) 2; let T := finTwoCLM 1 0 1 1; let S := finTwoCLM (-1) 4 (-1) 3
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have hA : 0 ≤ A := by
    rw [nonneg_iff_isPositive, isPositive_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [A]; rw [coe_coe, inner_finTwoCLM_left, inner_finTwoCLM_right]
      simp only [map_add, map_mul, map_neg, map_one, map_ofNat]; ring
    · rw [RCLike.nonneg_iff (K := ℂ)]; dsimp only [A]; rw [inner_finTwoCLM_left]
      have hsq : x 0 * conj (1 * x 0 + (-1) * x 1) + x 1 * conj ((-1) * x 0 + 2 * x 1) =
          ((‖x 0 - x 1‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_add, ← conj_mul_eq_ofReal_norm_sq (x 0 - x 1),
          ← conj_mul_eq_ofReal_norm_sq (x 1)]
        simp only [map_sub, map_add, map_mul, map_neg, map_one, map_ofNat]; ring
      rw [hsq]; exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), RCLike.ofReal_im _⟩
  have hTS : A.IsDeformedAdjoint T S := fun x y ↦ by
    dsimp only [A, T, S]; rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero,
      finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one]
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat]; ring
  have hT : A.HasSemiAdjoint T := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨S, hTS⟩
  have hkerA : A.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro x hx
    have h0 : A x 0 = 0 := congrArg (fun v : E2 ↦ v 0) hx
    have h1 : A x 1 = 0 := congrArg (fun v : E2 ↦ v 1) hx
    dsimp only [A] at h0 h1; rw [finTwoCLM_apply_zero] at h0; rw [finTwoCLM_apply_one] at h1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]; linear_combination 2 * h0 + h1
    · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply]; linear_combination h0 + h1
  have hsemi : A.semiAdjoint T = S :=
    semiAdjoint_eq_of_comp hT ((isDeformedAdjoint_iff hA).mp hTS) fun z ↦
      (Submodule.mem_orthogonal' A.ker (S z)).mpr fun y hy ↦ by
        rw [hkerA, Submodule.mem_bot] at hy; rw [hy, inner_zero_right]
  have hne : A.semiAdjoint T ≠ T.adjoint := fun h ↦ by
    rw [hsemi] at h; have hi := congrArg (fun L : E2 →L[ℂ] E2 ↦ ⟪L e₀, e₀⟫_ℂ) h
    rw [adjoint_inner_left] at hi; dsimp only [S, T] at hi
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right] at hi
    simp only [e₀, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
      mul_one, map_one, map_zero] at hi; norm_num at hi
  have hnot_sa : ¬ IsSelfAdjoint (A.semiAdjoint T ∘L T) := fun hsa ↦ by
    rw [hsemi] at hsa; have hsym := hsa.isSymmetric e₁ e₀
    change ⟪S (T e₁), e₀⟫_ℂ = ⟪e₁, S (T e₀)⟫_ℂ at hsym; dsimp only [S, T] at hsym
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero, finTwoCLM_apply_one,
      finTwoCLM_apply_zero, finTwoCLM_apply_one] at hsym
    simp only [e₀, e₁, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
      add_zero, zero_add, mul_one, map_one, map_zero, map_ofNat] at hsym; norm_num at hsym
  exact ⟨A, T, hA, hT, hne, hnot_sa, isSemiPositive_semiAdjoint_comp_self hA hT⟩

/-- **Hypothesis-sharpness witness on `EuclideanSpace ℂ (Fin 2)`**: for
`A = [[1, 0], [0, 0]]` (`0 ≤ A`) and `T = [[0, 1], [0, 0]]`, `¬ A.IsSemiBounded T`. -/
theorem exists_not_isSemiBounded_finTwo :
    ∃ A T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ ¬ A.IsSemiBounded T := by
  let A := finTwoCLM 1 0 0 0; let T := finTwoCLM 0 1 0 0; let e₁ : E2 := EuclideanSpace.single 1 1
  have hA : 0 ≤ A := by
    rw [nonneg_iff_isPositive, isPositive_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [A]; rw [coe_coe, inner_finTwoCLM_left, inner_finTwoCLM_right]
      simp only [map_mul, map_one, map_zero, zero_mul, add_zero]; ring
    · rw [RCLike.nonneg_iff (K := ℂ)]; dsimp only [A]; rw [inner_finTwoCLM_left]
      have hsq : x 0 * conj (1 * x 0 + 0 * x 1) + x 1 * conj (0 * x 0 + 0 * x 1) =
          ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [← conj_mul_eq_ofReal_norm_sq (x 0)]
        simp only [one_mul, zero_mul, add_zero, map_zero, mul_zero]; ring
      rw [hsq]; exact ⟨sq_nonneg _, RCLike.ofReal_im _⟩
  refine ⟨A, T, hA, ?_⟩; rintro ⟨c, -, hc⟩
  have h0 : A.deformedNorm e₁ = 0 := by simp [deformedNorm_def, A, e₁, inner_finTwoCLM_right]
  have h1 : A.deformedNorm (T e₁) = 1 := by
    simp [deformedNorm_def, A, T, e₁, inner_finTwoCLM_right, finTwoCLM_apply_zero,
      finTwoCLM_apply_one]
  have hle := hc e₁; rw [h0, h1, mul_zero] at hle; linarith
end Witnesses
end ContinuousLinearMap
