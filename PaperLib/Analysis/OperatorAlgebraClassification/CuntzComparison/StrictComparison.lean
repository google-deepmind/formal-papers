module

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.TracialRank
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Matrix Trace Amplification, Strict Comparison, and Separation Witnesses

Defines the unnormalized matrix trace amplification $\tau_n(M) = \sum_{i} \tau(M_{ii})$ on
$\mathrm{M}_n(A)$ (`CStarMatrix (Fin n) (Fin n) A`), Blackadar's strict comparison properties for
projections and positive elements relative to a set $T_1$ of positive linear functionals, proves
that strict comparison of positive elements implies strict comparison of projections, establishes
strict comparison of projections on $\mathrm{M}_k(\mathbb{C})$ relative to the normalized matrix
trace `CStarMatrix.normalizedTrace k`, and constructs `[Nontrivial]` non-projective Cuntz
equivalence and product-algebra strict-comparison failure witnesses.

## Main declarations

- `PositiveLinearMap.matrixTrace`, `PositiveLinearMap.matrixTrace_apply`,
  `PositiveLinearMap.matrixTrace_mul_comm`: unnormalized matrix trace amplification $\tau_n$ and
  traciality preservation.
- `CStarAlgebra.HasStrictComparisonProjections`, `CStarAlgebra.hasStrictComparisonProjections_def`,
  `CStarAlgebra.hasStrictComparisonProjections_iff`, `CStarAlgebra.HasStrictComparisonPositives`,
  `CStarAlgebra.hasStrictComparisonPositives_def`, `CStarAlgebra.hasStrictComparisonPositives_iff`,
  `CStarAlgebra.HasStrictComparisonPositives.hasStrictComparisonProjections`: strict comparison of
  projections and positive elements relative to $T_1$.
- `CStarMatrix.normalizedTrace`, `CStarMatrix.normalizedTrace_def`,
  `CStarMatrix.normalizedTrace_apply`, `CStarMatrix.isTracialState_and_isFaithful_normalizedTrace`,
  `CStarMatrix.hasStrictComparisonProjections_normalizedTrace`: faithful tracial state and strict
  comparison of projections on $\mathrm{M}_k(\mathbb{C})$.
- `CStarMatrix.exists_nonProjective_cuntzEquiv_one_finTwo`,
  `CStarAlgebra.exists_faithful_tracialState_not_strictComparison_prod_finThree`: non-vacuity and
  separation witnesses on $\mathrm{M}_2(\mathbb{C})$ and
  $\mathbb{C} \times \mathrm{M}_3(\mathbb{C})$.

## References

* Jamie Bell, *Nonamenable groups whose reduced group C*-algebras are not pure*,
  arXiv:2609.10653 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

/-! ### Matrix Trace Amplification $\tau_n$ on `CStarMatrix` -/

namespace PositiveLinearMap

section MatrixTrace
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Unnormalized matrix trace $\tau_n(M) = \sum_i \tau(M_{ii})$ on $\mathrm{M}_n(A)$. -/
def matrixTrace (n : ℕ) (τ : A →ₚ[ℂ] ℂ) : CStarMatrix (Fin n) (Fin n) A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun M ↦ ∑ i : Fin n, τ (M i i)
      map_add' := fun M N ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by simp [Finset.mul_sum] } fun M hM ↦ by
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    refine Finset.sum_nonneg fun i _ ↦ τ.map_nonneg ?_; rw [CStarMatrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [CStarMatrix.star_apply]; exact star_mul_self_nonneg (R k i)

/-- Evaluation of `PositiveLinearMap.matrixTrace` as the sum of diagonal entries. -/
@[simp, grind =] lemma matrixTrace_apply (n : ℕ) (τ : A →ₚ[ℂ] ℂ)
    (M : CStarMatrix (Fin n) (Fin n) A) : τ.matrixTrace n M = ∑ i : Fin n, τ (M i i) := rfl

/-- Traciality of `matrixTrace` when $\tau(xy) = \tau(yx)$ on $A$. -/
theorem matrixTrace_mul_comm (n : ℕ) {τ : A →ₚ[ℂ] ℂ} (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (M N : CStarMatrix (Fin n) (Fin n) A) : τ.matrixTrace n (M * N) = τ.matrixTrace n (N * M) := by
  simp only [matrixTrace_apply, CStarMatrix.mul_apply, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hτ (M j i) (N i j)

end MatrixTrace

end PositiveLinearMap

/-! ### Strict Comparison of Projections and Positive Elements -/

namespace CStarAlgebra

section StrictComparison
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (A) in
/-- Strict comparison of projections on $A$ relative to $T_1$. -/
def HasStrictComparisonProjections (T₁ : Set (A →ₚ[ℂ] ℂ)) : Prop :=
  ∀ (n : ℕ) (p q : CStarMatrix (Fin n) (Fin n) A), IsStarProjection p → IsStarProjection q →
    q ≠ 0 → (∀ τ ∈ T₁, (τ.matrixTrace n p).re < (τ.matrixTrace n q).re) →
    StarProjection.MurrayVonNeumannSubequiv p q

/-- Definitional unfolding of `CStarAlgebra.HasStrictComparisonProjections`. -/
lemma hasStrictComparisonProjections_def (T₁ : Set (A →ₚ[ℂ] ℂ)) :
    HasStrictComparisonProjections A T₁ = ∀ (n : ℕ) (p q : CStarMatrix (Fin n) (Fin n) A),
      IsStarProjection p → IsStarProjection q → q ≠ 0 → (∀ τ ∈ T₁,
        (τ.matrixTrace n p).re < (τ.matrixTrace n q).re) →
      StarProjection.MurrayVonNeumannSubequiv p q := rfl

/-- Characterization of `CStarAlgebra.HasStrictComparisonProjections` via matrix traces on
projections. -/
@[grind =] lemma hasStrictComparisonProjections_iff (T₁ : Set (A →ₚ[ℂ] ℂ)) :
    HasStrictComparisonProjections A T₁ ↔ ∀ (n : ℕ) (p q : CStarMatrix (Fin n) (Fin n) A),
      IsStarProjection p → IsStarProjection q → q ≠ 0 →
      (∀ τ ∈ T₁, (τ.matrixTrace n p).re < (τ.matrixTrace n q).re) →
      StarProjection.MurrayVonNeumannSubequiv p q := Iff.rfl

variable (A) in
/-- Strict comparison of positive elements on $A$ relative to $T_1$. -/
def HasStrictComparisonPositives (T₁ : Set (A →ₚ[ℂ] ℂ)) : Prop :=
  ∀ (n : ℕ) (a b : CStarMatrix (Fin n) (Fin n) A), 0 ≤ a → 0 ≤ b → b ≠ 0 →
    (∀ τ ∈ T₁, (τ.matrixTrace n).cuntzRank a < (τ.matrixTrace n).cuntzRank b) → CuntzSubequiv a b

/-- Definitional unfolding of `CStarAlgebra.HasStrictComparisonPositives`. -/
lemma hasStrictComparisonPositives_def (T₁ : Set (A →ₚ[ℂ] ℂ)) : HasStrictComparisonPositives A T₁ =
    ∀ (n : ℕ) (a b : CStarMatrix (Fin n) (Fin n) A), 0 ≤ a → 0 ≤ b → b ≠ 0 →
      (∀ τ ∈ T₁, (τ.matrixTrace n).cuntzRank a < (τ.matrixTrace n).cuntzRank b) →
      CuntzSubequiv a b := rfl

/-- Characterization of `CStarAlgebra.HasStrictComparisonPositives` via matrix Cuntz ranks on
positive elements. -/
@[grind =] lemma hasStrictComparisonPositives_iff (T₁ : Set (A →ₚ[ℂ] ℂ)) :
    HasStrictComparisonPositives A T₁ ↔ ∀ (n : ℕ) (a b : CStarMatrix (Fin n) (Fin n) A), 0 ≤ a →
      0 ≤ b → b ≠ 0 → (∀ τ ∈ T₁, (τ.matrixTrace n).cuntzRank a < (τ.matrixTrace n).cuntzRank b) →
      CuntzSubequiv a b := Iff.rfl

/-- Strict comparison of positive elements implies strict comparison of projections. -/
theorem HasStrictComparisonPositives.hasStrictComparisonProjections
    {T₁ : Set (A →ₚ[ℂ] ℂ)} (h : HasStrictComparisonPositives A T₁) :
    HasStrictComparisonProjections A T₁ := by
  intro n p q hp hq hq0 htr; rw [← cuntzSubequiv_iff_murrayVonNeumannSubequiv hp hq]
  refine h n p q hp.nonneg hq.nonneg hq0 fun τ hτ ↦ ?_
  rw [(τ.matrixTrace n).cuntzRank_of_isStarProjection hp,
    (τ.matrixTrace n).cuntzRank_of_isStarProjection hq]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Complex.le_def.mp ((τ.matrixTrace n).map_nonneg hp.nonneg)).1).mpr (htr τ hτ)

end StrictComparison

end CStarAlgebra

/-! ### Strict Comparison on $\mathrm{M}_k(\mathbb{C})$ and `[Nontrivial]` Separation Witnesses -/

namespace CStarMatrix

section MatrixStrictComparison
open CStarAlgebra

/-- Normalized matrix trace $\tau_k(M) = k^{-1} \mathrm{Tr}(M)$ on $\mathrm{M}_k(\mathbb{C})$. -/
def normalizedTrace (k : ℕ) : CStarMatrix (Fin k) (Fin k) ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
  ((Matrix.normalizedTrace k).toLinearMap.comp
    (ofMatrixStarAlgEquiv.symm : CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] _).toAlgEquiv.toLinearMap)
  fun M hM ↦ (Matrix.normalizedTrace k).map_nonneg <| (map_le_map_iff (ofMatrixStarAlgEquiv
    (n := Fin k) (A := ℂ)) (a := 0) (b := ofMatrix.symm M)).mp
    (by simpa [← ofMatrix_eq_ofMatrixStarAlgEquiv] using hM)

/-- Definitional unfolding of `CStarMatrix.normalizedTrace` via `Matrix.normalizedTrace`. -/
lemma normalizedTrace_def (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    normalizedTrace k M = Matrix.normalizedTrace k (ofMatrix.symm M) := rfl

/-- Explicit evaluation formula $\tau_k(M) = k^{-1} \mathrm{Tr}(M)$ for
`CStarMatrix.normalizedTrace`. -/
@[simp, grind =] lemma normalizedTrace_apply (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    normalizedTrace k M = (k : ℂ)⁻¹ * (ofMatrix.symm M).trace := rfl

/-- For $k \ge 1$ (`[NeZero k]`), `CStarMatrix.normalizedTrace k` is a faithful tracial state. -/
theorem isTracialState_and_isFaithful_normalizedTrace (k : ℕ) [NeZero k] :
    (normalizedTrace k).IsTracialState ∧ (normalizedTrace k).IsFaithful :=
  ⟨⟨(Matrix.isTracialState_normalizedTrace k).map_one,
    fun X Y ↦ (Matrix.isTracialState_normalizedTrace k).map_mul_comm
      (ofMatrix.symm X) (ofMatrix.symm Y)⟩,
   fun X hX ↦ ofMatrix.symm.injective (Matrix.isFaithful_normalizedTrace k (ofMatrix.symm X) hX)⟩

private theorem matrix_murrayVonNeumannSubequiv_of_trace_lt {m : Type*} [Fintype m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (htr : P.trace.re < Q.trace.re) : StarProjection.MurrayVonNeumannSubequiv P Q := by
  obtain ⟨rP, WP, _, hWP_l, hWP_r, hP_tr⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex P hP
  obtain ⟨rQ, WQ, _, hWQ_l, hWQ_r, hQ_tr⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex Q hQ
  have hlt : rP < rQ :=
    Nat.cast_lt.mp (by rwa [hP_tr, hQ_tr, Complex.natCast_re, Complex.natCast_re] at htr)
  let WQ' : Matrix m (Fin rP) ℂ := Matrix.of fun i k ↦ WQ i (Fin.castLE hlt.le k)
  have hWQ'_l : WQ'ᴴ * WQ' = 1 := Matrix.ext fun k l ↦ by
    simpa [WQ', Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun hWQ_l (Fin.castLE hlt.le k)) (Fin.castLE hlt.le l)
  have hWQ'_WQ : WQ'ᴴ * WQ = Matrix.of fun k a ↦ if k.val = a.val then 1 else 0 :=
      Matrix.ext fun k a ↦
    by simpa [WQ', Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun hWQ_l (Fin.castLE hlt.le k)) a
  let R : Matrix m m ℂ := WQ' * WQ'ᴴ; let V : Matrix m m ℂ := WQ' * WPᴴ
  have hR_proj : IsStarProjection R :=
    ⟨by simp [IsIdempotentElem, R, Matrix.mul_assoc, ← Matrix.mul_assoc WQ'ᴴ, hWQ'_l],
     by simp [IsSelfAdjoint, R, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]⟩
  have hRQ : R * Q = R := by
    rw [← hWQ_r]; dsimp [R]; have hmid : (WQ'ᴴ * WQ) * WQᴴ = WQ'ᴴ := Matrix.ext fun k j ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hlt.le k)]
      · simp [WQ', hWQ'_WQ]
      · intro b _ hb; simp [hWQ'_WQ, show k.val ≠ b.val from fun h ↦ hb (Fin.ext h.symm)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc (WQ' * WQ'ᴴ) * (WQ * WQᴴ) = WQ' * ((WQ'ᴴ * WQ) * WQᴴ) := by simp [Matrix.mul_assoc]
      _ = WQ' * WQ'ᴴ := by rw [hmid]
  have hVP : star V * V = P := by
    simp [V, ← hWP_r, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc WQ'ᴴ, hWQ'_l]
  have hVR : V * star V = R := by
    simp [V, R, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc WPᴴ, hWP_l]
  exact ⟨R, hR_proj, StarProjection.projLe_iff.mpr hRQ, ⟨V, hVP, hVR⟩⟩

/-- Strict comparison of projections on $\mathrm{M}_k(\mathbb{C})$ (`[NeZero k]`). -/
theorem hasStrictComparisonProjections_normalizedTrace (k : ℕ) [NeZero k] :
    HasStrictComparisonProjections (CStarMatrix (Fin k) (Fin k) ℂ) {normalizedTrace k} := by
  intro n p q hp hq _ htr
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  let e : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
      Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ :=
    blockNonUnitalStarAlgEquiv.trans ofMatrixStarAlgEquiv.symm
  have htrace_eq (M : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ)) :
      ((normalizedTrace k).matrixTrace n M).re = (k : ℝ)⁻¹ * (e M).trace.re := by
    have hsum : (normalizedTrace k).matrixTrace n M = (k : ℂ)⁻¹ * (e M).trace := by
      simp only [PositiveLinearMap.matrixTrace_apply, normalizedTrace_apply,
        ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]; rfl
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hineq := htr (normalizedTrace k) (Set.mem_singleton _)
  rw [htrace_eq p, htrace_eq q, mul_lt_mul_iff_right₀ (inv_pos.mpr hk_pos)] at hineq
  obtain ⟨R, hR_proj, hR_le, ⟨V, hVP, hVR⟩⟩ :=
    matrix_murrayVonNeumannSubequiv_of_trace_lt (hp.map e) (hq.map e) hineq
  refine ⟨e.symm R, hR_proj.map e.symm, ?_, ⟨e.symm V, ?_, ?_⟩⟩
  · rw [StarProjection.projLe_iff, ← e.symm_apply_apply q, ← map_mul, hR_le.mul_eq]
  · rw [← map_star, ← map_mul, hVP, e.symm_apply_apply]
  · rw [← map_star, ← map_mul, hVR]

/-- Non-vacuity witness on $\mathrm{M}_2(\mathbb{C})$: non-projection $a \sim_{\mathrm{Cu}} 1$. -/
theorem exists_nonProjective_cuntzEquiv_one_finTwo :
    (∃ a : CStarMatrix (Fin 2) (Fin 2) ℂ, 0 ≤ a ∧ ¬ IsStarProjection a ∧ CuntzEquiv a 1) ∧
    ¬ CuntzEquiv (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 := by
  refine ⟨⟨(2 : ℝ) • 1, smul_nonneg zero_le_two zero_le_one, ?_, ?_⟩, ?_⟩
  · intro hproj; have hidem := congrArg (fun M ↦ M 0 0) hproj.isIdempotentElem.eq
    simp [mul_apply, one_apply] at hidem
  · have hnorm : (‖(Real.sqrt 2 : ℂ)‖ ^ 2 : ℝ) = 2 := by
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
    have hc : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
    exact hnorm ▸
      (cuntzEquiv_norm_sq_smul (zero_le_one (α := CStarMatrix (Fin 2) (Fin 2) ℂ)) hc).symm
  · intro h01; have h00 := congrArg (fun M ↦ M 0 0) (cuntzSubequiv_zero_right_iff.mp h01.2)
    simp at h00

end MatrixStrictComparison

end CStarMatrix

namespace CStarAlgebra

section ProdCounterexample

/-- Failure of strict comparison on $\mathbb{C} \times \mathrm{M}_3(\mathbb{C})$. -/
theorem exists_faithful_tracialState_not_strictComparison_prod_finThree :
    ∃ τ : (ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ) →ₚ[ℂ] ℂ, τ.IsTracialState ∧ τ.IsFaithful ∧
      ¬ HasStrictComparisonProjections (ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ) {τ} ∧
      ¬ HasStrictComparisonPositives (ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ) {τ} := by
  have hc1 : (0 : ℂ) ≤ (4 : ℂ)⁻¹ :=
    (show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl) ▸ Complex.zero_le_real.mpr (by positivity)
  have hc2 : (0 : ℂ) ≤ (3 : ℂ) / 4 :=
    (show (3 : ℂ) / 4 = ((0.75 : ℝ) : ℂ) by norm_num) ▸ Complex.zero_le_real.mpr (by norm_num)
  let τ : (ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    ((4 : ℂ)⁻¹ • LinearMap.fst ℂ ℂ (CStarMatrix (Fin 3) (Fin 3) ℂ) +
      ((3 : ℂ) / 4) • ((CStarMatrix.normalizedTrace 3).toLinearMap.comp
        (LinearMap.snd ℂ ℂ (CStarMatrix (Fin 3) (Fin 3) ℂ))))
    fun x hx ↦ add_nonneg (mul_nonneg hc1 (Prod.le_def.mp hx).1)
      (mul_nonneg hc2 ((CStarMatrix.normalizedTrace 3).map_nonneg (Prod.le_def.mp hx).2))
  obtain ⟨htr3, hf3⟩ := CStarMatrix.isTracialState_and_isFaithful_normalizedTrace 3
  have hτ_tr : τ.IsTracialState :=
    ⟨by change (4 : ℂ)⁻¹ * 1 + ((3 : ℂ) / 4) * CStarMatrix.normalizedTrace 3 1 = 1
        rw [htr3.map_one]; ring, fun x y ↦ by
      change (4 : ℂ)⁻¹ * (x.1 * y.1) + ((3 : ℂ) / 4) * CStarMatrix.normalizedTrace 3 (x.2 * y.2) =
        (4 : ℂ)⁻¹ * (y.1 * x.1) + ((3 : ℂ) / 4) * CStarMatrix.normalizedTrace 3 (y.2 * x.2)
      rw [mul_comm x.1 y.1, htr3.map_mul_comm]⟩
  have hτ_faith : τ.IsFaithful := fun x hx ↦ by
    have hn1 := mul_nonneg hc1 (star_mul_self_nonneg x.1)
    have hn2 :=
      mul_nonneg hc2 ((CStarMatrix.normalizedTrace 3).map_nonneg (star_mul_self_nonneg x.2))
    change (4 : ℂ)⁻¹ * (star x.1 * x.1) +
      ((3 : ℂ) / 4) * CStarMatrix.normalizedTrace 3 (star x.2 * x.2) = 0 at hx
    obtain ⟨hz1, hz2⟩ := (add_eq_zero_iff_of_nonneg hn1 hn2).mp hx
    exact Prod.ext (star_mul_self_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left (by norm_num)))
      (hf3 x.2 ((mul_eq_zero.mp hz2).resolve_left (by norm_num)))
  have hnot_proj : ¬ HasStrictComparisonProjections (ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ) {τ} := by
    intro hsc; let p0 : ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ := (1, 0)
    let q0 : ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ :=
      (0, CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1)
    let e1 := CStarMatrix.toOneByOne (Fin 1) ℂ (ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ)
    let P1 := e1 p0; let Q1 := e1 q0; have hp0_proj : IsStarProjection p0 :=
      ⟨Prod.ext (mul_one 1) (mul_zero 0), Prod.ext (@star_one ℂ _ _) (@star_zero _ _ _)⟩
    have hq0_proj : IsStarProjection q0 := ⟨Prod.ext (mul_zero 0) (by
        change (CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1) *
          (CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1) =
          CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1
        simp [add_mul, mul_add, CStarMatrix.stdBasis_mul]), Prod.ext (@star_zero ℂ _ _) (by
        change star (CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1) =
          CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1; simp [star_add])⟩
    have hQ1_ne : Q1 ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun M ↦ M.2 0 0) (congrArg e1.symm h0); simp [Q1, q0] at h00
    have htr_lt : ∀ φ ∈ ({τ} : Set ((ℂ × CStarMatrix (Fin 3) (Fin 3) ℂ) →ₚ[ℂ] ℂ)),
        (φ.matrixTrace 1 P1).re < (φ.matrixTrace 1 Q1).re := fun φ hφ ↦ by
      rw [Set.mem_singleton_iff.mp hφ]; have hp_tr : (τ.matrixTrace 1 P1).re = 1 / 4 := by
        simp only [PositiveLinearMap.matrixTrace_apply, Fin.sum_univ_one]
        change ((4 : ℂ)⁻¹ * (1 : ℂ) + ((3 : ℂ) / 4) * CStarMatrix.normalizedTrace 3 0).re = 1 / 4
        rw [map_zero, mul_zero, add_zero, mul_one]; norm_num
      have hq_tr : (τ.matrixTrace 1 Q1).re = 1 / 2 := by
        simp only [PositiveLinearMap.matrixTrace_apply, Fin.sum_univ_one]
        change ((4 : ℂ)⁻¹ * 0 + ((3 : ℂ) / 4) * CStarMatrix.normalizedTrace 3 _).re = 1 / 2
        simp [CStarMatrix.normalizedTrace_apply, Matrix.trace, Fin.sum_univ_three]; norm_num
      rw [hp_tr, hq_tr]; norm_num
    obtain ⟨R, _, hRQ, ⟨V, hVP, hVR⟩⟩ :=
      hsc 1 P1 Q1 (hp0_proj.map e1.toStarAlgHom) (hq0_proj.map e1.toStarAlgHom) hQ1_ne htr_lt
    have hr1 : (R 0 0).1 = 0 := by
      simpa [CStarMatrix.mul_apply, show Q1 0 0 = q0 from rfl, q0, Prod.fst_mul] using
        (congrArg (fun M ↦ (M 0 0).1) hRQ.mul_eq).symm
    have hv1 : star (V 0 0).1 * (V 0 0).1 = 1 := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, show P1 0 0 = p0 from rfl, p0] using
        congrArg (fun M ↦ (M 0 0).1) hVP
    have hv2 : star (V 0 0).1 * (V 0 0).1 = 0 := mul_comm (V 0 0).1 (star (V 0 0).1) ▸ by
      simpa [hr1, CStarMatrix.mul_apply, CStarMatrix.star_apply] using
        congrArg (fun M ↦ (M 0 0).1) hVR
    exact one_ne_zero (hv1.symm.trans hv2)
  exact ⟨τ, hτ_tr, hτ_faith, hnot_proj, fun hpos ↦ hnot_proj hpos.hasStrictComparisonProjections⟩

end ProdCounterexample

end CStarAlgebra
