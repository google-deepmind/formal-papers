module

public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Continuous Homogeneous Polynomials and Absolutely `(q, r)`-Summing Polynomials

Banach-space theory (proved under standard Lean axioms) of continuous `m`-homogeneous
polynomials between normed spaces and
their `(q, r)`-summing theory: `PaperLib.ContinuousHomogeneousPoly 𝕜 m E F` with its sup-norm,
closed-unit-ball supremum formula over `ℝ` or `ℂ`, Mazur--Orlicz polarization and completeness,
rank-one monomials `ofFunctional`, `finiteTypeSubmodule`, `approximableSubmodule`, the extended
`(q, r)`-summing gauge `qpSummingENorm` and predicate `IsQPSumming`, the Baire-category uniform
bound on `approximableSubmodule`, the finite-factorization polynomial cotype theorem, and a
concrete `[Nontrivial]` witness on `ℝ`.

## Main declarations

- `PaperLib.ContinuousHomogeneousPoly`, `ofMultilinear`, `norm_def`, `le_norm_mul_pow`,
  `norm_le_iff`, `norm_eq_sSup_closedBall`, `ofFunctional`, `norm_ofFunctional`,
  `finiteTypeSubmodule`, `approximableSubmodule`.
- `polarize`, `polarize_apply`, `polarize_diag`, `norm_polarize_le`, `instCompleteSpace`,
  `instCompleteSpaceApproximableSubmodule`.
- `qpSummingENorm`, `qpSummingENorm_def`, `qpSummingENorm_le_ofReal_iff`, `IsQPSumming`,
  `isQPSumming_def`, `isQPSumming_iff`, `qpSummingENorm_zero`, `qpSummingENorm_smul`,
  `qpSummingENorm_add_le_const`, `lowerSemicontinuous_qpSummingENorm`,
  `IsQPSumming.le_mul_of_ne_zero`.
- `exists_qpSummingENorm_le_mul_norm_of_approximable`,
  `exists_id_summing_of_finitelyFactorsLpInfty`, `isQPSumming_quadraticReal`.
-/

noncomputable section

open Filter Finset Metric
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib

/-! ### Part 1: Continuous `m`-homogeneous polynomials -/

/-- A continuous `m`-homogeneous polynomial from `E` to `F` over `𝕜`, bundled as a map `E → F`
represented on the diagonal by a continuous `m`-multilinear map. -/
public structure ContinuousHomogeneousPoly (𝕜 : Type*) (m : ℕ) (E F : Type*)
    [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] where
  /-- The underlying map `E → F`. -/
  toFun : E → F
  /-- Existence of a continuous `m`-multilinear map whose diagonal is `toFun`. -/
  exists_multilinear :
    ∃ A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F, ∀ x : E, toFun x = A (fun _ ↦ x)

namespace ContinuousHomogeneousPoly

section Basic

variable {𝕜 E F : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `FunLike` instance for continuous `m`-homogeneous polynomials. -/
public instance : FunLike (ContinuousHomogeneousPoly 𝕜 m E F) E F where
  coe := toFun
  coe_injective P Q h := by cases P; cases Q; congr

/-- Extensionality for continuous `m`-homogeneous polynomials. -/
@[ext]
public theorem ext {P Q : ContinuousHomogeneousPoly 𝕜 m E F} (h : ∀ x, P x = Q x) : P = Q :=
  DFunLike.ext P Q h

/-- The continuous `m`-homogeneous polynomial obtained by restricting a continuous `m`-multilinear
map to the diagonal. -/
public def ofMultilinear (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    ContinuousHomogeneousPoly 𝕜 m E F := ⟨fun x ↦ A (fun _ ↦ x), ⟨A, fun _ ↦ rfl⟩⟩

@[simp]
public theorem ofMultilinear_apply (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) :
    ofMultilinear A x = A (fun _ ↦ x) := (rfl)

/-- Zero continuous `m`-homogeneous polynomial. -/
public instance : Zero (ContinuousHomogeneousPoly 𝕜 m E F) := ⟨⟨0, ⟨0, fun _ ↦ rfl⟩⟩⟩

/-- Pointwise addition of continuous `m`-homogeneous polynomials. -/
public instance : Add (ContinuousHomogeneousPoly 𝕜 m E F) :=
  ⟨fun P Q ↦ ⟨fun x ↦ P x + Q x, let ⟨A, hA⟩ := P.exists_multilinear
    let ⟨B, hB⟩ := Q.exists_multilinear
    ⟨A + B, fun x ↦ by change P.toFun x + Q.toFun x = _; simp [hA, hB]⟩⟩⟩

/-- Pointwise negation of a continuous `m`-homogeneous polynomial. -/
public instance : Neg (ContinuousHomogeneousPoly 𝕜 m E F) :=
  ⟨fun P ↦ ⟨fun x ↦ -P x, let ⟨A, hA⟩ := P.exists_multilinear
    ⟨-A, fun x ↦ by change -P.toFun x = _; simp [hA]⟩⟩⟩

/-- Pointwise subtraction of continuous `m`-homogeneous polynomials. -/
public instance : Sub (ContinuousHomogeneousPoly 𝕜 m E F) :=
  ⟨fun P Q ↦ ⟨fun x ↦ P x - Q x, let ⟨A, hA⟩ := P.exists_multilinear
    let ⟨B, hB⟩ := Q.exists_multilinear
    ⟨A - B, fun x ↦ by change P.toFun x - Q.toFun x = _; simp [hA, hB]⟩⟩⟩

/-- Natural-number scalar multiplication on continuous `m`-homogeneous polynomials. -/
public instance : SMul ℕ (ContinuousHomogeneousPoly 𝕜 m E F) :=
  ⟨fun n P ↦ ⟨fun x ↦ n • P x, let ⟨A, hA⟩ := P.exists_multilinear
    ⟨n • A, fun x ↦ by change n • P.toFun x = _; simp [hA]⟩⟩⟩

/-- Integer scalar multiplication on continuous `m`-homogeneous polynomials. -/
public instance : SMul ℤ (ContinuousHomogeneousPoly 𝕜 m E F) :=
  ⟨fun n P ↦ ⟨fun x ↦ n • P x, let ⟨A, hA⟩ := P.exists_multilinear
    ⟨n • A, fun x ↦ by change n • P.toFun x = _; simp [hA]⟩⟩⟩

/-- Scalar multiplication by `𝕜` on continuous `m`-homogeneous polynomials. -/
public instance : SMul 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F) :=
  ⟨fun c P ↦ ⟨fun x ↦ c • P x, let ⟨A, hA⟩ := P.exists_multilinear
    ⟨c • A, fun x ↦ by change c • P.toFun x = _; simp [hA]⟩⟩⟩

/-- Additive commutative group structure on continuous `m`-homogeneous polynomials. -/
public instance : AddCommGroup (ContinuousHomogeneousPoly 𝕜 m E F) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `𝕜`-module structure on continuous `m`-homogeneous polynomials. -/
public instance : Module 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F) :=
  DFunLike.coe_injective.module 𝕜
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp] public theorem zero_apply (x : E) : (0 : ContinuousHomogeneousPoly 𝕜 m E F) x = 0 := (rfl)

@[simp] public theorem add_apply (P Q : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    (P + Q) x = P x + Q x := (rfl)

@[simp] public theorem neg_apply (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    (-P) x = -P x := (rfl)

@[simp] public theorem sub_apply (P Q : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    (P - Q) x = P x - Q x := (rfl)

@[simp] public theorem smul_apply (c : 𝕜) (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    (c • P) x = c • P x := (rfl)

@[simp]
public theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ContinuousHomogeneousPoly 𝕜 m E F)
    (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Homogeneity of degree `m`: `P (c • x) = c ^ m • P x`. -/
public theorem map_smul (P : ContinuousHomogeneousPoly 𝕜 m E F) (c : 𝕜) (x : E) :
    P (c • x) = c ^ m • P x := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  change P.toFun (c • x) = c ^ m • P.toFun x; rw [hA, hA]
  simpa [Finset.prod_const] using A.map_smul_univ (fun _ : Fin m ↦ c) (fun _ ↦ x)

/-- Every continuous `m`-homogeneous polynomial with `m ≥ 1` vanishes at `0`. -/
public theorem map_zero (hm : 0 < m) (P : ContinuousHomogeneousPoly 𝕜 m E F) : P 0 = 0 := by
  simpa only [zero_smul, zero_pow hm.ne'] using P.map_smul 0 0

/-- Every continuous `m`-homogeneous polynomial is continuous. -/
public theorem continuous (P : ContinuousHomogeneousPoly 𝕜 m E F) : Continuous P := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  rw [show (P : E → F) = fun x ↦ A (fun _ ↦ x) from funext hA]
  exact A.cont.comp (continuous_pi fun _ ↦ continuous_id)

private lemma opNorm_mem (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    0 ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m} ∧
      ∀ x : E, ‖P x‖ ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m} * ‖x‖ ^ m := by
  obtain ⟨A, hA⟩ := P.exists_multilinear
  have hne : {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m}.Nonempty :=
    ⟨‖A‖, norm_nonneg A, fun x ↦ by
      change ‖P.toFun x‖ ≤ _; simpa [hA, Finset.prod_const] using A.le_opNorm (fun _ : Fin m ↦ x)⟩
  have hclosed : IsClosed {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m} := by
    rw [show {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m} =
        Set.Ici 0 ∩ ⋂ x : E, {C : ℝ | ‖P x‖ ≤ C * ‖x‖ ^ m} by ext; simp]
    exact isClosed_Ici.inter (isClosed_iInter fun x ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hclosed.csInf_mem hne ⟨0, fun _ hc ↦ hc.1⟩

private lemma opNorm_le_iff' {P : ContinuousHomogeneousPoly 𝕜 m E F} {C : ℝ} (hC : 0 ≤ C) :
    sInf {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖P x‖ ≤ c * ‖x‖ ^ m} ≤ C ↔
      ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m :=
  ⟨fun h x ↦ ((opNorm_mem P).2 x).trans
      (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)),
    fun h ↦ csInf_le ⟨0, fun _ hc ↦ hc.1⟩ ⟨hC, h⟩⟩

/-- The polynomial sup-seminorm `P ↦ sInf {C ≥ 0 | ∀ x, ‖P x‖ ≤ C * ‖x‖ ^ m}`. -/
public protected def seminorm : Seminorm 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F) :=
  Seminorm.ofSMulLE (fun P ↦ sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m})
    (le_antisymm ((opNorm_le_iff' le_rfl).2 fun x ↦ by simp) (opNorm_mem 0).1)
    (fun P Q ↦ (opNorm_le_iff' (add_nonneg (opNorm_mem P).1 (opNorm_mem Q).1)).2 fun x ↦
      (norm_add_le (P x) (Q x)).trans
        ((add_le_add ((opNorm_mem P).2 x) ((opNorm_mem Q).2 x)).trans_eq (add_mul _ _ _).symm))
    (fun c P ↦ (opNorm_le_iff' (mul_nonneg (norm_nonneg c) (opNorm_mem P).1)).2 fun x ↦
      (norm_smul c (P x)).trans_le
        ((mul_le_mul_of_nonneg_left ((opNorm_mem P).2 x) (norm_nonneg c)).trans_eq
          (mul_assoc _ _ _).symm))

/-- Seminormed additive commutative group structure on continuous `m`-homogeneous polynomials. -/
public instance : SeminormedAddCommGroup (ContinuousHomogeneousPoly 𝕜 m E F) :=
  (ContinuousHomogeneousPoly.seminorm (𝕜 := 𝕜) (m := m) (E := E) (F := F)).toSeminormedAddCommGroup

/-- `NormedSpace` structure on continuous `m`-homogeneous polynomials. -/
public instance : NormedSpace 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F) where
  norm_smul_le c P :=
    (map_smul_eq_mul (ContinuousHomogeneousPoly.seminorm (𝕜 := 𝕜) (m := m) (E := E) (F := F))
      c P).le

/-- Defining infimum formula for the norm of a continuous `m`-homogeneous polynomial. -/
public theorem norm_def (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    ‖P‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m} := (rfl)

/-- Fundamental polynomial norm bound `‖P x‖ ≤ ‖P‖ * ‖x‖ ^ m`. -/
public theorem le_norm_mul_pow (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    ‖P x‖ ≤ ‖P‖ * ‖x‖ ^ m := (opNorm_mem P).2 x

/-- Characterization of `‖P‖ ≤ C` for `0 ≤ C`. -/
public theorem norm_le_iff {P : ContinuousHomogeneousPoly 𝕜 m E F} {C : ℝ} (hC : 0 ≤ C) :
    ‖P‖ ≤ C ↔ ∀ x : E, ‖P x‖ ≤ C * ‖x‖ ^ m := opNorm_le_iff' hC

/-- The polynomial norm of the diagonal of `A` is bounded by the multilinear operator norm `‖A‖`. -/
public theorem norm_ofMultilinear_le (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    ‖ofMultilinear A‖ ≤ ‖A‖ :=
  (norm_le_iff (norm_nonneg A)).2 fun x ↦ by
    simpa [Finset.prod_const] using A.le_opNorm (fun _ : Fin m ↦ x)

/-- Evaluation at a fixed vector `x : E` is a continuous map on `ContinuousHomogeneousPoly 𝕜 m E F`.
-/
public theorem continuous_eval (x : E) :
    Continuous (fun P : ContinuousHomogeneousPoly 𝕜 m E F ↦ P x) := by
  refine Metric.continuous_iff.2 fun P ε hε ↦ ?_
  by_cases hx : ‖x‖ ^ m = 0
  · refine ⟨1, one_pos, fun Q _ ↦ ?_⟩
    rw [dist_eq_norm]
    exact (by simpa [sub_apply, hx] using le_norm_mul_pow (Q - P) x : ‖Q x - P x‖ ≤ 0).trans_lt hε
  · have hx_pos : 0 < ‖x‖ ^ m := lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm hx)
    refine ⟨ε / ‖x‖ ^ m, div_pos hε hx_pos, fun Q hQ ↦ ?_⟩
    rw [dist_eq_norm] at hQ ⊢
    exact (le_norm_mul_pow (Q - P) x).trans_lt
      ((mul_lt_mul_of_pos_right hQ hx_pos).trans_eq (div_mul_cancel₀ ε hx))

/-- Rank-one monomial `x ↦ (φ x) ^ m • y` associated with a continuous linear functional `φ` and a
target vector `y`. -/
public def ofFunctional (m : ℕ) (φ : StrongDual 𝕜 E) (y : F) :
    ContinuousHomogeneousPoly 𝕜 m E F :=
  ofMultilinear
    (((ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜).compContinuousLinearMap
      fun _ ↦ φ).smulRight y)

@[simp]
public theorem ofFunctional_apply (m : ℕ) (φ : StrongDual 𝕜 E) (y : F) (x : E) :
    ofFunctional m φ y x = (φ x) ^ m • y := by simp [ofFunctional, Finset.prod_const]

/-- Exact norm formula `‖ofFunctional m φ y‖ = ‖φ‖ ^ m * ‖y‖` for every `m : ℕ`. -/
public theorem norm_ofFunctional (m : ℕ) (φ : StrongDual 𝕜 E) (y : F) :
    ‖ofFunctional m φ y‖ = ‖φ‖ ^ m * ‖y‖ := by
  refine le_antisymm
    ((norm_le_iff (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))).2 fun x ↦ by
      rw [ofFunctional_apply, norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm x) m)
        (norm_nonneg y)).trans_eq (by rw [mul_pow]; ring)) ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using le_norm_mul_pow (ofFunctional 0 φ y) 0
  · by_cases hy : ‖y‖ = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      set C : ℝ := (‖ofFunctional m φ y‖ / ‖y‖) ^ (1 / (m : ℝ))
      have hC_nn : 0 ≤ C := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hy_pos.le) _
      have hC_pow : C ^ m = ‖ofFunctional m φ y‖ / ‖y‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hy_pos.le),
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hφ_le : ‖φ‖ ≤ C := φ.opNorm_le_bound hC_nn fun x ↦
        le_of_pow_le_pow_left₀ hm0 (mul_nonneg hC_nn (norm_nonneg _)) <| by
          rw [mul_pow, hC_pow, div_mul_eq_mul_div, le_div_iff₀ hy_pos]
          simpa [ofFunctional_apply, norm_smul, norm_pow] using
            le_norm_mul_pow (ofFunctional m φ y) x
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hφ_le m)
        hy_pos.le).trans_eq (by rw [hC_pow, div_mul_cancel₀ _ hy])

end Basic

section Submodules

variable (𝕜 : Type*) (m : ℕ) (E F : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The submodule of finite-type continuous `m`-homogeneous polynomials, spanned by rank-one
monomials `x ↦ (φ x) ^ m • y`. -/
public def finiteTypeSubmodule : Submodule 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F) :=
  Submodule.span 𝕜 {P | ∃ (φ : StrongDual 𝕜 E) (y : F), P = ofFunctional m φ y}

/-- The closed submodule of approximable continuous `m`-homogeneous polynomials, defined as the
norm closure of `finiteTypeSubmodule`. -/
public def approximableSubmodule : Submodule 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F) :=
  (finiteTypeSubmodule 𝕜 m E F).topologicalClosure

variable {𝕜 m E F}

/-- Every rank-one monomial belongs to `finiteTypeSubmodule`. -/
public theorem ofFunctional_mem_finiteTypeSubmodule (φ : StrongDual 𝕜 E) (y : F) :
    ofFunctional m φ y ∈ finiteTypeSubmodule 𝕜 m E F := Submodule.subset_span ⟨φ, y, rfl⟩

/-- Every finite-type polynomial is approximable. -/
public theorem finiteTypeSubmodule_le_approximableSubmodule :
    finiteTypeSubmodule 𝕜 m E F ≤ approximableSubmodule 𝕜 m E F := Submodule.le_topologicalClosure _

/-- Every rank-one monomial belongs to `approximableSubmodule`. -/
public theorem ofFunctional_mem_approximableSubmodule (φ : StrongDual 𝕜 E) (y : F) :
    ofFunctional m φ y ∈ approximableSubmodule 𝕜 m E F :=
  finiteTypeSubmodule_le_approximableSubmodule (ofFunctional_mem_finiteTypeSubmodule φ y)

/-- `approximableSubmodule` is topologically closed. -/
public theorem isClosed_approximableSubmodule :
    IsClosed (approximableSubmodule 𝕜 m E F : Set (ContinuousHomogeneousPoly 𝕜 m E F)) :=
  Submodule.isClosed_topologicalClosure _

end Submodules

section NormedCodomain

variable {𝕜 E F : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- When `F` is a normed space, continuous `m`-homogeneous polynomials form a `NormedAddCommGroup`.
-/
public instance : NormedAddCommGroup (ContinuousHomogeneousPoly 𝕜 m E F) :=
  NormedAddCommGroup.ofSeparation fun P hP ↦ ext fun x ↦
    norm_eq_zero.1 (le_antisymm (by simpa [hP] using le_norm_mul_pow P x) (norm_nonneg _))

end NormedCodomain

/-! ### Part 2: Supremum norm on the unit ball, Mazur--Orlicz polarization, and completeness -/

section RCLikeAndPolarization

variable {𝕜 E F : Type*} {m : ℕ} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `ℝ` or `ℂ`, the polynomial norm equals the supremum of `‖P x‖` over the closed unit ball.
-/
public theorem norm_eq_sSup_closedBall (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    ‖P‖ = sSup ((fun x : E ↦ ‖P x‖) '' Metric.closedBall 0 1) := by
  have hub : ∀ y ∈ (fun x : E ↦ ‖P x‖) '' Metric.closedBall 0 1, y ≤ ‖P‖ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_norm_mul_pow P x).trans (mul_le_of_le_one_right (norm_nonneg P)
      (pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)))
  have hbdd : BddAbove ((fun x : E ↦ ‖P x‖) '' Metric.closedBall 0 1) := ⟨‖P‖, hub⟩
  set S := sSup ((fun x : E ↦ ‖P x‖) '' Metric.closedBall 0 1)
  have hS_nn : 0 ≤ S :=
    (norm_nonneg (P 0)).trans (le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  refine le_antisymm ((norm_le_iff hS_nn).2 fun x ↦ ?_)
    (csSup_le ⟨‖P 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ hub)
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨A, hA⟩ := P.exists_multilinear
    have hP0 : P x = P 0 := by
      change P.toFun x = P.toFun 0; rw [hA x, hA 0]; congr 1; ext i; exact Fin.elim0 i
    rw [pow_zero, mul_one, hP0]
    exact le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  · by_cases hx : ‖x‖ = 0
    · exact (by simpa [hx, zero_pow hm0] using le_norm_mul_pow P x : ‖P x‖ ≤ 0).trans
        (mul_nonneg hS_nn (pow_nonneg (norm_nonneg _) _))
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      set c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
      have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
      have hle : ‖P (c • x)‖ ≤ S := le_csSup hbdd ⟨c • x,
        mem_closedBall_zero_iff.2 (by rw [norm_smul, hc, inv_mul_cancel₀ hx]), rfl⟩
      rw [P.map_smul, norm_smul, norm_pow, hc, inv_pow] at hle
      exact ((inv_mul_le_iff₀ (pow_pos hx_pos m)).1 hle).trans_eq (mul_comm _ _)

private lemma norm_units_cast (u : ℤˣ) : ‖((u : ℤ) : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma rademacher_orthogonality (σ : Fin m → Fin m) :
    (∑ ε : Fin m → ℤˣ, (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) * (∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜))) =
      if Function.Bijective σ then (2 : 𝕜) ^ m else 0 := by
  split_ifs with hσ
  · have hprod (ε : Fin m → ℤˣ) :
        (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) * (∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜)) = 1 := by
      have h1 : ∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜) = ∏ j : Fin m, ((ε j : ℤ) : 𝕜) :=
        Equiv.prod_comp (Equiv.ofBijective σ hσ) (fun j ↦ ((ε j : ℤ) : 𝕜))
      rw [h1, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
    simp [hprod, Fintype.card_fin]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, ∀ i : Fin m, σ i ≠ j₀ := by
      simpa [Function.Surjective] using fun hs ↦ hσ ⟨Finite.injective_iff_surjective.2 hs, hs⟩
    let τ : (Fin m → ℤˣ) ≃ (Fin m → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε j₀ (-ε j₀)
        invFun := fun ε ↦ Function.update ε j₀ (-ε j₀)
        left_inv := fun ε ↦ by ext j; by_cases h : j = j₀ <;> simp [h]
        right_inv := fun ε ↦ by ext j; by_cases h : j = j₀ <;> simp [h] }
    let f : (Fin m → ℤˣ) → 𝕜 :=
      fun ε ↦ (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) * (∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜))
    have hflip (ε : Fin m → ℤˣ) : f (τ ε) = -f ε := by
      have h2 : ∏ i : Fin m, ((τ ε (σ i) : ℤ) : 𝕜) = ∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [τ, Function.update_of_ne (hj₀ i)]
      have hrest : ∏ j ∈ Finset.univ.erase j₀, ((τ ε j : ℤ) : 𝕜) =
          ∏ j ∈ Finset.univ.erase j₀, ((ε j : ℤ) : 𝕜) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [τ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h1 : ∏ j : Fin m, ((τ ε j : ℤ) : 𝕜) = -(∏ j : Fin m, ((ε j : ℤ) : 𝕜)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hrest]; simp [τ]
      simp [f, h1, h2]
    have hS : ∑ ε, f ε = -(∑ ε, f ε) := (Equiv.sum_comp τ f).symm.trans
      ((Finset.sum_congr rfl fun ε _ ↦ hflip ε).trans (Finset.sum_neg_distrib f))
    exact (mul_eq_zero.1 (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 hS)).resolve_left
      two_ne_zero

private lemma mazur_orlicz_identity
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : Fin m → E) :
    (((2 : 𝕜) ^ m * (m.factorial : 𝕜))⁻¹ •
      ∑ ε : Fin m → ℤˣ,
        (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) • A (fun _ ↦ ∑ j : Fin m, ((ε j : ℤ) : 𝕜) • x j)) =
      ((m.factorial : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin m), A.domDomCongr σ x) := by
  have hexp (ε : Fin m → ℤˣ) :
      A (fun _ : Fin m ↦ ∑ j : Fin m, ((ε j : ℤ) : 𝕜) • x j) =
        ∑ σ : Fin m → Fin m, (∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜)) • A (x ∘ σ) := by
    have h1 := A.toMultilinearMap.map_sum_finset (fun _ j ↦ ((ε j : ℤ) : 𝕜) • x j)
      (fun _ : Fin m ↦ Finset.univ)
    rw [Fintype.piFinset_univ] at h1
    exact h1.trans (Finset.sum_congr rfl fun σ _ ↦ by
      simpa [Function.comp_def] using A.map_smul_univ (fun i : Fin m ↦ ((ε (σ i) : ℤ) : 𝕜)) (x ∘ σ))
  have hsum : (∑ ε : Fin m → ℤˣ, (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) •
        A (fun _ ↦ ∑ j : Fin m, ((ε j : ℤ) : 𝕜) • x j)) =
      (2 : 𝕜) ^ m • ∑ σ : Equiv.Perm (Fin m), A.domDomCongr σ x := by
    calc _ = ∑ ε : Fin m → ℤˣ, ∑ σ : Fin m → Fin m,
            ((∏ j : Fin m, ((ε j : ℤ) : 𝕜)) * (∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜))) • A (x ∘ σ) :=
          Finset.sum_congr rfl fun ε _ ↦ by
            rw [hexp ε, Finset.smul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [smul_smul]
      _ = ∑ σ : Fin m → Fin m, (∑ ε : Fin m → ℤˣ,
            (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) * (∏ i : Fin m, ((ε (σ i) : ℤ) : 𝕜))) • A (x ∘ σ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_smul.symm
      _ = ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin m ↦ Function.Bijective σ),
            (2 : 𝕜) ^ m • A (x ∘ σ) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun σ _ ↦ by rw [rademacher_orthogonality]; split_ifs <;> simp
      _ = (2 : 𝕜) ^ m • ∑ σ : Equiv.Perm (Fin m), A.domDomCongr σ x := by
          rw [Finset.smul_sum]; symm
          exact Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ (σ : Fin m → Fin m))
            (fun σ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩)
            (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
            (fun σ hσ ↦ ⟨Equiv.ofBijective σ (Finset.mem_filter.1 hσ).2, Finset.mem_univ _, rfl⟩)
            (fun σ _ ↦ by simp [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def])
  rw [hsum, smul_smul]; congr 1
  have h2m : (2 : 𝕜) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [h2m]

/-- The Mazur--Orlicz polarization of a continuous `m`-homogeneous polynomial over `ℝ` or `ℂ`:
a symmetric continuous `m`-multilinear map whose diagonal recovers `P`. -/
public def polarize (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F :=
  ((m.factorial : 𝕜)⁻¹) •
    ∑ σ : Equiv.Perm (Fin m), (Classical.choose P.exists_multilinear).domDomCongr σ

/-- Mazur--Orlicz polarization formula for `polarize P` in terms of `P` alone. -/
public theorem polarize_apply (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : Fin m → E) :
    polarize P x = ((2 : 𝕜) ^ m * (m.factorial : 𝕜))⁻¹ • ∑ ε : Fin m → ℤˣ,
      (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) • P (∑ j : Fin m, ((ε j : ℤ) : 𝕜) • x j) := by
  have hA := Classical.choose_spec P.exists_multilinear
  have heq : (∑ ε : Fin m → ℤˣ, (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) •
        P (∑ j : Fin m, ((ε j : ℤ) : 𝕜) • x j)) =
      ∑ ε : Fin m → ℤˣ, (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) •
        (Classical.choose P.exists_multilinear) (fun _ ↦ ∑ j : Fin m, ((ε j : ℤ) : 𝕜) • x j) :=
    Finset.sum_congr rfl fun ε _ ↦ by change (∏ j, ((ε j : ℤ) : 𝕜)) • P.toFun _ = _; rw [hA]
  rw [heq, mazur_orlicz_identity (Classical.choose P.exists_multilinear) x]; simp [polarize]

/-- The diagonal of `polarize P` equals `P`. -/
public theorem polarize_diag (P : ContinuousHomogeneousPoly 𝕜 m E F) (x : E) :
    polarize P (fun _ ↦ x) = P x := by
  have hA := Classical.choose_spec P.exists_multilinear
  have hfact : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  simp only [polarize, _root_.smul_apply, _root_.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [Finset.sum_congr rfl fun _ _ ↦ (hA x).symm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ hfact, one_smul]
  rfl

/-- Polarization preserves subtraction. -/
public theorem polarize_sub (P Q : ContinuousHomogeneousPoly 𝕜 m E F) :
    polarize (P - Q) = polarize P - polarize Q := by
  ext x; simp only [polarize_apply, _root_.sub_apply, sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- **Polarization norm inequality**: `‖polarize P‖ ≤ (m ^ m / m!) * ‖P‖`. -/
public theorem norm_polarize_le (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    ‖polarize P‖ ≤ ((m : ℝ) ^ m / (m.factorial : ℝ)) * ‖P‖ := by
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hcoeff_nn : 0 ≤ ((m : ℝ) ^ m / (m.factorial : ℝ)) * ‖P‖ := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hcoeff_nn fun x ↦ ?_
  by_cases h0 : ∃ j : Fin m, ‖x j‖ = 0
  · obtain ⟨j, hj⟩ := h0
    have hz : ‖polarize P x‖ = 0 :=
      (polarize P).toMultilinearMap.norm_map_coord_zero (polarize P).cont hj
    rw [hz]; exact mul_nonneg hcoeff_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · push Not at h0
    let y : Fin m → E := fun j ↦ ((‖x j‖⁻¹ : ℝ) : 𝕜) • x j
    have hy_norm (j : Fin m) : ‖y j‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ (h0 j)]
    have hx_eq : x = fun j ↦ ((‖x j‖ : ℝ) : 𝕜) • y j := funext fun j ↦ by
      simp only [y, smul_smul]
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (h0 j), RCLike.ofReal_one, one_smul]
    have hpy : ‖polarize P y‖ ≤ ((m : ℝ) ^ m / (m.factorial : ℝ)) * ‖P‖ := by
      rw [polarize_apply, norm_smul, norm_inv, norm_mul, norm_pow, RCLike.norm_ofNat,
        RCLike.norm_natCast]
      have hterm (ε : Fin m → ℤˣ) :
          ‖(∏ j : Fin m, ((ε j : ℤ) : 𝕜)) • P (∑ j : Fin m, ((ε j : ℤ) : 𝕜) • y j)‖ ≤
            ‖P‖ * (m : ℝ) ^ m := by
        have hpn : ‖∏ j : Fin m, ((ε j : ℤ) : 𝕜)‖ = 1 := by
          rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ norm_units_cast (ε j)
        have hy_sum : ‖∑ j : Fin m, ((ε j : ℤ) : 𝕜) • y j‖ ≤ (m : ℝ) :=
          (norm_sum_le _ _).trans_eq <| (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
            rw [norm_smul, norm_units_cast, hy_norm j, one_mul]).trans (by simp)
        rw [norm_smul, hpn, one_mul]
        exact (le_norm_mul_pow P _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_sum m) (norm_nonneg P))
      have hsum_le : ‖∑ ε : Fin m → ℤˣ, (∏ j : Fin m, ((ε j : ℤ) : 𝕜)) •
            P (∑ j : Fin m, ((ε j : ℤ) : 𝕜) • y j)‖ ≤ (2 : ℝ) ^ m * (‖P‖ * (m : ℝ) ^ m) :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun ε _ ↦ hterm ε).trans_eq (by simp [Fintype.card_fin]))
      refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
      have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp [h2m, hfact_pos.ne']
    have hmap : polarize P x = (∏ j : Fin m, ((‖x j‖ : ℝ) : 𝕜)) • polarize P y := by
      conv_lhs => rw [hx_eq]
      exact (polarize P).map_smul_univ (fun j : Fin m ↦ ((‖x j‖ : ℝ) : 𝕜)) y
    rw [hmap, norm_smul, norm_prod]
    simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hpy (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
      (mul_comm _ _)

/-- **Completeness of the Banach space of continuous `m`-homogeneous polynomials**: over `ℝ` or `ℂ`,
if `F` is complete, then `ContinuousHomogeneousPoly 𝕜 m E F` is complete. -/
public instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (ContinuousHomogeneousPoly 𝕜 m E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  set C : ℝ≥0 := ⟨(m : ℝ) ^ m / (m.factorial : ℝ), by positivity⟩
  have hlip : LipschitzWith C (polarize (𝕜 := 𝕜) (m := m) (E := E) (F := F)) :=
    LipschitzWith.of_dist_le_mul fun P Q ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← polarize_sub]; exact norm_polarize_le (P - Q)
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete (hlip.cauchySeq_comp hu)
  refine ⟨ofMultilinear A, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hA ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, show u k - ofMultilinear A = ofMultilinear (polarize (u k) - A) from
    ext fun x ↦ by simp [polarize_diag]]
  exact (norm_ofMultilinear_le _).trans_lt (by simpa [dist_eq_norm] using hN k hk)

/-- The closed submodule of approximable polynomials is complete when `F` is complete. -/
public instance instCompleteSpaceApproximableSubmodule [CompleteSpace F] :
    CompleteSpace (approximableSubmodule 𝕜 m E F) :=
  (isClosed_approximableSubmodule (𝕜 := 𝕜) (m := m) (E := E) (F := F)).completeSpace_coe

end RCLikeAndPolarization

/-! ### Part 3: Absolutely `(q, r)`-summing `m`-homogeneous polynomials -/

section QPSumming

variable {𝕜 E F : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma bddAbove_weakRpow {r : ℝ} (hr : 0 < r) {n : ℕ} (x : Fin n → E) :
    BddAbove ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
      Metric.closedBall 0 1) :=
  ⟨(∑ i : Fin n, ‖x i‖ ^ r) ^ (1 / r), by
    rintro _ ⟨φ, hφ, rfl⟩
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
        ((φ.le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _)
          (mem_closedBall_zero_iff.1 hφ))) hr.le) (by positivity)⟩

private lemma weakRpow_nonneg {r : ℝ} (hr : 0 < r) {n : ℕ} (x : Fin n → E) :
    0 ≤ sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
      Metric.closedBall 0 1) :=
  (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _).trans
    (le_csSup (bddAbove_weakRpow (𝕜 := 𝕜) hr x) ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)

private lemma weakRpow_le_of_forall {r : ℝ} {n : ℕ} (x : Fin n → E) {C : ℝ}
    (h : ∀ φ : StrongDual 𝕜 E, ‖φ‖ ≤ 1 → (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r) ≤ C) :
    sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
      Metric.closedBall 0 1) ≤ C :=
  csSup_le ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ (mem_closedBall_zero_iff.1 hφ))

/-- The extended `(q, r)`-summing gauge `π_{q, r}(P) ∈ [0, ∞]` of a continuous `m`-homogeneous
polynomial `P : ContinuousHomogeneousPoly 𝕜 m E F`. -/
public def qpSummingENorm (q r : ℝ) (P : ContinuousHomogeneousPoly 𝕜 m E F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E),
    ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
        Metric.closedBall 0 1)) ^ m)

/-- Defining supremum formula for `qpSummingENorm`. -/
public theorem qpSummingENorm_def (q r : ℝ) (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    P.qpSummingENorm q r = ⨆ (n : ℕ) (x : Fin n → E),
      ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) /
        ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
          Metric.closedBall 0 1)) ^ m) := (rfl)

/-- `P` is *absolutely `(q, r)`-summing* if its extended `(q, r)`-summing gauge is finite. -/
public def IsQPSumming (q r : ℝ) (P : ContinuousHomogeneousPoly 𝕜 m E F) : Prop :=
  P.qpSummingENorm q r < ∞

/-- Definitional characterization of `IsQPSumming`. -/
public theorem isQPSumming_def (q r : ℝ) (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    P.IsQPSumming q r ↔ P.qpSummingENorm q r < ∞ := Iff.rfl

private lemma div_le_qpSummingENorm (q r : ℝ) (P : ContinuousHomogeneousPoly 𝕜 m E F)
    (n : ℕ) (x : Fin n → E) :
    ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
        Metric.closedBall 0 1)) ^ m) ≤ P.qpSummingENorm q r :=
  le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) /
      ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
        Metric.closedBall 0 1)) ^ m)) n x

/-- Extended-real characterization of `P.qpSummingENorm q r ≤ C` for `C ≠ ∞`. -/
public theorem qpSummingENorm_le_iff {q r : ℝ} {P : ContinuousHomogeneousPoly 𝕜 m E F} {C : ℝ≥0∞}
    (hC : C ≠ ∞) :
    P.qpSummingENorm q r ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) ≤
        C * ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦
          (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) '' Metric.closedBall 0 1)) ^ m) := by
  simp only [qpSummingENorm_def, iSup_le_iff]
  exact forall₂_congr fun _ _ ↦ ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

/-- Real characterization of `P.qpSummingENorm q r ≤ ENNReal.ofReal C` for `0 < r` and `0 ≤ C`. -/
public theorem qpSummingENorm_le_ofReal_iff {q r : ℝ} (hr : 0 < r)
    {P : ContinuousHomogeneousPoly 𝕜 m E F} {C : ℝ} (hC : 0 ≤ C) :
    P.qpSummingENorm q r ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      (∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q) ≤
        C * (sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
          Metric.closedBall 0 1)) ^ m := by
  rw [qpSummingENorm_le_iff ENNReal.ofReal_ne_top]
  exact forall₂_congr fun n x ↦ by
    rw [← ENNReal.ofReal_mul hC,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (pow_nonneg (weakRpow_nonneg (𝕜 := 𝕜) hr x) m))]

/-- Quantitative characterization of `IsQPSumming` for `0 < r`. -/
public theorem isQPSumming_iff {q r : ℝ} (hr : 0 < r) {P : ContinuousHomogeneousPoly 𝕜 m E F} :
    P.IsQPSumming q r ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
      (∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q) ≤
        C * (sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
          Metric.closedBall 0 1)) ^ m :=
  ⟨fun hP ↦ ⟨(P.qpSummingENorm q r).toReal, ENNReal.toReal_nonneg, by
      rw [← qpSummingENorm_le_ofReal_iff hr ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP.ne]⟩,
    fun ⟨C, hC, h⟩ ↦ ((qpSummingENorm_le_ofReal_iff hr hC).2 h).trans_lt ENNReal.ofReal_lt_top⟩

/-- The zero polynomial has zero `(q, r)`-summing gauge for `0 < q`, `0 < r`. -/
@[simp]
public theorem qpSummingENorm_zero {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (0 : ContinuousHomogeneousPoly 𝕜 m E F).qpSummingENorm q r = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, qpSummingENorm_le_ofReal_iff hr le_rfl]
  intro _ _; simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

/-- The zero polynomial is `(q, r)`-summing for `0 < q`, `0 < r`. -/
public theorem isQPSumming_zero {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (0 : ContinuousHomogeneousPoly 𝕜 m E F).IsQPSumming q r := by
  rw [isQPSumming_def, qpSummingENorm_zero hq hr]; exact ENNReal.zero_lt_top

/-- Positive homogeneity of `qpSummingENorm` for `0 < q`. -/
public theorem qpSummingENorm_smul {q r : ℝ} (hq : 0 < q) (c : 𝕜)
    (P : ContinuousHomogeneousPoly 𝕜 m E F) :
    (c • P).qpSummingENorm q r = ‖c‖ₑ * P.qpSummingENorm q r := by
  have h (n : ℕ) (x : Fin n → E) :
      ENNReal.ofReal ((∑ i : Fin n, ‖(c • P) (x i)‖ ^ q) ^ (1 / q)) =
        ‖c‖ₑ * ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) := by
    rw [show (∑ i : Fin n, ‖(c • P) (x i)‖ ^ q) ^ (1 / q) =
          ‖c‖ * (∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q) by
        simp_rw [smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
          ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one],
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
  simp only [qpSummingENorm_def, h, mul_div_assoc, ENNReal.mul_iSup]

/-- Scalar multiples of `(q, r)`-summing polynomials are `(q, r)`-summing (`0 < q`). -/
public theorem IsQPSumming.smul {q r : ℝ} (hq : 0 < q) (c : 𝕜)
    {P : ContinuousHomogeneousPoly 𝕜 m E F} (hP : P.IsQPSumming q r) :
    (c • P).IsQPSumming q r := by
  rw [isQPSumming_def, qpSummingENorm_smul hq]; exact ENNReal.mul_lt_top eNorm_lt_top hP

private lemma rpow_sum_add_le_const {n : ℕ} {q : ℝ} (hq : 0 < q) (a b : Fin n → F) :
    (∑ i : Fin n, ‖a i + b i‖ ^ q) ^ (1 / q) ≤ max 1 ((2 : ℝ) ^ (1 / q - 1)) *
      ((∑ i : Fin n, ‖a i‖ ^ q) ^ (1 / q) + (∑ i : Fin n, ‖b i‖ ^ q) ^ (1 / q)) := by
  by_cases hq1 : 1 ≤ q
  · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (sub_nonpos.2 ((div_le_one hq).2 hq1))), one_mul]
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
    have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
    simpa only [PiLp.norm_eq_sum (by rwa [htoReal]), PiLp.add_apply, htoReal] using
      norm_add_le (WithLp.toLp (ENNReal.ofReal q) a) (WithLp.toLp (ENNReal.ofReal q) b)
  · push Not at hq1
    have hinv_ge : 1 ≤ 1 / q := (one_le_div hq).2 hq1.le
    rw [max_eq_right (Real.one_le_rpow one_le_two (sub_nonneg.2 hinv_ge))]
    set Sa := ∑ i : Fin n, ‖a i‖ ^ q; set Sb := ∑ i : Fin n, ‖b i‖ ^ q
    have hSa : 0 ≤ Sa := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hSb : 0 ≤ Sb := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum : ∑ i : Fin n, ‖a i + b i‖ ^ q ≤ Sa + Sb :=
      (Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq.le).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.le hq1.le)).trans_eq
        Finset.sum_add_distrib
    have hconv : ((Sa + Sb) / 2) ^ (1 / q) ≤ (Sa ^ (1 / q) + Sb ^ (1 / q)) / 2 := by
      simpa only [smul_eq_mul, div_eq_inv_mul, mul_add] using
        (convexOn_rpow hinv_ge).2 hSa hSb (by positivity : (0 : ℝ) ≤ 2⁻¹)
          (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    calc (∑ i : Fin n, ‖a i + b i‖ ^ q) ^ (1 / q) ≤ (Sa + Sb) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum (by positivity)
      _ = (2 : ℝ) ^ (1 / q) * ((Sa + Sb) / 2) ^ (1 / q) := by
          rw [← Real.mul_rpow zero_le_two (by positivity), mul_div_cancel₀ _ two_ne_zero]
      _ ≤ (2 : ℝ) ^ (1 / q) * ((Sa ^ (1 / q) + Sb ^ (1 / q)) / 2) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = (2 : ℝ) ^ (1 / q - 1) * (Sa ^ (1 / q) + Sb ^ (1 / q)) := by
          rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

/-- Sharp quasi-triangle inequality for `qpSummingENorm` for every `0 < q`. -/
public theorem qpSummingENorm_add_le_const {q r : ℝ} (hq : 0 < q)
    (P Q : ContinuousHomogeneousPoly 𝕜 m E F) :
    (P + Q).qpSummingENorm q r ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (1 / q - 1))) *
        (P.qpSummingENorm q r + Q.qpSummingENorm q r) := by
  set Cq : ℝ := max 1 ((2 : ℝ) ^ (1 / q - 1))
  have hCq_nn : 0 ≤ Cq := le_trans zero_le_one (le_max_left _ _)
  refine iSup₂_le fun n x ↦ ?_
  set d : ℝ≥0∞ := ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦
    (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) '' Metric.closedBall 0 1)) ^ m)
  have hnum : ENNReal.ofReal ((∑ i : Fin n, ‖(P + Q) (x i)‖ ^ q) ^ (1 / q)) ≤
      ENNReal.ofReal Cq * (ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) +
        ENNReal.ofReal ((∑ i : Fin n, ‖Q (x i)‖ ^ q) ^ (1 / q))) := by
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _),
      ← ENNReal.ofReal_mul hCq_nn]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [add_apply] using rpow_sum_add_le_const hq (fun i ↦ P (x i)) (fun i ↦ Q (x i)))
  calc ENNReal.ofReal ((∑ i : Fin n, ‖(P + Q) (x i)‖ ^ q) ^ (1 / q)) / d
      ≤ (ENNReal.ofReal Cq * (ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) +
          ENNReal.ofReal ((∑ i : Fin n, ‖Q (x i)‖ ^ q) ^ (1 / q)))) / d := by gcongr
    _ = ENNReal.ofReal Cq * (ENNReal.ofReal ((∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)) / d +
          ENNReal.ofReal ((∑ i : Fin n, ‖Q (x i)‖ ^ q) ^ (1 / q)) / d) := by
        rw [mul_div_assoc, ENNReal.add_div]
    _ ≤ ENNReal.ofReal Cq * (P.qpSummingENorm q r + Q.qpSummingENorm q r) := by
        gcongr; exacts [div_le_qpSummingENorm q r P n x, div_le_qpSummingENorm q r Q n x]

/-- Sums of `(q, r)`-summing polynomials are `(q, r)`-summing (`0 < q`). -/
public theorem IsQPSumming.add {q r : ℝ} (hq : 0 < q)
    {P Q : ContinuousHomogeneousPoly 𝕜 m E F} (hP : P.IsQPSumming q r) (hQ : Q.IsQPSumming q r) :
    (P + Q).IsQPSumming q r :=
  (qpSummingENorm_add_le_const hq P Q).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hP, hQ⟩))

/-- The `(q, r)`-summing gauge is lower semicontinuous on `ContinuousHomogeneousPoly 𝕜 m E F` for
every `0 < q`. -/
public theorem lowerSemicontinuous_qpSummingENorm {q r : ℝ} (hq : 0 < q) :
    LowerSemicontinuous (fun P : ContinuousHomogeneousPoly 𝕜 m E F ↦ P.qpSummingENorm q r) := by
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun x ↦ ?_
  set num : ContinuousHomogeneousPoly 𝕜 m E F → ℝ :=
    fun P ↦ (∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q)
  have hnum_cont : Continuous num := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using continuous_const)
      fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (((continuous_eval (x a)).norm).rpow_const fun _ ↦ Or.inr hq.le).add ih
  set d : ℝ≥0∞ := ENNReal.ofReal ((sSup ((fun φ : StrongDual 𝕜 E ↦
    (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) '' Metric.closedBall 0 1)) ^ m)
  by_cases hd : d = 0
  · refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ ?_
    rcases eq_or_ne y ∞ with rfl | hy
    · convert isClosed_univ; ext P; simp
    · rw [show (fun P : ContinuousHomogeneousPoly 𝕜 m E F ↦ ENNReal.ofReal (num P) / d) ⁻¹'
          Set.Iic y = {P | num P ≤ 0} by
        ext P; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hd]
        exact ⟨fun h ↦ by
            by_contra hpos; push Not at hpos
            exact hy (top_unique ((ENNReal.div_zero (ENNReal.ofReal_pos.2 hpos).ne') ▸ h)),
          fun hle ↦ by simp [ENNReal.ofReal_eq_zero.2 hle]⟩]
      exact isClosed_le hnum_cont continuous_const
  · exact ((ENNReal.continuous_div_const d hd).comp
      (ENNReal.continuous_ofReal.comp hnum_cont)).lowerSemicontinuous

end QPSumming

private lemma le_of_forall_rpow_le_mul_rpow {a b C : ℝ}
    (h : ∀ n : ℕ, ((n : ℝ) + 1) ^ a ≤ C * ((n : ℝ) + 1) ^ b) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hab)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  obtain ⟨N, hN⟩ := (hlim.eventually_gt_atTop C).exists
  exact hN.not_ge ((Real.rpow_sub (by positivity : (0 : ℝ) < (N : ℝ) + 1) a b).symm ▸
    (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) b)).2 (h N))

/-- **Necessary exponent relation for nonzero `(q, r)`-summing polynomials**: if `P ≠ 0` is
`(q, r)`-summing with `0 < q` and `0 < r`, then `r ≤ m * q`. -/
public theorem IsQPSumming.le_mul_of_ne_zero {𝕜 E F : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {P : ContinuousHomogeneousPoly 𝕜 m E F}
    (hP : P.IsQPSumming q r) (hne : P ≠ 0) : r ≤ (m : ℝ) * q := by
  obtain ⟨v, hv⟩ : ∃ v : E, P v ≠ 0 := by by_contra hall; push Not at hall; exact hne (ext hall)
  have hPv_pos : 0 < ‖P v‖ := norm_pos_iff.2 hv
  obtain ⟨C, hC0, hC⟩ := (isQPSumming_iff hr).1 hP
  have hinv : 1 / q ≤ (m : ℝ) / r :=
    le_of_forall_rpow_le_mul_rpow (C := C * ‖v‖ ^ m / ‖P v‖) fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hconst (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
          (∑ _i : Fin (n + 1), a ^ t) ^ (1 / t) = ((n : ℝ) + 1) ^ (1 / t) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show (Fintype.card (Fin (n + 1)) : ℝ) = (n : ℝ) + 1 by simp [Nat.cast_add],
          Real.mul_rpow hn_pos.le (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
          mul_one_div_cancel ht.ne', Real.rpow_one]
      have hw : sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ _i : Fin (n + 1), ‖φ v‖ ^ r) ^ (1 / r)) ''
          Metric.closedBall 0 1) ≤ ((n : ℝ) + 1) ^ (1 / r) * ‖v‖ :=
        weakRpow_le_of_forall (fun _ : Fin (n + 1) ↦ v) fun φ hφ ↦ by
          rw [hconst _ r (norm_nonneg _) hr]
          exact mul_le_mul_of_nonneg_left
            ((φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hφ)) (by positivity)
      have hw_pow : (sSup ((fun φ : StrongDual 𝕜 E ↦ (∑ _i : Fin (n + 1), ‖φ v‖ ^ r) ^ (1 / r)) ''
          Metric.closedBall 0 1)) ^ m ≤ ((n : ℝ) + 1) ^ ((m : ℝ) / r) * ‖v‖ ^ m :=
        (pow_le_pow_left₀ (weakRpow_nonneg (𝕜 := 𝕜) hr (fun _ : Fin (n + 1) ↦ v)) hw m).trans_eq <|
          by rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
      have hstep := ((hconst _ q hPv_pos.le hq) ▸ hC (n + 1) (fun _ ↦ v)).trans
        (mul_le_mul_of_nonneg_left hw_pow hC0)
      rw [div_mul_eq_mul_div, le_div_iff₀ hPv_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_right hinv (mul_pos hq hr).le
  have h1 : 1 / q * (q * r) = r := by field_simp [hq.ne']
  have h2 : (m : ℝ) / r * (q * r) = (m : ℝ) * q := by field_simp [hr.ne']
  linarith

/-! ### Part 4: Baire-category uniform bound and finite-factorization cotype theorem -/

section BaireAndFactorization

/-- **Baire-category uniform bound on approximable polynomials**: over `ℝ` or `ℂ`, when `F` is
complete and every approximable `m`-homogeneous polynomial `E → F` is `(q, r)`-summing (`0 < q`),
the `(q, r)`-summing gauge is uniformly bounded by a constant multiple of the polynomial norm on
`approximableSubmodule 𝕜 m E F`. -/
public theorem exists_qpSummingENorm_le_mul_norm_of_approximable {𝕜 E F : Type*} {m : ℕ}
    [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {q r : ℝ} (hq : 0 < q)
    (hall : ∀ P ∈ approximableSubmodule 𝕜 m E F, P.IsQPSumming q r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P ∈ approximableSubmodule 𝕜 m E F,
      P.qpSummingENorm q r ≤ ENNReal.ofReal (K * ‖P‖) := by
  let A := approximableSubmodule 𝕜 m E F
  let S : ℕ → Set A := fun k ↦ {P : A | P.val.qpSummingENorm q r ≤ (k : ℝ≥0∞)}
  have hclosed (k : ℕ) : IsClosed (S k) :=
    ((lowerSemicontinuous_qpSummingENorm (𝕜 := 𝕜) (m := m) (E := E) (F := F) hq).comp
      continuous_subtypeVal).isClosed_preimage (k : ℝ≥0∞)
  have hcover : ⋃ k : ℕ, S k = Set.univ := Set.eq_univ_of_forall fun P ↦ Set.mem_iUnion.2 <| by
    obtain ⟨k, hk⟩ := exists_nat_ge (P.val.qpSummingENorm q r).toReal
    refine ⟨k, ?_⟩; change P.val.qpSummingENorm q r ≤ (k : ℝ≥0∞)
    rw [← ENNReal.ofReal_toReal (hall P.val P.property).ne, show (k : ℝ≥0∞) =
        ENNReal.ofReal (k : ℝ) by simp]
    exact ENNReal.ofReal_le_ofReal hk
  obtain ⟨k, P₀, hP₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨δ, hδ_pos, hball_int⟩ := Metric.isOpen_iff.1 isOpen_interior P₀ hP₀
  have hball : Metric.ball P₀ δ ⊆ S k := hball_int.trans interior_subset
  set Cq : ℝ := max 1 ((2 : ℝ) ^ (1 / q - 1))
  have hCq_nn : 0 ≤ Cq := le_trans zero_le_one (le_max_left _ _)
  have hscale (P : ContinuousHomogeneousPoly 𝕜 m E F) (hP : P ∈ A) {t : ℝ} (ht : 0 < t)
      (hlt : ‖(t : 𝕜) • P‖ < δ) :
      P.qpSummingENorm q r ≤ ENNReal.ofReal (2 * Cq * (k : ℝ) / t) := by
    let R : A := ⟨(t : 𝕜) • P, A.smul_mem (t : 𝕜) hP⟩
    have hRP₀ : (R + P₀).val.qpSummingENorm q r ≤ (k : ℝ≥0∞) :=
      hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hlt)
    have hP₀_le : P₀.val.qpSummingENorm q r ≤ (k : ℝ≥0∞) := hball (Metric.mem_ball_self hδ_pos)
    have hneg : (-P₀.val).qpSummingENorm q r ≤ (k : ℝ≥0∞) := by
      rw [show -P₀.val = (-1 : 𝕜) • P₀.val by simp, qpSummingENorm_smul hq]; simpa using hP₀_le
    have hbd : ((t : 𝕜) • P).qpSummingENorm q r ≤ ENNReal.ofReal (2 * Cq * (k : ℝ)) :=
      calc ((t : 𝕜) • P).qpSummingENorm q r
          = ((R + P₀).val + (-P₀.val)).qpSummingENorm q r := by simp [R]
        _ ≤ ENNReal.ofReal Cq *
              ((R + P₀).val.qpSummingENorm q r + (-P₀.val).qpSummingENorm q r) :=
            qpSummingENorm_add_le_const hq _ _
        _ ≤ ENNReal.ofReal Cq * ((k : ℝ≥0∞) + (k : ℝ≥0∞)) := by gcongr
        _ = ENNReal.ofReal (2 * Cq * (k : ℝ)) := by
            rw [show (k : ℝ≥0∞) + (k : ℝ≥0∞) = ENNReal.ofReal (2 * (k : ℝ)) by
                  rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
                    ENNReal.ofReal_natCast], ← ENNReal.ofReal_mul hCq_nn]; ring_nf
    rw [qpSummingENorm_smul hq, ← ofReal_norm, RCLike.norm_ofReal, abs_of_pos ht] at hbd
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 ht).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hbd
  refine ⟨4 * Cq * (k : ℝ) / δ, by positivity, fun P hP ↦ ?_⟩
  by_cases hnorm : ‖P‖ = 0
  · have hzero : P.qpSummingENorm q r = 0 :=
      le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        rw [zero_add]
        set t : ℝ := (2 * Cq * (k : ℝ) + 1) / (ε : ℝ)
        have ht : 0 < t := div_pos (by positivity) (NNReal.coe_pos.2 hε)
        refine (hscale P hP ht (by rw [norm_smul, hnorm, mul_zero]; exact hδ_pos)).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ ht).2 (by
          have : (ε : ℝ) * t = 2 * Cq * (k : ℝ) + 1 := by
            dsimp [t]; field_simp [(NNReal.coe_pos.2 hε).ne']
          linarith))) bot_le
    simp [hzero]
  · have hnorm_pos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    set c : ℝ := δ / (2 * ‖P‖)
    have hc : 0 < c := by positivity
    refine (hscale P hP hc (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
      have : c * ‖P‖ = δ / 2 := by dsimp [c]; field_simp [hnorm_pos.ne']
      linarith)).trans_eq ?_
    congr 1; dsimp [c]; field_simp [hδ_pos.ne', hnorm_pos.ne']; ring

/-- **Finite-factorization polynomial cotype theorem**: for `m ≥ 1`, `0 < q < p`, `0 < r`, and a
complete target space `Y` over `ℝ` or `ℂ` that finitely factors `ℓ_p ↪ ℓ_∞`, if every approximable
`m`-homogeneous polynomial `X → Y` is `(q, r)`-summing, then finite families in `X` satisfy the
`(m * p * q / (p - q), r)`-summing inequality. -/
public theorem exists_id_summing_of_finitelyFactorsLpInfty {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {m : ℕ} (hm : 1 ≤ m) {q p r : ℝ} (hq : 0 < q) (hqp : q < p) (hr : 0 < r)
    (hfac : TauCeti.FinitelyFactorsLpInfty 𝕜 Y (ENNReal.ofReal p))
    (hall : ∀ P ∈ approximableSubmodule 𝕜 m X Y, P.IsQPSumming q r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X),
      (∑ i : Fin n, ‖x i‖ ^ ((m : ℝ) * p * q / (p - q))) ^
          (1 / ((m : ℝ) * p * q / (p - q))) ≤
        C * sSup ((fun φ : StrongDual 𝕜 X ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
          Metric.closedBall 0 1) := by
  have hp_pos : 0 < p := hq.trans hqp; have hpq_pos : 0 < p - q := sub_pos.2 hqp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  obtain ⟨K, hK0, hK⟩ := exists_qpSummingENorm_le_mul_norm_of_approximable hq hall
  obtain ⟨C₁, hC₁, C₂, hC₂, hy_all⟩ :=
    hfac.exists_seq_bounds_ofReal (ENNReal.one_le_ofReal.1 hfac.one_le)
  set s : ℝ := (m : ℝ) * p * q / (p - q); have hs_pos : 0 < s := by positivity
  refine ⟨(K * C₂ / C₁) ^ (1 / (m : ℝ)), by positivity, fun n x ↦ ?_⟩
  set w : ℝ := sSup ((fun φ : StrongDual 𝕜 X ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ r) ^ (1 / r)) ''
    Metric.closedBall 0 1)
  have hw_nn : 0 ≤ w := weakRpow_nonneg (𝕜 := 𝕜) hr x
  set S : ℝ := ∑ i : Fin n, ‖x i‖ ^ s
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hS0 : S = 0
  · rw [hS0, Real.zero_rpow (one_div_ne_zero hs_pos.ne')]; exact mul_nonneg (by positivity) hw_nn
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    obtain ⟨y, hy⟩ := hy_all n
    choose φ hφ_norm hφ_eval using fun i : Fin n ↦ exists_dual_vector'' 𝕜 (x i)
    let lam : Fin n → ℝ := fun i ↦ ‖x i‖ ^ ((m : ℝ) * q / (p - q))
    have hlam_nn (i : Fin n) : 0 ≤ lam i := Real.rpow_nonneg (norm_nonneg _) _
    have hlam_p (i : Fin n) : (lam i) ^ p = ‖x i‖ ^ s := by
      dsimp [lam, s]; rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    have hlam_q (i : Fin n) : (lam i * ‖x i‖ ^ m) ^ q = ‖x i‖ ^ s := by
      dsimp [lam, s]
      rw [← Real.rpow_natCast ‖x i‖ m, ← Real.rpow_add' (norm_nonneg _) (by positivity),
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1; field_simp [hpq_pos.ne']; ring
    let P : ContinuousHomogeneousPoly 𝕜 m X Y :=
      ∑ j : Fin n, ofFunctional m (φ j) (((lam j : ℝ) : 𝕜) • y j)
    have hP_apply (u : X) : P u = ∑ j : Fin n, (((lam j : ℝ) : 𝕜) * (φ j u) ^ m) • y j := by
      simp only [P, sum_apply, ofFunctional_apply, smul_smul, mul_comm]
    have hP_norm : ‖P‖ ≤ C₂ * S ^ (1 / p) := (norm_le_iff (mul_nonneg hC₂.le (by positivity))).2
      fun u ↦ by
        rw [hP_apply u]
        refine (hy (fun j ↦ ((lam j : ℝ) : 𝕜) * (φ j u) ^ m)).2.trans ?_
        have hterm (j : Fin n) : ‖((lam j : ℝ) : 𝕜) * (φ j u) ^ m‖ ≤ lam j * ‖u‖ ^ m := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hlam_nn j), norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            ((φ j).le_opNorm u |>.trans (mul_le_of_le_one_left (norm_nonneg u) (hφ_norm j))) m)
            (hlam_nn j)
        have hfac_p : ∑ j : Fin n, (lam j * ‖u‖ ^ m) ^ p = S * (‖u‖ ^ m) ^ p := by
          simp_rw [Real.mul_rpow (hlam_nn _) (pow_nonneg (norm_nonneg u) _), ← Finset.sum_mul,
            hlam_p]; rfl
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hterm j) hp_pos.le)
          (by positivity)) hC₂.le).trans_eq ?_
        rw [hfac_p, Real.mul_rpow hS_nn (by positivity),
          ← Real.rpow_mul (pow_nonneg (norm_nonneg u) _), mul_one_div_cancel hp_pos.ne',
          Real.rpow_one, mul_assoc]
    have hP_lb (i : Fin n) : C₁ * (lam i * ‖x i‖ ^ m) ≤ ‖P (x i)‖ := by
      rw [hP_apply (x i)]
      refine (mul_le_mul_of_nonneg_left ?_ hC₁.le).trans
        (hy (fun j ↦ ((lam j : ℝ) : 𝕜) * (φ j (x i)) ^ m)).1
      exact (by rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hlam_nn i), norm_pow, hφ_eval i,
            RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] :
          lam i * ‖x i‖ ^ m = ‖((lam i : ℝ) : 𝕜) * (φ i (x i)) ^ m‖).trans_le
        (norm_le_pi_norm (fun j : Fin n ↦ ((lam j : ℝ) : 𝕜) * (φ j (x i)) ^ m) i)
    have hsum_lb : C₁ * S ^ (1 / q) ≤ (∑ i : Fin n, ‖P (x i)‖ ^ q) ^ (1 / q) := by
      have h1 : C₁ ^ q * S ≤ ∑ i : Fin n, ‖P (x i)‖ ^ q := by
        calc C₁ ^ q * S = ∑ i : Fin n, (C₁ * (lam i * ‖x i‖ ^ m)) ^ q := by
              simp_rw [Real.mul_rpow hC₁.le (mul_nonneg (hlam_nn _) (pow_nonneg (norm_nonneg _) _)),
                ← Finset.mul_sum, hlam_q]; rfl
          _ ≤ ∑ i : Fin n, ‖P (x i)‖ ^ q := Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
                (mul_nonneg hC₁.le (mul_nonneg (hlam_nn _) (pow_nonneg (norm_nonneg _) _)))
                (hP_lb i) hq.le
      exact (by rw [Real.mul_rpow (by positivity) hS_nn, ← Real.rpow_mul hC₁.le,
          mul_one_div_cancel hq.ne', Real.rpow_one] : C₁ * S ^ (1 / q) = (C₁ ^ q * S) ^ (1 / q)
        ).trans_le (Real.rpow_le_rpow (by positivity) h1 (by positivity))
    have hmain : C₁ * S ^ (1 / q) ≤ K * (C₂ * S ^ (1 / p)) * w ^ m :=
      hsum_lb.trans (((qpSummingENorm_le_ofReal_iff hr (mul_nonneg hK0 (norm_nonneg P))).1
        (hK P (Submodule.sum_mem _ fun j _ ↦ ofFunctional_mem_approximableSubmodule _ _)) n x).trans
        (by gcongr))
    have hdiff_exp : S ^ ((m : ℝ) / s) ≤ (K * C₂ / C₁) * w ^ m := by
      have hexp : (m : ℝ) / s + 1 / p = 1 / q := by
        dsimp [s]; field_simp [hm_pos.ne', hp_pos.ne', hq.ne', hpq_pos.ne']; ring
      have hmul : C₁ * S ^ ((m : ℝ) / s) * S ^ (1 / p) ≤ K * C₂ * w ^ m * S ^ (1 / p) := by
        rw [mul_assoc, ← Real.rpow_add hS_pos, hexp]; linarith [hmain]
      have hcancel := le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hS_pos _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hC₁]; linarith
    calc S ^ (1 / s) = (S ^ ((m : ℝ) / s)) ^ (1 / (m : ℝ)) := by
          rw [← Real.rpow_mul hS_nn]; congr 1; field_simp [hm_pos.ne', hs_pos.ne']
      _ ≤ ((K * C₂ / C₁) * w ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hdiff_exp (by positivity)
      _ = (K * C₂ / C₁) ^ (1 / (m : ℝ)) * w := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg hw_nn m), ← Real.rpow_natCast w m,
            ← Real.rpow_mul hw_nn, mul_one_div_cancel hm_pos.ne', Real.rpow_one]

end BaireAndFactorization

/-! ### Part 5: Non-vacuity and sharpness witness on `ℝ` -/

/-- Concrete `[Nontrivial]` witness on `ℝ`: the quadratic monomial `P(x) = x ^ 2` satisfies
`‖P‖ = 1`, `P ∈ approximableSubmodule ℝ 2 ℝ ℝ`, `P.IsQPSumming 1 2`, and `¬ P.IsQPSumming 1 3`. -/
public theorem isQPSumming_quadraticReal :
    ‖ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)‖ = 1 ∧
      ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) ∈ approximableSubmodule ℝ 2 ℝ ℝ ∧
      (ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)).IsQPSumming 1 2 ∧
      ¬(ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)).IsQPSumming 1 3 := by
  let P : ContinuousHomogeneousPoly ℝ 2 ℝ ℝ := ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)
  have hnorm : ‖P‖ = 1 := by
    rw [show P = ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) from rfl, norm_ofFunctional,
      ContinuousLinearMap.norm_id, norm_one]; norm_num
  have hsum : P.IsQPSumming 1 2 := (isQPSumming_iff (by norm_num : (0 : ℝ) < 2)).2
    ⟨1, zero_le_one, fun n x ↦ by
      rw [one_mul, div_one, Real.rpow_one]
      have hle : (∑ i : Fin n, ‖x i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          sSup ((fun φ : StrongDual ℝ ℝ ↦ (∑ i : Fin n, ‖φ (x i)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ''
            Metric.closedBall 0 1) :=
        le_csSup (bddAbove_weakRpow (𝕜 := ℝ) (by norm_num : (0 : ℝ) < 2) x)
          ⟨ContinuousLinearMap.id ℝ ℝ, mem_closedBall_zero_iff.2 ContinuousLinearMap.norm_id_le,
            by simp only [ContinuousLinearMap.id_apply]⟩
      have hsq := pow_le_pow_left₀
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hle 2
      refine (?_ : ∑ i : Fin n, ‖P (x i)‖ ^ (1 : ℝ) =
          ((∑ i : Fin n, ‖x i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℕ)).trans_le hsq
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      norm_num; exact Finset.sum_congr rfl fun i _ ↦ by simp [P]⟩
  have hnot : ¬P.IsQPSumming 1 3 := fun h3 ↦ by
    have hne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hle := h3.le_mul_of_ne_zero zero_lt_one (by norm_num : (0 : ℝ) < 3) hne
    norm_num at hle
  exact ⟨hnorm, ofFunctional_mem_approximableSubmodule _ _, hsum, hnot⟩

end ContinuousHomogeneousPoly

end PaperLib
