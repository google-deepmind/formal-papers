module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Expanding Matrices, Radix Coding Maps, and Self-Affine Attractors

This module develops expanding real matrices, affine iterated function systems, radix coding series
and partial sums, self-affine attractors and their Hutchinson invariance and uniqueness, level-$k$
digit aggregations, and linear conjugation:
1. **Expanding matrices and affine maps**: continuous linear maps `Dynamics.matrixToCLM` and
   `Dynamics.matrixInvCLM` on $\mathbb{R}^n$ (`Fin n → ℝ`), `Dynamics.IsExpandingMatrix`, scalar
   dilations $m I_n$ ($m > 1$), power and conjugation closure `Dynamics.IsExpandingMatrix.pow` and
   `Dynamics.IsExpandingMatrix.conj`, and `Dynamics.affineIFSMap` ($f_{T, a}(x) = T^{-1}(x + a)$).
2. **Radix coding series, self-affine attractors, and Hutchinson bridge**: partial sums
   `Dynamics.radixPartialSum`, infinite series `Dynamics.radixCodingMap` and
   `Dynamics.selfAffineCodingMap`, `Dynamics.selfAffineAttractor`, level-$k$ digits
   `Dynamics.levelDigit` and `Dynamics.levelDigitSet`, convergence, continuity, shift equivariance,
   compactness, uniqueness `Dynamics.eq_selfAffineAttractor_of_isCompact_fixed`, bridge
   `Dynamics.selfAffineAttractor_eq_ifsAttractor` to `Dynamics.IsHyperbolicIFS.attractor`, level-$k$
   invariance `Dynamics.selfAffineAttractor_pow_levelDigitSet`, and conjugation
   `Dynamics.selfAffineAttractor_conj`.

## Main declarations

- `Dynamics.matrixToCLM`, `Dynamics.matrixInvCLM`, `Dynamics.IsExpandingMatrix`,
  `Dynamics.IsExpandingMatrix.pow`, `Dynamics.IsExpandingMatrix.conj`, `Dynamics.affineIFSMap`,
  `Dynamics.affineIFSMap_smul_one_apply`, `Dynamics.inv_pow_eq_pow_inv`,
  `Dynamics.inv_pow_mul_pow`: expanding matrices, affine maps, and inverse powers.
- `Dynamics.radixPartialSum`, `Dynamics.radixCodingMap`, `Dynamics.selfAffineCodingMap`,
  `Dynamics.selfAffineAttractor`, `Dynamics.levelDigit`, `Dynamics.levelDigitSet`,
  `Dynamics.summable_radixCoding_term`, `Dynamics.tendsto_radixPartialSum_add`,
  `Dynamics.continuous_selfAffineCodingMap`, `Dynamics.radixCodingMap_cons`,
  `Dynamics.radixCodingMap_const`, `Dynamics.isCompact_selfAffineAttractor`,
  `Dynamics.isBounded_selfAffineAttractor`, `Dynamics.selfAffineAttractor_nonempty`,
  `Dynamics.selfAffineAttractor_eq_biUnion_affineIFSMap`,
  `Dynamics.fixed_eq_biUnion_levelDigitSet`, `Dynamics.eq_selfAffineAttractor_of_isCompact_fixed`,
  `Dynamics.isHyperbolicIFSWith_affineIFSMap`, `Dynamics.selfAffineAttractor_eq_ifsAttractor`,
  `Dynamics.selfAffineAttractor_pow_levelDigitSet`, `Dynamics.selfAffineAttractor_conj`: radix
  coding maps, self-affine attractors, Hutchinson bridge, level-$k$ aggregation, and conjugation.
-/

@[expose] public section

namespace Dynamics

section ExpandingMatrix

open Matrix
variable {n : ℕ}

/-- The continuous linear map $L_M : \mathbb{R}^n \to \mathbb{R}^n$, $x \mapsto M x$, where
$\mathbb{R}^n = (\mathrm{Fin}\,n \to \mathbb{R})$ carries the $\ell^\infty$ supremum norm. -/
noncomputable def matrixToCLM (M : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

lemma matrixToCLM_def (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM M = LinearMap.toContinuousLinearMap M.mulVecLin := rfl

@[simp, grind =] lemma matrixToCLM_apply (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixToCLM M x = M *ᵥ x := rfl

@[simp] lemma matrixToCLM_one :
    matrixToCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext x i; simp [matrixToCLM]

@[simp] lemma matrixToCLM_mul (M N : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM (M * N) = (matrixToCLM M).comp (matrixToCLM N) := by
  ext x i; simp [matrixToCLM, mulVec_mulVec]

@[simp] lemma matrixToCLM_pow (M : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    matrixToCLM (M ^ l) = (matrixToCLM M) ^ l := by
  induction l with
  | zero => rw [pow_zero, pow_zero, matrixToCLM_one, ContinuousLinearMap.one_def]
  | succ l ih => rw [_root_.pow_succ, matrixToCLM_mul, ih, _root_.pow_succ]; rfl

/-- The continuous linear map $L_{T^{-1}} : \mathbb{R}^n \to \mathbb{R}^n$ induced by $T^{-1}$. -/
noncomputable def matrixInvCLM (T : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  matrixToCLM T⁻¹

lemma matrixInvCLM_def (T : Matrix (Fin n) (Fin n) ℝ) : matrixInvCLM T = matrixToCLM T⁻¹ := rfl

@[simp, grind =] lemma matrixInvCLM_apply (T : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixInvCLM T x = T⁻¹ *ᵥ x := rfl

@[simp] lemma matrixInvCLM_pow_apply (T : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) (x : Fin n → ℝ) :
    ((matrixInvCLM T) ^ l) x = (T⁻¹ ^ l) *ᵥ x := by
  rw [matrixInvCLM, ← matrixToCLM_pow, matrixToCLM_apply]

/-- A matrix $T \in M_n(\mathbb{R})$ is expanding if $\det(T)$ is a unit and there exist $c > 0$
and $\eta > 1$ such that $\|(L_{T^{-1}})^l\| \le c\, \eta^{-l}$ for all $l \in \mathbb{N}$. -/
def IsExpandingMatrix (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit T.det ∧ ∃ c > 0, ∃ η > 1, ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹

lemma isExpandingMatrix_def (T : Matrix (Fin n) (Fin n) ℝ) :
    IsExpandingMatrix T =
      (IsUnit T.det ∧ ∃ c > 0, ∃ η > 1, ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹) := rfl

@[simp, grind =] lemma isExpandingMatrix_iff {T : Matrix (Fin n) (Fin n) ℝ} :
    IsExpandingMatrix T ↔
      IsUnit T.det ∧ ∃ c > 0, ∃ η > 1, ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹ := Iff.rfl

/-- An expanding matrix has invertible determinant. -/
lemma IsExpandingMatrix.isUnit_det {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T) :
    IsUnit T.det := hT.1

/-- An expanding matrix admits geometric operator-norm decay constants $c > 0$ and $\eta > 1$. -/
lemma IsExpandingMatrix.exists_norm_bound {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) :
    ∃ c > 0, ∃ η > 1, ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹ := hT.2

/-- Vector-norm decay $\|(T^{-1})^l x\| \le c\, \eta^{-l} \|x\|$ from an operator-norm bound on
powers of `Dynamics.matrixInvCLM`. -/
lemma IsExpandingMatrix.norm_mulVec_pow_le {T : Matrix (Fin n) (Fin n) ℝ} {c η : ℝ}
    (hbound : ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹) (l : ℕ) (x : Fin n → ℝ) :
    ‖(T⁻¹ ^ l) *ᵥ x‖ ≤ c * (η ^ l)⁻¹ * ‖x‖ :=
  matrixInvCLM_pow_apply T l x ▸ ((matrixInvCLM T ^ l).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hbound l) (norm_nonneg x))

/-- For every real scalar $m > 1$, the scalar matrix $m I_n$ is expanding ($c = 1$, $\eta = m$). -/
theorem isExpandingMatrix_smul_one {m : ℝ} (hm : 1 < m) :
    IsExpandingMatrix (m • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hm0 : m ≠ 0 := by linarith
  refine ⟨by rw [det_smul, det_one, mul_one]; exact (Ne.isUnit hm0).pow (Fintype.card (Fin n)),
    1, zero_lt_one, m, hm, fun l ↦ ?_⟩
  have hinv : (m • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = m⁻¹ • 1 :=
    inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hm0, one_smul])
  have hpow : (matrixInvCLM (m • (1 : Matrix (Fin n) (Fin n) ℝ))) ^ l =
      (m ^ l)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    ext x i
    rw [matrixInvCLM_pow_apply, hinv, smul_pow, one_pow, smul_mulVec, one_mulVec, inv_pow]; rfl
  rw [hpow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) l)), one_mul]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg (by linarith) l))
    ContinuousLinearMap.norm_id_le

/-- Concrete positive witness: on $\mathbb{R}^2$, $2 I_2$ satisfies `Dynamics.IsExpandingMatrix`. -/
theorem isExpandingMatrix_two_smul_one :
    IsExpandingMatrix ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  isExpandingMatrix_smul_one (by norm_num)

/-- Existential positive witness for `Dynamics.IsExpandingMatrix` on $2 \times 2$ real matrices. -/
theorem exists_isExpandingMatrix : ∃ T : Matrix (Fin 2) (Fin 2) ℝ, IsExpandingMatrix T :=
  ⟨(2 : ℝ) • 1, isExpandingMatrix_two_smul_one⟩

/-- Negative witness: for $n \ge 1$, the zero matrix $0 \in M_n(\mathbb{R})$ is not expanding. -/
theorem not_isExpandingMatrix_zero [NeZero n] :
    ¬ IsExpandingMatrix (0 : Matrix (Fin n) (Fin n) ℝ) := fun h ↦
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  not_isUnit_zero (det_zero (n := Fin n) (R := ℝ) ▸ h.isUnit_det)

/-- Existential negative witness for `Dynamics.IsExpandingMatrix` in dimension $n \ge 1$. -/
theorem exists_not_isExpandingMatrix [NeZero n] :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, ¬ IsExpandingMatrix T := ⟨0, not_isExpandingMatrix_zero⟩

/-- The affine iterated function system map $f_{T, a}(x) := T^{-1}(x + a)$ on $\mathbb{R}^n$. -/
noncomputable def affineIFSMap (T : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) : Fin n → ℝ :=
  T⁻¹ *ᵥ (x + a)

lemma affineIFSMap_def (T : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    affineIFSMap T a = fun x : Fin n → ℝ ↦ T⁻¹ *ᵥ (x + a) := rfl

@[simp, grind =] lemma affineIFSMap_apply (T : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    affineIFSMap T a x = T⁻¹ *ᵥ (x + a) := rfl

/-- Additivity of `Dynamics.affineIFSMap`: $f_{T, a}(x) = T^{-1} x + T^{-1} a$. -/
lemma affineIFSMap_eq_add (T : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    affineIFSMap T a x = T⁻¹ *ᵥ x + T⁻¹ *ᵥ a := mulVec_add T⁻¹ x a

/-- Every branch `Dynamics.affineIFSMap T a` is continuous on $\mathbb{R}^n$. -/
lemma continuous_affineIFSMap (T : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    Continuous (affineIFSMap T a) :=
  (show affineIFSMap T a = fun x ↦ matrixInvCLM T (x + a) from rfl) ▸
    (matrixInvCLM T).continuous.comp (continuous_id.add continuous_const)

/-- Coordinate evaluation of `Dynamics.affineIFSMap` for a nonzero scalar matrix $c I_n$. -/
lemma affineIFSMap_smul_one_apply {c : ℝ} (hc : c ≠ 0) (a x : Fin n → ℝ) (i : Fin n) :
    affineIFSMap (c • (1 : Matrix (Fin n) (Fin n) ℝ)) a x i = c⁻¹ * (x i + a i) := by
  have hinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 :=
    inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc, one_smul])
  rw [affineIFSMap_apply, hinv, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- The $m$-step radix partial sum $S_{T, m}(\omega) := \sum_{i = 0}^{m - 1} (T^{-1})^{i + 1}
\omega_i$ in $\mathbb{R}^n$. -/
noncomputable def radixPartialSum (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (ω : ℕ → Fin n → ℝ) : Fin n → ℝ :=
  ∑ i ∈ Finset.range m, (T⁻¹ ^ (i + 1)) *ᵥ (ω i)

lemma radixPartialSum_def (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (ω : ℕ → Fin n → ℝ) :
    radixPartialSum T m ω = ∑ i ∈ Finset.range m, (T⁻¹ ^ (i + 1)) *ᵥ (ω i) := rfl

@[simp, grind =] lemma radixPartialSum_zero (T : Matrix (Fin n) (Fin n) ℝ) (ω : ℕ → Fin n → ℝ) :
    radixPartialSum T 0 ω = 0 := by simp [radixPartialSum]

/-- One-step recurrence $S_{T, m + 1}(\omega) = S_{T, m}(\omega) + (T^{-1})^{m + 1} \omega_m$. -/
lemma radixPartialSum_succ (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (ω : ℕ → Fin n → ℝ) :
    radixPartialSum T (m + 1) ω = radixPartialSum T m ω + (T⁻¹ ^ (m + 1)) *ᵥ (ω m) :=
  Finset.sum_range_succ _ m

/-- The infinite radix coding map $\pi_T(\omega) := \sum_{i = 0}^\infty (T^{-1})^{i + 1} \omega_i$
in $\mathbb{R}^n$. -/
noncomputable def radixCodingMap (T : Matrix (Fin n) (Fin n) ℝ) (ω : ℕ → Fin n → ℝ) : Fin n → ℝ :=
  ∑' i : ℕ, (T⁻¹ ^ (i + 1)) *ᵥ (ω i)

lemma radixCodingMap_def (T : Matrix (Fin n) (Fin n) ℝ) :
    radixCodingMap T = fun ω : ℕ → Fin n → ℝ ↦ ∑' i : ℕ, (T⁻¹ ^ (i + 1)) *ᵥ (ω i) := rfl

@[simp, grind =] lemma radixCodingMap_apply (T : Matrix (Fin n) (Fin n) ℝ) (ω : ℕ → Fin n → ℝ) :
    radixCodingMap T ω = ∑' i : ℕ, (T⁻¹ ^ (i + 1)) *ᵥ (ω i) := rfl

/-- The restricted radix coding map $\pi_{T, A} : (\mathbb{N} \to A) \to \mathbb{R}^n$. -/
noncomputable def selfAffineCodingMap (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (ω : ℕ → A) : Fin n → ℝ :=
  radixCodingMap T (fun i ↦ (ω i : Fin n → ℝ))

lemma selfAffineCodingMap_def (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) (ω : ℕ → A) :
    selfAffineCodingMap T A ω = radixCodingMap T (fun i ↦ (ω i : Fin n → ℝ)) := rfl

@[simp, grind =]
lemma selfAffineCodingMap_apply (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) (ω : ℕ → A) :
    selfAffineCodingMap T A ω = ∑' i : ℕ, (T⁻¹ ^ (i + 1)) *ᵥ (ω i : Fin n → ℝ) := rfl

/-- The self-affine attractor $F(T, A) := \mathrm{range}(\pi_{T, A}) \subseteq \mathbb{R}^n$. -/
noncomputable def selfAffineAttractor (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  Set.range (selfAffineCodingMap T A)

lemma selfAffineAttractor_def (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    selfAffineAttractor T A = Set.range (selfAffineCodingMap T A) := rfl

@[simp, grind =] lemma mem_selfAffineAttractor_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ selfAffineAttractor T A ↔
      ∃ ω : ℕ → Fin n → ℝ, (∀ i, ω i ∈ A) ∧ radixCodingMap T ω = x := by
  simp only [selfAffineAttractor, Set.mem_range, selfAffineCodingMap]
  exact ⟨fun ⟨ω, h⟩ ↦ ⟨fun i ↦ (ω i : Fin n → ℝ), fun i ↦ (ω i).property, h⟩,
    fun ⟨ω, hω, h⟩ ↦ ⟨fun i ↦ ⟨ω i, hω i⟩, h⟩⟩

/-- The level-$k$ digit $d_{T, k}(w) := \sum_{i = 0}^{k - 1} T^{k - 1 - i} w_i \in \mathbb{R}^n$. -/
def levelDigit (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (w : Fin k → Fin n → ℝ) : Fin n → ℝ :=
  ∑ i : Fin k, (T ^ (k - 1 - (i : ℕ))) *ᵥ (w i)

lemma levelDigit_def (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    levelDigit T k = fun w : Fin k → Fin n → ℝ ↦
      ∑ i : Fin k, (T ^ (k - 1 - (i : ℕ))) *ᵥ (w i) := rfl

@[simp, grind =] lemma levelDigit_apply (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (w : Fin k → Fin n → ℝ) :
    levelDigit T k w = ∑ i : Fin k, (T ^ (k - 1 - (i : ℕ))) *ᵥ (w i) := rfl

/-- At level $1$, `Dynamics.levelDigit T 1 w` evaluates to $w_0$. -/
lemma levelDigit_one (T : Matrix (Fin n) (Fin n) ℝ) (w : Fin 1 → Fin n → ℝ) :
    levelDigit T 1 w = w 0 := by simp [levelDigit]

/-- The level-$k$ digit set $A_k := \{d_{T, k}(w) \mid \forall i,\, w_i \in A\} \subseteq
\mathbb{R}^n$. -/
def levelDigitSet (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) (k : ℕ) : Set (Fin n → ℝ) :=
  {d : Fin n → ℝ | ∃ w : Fin k → Fin n → ℝ, (∀ i, w i ∈ A) ∧ d = levelDigit T k w}

lemma levelDigitSet_def (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) (k : ℕ) :
    levelDigitSet T A k =
      {d : Fin n → ℝ | ∃ w : Fin k → Fin n → ℝ, (∀ i, w i ∈ A) ∧ d = levelDigit T k w} := rfl

@[simp, grind =] lemma mem_levelDigitSet_iff {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {k : ℕ} {d : Fin n → ℝ} :
    d ∈ levelDigitSet T A k ↔ ∃ w : Fin k → Fin n → ℝ, (∀ i, w i ∈ A) ∧ d = levelDigit T k w :=
  Iff.rfl

@[simp] lemma levelDigitSet_one (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    levelDigitSet T A 1 = A := by
  ext d; simp only [mem_levelDigitSet_iff, levelDigit_one]
  exact ⟨fun ⟨w, hw, hd⟩ ↦ hd ▸ hw 0, fun hd ↦ ⟨fun _ ↦ d, fun _ ↦ hd, rfl⟩⟩

end ExpandingMatrix

section SelfAffineAttractorProperties

open Filter Set TopologicalSpace Matrix
open scoped NNReal Topology
variable {n : ℕ}

private lemma summable_geometric_inv_pow {η : ℝ} (hη : 1 < η) :
    Summable (fun i : ℕ ↦ (η ^ i)⁻¹) := by
  simpa [inv_pow] using
    summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hη)

/-- For $\eta > 1$, $(\eta^l)^{-1} \to 0$ as $l \to \infty$. -/
lemma tendsto_pow_inv_atTop_zero {η : ℝ} (hη : 1 < η) :
    Tendsto (fun l : ℕ ↦ (η ^ l)⁻¹) atTop (𝓝 0) :=
  (summable_geometric_inv_pow hη).tendsto_atTop_zero

/-- Geometric bound $\|(T^{-1})^{i + 1} v\| \le c B \eta^{-1} (\eta^i)^{-1}$ from an operator-norm
bound on `Dynamics.matrixInvCLM`. -/
private lemma norm_inv_pow_succ_mulVec_le {T : Matrix (Fin n) (Fin n) ℝ} {c η B : ℝ}
    (hc : 0 < c) (hη : 1 < η) (hbound : ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹)
    {v : Fin n → ℝ} (hv : ‖v‖ ≤ B) (i : ℕ) :
    ‖(T⁻¹ ^ (i + 1)) *ᵥ v‖ ≤ c * B * η⁻¹ * (η ^ i)⁻¹ := by
  calc ‖(T⁻¹ ^ (i + 1)) *ᵥ v‖
      ≤ c * (η ^ (i + 1))⁻¹ * ‖v‖ := IsExpandingMatrix.norm_mulVec_pow_le hbound (i + 1) v
    _ ≤ c * (η ^ (i + 1))⁻¹ * B :=
        mul_le_mul_of_nonneg_left hv
          (mul_nonneg hc.le (inv_nonneg.mpr (pow_nonneg (by linarith) _)))
    _ = c * B * η⁻¹ * (η ^ i)⁻¹ := by rw [_root_.pow_succ, mul_inv]; ring

/-- If $T$ is expanding and $\|\omega_i\| \le M$ for all $i$, then
$\sum_{i = 0}^\infty \|(T^{-1})^{i + 1} \omega_i\| < \infty$. -/
theorem summable_norm_radixCoding_term {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {ω : ℕ → Fin n → ℝ} {M : ℝ} (hM : ∀ i, ‖ω i‖ ≤ M) :
    Summable (fun i : ℕ ↦ ‖(T⁻¹ ^ (i + 1)) *ᵥ (ω i)‖) := by
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ norm_inv_pow_succ_mulVec_le hc hη hbound (hM i) i)
    ((summable_geometric_inv_pow hη).mul_left (c * M * η⁻¹))

/-- If $T$ is expanding and $\omega$ is bounded, $\sum_{i = 0}^\infty (T^{-1})^{i + 1} \omega_i$ is
summable in $\mathbb{R}^n$. -/
theorem summable_radixCoding_term {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {ω : ℕ → Fin n → ℝ} {M : ℝ} (hM : ∀ i, ‖ω i‖ ≤ M) :
    Summable (fun i : ℕ ↦ (T⁻¹ ^ (i + 1)) *ᵥ (ω i)) :=
  (summable_norm_radixCoding_term hT hM).of_norm

/-- Shift identity $S_{T, m + 1}(\omega) + (T^{-1})^{m + 1} y =
f_{T, \omega_0}(S_{T, m}(\sigma\omega) + (T^{-1})^m y)$. -/
lemma radixPartialSum_succ_shift (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (ω : ℕ → Fin n → ℝ)
    (y : Fin n → ℝ) :
    radixPartialSum T (m + 1) ω + (T⁻¹ ^ (m + 1)) *ᵥ y =
      affineIFSMap T (ω 0) (radixPartialSum T m (fun i ↦ ω (i + 1)) + (T⁻¹ ^ m) *ᵥ y) := by
  rw [radixPartialSum, Finset.sum_range_succ', pow_one, affineIFSMap_eq_add, mulVec_add,
    mulVec_mulVec, ← _root_.pow_succ', radixPartialSum, mulVec_sum]
  have hsum : (∑ x ∈ Finset.range m, T⁻¹ *ᵥ ((T⁻¹ ^ (x + 1)) *ᵥ ω (x + 1))) =
      ∑ x ∈ Finset.range m, (T⁻¹ ^ (x + 1 + 1)) *ᵥ ω (x + 1) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mulVec_mulVec, ← _root_.pow_succ']
  rw [hsum]; abel

private lemma tendsto_inv_pow_mulVec_zero {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {z : ℕ → Fin n → ℝ} {B : ℝ} (hz : ∀ m, ‖z m‖ ≤ B) :
    Tendsto (fun m : ℕ ↦ (T⁻¹ ^ m) *ᵥ (z m)) atTop (𝓝 0) := by
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  refine squeeze_zero_norm (fun m ↦ ?_)
    (by simpa using (tendsto_pow_inv_atTop_zero hη).const_mul (c * B))
  calc ‖(T⁻¹ ^ m) *ᵥ (z m)‖
      ≤ c * (η ^ m)⁻¹ * ‖z m‖ := IsExpandingMatrix.norm_mulVec_pow_le hbound m (z m)
    _ ≤ c * B * (η ^ m)⁻¹ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hz m) hc.le) (inv_nonneg.mpr (pow_nonneg (by linarith) m))

/-- If $T$ is expanding and $\omega, z$ are bounded sequences in $\mathbb{R}^n$, then
$S_{T, m}(\omega) + (T^{-1})^m z_m \to \pi_T(\omega)$ as $m \to \infty$. -/
theorem tendsto_radixPartialSum_add {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {ω z : ℕ → Fin n → ℝ} {M B : ℝ} (hM : ∀ i, ‖ω i‖ ≤ M) (hz : ∀ m, ‖z m‖ ≤ B) :
    Tendsto (fun m : ℕ ↦ radixPartialSum T m ω + (T⁻¹ ^ m) *ᵥ (z m))
      atTop (𝓝 (radixCodingMap T ω)) := by
  simpa [radixPartialSum, radixCodingMap] using
    (summable_radixCoding_term hT hM).hasSum.tendsto_sum_nat.add (tendsto_inv_pow_mulVec_zero hT hz)

/-- If $T$ is expanding and $A \subseteq \mathbb{R}^n$ is bounded, then $\pi_{T, A} :
(\mathbb{N} \to A) \to \mathbb{R}^n$ is continuous for the product topology. -/
theorem continuous_selfAffineCodingMap {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A) :
    Continuous (selfAffineCodingMap T A) := by
  rcases hA.exists_norm_le with ⟨M, hM⟩
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  refine continuous_tsum (fun i ↦ ?_)
    ((summable_geometric_inv_pow hη).mul_left (c * max M 0 * η⁻¹)) fun i ω ↦
      norm_inv_pow_succ_mulVec_le hc hη hbound ((hM (ω i) (ω i).property).trans (le_max_left M 0)) i
  have hstep : (fun ω : ℕ → A ↦ (T⁻¹ ^ (i + 1)) *ᵥ (ω i : Fin n → ℝ)) =
      fun ω : ℕ → A ↦ (matrixInvCLM T ^ (i + 1)) (ω i : Fin n → ℝ) := by
    ext ω j; rw [matrixInvCLM_pow_apply]
  exact hstep ▸ (matrixInvCLM T ^ (i + 1)).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply i))

/-- Prepending $a \in \mathbb{R}^n$ to a bounded sequence $\omega : \mathbb{N} \to \mathbb{R}^n$
satisfies $\pi_T(a :: \omega) = f_{T, a}(\pi_T(\omega))$. -/
theorem radixCodingMap_cons {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    (a : Fin n → ℝ) {ω : ℕ → Fin n → ℝ} {M : ℝ} (hM : ∀ i, ‖ω i‖ ≤ M) :
    radixCodingMap T (fun k ↦ Nat.casesOn k a ω) = affineIFSMap T a (radixCodingMap T ω) := by
  have hM' : ∀ k, ‖(fun k ↦ Nat.casesOn k a ω : ℕ → Fin n → ℝ) k‖ ≤ max ‖a‖ M := fun k ↦ by
    cases k with
    | zero => exact le_max_left _ _
    | succ i => exact (hM i).trans (le_max_right _ _)
  rw [radixCodingMap_apply, (summable_radixCoding_term hT hM').tsum_eq_zero_add]
  simp only [Nat.rec_zero, zero_add, pow_one]
  have hlin : (fun i : ℕ ↦ (T⁻¹ ^ (i + 1 + 1)) *ᵥ (ω i)) =
      fun i ↦ matrixInvCLM T ((T⁻¹ ^ (i + 1)) *ᵥ (ω i)) := by
    ext i j; rw [_root_.pow_succ', ← mulVec_mulVec, matrixInvCLM_apply]
  rw [hlin, ← (matrixInvCLM T).map_tsum (summable_radixCoding_term hT hM), matrixInvCLM_apply,
    ← radixCodingMap_apply, affineIFSMap_eq_add, add_comm]

/-- Shift equivariance $\pi_{T, A}(a :: \omega) = f_{T, a}(\pi_{T, A}(\omega))$ for bounded $A$. -/
theorem selfAffineCodingMap_cons {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A) (a : A) (ω : ℕ → A) :
    selfAffineCodingMap T A (fun k ↦ Nat.casesOn k a ω) =
      affineIFSMap T (a : Fin n → ℝ) (selfAffineCodingMap T A ω) := by
  rcases hA.exists_norm_le with ⟨M, hM⟩
  have hcoe : (fun i : ℕ ↦ ((Nat.casesOn i a ω : A) : Fin n → ℝ)) =
      fun i : ℕ ↦ Nat.casesOn i (a : Fin n → ℝ) (fun k ↦ (ω k : Fin n → ℝ)) := by
    ext i j; cases i <;> rfl
  rw [selfAffineCodingMap, hcoe,
    radixCodingMap_cons hT (a : Fin n → ℝ) (fun i ↦ hM (ω i) (ω i).property), selfAffineCodingMap]

/-- For expanding $T$ with $\det(T - I_n)$ invertible, $\pi_T(\mathrm{const}\,a) =
(T - I_n)^{-1} a$. -/
theorem radixCodingMap_const {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    (hT1 : IsUnit (T - 1).det) (a : Fin n → ℝ) :
    radixCodingMap T (fun _ ↦ a) = (T - 1)⁻¹ *ᵥ a := by
  have hcons := radixCodingMap_cons hT a (ω := fun _ ↦ a) (M := ‖a‖) (fun _ ↦ le_rfl)
  rw [show (fun k : ℕ ↦ Nat.casesOn k a (fun _ ↦ a)) = fun _ ↦ a by ext k j; cases k <;> rfl]
    at hcons
  have hmul : T *ᵥ radixCodingMap T (fun _ ↦ a) = radixCodingMap T (fun _ ↦ a) + a := by
    simpa [affineIFSMap_apply, mulVec_mulVec, mul_nonsing_inv T hT.isUnit_det] using
      congrArg (T *ᵥ ·) hcons
  have hsub : (T - 1) *ᵥ radixCodingMap T (fun _ ↦ a) = a := by
    rw [sub_mulVec, one_mulVec, hmul, add_sub_cancel_left]
  calc radixCodingMap T (fun _ ↦ a)
      = ((T - 1)⁻¹ * (T - 1)) *ᵥ radixCodingMap T (fun _ ↦ a) := by
        rw [nonsing_inv_mul (T - 1) hT1, one_mulVec]
    _ = (T - 1)⁻¹ *ᵥ a := by rw [← mulVec_mulVec, hsub]

/-- If $T$ is expanding and $A \subseteq \mathbb{R}^n$ is finite, then $F(T, A)$ is compact. -/
theorem isCompact_selfAffineAttractor {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA : A.Finite) : IsCompact (selfAffineAttractor T A) :=
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  isCompact_range (continuous_selfAffineCodingMap hT hA.isBounded)

/-- If $T$ is expanding and $A \subseteq \mathbb{R}^n$ is finite, then $F(T, A)$ is bounded. -/
theorem isBounded_selfAffineAttractor {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA : A.Finite) : Bornology.IsBounded (selfAffineAttractor T A) :=
  (isCompact_selfAffineAttractor hT hA).isBounded

/-- If $A \subseteq \mathbb{R}^n$ is nonempty, then $F(T, A)$ is nonempty. -/
theorem selfAffineAttractor_nonempty {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    (hA : A.Nonempty) : (selfAffineAttractor T A).Nonempty :=
  let ⟨a, ha⟩ := hA; ⟨selfAffineCodingMap T A (fun _ ↦ ⟨a, ha⟩), ⟨fun _ ↦ ⟨a, ha⟩, rfl⟩⟩

/-- For expanding $T$ and bounded $A \subseteq \mathbb{R}^n$,
$F(T, A) = \bigcup_{a \in A} f_{T, a}(F(T, A))$. -/
theorem selfAffineAttractor_eq_biUnion_affineIFSMap {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A) :
    selfAffineAttractor T A = ⋃ a ∈ A, affineIFSMap T a '' selfAffineAttractor T A := by
  ext x; simp only [selfAffineAttractor, mem_range, mem_iUnion, mem_image, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, rfl⟩
    refine ⟨(ω 0 : Fin n → ℝ), (ω 0).property, _, ⟨fun i ↦ ω (i + 1), rfl⟩, ?_⟩
    rw [← selfAffineCodingMap_cons hT hA (ω 0) (fun i ↦ ω (i + 1))]
    congr 1; ext k; cases k <;> rfl
  · rintro ⟨a, ha, _, ⟨ω, rfl⟩, rfl⟩
    exact ⟨fun k ↦ Nat.casesOn k ⟨a, ha⟩ ω, selfAffineCodingMap_cons hT hA ⟨a, ha⟩ ω⟩

/-- Uniqueness: if $T$ is expanding, $A \subseteq \mathbb{R}^n$ is bounded, and $K$ is nonempty and
compact with $K = \bigcup_{a \in A} f_{T, a}(K)$, then $K = F(T, A)$. -/
theorem eq_selfAffineAttractor_of_isCompact_fixed {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A)
    {K : Set (Fin n → ℝ)} (hK_compact : IsCompact K) (hK_ne : K.Nonempty)
    (hK_fixed : K = ⋃ a ∈ A, affineIFSMap T a '' K) :
    K = selfAffineAttractor T A := by
  rcases hA.exists_norm_le with ⟨M, hM⟩
  rcases hK_compact.isBounded.exists_norm_le with ⟨B, hB⟩
  rcases hK_ne with ⟨x₀, hx₀⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hex : ∀ y : K, ∃ p : A × K, (y : Fin n → ℝ) = affineIFSMap T p.1.val p.2.val := fun y ↦ by
      have hy : (y : Fin n → ℝ) ∈ ⋃ a ∈ A, affineIFSMap T a '' K := hK_fixed ▸ y.property
      simp only [mem_iUnion, mem_image, exists_prop] at hy
      rcases hy with ⟨a, ha, z, hz, hy_eq⟩; exact ⟨(⟨a, ha⟩, ⟨z, hz⟩), hy_eq.symm⟩
    choose stepFn hstepFn using hex
    let zSeq : ℕ → K := fun m ↦ (fun y : K ↦ (stepFn y).2)^[m] ⟨x, hx⟩
    let ωSeq : ℕ → Fin n → ℝ := fun i ↦ ((stepFn (zSeq i)).1 : Fin n → ℝ)
    have hωA : ∀ i, ωSeq i ∈ A := fun i ↦ ((stepFn (zSeq i)).1).property
    have h_iter : ∀ m : ℕ,
        x = radixPartialSum T m ωSeq + (T⁻¹ ^ m) *ᵥ (zSeq m : Fin n → ℝ) := fun m ↦ by
      induction m with
      | zero => simp [zSeq, radixPartialSum_zero]
      | succ m ih =>
        have hzm : (zSeq m : Fin n → ℝ) = affineIFSMap T (ωSeq m) (zSeq (m + 1) : Fin n → ℝ) := by
          have h2 : zSeq (m + 1) = (stepFn (zSeq m)).2 :=
            Function.iterate_succ_apply' (fun y : K ↦ (stepFn y).2) m ⟨x, hx⟩
          rw [h2]; exact hstepFn (zSeq m)
        rw [ih, radixPartialSum_succ, hzm, affineIFSMap_eq_add, mulVec_add, mulVec_mulVec,
          ← _root_.pow_succ, mulVec_mulVec, ← _root_.pow_succ, add_assoc,
          add_comm ((T⁻¹ ^ (m + 1)) *ᵥ (ωSeq m))]
    have hconv := tendsto_radixPartialSum_add hT (fun i ↦ hM (ωSeq i) (hωA i))
      (fun m ↦ hB (zSeq m) (zSeq m).property)
    exact mem_selfAffineAttractor_iff.mpr ⟨ωSeq, hωA,
      tendsto_nhds_unique hconv (by simp only [← h_iter, tendsto_const_nhds])⟩
  · rcases mem_selfAffineAttractor_iff.mp hx with ⟨ω, hω, rfl⟩
    have hmem : ∀ (m : ℕ) (ω' : ℕ → Fin n → ℝ), (∀ i, ω' i ∈ A) →
        radixPartialSum T m ω' + (T⁻¹ ^ m) *ᵥ x₀ ∈ K := fun m ↦ by
      induction m with
      | zero => intro _ _; simpa using hx₀
      | succ m ih =>
        intro ω' hω'
        rw [radixPartialSum_succ_shift, hK_fixed]
        exact mem_biUnion (hω' 0) ⟨_, ih (fun i ↦ ω' (i + 1)) (fun i ↦ hω' (i + 1)), rfl⟩
    exact hK_compact.isClosed.mem_of_tendsto
      (tendsto_radixPartialSum_add hT (fun i ↦ hM (ω i) (hω i)) (fun _ ↦ hB x₀ hx₀))
      (Eventually.of_forall fun m ↦ hmem m ω hω)

/-- If $\|L_{T^{-1}}\| < 1$, then $(f_{T, a})_{a \in A}$ satisfies `Dynamics.IsHyperbolicIFSWith`
with contraction factor $\|L_{T^{-1}}\| < 1$. -/
theorem isHyperbolicIFSWith_affineIFSMap {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : ‖matrixInvCLM T‖ < 1) (A : Set (Fin n → ℝ)) :
    IsHyperbolicIFSWith ‖matrixInvCLM T‖₊ (fun a : A ↦ affineIFSMap T (a : Fin n → ℝ)) := by
  rw [isHyperbolicIFSWith_iff]
  refine ⟨NNReal.coe_lt_one.mp hT, fun a ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, coe_nnNorm, affineIFSMap_apply, affineIFSMap_apply,
    ← mulVec_sub, add_sub_add_right_eq_sub, ← matrixInvCLM_apply]
  exact (matrixInvCLM T).le_opNorm (x - y)

/-- Bridge to `Dynamics.IsHyperbolicIFS.attractor`: when $T$ is expanding, $A$ is finite and
nonempty, and $(f_{T, a})_{a \in A}$ is hyperbolic, $F(T, A)$ equals `(hw.attractor : Set _)`. -/
theorem selfAffineAttractor_eq_ifsAttractor {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} [Finite A] [Nonempty A]
    (hw : IsHyperbolicIFS (fun a : A ↦ affineIFSMap T (a : Fin n → ℝ))) :
    selfAffineAttractor T A = (hw.attractor : Set (Fin n → ℝ)) :=
  (eq_selfAffineAttractor_of_isCompact_fixed hT (Set.toFinite A).isBounded hw.attractor.isCompact
    hw.attractor.nonempty
    (by rw [Set.biUnion_eq_iUnion]; exact (iUnion_image_attractor hw).symm)).symm

private lemma mul_pow_inv_pow {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (k : ℕ) :
    (T ^ k) * (T⁻¹ ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ, _root_.pow_succ', ← Matrix.mul_assoc, Matrix.mul_assoc (T ^ k),
      mul_nonsing_inv T hT, Matrix.mul_one, ih]

/-- Left inverse identity $(T^{-1})^k T^k = I_n$ for nonsingular $T \in M_n(\mathbb{R})$. -/
lemma inv_pow_mul_pow {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (k : ℕ) :
    (T⁻¹ ^ k) * (T ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ, _root_.pow_succ', ← Matrix.mul_assoc, Matrix.mul_assoc (T⁻¹ ^ k),
      nonsing_inv_mul T hT, Matrix.mul_one, ih]

/-- Nonsingular inverse commutes with powers: $(T^k)^{-1} = (T^{-1})^k$ when $\det(T)$ is a unit. -/
lemma inv_pow_eq_pow_inv {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (k : ℕ) :
    (T ^ k)⁻¹ = T⁻¹ ^ k := inv_eq_right_inv (mul_pow_inv_pow hT k)

/-- Every positive power $T^k$ ($k \ge 1$) of an expanding matrix $T$ is expanding. -/
theorem IsExpandingMatrix.pow {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {k : ℕ} (hk : 0 < k) : IsExpandingMatrix (T ^ k) := by
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  refine ⟨det_pow T k ▸ hT.isUnit_det.pow k, c, hc, η ^ k, one_lt_pow₀ hη hk.ne', fun l ↦ ?_⟩
  have hclm : (matrixInvCLM (T ^ k)) ^ l = (matrixInvCLM T) ^ (k * l) := by
    ext x i; rw [matrixInvCLM_pow_apply, inv_pow_eq_pow_inv hT.isUnit_det k, ← _root_.pow_mul,
      matrixInvCLM_pow_apply]
  rw [hclm, ← _root_.pow_mul]; exact hbound (k * l)

private lemma levelDigit_succ_cons (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (a : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) :
    levelDigit T (k + 1) (Fin.cons a w) = (T ^ k) *ᵥ a + levelDigit T k w := by
  rw [levelDigit, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.cons_zero]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [Fin.cons_succ, Fin.val_succ, show k - (i + 1) = k - 1 - (i : ℕ) by omega])

private lemma levelDigitSet_succ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) (k : ℕ) :
    levelDigitSet T A (k + 1) =
      {d : Fin n → ℝ | ∃ a ∈ A, ∃ d' ∈ levelDigitSet T A k, d = (T ^ k) *ᵥ a + d'} := by
  ext d; simp only [mem_levelDigitSet_iff, mem_ofPred]
  exact ⟨fun ⟨w, hw, hd⟩ ↦ ⟨w 0, hw 0, levelDigit T k (Fin.tail w),
      ⟨Fin.tail w, fun i ↦ hw i.succ, rfl⟩,
      by rw [hd, ← levelDigit_succ_cons, Fin.cons_self_tail w]⟩,
    fun ⟨a, ha, _, ⟨w, hw, rfl⟩, hd⟩ ↦
      ⟨Fin.cons a w, fun i ↦ Fin.cases ha hw i, hd.trans (levelDigit_succ_cons T k a w).symm⟩⟩

/-- If $A \subseteq \mathbb{R}^n$ is finite, `Dynamics.levelDigitSet T A k` is finite. -/
lemma finite_levelDigitSet {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    (hA : A.Finite) (k : ℕ) : (levelDigitSet T A k).Finite := by
  have : Finite A := hA
  refine (finite_range (fun w : Fin k → A ↦ levelDigit T k (fun i ↦ (w i : Fin n → ℝ)))).subset ?_
  rintro d ⟨w, hw, rfl⟩; exact ⟨fun i ↦ ⟨w i, hw i⟩, rfl⟩

/-- If $A \subseteq \mathbb{R}^n$ is nonempty, `Dynamics.levelDigitSet T A k` is nonempty. -/
lemma levelDigitSet_nonempty {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    (hA : A.Nonempty) (k : ℕ) : (levelDigitSet T A k).Nonempty :=
  let ⟨a, ha⟩ := hA; ⟨levelDigit T k (fun _ ↦ a), fun _ ↦ a, fun _ ↦ ha, rfl⟩

/-- Iterating $K = \bigcup_{a \in A} f_{T, a}(K)$ over $k \ge 1$ steps yields
$K = \bigcup_{d \in A_k} f_{T^k, d}(K)$. -/
theorem fixed_eq_biUnion_levelDigitSet {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {A K : Set (Fin n → ℝ)} (hK : K = ⋃ a ∈ A, affineIFSMap T a '' K) :
    ∀ k : ℕ, 0 < k → K = ⋃ d ∈ levelDigitSet T A k, affineIFSMap (T ^ k) d '' K := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [zero_add, pow_one, levelDigitSet_one]; exact hK
    · have ihk := ih hk_pos
      have hstep : ∀ a d' y : Fin n → ℝ,
          affineIFSMap (T ^ (k + 1)) ((T ^ k) *ᵥ a + d') y =
            affineIFSMap T a (affineIFSMap (T ^ k) d' y) := fun a d' y ↦ by
        rw [affineIFSMap_apply, inv_pow_eq_pow_inv hT (k + 1), _root_.pow_succ',
          ← mulVec_mulVec, affineIFSMap_apply, affineIFSMap_apply, inv_pow_eq_pow_inv hT k]
        congr 1
        rw [mulVec_add, mulVec_add, mulVec_add, mulVec_mulVec, inv_pow_mul_pow hT k, one_mulVec]
        abel
      ext x; simp only [levelDigitSet_succ, mem_iUnion, mem_ofPred, mem_image, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨a, ha, d', hd', rfl⟩, y, hy, hx⟩ ↦ ?_⟩
      · have hx1 : x ∈ ⋃ a ∈ A, affineIFSMap T a '' K := hK ▸ hx
        simp only [mem_iUnion, mem_image, exists_prop] at hx1
        rcases hx1 with ⟨a, ha, z, hz, rfl⟩
        have hz1 : z ∈ ⋃ d' ∈ levelDigitSet T A k, affineIFSMap (T ^ k) d' '' K := ihk ▸ hz
        simp only [mem_iUnion, mem_image, exists_prop] at hz1
        rcases hz1 with ⟨d', hd', y, hy, rfl⟩
        exact ⟨(T ^ k) *ᵥ a + d', ⟨a, ha, d', hd', rfl⟩, y, hy, hstep a d' y⟩
      · rw [← hx, hstep a d' y, hK]
        exact mem_biUnion ha
          ⟨affineIFSMap (T ^ k) d' y, ihk.symm ▸ mem_biUnion hd' ⟨y, hy, rfl⟩, rfl⟩

/-- Level-$k$ aggregation invariance: for expanding $T$, finite nonempty $A$, and $k \ge 1$,
$F(T^k, A_k) = F(T, A)$. -/
theorem selfAffineAttractor_pow_levelDigitSet {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (hA_ne : A.Nonempty)
    {k : ℕ} (hk : 0 < k) :
    selfAffineAttractor (T ^ k) (levelDigitSet T A k) = selfAffineAttractor T A :=
  (eq_selfAffineAttractor_of_isCompact_fixed (hT.pow hk)
    (finite_levelDigitSet hA_fin k).isBounded (isCompact_selfAffineAttractor hT hA_fin)
    (selfAffineAttractor_nonempty hA_ne)
    (fixed_eq_biUnion_levelDigitSet hT.isUnit_det
      (selfAffineAttractor_eq_biUnion_affineIFSMap hT hA_fin.isBounded) k hk)).symm

private lemma conj_inv_pow {T P : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (hP : IsUnit P.det)
    (l : ℕ) : (P⁻¹ * T * P)⁻¹ ^ l = P⁻¹ * (T⁻¹ ^ l) * P := by
  have hinv : (P⁻¹ * T * P)⁻¹ = P⁻¹ * T⁻¹ * P := inv_eq_right_inv <| by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P⁻¹, mul_nonsing_inv P hP, Matrix.one_mul,
      ← Matrix.mul_assoc T T⁻¹, mul_nonsing_inv T hT, nonsing_inv_mul P hP]
  rw [hinv]
  induction l with
  | zero => rw [_root_.pow_zero, _root_.pow_zero, Matrix.mul_one, nonsing_inv_mul P hP]
  | succ l ih =>
    calc (P⁻¹ * T⁻¹ * P) ^ (l + 1)
        = P⁻¹ * (T⁻¹ ^ l) * (P * P⁻¹) * T⁻¹ * P := by
          rw [_root_.pow_succ, ih]; simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (T⁻¹ ^ (l + 1)) * P := by
          rw [mul_nonsing_inv P hP, Matrix.mul_one, Matrix.mul_assoc P⁻¹ (T⁻¹ ^ l) T⁻¹,
            ← _root_.pow_succ]

/-- Conjugating an expanding matrix $T$ by a nonsingular matrix $P$ yields an expanding matrix
$P^{-1} T P$. -/
theorem IsExpandingMatrix.conj {T P : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    (hP : IsUnit P.det) : IsExpandingMatrix (P⁻¹ * T * P) := by
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  have hdet : IsUnit (P⁻¹ * T * P).det := by
    rw [det_mul, det_mul, det_nonsing_inv]; exact (hP.ringInverse.mul hT.isUnit_det).mul hP
  let C : ℝ := ‖matrixInvCLM P‖ * c * ‖matrixToCLM P‖ + 1
  refine ⟨hdet, C, by positivity, η, hη, fun l ↦ ?_⟩
  have hclm : (matrixInvCLM (P⁻¹ * T * P)) ^ l =
      (matrixInvCLM P).comp (((matrixInvCLM T) ^ l).comp (matrixToCLM P)) := by
    ext x i
    rw [matrixInvCLM_pow_apply, conj_inv_pow hT.isUnit_det hP l, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, matrixToCLM_apply, matrixInvCLM_pow_apply,
      matrixInvCLM_apply, mulVec_mulVec, mulVec_mulVec]
  rw [hclm]
  calc ‖(matrixInvCLM P).comp (((matrixInvCLM T) ^ l).comp (matrixToCLM P))‖
      ≤ ‖matrixInvCLM P‖ * (‖(matrixInvCLM T) ^ l‖ * ‖matrixToCLM P‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖matrixInvCLM P‖ * ((c * (η ^ l)⁻¹) * ‖matrixToCLM P‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbound l) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ C * (η ^ l)⁻¹ := by
        rw [show ‖matrixInvCLM P‖ * ((c * (η ^ l)⁻¹) * ‖matrixToCLM P‖) =
          (‖matrixInvCLM P‖ * c * ‖matrixToCLM P‖) * (η ^ l)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right (by linarith)
          (inv_nonneg.mpr (pow_nonneg (by linarith) l))

/-- Linear conjugation: for expanding $T$, nonsingular $P$, and bounded $A \subseteq \mathbb{R}^n$,
$P^{-1} F(T, A) = F(P^{-1} T P, P^{-1} A)$. -/
theorem selfAffineAttractor_conj {T P : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) (hP : IsUnit P.det) {A : Set (Fin n → ℝ)}
    (hA : Bornology.IsBounded A) :
    (fun x ↦ P⁻¹ *ᵥ x) '' selfAffineAttractor T A =
      selfAffineAttractor (P⁻¹ * T * P) ((fun x ↦ P⁻¹ *ᵥ x) '' A) := by
  rcases hA.exists_norm_le with ⟨M, hM⟩
  have h_radix : ∀ ω : ℕ → Fin n → ℝ, (∀ i, ω i ∈ A) →
      radixCodingMap (P⁻¹ * T * P) (fun i ↦ P⁻¹ *ᵥ (ω i)) =
        P⁻¹ *ᵥ radixCodingMap T ω := fun ω hω ↦ by
    have hterm : (fun i : ℕ ↦ ((P⁻¹ * T * P)⁻¹ ^ (i + 1)) *ᵥ (P⁻¹ *ᵥ (ω i))) =
        fun i ↦ matrixInvCLM P ((T⁻¹ ^ (i + 1)) *ᵥ (ω i)) := by
      ext i j
      rw [conj_inv_pow hT.isUnit_det hP (i + 1), mulVec_mulVec, Matrix.mul_assoc,
        mul_nonsing_inv P hP, Matrix.mul_one, ← mulVec_mulVec, matrixInvCLM_apply]
    rw [radixCodingMap_apply, hterm,
      ← (matrixInvCLM P).map_tsum (summable_radixCoding_term hT (fun i ↦ hM (ω i) (hω i))),
      matrixInvCLM_apply, radixCodingMap_apply]
  ext y; simp only [mem_image, mem_selfAffineAttractor_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    exact ⟨fun i ↦ P⁻¹ *ᵥ (ω i), fun i ↦ ⟨ω i, hω i, rfl⟩, h_radix ω hω⟩
  · rintro ⟨ω', hω', rfl⟩
    choose ω hω hω_eq using hω'
    rw [show ω' = fun i ↦ P⁻¹ *ᵥ (ω i) from funext fun i ↦ (hω_eq i).symm, h_radix ω hω]
    exact ⟨radixCodingMap T ω, ⟨ω, hω, rfl⟩, rfl⟩

end SelfAffineAttractorProperties

end Dynamics
