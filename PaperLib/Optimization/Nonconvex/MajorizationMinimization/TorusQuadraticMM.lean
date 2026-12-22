module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Quadratic Majorization–Minimization on the Complex Unit Torus

Quadratic majorization–minimization (MM) over the complex unit torus
$\mathbb{T}^M = \{v : M \to \mathbb{C} \mid \forall i, \|v_i\| = 1\}$ and trace–Hadamard
quadratic compression for diagonal-scaling Frobenius least-squares problems:

1. **Complex unit torus & quadratic objective**:
   - `PaperLib.Optimization.unitTorus`: the complex unit torus
     $\{v : M \to \mathbb{C} \mid \forall i, \|v_i\| = 1\}$.
   - `PaperLib.Optimization.unitTorusQuadObj`: real-valued quadratic objective
     $f(v) = \mathrm{Re}(v^H \Omega v) - 2\,\mathrm{Re}(v \cdot \varphi)$.
   - `PaperLib.Optimization.unitTorusQuadMajorizer`: separable quadratic surrogate
     $g(v \mid v_0) = \lambda |M| - 2\,\mathrm{Re}(v^H ((\lambda I - \Omega)v_0 + \varphi^*))
     + \mathrm{Re}(v_0^H (\lambda I - \Omega)v_0)$.
2. **Quadratic majorization & spectral / trace curvature bounds**:
   - `PaperLib.Optimization.unitTorusQuadMajorizer_sub_obj_eq`: exact remainder identity
     $g(v \mid v_0) - f(v) = \mathrm{Re}((v - v_0)^H (\lambda I - \Omega)(v - v_0))$
     for Hermitian $\Omega$ and $v \in \mathbb{T}^M$.
   - `PaperLib.Optimization.unitTorusQuadMajorizer_self`: exact tangency $g(v_0 \mid v_0) = f(v_0)$.
   - `PaperLib.Optimization.unitTorusQuadObj_le_majorizer`: global majorization
     $f(v) \le g(v \mid v_0)$ on $\mathbb{T}^M$ whenever $\lambda I - \Omega \succeq 0$.
   - `PaperLib.Optimization.posSemidef_trace_smul_one_sub`,
     `PaperLib.Optimization.maxEigenvalueBound`,
     `PaperLib.Optimization.unitTorusSpectralBound`,
     `PaperLib.Optimization.posSemidef_maxEigenvalueBound_smul_one_sub`,
     `PaperLib.Optimization.posSemidef_unitTorusSpectralBound_smul_one_sub`: canonical trace and
     maximum eigenvalue curvature witnesses certifying $\lambda I - \Omega \succeq 0$.
3. **Closed-form phase alignment & MM descent**:
   - `PaperLib.Optimization.unitPhaseAlign`: entrywise phase projection
     $c_i \mapsto \exp(\arg(c_i)\sqrt{-1})$ onto $\mathbb{T}^M$, achieving
     $\mathrm{Re}(v^H c) \le \sum_i \|c_i\|$ with equality at $v = \mathrm{unitPhaseAlign}(c)$.
   - `PaperLib.Optimization.unitTorusQuadMMStep`,
     `PaperLib.Optimization.isMinOn_unitTorusQuadMajorizer_mmStep`,
     `PaperLib.Optimization.unitTorusQuadObj_mmStep_le`: closed-form majorizer minimization and
     monotone objective descent $f(v^{(t+1)}) \le f(v^{(t)})$ on $\mathbb{T}^M$.
4. **Trace–Hadamard quadratic compression identities**:
   - `PaperLib.Optimization.trace_diagonal_conjTranspose_mul_diagonal_mul`:
     $\mathrm{tr}(\mathrm{diag}(v)^H P\,\mathrm{diag}(v)\,Q) = v^H ((P \odot Q^T) v)$.
   - `PaperLib.Optimization.trace_diagonal_mul`:
     $\mathrm{tr}(\mathrm{diag}(v)\,R) = v \cdot \mathrm{diag}(R)$.
   - `PaperLib.Optimization.posSemidef_hadamard_transpose`: preservation of positive
     semidefiniteness under $(P, Q) \mapsto P \odot Q^T$, compressing
     $\|A\,\mathrm{diag}(v)\,B - C\|_F^2$ to `PaperLib.Optimization.unitTorusQuadObj`
     (`PaperLib.Optimization.trace_frobenius_diagonal_compression`).
5. **Concrete `Fin 1` and `Fin 2` witnesses & sign-flip sharpness counterexamples**:
   - Explicit `Fin 1` and non-diagonal Hermitian `Fin 2` benchmarks verifying exact majorization,
     global optimality of `PaperLib.Optimization.unitPhaseAlign`, strict monotone MM descent, and
     global maximization (strict suboptimality) when $+\,\varphi^*$ is replaced by $-\,\varphi^*$.

## Main declarations

- `PaperLib.Optimization.unitTorus`, `PaperLib.Optimization.unitTorus_def`,
  `PaperLib.Optimization.mem_unitTorus_iff`,
  `PaperLib.Optimization.star_dotProduct_self_of_mem_unitTorus`.
- `PaperLib.Optimization.unitTorusQuadObj`, `PaperLib.Optimization.unitTorusQuadObj_def`,
  `PaperLib.Optimization.unitTorusQuadObj_apply`.
- `PaperLib.Optimization.unitTorusQuadMajorizer`,
  `PaperLib.Optimization.unitTorusQuadMajorizer_def`,
  `PaperLib.Optimization.unitTorusQuadMajorizer_sub_obj_eq`,
  `PaperLib.Optimization.unitTorusQuadMajorizer_self`,
  `PaperLib.Optimization.unitTorusQuadObj_le_majorizer`.
- `PaperLib.Optimization.posSemidef_trace_smul_one_sub`, `PaperLib.Optimization.maxEigenvalueBound`,
  `PaperLib.Optimization.unitTorusSpectralBound`,
  `PaperLib.Optimization.posSemidef_maxEigenvalueBound_smul_one_sub`,
  `PaperLib.Optimization.posSemidef_unitTorusSpectralBound_smul_one_sub`.
- `PaperLib.Optimization.unitPhaseAlign`, `PaperLib.Optimization.unitPhaseAlign_def`,
  `PaperLib.Optimization.unitPhaseAlign_apply`,
  `PaperLib.Optimization.unitPhaseAlign_mem_unitTorus`,
  `PaperLib.Optimization.star_unitPhaseAlign_mul_self`,
  `PaperLib.Optimization.re_star_dotProduct_le_sum_norm`,
  `PaperLib.Optimization.re_star_unitPhaseAlign_dotProduct`.
- `PaperLib.Optimization.unitTorusQuadMMStep`, `PaperLib.Optimization.unitTorusQuadMMStep_def`,
  `PaperLib.Optimization.unitTorusQuadMMStep_mem_unitTorus`,
  `PaperLib.Optimization.isMinOn_unitTorusQuadMajorizer_mmStep`,
  `PaperLib.Optimization.isMaxOn_unitTorusQuadMajorizer_neg_sign`,
  `PaperLib.Optimization.unitTorusQuadObj_mmStep_le`.
- `PaperLib.Optimization.trace_diagonal_conjTranspose_mul_diagonal_mul`,
  `PaperLib.Optimization.trace_diagonal_mul`, `PaperLib.Optimization.posSemidef_hadamard_transpose`,
  `PaperLib.Optimization.trace_frobenius_diagonal_compression`.
- `PaperLib.Optimization.torusBenchFin1_majorizer_self`,
  `PaperLib.Optimization.torusBenchFin1_strict_majorization`,
  `PaperLib.Optimization.torusBenchFin1_mmStep_isMinOn_and_strict_descent`,
  `PaperLib.Optimization.torusBenchFin1_signFlip_isMaxOn_and_strict_suboptimal`,
  `PaperLib.Optimization.torusBenchFin2_exact_majorization_and_mmStep`,
  `PaperLib.Optimization.torusBenchFin2_signFlip_globalMax_and_strict_suboptimal`.

## References

* Meng Hua, Chenghong Bian, Haotian Wu, Deniz Gündüz, *Realizing Fully-Connected Layers Over the
  Air via Reconfigurable Intelligent Surfaces*, arXiv:2505.01170 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Matrix Set
open scoped Matrix ComplexOrder

namespace PaperLib.Optimization

section UnitTorusAndObjective

/-! ### 1. Complex unit torus and quadratic objective -/

/-- The complex unit torus $\{v : M \to \mathbb{C} \mid \forall i, \|v_i\| = 1\}$. -/
def unitTorus (M : Type*) : Set (M → ℂ) :=
  {v | ∀ i, ‖v i‖ = 1}

/-- Definitional equation for `PaperLib.Optimization.unitTorus`. -/
theorem unitTorus_def (M : Type*) :
    unitTorus M = {v : M → ℂ | ∀ i, ‖v i‖ = 1} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.unitTorus`. -/
theorem mem_unitTorus_iff {M : Type*} {v : M → ℂ} :
    v ∈ unitTorus M ↔ ∀ i, ‖v i‖ = 1 := by
  rfl

/-- The constant vector `1` belongs to `PaperLib.Optimization.unitTorus M`. -/
theorem one_mem_unitTorus (M : Type*) : (1 : M → ℂ) ∈ unitTorus M := by
  intro _
  exact norm_one

/-- Every complex unit torus `PaperLib.Optimization.unitTorus M` is nonempty. -/
theorem nonempty_unitTorus (M : Type*) : (unitTorus M).Nonempty :=
  ⟨1, one_mem_unitTorus M⟩

/-- Negation preserves membership in `PaperLib.Optimization.unitTorus M`. -/
theorem neg_mem_unitTorus {M : Type*} {v : M → ℂ} (hv : v ∈ unitTorus M) :
    -v ∈ unitTorus M := by
  intro i
  simpa using hv i

/-- Each entry of a point on `PaperLib.Optimization.unitTorus M` satisfies
$\overline{v_i} v_i = 1$. -/
theorem star_mul_self_of_mem_unitTorus {M : Type*} {v : M → ℂ} (hv : v ∈ unitTorus M) (i : M) :
    star (v i) * v i = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', hv i]
  norm_num

/-- Each entry of a point on `PaperLib.Optimization.unitTorus M` satisfies
$v_i \overline{v_i} = 1$. -/
theorem mul_star_self_of_mem_unitTorus {M : Type*} {v : M → ℂ} (hv : v ∈ unitTorus M) (i : M) :
    v i * star (v i) = 1 := by
  rw [mul_comm, star_mul_self_of_mem_unitTorus hv i]

/-- On the complex unit torus `PaperLib.Optimization.unitTorus M`, $v^H v = |M|$. -/
theorem star_dotProduct_self_of_mem_unitTorus {M : Type*} [Fintype M] {v : M → ℂ}
    (hv : v ∈ unitTorus M) :
    star v ⬝ᵥ v = (Fintype.card M : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_self_of_mem_unitTorus hv, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Real part of $v^H v$ on `PaperLib.Optimization.unitTorus M`. -/
theorem re_star_dotProduct_self_of_mem_unitTorus {M : Type*} [Fintype M] {v : M → ℂ}
    (hv : v ∈ unitTorus M) :
    RCLike.re (star v ⬝ᵥ v) = (Fintype.card M : ℝ) := by
  rw [star_dotProduct_self_of_mem_unitTorus hv]
  simp

/-- Real-valued complex quadratic objective
$f(v) = \mathrm{Re}(v^H \Omega v) - 2\,\mathrm{Re}(v \cdot \varphi)$ over $M \to \mathbb{C}$. -/
noncomputable def unitTorusQuadObj {M : Type*} [Fintype M] (Ω : Matrix M M ℂ) (φ : M → ℂ)
    (v : M → ℂ) : ℝ :=
  RCLike.re (star v ⬝ᵥ (Ω *ᵥ v)) - 2 * RCLike.re (v ⬝ᵥ φ)

/-- Definitional equation for `PaperLib.Optimization.unitTorusQuadObj`. -/
theorem unitTorusQuadObj_def {M : Type*} [Fintype M] (Ω : Matrix M M ℂ) (φ : M → ℂ)
    (v : M → ℂ) :
    unitTorusQuadObj Ω φ v =
      RCLike.re (star v ⬝ᵥ (Ω *ᵥ v)) - 2 * RCLike.re (v ⬝ᵥ φ) := by
  rfl

/-- Evaluation lemma for `PaperLib.Optimization.unitTorusQuadObj`. -/
theorem unitTorusQuadObj_apply {M : Type*} [Fintype M] (Ω : Matrix M M ℂ) (φ : M → ℂ)
    (v : M → ℂ) :
    unitTorusQuadObj Ω φ v =
      RCLike.re (star v ⬝ᵥ (Ω *ᵥ v)) - 2 * RCLike.re (v ⬝ᵥ φ) := by
  rfl

/-- Separable quadratic MM surrogate centered at $v_0$ with curvature parameter $\lambda$:
$g(v \mid v_0) = \lambda |M| - 2\,\mathrm{Re}(v^H ((\lambda I - \Omega)v_0 + \varphi^*))
+ \mathrm{Re}(v_0^H (\lambda I - \Omega)v_0)$. -/
noncomputable def unitTorusQuadMajorizer {M : Type*} [Fintype M] [DecidableEq M]
    (Ω : Matrix M M ℂ) (φ : M → ℂ) (lam : ℝ) (v₀ v : M → ℂ) : ℝ :=
  lam * (Fintype.card M : ℝ) -
    2 * RCLike.re (star v ⬝ᵥ (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀ + star φ)) +
    RCLike.re (star v₀ ⬝ᵥ (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀))

/-- Definitional equation for `PaperLib.Optimization.unitTorusQuadMajorizer`. -/
theorem unitTorusQuadMajorizer_def {M : Type*} [Fintype M] [DecidableEq M]
    (Ω : Matrix M M ℂ) (φ : M → ℂ) (lam : ℝ) (v₀ v : M → ℂ) :
    unitTorusQuadMajorizer Ω φ lam v₀ v =
      lam * (Fintype.card M : ℝ) -
        2 * RCLike.re (star v ⬝ᵥ (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀ + star φ)) +
        RCLike.re (star v₀ ⬝ᵥ (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀)) := by
  rfl

end UnitTorusAndObjective

section MajorizationAndCurvature

/-! ### 2. Quadratic majorization and spectral / trace curvature bounds -/

private lemma re_star_dotProduct_star {M : Type*} [Fintype M] (v φ : M → ℂ) :
    RCLike.re (star v ⬝ᵥ star φ) = RCLike.re (v ⬝ᵥ φ) := by
  have hstar : star v ⬝ᵥ star φ = star (v ⬝ᵥ φ) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, mul_comm]
  rw [hstar, RCLike.star_def, RCLike.conj_re]

private lemma isHermitian_smul_one_sub {M : Type*} [DecidableEq M] {Ω : Matrix M M ℂ}
    (hΩ : Ω.IsHermitian) (lam : ℝ) :
    ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω).IsHermitian :=
  (isHermitian_one.smul (Complex.conj_ofReal lam)).sub hΩ

private lemma isHermitian_of_isHermitian_smul_one_sub {M : Type*} [DecidableEq M]
    {Ω : Matrix M M ℂ} {lam : ℝ}
    (hA : ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω).IsHermitian) :
    Ω.IsHermitian := by
  have h1 : ((lam : ℂ) • (1 : Matrix M M ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal lam)
  simpa using h1.sub hA

private lemma re_star_dotProduct_mulVec_comm {M : Type*} [Fintype M] {A : Matrix M M ℂ}
    (hA : A.IsHermitian) (x y : M → ℂ) :
    RCLike.re (star y ⬝ᵥ A *ᵥ x) = RCLike.re (star x ⬝ᵥ A *ᵥ y) := by
  rw [← hA.star_dotProduct_mulVec_comm x y, RCLike.star_def, RCLike.conj_re]

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) :
    RCLike.re ((r : ℂ) * z) = r * RCLike.re z :=
  Complex.re_ofReal_mul r z

/-- Exact majorization gap identity on `PaperLib.Optimization.unitTorus M`: for Hermitian $\Omega$
and $v \in \mathbb{T}^M$,
$g(v \mid v_0) - f(v) = \mathrm{Re}((v - v_0)^H (\lambda I - \Omega)(v - v_0))$. -/
theorem unitTorusQuadMajorizer_sub_obj_eq {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (φ : M → ℂ) (lam : ℝ) (v₀ : M → ℂ) {v : M → ℂ}
    (hΩ : Ω.IsHermitian) (hv : v ∈ unitTorus M) :
    unitTorusQuadMajorizer Ω φ lam v₀ v - unitTorusQuadObj Ω φ v =
      RCLike.re (star (v - v₀) ⬝ᵥ (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ (v - v₀))) := by
  set A : Matrix M M ℂ := (lam : ℂ) • (1 : Matrix M M ℂ) - Ω
  have hA : A.IsHermitian := isHermitian_smul_one_sub hΩ lam
  have hexp :
      star (v - v₀) ⬝ᵥ (A *ᵥ (v - v₀)) =
        star v ⬝ᵥ (A *ᵥ v) - star v ⬝ᵥ (A *ᵥ v₀) - star v₀ ⬝ᵥ (A *ᵥ v) +
          star v₀ ⬝ᵥ (A *ᵥ v₀) := by
    simp only [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  have hre_exp :
      RCLike.re (star (v - v₀) ⬝ᵥ (A *ᵥ (v - v₀))) =
        RCLike.re (star v ⬝ᵥ (A *ᵥ v)) - 2 * RCLike.re (star v ⬝ᵥ (A *ᵥ v₀)) +
          RCLike.re (star v₀ ⬝ᵥ (A *ᵥ v₀)) := by
    rw [hexp, map_add, map_sub, map_sub, re_star_dotProduct_mulVec_comm hA v v₀]
    ring
  have hre_vAv :
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) =
        lam * (Fintype.card M : ℝ) - RCLike.re (star v ⬝ᵥ (Ω *ᵥ v)) := by
    have hAv : star v ⬝ᵥ (A *ᵥ v) = (lam : ℂ) * (star v ⬝ᵥ v) - star v ⬝ᵥ (Ω *ᵥ v) := by
      simp [A, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul]
    rw [hAv, map_sub, re_ofReal_mul_complex, re_star_dotProduct_self_of_mem_unitTorus hv]
  have hre_lin :
      RCLike.re (star v ⬝ᵥ (A *ᵥ v₀ + star φ)) =
        RCLike.re (star v ⬝ᵥ (A *ᵥ v₀)) + RCLike.re (v ⬝ᵥ φ) := by
    rw [dotProduct_add, map_add, re_star_dotProduct_star]
  rw [unitTorusQuadMajorizer_def, unitTorusQuadObj_def]
  change lam * (Fintype.card M : ℝ) - 2 * RCLike.re (star v ⬝ᵥ (A *ᵥ v₀ + star φ)) +
    RCLike.re (star v₀ ⬝ᵥ (A *ᵥ v₀)) -
    (RCLike.re (star v ⬝ᵥ (Ω *ᵥ v)) - 2 * RCLike.re (v ⬝ᵥ φ)) =
    RCLike.re (star (v - v₀) ⬝ᵥ (A *ᵥ (v - v₀)))
  linarith

/-- Exact tangency at the base point: $g(v_0 \mid v_0) = f(v_0)$ for $v_0 \in \mathbb{T}^M$ and
Hermitian $\Omega$. -/
theorem unitTorusQuadMajorizer_self {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (φ : M → ℂ) (lam : ℝ) {v₀ : M → ℂ}
    (hv₀ : v₀ ∈ unitTorus M) (hΩ : Ω.IsHermitian) :
    unitTorusQuadMajorizer Ω φ lam v₀ v₀ = unitTorusQuadObj Ω φ v₀ := by
  have hsub := unitTorusQuadMajorizer_sub_obj_eq φ lam v₀ hΩ hv₀
  simp only [sub_self, mulVec_zero, dotProduct_zero, map_zero] at hsub
  linarith

/-- Global quadratic majorization on `PaperLib.Optimization.unitTorus M`: whenever
$\lambda I - \Omega \succeq 0$ and $v \in \mathbb{T}^M$, $f(v) \le g(v \mid v_0)$. -/
theorem unitTorusQuadObj_le_majorizer {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (φ : M → ℂ) {lam : ℝ} (v₀ : M → ℂ) {v : M → ℂ}
    (hlam : ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω).PosSemidef) (hv : v ∈ unitTorus M) :
    unitTorusQuadObj Ω φ v ≤ unitTorusQuadMajorizer Ω φ lam v₀ v := by
  have hΩ : Ω.IsHermitian := isHermitian_of_isHermitian_smul_one_sub hlam.isHermitian
  have hsub := unitTorusQuadMajorizer_sub_obj_eq φ lam v₀ hΩ hv
  have hnonneg := hlam.re_dotProduct_nonneg (v - v₀)
  linarith

/-- Any real upper bound $\lambda$ on all eigenvalues of a Hermitian matrix $\Omega$ makes
$\lambda I - \Omega$ positive semidefinite. -/
theorem posSemidef_smul_one_sub_of_eigenvalues_le {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) {lam : ℝ}
    (hlam : ∀ i, hΩ.eigenvalues i ≤ lam) :
    ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω).PosSemidef := by
  let u : Matrix.unitaryGroup M ℂ := star hΩ.eigenvectorUnitary
  have hu : IsUnit (u : Matrix M M ℂ) := Unitary.isUnit_coe
  rw [← hu.posSemidef_star_right_conjugate_iff]
  have hconj :
      (u : Matrix M M ℂ) * ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) * star (u : Matrix M M ℂ) =
        diagonal (fun i ↦ ((lam - hΩ.eigenvalues i : ℝ) : ℂ)) := by
    change Unitary.conjStarAlgAut ℂ _ (star hΩ.eigenvectorUnitary)
        ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) =
      diagonal (fun i ↦ ((lam - hΩ.eigenvalues i : ℝ) : ℂ))
    rw [map_sub, map_smul, map_one, hΩ.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hconj, posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hlam i))

/-- Trace curvature bound: if $\Omega \succeq 0$, then
$(\mathrm{Re}(\mathrm{tr}\,\Omega) I - \Omega) \succeq 0$. -/
theorem posSemidef_trace_smul_one_sub {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.PosSemidef) :
    ((RCLike.re Ω.trace : ℂ) • (1 : Matrix M M ℂ) - Ω).PosSemidef := by
  refine posSemidef_smul_one_sub_of_eigenvalues_le hΩ.isHermitian fun i ↦ ?_
  have htr : RCLike.re Ω.trace = ∑ j : M, hΩ.isHermitian.eigenvalues j := by
    rw [hΩ.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [htr]
  exact Finset.single_le_sum (fun j _ ↦ hΩ.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Maximum eigenvalue curvature bound for a Hermitian matrix $\Omega$ (defaulting to `0` on
empty index types or non-Hermitian inputs). -/
noncomputable def maxEigenvalueBound {M : Type*} [Fintype M] (Ω : Matrix M M ℂ) : ℝ := by
  classical
  exact if hΩ : Ω.IsHermitian then
    if hM : Nonempty M then Finset.univ.sup' Finset.univ_nonempty hΩ.eigenvalues else 0
  else 0

/-- Evaluation of `PaperLib.Optimization.maxEigenvalueBound` on a nonempty Hermitian matrix. -/
theorem maxEigenvalueBound_of_isHermitian {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) :
    maxEigenvalueBound Ω = Finset.univ.sup' Finset.univ_nonempty hΩ.eigenvalues := by
  classical
  rw [maxEigenvalueBound, dite_eq_left hΩ, dite_eq_left ‹Nonempty M›]
  congr 1

/-- Evaluation of `PaperLib.Optimization.maxEigenvalueBound` on an empty index type. -/
theorem maxEigenvalueBound_of_isEmpty {M : Type*} [Fintype M] [IsEmpty M]
    (Ω : Matrix M M ℂ) :
    maxEigenvalueBound Ω = 0 := by
  classical
  rw [maxEigenvalueBound]
  split_ifs with hΩ hM
  · exact False.elim (not_nonempty_iff_imp_false.mpr IsEmpty.false hM)
  · rfl
  · rfl

/-- Every eigenvalue of a Hermitian matrix $\Omega$ is bounded above by
`PaperLib.Optimization.maxEigenvalueBound Ω`. -/
theorem eigenvalues_le_maxEigenvalueBound {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) (i : M) :
    hΩ.eigenvalues i ≤ maxEigenvalueBound Ω := by
  have hM : Nonempty M := ⟨i⟩
  rw [maxEigenvalueBound_of_isHermitian hΩ]
  exact Finset.le_sup' hΩ.eigenvalues (Finset.mem_univ i)

/-- Sharp spectral curvature bound: for any Hermitian matrix $\Omega$,
$(\lambda_{\max}(\Omega) I - \Omega) \succeq 0$. -/
theorem posSemidef_maxEigenvalueBound_smul_one_sub {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) :
    ((maxEigenvalueBound Ω : ℂ) • (1 : Matrix M M ℂ) - Ω).PosSemidef :=
  posSemidef_smul_one_sub_of_eigenvalues_le hΩ (eigenvalues_le_maxEigenvalueBound hΩ)

/-- Canonical spectral curvature bound for unit-torus quadratic MM, equal to
`PaperLib.Optimization.maxEigenvalueBound Ω`. -/
noncomputable def unitTorusSpectralBound {M : Type*} [Fintype M] (Ω : Matrix M M ℂ) : ℝ :=
  maxEigenvalueBound Ω

/-- Definitional equation for `PaperLib.Optimization.unitTorusSpectralBound`. -/
theorem unitTorusSpectralBound_def {M : Type*} [Fintype M] (Ω : Matrix M M ℂ) :
    unitTorusSpectralBound Ω = maxEigenvalueBound Ω := by
  rfl

/-- Spectral curvature certification for `PaperLib.Optimization.unitTorusSpectralBound`. -/
theorem posSemidef_unitTorusSpectralBound_smul_one_sub {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) :
    ((unitTorusSpectralBound Ω : ℂ) • (1 : Matrix M M ℂ) - Ω).PosSemidef := by
  exact posSemidef_maxEigenvalueBound_smul_one_sub hΩ

/-- For positive semidefinite $\Omega$, the spectral curvature bound is at most the trace bound:
$\lambda_{\max}(\Omega) \le \mathrm{Re}(\mathrm{tr}\,\Omega)$. -/
theorem maxEigenvalueBound_le_re_trace {M : Type*} [Fintype M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.PosSemidef) :
    maxEigenvalueBound Ω ≤ RCLike.re Ω.trace := by
  classical
  by_cases hM : Nonempty M
  · rw [maxEigenvalueBound_of_isHermitian hΩ.isHermitian]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have htr : RCLike.re Ω.trace = ∑ j : M, hΩ.isHermitian.eigenvalues j := by
      rw [hΩ.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp
    rw [htr]
    exact Finset.single_le_sum (fun j _ ↦ hΩ.eigenvalues_nonneg j) (Finset.mem_univ i)
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    rw [maxEigenvalueBound_of_isEmpty Ω]
    simp

/-- For positive semidefinite $\Omega$, `PaperLib.Optimization.maxEigenvalueBound Ω`
is nonnegative. -/
theorem maxEigenvalueBound_nonneg {M : Type*} [Fintype M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.PosSemidef) :
    0 ≤ maxEigenvalueBound Ω := by
  classical
  by_cases hM : Nonempty M
  · obtain ⟨i⟩ := hM
    exact (hΩ.eigenvalues_nonneg i).trans (eigenvalues_le_maxEigenvalueBound hΩ.isHermitian i)
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    rw [maxEigenvalueBound_of_isEmpty Ω]

end MajorizationAndCurvature

section PhaseAlignmentAndMMStep

/-! ### 3. Closed-form phase alignment and MM descent -/

/-- Entrywise unit-modulus phase alignment $c_i \mapsto \exp(\arg(c_i)\sqrt{-1})$, mapping `0`
to `1` via Mathlib's `Complex.arg 0 = 0`. -/
noncomputable def unitPhaseAlign {M : Type*} (c : M → ℂ) : M → ℂ :=
  fun i ↦ Complex.exp (Complex.arg (c i) * Complex.I)

/-- Definitional equation for `PaperLib.Optimization.unitPhaseAlign`. -/
theorem unitPhaseAlign_def {M : Type*} (c : M → ℂ) :
    unitPhaseAlign c = fun i ↦ Complex.exp (Complex.arg (c i) * Complex.I) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.unitPhaseAlign`. -/
@[simp, grind =]
theorem unitPhaseAlign_apply {M : Type*} (c : M → ℂ) (i : M) :
    unitPhaseAlign c i = Complex.exp (Complex.arg (c i) * Complex.I) := by
  rfl

/-- Every output of `PaperLib.Optimization.unitPhaseAlign` lies on
`PaperLib.Optimization.unitTorus M`. -/
theorem unitPhaseAlign_mem_unitTorus {M : Type*} (c : M → ℂ) :
    unitPhaseAlign c ∈ unitTorus M := by
  intro i
  rw [unitPhaseAlign_apply]
  exact Complex.norm_exp_ofReal_mul_I (Complex.arg (c i))

/-- Conjugated phase alignment cancels the argument:
$\overline{\mathrm{unitPhaseAlign}(c)_i}\,c_i = \|c_i\|$. -/
theorem star_unitPhaseAlign_mul_self {M : Type*} (c : M → ℂ) (i : M) :
    star (unitPhaseAlign c i) * c i = (‖c i‖ : ℂ) := by
  rw [unitPhaseAlign_apply, RCLike.star_def, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ ((Complex.arg (c i) : ℂ) * Complex.I) =
        -((Complex.arg (c i) : ℂ) * Complex.I) := by
    simp [mul_comm]
  rw [hconj]
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I (c i)]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

/-- On nonzero coordinates, `PaperLib.Optimization.unitPhaseAlign c i = c i / ‖c i‖`. -/
theorem unitPhaseAlign_apply_eq_div_norm {M : Type*} {c : M → ℂ} {i : M} (hci : c i ≠ 0) :
    unitPhaseAlign c i = c i / (‖c i‖ : ℂ) := by
  rw [unitPhaseAlign_apply, eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hci)),
    mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- Cauchy–Schwarz / phase bound over `PaperLib.Optimization.unitTorus M`:
$\mathrm{Re}(v^H c) \le \sum_i \|c_i\|$ for every $v \in \mathbb{T}^M$. -/
theorem re_star_dotProduct_le_sum_norm {M : Type*} [Fintype M] {v : M → ℂ}
    (hv : v ∈ unitTorus M) (c : M → ℂ) :
    RCLike.re (star v ⬝ᵥ c) ≤ ∑ i, ‖c i‖ := by
  rw [dotProduct, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc RCLike.re (star (v i) * c i)
      ≤ ‖star (v i) * c i‖ := RCLike.re_le_norm _
    _ = ‖star (v i)‖ * ‖c i‖ := norm_mul _ _
    _ = ‖v i‖ * ‖c i‖ := by rw [norm_star]
    _ = ‖c i‖ := by rw [hv i, one_mul]

/-- Lower phase bound over `PaperLib.Optimization.unitTorus M`:
$-\sum_i \|c_i\| \le \mathrm{Re}(v^H c)$ for every $v \in \mathbb{T}^M$. -/
theorem neg_sum_norm_le_re_star_dotProduct {M : Type*} [Fintype M] {v : M → ℂ}
    (hv : v ∈ unitTorus M) (c : M → ℂ) :
    -(∑ i, ‖c i‖) ≤ RCLike.re (star v ⬝ᵥ c) := by
  have hle := re_star_dotProduct_le_sum_norm hv (-c)
  simp only [dotProduct_neg, map_neg, Pi.neg_apply, norm_neg] at hle
  linarith

/-- `PaperLib.Optimization.unitPhaseAlign c` achieves equality in
`PaperLib.Optimization.re_star_dotProduct_le_sum_norm`:
$\mathrm{Re}(\mathrm{unitPhaseAlign}(c)^H c) = \sum_i \|c_i\|$. -/
theorem re_star_unitPhaseAlign_dotProduct {M : Type*} [Fintype M] (c : M → ℂ) :
    RCLike.re (star (unitPhaseAlign c) ⬝ᵥ c) = ∑ i, ‖c i‖ := by
  simp only [dotProduct, Pi.star_apply, star_unitPhaseAlign_mul_self, map_sum]
  rfl

/-- Negated phase alignment `PaperLib.Optimization.unitPhaseAlign (-c)` achieves the lower bound
$-\sum_i \|c_i\|$. -/
theorem re_star_unitPhaseAlign_neg_dotProduct {M : Type*} [Fintype M] (c : M → ℂ) :
    RCLike.re (star (unitPhaseAlign (-c)) ⬝ᵥ c) = -(∑ i, ‖c i‖) := by
  have h : star (unitPhaseAlign (-c)) ⬝ᵥ c = -(star (unitPhaseAlign (-c)) ⬝ᵥ (-c)) := by
    simp
  rw [h, map_neg, re_star_unitPhaseAlign_dotProduct]
  simp

/-- Closed-form majorization–minimization update on `PaperLib.Optimization.unitTorus M`:
$v^{(t+1)} = \mathrm{unitPhaseAlign}((\lambda I - \Omega)v_0 + \varphi^*)$. -/
noncomputable def unitTorusQuadMMStep {M : Type*} [Fintype M] [DecidableEq M]
    (Ω : Matrix M M ℂ) (φ : M → ℂ) (lam : ℝ) (v₀ : M → ℂ) : M → ℂ :=
  unitPhaseAlign (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀ + star φ)

/-- Definitional equation for `PaperLib.Optimization.unitTorusQuadMMStep`. -/
theorem unitTorusQuadMMStep_def {M : Type*} [Fintype M] [DecidableEq M]
    (Ω : Matrix M M ℂ) (φ : M → ℂ) (lam : ℝ) (v₀ : M → ℂ) :
    unitTorusQuadMMStep Ω φ lam v₀ =
      unitPhaseAlign (((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀ + star φ) := by
  rfl

/-- Every MM iterate `PaperLib.Optimization.unitTorusQuadMMStep` belongs to
`PaperLib.Optimization.unitTorus M`. -/
theorem unitTorusQuadMMStep_mem_unitTorus {M : Type*} [Fintype M] [DecidableEq M]
    (Ω : Matrix M M ℂ) (φ : M → ℂ) (lam : ℝ) (v₀ : M → ℂ) :
    unitTorusQuadMMStep Ω φ lam v₀ ∈ unitTorus M := by
  exact unitPhaseAlign_mem_unitTorus _

/-- Global optimality of `PaperLib.Optimization.unitTorusQuadMMStep` for the quadratic majorizer
over `PaperLib.Optimization.unitTorus M`. -/
theorem isMinOn_unitTorusQuadMajorizer_mmStep {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) (φ : M → ℂ) (lam : ℝ) (v₀ : M → ℂ) :
    IsMinOn (unitTorusQuadMajorizer Ω φ lam v₀) (unitTorus M)
      (unitTorusQuadMMStep Ω φ lam v₀) := by
  intro v hv
  change unitTorusQuadMajorizer Ω φ lam v₀ (unitTorusQuadMMStep Ω φ lam v₀) ≤
    unitTorusQuadMajorizer Ω φ lam v₀ v
  rw [unitTorusQuadMajorizer_def, unitTorusQuadMajorizer_def, unitTorusQuadMMStep_def, ← hΩ.eq]
  refine add_le_add_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (a := (2 : ℝ)) ?_ (by norm_num)) _) _
  rw [re_star_unitPhaseAlign_dotProduct]
  exact re_star_dotProduct_le_sum_norm hv _

/-- Negating the alignment direction produces a global maximizer of
`PaperLib.Optimization.unitTorusQuadMajorizer` over `PaperLib.Optimization.unitTorus M`. -/
theorem isMaxOn_unitTorusQuadMajorizer_neg_sign {M : Type*} [Fintype M] [DecidableEq M]
    (Ω : Matrix M M ℂ) (φ : M → ℂ) (lam : ℝ) (v₀ : M → ℂ) :
    IsMaxOn (unitTorusQuadMajorizer Ω φ lam v₀) (unitTorus M)
      (unitPhaseAlign (-(((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀ + star φ))) := by
  intro v hv
  change unitTorusQuadMajorizer Ω φ lam v₀ v ≤
    unitTorusQuadMajorizer Ω φ lam v₀
      (unitPhaseAlign (-(((lam : ℂ) • (1 : Matrix M M ℂ) - Ω) *ᵥ v₀ + star φ)))
  rw [unitTorusQuadMajorizer_def, unitTorusQuadMajorizer_def]
  refine add_le_add_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (a := (2 : ℝ)) ?_ (by norm_num)) _) _
  rw [re_star_unitPhaseAlign_neg_dotProduct]
  exact neg_sum_norm_le_re_star_dotProduct hv _

/-- Monotone MM descent: whenever $\lambda I - \Omega \succeq 0$ and $v_0 \in \mathbb{T}^M$,
$f(\mathrm{unitTorusQuadMMStep}\,\Omega\,\varphi\,\lambda\,v_0) \le f(v_0)$. -/
theorem unitTorusQuadObj_mmStep_le {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (φ : M → ℂ) {lam : ℝ} {v₀ : M → ℂ}
    (hlam : ((lam : ℂ) • (1 : Matrix M M ℂ) - Ω).PosSemidef) (hv₀ : v₀ ∈ unitTorus M) :
    unitTorusQuadObj Ω φ (unitTorusQuadMMStep Ω φ lam v₀) ≤ unitTorusQuadObj Ω φ v₀ := by
  have hΩ : Ω.IsHermitian := isHermitian_of_isHermitian_smul_one_sub hlam.isHermitian
  calc unitTorusQuadObj Ω φ (unitTorusQuadMMStep Ω φ lam v₀)
      ≤ unitTorusQuadMajorizer Ω φ lam v₀ (unitTorusQuadMMStep Ω φ lam v₀) :=
        unitTorusQuadObj_le_majorizer φ v₀ hlam (unitTorusQuadMMStep_mem_unitTorus Ω φ lam v₀)
    _ ≤ unitTorusQuadMajorizer Ω φ lam v₀ v₀ :=
        isMinOn_unitTorusQuadMajorizer_mmStep hΩ φ lam v₀ hv₀
    _ = unitTorusQuadObj Ω φ v₀ :=
        unitTorusQuadMajorizer_self φ lam hv₀ hΩ

/-- Monotone MM descent using the spectral curvature bound
`PaperLib.Optimization.unitTorusSpectralBound Ω`. -/
theorem unitTorusQuadObj_mmStep_spectral_le {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.IsHermitian) (φ : M → ℂ) {v₀ : M → ℂ}
    (hv₀ : v₀ ∈ unitTorus M) :
    unitTorusQuadObj Ω φ (unitTorusQuadMMStep Ω φ (unitTorusSpectralBound Ω) v₀) ≤
      unitTorusQuadObj Ω φ v₀ :=
  unitTorusQuadObj_mmStep_le φ (posSemidef_unitTorusSpectralBound_smul_one_sub hΩ) hv₀

/-- Monotone MM descent using the trace curvature bound $\mathrm{Re}(\mathrm{tr}\,\Omega)$ for
positive semidefinite $\Omega$. -/
theorem unitTorusQuadObj_mmStep_trace_le {M : Type*} [Fintype M] [DecidableEq M]
    {Ω : Matrix M M ℂ} (hΩ : Ω.PosSemidef) (φ : M → ℂ) {v₀ : M → ℂ}
    (hv₀ : v₀ ∈ unitTorus M) :
    unitTorusQuadObj Ω φ (unitTorusQuadMMStep Ω φ (RCLike.re Ω.trace) v₀) ≤
      unitTorusQuadObj Ω φ v₀ :=
  unitTorusQuadObj_mmStep_le φ (posSemidef_trace_smul_one_sub hΩ) hv₀

end PhaseAlignmentAndMMStep

section TraceHadamardCompression

/-! ### 4. Trace–Hadamard quadratic compression identities -/

/-- Trace–Hadamard quadratic compression identity:
$\mathrm{tr}(\mathrm{diag}(v)^H P\,\mathrm{diag}(v)\,Q) = v^H ((P \odot Q^T) v)$. -/
theorem trace_diagonal_conjTranspose_mul_diagonal_mul {M : Type*} [Fintype M] [DecidableEq M]
    (P Q : Matrix M M ℂ) (v : M → ℂ) :
    ((diagonal v)ᴴ * P * diagonal v * Q).trace = star v ⬝ᵥ ((P ⊙ Qᵀ) *ᵥ v) := by
  have h := dotProduct_vecMul_hadamard P Qᵀ (star v) v
  rw [dotProduct_mulVec]
  refine Eq.trans ?_ h.symm
  congr 1
  rw [diagonal_conjTranspose, transpose_mul, transpose_transpose, diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- Trace–diagonal linear compression identity:
$\mathrm{tr}(\mathrm{diag}(v)\,R) = v \cdot \mathrm{diag}(R)$. -/
theorem trace_diagonal_mul {M : Type*} [Fintype M] [DecidableEq M]
    (R : Matrix M M ℂ) (v : M → ℂ) :
    (diagonal v * R).trace = v ⬝ᵥ R.diag := by
  simp [trace, dotProduct]

/-- Schur–transpose positivity: if $P \succeq 0$ and $Q \succeq 0$, then
$(P \odot Q^T) \succeq 0$. -/
theorem posSemidef_hadamard_transpose {M : Type*} {P Q : Matrix M M ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (P ⊙ Qᵀ).PosSemidef :=
  hP.hadamard hQ.transpose

/-- Frobenius least-squares compression for diagonal phase scaling:
$\|A\,\mathrm{diag}(v)\,B - C\|_F^2 = f(v) + \|C\|_F^2$ with
$\Omega = (A^H A) \odot (B B^H)^T \succeq 0$ and $\varphi = \mathrm{diag}(B C^H A)$. -/
theorem trace_frobenius_diagonal_compression {K M N : Type*} [Fintype K] [Fintype M]
    [Fintype N] [DecidableEq M]
    (A : Matrix K M ℂ) (B : Matrix M N ℂ) (C : Matrix K N ℂ) (v : M → ℂ) :
    RCLike.re (((A * diagonal v * B - C)ᴴ * (A * diagonal v * B - C)).trace) =
      unitTorusQuadObj ((Aᴴ * A) ⊙ (B * Bᴴ)ᵀ) (B * Cᴴ * A).diag v +
        RCLike.re ((Cᴴ * C).trace) := by
  set X : Matrix K N ℂ := A * diagonal v * B
  have hexp :
      (X - C)ᴴ * (X - C) = Xᴴ * X - Xᴴ * C - Cᴴ * X + Cᴴ * C := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have htr_quad :
      (Xᴴ * X).trace = star v ⬝ᵥ (((Aᴴ * A) ⊙ (B * Bᴴ)ᵀ) *ᵥ v) := by
    rw [← trace_diagonal_conjTranspose_mul_diagonal_mul]
    have hX : Xᴴ * X = Bᴴ * ((diagonal v)ᴴ * (Aᴴ * A) * diagonal v * B) := by
      simp only [X, conjTranspose_mul, Matrix.mul_assoc]
    rw [hX, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htr_XC : (Xᴴ * C).trace = star ((Cᴴ * X).trace) := by
    have hconj : Xᴴ * C = (Cᴴ * X)ᴴ := by
      simp only [X, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hconj, trace_conjTranspose]
  have htr_CX : (Cᴴ * X).trace = v ⬝ᵥ (B * Cᴴ * A).diag := by
    rw [← trace_diagonal_mul]
    have hCX : Cᴴ * X = (Cᴴ * A) * (diagonal v * B) := by
      simp only [X, Matrix.mul_assoc]
    rw [hCX, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hexp, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, htr_quad, htr_XC,
    RCLike.star_def, RCLike.conj_re, htr_CX, unitTorusQuadObj_apply]
  ring

end TraceHadamardCompression

section ConcreteBenchmarks

/-! ### 5. Concrete `Fin 1` and `Fin 2` witnesses & sign-flip sharpness counterexamples -/

/-- One-dimensional positive-semidefinite benchmark matrix $\Omega = \mathrm{diag}(2)$. -/
noncomputable def torusBenchFin1Omega : Matrix (Fin 1) (Fin 1) ℂ :=
  diagonal ![(2 : ℂ)]

/-- One-dimensional benchmark linear vector $\varphi = (3 - 4i)$. -/
noncomputable def torusBenchFin1Phi : Fin 1 → ℂ :=
  ![3 - 4 * Complex.I]

/-- One-dimensional benchmark initial torus point $v_0 = (1)$. -/
noncomputable def torusBenchFin1Init : Fin 1 → ℂ :=
  ![1]

theorem torusBenchFin1Omega_posSemidef : torusBenchFin1Omega.PosSemidef := by
  rw [torusBenchFin1Omega, posSemidef_diagonal_iff]
  intro i
  fin_cases i
  norm_num

theorem torusBenchFin1Init_mem : torusBenchFin1Init ∈ unitTorus (Fin 1) := by
  intro i
  fin_cases i
  simp [torusBenchFin1Init]

private lemma torusBenchFin1Omega_mulVec (v : Fin 1 → ℂ) :
    torusBenchFin1Omega *ᵥ v = ![2 * v 0] := by
  rw [funext_iff, Fin.forall_fin_one]
  simp [torusBenchFin1Omega, mulVec]

private lemma norm_three_add_four_mul_I : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
  have hsq : Complex.normSq ((3 : ℂ) + 4 * Complex.I) = 25 := by
    simp [Complex.normSq_apply]
    norm_num
  have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
  rw [Complex.norm_def, hsq, h25, Real.sqrt_sq (by norm_num)]

private lemma norm_four_add_three_mul_I : ‖(4 : ℂ) + 3 * Complex.I‖ = 5 := by
  have hsq : Complex.normSq ((4 : ℂ) + 3 * Complex.I) = 25 := by
    simp [Complex.normSq_apply]
    norm_num
  have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
  rw [Complex.norm_def, hsq, h25, Real.sqrt_sq (by norm_num)]

private lemma norm_neg_three_sub_four_mul_I : ‖-(3 : ℂ) - 4 * Complex.I‖ = 5 := by
  have h : -(3 : ℂ) - 4 * Complex.I = -((3 : ℂ) + 4 * Complex.I) := by ring
  rw [h, norm_neg, norm_three_add_four_mul_I]

/-- Exact tangency at $v_0$ on `Fin 1` with $\lambda = 3$. -/
theorem torusBenchFin1_majorizer_self :
    unitTorusQuadMajorizer torusBenchFin1Omega torusBenchFin1Phi 3
        torusBenchFin1Init torusBenchFin1Init =
      unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi torusBenchFin1Init :=
  unitTorusQuadMajorizer_self torusBenchFin1Phi 3
    torusBenchFin1Init_mem torusBenchFin1Omega_posSemidef.isHermitian

/-- Strict majorization gap $f(v) < g(v \mid v_0)$ at $v = (-1) \ne v_0$ on `Fin 1`. -/
theorem torusBenchFin1_strict_majorization :
    (![-1] : Fin 1 → ℂ) ∈ unitTorus (Fin 1) ∧
      unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi ![-1] <
        unitTorusQuadMajorizer torusBenchFin1Omega torusBenchFin1Phi 3
          torusBenchFin1Init ![-1] := by
  refine ⟨fun i ↦ by fin_cases i; simp, ?_⟩
  rw [unitTorusQuadObj_apply, unitTorusQuadMajorizer_def, sub_mulVec, smul_mulVec, one_mulVec,
    torusBenchFin1Omega_mulVec, torusBenchFin1Omega_mulVec]
  simp only [torusBenchFin1Phi, torusBenchFin1Init, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Pi.star_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Fintype.card_fin]
  simp [RCLike.star_def, RCLike.re_to_complex]
  norm_num

/-- Closed-form MM update evaluation on `Fin 1` at $\lambda = 2$. -/
theorem torusBenchFin1_mmStep_eq :
    unitTorusQuadMMStep torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init =
      ![((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I] := by
  rw [funext_iff, Fin.forall_fin_one]
  have hc :
      (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ torusBenchFin1Init +
        star torusBenchFin1Phi) 0 = (3 : ℂ) + 4 * Complex.I := by
    rw [Pi.add_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin1Omega_mulVec]
    simp [torusBenchFin1Phi, torusBenchFin1Init]
  have hne :
      (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ torusBenchFin1Init +
        star torusBenchFin1Phi) 0 ≠ 0 := by
    rw [hc]
    intro h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  rw [unitTorusQuadMMStep_def]
  change unitPhaseAlign
      (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ torusBenchFin1Init +
        star torusBenchFin1Phi) 0 = _
  rw [unitPhaseAlign_apply_eq_div_norm hne, hc, norm_three_add_four_mul_I]
  apply Complex.ext <;> simp

/-- Global optimality of the MM update for the `Fin 1` majorizer and strict objective descent. -/
theorem torusBenchFin1_mmStep_isMinOn_and_strict_descent :
    IsMinOn (unitTorusQuadMajorizer torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init)
        (unitTorus (Fin 1))
        (unitTorusQuadMMStep torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init) ∧
      unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi
          (unitTorusQuadMMStep torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init) <
        unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi torusBenchFin1Init := by
  refine ⟨isMinOn_unitTorusQuadMajorizer_mmStep torusBenchFin1Omega_posSemidef.isHermitian _ _ _,
    ?_⟩
  rw [torusBenchFin1_mmStep_eq, unitTorusQuadObj_apply, unitTorusQuadObj_apply,
    torusBenchFin1Omega_mulVec, torusBenchFin1Omega_mulVec]
  simp only [torusBenchFin1Phi, torusBenchFin1Init, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Pi.star_apply, Matrix.cons_val_zero]
  simp [RCLike.star_def, RCLike.re_to_complex]
  norm_num

/-- Replacing $+\,\varphi^*$ by $-\,\varphi^*$ in the `Fin 1` phase alignment produces a global
maximizer of both the majorizer and the objective on `unitTorus (Fin 1)` (strictly suboptimal
relative to the MM step and initial point). -/
theorem torusBenchFin1_signFlip_isMaxOn_and_strict_suboptimal :
    let v_flip : Fin 1 → ℂ :=
      unitPhaseAlign
        (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ torusBenchFin1Init -
          star torusBenchFin1Phi)
    v_flip ∈ unitTorus (Fin 1) ∧
      IsMaxOn (unitTorusQuadMajorizer torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init)
        (unitTorus (Fin 1)) v_flip ∧
      IsMaxOn (unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi)
        (unitTorus (Fin 1)) v_flip ∧
      unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi
          (unitTorusQuadMMStep torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init) <
        unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi v_flip := by
  intro v_flip
  have hv_flip_eq :
      v_flip = ![(-((3 / 5 : ℝ) : ℂ) - ((4 / 5 : ℝ) : ℂ) * Complex.I)] := by
    rw [funext_iff, Fin.forall_fin_one]
    have hc :
        (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ torusBenchFin1Init -
          star torusBenchFin1Phi) 0 = -(3 : ℂ) - 4 * Complex.I := by
      rw [Pi.sub_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin1Omega_mulVec]
      simp [torusBenchFin1Phi, torusBenchFin1Init]
      ring
    have hne :
        (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ torusBenchFin1Init -
          star torusBenchFin1Phi) 0 ≠ 0 := by
      rw [hc]
      intro h0
      have hre := congrArg Complex.re h0
      norm_num at hre
    dsimp only [v_flip]
    rw [unitPhaseAlign_apply_eq_div_norm hne, hc, norm_neg_three_sub_four_mul_I]
    apply Complex.ext <;> simp <;> norm_num
  have hmax_maj :
      IsMaxOn (unitTorusQuadMajorizer torusBenchFin1Omega torusBenchFin1Phi 2 torusBenchFin1Init)
        (unitTorus (Fin 1)) v_flip := by
    have harg :
        -(((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ
            torusBenchFin1Init + star torusBenchFin1Phi) =
          ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ
            torusBenchFin1Init - star torusBenchFin1Phi := by
      rw [funext_iff, Fin.forall_fin_one, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, sub_mulVec,
        smul_mulVec, one_mulVec, torusBenchFin1Omega_mulVec]
      simp [torusBenchFin1Phi, torusBenchFin1Init]
    have heq_neg :
        v_flip =
          unitPhaseAlign
            (-(((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - torusBenchFin1Omega) *ᵥ
              torusBenchFin1Init + star torusBenchFin1Phi)) := by
      dsimp only [v_flip]
      rw [harg]
    rw [heq_neg]
    exact isMaxOn_unitTorusQuadMajorizer_neg_sign _ _ _ _
  have hmax_obj :
      IsMaxOn (unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi)
        (unitTorus (Fin 1)) v_flip := by
    intro v hv
    have hnorm : ‖torusBenchFin1Phi 0‖ = 5 := by
      have h : torusBenchFin1Phi 0 = star ((3 : ℂ) + 4 * Complex.I) := by
        simp [torusBenchFin1Phi]
        ring
      rw [h, norm_star, norm_three_add_four_mul_I]
    have hlow : -5 ≤ RCLike.re (v ⬝ᵥ torusBenchFin1Phi) := by
      have hle : RCLike.re (v ⬝ᵥ (-torusBenchFin1Phi)) ≤ ‖torusBenchFin1Phi 0‖ := by
        calc RCLike.re (v ⬝ᵥ (-torusBenchFin1Phi))
            ≤ ‖v ⬝ᵥ (-torusBenchFin1Phi)‖ := RCLike.re_le_norm _
          _ = ‖v 0‖ * ‖-torusBenchFin1Phi 0‖ := by
              simp [dotProduct, Finset.univ_unique, Fin.default_eq_zero]
          _ = ‖torusBenchFin1Phi 0‖ := by rw [hv 0, one_mul, norm_neg]
      rw [hnorm, dotProduct_neg, map_neg] at hle
      linarith
    have hv_quad : RCLike.re (star v ⬝ᵥ (torusBenchFin1Omega *ᵥ v)) = 2 := by
      have hmul : torusBenchFin1Omega *ᵥ v = ((2 : ℝ) : ℂ) • v := by
        rw [funext_iff, Fin.forall_fin_one]
        simp [torusBenchFin1Omega_mulVec]
      rw [hmul, dotProduct_smul, smul_eq_mul, re_ofReal_mul_complex,
        re_star_dotProduct_self_of_mem_unitTorus hv]
      norm_num
    have hv_val :
        unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi v ≤ 12 := by
      rw [unitTorusQuadObj_apply, hv_quad]
      linarith
    have hv_flip_val :
        unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi v_flip = 12 := by
      rw [hv_flip_eq, unitTorusQuadObj_apply, torusBenchFin1Omega_mulVec]
      simp only [torusBenchFin1Phi, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.star_apply, Matrix.cons_val_zero]
      simp [RCLike.star_def, RCLike.re_to_complex]
      norm_num
    change unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi v ≤
      unitTorusQuadObj torusBenchFin1Omega torusBenchFin1Phi v_flip
    linarith
  refine ⟨unitPhaseAlign_mem_unitTorus _, hmax_maj, hmax_obj, ?_⟩
  rw [torusBenchFin1_mmStep_eq, hv_flip_eq, unitTorusQuadObj_apply, unitTorusQuadObj_apply,
    torusBenchFin1Omega_mulVec, torusBenchFin1Omega_mulVec]
  simp only [torusBenchFin1Phi, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.star_apply, Matrix.cons_val_zero]
  simp [RCLike.star_def, RCLike.re_to_complex]
  norm_num

/-- Non-diagonal complex Hermitian $2 \times 2$ benchmark matrix
$\Omega_2 = \begin{pmatrix} 2 & i \\ -i & 2 \end{pmatrix}$ with eigenvalues $1$ and $3$. -/
noncomputable def torusBenchFin2Omega : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ), Complex.I; -Complex.I, (2 : ℂ)]

theorem torusBenchFin2Omega_isHermitian : torusBenchFin2Omega.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBenchFin2Omega]

private lemma torusBenchFin2Omega_mulVec (v : Fin 2 → ℂ) :
    torusBenchFin2Omega *ᵥ v = ![2 * v 0 + Complex.I * v 1, -Complex.I * v 0 + 2 * v 1] := by
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · rw [mulVec, dotProduct, Fin.sum_univ_two]
    simp [torusBenchFin2Omega]
  · rw [mulVec, dotProduct, Fin.sum_univ_two]
    simp [torusBenchFin2Omega]

theorem torusBenchFin2Omega_posSemidef : torusBenchFin2Omega.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg torusBenchFin2Omega_isHermitian fun x ↦ ?_
  have hid :
      star x ⬝ᵥ (torusBenchFin2Omega *ᵥ x) =
        star (x 0 + Complex.I * x 1) * (x 0 + Complex.I * x 1) +
          star (x 0) * x 0 + star (x 1) * x 1 := by
    rw [torusBenchFin2Omega_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.star_apply, RCLike.star_def, map_add, map_mul, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hid]
  exact add_nonneg (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
    (star_mul_self_nonneg _)

/-- Exact rank-one factorization $3I - \Omega_2 = u u^H \succeq 0$ for $u = (1, i)^T$. -/
theorem torusBenchFin2_three_smul_one_sub_posSemidef :
    ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega).PosSemidef := by
  have heq :
      (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega =
        vecMulVec ![1, Complex.I] (star ![1, Complex.I]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusBenchFin2Omega, vecMulVec_apply] <;> norm_num
  rw [heq]
  exact posSemidef_vecMulVec_self_star _

/-- Two-dimensional benchmark linear vector $\varphi_2 = (2 - 5i, 3 - 2i)$. -/
noncomputable def torusBenchFin2Phi : Fin 2 → ℂ :=
  ![2 - 5 * Complex.I, 3 - 2 * Complex.I]

/-- Two-dimensional benchmark initial point $v_0 = (1, 1) \in \mathbb{T}^2$. -/
noncomputable def torusBenchFin2Init : Fin 2 → ℂ :=
  ![1, 1]

/-- Two-dimensional non-diagonal complex Hermitian benchmark verifying exact tangency at $v_0$,
strict majorization gap at the MM iterate $v_1$, global optimality of
`PaperLib.Optimization.unitPhaseAlign` for the majorizer, and strict monotone MM descent
$f(v_1) < f(v_0)$. -/
theorem torusBenchFin2_exact_majorization_and_mmStep :
    let v₁ : Fin 2 → ℂ :=
      unitTorusQuadMMStep torusBenchFin2Omega torusBenchFin2Phi 3 torusBenchFin2Init
    torusBenchFin2Init ∈ unitTorus (Fin 2) ∧
      unitTorusQuadMajorizer torusBenchFin2Omega torusBenchFin2Phi 3
          torusBenchFin2Init torusBenchFin2Init =
        unitTorusQuadObj torusBenchFin2Omega torusBenchFin2Phi torusBenchFin2Init ∧
      v₁ = ![((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I,
        ((4 / 5 : ℝ) : ℂ) + ((3 / 5 : ℝ) : ℂ) * Complex.I] ∧
      unitTorusQuadObj torusBenchFin2Omega torusBenchFin2Phi v₁ <
        unitTorusQuadMajorizer torusBenchFin2Omega torusBenchFin2Phi 3 torusBenchFin2Init v₁ ∧
      IsMinOn (unitTorusQuadMajorizer torusBenchFin2Omega torusBenchFin2Phi 3 torusBenchFin2Init)
        (unitTorus (Fin 2)) v₁ ∧
      unitTorusQuadObj torusBenchFin2Omega torusBenchFin2Phi v₁ <
        unitTorusQuadObj torusBenchFin2Omega torusBenchFin2Phi torusBenchFin2Init := by
  intro v₁
  have hv₀ : torusBenchFin2Init ∈ unitTorus (Fin 2) := by
    intro i; fin_cases i <;> simp [torusBenchFin2Init]
  have hv₁_eq :
      v₁ = ![((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I,
        ((4 / 5 : ℝ) : ℂ) + ((3 / 5 : ℝ) : ℂ) * Complex.I] := by
    let c : Fin 2 → ℂ :=
      ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ torusBenchFin2Init +
        star torusBenchFin2Phi
    have hc0 : c 0 = (3 : ℂ) + 4 * Complex.I := by
      dsimp only [c]
      rw [Pi.add_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin2Omega_mulVec]
      simp [torusBenchFin2Phi, torusBenchFin2Init]
      ring
    have hc1 : c 1 = (4 : ℂ) + 3 * Complex.I := by
      dsimp only [c]
      rw [Pi.add_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin2Omega_mulVec]
      simp [torusBenchFin2Phi, torusBenchFin2Init]
      ring
    have hne0 : c 0 ≠ 0 := by
      rw [hc0]; intro h0; have hre := congrArg Complex.re h0; norm_num at hre
    have hne1 : c 1 ≠ 0 := by
      rw [hc1]; intro h0; have hre := congrArg Complex.re h0; norm_num at hre
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · change unitPhaseAlign c 0 = _
      rw [unitPhaseAlign_apply_eq_div_norm hne0, hc0, norm_three_add_four_mul_I]
      apply Complex.ext <;> simp
    · change unitPhaseAlign c 1 = _
      rw [unitPhaseAlign_apply_eq_div_norm hne1, hc1, norm_four_add_three_mul_I]
      apply Complex.ext <;> simp
  have hself :=
    unitTorusQuadMajorizer_self torusBenchFin2Phi 3 hv₀ torusBenchFin2Omega_isHermitian
  have hmin :=
    isMinOn_unitTorusQuadMajorizer_mmStep torusBenchFin2Omega_isHermitian torusBenchFin2Phi 3
      torusBenchFin2Init
  refine ⟨hv₀, hself, hv₁_eq, ?_, hmin, ?_⟩
  · rw [hv₁_eq, unitTorusQuadObj_apply, unitTorusQuadMajorizer_def, sub_mulVec, smul_mulVec,
      one_mulVec, torusBenchFin2Omega_mulVec, torusBenchFin2Omega_mulVec]
    simp only [torusBenchFin2Phi, torusBenchFin2Init, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
    simp [RCLike.star_def, RCLike.re_to_complex]
    norm_num
  · rw [hv₁_eq, unitTorusQuadObj_apply, unitTorusQuadObj_apply, torusBenchFin2Omega_mulVec,
      torusBenchFin2Omega_mulVec]
    simp only [torusBenchFin2Phi, torusBenchFin2Init, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    simp [RCLike.star_def, RCLike.re_to_complex]
    norm_num

/-- Two-dimensional sign-flip sharpness counterexample on `torusBenchFin2Omega`: at
$v_0' = (1, -i)$ and $\varphi_2' = (3, 3i)$, replacing $+\,\varphi^*$ by $-\,\varphi^*$ yields
$v_{\mathrm{flip}} = (-1, i)$, which globally maximizes both the quadratic majorizer and the
quadratic objective over `unitTorus (Fin 2)` ($18$ vs. $-6$ at the MM minimizer). -/
theorem torusBenchFin2_signFlip_globalMax_and_strict_suboptimal :
    let v₀' : Fin 2 → ℂ := ![1, -Complex.I]
    let φ₂' : Fin 2 → ℂ := ![3, 3 * Complex.I]
    let v_good : Fin 2 → ℂ := unitTorusQuadMMStep torusBenchFin2Omega φ₂' 3 v₀'
    let v_flip : Fin 2 → ℂ :=
      unitPhaseAlign
        (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' - star φ₂')
    v₀' ∈ unitTorus (Fin 2) ∧
      v_good = ![1, -Complex.I] ∧
      v_flip = ![-1, Complex.I] ∧
      IsMinOn (unitTorusQuadMajorizer torusBenchFin2Omega φ₂' 3 v₀') (unitTorus (Fin 2)) v_good ∧
      IsMaxOn (unitTorusQuadMajorizer torusBenchFin2Omega φ₂' 3 v₀') (unitTorus (Fin 2)) v_flip ∧
      IsMaxOn (unitTorusQuadObj torusBenchFin2Omega φ₂') (unitTorus (Fin 2)) v_flip ∧
      unitTorusQuadObj torusBenchFin2Omega φ₂' v_good <
        unitTorusQuadObj torusBenchFin2Omega φ₂' v_flip := by
  intro v₀' φ₂' v_good v_flip
  have hv₀' : v₀' ∈ unitTorus (Fin 2) := by
    intro i; fin_cases i <;> simp [v₀']
  have hv_good_eq : v_good = ![1, -Complex.I] := by
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · have hc0 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂') 0 =
            (3 : ℂ) := by
        rw [Pi.add_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin2Omega_mulVec]
        simp [v₀', φ₂']
        ring
      have hne0 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂') 0 ≠
            0 := by
        rw [hc0]; norm_num
      dsimp only [v_good]
      rw [unitTorusQuadMMStep_def]
      change unitPhaseAlign
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂')
          0 = _
      rw [unitPhaseAlign_apply_eq_div_norm hne0, hc0]
      norm_num
    · have hc1 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂') 1 =
            -(3 * Complex.I) := by
        rw [Pi.add_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin2Omega_mulVec]
        simp [v₀', φ₂']
        ring
      have hne1 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂') 1 ≠
            0 := by
        rw [hc1]
        intro h0
        have him := congrArg Complex.im h0
        norm_num at him
      have hnorm1 : ‖-(3 * Complex.I)‖ = 3 := by
        rw [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      dsimp only [v_good]
      rw [unitTorusQuadMMStep_def]
      change unitPhaseAlign
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂')
          1 = _
      rw [unitPhaseAlign_apply_eq_div_norm hne1, hc1, hnorm1]
      apply Complex.ext <;> simp
  have hv_flip_eq : v_flip = ![-1, Complex.I] := by
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · have hc0 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' - star φ₂') 0 =
            -(3 : ℂ) := by
        rw [Pi.sub_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin2Omega_mulVec]
        simp [v₀', φ₂']
        ring
      have hne0 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' - star φ₂') 0 ≠
            0 := by
        rw [hc0]; norm_num
      have hnorm0 : ‖-(3 : ℂ)‖ = 3 := by simp
      dsimp only [v_flip]
      rw [unitPhaseAlign_apply_eq_div_norm hne0, hc0, hnorm0]
      norm_num
    · have hc1 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' - star φ₂') 1 =
            3 * Complex.I := by
        rw [Pi.sub_apply, sub_mulVec, smul_mulVec, one_mulVec, torusBenchFin2Omega_mulVec]
        simp [v₀', φ₂']
        ring
      have hne1 :
          (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' - star φ₂') 1 ≠
            0 := by
        rw [hc1]
        intro h0
        have him := congrArg Complex.im h0
        norm_num at him
      have hnorm1 : ‖3 * Complex.I‖ = 3 := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      dsimp only [v_flip]
      rw [unitPhaseAlign_apply_eq_div_norm hne1, hc1, hnorm1]
      apply Complex.ext <;> simp
  have hmax_maj :
      IsMaxOn (unitTorusQuadMajorizer torusBenchFin2Omega φ₂' 3 v₀')
        (unitTorus (Fin 2)) v_flip := by
    have harg :
        -(((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' + star φ₂') =
          ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' - star φ₂' := by
      rw [funext_iff, Fin.forall_fin_two]
      constructor <;>
        (rw [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, sub_mulVec, smul_mulVec, one_mulVec,
          torusBenchFin2Omega_mulVec]; simp [v₀', φ₂']; ring)
    have heq_neg :
        v_flip =
          unitPhaseAlign
            (-(((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - torusBenchFin2Omega) *ᵥ v₀' +
              star φ₂')) := by
      dsimp only [v_flip]
      rw [harg]
    rw [heq_neg]
    exact isMaxOn_unitTorusQuadMajorizer_neg_sign _ _ _ _
  have hmax_obj :
      IsMaxOn (unitTorusQuadObj torusBenchFin2Omega φ₂') (unitTorus (Fin 2)) v_flip := by
    intro v hv
    have hquad_le : RCLike.re (star v ⬝ᵥ (torusBenchFin2Omega *ᵥ v)) ≤ 6 := by
      have hnonneg := torusBenchFin2_three_smul_one_sub_posSemidef.re_dotProduct_nonneg v
      have hsub :
          RCLike.re (star v ⬝ᵥ (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              torusBenchFin2Omega) *ᵥ v)) =
            6 - RCLike.re (star v ⬝ᵥ (torusBenchFin2Omega *ᵥ v)) := by
        have h1 :
            star v ⬝ᵥ (((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
                torusBenchFin2Omega) *ᵥ v) =
              ((3 : ℝ) : ℂ) * (star v ⬝ᵥ v) - star v ⬝ᵥ (torusBenchFin2Omega *ᵥ v) := by
          simp [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul]
        rw [h1, map_sub, re_ofReal_mul_complex, re_star_dotProduct_self_of_mem_unitTorus hv]
        norm_num
      linarith
    have hlin_low : -6 ≤ RCLike.re (v ⬝ᵥ φ₂') := by
      have hle : RCLike.re (v ⬝ᵥ (-φ₂')) ≤ 6 := by
        calc RCLike.re (v ⬝ᵥ (-φ₂'))
            ≤ ∑ i : Fin 2, ‖v i * (-φ₂' i)‖ := by
              rw [dotProduct, map_sum]
              exact Finset.sum_le_sum fun i _ ↦ RCLike.re_le_norm _
          _ = 6 := by
              simp [Fin.sum_univ_two, hv 0, hv 1, φ₂']
              norm_num
      rw [dotProduct_neg, map_neg] at hle
      linarith
    have hv_val : unitTorusQuadObj torusBenchFin2Omega φ₂' v ≤ 18 := by
      rw [unitTorusQuadObj_apply]
      linarith
    have hv_flip_val : unitTorusQuadObj torusBenchFin2Omega φ₂' v_flip = 18 := by
      rw [hv_flip_eq, unitTorusQuadObj_apply, torusBenchFin2Omega_mulVec]
      simp only [φ₂', dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.star_apply]
      simp [RCLike.star_def, RCLike.re_to_complex]
      norm_num
    change unitTorusQuadObj torusBenchFin2Omega φ₂' v ≤
      unitTorusQuadObj torusBenchFin2Omega φ₂' v_flip
    linarith
  refine ⟨hv₀', hv_good_eq, hv_flip_eq,
    isMinOn_unitTorusQuadMajorizer_mmStep torusBenchFin2Omega_isHermitian _ _ _,
    hmax_maj, hmax_obj, ?_⟩
  rw [hv_good_eq, hv_flip_eq, unitTorusQuadObj_apply, unitTorusQuadObj_apply,
    torusBenchFin2Omega_mulVec, torusBenchFin2Omega_mulVec]
  simp only [φ₂', dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply]
  simp [RCLike.star_def, RCLike.re_to_complex]
  norm_num

end ConcreteBenchmarks

end PaperLib.Optimization
