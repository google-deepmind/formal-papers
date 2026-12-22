module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Linear Dynamics: Cyclicity, Supercyclicity, and the Hilden--Wallen Obstruction

This module develops the theory of cyclic and supercyclic vectors and operators for continuous
linear endomorphisms on topological modules, normed spaces, and complex Hilbert spaces, culminating
in the Hilden--Wallen theorem that no bounded normal operator on a complex Hilbert space of
dimension at least two is supercyclic (proved under standard Lean axioms via the Borel functional
calculus without any finite-dimensionality assumption).

## Main declarations

- `Dynamics.IsCyclicVector`, `Dynamics.IsCyclic`, `Dynamics.IsSupercyclicVector`,
  `Dynamics.IsSupercyclic`: cyclic and supercyclic vectors and operators, with `_def` and
  `@[simp, grind =]` `_iff` APIs.
- `Dynamics.isCyclicVector_iff_topologicalClosure_eq_top`,
  `Dynamics.isCyclicVector_iff_dense_range_aeval`,
  `Dynamics.isCyclicVector_iff_forall_inner_eq_zero`,
  `Dynamics.isCyclicVector_iff_forall_inner_left_eq_zero`,
  `Dynamics.isSupercyclicVector_iff_metric`: topological-closure, polynomial-evaluation,
  Hilbert-space orthogonality, and metric characterizations.
- `Dynamics.IsHypercyclicVector.isSupercyclicVector`, `Dynamics.IsHypercyclic.isSupercyclic`,
  `Dynamics.IsSupercyclicVector.isCyclicVector`, `Dynamics.IsSupercyclic.isCyclic`,
  `Dynamics.IsHypercyclicVector.isCyclicVector`, `Dynamics.IsHypercyclic.isCyclic`: the
  hypercyclic--supercyclic--cyclic hierarchy.
- `Dynamics.IsCyclicVector.map_continuousLinearEquiv`,
  `Dynamics.IsCyclic.conj_continuousLinearEquiv`,
  `Dynamics.IsSupercyclicVector.map_continuousLinearEquiv`,
  `Dynamics.IsSupercyclic.conj_continuousLinearEquiv`, together with `_iff`,
  `LinearIsometryEquiv`, and conjugate-linear (`≃ₗᵢ⋆[ℂ]`) conjugacy equivalences.
- `Dynamics.isSupercyclicVector_smul_iff`, `Dynamics.isSupercyclic_smul_iff`,
  `Dynamics.isCyclicVector_smul_iff`, `Dynamics.isCyclic_smul_iff`: invariance under nonzero scalar
  multiplication.
- `Dynamics.not_isCyclic_smul_one`, `Dynamics.not_isSupercyclic_smul_one`,
  `Dynamics.not_isCyclic_of_quadratic`, `Dynamics.not_isSupercyclic_of_quadratic`,
  `Dynamics.not_isCyclic_of_sq_eq_one`, `Dynamics.not_isSupercyclic_of_sq_eq_one`: low-degree
  polynomial obstructions on arbitrary normed spaces over `RCLike` fields.
- `Dynamics.IsStarNormal.not_isSupercyclic`,
  `Dynamics.IsStarNormal.not_isSupercyclic_of_exists_orthonormal_pair`: the Hilden--Wallen
  obstruction ruling out supercyclic normal operators on complex Hilbert spaces of dimension at
  least two.
- `Dynamics.isSupercyclic_id_complex`, `Dynamics.exists_isStarNormal_isCyclic_not_isSupercyclic`,
  `Dynamics.not_isCyclic_id_finTwo`: sharpness and separation witnesses.

## References

* Pham Viet Hai, Waleed Noor, Osmar Reis Severiano, *Cyclicity of composition operators on the
  Paley-Wiener spaces*, arXiv:2411.01339 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Polynomial

namespace Dynamics

section Definitions

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A vector $x \in X$ is a cyclic vector for $T : X \to_L[\mathbb{K}] X$ if the $\mathbb{K}$-linear
span of its forward orbit $\{(T^n)(x) \mid n \in \mathbb{N}\}$ is dense in $X$. -/
def IsCyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X)

lemma isCyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsCyclicVector T x = Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X) := rfl

@[simp, grind =]
lemma isCyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsCyclicVector T x ↔ Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X) :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is cyclic if it admits at least one
cyclic vector in $X$. -/
def IsCyclic (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, IsCyclicVector T x

lemma isCyclic_def (T : X →L[𝕜] X) : IsCyclic T = (∃ x : X, IsCyclicVector T x) := rfl

@[simp, grind =]
lemma isCyclic_iff {T : X →L[𝕜] X} : IsCyclic T ↔ ∃ x : X, IsCyclicVector T x := Iff.rfl

/-- A vector $x \in X$ is a supercyclic vector for $T : X \to_L[\mathbb{K}] X$ if its projective
orbit $\{c \cdot (T^n)(x) \mid c \in \mathbb{K},\; n \in \mathbb{N}\}$ is dense in $X$. -/
def IsSupercyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  Dense {y : X | ∃ (c : 𝕜) (n : ℕ), y = c • (T ^ n) x}

lemma isSupercyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsSupercyclicVector T x = Dense {y : X | ∃ (c : 𝕜) (n : ℕ), y = c • (T ^ n) x} := rfl

@[simp, grind =]
lemma isSupercyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsSupercyclicVector T x ↔ Dense {y : X | ∃ (c : 𝕜) (n : ℕ), y = c • (T ^ n) x} := Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is supercyclic if it admits at least
one supercyclic vector in $X$. -/
def IsSupercyclic (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, IsSupercyclicVector T x

lemma isSupercyclic_def (T : X →L[𝕜] X) : IsSupercyclic T = (∃ x : X, IsSupercyclicVector T x) :=
  rfl

@[simp, grind =]
lemma isSupercyclic_iff {T : X →L[𝕜] X} : IsSupercyclic T ↔ ∃ x : X, IsSupercyclicVector T x :=
  Iff.rfl

/-- Every hypercyclic vector is supercyclic. -/
theorem IsHypercyclicVector.isSupercyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsHypercyclicVector T x) : IsSupercyclicVector T x := by
  rw [isSupercyclicVector_iff]
  refine (isHypercyclicVector_iff.mp hx).mono ?_
  rintro y ⟨n, rfl⟩
  exact ⟨1, n, (one_smul 𝕜 _).symm⟩

/-- Every hypercyclic operator is supercyclic. -/
theorem IsHypercyclic.isSupercyclic {T : X →L[𝕜] X} (hT : IsHypercyclic T) : IsSupercyclic T :=
  let ⟨x, hx⟩ := isHypercyclic_iff.mp hT; ⟨x, hx.isSupercyclicVector⟩

/-- Every supercyclic vector is cyclic. -/
theorem IsSupercyclicVector.isCyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsSupercyclicVector T x) : IsCyclicVector T x := by
  rw [isCyclicVector_iff]
  refine (isSupercyclicVector_iff.mp hx).mono ?_
  rintro y ⟨c, n, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩)

/-- Every supercyclic operator is cyclic. -/
theorem IsSupercyclic.isCyclic {T : X →L[𝕜] X} (hT : IsSupercyclic T) : IsCyclic T :=
  let ⟨x, hx⟩ := isSupercyclic_iff.mp hT; ⟨x, hx.isCyclicVector⟩

/-- Every hypercyclic vector is cyclic. -/
theorem IsHypercyclicVector.isCyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsHypercyclicVector T x) : IsCyclicVector T x :=
  hx.isSupercyclicVector.isCyclicVector

/-- Every hypercyclic operator is cyclic. -/
theorem IsHypercyclic.isCyclic {T : X →L[𝕜] X} (hT : IsHypercyclic T) : IsCyclic T :=
  hT.isSupercyclic.isCyclic

end Definitions

section Characterizations

/-- A vector $x$ is cyclic for $T$ if and only if the topological closure of the linear span of its
forward orbit equals $\top$. -/
theorem isCyclicVector_iff_topologicalClosure_eq_top {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {T : X →L[𝕜] X} {x : X} :
    IsCyclicVector T x ↔
      (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x)).topologicalClosure = ⊤ := by
  rw [isCyclicVector_iff, Submodule.dense_iff_topologicalClosure_eq_top]

/-- Over a commutative semiring $\mathbb{K}$, a vector $x$ is cyclic for $T$ if and only if the set
$\{p(T)x \mid p \in \mathbb{K}[X]\}$ of polynomial iterates is dense in $X$. -/
theorem isCyclicVector_iff_dense_range_aeval {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
    {T : X →L[𝕜] X} {x : X} :
    IsCyclicVector T x ↔ Dense {y : X | ∃ p : 𝕜[X], y = Polynomial.aeval T p x} := by
  have hset :
      (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X) =
        {y : X | ∃ p : 𝕜[X], y = Polynomial.aeval T p x} := by
    ext y
    constructor
    · intro hy
      refine Submodule.span_induction
        (p := fun z _ ↦ z ∈ {y : X | ∃ p : 𝕜[X], y = Polynomial.aeval T p x})
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨n, rfl⟩
        exact ⟨Polynomial.X ^ n, by simp⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by simp⟩
      · rintro c _ _ ⟨p, rfl⟩
        exact ⟨Polynomial.C c * p, by simp⟩
    · rintro ⟨p, rfl⟩
      classical
      rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum, sum_apply]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  rw [isCyclicVector_iff, hset]

/-- On a Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a vector $x \in H$ is
cyclic for $T$ if and only if $0$ is the only vector orthogonal to every iterate $(T^n)(x)$. -/
theorem isCyclicVector_iff_forall_inner_eq_zero {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H} {x : H} :
    IsCyclicVector T x ↔ ∀ y : H, (∀ n : ℕ, ⟪(T ^ n) x, y⟫_𝕜 = 0) → y = 0 := by
  rw [isCyclicVector_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  constructor
  · intro h y hy
    refine h y (by
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, y⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨n, rfl⟩; exact hy n
      · exact inner_zero_left y
      · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
      · intro c u _ hu; rw [inner_smul_left, hu, mul_zero])
  · intro h y hy
    rw [Submodule.mem_orthogonal] at hy
    exact h y fun n ↦ hy ((T ^ n) x) (Submodule.subset_span ⟨n, rfl⟩)

/-- Symmetric Hilbert-space orthogonality characterization of cyclic vectors with the test vector in
the first inner-product slot. -/
theorem isCyclicVector_iff_forall_inner_left_eq_zero {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H} {x : H} :
    IsCyclicVector T x ↔ ∀ y : H, (∀ n : ℕ, ⟪y, (T ^ n) x⟫_𝕜 = 0) → y = 0 := by
  rw [isCyclicVector_iff_forall_inner_eq_zero]
  simp only [inner_eq_zero_symm]

/-- Metric characterization of supercyclic vectors on seminormed spaces. -/
theorem isSupercyclicVector_iff_metric {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {T : X →L[𝕜] X} {x : X} :
    IsSupercyclicVector T x ↔
      ∀ y : X, ∀ ε > 0, ∃ (c : 𝕜) (n : ℕ), ‖c • (T ^ n) x - y‖ < ε := by
  rw [isSupercyclicVector_iff, Metric.dense_iff]
  constructor
  · intro h y ε hε
    obtain ⟨z, hzB, ⟨c, n, rfl⟩⟩ := h y ε hε
    refine ⟨c, n, ?_⟩
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hzB
  · intro h y ε hε
    obtain ⟨c, n, hlt⟩ := h y ε hε
    refine ⟨c • (T ^ n) x, ?_, ⟨c, n, rfl⟩⟩
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt

end Characterizations

section ConjugacyAndScaling

section SemilinearCore

variable {𝕜₁ 𝕜₂ X Y : Type*} [Semiring 𝕜₁] [Semiring 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} {σ' : 𝕜₂ →+* 𝕜₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommGroup X] [Module 𝕜₁ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜₂ Y] [TopologicalSpace Y]

private lemma inter_clm_pow_apply {g : X → Y} {T : X →L[𝕜₁] X} {S : Y →L[𝕜₂] Y}
    (h : ∀ x, g (T x) = S (g x)) (n : ℕ) (x : X) :
    g ((T ^ n) x) = (S ^ n) (g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, h, ← mul_apply_eq_comp, ← pow_succ]

private lemma symm_intertwine (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X} {S : Y →L[𝕜₂] Y}
    (h : ∀ x, e (T x) = S (e x)) (y : Y) :
    e.symm (S y) = T (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

private lemma isCyclicVector_map_semilinearEquiv (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X}
    {S : Y →L[𝕜₂] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} (hx : IsCyclicVector T x) :
    IsCyclicVector S (e x) := by
  rw [isCyclicVector_iff] at hx ⊢
  have himg :
      e '' (Submodule.span 𝕜₁ (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X) ⊆
        (Submodule.span 𝕜₂ (Set.range fun n : ℕ ↦ (S ^ n) (e x)) : Set Y) := by
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.span_induction
      (p := fun w _ ↦ e w ∈ Submodule.span 𝕜₂ (Set.range fun n : ℕ ↦ (S ^ n) (e x)))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨n, rfl⟩; rw [inter_clm_pow_apply h n x]; exact Submodule.subset_span ⟨n, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smulₛₗ]; exact Submodule.smul_mem _ (σ c) hu
  exact (e.surjective.denseRange.dense_image e.continuous hx).mono himg

private lemma isCyclicVector_map_semilinearEquiv_iff (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X}
    {S : Y →L[𝕜₂] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} :
    IsCyclicVector T x ↔ IsCyclicVector S (e x) :=
  ⟨isCyclicVector_map_semilinearEquiv e h, fun hx ↦ by
    simpa only [e.symm_apply_apply] using
      isCyclicVector_map_semilinearEquiv e.symm (symm_intertwine e h) hx⟩

private lemma isCyclic_iff_of_semilinearEquiv (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X} {S : Y →L[𝕜₂] Y}
    (h : ∀ x, e (T x) = S (e x)) :
    IsCyclic T ↔ IsCyclic S :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, isCyclicVector_map_semilinearEquiv e h hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, isCyclicVector_map_semilinearEquiv e.symm (symm_intertwine e h) hy⟩⟩

private lemma isSupercyclicVector_map_semilinearEquiv (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X}
    {S : Y →L[𝕜₂] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} (hx : IsSupercyclicVector T x) :
    IsSupercyclicVector S (e x) := by
  rw [isSupercyclicVector_iff] at hx ⊢
  have himg :
      e '' {y : X | ∃ (c : 𝕜₁) (n : ℕ), y = c • (T ^ n) x} ⊆
        {z : Y | ∃ (d : 𝕜₂) (n : ℕ), z = d • (S ^ n) (e x)} := by
    rintro _ ⟨_, ⟨c, n, rfl⟩, rfl⟩
    exact ⟨σ c, n, by rw [map_smulₛₗ, inter_clm_pow_apply h n x]⟩
  exact (e.surjective.denseRange.dense_image e.continuous hx).mono himg

private lemma isSupercyclicVector_map_semilinearEquiv_iff (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X}
    {S : Y →L[𝕜₂] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} :
    IsSupercyclicVector T x ↔ IsSupercyclicVector S (e x) :=
  ⟨isSupercyclicVector_map_semilinearEquiv e h, fun hx ↦ by
    simpa only [e.symm_apply_apply] using
      isSupercyclicVector_map_semilinearEquiv e.symm (symm_intertwine e h) hx⟩

private lemma isSupercyclic_iff_of_semilinearEquiv (e : X ≃SL[σ] Y) {T : X →L[𝕜₁] X}
    {S : Y →L[𝕜₂] Y} (h : ∀ x, e (T x) = S (e x)) :
    IsSupercyclic T ↔ IsSupercyclic S :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, isSupercyclicVector_map_semilinearEquiv e h hx⟩,
    fun ⟨y, hy⟩ ↦
      ⟨e.symm y, isSupercyclicVector_map_semilinearEquiv e.symm (symm_intertwine e h) hy⟩⟩

end SemilinearCore

section ContinuousLinearEquivConjugacy

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- A continuous linear equivalence intertwining $T$ and $S$ carries cyclic vectors of $T$ to
cyclic vectors of $S$. -/
theorem IsCyclicVector.map_continuousLinearEquiv {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) {x : X} (hx : IsCyclicVector T x) :
    IsCyclicVector S (e x) :=
  isCyclicVector_map_semilinearEquiv e h hx

/-- Under a continuous linear equivalence intertwining $T$ and $S$, $x$ is cyclic for $T$ iff
$e(x)$ is cyclic for $S$. -/
theorem isCyclicVector_map_continuousLinearEquiv_iff {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} :
    IsCyclicVector T x ↔ IsCyclicVector S (e x) :=
  isCyclicVector_map_semilinearEquiv_iff e h

/-- Cyclicity is preserved under conjugation by a continuous linear equivalence. -/
theorem IsCyclic.conj_continuousLinearEquiv {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) (hT : IsCyclic T) : IsCyclic S :=
  (isCyclic_iff_of_semilinearEquiv e h).mp hT

/-- Cyclicity is invariant under conjugation by a continuous linear equivalence. -/
theorem isCyclic_iff_of_continuousLinearEquiv {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) :
    IsCyclic T ↔ IsCyclic S :=
  isCyclic_iff_of_semilinearEquiv e h

/-- A continuous linear equivalence intertwining $T$ and $S$ carries supercyclic vectors of $T$ to
supercyclic vectors of $S$. -/
theorem IsSupercyclicVector.map_continuousLinearEquiv {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} (hx : IsSupercyclicVector T x) :
    IsSupercyclicVector S (e x) :=
  isSupercyclicVector_map_semilinearEquiv e h hx

/-- Under a continuous linear equivalence intertwining $T$ and $S$, $x$ is supercyclic for $T$ iff
$e(x)$ is supercyclic for $S$. -/
theorem isSupercyclicVector_map_continuousLinearEquiv_iff {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} :
    IsSupercyclicVector T x ↔ IsSupercyclicVector S (e x) :=
  isSupercyclicVector_map_semilinearEquiv_iff e h

/-- Supercyclicity is preserved under conjugation by a continuous linear equivalence. -/
theorem IsSupercyclic.conj_continuousLinearEquiv {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) (hT : IsSupercyclic T) : IsSupercyclic S :=
  (isSupercyclic_iff_of_semilinearEquiv e h).mp hT

/-- Supercyclicity is invariant under conjugation by a continuous linear equivalence. -/
theorem isSupercyclic_iff_of_continuousLinearEquiv {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) :
    IsSupercyclic T ↔ IsSupercyclic S :=
  isSupercyclic_iff_of_semilinearEquiv e h

end ContinuousLinearEquivConjugacy

section LinearIsometryEquivConjugacy

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup X] [Module 𝕜 X]
  [SeminormedAddCommGroup Y] [Module 𝕜 Y]

/-- A linear isometry equivalence intertwining $T$ and $S$ carries cyclic vectors of $T$ to cyclic
vectors of $S$. -/
theorem IsCyclicVector.map_linearIsometryEquiv {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) {x : X} (hx : IsCyclicVector T x) :
    IsCyclicVector S (e x) :=
  hx.map_continuousLinearEquiv (e := e.toContinuousLinearEquiv) h

/-- Under a linear isometry equivalence intertwining $T$ and $S$, $x$ is cyclic for $T$ iff $e(x)$
is cyclic for $S$. -/
theorem isCyclicVector_map_linearIsometryEquiv_iff {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} :
    IsCyclicVector T x ↔ IsCyclicVector S (e x) :=
  isCyclicVector_map_continuousLinearEquiv_iff (e := e.toContinuousLinearEquiv) h

/-- Cyclicity is preserved under conjugation by a linear isometry equivalence. -/
theorem IsCyclic.conj_linearIsometryEquiv {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) (hT : IsCyclic T) : IsCyclic S :=
  hT.conj_continuousLinearEquiv (e := e.toContinuousLinearEquiv) h

/-- Cyclicity is invariant under conjugation by a linear isometry equivalence. -/
theorem isCyclic_iff_of_linearIsometryEquiv {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) :
    IsCyclic T ↔ IsCyclic S :=
  isCyclic_iff_of_continuousLinearEquiv (e := e.toContinuousLinearEquiv) h

/-- A linear isometry equivalence intertwining $T$ and $S$ carries supercyclic vectors of $T$ to
supercyclic vectors of $S$. -/
theorem IsSupercyclicVector.map_linearIsometryEquiv {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} (hx : IsSupercyclicVector T x) :
    IsSupercyclicVector S (e x) :=
  hx.map_continuousLinearEquiv (e := e.toContinuousLinearEquiv) h

/-- Under a linear isometry equivalence intertwining $T$ and $S$, $x$ is supercyclic for $T$ iff
$e(x)$ is supercyclic for $S$. -/
theorem isSupercyclicVector_map_linearIsometryEquiv_iff {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) {x : X} :
    IsSupercyclicVector T x ↔ IsSupercyclicVector S (e x) :=
  isSupercyclicVector_map_continuousLinearEquiv_iff (e := e.toContinuousLinearEquiv) h

/-- Supercyclicity is preserved under conjugation by a linear isometry equivalence. -/
theorem IsSupercyclic.conj_linearIsometryEquiv {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (h : ∀ x, e (T x) = S (e x)) (hT : IsSupercyclic T) : IsSupercyclic S :=
  hT.conj_continuousLinearEquiv (e := e.toContinuousLinearEquiv) h

/-- Supercyclicity is invariant under conjugation by a linear isometry equivalence. -/
theorem isSupercyclic_iff_of_linearIsometryEquiv {e : X ≃ₗᵢ[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (h : ∀ x, e (T x) = S (e x)) :
    IsSupercyclic T ↔ IsSupercyclic S :=
  isSupercyclic_iff_of_continuousLinearEquiv (e := e.toContinuousLinearEquiv) h

end LinearIsometryEquivConjugacy

section AntilinearConjugacy

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℂ H₂]

/-- Under a conjugate-linear (antiunitary) isometry equivalence $J : H_1 \simeq_{\mathrm{li}}^\star
H_2$ intertwining $T$ and $S$, $x$ is cyclic for $T$ iff $J(x)$ is cyclic for $S$. -/
theorem isCyclicVector_map_antilinearIsometryEquiv_iff {J : H₁ ≃ₗᵢ⋆[ℂ] H₂}
    {T : H₁ →L[ℂ] H₁} {S : H₂ →L[ℂ] H₂} (h : ∀ x, J (T x) = S (J x)) {x : H₁} :
    IsCyclicVector T x ↔ IsCyclicVector S (J x) :=
  isCyclicVector_map_semilinearEquiv_iff J.toContinuousLinearEquiv h

/-- Cyclicity is invariant under conjugation by a conjugate-linear (antiunitary) isometry
equivalence $J : H_1 \simeq_{\mathrm{li}}^\star H_2$. -/
theorem isCyclic_iff_of_antilinearIsometryEquiv {J : H₁ ≃ₗᵢ⋆[ℂ] H₂}
    {T : H₁ →L[ℂ] H₁} {S : H₂ →L[ℂ] H₂} (h : ∀ x, J (T x) = S (J x)) :
    IsCyclic T ↔ IsCyclic S :=
  isCyclic_iff_of_semilinearEquiv J.toContinuousLinearEquiv h

/-- Under a conjugate-linear (antiunitary) isometry equivalence $J : H_1 \simeq_{\mathrm{li}}^\star
H_2$ intertwining $T$ and $S$, $x$ is supercyclic for $T$ iff $J(x)$ is supercyclic for $S$. -/
theorem isSupercyclicVector_map_antilinearIsometryEquiv_iff {J : H₁ ≃ₗᵢ⋆[ℂ] H₂}
    {T : H₁ →L[ℂ] H₁} {S : H₂ →L[ℂ] H₂} (h : ∀ x, J (T x) = S (J x)) {x : H₁} :
    IsSupercyclicVector T x ↔ IsSupercyclicVector S (J x) :=
  isSupercyclicVector_map_semilinearEquiv_iff J.toContinuousLinearEquiv h

/-- Supercyclicity is invariant under conjugation by a conjugate-linear (antiunitary) isometry
equivalence $J : H_1 \simeq_{\mathrm{li}}^\star H_2$. -/
theorem isSupercyclic_iff_of_antilinearIsometryEquiv {J : H₁ ≃ₗᵢ⋆[ℂ] H₂}
    {T : H₁ →L[ℂ] H₁} {S : H₂ →L[ℂ] H₂} (h : ∀ x, J (T x) = S (J x)) :
    IsSupercyclic T ↔ IsSupercyclic S :=
  isSupercyclic_iff_of_semilinearEquiv J.toContinuousLinearEquiv h

end AntilinearConjugacy

section ScalingInvariance

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousConstSMul 𝕜 X]

private lemma smul_clm_pow_apply (c : 𝕜) (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    ((c • T) ^ n) x = c ^ n • (T ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, smul_apply, map_smul, smul_smul, pow_succ' c n,
      pow_succ' T n, mul_apply_eq_comp]

/-- Scaling an operator by a nonzero scalar preserves the set of its supercyclic vectors. -/
theorem isSupercyclicVector_smul_iff {c : 𝕜} (hc : c ≠ 0) {T : X →L[𝕜] X} {x : X} :
    IsSupercyclicVector (c • T) x ↔ IsSupercyclicVector T x := by
  have hset :
      {y : X | ∃ (d : 𝕜) (n : ℕ), y = d • ((c • T) ^ n) x} =
        {y : X | ∃ (d : 𝕜) (n : ℕ), y = d • (T ^ n) x} := by
    ext y
    constructor
    · rintro ⟨d, n, rfl⟩
      exact ⟨d * c ^ n, n, by rw [smul_clm_pow_apply, smul_smul]⟩
    · rintro ⟨d, n, rfl⟩
      refine ⟨d * (c ^ n)⁻¹, n, ?_⟩
      rw [smul_clm_pow_apply, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc), mul_one]
  rw [isSupercyclicVector_iff, isSupercyclicVector_iff, hset]

/-- Scaling an operator by a nonzero scalar preserves supercyclicity. -/
theorem isSupercyclic_smul_iff {c : 𝕜} (hc : c ≠ 0) {T : X →L[𝕜] X} :
    IsSupercyclic (c • T) ↔ IsSupercyclic T := by
  simp only [isSupercyclic_iff, isSupercyclicVector_smul_iff hc]

/-- Scaling an operator by a nonzero scalar preserves the set of its cyclic vectors. -/
theorem isCyclicVector_smul_iff {c : 𝕜} (hc : c ≠ 0) {T : X →L[𝕜] X} {x : X} :
    IsCyclicVector (c • T) x ↔ IsCyclicVector T x := by
  have hspan :
      Submodule.span 𝕜 (Set.range fun n : ℕ ↦ ((c • T) ^ n) x) =
        Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨n, rfl⟩
      dsimp only
      rw [smul_clm_pow_apply]
      exact Submodule.smul_mem _ (c ^ n) (Submodule.subset_span ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      dsimp only
      have hmem : ((c • T) ^ n) x ∈ Submodule.span 𝕜 (Set.range fun m : ℕ ↦ ((c • T) ^ m) x) :=
        Submodule.subset_span ⟨n, rfl⟩
      have hsmul := Submodule.smul_mem _ (c ^ n)⁻¹ hmem
      rw [smul_clm_pow_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul] at hsmul
      exact hsmul
  rw [isCyclicVector_iff, isCyclicVector_iff, hspan]

/-- Scaling an operator by a nonzero scalar preserves cyclicity. -/
theorem isCyclic_smul_iff {c : 𝕜} (hc : c ≠ 0) {T : X →L[𝕜] X} :
    IsCyclic (c • T) ↔ IsCyclic T := by
  simp only [isCyclic_iff, isCyclicVector_smul_iff hc]

end ScalingInvariance

end ConjugacyAndScaling

section PolynomialObstructions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma not_dense_span_finset_of_linearIndependent {k : ℕ} (s : Finset X)
    (hs : s.card ≤ k) {w : Fin (k + 1) → X} (hw : LinearIndependent 𝕜 w) :
    ¬ Dense (Submodule.span 𝕜 (s : Set X) : Set X) := by
  intro hdense
  let S : Submodule 𝕜 X := Submodule.span 𝕜 (s : Set X)
  have hfinS : Module.Finite 𝕜 S := FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
  have hclosed : IsClosed (S : Set X) := S.isClosed_of_finiteDimensional
  have htop : S = ⊤ := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top] at hdense
    rwa [hclosed.submodule_topologicalClosure_eq] at hdense
  have hfinX : Module.Finite 𝕜 X := Module.Finite.equiv (Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq ⊤ S htop.symm)).symm
  have hle : Module.finrank 𝕜 X ≤ k := by
    calc Module.finrank 𝕜 X
        = Module.finrank 𝕜 (⊤ : Submodule 𝕜 X) := (finrank_top 𝕜 X).symm
      _ = Module.finrank 𝕜 S := by rw [htop]
      _ ≤ s.card := by simpa using finrank_span_le_card (s : Set X)
      _ ≤ k := hs
  have hge : k + 1 ≤ Module.finrank 𝕜 X := by
    simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank
  omega

/-- No scalar multiple of the identity on a normed space over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ containing two linearly independent vectors is cyclic. -/
theorem not_isCyclic_smul_one (c : 𝕜) (hdim : ∃ u v : X, LinearIndependent 𝕜 ![u, v]) :
    ¬ IsCyclic (c • ContinuousLinearMap.id 𝕜 X) := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨u, v, huv⟩ := hdim
  have hid : ContinuousLinearMap.id 𝕜 X = (1 : X →L[𝕜] X) := rfl
  have hsub :
      Submodule.span 𝕜 (Set.range fun n : ℕ ↦ ((c • ContinuousLinearMap.id 𝕜 X) ^ n) x) ≤
        Submodule.span 𝕜 (({x} : Finset X) : Set X) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [smul_clm_pow_apply, hid, one_pow, one_apply_eq_self]
    exact Submodule.smul_mem _ (c ^ n) (Submodule.subset_span (by simp))
  exact not_dense_span_finset_of_linearIndependent {x} (by simp) huv (hx.mono hsub)

/-- No scalar multiple of the identity on a normed space over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ containing two linearly independent vectors is supercyclic. -/
theorem not_isSupercyclic_smul_one (c : 𝕜) (hdim : ∃ u v : X, LinearIndependent 𝕜 ![u, v]) :
    ¬ IsSupercyclic (c • ContinuousLinearMap.id 𝕜 X) :=
  fun hT ↦ not_isCyclic_smul_one c hdim hT.isCyclic

/-- No operator satisfying a quadratic identity $T^2 = a T + b I$ on a normed space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ containing three linearly independent vectors is
cyclic. -/
theorem not_isCyclic_of_quadratic {T : X →L[𝕜] X} {a b : 𝕜}
    (hquad : T ^ 2 = a • T + b • (1 : X →L[𝕜] X))
    (hdim : ∃ u v w : X, LinearIndependent 𝕜 ![u, v, w]) :
    ¬ IsCyclic T := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨u, v, w, huvw⟩ := hdim
  let s : Finset X := {x, T x}
  have hmem : ∀ n : ℕ, (T ^ n) x ∈ Submodule.span 𝕜 (s : Set X) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 =>
        rw [pow_zero, one_apply_eq_self]
        exact Submodule.subset_span (by simp [s])
      | 1 =>
        rw [pow_one]
        exact Submodule.subset_span (by simp [s])
      | m + 2 =>
        have hpow : T ^ (m + 2) = T ^ 2 * T ^ m := by rw [add_comm m 2, pow_add]
        rw [hpow, hquad, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
          add_apply, smul_apply, smul_apply, ← pow_succ']
        exact Submodule.add_mem _
          (Submodule.smul_mem _ a (ih (m + 1) (by omega)))
          (Submodule.smul_mem _ b (ih m (by omega)))
  have hsub :
      Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) ≤
        Submodule.span 𝕜 (s : Set X) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hmem n
  exact not_dense_span_finset_of_linearIndependent s (Finset.card_le_two) huvw (hx.mono hsub)

/-- No operator satisfying a quadratic identity $T^2 = a T + b I$ on a normed space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ containing three linearly independent vectors is
supercyclic. -/
theorem not_isSupercyclic_of_quadratic {T : X →L[𝕜] X} {a b : 𝕜}
    (hquad : T ^ 2 = a • T + b • (1 : X →L[𝕜] X))
    (hdim : ∃ u v w : X, LinearIndependent 𝕜 ![u, v, w]) :
    ¬ IsSupercyclic T :=
  fun hT ↦ not_isCyclic_of_quadratic hquad hdim hT.isCyclic

/-- No involution ($T^2 = I$) on a normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
containing three linearly independent vectors is cyclic. -/
theorem not_isCyclic_of_sq_eq_one {T : X →L[𝕜] X} (hsq : T ^ 2 = 1)
    (hdim : ∃ u v w : X, LinearIndependent 𝕜 ![u, v, w]) :
    ¬ IsCyclic T :=
  not_isCyclic_of_quadratic (a := 0) (b := 1)
    (by simpa only [zero_smul, one_smul, zero_add] using hsq) hdim

/-- No involution ($T^2 = I$) on a normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
containing three linearly independent vectors is supercyclic. -/
theorem not_isSupercyclic_of_sq_eq_one {T : X →L[𝕜] X} (hsq : T ^ 2 = 1)
    (hdim : ∃ u v w : X, LinearIndependent 𝕜 ![u, v, w]) :
    ¬ IsSupercyclic T :=
  fun hT ↦ not_isCyclic_of_sq_eq_one hsq hdim hT.isCyclic

end PolynomialObstructions

section HildenWallen

open TauCeti (BoundedBorelFunction)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_smul_one_of_forall_mem_spectrum_eq {B : H →L[ℂ] H} [IsStarNormal B] {μ : ℂ}
    (hspec : ∀ z ∈ spectrum ℂ B, z = μ) :
    B = μ • ContinuousLinearMap.id ℂ H := by
  have hid : B.spectrumId = μ • (1 : BoundedBorelFunction (spectrum ℂ B)) := by
    ext z
    simpa only [ContinuousLinearMap.spectrumId_apply, smul_apply, one_apply, smul_eq_mul,
      mul_one] using hspec z.val z.property
  rw [← B.borelCalculus_spectrumId, hid, map_smul, map_one]
  rfl

omit [CompleteSpace H] in
private lemma apply_ne_zero_of_isSupercyclicVector_commute {T P : H →L[ℂ] H} {x : H}
    (hx : IsSupercyclicVector T x) (hP_ne : P ≠ 0) (hcomm : Commute T P) :
    P x ≠ 0 := by
  intro hPx
  apply hP_ne
  ext y
  have hsub : {z : H | ∃ (c : ℂ) (n : ℕ), z = c • (T ^ n) x} ⊆ P ⁻¹' {0} := by
    rintro _ ⟨c, n, rfl⟩
    have hpow : P ((T ^ n) x) = (T ^ n) (P x) := DFunLike.congr_fun (hcomm.pow_left n).symm x
    rw [Set.mem_preimage, Set.mem_singleton_iff, map_smul, hpow, hPx, map_zero, smul_zero]
  have hy := closure_minimal hsub (isClosed_singleton.preimage P.continuous)
    ((isSupercyclicVector_iff.mp hx) y)
  simpa only [Set.mem_preimage, Set.mem_singleton_iff, zero_apply] using hy

private lemma norm_pow_spectralPVM_proj_le {T : H →L[ℂ] H} [IsStarNormal T]
    {α : ℝ} (hα : 0 ≤ α) {U : Set (spectrum ℂ T)} (hU : MeasurableSet U)
    (hU_le : ∀ z ∈ U, ‖(z : ℂ)‖ ≤ α) (x : H) (n : ℕ) :
    ‖(T ^ n) (T.spectralPVM.proj U hU x)‖ ≤ α ^ n * ‖T.spectralPVM.proj U hU x‖ := by
  classical
  let P : H →L[ℂ] H := T.spectralPVM.proj U hU
  have hcomm : Commute T P :=
    (T.forall_commute_spectralPVM_proj_iff T).mpr (Commute.refl T) U hU
  let idSym : BoundedBorelFunction (spectrum ℂ T) := T.spectrumId
  let indU : BoundedBorelFunction (spectrum ℂ T) := BoundedBorelFunction.indicator U hU 1
  have hstep : ∀ y : H, ‖T (P y)‖ ≤ α * ‖P y‖ := by
    intro y
    have hTP : T * P = T.borelCalculus (idSym * indU) := by
      rw [map_mul, T.borelCalculus_spectrumId, T.borelCalculus_indicator]
    rw [show T (P y) = T.borelCalculus (idSym * indU) (P y) by
      rw [← hTP, mul_apply_eq_comp, T.spectralPVM.proj_apply_proj]]
    refine T.norm_borelCalculus_apply_le hα (fun z ↦ ?_) (P y)
    rw [mul_apply]
    by_cases hz : z ∈ U
    · simpa only [idSym, indU, ContinuousLinearMap.spectrumId_apply,
        BoundedBorelFunction.indicator_apply, Set.indicator_of_mem hz, one_apply, mul_one] using
        hU_le z hz
    · simpa only [indU, BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hz, mul_zero,
        norm_zero] using hα
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm_n : (T ^ n) (P x) = P ((T ^ n) x) := DFunLike.congr_fun (hcomm.pow_left n) x
    calc ‖(T ^ (n + 1)) (P x)‖
        = ‖T (P ((T ^ n) x))‖ := by rw [pow_succ', mul_apply_eq_comp, hcomm_n]
      _ ≤ α * ‖P ((T ^ n) x)‖ := hstep ((T ^ n) x)
      _ ≤ α * (α ^ n * ‖P x‖) := by rw [← hcomm_n]; exact mul_le_mul_of_nonneg_left ih hα
      _ = α ^ (n + 1) * ‖P x‖ := by rw [pow_succ', mul_assoc]

private lemma le_norm_pow_spectralPVM_proj {T : H →L[ℂ] H} [IsStarNormal T]
    {β : ℝ} (hβ : 0 < β) {U : Set (spectrum ℂ T)} (hU : MeasurableSet U)
    (hU_ge : ∀ z ∈ U, β ≤ ‖(z : ℂ)‖) (x : H) (n : ℕ) :
    β ^ n * ‖T.spectralPVM.proj U hU x‖ ≤ ‖(T ^ n) (T.spectralPVM.proj U hU x)‖ := by
  classical
  let P : H →L[ℂ] H := T.spectralPVM.proj U hU
  have hcomm : Commute T P :=
    (T.forall_commute_spectralPVM_proj_iff T).mpr (Commute.refl T) U hU
  let idSym : BoundedBorelFunction (spectrum ℂ T) := T.spectrumId
  let indU : BoundedBorelFunction (spectrum ℂ T) := BoundedBorelFunction.indicator U hU 1
  let invSym : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofFunction (fun z ↦ if z ∈ U then (z : ℂ)⁻¹ else 0)
      (Measurable.ite hU (measurable_inv.comp continuous_subtypeVal.measurable) measurable_const)
      ⟨β⁻¹, inv_nonneg.mpr hβ.le, fun z ↦ by
        split_ifs with hz
        · rw [norm_inv]; exact inv_anti₀ hβ (hU_ge z hz)
        · rw [norm_zero]; exact inv_nonneg.mpr hβ.le⟩
  have hstep : ∀ y : H, β * ‖P y‖ ≤ ‖T (P y)‖ := by
    intro y
    have hmul : invSym * (idSym * indU) = indU := by
      ext z
      rw [mul_apply, mul_apply]
      by_cases hz : z ∈ U
      · have hz_ne : (z : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hβ (hU_ge z hz))
        simp only [invSym, idSym, indU, BoundedBorelFunction.ofFunction_apply,
          ContinuousLinearMap.spectrumId_apply, BoundedBorelFunction.indicator_apply,
          Set.indicator_of_mem hz, one_apply, hz, ↓reduceIte, mul_one, inv_mul_cancel₀ hz_ne]
      · simp only [invSym, indU, BoundedBorelFunction.ofFunction_apply,
          BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hz, hz, ↓reduceIte,
          zero_mul]
    have hrec : P y = T.borelCalculus invSym (T (P y)) := by
      have hop : T.borelCalculus invSym * (T * P) = P := by
        calc T.borelCalculus invSym * (T * P)
            = T.borelCalculus (invSym * (idSym * indU)) := by
              rw [map_mul, map_mul, T.borelCalculus_spectrumId, T.borelCalculus_indicator]
          _ = P := by rw [hmul, T.borelCalculus_indicator]
      simpa only [mul_apply_eq_comp, P, T.spectralPVM.proj_apply_proj] using
        (DFunLike.congr_fun hop (P y)).symm
    have hinv_le : ‖P y‖ ≤ β⁻¹ * ‖T (P y)‖ := by
      conv_lhs => rw [hrec]
      refine T.norm_borelCalculus_apply_le (inv_nonneg.mpr hβ.le) (fun z ↦ ?_) (T (P y))
      simp only [invSym, BoundedBorelFunction.ofFunction_apply]
      split_ifs with hz
      · rw [norm_inv]; exact inv_anti₀ hβ (hU_ge z hz)
      · rw [norm_zero]; exact inv_nonneg.mpr hβ.le
    calc β * ‖P y‖
        ≤ β * (β⁻¹ * ‖T (P y)‖) := mul_le_mul_of_nonneg_left hinv_le hβ.le
      _ = ‖T (P y)‖ := by rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm_n : (T ^ n) (P x) = P ((T ^ n) x) := DFunLike.congr_fun (hcomm.pow_left n) x
    calc β ^ (n + 1) * ‖P x‖
        = β * (β ^ n * ‖P x‖) := by rw [pow_succ', mul_assoc]
      _ ≤ β * ‖(T ^ n) (P x)‖ := mul_le_mul_of_nonneg_left ih hβ.le
      _ ≤ ‖T (P ((T ^ n) x))‖ := by rw [hcomm_n]; exact hstep ((T ^ n) x)
      _ = ‖(T ^ (n + 1)) (P x)‖ := by rw [← hcomm_n, pow_succ', mul_apply_eq_comp]

private lemma not_isSupercyclicVector_of_spectral_annuli {T : H →L[ℂ] H} [IsStarNormal T] {x : H}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β)
    {U₁ U₂ : Set (spectrum ℂ T)} (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hU₁_ne : U₁.Nonempty) (hU₂_ne : U₂.Nonempty) (hdisj : Disjoint U₁ U₂)
    (hU₁_le : ∀ z ∈ U₁, ‖(z : ℂ)‖ ≤ α) (hU₂_ge : ∀ z ∈ U₂, β ≤ ‖(z : ℂ)‖) :
    ¬ IsSupercyclicVector T x := by
  intro hx
  let P₁ : H →L[ℂ] H := T.spectralPVM.proj U₁ hU₁_open.measurableSet
  let P₂ : H →L[ℂ] H := T.spectralPVM.proj U₂ hU₂_open.measurableSet
  have hcomm₁ : Commute T P₁ :=
    (T.forall_commute_spectralPVM_proj_iff T).mpr (Commute.refl T) U₁ hU₁_open.measurableSet
  have hcomm₂ : Commute T P₂ :=
    (T.forall_commute_spectralPVM_proj_iff T).mpr (Commute.refl T) U₂ hU₂_open.measurableSet
  have hnorm₁ : 0 < ‖P₁ x‖ := norm_pos_iff.mpr <|
    apply_ne_zero_of_isSupercyclicVector_commute hx (T.spectralPVM_proj_ne_zero hU₁_open hU₁_ne)
      hcomm₁
  have hnorm₂ : 0 < ‖P₂ x‖ := norm_pos_iff.mpr <|
    apply_ne_zero_of_isSupercyclicVector_commute hx (T.spectralPVM_proj_ne_zero hU₂_open hU₂_ne)
      hcomm₂
  let ε : ℝ := min (‖P₁ x‖ / 2) (‖P₂ x‖ / 2)
  have hε : 0 < ε := lt_min (half_pos hnorm₁) (half_pos hnorm₂)
  obtain ⟨c, n, hdist⟩ := isSupercyclicVector_iff_metric.mp hx (P₁ x) ε hε
  have hcomm₁_n : P₁ ((T ^ n) x) = (T ^ n) (P₁ x) :=
    DFunLike.congr_fun (hcomm₁.pow_left n).symm x
  have hcomm₂_n : P₂ ((T ^ n) x) = (T ^ n) (P₂ x) :=
    DFunLike.congr_fun (hcomm₂.pow_left n).symm x
  have hP₁_diff : ‖c • (T ^ n) (P₁ x) - P₁ x‖ < ‖P₁ x‖ / 2 := by
    have h1 : P₁ (c • (T ^ n) x - P₁ x) = c • (T ^ n) (P₁ x) - P₁ x := by
      rw [map_sub, map_smul, hcomm₁_n, T.spectralPVM.proj_apply_proj]
    calc ‖c • (T ^ n) (P₁ x) - P₁ x‖
        = ‖P₁ (c • (T ^ n) x - P₁ x)‖ := by rw [h1]
      _ ≤ ‖c • (T ^ n) x - P₁ x‖ := T.spectralPVM.norm_proj_apply_le U₁ hU₁_open.measurableSet _
      _ < ε := hdist
      _ ≤ ‖P₁ x‖ / 2 := min_le_left _ _
  have hlow_c : 1 / 2 < ‖c‖ * β ^ n := by
    have htri : ‖P₁ x‖ ≤ ‖c • (T ^ n) (P₁ x) - P₁ x‖ + ‖c • (T ^ n) (P₁ x)‖ := by
      simpa only [norm_sub_rev, sub_add_cancel] using
        norm_add_le (P₁ x - c • (T ^ n) (P₁ x)) (c • (T ^ n) (P₁ x))
    have h1 : ‖P₁ x‖ / 2 < ‖c‖ * ‖(T ^ n) (P₁ x)‖ := by rw [norm_smul] at htri; linarith
    have h2 : (1 / 2) * ‖P₁ x‖ < (‖c‖ * β ^ n) * ‖P₁ x‖ := by
      calc (1 / 2) * ‖P₁ x‖
          = ‖P₁ x‖ / 2 := by ring
        _ < ‖c‖ * ‖(T ^ n) (P₁ x)‖ := h1
        _ ≤ ‖c‖ * (α ^ n * ‖P₁ x‖) :=
          mul_le_mul_of_nonneg_left
            (norm_pow_spectralPVM_proj_le hα hU₁_open.measurableSet hU₁_le x n) (norm_nonneg c)
        _ ≤ ‖c‖ * (β ^ n * ‖P₁ x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα hαβ n) hnorm₁.le) (norm_nonneg c)
        _ = (‖c‖ * β ^ n) * ‖P₁ x‖ := by ring
    exact lt_of_mul_lt_mul_right h2 hnorm₁.le
  have hup_c : ‖c‖ * β ^ n < 1 / 2 := by
    have hP₂P₁ : P₂ (P₁ x) = 0 := by
      have h0 := T.spectralPVM.proj_mul_eq_zero_of_disjoint
        hU₂_open.measurableSet hU₁_open.measurableSet hdisj.symm
      simpa only [mul_apply_eq_comp, zero_apply] using DFunLike.congr_fun h0 x
    have h2 : P₂ (c • (T ^ n) x - P₁ x) = c • (T ^ n) (P₂ x) := by
      rw [map_sub, map_smul, hcomm₂_n, hP₂P₁, sub_zero]
    have h3 : (‖c‖ * β ^ n) * ‖P₂ x‖ < (1 / 2) * ‖P₂ x‖ := by
      calc (‖c‖ * β ^ n) * ‖P₂ x‖
          = ‖c‖ * (β ^ n * ‖P₂ x‖) := by ring
        _ ≤ ‖c‖ * ‖(T ^ n) (P₂ x)‖ :=
          mul_le_mul_of_nonneg_left
            (le_norm_pow_spectralPVM_proj hβ hU₂_open.measurableSet hU₂_ge x n) (norm_nonneg c)
        _ = ‖c • (T ^ n) (P₂ x)‖ := (norm_smul c _).symm
        _ = ‖P₂ (c • (T ^ n) x - P₁ x)‖ := by rw [h2]
        _ ≤ ‖c • (T ^ n) x - P₁ x‖ := T.spectralPVM.norm_proj_apply_le U₂ hU₂_open.measurableSet _
        _ < ε := hdist
        _ ≤ ‖P₂ x‖ / 2 := min_le_right _ _
        _ = (1 / 2) * ‖P₂ x‖ := by ring
    exact lt_of_mul_lt_mul_right h3 hnorm₂.le
  linarith

/-- **Hilden--Wallen theorem**: no bounded normal operator on a complex Hilbert space containing
two linearly independent vectors is supercyclic. -/
theorem IsStarNormal.not_isSupercyclic {T : H →L[ℂ] H} [IsStarNormal T]
    (hdim : ∃ u v : H, LinearIndependent ℂ ![u, v]) :
    ¬ IsSupercyclic T := by
  rintro ⟨x, hx⟩
  have : Nontrivial H := by
    obtain ⟨u, v, huv⟩ := hdim
    exact ⟨⟨u, 0, huv.ne_zero (0 : Fin 2)⟩⟩
  obtain ⟨z₀, hz₀⟩ := spectrum.nonempty T
  by_cases hsing : ∀ z ∈ spectrum ℂ T, z = z₀
  · have hT : T = z₀ • ContinuousLinearMap.id ℂ H :=
      eq_smul_one_of_forall_mem_spectrum_eq hsing
    exact not_isSupercyclic_smul_one z₀ hdim (hT ▸ ⟨x, hx⟩)
  · push Not at hsing
    obtain ⟨z₁, hz₁, hne⟩ := hsing
    by_cases hnorm : ∃ w₁ ∈ spectrum ℂ T, ∃ w₂ ∈ spectrum ℂ T, ‖w₁‖ < ‖w₂‖
    · obtain ⟨w₁, hw₁, w₂, hw₂, hlt⟩ := hnorm
      let α : ℝ := ‖w₁‖ + (‖w₂‖ - ‖w₁‖) / 3
      let β : ℝ := ‖w₂‖ - (‖w₂‖ - ‖w₁‖) / 3
      have hα_nonneg : 0 ≤ α := by dsimp only [α]; linarith [norm_nonneg w₁]
      have hαβ : α < β := by dsimp only [α, β]; linarith
      have hβ_pos : 0 < β := by dsimp only [β]; linarith [norm_nonneg w₁]
      let U₁ : Set (spectrum ℂ T) := {z | ‖(z : ℂ)‖ < α}
      let U₂ : Set (spectrum ℂ T) := {z | β < ‖(z : ℂ)‖}
      have hU₁_open : IsOpen U₁ := isOpen_Iio.preimage (continuous_norm.comp continuous_subtypeVal)
      have hU₂_open : IsOpen U₂ := isOpen_Ioi.preimage (continuous_norm.comp continuous_subtypeVal)
      exact not_isSupercyclicVector_of_spectral_annuli hα_nonneg hβ_pos hαβ.le hU₁_open hU₂_open
        ⟨⟨w₁, hw₁⟩, by rw [Set.mem_ofPred_eq]; dsimp only [α]; linarith⟩
        ⟨⟨w₂, hw₂⟩, by rw [Set.mem_ofPred_eq]; dsimp only [β]; linarith⟩
        (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by rw [Set.mem_ofPred_eq] at hz₁ hz₂; linarith)
        (fun z hz ↦ le_of_lt hz) (fun z hz ↦ le_of_lt hz) hx
    · push Not at hnorm
      have heq_norm : ∀ z ∈ spectrum ℂ T, ‖z‖ = ‖z₀‖ := fun z hz ↦
        le_antisymm (hnorm z₀ hz₀ z hz) (hnorm z hz z₀ hz₀)
      have hρ_pos : 0 < ‖z₀‖ := by
        by_contra hle; push Not at hle
        have h0 : z₀ = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg z₀))
        have h1 : z₁ = 0 := norm_eq_zero.mp (by rw [heq_norm z₁ hz₁, h0, norm_zero])
        exact hne (h1.trans h0.symm)
      let δ : ℝ := dist z₁ z₀ / 2
      have hδ : 0 < δ := half_pos (dist_pos.mpr hne)
      let U₁ : Set (spectrum ℂ T) := {z | dist (z : ℂ) z₁ < δ}
      let U₂ : Set (spectrum ℂ T) := {z | dist (z : ℂ) z₀ < δ}
      have hU₁_open : IsOpen U₁ := Metric.isOpen_ball.preimage continuous_subtypeVal
      have hU₂_open : IsOpen U₂ := Metric.isOpen_ball.preimage continuous_subtypeVal
      exact not_isSupercyclicVector_of_spectral_annuli hρ_pos.le hρ_pos le_rfl hU₁_open hU₂_open
        ⟨⟨z₁, hz₁⟩, by simpa only [U₁, Set.mem_ofPred_eq, dist_self]⟩
        ⟨⟨z₀, hz₀⟩, by simpa only [U₂, Set.mem_ofPred_eq, dist_self]⟩
        (Set.disjoint_left.mpr fun z hz₁' hz₂' ↦ by
          have htri := dist_triangle z₁ (z : ℂ) z₀
          rw [dist_comm z₁ (z : ℂ)] at htri
          rw [Set.mem_ofPred_eq] at hz₁' hz₂'; dsimp only [δ] at hz₁' hz₂'; linarith)
        (fun z _ ↦ le_of_eq (heq_norm z.val z.property)) (fun z _ ↦ le_of_eq
            (heq_norm z.val z.property).symm) hx

/-- Orthonormal-pair form of the Hilden--Wallen theorem: no bounded normal operator on a complex
Hilbert space containing two orthonormal vectors is supercyclic. -/
theorem IsStarNormal.not_isSupercyclic_of_exists_orthonormal_pair {T : H →L[ℂ] H}
    [IsStarNormal T] (horth : ∃ u v : H, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0) :
    ¬ IsSupercyclic T := by
  obtain ⟨u, v, hu, hv, huv⟩ := horth
  refine IsStarNormal.not_isSupercyclic ⟨u, v, ?_⟩
  have hpair : Orthonormal ℂ ![u, v] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, hu]
    · simp [huv]
    · change ⟪v, u⟫_ℂ = 0; rw [← inner_conj_symm, huv, map_zero]
    · simp [inner_self_eq_norm_sq_to_K, hv]
  exact hpair.linearIndependent

end HildenWallen

section Witnesses

/-- On the one-dimensional Hilbert space $\mathbb{C}$, the identity operator is supercyclic (and
normal), demonstrating sharpness of the dimension hypothesis in the Hilden--Wallen theorem. -/
theorem isSupercyclic_id_complex : IsSupercyclic (ContinuousLinearMap.id ℂ ℂ) := by
  refine ⟨1, ?_⟩
  rw [isSupercyclicVector_iff]
  have huniv :
      {y : ℂ | ∃ (c : ℂ) (n : ℕ), y = c • ((ContinuousLinearMap.id ℂ ℂ) ^ n) 1} = Set.univ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ⟨y, 0, by simp⟩
  rw [huniv]; exact dense_univ

/-- On $\mathbb{C}^2$, there exists a normal continuous linear operator (namely
$\mathrm{diag}(1, 2)$) that is cyclic but not supercyclic. -/
theorem exists_isStarNormal_isCyclic_not_isSupercyclic :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsStarNormal T ∧ IsCyclic T ∧ ¬ IsSupercyclic T := by
  let d : Fin 2 → ℂ := ![1, 2]
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ d i * x i
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
  have hT_apply : ∀ (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2), (T x) i = d i * x i :=
    fun _ _ ↦ rfl
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hT_apply, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_mul', star_one, star_ofNat]
    ring
  have hT_normal : IsStarNormal T := hT_sa.isStarNormal
  have hT_cyclic : IsCyclic T := by
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    refine ⟨v, ?_⟩
    rw [isCyclicVector_iff]
    have htop : Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) v) = ⊤ := by
      rw [eq_top_iff]; intro y _
      have hy_eq : y = (2 * y 0 - y 1) • (T ^ 0) v + (y 1 - y 0) • (T ^ 1) v := by
        ext i; fin_cases i <;> simp [v, hT_apply, d] <;> ring
      rw [hy_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [htop]; exact dense_univ
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have horth : ∃ u v : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 :=
    ⟨b 0, b 1, b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.2 (by decide)⟩
  exact ⟨T, hT_normal, hT_cyclic, IsStarNormal.not_isSupercyclic_of_exists_orthonormal_pair horth⟩

/-- On $\mathbb{C}^2$, the identity operator is not cyclic. -/
theorem not_isCyclic_id_finTwo :
    ¬ IsCyclic (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hli : LinearIndependent ℂ ![b 0, b 1] := by
    rw [show ![b 0, b 1] = ⇑b by ext i; fin_cases i <;> rfl]
    exact b.orthonormal.linearIndependent
  simpa only [one_smul] using not_isCyclic_smul_one (1 : ℂ) ⟨b 0, b 1, hli⟩

end Witnesses

end Dynamics
