module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import PaperLib.Topology.MetricSpace.NegativeType.Ultrametric

/-!
# Endpoint Theory of Supremal Negative Type, Sánchez's Characterization, and Exact Benchmarks

This module establishes the finite-space endpoint structure of supremal $p$-negative type
$\wp(X)$, Sánchez's explicit description of endpoint isotropic vectors, and exact benchmark
evaluations for collinear and inner-product spaces:

1. **Li–Weston endpoint theorem on finite spaces
   (`Metric.nontrivial_of_supremalPNegativeType_ne_top`,
   `Metric.two_le_card_of_supremalPNegativeType_ne_top`,
   `Metric.three_le_card_of_supremalPNegativeType_ne_top`,
   `Metric.not_isStrictPNegativeType_supremalPNegativeType`,
   `Metric.exists_zeroSumVec_inner_pDistLin_eq_zero_at_supremal`,
   `Metric.li_weston_endpoint`)**:
   whenever $\wp(X) < \infty$, the space $X$ is nontrivial (and on finite metric spaces has
   cardinality at least $3$); on any finite pseudometric space with $\wp(X) < \infty$, openness of
   strict $p$-negative type precludes strict $\wp(X)$-negative type and produces a nonzero
   isotropic zero-sum vector $\xi \in F_0(X) \setminus \{0\}$ with
   $\langle D_{\wp(X)} \xi, \xi \rangle = 0$.
2. **Sánchez's endpoint null-space and inverse-all-ones characterization
   (`Metric.ker_pDistLin_le_zeroSumSubmodule_at_supremal`,
   `Metric.sanchez_singular_at_supremal`,
   `Metric.pDistLin_mem_span_allOnes_of_inner_eq_zero`,
   `Metric.sanchez_invertible_at_supremal`,
   `Metric.sanchez_matrix_inv_at_supremal`)**:
   on any finite pseudometric space with $\wp(X) < \infty$, one always has
   $\ker(D_{\wp(X)}) \subseteq F_0(X)$, so every nonzero $\xi \in \ker(D_{\wp(X)})$ is an
   endpoint isotropic vector; conversely, when $D_{\wp(X)}$ is invertible (as a linear equivalence
   or via $\det(D_{\wp(X)}) \in \mathbb{R}^\times$), the vector $\xi = D_{\wp(X)}^{-1}\mathbf{1}$
   satisfies $\xi \in F_0(X) \setminus \{0\}$ and $\langle D_{\wp(X)} \xi, \xi \rangle = 0$.
3. **Exact benchmark evaluations (`Metric.supremalPNegativeType_collinear_three`,
   `Metric.supremalPNegativeType_real`, `Metric.supremalPNegativeType_innerProductSpace`,
   `Metric.supremalPNegativeType_euclideanSpace`,
   `Metric.supremalPNegativeType_euclideanSpace_fin`)**:
   $\wp(\{0, 1, 2\}) = \wp(\mathbb{R}) = \wp(H) = \wp(\mathbb{R}^d) = 2$ for every nontrivial
   real inner-product space $H$ and every $d > 0$.

## Main declarations

* `Metric.nontrivial_of_supremalPNegativeType_ne_top`,
  `Metric.two_le_card_of_supremalPNegativeType_ne_top`,
  `Metric.three_le_card_of_supremalPNegativeType_ne_top`,
  `Metric.not_isStrictPNegativeType_supremalPNegativeType`,
  `Metric.exists_zeroSumVec_inner_pDistLin_eq_zero_at_supremal`,
  `Metric.li_weston_endpoint`.
* `Metric.ker_pDistLin_le_zeroSumSubmodule_at_supremal`,
  `Metric.sanchez_singular_at_supremal`,
  `Metric.pDistLin_mem_span_allOnes_of_inner_eq_zero`,
  `Metric.sanchez_invertible_at_supremal`,
  `Metric.sanchez_matrix_inv_at_supremal`.
* `Metric.supremalPNegativeType_collinear_three`,
  `Metric.supremalPNegativeType_real`,
  `Metric.supremalPNegativeType_innerProductSpace`,
  `Metric.supremalPNegativeType_euclideanSpace`,
  `Metric.supremalPNegativeType_euclideanSpace_fin`.

## References

* Ian Doust, Anthony Weston, *Polygonal equalities and $p$-negative type*, arXiv:2404.06658
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Topology

namespace Metric

/-! ### Li–Weston Endpoint Theorem on Finite Spaces -/

section LiWestonEndpoint

/-- Any pseudometric space with finite supremal $p$-negative type $\wp(X) < \infty$ is
nontrivial. -/
theorem nontrivial_of_supremalPNegativeType_ne_top {X : Type*} [PseudoMetricSpace X]
    (h : supremalPNegativeType X ≠ ⊤) : Nontrivial X := by
  by_contra hnot
  have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnot
  exact h (supremalPNegativeType_of_subsingleton X)

/-- Any finite pseudometric space with $\wp(X) < \infty$ has at least $2$ points. -/
theorem two_le_card_of_supremalPNegativeType_ne_top {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (h : supremalPNegativeType X ≠ ⊤) : 2 ≤ Fintype.card X := by
  have : Nontrivial X := nontrivial_of_supremalPNegativeType_ne_top h
  exact Fintype.one_lt_card

/-- Any finite metric space with $\wp(X) < \infty$ has at least $3$ points. -/
theorem three_le_card_of_supremalPNegativeType_ne_top {X : Type*} [MetricSpace X] [Fintype X]
    (h : supremalPNegativeType X ≠ ⊤) : 3 ≤ Fintype.card X := by
  by_contra hlt
  exact h (supremalPNegativeType_of_card_le_two (by omega))

/-- On a finite pseudometric space $X$ with $\wp(X) < \infty$, the space $X$ fails to have
strict $\wp(X)$-negative type. -/
theorem not_isStrictPNegativeType_supremalPNegativeType {X : Type*} [PseudoMetricSpace X]
    [Finite X] (h : supremalPNegativeType X ≠ ⊤) :
    ¬ IsStrictPNegativeType (supremalPNegativeType X).toReal X := by
  intro hstrict
  set w : ℝ := (supremalPNegativeType X).toReal
  have hmem : {p : ℝ | IsStrictPNegativeType p X} ∈ 𝓝 w :=
    (isOpen_setOf_isStrictPNegativeType X).mem_nhds hstrict
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hstrict' : IsStrictPNegativeType (w + ε / 2) X := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  have hle : ENNReal.ofReal (w + ε / 2) ≤ ENNReal.ofReal w := by
    rw [ofReal_toReal_supremalPNegativeType h]
    exact le_supremalPNegativeType_of_isPNegativeType hstrict'.isPNegativeType
  have hpos : 0 < w + ε / 2 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (half_pos hε_pos)
  have hlt : ENNReal.ofReal w < ENNReal.ofReal (w + ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right w (half_pos hε_pos))
  exact hlt.not_ge hle

/-- On a finite pseudometric space $X$ with $\wp(X) < \infty$, there exists a nonzero zero-sum
vector $\xi \in F_0(X)$ isotropic for $D_{\wp(X)}$:
$\langle D_{\wp(X)} \xi, \xi \rangle = 0$. -/
theorem exists_zeroSumVec_inner_pDistLin_eq_zero_at_supremal {X : Type*} [PseudoMetricSpace X]
    [Fintype X] (h : supremalPNegativeType X ≠ ⊤) :
    ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
      ξ ≠ 0 ∧ ⟪pDistLin (supremalPNegativeType X).toReal X ξ, ξ⟫_ℝ = 0 := by
  have hnt : ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
      ⟪pDistLin (supremalPNegativeType X).toReal X ξ, ξ⟫_ℝ ≤ 0 :=
    isPNegativeType_fintype_iff.mp (isPNegativeType_supremalPNegativeType h)
  have hnot : ¬ ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
      ξ ≠ 0 → ⟪pDistLin (supremalPNegativeType X).toReal X ξ, ξ⟫_ℝ < 0 := by
    rw [← isStrictPNegativeType_fintype_iff]
    exact not_isStrictPNegativeType_supremalPNegativeType h
  push Not at hnot
  obtain ⟨ξ, hξ_mem, hξ_ne, hξ_ge⟩ := hnot
  exact ⟨ξ, hξ_mem, hξ_ne, le_antisymm (hnt ξ hξ_mem) hξ_ge⟩

/-- **Li–Weston endpoint theorem.** Every finite pseudometric space $X$ with $\wp(X) < \infty$
is of $\wp(X)$-negative type, is nontrivial, and is not of strict $\wp(X)$-negative type. -/
theorem li_weston_endpoint {X : Type*} [PseudoMetricSpace X] [Finite X]
    (h : supremalPNegativeType X ≠ ⊤) :
    IsPNegativeType (supremalPNegativeType X).toReal X ∧
      Nontrivial X ∧
      ¬ IsStrictPNegativeType (supremalPNegativeType X).toReal X :=
  ⟨isPNegativeType_supremalPNegativeType h,
    nontrivial_of_supremalPNegativeType_ne_top h,
    not_isStrictPNegativeType_supremalPNegativeType h⟩

end LiWestonEndpoint

/-! ### Sánchez's Endpoint Null-Space and Inverse-All-Ones Characterization -/

section SanchezCharacterization

/-- **Sánchez's endpoint kernel inclusion.** On a finite pseudometric space $X$ with
$\wp(X) < \infty$, the kernel of $D_{\wp(X)}$ is contained in the zero-sum hyperplane $F_0(X)$.
-/
theorem ker_pDistLin_le_zeroSumSubmodule_at_supremal {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (h : supremalPNegativeType X ≠ ⊤) :
    LinearMap.ker (pDistLin (supremalPNegativeType X).toReal X) ≤
      EuclideanSpace.zeroSumSubmodule X := by
  set w : ℝ := (supremalPNegativeType X).toReal
  intro u hu
  have hDu : pDistLin w X u = 0 := LinearMap.mem_ker.mp hu
  have hnt : ∀ η ∈ EuclideanSpace.zeroSumSubmodule X, ⟪pDistLin w X η, η⟫_ℝ ≤ 0 :=
    isPNegativeType_fintype_iff.mp (isPNegativeType_supremalPNegativeType h)
  by_contra hu_not
  have hinner_ne : ⟪u, EuclideanSpace.allOnes X⟫_ℝ ≠ 0 :=
    mt EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes.mpr hu_not
  let v : EuclideanSpace ℝ X := (⟪u, EuclideanSpace.allOnes X⟫_ℝ)⁻¹ • u
  have hDv : pDistLin w X v = 0 := by
    simp only [v, map_smul, hDu, smul_zero]
  have hv1 : ⟪v, EuclideanSpace.allOnes X⟫_ℝ = 1 := by
    simp only [v, inner_smul_left, conj_trivial, inv_mul_cancel₀ hinner_ne]
  have hneg : ∀ z : EuclideanSpace ℝ X, ⟪pDistLin w X z, z⟫_ℝ ≤ 0 := fun z ↦ by
    let c : ℝ := ⟪z, EuclideanSpace.allOnes X⟫_ℝ
    let η : EuclideanSpace ℝ X := z - c • v
    have hη_mem : η ∈ EuclideanSpace.zeroSumSubmodule X := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes]
      simp only [η, inner_sub_left, inner_smul_left, conj_trivial, hv1, mul_one, c, sub_self]
    have hz_eq : z = η + c • v := (sub_add_cancel z (c • v)).symm
    have hD_eq : pDistLin w X z = pDistLin w X η := by
      rw [hz_eq, map_add, map_smul, hDv, smul_zero, add_zero]
    have hcross : ⟪pDistLin w X η, v⟫_ℝ = 0 := by
      rw [inner_pDistLin_left_eq_right, hDv, inner_zero_right]
    have hquad : ⟪pDistLin w X z, z⟫_ℝ = ⟪pDistLin w X η, η⟫_ℝ := by
      rw [hD_eq, hz_eq, inner_add_right, inner_smul_right, hcross, mul_zero, add_zero]
    rw [hquad]
    exact hnt η hη_mem
  classical
  have hdist_zero : ∀ x y : X, dist x y = 0 := fun x y ↦ by
    let e : X → EuclideanSpace ℝ X := fun a ↦
      WithLp.toLp 2 fun z ↦ if z = a then (1 : ℝ) else 0
    have hinner_basis : ∀ a b : X, ⟪pDistLin w X (e a), e b⟫_ℝ = distPow w b a := fun a b ↦ by
      rw [inner_pDistLin_eq_sum]
      simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_quad : ⟪pDistLin w X (e x + e y), e x + e y⟫_ℝ = 2 * distPow w x y := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        hinner_basis x x, hinner_basis y y, hinner_basis x y, hinner_basis y x,
        distPow_self, distPow_self, distPow_comm w y x]
      ring
    have hle0 : distPow w x y ≤ 0 := by linarith [hneg (e x + e y)]
    by_contra hd_ne
    have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd_ne)
    have hpow_pos : 0 < distPow w x y := by
      rw [distPow_of_dist_ne_zero hd_ne]
      exact Real.rpow_pos_of_pos hd_pos w
    linarith
  have htop : supremalPNegativeType X = ⊤ :=
    ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
      have hnt_r : IsPNegativeType (r : ℝ) X := by
        rw [isPNegativeType_fintype_iff]
        intro ξ _
        rw [inner_pDistLin_self]
        have h0 : ∀ x y : X, distPow (r : ℝ) x y * ξ.ofLp x * ξ.ofLp y = 0 := fun x y ↦ by
          rw [distPow_eq_zero_of_dist_eq_zero (hdist_zero x y), zero_mul, zero_mul]
        simp [h0]
      have hle := le_supremalPNegativeType_of_isPNegativeType hnt_r
      rwa [ENNReal.ofReal_coe_nnreal] at hle
  exact h htop

/-- **Sánchez's endpoint characterization (singular case).** On a finite pseudometric space $X$
with $\wp(X) < \infty$, every nonzero vector $\xi \in \ker(D_{\wp(X)})$ lies in
$F_0(X) \setminus \{0\}$ and satisfies $\langle D_{\wp(X)} \xi, \xi \rangle = 0$. -/
theorem sanchez_singular_at_supremal {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (h : supremalPNegativeType X ≠ ⊤) {ξ : EuclideanSpace ℝ X}
    (hker : ξ ∈ LinearMap.ker (pDistLin (supremalPNegativeType X).toReal X))
    (hne : ξ ≠ 0) :
    ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧
      ξ ≠ 0 ∧
      ⟪pDistLin (supremalPNegativeType X).toReal X ξ, ξ⟫_ℝ = 0 :=
  ⟨ker_pDistLin_le_zeroSumSubmodule_at_supremal h hker, hne, by
    rw [LinearMap.mem_ker.mp hker, inner_zero_left]⟩

/-- First-order optimality for isotropic zero-sum vectors: if a finite pseudometric space $X$ has
$p$-negative type and $\eta \in F_0(X)$ satisfies $\langle D_p \eta, \eta \rangle = 0$, then
$D_p \eta \in \mathbb{R}\mathbf{1}$. -/
theorem pDistLin_mem_span_allOnes_of_inner_eq_zero {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {p : ℝ} (hp : IsPNegativeType p X) {η : EuclideanSpace ℝ X}
    (hη : η ∈ EuclideanSpace.zeroSumSubmodule X) (hiso : ⟪pDistLin p X η, η⟫_ℝ = 0) :
    pDistLin p X η ∈ Submodule.span ℝ {EuclideanSpace.allOnes X} := by
  have hnt : ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0 :=
    isPNegativeType_fintype_iff.mp hp
  have horth : pDistLin p X η ∈ (EuclideanSpace.zeroSumSubmodule X)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro ζ hζ
    rw [real_inner_comm]
    set a : ℝ := ⟪pDistLin p X η, ζ⟫_ℝ
    set b : ℝ := ⟪pDistLin p X ζ, ζ⟫_ℝ
    have hquad : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := fun t ↦ by
      have hmem : η + t • ζ ∈ EuclideanSpace.zeroSumSubmodule X :=
        Submodule.add_mem _ hη (Submodule.smul_mem _ t hζ)
      have hle := hnt (η + t • ζ) hmem
      have hexp : ⟪pDistLin p X (η + t • ζ), η + t • ζ⟫_ℝ = 2 * t * a + t ^ 2 * b := by
        have hsymm : ⟪pDistLin p X ζ, η⟫_ℝ = a := by
          rw [inner_pDistLin_left_eq_right, real_inner_comm]
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          hiso, hsymm]
        dsimp only [a, b]
        ring
      linarith
    by_contra ha
    have hd : 0 < |b| + 1 := by positivity
    have hle := hquad (a / (|b| + 1))
    have hpos : 0 < 2 * (a / (|b| + 1)) * a + (a / (|b| + 1)) ^ 2 * b := by
      have hrew : 2 * (a / (|b| + 1)) * a + (a / (|b| + 1)) ^ 2 * b =
          a ^ 2 * (2 * |b| + 2 + b) / (|b| + 1) ^ 2 := by
        field_simp [hd.ne']
      rw [hrew]
      have h1 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have h2 : 0 < 2 * |b| + 2 + b := by linarith [neg_abs_le b, abs_nonneg b]
      positivity
    linarith
  rw [EuclideanSpace.zeroSumSubmodule_eq_span_allOnes_orthogonal,
    Submodule.orthogonal_orthogonal] at horth
  exact horth

/-- **Sánchez's endpoint characterization (invertible case).** On a finite pseudometric space $X$
with $\wp(X) < \infty$, if `e` is a linear automorphism of $\mathbb{R}^X$ whose underlying linear
map is $D_{\wp(X)}$, then $\xi = e^{-1}(\mathbf{1})$ satisfies
$\xi \in F_0(X) \setminus \{0\}$ and $\langle D_{\wp(X)} \xi, \xi \rangle = 0$. -/
theorem sanchez_invertible_at_supremal {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (h : supremalPNegativeType X ≠ ⊤)
    (e : EuclideanSpace ℝ X ≃ₗ[ℝ] EuclideanSpace ℝ X)
    (he : e.toLinearMap = pDistLin (supremalPNegativeType X).toReal X) :
    e.symm (EuclideanSpace.allOnes X) ∈ EuclideanSpace.zeroSumSubmodule X ∧
      e.symm (EuclideanSpace.allOnes X) ≠ 0 ∧
      ⟪pDistLin (supremalPNegativeType X).toReal X (e.symm (EuclideanSpace.allOnes X)),
        e.symm (EuclideanSpace.allOnes X)⟫_ℝ = 0 := by
  set w : ℝ := (supremalPNegativeType X).toReal
  obtain ⟨η, hη_mem, hη_ne, hiso⟩ := exists_zeroSumVec_inner_pDistLin_eq_zero_at_supremal h
  have hspan : pDistLin w X η ∈ Submodule.span ℝ {EuclideanSpace.allOnes X} :=
    pDistLin_mem_span_allOnes_of_inner_eq_zero
      (isPNegativeType_supremalPNegativeType h) hη_mem hiso
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have he_apply : ∀ z : EuclideanSpace ℝ X, e z = pDistLin w X z := fun z ↦
    DFunLike.congr_fun he z
  have hc_ne : c ≠ 0 := by
    intro hc0
    have he0 : e η = 0 := by rw [he_apply, ← hc, hc0, zero_smul]
    exact hη_ne (e.map_eq_zero_iff.mp he0)
  have hsymm : e.symm (EuclideanSpace.allOnes X) = c⁻¹ • η := by
    refine e.injective ?_
    rw [e.apply_symm_apply, map_smul, he_apply, ← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hmem : e.symm (EuclideanSpace.allOnes X) ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [hsymm]
    exact Submodule.smul_mem _ c⁻¹ hη_mem
  have hne : e.symm (EuclideanSpace.allOnes X) ≠ 0 := by
    rw [hsymm]
    exact smul_ne_zero (inv_ne_zero hc_ne) hη_ne
  refine ⟨hmem, hne, ?_⟩
  rw [← he_apply, e.apply_symm_apply, real_inner_comm]
  exact EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes.mp hmem

/-- **Sánchez's endpoint characterization (nonsingular matrix inverse).** On a finite pseudometric
space $X$ with $\wp(X) < \infty$, if $\det(D_{\wp(X)})$ is a unit, then
$\xi = D_{\wp(X)}^{-1} \mathbf{1}$ satisfies $\xi \in F_0(X) \setminus \{0\}$ and
$\langle D_{\wp(X)} \xi, \xi \rangle = 0$. -/
theorem sanchez_matrix_inv_at_supremal {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] (h : supremalPNegativeType X ≠ ⊤)
    (hdet : IsUnit (pDistMatrix (supremalPNegativeType X).toReal X).det) :
    Matrix.toEuclideanLin (pDistMatrix (supremalPNegativeType X).toReal X)⁻¹
        (EuclideanSpace.allOnes X) ∈ EuclideanSpace.zeroSumSubmodule X ∧
      Matrix.toEuclideanLin (pDistMatrix (supremalPNegativeType X).toReal X)⁻¹
        (EuclideanSpace.allOnes X) ≠ 0 ∧
      ⟪pDistLin (supremalPNegativeType X).toReal X
        (Matrix.toEuclideanLin (pDistMatrix (supremalPNegativeType X).toReal X)⁻¹
          (EuclideanSpace.allOnes X)),
        Matrix.toEuclideanLin (pDistMatrix (supremalPNegativeType X).toReal X)⁻¹
          (EuclideanSpace.allOnes X)⟫_ℝ = 0 := by
  set w : ℝ := (supremalPNegativeType X).toReal
  set M : Matrix X X ℝ := pDistMatrix w X
  let e : EuclideanSpace ℝ X ≃ₗ[ℝ] EuclideanSpace ℝ X :=
    { toLinearMap := pDistLin w X
      invFun := Matrix.toEuclideanLin M⁻¹
      left_inv := fun ξ ↦ by
        rw [pDistLin_eq_toEuclideanLin]
        ext x
        change (M⁻¹.mulVec (M.mulVec ξ.ofLp)) x = ξ.ofLp x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      right_inv := fun ξ ↦ by
        rw [pDistLin_eq_toEuclideanLin]
        ext x
        change (M.mulVec (M⁻¹.mulVec ξ.ofLp)) x = ξ.ofLp x
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec] }
  exact sanchez_invertible_at_supremal h e rfl

end SanchezCharacterization

/-! ### Exact Benchmark Evaluations for Collinear and Inner-Product Spaces -/

section Benchmarks

/-- The collinear three-point subset $\{0, 1, 2\} \subset \mathbb{R}$ has exact supremal
$p$-negative type $\wp(\{0, 1, 2\}) = 2$. -/
theorem supremalPNegativeType_collinear_three :
    supremalPNegativeType ({0, 1, 2} : Set ℝ) = 2 :=
  le_antisymm supremalPNegativeType_le_two_of_collinear
    ((two_le_supremalPNegativeType_of_innerProductSpace ℝ).trans
      (isometry_subtypeVal (s := ({0, 1, 2} : Set ℝ))).supremalPNegativeType_le)

/-- The real line $\mathbb{R}$ has exact supremal $p$-negative type $\wp(\mathbb{R}) = 2$. -/
theorem supremalPNegativeType_real : supremalPNegativeType ℝ = 2 :=
  le_antisymm supremalPNegativeType_real_le_two
    (two_le_supremalPNegativeType_of_innerProductSpace ℝ)

/-- Every nontrivial real inner-product space $H$ (not necessarily complete) has exact supremal
$p$-negative type $\wp(H) = 2$. -/
theorem supremalPNegativeType_innerProductSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] : supremalPNegativeType H = 2 := by
  refine le_antisymm ?_ (two_le_supremalPNegativeType_of_innerProductSpace H)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hf : Isometry (fun t : ℝ ↦ (t / ‖v‖) • v) := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne', Real.dist_eq]
  exact hf.supremalPNegativeType_le.trans supremalPNegativeType_real_le_two

/-- Every nontrivial finite-dimensional Euclidean space $\mathbb{R}^\iota$ has exact supremal
$p$-negative type $\wp(\mathbb{R}^\iota) = 2$. -/
theorem supremalPNegativeType_euclideanSpace (ι : Type*) [Fintype ι] [Nonempty ι] :
    supremalPNegativeType (EuclideanSpace ℝ ι) = 2 :=
  supremalPNegativeType_innerProductSpace (EuclideanSpace ℝ ι)

/-- For every positive dimension $d > 0$, the Euclidean space $\mathbb{R}^d$ has exact supremal
$p$-negative type $\wp(\mathbb{R}^d) = 2$. -/
theorem supremalPNegativeType_euclideanSpace_fin {d : ℕ} (hd : 0 < d) :
    supremalPNegativeType (EuclideanSpace ℝ (Fin d)) = 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact supremalPNegativeType_euclideanSpace (Fin d)

end Benchmarks

end Metric
