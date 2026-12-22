module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.InjectiveFactors
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Tracial Conditional Expectations on Group von Neumann Algebras

Foundations (under standard Lean axioms) for tracial subalgebras $N \le L(G)$ of a discrete group
von
Neumann algebra:
the Tomita involution $J$ on $\ell^2(G)$, the Hilbert algebra commutant theorem on
$L^2(N) = \overline{N \delta_1}$, lifting operators in $R_N'$ to $N$, and the unique normal
trace-preserving conditional expectation $\mathbb{E}_N : L(G) \to N$.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal
open TauCeti

namespace VonNeumannAlgebra

section GenericExpectationHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Construct `M.IsInjective` from a unital positive $M$-bimodule linear map
$\mathcal{B}(H) \to M$, avoiding `StarOrderedRing` instance diamonds on concrete Hilbert spaces
such as $\ell^2(G)$. -/
theorem isInjective_of_expectation {M : VonNeumannAlgebra H}
    (E : (H →L[ℂ] H) →ₗ[ℂ] M)
    (hpos : ∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ (E T).val)
    (hone : E 1 = 1)
    (hl : ∀ (b : M) (T : H →L[ℂ] H), E (b.val * T) = b * E T)
    (hr : ∀ (T : H →L[ℂ] H) (b : M), E (T * b.val) = E T * b) : M.IsInjective :=
  isInjective_iff_nonempty_subtype.mpr ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀ E fun T hT ↦ hpos T hT
    map_one' := hone
    map_mul_left' := hl
    map_mul_right' := hr }⟩

/-- Unpack `M.IsInjective` into a unital positive $M$-bimodule linear map
$\mathcal{B}(H) \to M$. -/
theorem exists_expectation_of_isInjective {M : VonNeumannAlgebra H} (hM : M.IsInjective) :
    ∃ E : (H →L[ℂ] H) →ₗ[ℂ] M,
      (∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ (E T).val) ∧
      E 1 = 1 ∧
      (∀ (b : M) (T : H →L[ℂ] H), E (b.val * T) = b * E T) ∧
      (∀ (T : H →L[ℂ] H) (b : M), E (T * b.val) = E T * b) := by
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  exact ⟨E.toLinearMap, fun T hT ↦ map_nonneg E hT, E.map_one',
    E.map_mul_left, E.map_mul_right⟩

end GenericExpectationHelpers

section GroupTomitaAndExpectation

variable {G : Type*} [Group G]

/-- Faithfulness of the vector $\delta_1$ on $L(G)$: if $x \in L(G)$ kills $\delta_1$, then
$x = 0$. -/
theorem eq_zero_of_apply_groupDelta_one'
    {x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hx : x ∈ groupVonNeumannAlgebra G) (h0 : x (groupDelta (1 : G)) = 0) : x = 0 := by
  have htr : groupTrace G (star ⟨x, hx⟩ * ⟨x, hx⟩) = 0 := by
    rw [groupTrace_apply]
    change ⟪groupDelta (1 : G), (star x * x) (groupDelta (1 : G))⟫_ℂ = 0
    rw [mul_apply_eq_comp, h0, map_zero, inner_zero_right]
  exact congrArg Subtype.val ((isFaithful_groupTrace G) ⟨x, hx⟩ htr)

lemma memℓp_groupTomitaJ (ξ : lp (fun _ : G ↦ ℂ) 2) :
    Memℓp (fun g : G ↦ star (ξ g⁻¹)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h := ((Equiv.inv G).summable_iff
    (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
  convert h using 1
  funext g; simp [Equiv.inv_apply]

/-- The antiunitary Tomita involution $J$ on $\ell^2(G)$ given by
$(J \xi)(g) = \overline{\xi(g^{-1})}$. -/
noncomputable def groupTomitaJ :
    lp (fun _ : G ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun ξ := ⟨fun g ↦ star (ξ g⁻¹), memℓp_groupTomitaJ ξ⟩
  invFun ξ := ⟨fun g ↦ star (ξ g⁻¹), memℓp_groupTomitaJ ξ⟩
  left_inv ξ := by ext g; simp
  right_inv ξ := by ext g; simp
  map_add' ξ η := by
    ext g
    change star (ξ g⁻¹ + η g⁻¹) = star (ξ g⁻¹) + star (η g⁻¹)
    exact star_add _ _
  map_smul' c ξ := by
    ext g
    change star (c * ξ g⁻¹) = star c * star (ξ g⁻¹)
    exact map_mul (starRingEnd ℂ) c (ξ g⁻¹)
  norm_map' ξ := by
    let η : lp (fun _ : G ↦ ℂ) 2 := ⟨fun g ↦ star (ξ g⁻¹), memℓp_groupTomitaJ ξ⟩
    change ‖η‖ = ‖ξ‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      have hterm : (fun g : G ↦ ‖η g‖ ^ (2 : ℝ≥0∞).toReal) =
          fun g : G ↦ ‖ξ g⁻¹‖ ^ (2 : ℝ≥0∞).toReal := by
        funext g; simp [η]
      rw [hterm]
      exact Equiv.tsum_eq (Equiv.inv G) (fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)
    rw [h2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

@[simp] theorem groupTomitaJ_apply (ξ : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    groupTomitaJ ξ g = star (ξ g⁻¹) := rfl

@[simp] theorem groupTomitaJ_symm : (groupTomitaJ (G := G)).symm = groupTomitaJ := rfl

@[simp] theorem groupTomitaJ_invol (ξ : lp (fun _ : G ↦ ℂ) 2) :
    groupTomitaJ (groupTomitaJ ξ) = ξ := by ext g; simp

@[simp] theorem groupTomitaJ_groupDelta (g : G) :
    groupTomitaJ (groupDelta g) = groupDelta g⁻¹ := by
  classical
  ext x; rw [groupTomitaJ_apply, groupDelta_eq_single, groupDelta_eq_single]
  by_cases h : x = g⁻¹
  · subst h; simp
  · have h' : x⁻¹ ≠ g := fun hx ↦ h (by rw [← hx, inv_inv])
    simp [h, h']

theorem inner_groupTomitaJ (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪groupTomitaJ ξ, groupTomitaJ η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hterm : (fun g : G ↦ ⟪groupTomitaJ ξ g, groupTomitaJ η g⟫_ℂ) =
      fun g : G ↦ ⟪η g⁻¹, ξ g⁻¹⟫_ℂ := by
    funext g
    change ⟪(starRingEnd ℂ) (ξ g⁻¹ : ℂ), (starRingEnd ℂ) (η g⁻¹ : ℂ)⟫_ℂ =
      ⟪(η g⁻¹ : ℂ), (ξ g⁻¹ : ℂ)⟫_ℂ
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]
  rw [hterm]
  exact Equiv.tsum_eq (Equiv.inv G) (fun g : G ↦ ⟪η g, ξ g⟫_ℂ)

theorem inner_groupTomitaJ_left (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪groupTomitaJ ξ, η⟫_ℂ = ⟪groupTomitaJ η, ξ⟫_ℂ := by
  conv_lhs => rw [← groupTomitaJ_invol η]
  exact inner_groupTomitaJ ξ (groupTomitaJ η)

theorem inner_groupTomitaJ_right (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪ξ, groupTomitaJ η⟫_ℂ = ⟪η, groupTomitaJ ξ⟫_ℂ := by
  conv_lhs => rw [← groupTomitaJ_invol ξ]
  exact inner_groupTomitaJ (groupTomitaJ ξ) η

/-- For every $x \in L(G)$, $J(x \delta_1) = x^* \delta_1$. -/
theorem groupTomitaJ_apply_delta (x : groupVonNeumannAlgebra G) :
    groupTomitaJ (x.val (groupDelta (1 : G))) = (star x.val) (groupDelta (1 : G)) := by
  ext g
  rw [groupTomitaJ_apply, ← inner_groupDelta_left, ← inner_groupDelta_left]
  have h1 : star ⟪groupDelta g⁻¹, x.val (groupDelta (1 : G))⟫_ℂ =
      ⟪x.val (groupDelta (1 : G)), leftRegularCLM G g⁻¹ (groupDelta (1 : G))⟫_ℂ := by
    rw [leftRegularCLM_groupDelta, mul_one, RCLike.star_def, inner_conj_symm]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  have htr := (isTracialState_groupTrace G).map_mul_comm (star x) (leftRegularElem G g⁻¹)
  rw [groupTrace_apply, groupTrace_apply] at htr
  change ⟪groupDelta (1 : G), (star x.val * leftRegularCLM G g⁻¹) (groupDelta (1 : G))⟫_ℂ =
    ⟪groupDelta (1 : G), (leftRegularCLM G g⁻¹ * star x.val) (groupDelta (1 : G))⟫_ℂ at htr
  rw [← mul_apply_eq_comp, htr, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_leftRegularCLM, inv_inv,
    leftRegularCLM_groupDelta, mul_one]

/-- The right-multiplication operator $R_x = J x^* J \in L(G)'$ associated to $x \in L(G)$. -/
noncomputable def rightMulOp (x : groupVonNeumannAlgebra G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ groupTomitaJ ((star x.val) (groupTomitaJ ξ))
      map_add' := fun ξ η ↦ by simp
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_self_apply] }
    ‖x.val‖ fun ξ ↦ by
      change ‖groupTomitaJ ((star x.val) (groupTomitaJ ξ))‖ ≤ ‖x.val‖ * ‖ξ‖
      rw [groupTomitaJ.norm_map]
      exact (ContinuousLinearMap.le_opNorm (star x.val) (groupTomitaJ ξ)).trans
        (by rw [norm_star, groupTomitaJ.norm_map])

@[simp] theorem rightMulOp_apply (x : groupVonNeumannAlgebra G) (ξ : lp (fun _ : G ↦ ℂ) 2) :
    rightMulOp x ξ = groupTomitaJ ((star x.val) (groupTomitaJ ξ)) := rfl

theorem norm_rightMulOp_le (x : groupVonNeumannAlgebra G) : ‖rightMulOp x‖ ≤ ‖x.val‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

@[simp] theorem rightMulOp_one : rightMulOp (1 : groupVonNeumannAlgebra G) = 1 := by
  ext ξ g; simp

@[simp] theorem rightMulOp_star (x : groupVonNeumannAlgebra G) :
    star (rightMulOp x) = rightMulOp (star x) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    rightMulOp_apply, rightMulOp_apply, inner_groupTomitaJ_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  conv_rhs => rw [← groupTomitaJ_invol η]
  rw [inner_groupTomitaJ, show star (star x).val = x.val from star_star x.val]

theorem rightMulOp_mul (x y : groupVonNeumannAlgebra G) :
    rightMulOp (x * y) = rightMulOp y * rightMulOp x := by
  ext ξ g
  change groupTomitaJ ((star (x.val * y.val)) (groupTomitaJ ξ)) g =
    groupTomitaJ ((star y.val) (groupTomitaJ (groupTomitaJ ((star x.val) (groupTomitaJ ξ))))) g
  rw [groupTomitaJ_invol, star_mul, mul_apply_eq_comp]

theorem rightMulOp_leftRegularElem (g : G) :
    rightMulOp (leftRegularElem G g) = rightRegularCLM G g⁻¹ := by
  ext ξ x
  rw [rightMulOp_apply, groupTomitaJ_apply, coe_leftRegularElem, star_leftRegularCLM,
    leftRegularCLM_apply, groupTomitaJ_apply, rightRegularCLM_apply]
  simp [mul_inv_rev]

private lemma groupTomitaJ_leftRegular (g : G) (η : lp (fun _ : G ↦ ℂ) 2) :
    groupTomitaJ (leftRegularCLM G g η) = rightRegularCLM G g (groupTomitaJ η) := by
  ext k; simp [mul_inv_rev]

private lemma groupTomitaJ_rightRegular (g : G) (η : lp (fun _ : G ↦ ℂ) 2) :
    groupTomitaJ (rightRegularCLM G g η) = leftRegularCLM G g (groupTomitaJ η) := by
  ext k; simp [mul_inv_rev]

theorem rightMulOp_mem_commutant (x : groupVonNeumannAlgebra G) :
    rightMulOp x ∈ (groupVonNeumannAlgebra G).commutant := by
  rw [groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨g, rfl⟩ | hT)
  · ext1 ξ
    change leftRegularCLM G g (rightMulOp x ξ) = rightMulOp x (leftRegularCLM G g ξ)
    have hcomm := DFunLike.congr_fun
      (mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g)
        (star x.val) (star_mem x.property)) (groupTomitaJ ξ)
    simp only [mul_apply_eq_comp] at hcomm
    rw [rightMulOp_apply, rightMulOp_apply, groupTomitaJ_leftRegular, hcomm,
      groupTomitaJ_rightRegular]
  · obtain ⟨g, hg⟩ := Set.mem_star.mp hT
    have hT' : T = leftRegularCLM G g⁻¹ := by rw [← star_leftRegularCLM, hg, star_star]
    rw [hT']
    ext1 ξ
    change leftRegularCLM G g⁻¹ (rightMulOp x ξ) = rightMulOp x (leftRegularCLM G g⁻¹ ξ)
    have hcomm := DFunLike.congr_fun
      (mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g⁻¹)
        (star x.val) (star_mem x.property)) (groupTomitaJ ξ)
    simp only [mul_apply_eq_comp] at hcomm
    rw [rightMulOp_apply, rightMulOp_apply, groupTomitaJ_leftRegular, hcomm,
      groupTomitaJ_rightRegular]

/-- On $L(G) \delta_1$, $R_x(y \delta_1) = (y x) \delta_1$. -/
theorem rightMulOp_apply_delta (x y : groupVonNeumannAlgebra G) :
    rightMulOp x (y.val (groupDelta (1 : G))) = (y.val * x.val) (groupDelta (1 : G)) := by
  rw [rightMulOp_apply, groupTomitaJ_apply_delta, ← mul_apply_eq_comp]
  have hmul : star x.val * star y.val = star (y * x).val := by
    change star x.val * star y.val = star (y.val * x.val); rw [star_mul]
  rw [hmul, ← groupTomitaJ_apply_delta (y * x), groupTomitaJ_invol]; rfl

theorem isCyclicVector_commutant_groupDelta_one :
    (groupVonNeumannAlgebra G).commutant.IsCyclicVector (groupDelta (1 : G)) := by
  rw [isCyclicVector_iff, eq_top_iff]
  intro ξ _
  have hmem : ∀ g : G, groupDelta g ∈
      (groupVonNeumannAlgebra G).commutant.cyclicSubspace (groupDelta (1 : G)) := fun g ↦ by
    have h := apply_mem_cyclicSubspace
      (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g⁻¹) (groupDelta (1 : G))
    simpa [rightRegularCLM_groupDelta] using h
  have horth : ∀ η ∈ ((groupVonNeumannAlgebra G).commutant.cyclicSubspace
      (groupDelta (1 : G)))ᗮ, η = 0 := fun η hη ↦ by
    ext g
    have := hη (groupDelta g) (hmem g)
    simpa [inner_groupDelta_left] using this
  have htop : (groupVonNeumannAlgebra G).commutant.cyclicSubspace (groupDelta (1 : G)) = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal
      (K := (groupVonNeumannAlgebra G).commutant.cyclicSubspace (groupDelta (1 : G)))]
    rw [eq_top_iff]; intro v _ w hw; rw [horth w hw, inner_zero_left]
  rw [htop]; trivial

/-- The cyclic subspace $L^2(N) = \overline{N \delta_1} \subseteq \ell^2(G)$ for a subalgebra
$N \le L(G)$. -/
noncomputable def subL2 (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    Submodule ℂ (lp (fun _ : G ↦ ℂ) 2) :=
  N.cyclicSubspace (groupDelta (1 : G))

theorem subL2_def (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    subL2 N = N.cyclicSubspace (groupDelta (1 : G)) := rfl

theorem isClosed_subL2 (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    IsClosed (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) :=
  isClosed_cyclicSubspace N (groupDelta (1 : G))

instance completeSpace_subL2 (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    CompleteSpace (subL2 N) :=
  (isClosed_subL2 N).completeSpace_coe

/-- The orthogonal projection $e_N : \ell^2(G) \to L^2(N)$ as a bounded operator on $\ell^2(G)$. -/
noncomputable def subL2Proj (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  (subL2 N).starProjection

theorem subL2Proj_def (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    subL2Proj N = (subL2 N).starProjection := rfl

theorem subL2Proj_mem_commutant (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    subL2Proj N ∈ N.commutant :=
  starProjection_cyclicSubspace_mem_commutant N (groupDelta (1 : G))

/-- The subspace $L^2(N)$ is invariant under left multiplication by elements of $N$. -/
theorem apply_mem_subL2 {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    {a : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (ha : a ∈ N)
    {ξ : lp (fun _ : G ↦ ℂ) 2} (hξ : ξ ∈ subL2 N) : a ξ ∈ subL2 N := by
  have hcl : IsClosed (a ⁻¹' (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2))) :=
    (isClosed_subL2 N).preimage a.continuous
  have hsub : ((fun b : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 ↦
      b (groupDelta (1 : G))) '' (N : Set _)) ⊆
      a ⁻¹' (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) := by
    rintro _ ⟨b, hb, rfl⟩
    change a (b (groupDelta (1 : G))) ∈ subL2 N
    rw [← mul_apply_eq_comp]
    exact apply_mem_cyclicSubspace (mul_mem ha hb) (groupDelta (1 : G))
  have hclos : (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) ⊆
      a ⁻¹' (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) := by
    rw [subL2, coe_cyclicSubspace]
    exact closure_minimal hsub hcl
  exact hclos hξ

/-- The subspace $L^2(N)$ is invariant under the Tomita involution $J$. -/
theorem groupTomitaJ_mem_subL2 {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) {ξ : lp (fun _ : G ↦ ℂ) 2} (hξ : ξ ∈ subL2 N) :
    groupTomitaJ ξ ∈ subL2 N := by
  have hcl : IsClosed ((groupTomitaJ (G := G) : lp (fun _ : G ↦ ℂ) 2 → _) ⁻¹'
      (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2))) :=
    (isClosed_subL2 N).preimage (groupTomitaJ (G := G)).continuous
  have hsub : ((fun a : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 ↦
      a (groupDelta (1 : G))) '' (N : Set _)) ⊆
      (groupTomitaJ (G := G) : lp (fun _ : G ↦ ℂ) 2 → _) ⁻¹'
        (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) := by
    rintro _ ⟨a, ha, rfl⟩
    change groupTomitaJ (a (groupDelta (1 : G))) ∈ subL2 N
    rw [groupTomitaJ_apply_delta ⟨a, hNM ha⟩]
    exact apply_mem_cyclicSubspace (star_mem ha) (groupDelta (1 : G))
  have hclos : (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) ⊆
      (groupTomitaJ (G := G) : lp (fun _ : G ↦ ℂ) 2 → _) ⁻¹'
        (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) := by
    rw [subL2, coe_cyclicSubspace]
    exact closure_minimal hsub hcl
  exact hclos hξ

/-- The subspace $L^2(N)$ is invariant under right multiplication $R_a$ for $a \in N$. -/
theorem rightMulOp_mem_subL2 {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) {a : N}
    {ξ : lp (fun _ : G ↦ ℂ) 2} (hξ : ξ ∈ subL2 N) :
    rightMulOp ⟨a.val, hNM a.property⟩ ξ ∈ subL2 N := by
  rw [rightMulOp_apply]
  exact groupTomitaJ_mem_subL2 hNM
    (apply_mem_subL2 (star_mem a.property) (groupTomitaJ_mem_subL2 hNM hξ))

/-- Left multiplication by $a \in N$ restricted to $L^2(N)$. -/
noncomputable def subL2Left {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)} (a : N) :
    subL2 N →L[ℂ] subL2 N :=
  (a.val.comp (subL2 N).subtypeL).codRestrict (subL2 N) fun ξ ↦
    apply_mem_subL2 a.property ξ.property

/-- Right multiplication by $a \in N$ restricted to $L^2(N)$. -/
noncomputable def subL2Right {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) : subL2 N →L[ℂ] subL2 N :=
  ((rightMulOp ⟨a.val, hNM a.property⟩).comp (subL2 N).subtypeL).codRestrict (subL2 N) fun ξ ↦
    rightMulOp_mem_subL2 hNM ξ.property

/-- The Tomita involution $J$ restricted to $L^2(N)$. -/
noncomputable def subL2J {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) : subL2 N ≃ₗᵢ⋆[ℂ] subL2 N where
  toFun ξ := ⟨groupTomitaJ ξ.val, groupTomitaJ_mem_subL2 hNM ξ.property⟩
  invFun ξ := ⟨groupTomitaJ ξ.val, groupTomitaJ_mem_subL2 hNM ξ.property⟩
  left_inv ξ := Subtype.ext (groupTomitaJ_invol ξ.val)
  right_inv ξ := Subtype.ext (groupTomitaJ_invol ξ.val)
  map_add' ξ η := Subtype.ext (map_add groupTomitaJ ξ.val η.val)
  map_smul' c ξ := Subtype.ext (map_smulₛₗ groupTomitaJ c ξ.val)
  norm_map' ξ := groupTomitaJ.norm_map ξ.val

/-- The vector $\delta_1$ viewed as an element of $L^2(N)$. -/
noncomputable def subL2Delta (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) : subL2 N :=
  ⟨groupDelta (1 : G), self_mem_cyclicSubspace N (groupDelta (1 : G))⟩

private lemma subL2_dense_apply_delta {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    {ξ η : subL2 N}
    (h : ∀ a : N, ⟪subL2Left a (subL2Delta N), ξ⟫_ℂ =
      ⟪subL2Left a (subL2Delta N), η⟫_ℂ) :
    ξ = η := by
  apply Subtype.ext
  have hdiff : ξ.val - η.val ∈ (subL2 N)ᗮ := by
    intro w hw
    have hw' : w ∈ closure ((fun a : lp (fun _ : G ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : G ↦ ℂ) 2 ↦ a (groupDelta (1 : G))) '' (N : Set _)) := by
      have : w ∈ (subL2 N : Set (lp (fun _ : G ↦ ℂ) 2)) := hw
      rwa [subL2, coe_cyclicSubspace] at this
    have hzero : ((fun a : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 ↦
        a (groupDelta (1 : G))) '' (N : Set _)) ⊆
        {v | ⟪v, ξ.val - η.val⟫_ℂ = 0} := by
      rintro _ ⟨a, ha, rfl⟩
      change ⟪a (groupDelta (1 : G)), ξ.val - η.val⟫_ℂ = 0
      rw [inner_sub_right, sub_eq_zero]
      exact h ⟨a, ha⟩
    have hcl0 : IsClosed {v | ⟪v, ξ.val - η.val⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact closure_minimal hzero hcl0 hw'
  have h0 : ⟪ξ.val - η.val, ξ.val - η.val⟫_ℂ = 0 :=
      hdiff (ξ.val - η.val) (sub_mem ξ.property η.property)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma subL2_ext_apply_delta {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    {S T : subL2 N →L[ℂ] subL2 N}
    (h : ∀ a : N, S (subL2Left a (subL2Delta N)) = T (subL2Left a (subL2Delta N))) :
    S = T := by
  ext1 ξ
  have hcl : IsClosed {v : subL2 N | S v = T v} := isClosed_eq S.continuous T.continuous
  have hsub : {v : subL2 N | ∃ a : N, subL2Left a (subL2Delta N) = v} ⊆
      {v | S v = T v} := by
    rintro _ ⟨a, rfl⟩; exact h a
  have hdens : Dense {v : subL2 N | ∃ a : N, subL2Left a (subL2Delta N) = v} := by
    intro v
    have hv : v.val ∈ closure ((fun a : lp (fun _ : G ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : G ↦ ℂ) 2 ↦ a (groupDelta (1 : G))) '' (N : Set _)) := by
      rw [← coe_cyclicSubspace]
      exact v.property
    rw [Metric.mem_closure_iff] at hv ⊢
    intro ε hε
    obtain ⟨w, ⟨a, ha, rfl⟩, hw⟩ := hv ε hε
    exact ⟨subL2Left ⟨a, ha⟩ (subL2Delta N), ⟨⟨a, ha⟩, rfl⟩, hw⟩
  exact closure_minimal hsub hcl (hdens.closure_eq.symm ▸ Set.mem_univ ξ)

private lemma subL2J_invol {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (ξ : subL2 N) :
    subL2J hNM (subL2J hNM ξ) = ξ :=
  Subtype.ext (groupTomitaJ_invol ξ.val)

private lemma subL2J_subL2Left_star {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) (ξ : subL2 N) :
    subL2J hNM (subL2Left a (subL2J hNM ξ)) = subL2Right hNM (star a) ξ := by
  apply Subtype.ext
  change groupTomitaJ (a.val (groupTomitaJ ξ.val)) =
    groupTomitaJ ((star (star a.val)) (groupTomitaJ ξ.val))
  rw [star_star]

private lemma subL2J_subL2Right_star {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) (ξ : subL2 N) :
    subL2J hNM (subL2Right hNM a (subL2J hNM ξ)) = subL2Left (star a) ξ := by
  apply Subtype.ext
  change groupTomitaJ (groupTomitaJ ((star a.val) (groupTomitaJ (groupTomitaJ ξ.val)))) =
    (star a.val) ξ.val
  rw [groupTomitaJ_invol, groupTomitaJ_invol]

private lemma subL2Left_comm_subL2Right {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a b : N) :
    subL2Left a * subL2Right hNM b = subL2Right hNM b * subL2Left a := by
  ext1 ξ; apply Subtype.ext
  change a.val (rightMulOp ⟨b.val, hNM b.property⟩ ξ.val) =
      rightMulOp ⟨b.val, hNM b.property⟩ (a.val ξ.val)
  have h := DFunLike.congr_fun
    (mem_commutant_iff.mp (rightMulOp_mem_commutant ⟨b.val, hNM b.property⟩) a.val
        (hNM a.property)) ξ.val
  simpa [mul_apply_eq_comp] using h

private lemma subL2Left_star {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)} (a : N) :
    star (subL2Left a) = subL2Left (star a) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪(a.val : _ →L[ℂ] _) η.val, ξ.val⟫_ℂ = ⟪η.val, (star a.val) ξ.val⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma subL2Right_star {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) :
    star (subL2Right hNM a) = subL2Right hNM (star a) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪rightMulOp ⟨a.val, hNM a.property⟩ η.val, ξ.val⟫_ℂ =
    ⟪η.val, rightMulOp ⟨star a.val, hNM (star_mem a.property)⟩ ξ.val⟫_ℂ
  have hst : rightMulOp ⟨star a.val, hNM (star_mem a.property)⟩ =
      star (rightMulOp ⟨a.val, hNM a.property⟩) :=
    (rightMulOp_star ⟨a.val, hNM a.property⟩).symm
  rw [hst, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma subL2J_apply_comm_left_delta {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) {B : subL2 N →L[ℂ] subL2 N}
    (hB : ∀ a : N, B * subL2Left a = subL2Left a * B) :
    subL2J hNM (B (subL2Delta N)) = (star B) (subL2Delta N) := by
  apply subL2_dense_apply_delta; intro a
  have h1 : ⟪subL2Left a (subL2Delta N), subL2J hNM (B (subL2Delta N))⟫_ℂ =
      ⟪B (subL2Delta N), subL2J hNM (subL2Left a (subL2Delta N))⟫_ℂ := by
    change ⟪a.val (groupDelta (1 : G)), groupTomitaJ (B (subL2Delta N)).val⟫_ℂ =
      ⟪(B (subL2Delta N)).val, groupTomitaJ (a.val (groupDelta (1 : G)))⟫_ℂ
    exact inner_groupTomitaJ_right _ _
  have hja : subL2J hNM (subL2Left a (subL2Delta N)) = subL2Left (star a) (subL2Delta N) := by
    apply Subtype.ext; exact groupTomitaJ_apply_delta ⟨a.val, hNM a.property⟩
  rw [h1, hja, ← subL2Left_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  have hBa := congrArg (fun T : subL2 N →L[ℂ] subL2 N ↦ T (subL2Delta N)) (hB a)
  simp only [mul_apply_eq_comp] at hBa
  rw [← hBa, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **Hilbert algebra commutant theorem on $L^2(N)$:** every operator in $L_N'$ commutes with
every operator in $R_N'$. -/
theorem commute_of_comm_subL2Left_subL2Right {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) {A S : subL2 N →L[ℂ] subL2 N}
    (hA : ∀ a : N, A * subL2Left a = subL2Left a * A)
    (hS : ∀ a : N, S * subL2Right hNM a = subL2Right hNM a * S) :
    A * S = S * A := by
  have hdelta : ∀ (B T : subL2 N →L[ℂ] subL2 N),
      (∀ a : N, B * subL2Left a = subL2Left a * B) →
      (∀ a : N, T * subL2Right hNM a = subL2Right hNM a * T) →
      B (T (subL2Delta N)) = T (B (subL2Delta N)) := by
    intro B T hB hT
    let C : subL2 N →L[ℂ] subL2 N :=
      LinearMap.mkContinuous
        { toFun := fun ξ ↦ subL2J hNM (T (subL2J hNM ξ))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun c ξ ↦ by
            simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_self_apply] }
        ‖T‖ fun ξ ↦ by
          change ‖subL2J hNM (T (subL2J hNM ξ))‖ ≤ ‖T‖ * ‖ξ‖
          rw [(subL2J hNM).norm_map]
          exact (T.le_opNorm _).trans (by rw [(subL2J hNM).norm_map])
    have hC : ∀ a : N, C * subL2Left a = subL2Left a * C := fun a ↦ by
      ext1 ξ
      have ht := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2J hNM ξ)) (hT (star a))
      simp only [mul_apply_eq_comp] at ht
      change subL2J hNM (T (subL2J hNM (subL2Left a ξ))) =
        subL2Left a (subL2J hNM (T (subL2J hNM ξ)))
      have h1 : subL2J hNM (subL2Left a ξ) = subL2Right hNM (star a) (subL2J hNM ξ) := by
        simpa [subL2J_invol] using subL2J_subL2Left_star hNM a (subL2J hNM ξ)
      rw [h1, ht]
      conv_lhs => rw [← subL2J_invol hNM (T (subL2J hNM ξ))]
      rw [subL2J_subL2Right_star, star_star]
    have hCstar : ∀ a : N, star C * subL2Left a = subL2Left a * star C := fun a ↦ by
      have h := congrArg star (hC (star a))
      simpa [star_mul, subL2Left_star] using h.symm
    have hBstar : ∀ a : N, star B * subL2Left a = subL2Left a * star B := fun a ↦ by
      have h := congrArg star (hB (star a))
      simpa [star_mul, subL2Left_star] using h.symm
    have hJdelta : subL2J hNM (subL2Delta N) = subL2Delta N := by
      apply Subtype.ext; change groupTomitaJ (groupDelta (1 : G)) = groupDelta (1 : G)
      simp
    have hT_eq : T (subL2Delta N) = (star C) (subL2Delta N) := by
      have h := subL2J_apply_comm_left_delta hNM hC
      have hCδ : C (subL2Delta N) = subL2J hNM (T (subL2Delta N)) := by
        change subL2J hNM (T (subL2J hNM (subL2Delta N))) = _; rw [hJdelta]
      rw [hCδ, subL2J_invol] at h
      exact h
    have hTB : T (B (subL2Delta N)) = subL2J hNM (C ((star B) (subL2Delta N))) := by
      have h1 := subL2J_apply_comm_left_delta hNM hB
      have h2 : subL2J hNM (C (subL2J hNM (B (subL2Delta N)))) = T (B (subL2Delta N)) := by
        change subL2J hNM (subL2J hNM (T (subL2J hNM (subL2J hNM (B (subL2Delta N)))))) = _
        rw [subL2J_invol, subL2J_invol]
      rw [← h1, h2]
    rw [hT_eq, hTB]
    apply subL2_dense_apply_delta; intro a
    have h1 : ⟪subL2Left a (subL2Delta N), subL2J hNM (C ((star B) (subL2Delta N)))⟫_ℂ =
        ⟪C ((star B) (subL2Delta N)), subL2Left (star a) (subL2Delta N)⟫_ℂ := by
      have hja : subL2J hNM (subL2Left a (subL2Delta N)) = subL2Left (star a) (subL2Delta N) := by
        apply Subtype.ext; exact groupTomitaJ_apply_delta ⟨a.val, hNM a.property⟩
      rw [← hja]
      change ⟪(subL2Left a (subL2Delta N)).val,
        groupTomitaJ (C ((star B) (subL2Delta N))).val⟫_ℂ =
        ⟪(C ((star B) (subL2Delta N))).val,
        groupTomitaJ (subL2Left a (subL2Delta N)).val⟫_ℂ
      exact inner_groupTomitaJ_right _ _
    rw [h1]
    have h2 : ⟪C ((star B) (subL2Delta N)), subL2Left (star a) (subL2Delta N)⟫_ℂ =
        ⟪(star B) (subL2Delta N), subL2Left (star a) ((star C) (subL2Delta N))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      have hc := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2Delta N)) (hCstar (star a))
      simp only [mul_apply_eq_comp] at hc; rw [hc]
    rw [h2]
    have hb := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2Delta N)) (hBstar a)
    simp only [mul_apply_eq_comp] at hb
    calc ⟪subL2Left a (subL2Delta N), B ((star C) (subL2Delta N))⟫_ℂ
        = ⟪(star B) (subL2Left a (subL2Delta N)), (star C) (subL2Delta N)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left B _ _).symm
      _ = ⟪subL2Left a ((star B) (subL2Delta N)), (star C) (subL2Delta N)⟫_ℂ := by rw [hb]
      _ = ⟪(star B) (subL2Delta N), subL2Left (star a) ((star C) (subL2Delta N))⟫_ℂ := by
            rw [← subL2Left_star]
            exact (ContinuousLinearMap.adjoint_inner_right (subL2Left a) _ _).symm
  apply subL2_ext_apply_delta; intro a
  have hSa : ∀ b : N, (S * subL2Left a) * subL2Right hNM b =
      subL2Right hNM b * (S * subL2Left a) := fun b ↦ by
    rw [mul_assoc, subL2Left_comm_subL2Right, ← mul_assoc, hS b, mul_assoc]
  have hd := hdelta A (S * subL2Left a) hA hSa
  have hAa := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2Delta N)) (hA a)
  simp only [mul_apply_eq_comp] at hd hAa ⊢
  rw [hd, hAa]

/-- Compression of an operator $T$ on $\ell^2(G)$ to $L^2(N)$. -/
noncomputable def compressSubL2 (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2))
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) : subL2 N →L[ℂ] subL2 N :=
  ((subL2 N).orthogonalProjectionOnto).comp (T.comp (subL2 N).subtypeL)

private lemma compressSubL2_comm_left {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hT : T ∈ N.commutant) (a : N) :
    compressSubL2 N T * subL2Left a = subL2Left a * compressSubL2 N T := by
  ext1 ξ; apply Subtype.ext
  have he := subL2Proj_mem_commutant N
  have h1 := DFunLike.congr_fun (mem_commutant_iff.mp he a.val a.property) (T ξ.val)
  have h2 := DFunLike.congr_fun (mem_commutant_iff.mp hT a.val a.property) ξ.val
  change (subL2 N).starProjection (T (a.val ξ.val)) = a.val ((subL2 N).starProjection (T ξ.val))
  simp only [mul_apply_eq_comp, subL2Proj] at h1 h2
  rw [← h2, ← h1]

private lemma compressSubL2_star_mul_self_nonneg
    (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2))
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    0 ≤ compressSubL2 N (star T * T) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun ξ η ↦ ?_, fun ξ ↦ ?_⟩
  · change ⟪(subL2 N).starProjection ((star T * T) ξ.val), η.val⟫_ℂ =
      ⟪ξ.val, (subL2 N).starProjection ((star T * T) η.val)⟫_ℂ
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr η.property]
    conv_rhs =>
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr ξ.property]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · change 0 ≤ ⟪(subL2 N).starProjection ((star T * T) ξ.val), ξ.val⟫_ℂ
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ξ.property]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (star_mul_self_nonneg T)).inner_nonneg_left ξ.val

private lemma compressSubL2_star_mul_self_inner
    (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2))
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (u v : subL2 N) :
    ⟪u, compressSubL2 N (star T * T) v⟫_ℂ = ⟪T u.val, T v.val⟫_ℂ := by
  change ⟪u.val, (subL2 N).starProjection ((star T * T) v.val)⟫_ℂ = _
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr u.property, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma exists_sqrt_comm_of_nonneg {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A S : K →L[ℂ] K}
    (hA : 0 ≤ A) (hAS : A * S = S * A) :
    ∃ B : K →L[ℂ] K, star B = B ∧ B * B = A ∧ B * S = S * B := by
  let B := cfc (Real.sqrt : ℝ → ℝ) A
  have hB_pos : 0 ≤ B := cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hB_sa : star B = B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_pos).isSelfAdjoint
  have hB_sq : B * B = A := by
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := A)]
    rw [cfc_congr (fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hx)),
      cfc_id' ℝ A]
  have hB_comm : B * S = S * B := Commute.cfc_real hAS Real.sqrt
  exact ⟨B, hB_sa, hB_sq, hB_comm⟩

/-- Every operator $S \in B(L^2(N))$ commuting with $R_N$ extends uniquely to an element $b \in N$
with $\|b\| \le \|S\|$, $b|_{L^2(N)} = S$, and $0 \le S \implies 0 \le b$. -/
theorem exists_lift_of_comm_subL2Right {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (S : subL2 N →L[ℂ] subL2 N)
    (hS : ∀ a : N, S * subL2Right hNM a = subL2Right hNM a * S) :
    ∃ b : N, ‖b.val‖ ≤ ‖S‖ ∧
      (∀ ξ : subL2 N, b.val ξ.val = (S ξ).val) ∧
      (0 ≤ S → 0 ≤ b.val) := by
  have hcomm_left : ∀ A : subL2 N →L[ℂ] subL2 N,
      (∀ a : N, A * subL2Left a = subL2Left a * A) → A * S = S * A := fun A hA ↦
    commute_of_comm_subL2Left_subL2Right hNM hA hS
  have hbound : ∀ T ∈ N.commutant,
      ‖T (S (subL2Delta N)).val‖ ≤ ‖S‖ * ‖T (groupDelta (1 : G))‖ := by
    intro T hT
    let A := compressSubL2 N (star T * T)
    have hA_pos : 0 ≤ A := compressSubL2_star_mul_self_nonneg N T
    have hAS : A * S = S * A :=
      hcomm_left A (compressSubL2_comm_left (mul_mem (star_mem hT) hT))
    obtain ⟨B, hB_sa, hB_sq, hB_comm⟩ := exists_sqrt_comm_of_nonneg hA_pos hAS
    have hsq1 : ‖T (S (subL2Delta N)).val‖ ^ 2 = ‖S (B (subL2Delta N))‖ ^ 2 := by
      have h1 : ((‖T (S (subL2Delta N)).val‖ ^ 2 : ℝ) : ℂ) =
          ⟪T (S (subL2Delta N)).val, T (S (subL2Delta N)).val⟫_ℂ := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h2 : ((‖S (B (subL2Delta N))‖ ^ 2 : ℝ) : ℂ) =
          ⟪S (B (subL2Delta N)), S (B (subL2Delta N))⟫_ℂ := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h3 : ⟪T (S (subL2Delta N)).val, T (S (subL2Delta N)).val⟫_ℂ =
          ⟪S (B (subL2Delta N)), S (B (subL2Delta N))⟫_ℂ := by
        rw [← compressSubL2_star_mul_self_inner N T (S (subL2Delta N)) (S (subL2Delta N))]
        change ⟪S (subL2Delta N), A (S (subL2Delta N))⟫_ℂ = _
        rw [← hB_sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hB_sa]
        have hBS := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2Delta N)) hB_comm
        simp only [mul_apply_eq_comp] at hBS; rw [hBS]
      exact Complex.ofReal_injective (by rw [h1, h2, h3])
    have hsq2 : ‖T (groupDelta (1 : G))‖ ^ 2 = ‖B (subL2Delta N)‖ ^ 2 := by
      have h1 : ((‖T (groupDelta (1 : G))‖ ^ 2 : ℝ) : ℂ) =
          ⟪T (groupDelta (1 : G)), T (groupDelta (1 : G))⟫_ℂ := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h2 : ((‖B (subL2Delta N)‖ ^ 2 : ℝ) : ℂ) =
          ⟪B (subL2Delta N), B (subL2Delta N)⟫_ℂ := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h3 : ⟪T (groupDelta (1 : G)), T (groupDelta (1 : G))⟫_ℂ =
          ⟪B (subL2Delta N), B (subL2Delta N)⟫_ℂ := by
        change ⟪T (subL2Delta N).val, T (subL2Delta N).val⟫_ℂ = _
        rw [← compressSubL2_star_mul_self_inner N T (subL2Delta N) (subL2Delta N)]
        change ⟪subL2Delta N, A (subL2Delta N)⟫_ℂ = _
        rw [← hB_sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hB_sa]
      exact Complex.ofReal_injective (by rw [h1, h2, h3])
    have hnorm_eq : ‖T (S (subL2Delta N)).val‖ = ‖S (B (subL2Delta N))‖ := by
      nlinarith [norm_nonneg (T (S (subL2Delta N)).val), norm_nonneg (S (B (subL2Delta N)))]
    have hnorm_eq2 : ‖T (groupDelta (1 : G))‖ = ‖B (subL2Delta N)‖ := by
      nlinarith [norm_nonneg (T (groupDelta (1 : G))), norm_nonneg (B (subL2Delta N))]
    rw [hnorm_eq, hnorm_eq2]
    exact S.le_opNorm (B (subL2Delta N))
  let e_map : N.commutant →ₗ[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    { toFun := fun T ↦ T.val (groupDelta (1 : G))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let f_map : N.commutant →ₗ[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    { toFun := fun T ↦ T.val (S (subL2Delta N)).val
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hdense : DenseRange e_map := by
    have hM' : (groupVonNeumannAlgebra G).commutant ≤ N.commutant := commutant_le_commutant hNM
    have hcyc := isCyclicVector_commutant_groupDelta_one (G := G)
    rw [isCyclicVector_iff] at hcyc
    have hsub : ((groupVonNeumannAlgebra G).commutant.cyclicSubspace (groupDelta (1 : G)) :
        Set _) ⊆ closure (Set.range e_map) := by
      rw [coe_cyclicSubspace]
      exact closure_mono fun v ⟨T, hT, hv⟩ ↦ ⟨⟨T, hM' hT⟩, hv⟩
    rw [hcyc] at hsub
    exact fun x ↦ hsub (Set.mem_univ x)
  have hnorm_f : ∀ T : N.commutant, ‖f_map T‖ ≤ ‖S‖ * ‖e_map T‖ :=
    fun T ↦ hbound T.val T.property
  let b_op : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 := f_map.extendOfNorm e_map
  have hb_apply_T : ∀ T ∈ N.commutant, b_op (T (groupDelta (1 : G))) =
      T (S (subL2Delta N)).val := fun T hT ↦
    LinearMap.extendOfNorm_eq hdense ⟨‖S‖, hnorm_f⟩ ⟨T, hT⟩
  have hb_norm : ‖b_op‖ ≤ ‖S‖ :=
    LinearMap.opNorm_extendOfNorm_le hdense (norm_nonneg S) hnorm_f
  have hb_mem : b_op ∈ N := by
    rw [← commutant_commutant N, mem_commutant_iff]
    intro T hT
    ext1 v
    have hcl : IsClosed {w : lp (fun _ : G ↦ ℂ) 2 | (T * b_op) w = (b_op * T) w} :=
      isClosed_eq (T * b_op).continuous (b_op * T).continuous
    have hsub : Set.range e_map ⊆ {w | (T * b_op) w = (b_op * T) w} := by
      rintro _ ⟨⟨R, hR⟩, rfl⟩
      change T (b_op (R (groupDelta (1 : G)))) = b_op (T (R (groupDelta (1 : G))))
      rw [hb_apply_T R hR, ← mul_apply_eq_comp, ← hb_apply_T (T * R) (mul_mem hT hR),
        mul_apply_eq_comp]
    exact closure_minimal hsub hcl (hdense v)
  have hb_subL2 : ∀ ξ : subL2 N, b_op ξ.val = (S ξ).val := by
    have heq : subL2Left ⟨b_op, hb_mem⟩ = S := by
      apply subL2_ext_apply_delta; intro a
      apply Subtype.ext
      have h1 : (subL2Left a (subL2Delta N)).val =
          rightMulOp ⟨a.val, hNM a.property⟩ (groupDelta (1 : G)) := by
        change a.val (groupDelta (1 : G)) = rightMulOp ⟨a.val, hNM a.property⟩ (groupDelta (1 : G))
        have h := rightMulOp_apply_delta ⟨a.val, hNM a.property⟩ (1 : groupVonNeumannAlgebra G)
        simpa using h.symm
      have hRa : rightMulOp ⟨a.val, hNM a.property⟩ ∈ N.commutant :=
        commutant_le_commutant hNM (rightMulOp_mem_commutant ⟨a.val, hNM a.property⟩)
      change b_op (subL2Left a (subL2Delta N)).val = (S (subL2Left a (subL2Delta N))).val
      rw [h1, hb_apply_T _ hRa]
      have h2 : subL2Left a (subL2Delta N) = subL2Right hNM a (subL2Delta N) :=
        Subtype.ext h1
      rw [h2]
      have hSa := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2Delta N)) (hS a)
      simp only [mul_apply_eq_comp] at hSa
      change (subL2Right hNM a (S (subL2Delta N))).val = (S (subL2Right hNM a (subL2Delta N))).val
      rw [hSa]
    intro ξ; exact congrArg Subtype.val (DFunLike.congr_fun heq ξ)
  refine ⟨⟨b_op, hb_mem⟩, hb_norm, hb_subL2, fun hSpos ↦ ?_⟩
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hS_sa : star S = S := (ContinuousLinearMap.nonneg_iff_isPositive.mp hSpos).isSelfAdjoint
  have hb_sa : star b_op = b_op := by
    have hstar_sub : ∀ ξ : subL2 N, (star b_op) ξ.val = (S ξ).val := fun ξ ↦ by
      have hst : subL2Left ⟨star b_op, star_mem hb_mem⟩ = star (subL2Left ⟨b_op, hb_mem⟩) :=
        (subL2Left_star ⟨b_op, hb_mem⟩).symm
      have h1 : subL2Left ⟨b_op, hb_mem⟩ = S := by ext1 η; exact Subtype.ext (hb_subL2 η)
      rw [h1, hS_sa] at hst
      exact congrArg Subtype.val (DFunLike.congr_fun hst ξ)
    have hdiff : (star b_op - b_op) (groupDelta (1 : G)) = 0 := by
      rw [sub_apply]
      change (star b_op) (subL2Delta N).val - b_op (subL2Delta N).val = 0
      rw [hstar_sub (subL2Delta N), hb_subL2 (subL2Delta N), sub_self]
    exact sub_eq_zero.mp
      (eq_zero_of_apply_groupDelta_one' (hNM (sub_mem (star_mem hb_mem) hb_mem)) hdiff)
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb_sa, fun v ↦ ?_⟩
  have hcl : IsClosed {w : lp (fun _ : G ↦ ℂ) 2 | 0 ≤ ⟪b_op w, w⟫_ℂ} :=
    isClosed_le continuous_const (b_op.continuous.inner continuous_id)
  have hsub : Set.range e_map ⊆ {w | 0 ≤ ⟪b_op w, w⟫_ℂ} := by
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    change 0 ≤ ⟪b_op (T (groupDelta (1 : G))), T (groupDelta (1 : G))⟫_ℂ
    rw [hb_apply_T T hT]
    let A := compressSubL2 N (star T * T)
    have hA_pos : 0 ≤ A := compressSubL2_star_mul_self_nonneg N T
    have hAS : A * S = S * A :=
      hcomm_left A (compressSubL2_comm_left (mul_mem (star_mem hT) hT))
    obtain ⟨B, hB_sa, hB_sq, hB_comm⟩ := exists_sqrt_comm_of_nonneg hA_pos hAS
    have hinner : ⟪T (S (subL2Delta N)).val, T (groupDelta (1 : G))⟫_ℂ =
        ⟪S (B (subL2Delta N)), B (subL2Delta N)⟫_ℂ := by
      change ⟪T (S (subL2Delta N)).val, T (subL2Delta N).val⟫_ℂ = _
      rw [← compressSubL2_star_mul_self_inner N T (S (subL2Delta N)) (subL2Delta N)]
      change ⟪S (subL2Delta N), A (subL2Delta N)⟫_ℂ = _
      rw [← hB_sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hB_sa]
      have hBS := congrArg (fun X : subL2 N →L[ℂ] subL2 N ↦ X (subL2Delta N)) hB_comm
      simp only [mul_apply_eq_comp] at hBS; rw [hBS]
    rw [hinner]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hSpos).inner_nonneg_left _
  exact closure_minimal hsub hcl (hdense v)

/-! ### Normal Trace-Preserving Conditional Expectation $\mathbb{E}_N : L(G) \to N$ -/

private lemma subL2Proj_comm_rightMulOp {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) :
    (subL2 N).starProjection * rightMulOp ⟨a.val, hNM a.property⟩ =
      rightMulOp ⟨a.val, hNM a.property⟩ * (subL2 N).starProjection := by
  ext1 v; apply ext_inner_left ℂ; intro w
  let R := rightMulOp ⟨a.val, hNM a.property⟩
  have hsub1 : ∀ u ∈ subL2 N, R u ∈ subL2 N := fun _ hu ↦ rightMulOp_mem_subL2 hNM hu
  have hsub2 : ∀ u ∈ subL2 N, star R u ∈ subL2 N := fun _ hu ↦ by
    change star (rightMulOp ⟨a.val, hNM a.property⟩) _ ∈ subL2 N
    rw [rightMulOp_star]
    exact rightMulOp_mem_subL2 hNM (a := star a) hu
  have hinv1 : (subL2 N).starProjection (R ((subL2 N).starProjection v)) =
      R ((subL2 N).starProjection v) :=
    Submodule.starProjection_eq_self_iff.mpr (hsub1 _ (Submodule.starProjection_apply_mem _ v))
  have hinv2 : (subL2 N).starProjection (star R ((subL2 N).starProjection w)) =
      star R ((subL2 N).starProjection w) :=
    Submodule.starProjection_eq_self_iff.mpr (hsub2 _ (Submodule.starProjection_apply_mem _ w))
  change ⟪w, ((subL2 N).starProjection * R) v⟫_ℂ =
    ⟪w, (R * (subL2 N).starProjection) v⟫_ℂ
  calc ⟪w, ((subL2 N).starProjection * R) v⟫_ℂ
      = ⟪(subL2 N).starProjection w, R v⟫_ℂ := by
          rw [mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right]
    _ = ⟪star R ((subL2 N).starProjection w), v⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪(subL2 N).starProjection (star R ((subL2 N).starProjection w)), v⟫_ℂ := by rw [hinv2]
    _ = ⟪star R ((subL2 N).starProjection w), (subL2 N).starProjection v⟫_ℂ :=
          Submodule.inner_starProjection_left_eq_right _ _ _
    _ = ⟪(subL2 N).starProjection w, R ((subL2 N).starProjection v)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪w, (subL2 N).starProjection (R ((subL2 N).starProjection v))⟫_ℂ :=
          Submodule.inner_starProjection_left_eq_right _ _ _
    _ = ⟪w, (R * (subL2 N).starProjection) v⟫_ℂ := by rw [hinv1, mul_apply_eq_comp]

lemma compressSubL2_comm_right {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) (a : N) :
    compressSubL2 N x.val * subL2Right hNM a = subL2Right hNM a * compressSubL2 N x.val := by
  ext1 ξ; apply Subtype.ext
  have hRx_comm : x.val * rightMulOp ⟨a.val, hNM a.property⟩ =
      rightMulOp ⟨a.val, hNM a.property⟩ * x.val :=
    mem_commutant_iff.mp (rightMulOp_mem_commutant ⟨a.val, hNM a.property⟩) x.val x.property
  have hProj_comm := subL2Proj_comm_rightMulOp hNM a
  change (subL2 N).starProjection (x.val (rightMulOp ⟨a.val, hNM a.property⟩ ξ.val)) =
    rightMulOp ⟨a.val, hNM a.property⟩ ((subL2 N).starProjection (x.val ξ.val))
  have h1 := DFunLike.congr_fun hRx_comm ξ.val
  have h2 := DFunLike.congr_fun hProj_comm (x.val ξ.val)
  simp only [mul_apply_eq_comp] at h1 h2
  rw [h1, h2]

lemma compressSubL2_nonneg (N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2))
    {x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (hx : 0 ≤ x) :
    0 ≤ compressSubL2 N x := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hxp := ContinuousLinearMap.nonneg_iff_isPositive.mp hx
  refine ⟨fun ξ η ↦ ?_, fun ξ ↦ ?_⟩
  · change ⟪(subL2 N).starProjection (x ξ.val), η.val⟫_ℂ =
      ⟪ξ.val, (subL2 N).starProjection (x η.val)⟫_ℂ
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr η.property]
    conv_rhs =>
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr ξ.property]
    exact hxp.isSymmetric ξ.val η.val
  · change 0 ≤ ⟪(subL2 N).starProjection (x ξ.val), ξ.val⟫_ℂ
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ξ.property]
    exact hxp.inner_nonneg_left ξ.val

end GroupTomitaAndExpectation

end VonNeumannAlgebra

public section

open scoped InnerProductSpace ComplexOrder ENNReal
open TauCeti

namespace VonNeumannAlgebra

variable {G : Type*} [Group G]

/-- The unique normal trace-preserving conditional expectation $\mathbb{E}_N : L(G) \to N$ onto
any von Neumann subalgebra $N \le L(G)$, constructed via compression to $L^2(N)$ and lifting from
$R_N'$. -/
noncomputable def groupCondExp {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) :
    groupVonNeumannAlgebra G →ₚ[ℂ] N :=
  let liftVal (x : groupVonNeumannAlgebra G) : N :=
    (exists_lift_of_comm_subL2Right hNM (compressSubL2 N x.val)
      (compressSubL2_comm_right hNM x)).choose
  have hlift_spec (x : groupVonNeumannAlgebra G) :=
    (exists_lift_of_comm_subL2Right hNM (compressSubL2 N x.val)
      (compressSubL2_comm_right hNM x)).choose_spec
  have huniq : ∀ {b c : N}, b.val (groupDelta (1 : G)) = c.val (groupDelta (1 : G)) → b = c := by
    intro b c hbc
    apply Subtype.ext
    have hdiff : (b.val - c.val) (groupDelta (1 : G)) = 0 := by rw [sub_apply, hbc, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_apply_groupDelta_one' (hNM
        (sub_mem b.property c.property)) hdiff)
  have hdelta (x : groupVonNeumannAlgebra G) :
      (liftVal x).val (groupDelta (1 : G)) =
        (subL2 N).starProjection (x.val (groupDelta (1 : G))) :=
    (hlift_spec x).2.1 (subL2Delta N)
  PositiveLinearMap.mk₀
    { toFun := liftVal
      map_add' := fun x y ↦ huniq (by
        rw [hdelta (x + y),
          show (liftVal x + liftVal y).val = (liftVal x).val + (liftVal y).val from rfl,
          add_apply, hdelta x, hdelta y,
          show (x + y).val = x.val + y.val from rfl, add_apply, map_add])
      map_smul' := fun c x ↦ huniq (by
        rw [hdelta (c • x), RingHom.id_apply,
          show (c • liftVal x).val = c • (liftVal x).val from rfl, smul_apply, hdelta x,
          show (c • x).val = c • x.val from rfl, smul_apply, map_smul]) }
    (fun x hx ↦ (hlift_spec x).2.2 (compressSubL2_nonneg N hx))

/-- On all of $L^2(N)$, $\mathbb{E}_N(x) \xi = e_N(x \xi)$. -/
theorem groupCondExp_apply_subL2 {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G)
    {ξ : lp (fun _ : G ↦ ℂ) 2} (hξ : ξ ∈ subL2 N) :
    (groupCondExp hNM x).val ξ = subL2Proj N (x.val ξ) :=
  (exists_lift_of_comm_subL2Right hNM (compressSubL2 N x.val)
    (compressSubL2_comm_right hNM x)).choose_spec.2.1 ⟨ξ, hξ⟩

/-- On $\delta_1$, $\mathbb{E}_N(x) \delta_1 = e_N(x \delta_1)$. -/
theorem groupCondExp_apply_delta {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) :
    (groupCondExp hNM x).val (groupDelta (1 : G)) = subL2Proj N (x.val (groupDelta (1 : G))) :=
  groupCondExp_apply_subL2 hNM x (subL2Delta N).property

/-- Unitality of $\mathbb{E}_N$. -/
@[simp] theorem groupCondExp_one {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) :
    groupCondExp hNM 1 = 1 := by
  apply Subtype.ext
  have hdiff : ((groupCondExp hNM 1).val - (1 : N).val) (groupDelta (1 : G)) = 0 := by
    rw [sub_apply, groupCondExp_apply_delta]
    change (subL2 N).starProjection (groupDelta (1 : G)) - groupDelta (1 : G) = 0
    have hmem : groupDelta (1 : G) ∈ subL2 N := self_mem_cyclicSubspace N (groupDelta (1 : G))
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_apply_groupDelta_one' (hNM (sub_mem (groupCondExp hNM 1).property
        (one_mem N))) hdiff)

/-- Left $N$-bimodule property $\mathbb{E}_N(a x) = a \mathbb{E}_N(x)$. -/
theorem groupCondExp_mul_left {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) (x : groupVonNeumannAlgebra G) :
    groupCondExp hNM (inclusion hNM a * x) = a * groupCondExp hNM x := by
  apply Subtype.ext
  have hdiff : ((groupCondExp hNM (inclusion hNM a * x)).val -
      (a * groupCondExp hNM x).val) (groupDelta (1 : G)) = 0 := by
    rw [sub_apply, groupCondExp_apply_delta]
    change subL2Proj N ((a.val * x.val) (groupDelta (1 : G))) -
      (a.val * (groupCondExp hNM x).val) (groupDelta (1 : G)) = 0
    rw [mul_apply_eq_comp, mul_apply_eq_comp, groupCondExp_apply_delta]
    have hcomm_e := DFunLike.congr_fun
      (mem_commutant_iff.mp (subL2Proj_mem_commutant N) a.val a.property) (x.val (groupDelta
          (1 : G)))
    simp only [mul_apply_eq_comp] at hcomm_e
    rw [← hcomm_e, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_apply_groupDelta_one'
    (hNM (sub_mem (groupCondExp hNM _).property (mul_mem a.property
        (groupCondExp hNM x).property))) hdiff)

/-- Right $N$-bimodule property $\mathbb{E}_N(x a) = \mathbb{E}_N(x) a$. -/
theorem groupCondExp_mul_right {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) (a : N) :
    groupCondExp hNM (x * inclusion hNM a) = groupCondExp hNM x * a := by
  apply Subtype.ext
  have hdiff : ((groupCondExp hNM (x * inclusion hNM a)).val -
      (groupCondExp hNM x * a).val) (groupDelta (1 : G)) = 0 := by
    rw [sub_apply, groupCondExp_apply_delta]
    change subL2Proj N ((x.val * a.val) (groupDelta (1 : G))) -
      ((groupCondExp hNM x).val * a.val) (groupDelta (1 : G)) = 0
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    have ha_mem : a.val (groupDelta (1 : G)) ∈ subL2 N :=
      apply_mem_cyclicSubspace a.property (groupDelta (1 : G))
    rw [groupCondExp_apply_subL2 hNM x ha_mem, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_apply_groupDelta_one'
    (hNM (sub_mem (groupCondExp hNM _).property (mul_mem
        (groupCondExp hNM x).property a.property))) hdiff)

/-- $\mathbb{E}_N$ restricts to the identity on $N$. -/
@[simp] theorem groupCondExp_self {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (a : N) :
    groupCondExp hNM (inclusion hNM a) = a := by
  have h := groupCondExp_mul_left hNM a 1
  simpa using h

/-- Operator identity $e_N x e_N = \mathbb{E}_N(x) e_N$. -/
theorem subL2Proj_mul_subL2Proj {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) :
    subL2Proj N * x.val * subL2Proj N = (groupCondExp hNM x).val * subL2Proj N := by
  ext1 ξ
  simp only [mul_apply_eq_comp]
  exact (groupCondExp_apply_subL2 hNM x
    (Submodule.starProjection_apply_mem (subL2 N) ξ)).symm

/-- Trace-preservation of $\mathbb{E}_N$: $\tau_G(\mathbb{E}_N(x)) = \tau_G(x)$. -/
theorem groupTrace_groupCondExp {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) :
    groupTrace G ⟨(groupCondExp hNM x).val, hNM (groupCondExp hNM x).property⟩ =
        groupTrace G x := by
  rw [groupTrace_apply, groupTrace_apply]
  change ⟪groupDelta (1 : G), (groupCondExp hNM x).val (groupDelta (1 : G))⟫_ℂ =
    ⟪groupDelta (1 : G), x.val (groupDelta (1 : G))⟫_ℂ
  have hmem : groupDelta (1 : G) ∈ subL2 N := self_mem_cyclicSubspace N (groupDelta (1 : G))
  rw [groupCondExp_apply_delta, subL2Proj, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hmem]

/-- $\mathbb{E}_N$ is contractive in operator norm. -/
theorem norm_groupCondExp_le {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) :
    ‖(groupCondExp hNM x).val‖ ≤ ‖x.val‖ := by
  have hspec := (exists_lift_of_comm_subL2Right hNM (compressSubL2 N x.val)
    (compressSubL2_comm_right hNM x)).choose_spec
  refine hspec.1.trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x.val) fun ξ ↦ ?_
  change ‖(subL2 N).starProjection (x.val ξ.val)‖ ≤ ‖x.val‖ * ‖ξ.val‖
  exact ((subL2 N).norm_starProjection_apply_le _).trans (x.val.le_opNorm ξ.val)

/-- $\mathbb{E}_N$ is contractive in $L^2$-norm. -/
theorem norm_groupCondExp_apply_delta_le {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) :
    ‖(groupCondExp hNM x).val (groupDelta (1 : G))‖ ≤ ‖x.val (groupDelta (1 : G))‖ := by
  rw [groupCondExp_apply_delta, subL2Proj]
  exact (subL2 N).norm_starProjection_apply_le _

/-- Every von Neumann subalgebra of an injective subalgebra of $L(G)$ is injective. -/
theorem isInjective_of_le_groupVonNeumannAlgebra
    {N P : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNP : N ≤ P) (hPM : P ≤ groupVonNeumannAlgebra G) (hPinj : P.IsInjective) :
    N.IsInjective := by
  obtain ⟨EP, hEP_pos, hEP_one, hEP_l, hEP_r⟩ := exists_expectation_of_isInjective hPinj
  let hNM : N ≤ groupVonNeumannAlgebra G := hNP.trans hPM
  let EN : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] N :=
    { toFun := fun T ↦ groupCondExp hNM (inclusion hPM (EP T))
      map_add' := fun T S ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c T ↦ by simp only [RingHom.id_apply, map_smul] }
  refine isInjective_of_expectation EN ?_ ?_ ?_ ?_
  · intro T hT
    exact map_nonneg (groupCondExp hNM) (hEP_pos T hT)
  · change groupCondExp hNM (inclusion hPM (EP 1)) = 1
    rw [hEP_one, map_one, groupCondExp_one]
  · intro b T
    change groupCondExp hNM (inclusion hPM (EP (b.val * T))) =
      b * groupCondExp hNM (inclusion hPM (EP T))
    have hb : EP (b.val * T) = inclusion hNP b * EP T := hEP_l ⟨b.val, hNP b.property⟩ T
    rw [hb, map_mul]
    exact groupCondExp_mul_left hNM b (inclusion hPM (EP T))
  · intro T b
    change groupCondExp hNM (inclusion hPM (EP (T * b.val))) =
      groupCondExp hNM (inclusion hPM (EP T)) * b
    have hb : EP (T * b.val) = EP T * inclusion hNP b := hEP_r T ⟨b.val, hNP b.property⟩
    rw [hb, map_mul]
    exact groupCondExp_mul_right hNM (inclusion hPM (EP T)) b

end VonNeumannAlgebra

end
