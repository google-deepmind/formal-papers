module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# $L^2$-Betti Numbers, Murray–von Neumann Dimension, and Linnell's Zero-Divisor Reduction

Foundations under standard Lean axioms for free Hilbert $L(G)$-modules $\ell^2(G)^{\oplus d}$,
Murray–von Neumann dimension $\dim_{L(G)}(U)$, $L^2$ rank-nullity via equivariant polar
decomposition, finite free $L^2$-chain complexes, reduced $L^2$-homology, Atiyah's
$L^2$-Euler–Poincaré formula, explicit $L^2$-Betti numbers for finite groups, infinite finitely
generated groups, $\mathbb{Z}$, and free groups $F_n$, the Atiyah integrality and Kaplansky
zero-divisor conjectures, and Linnell's reduction of complex Kaplansky to kernel integrality.

## Main declarations

* `VonNeumannAlgebra.groupHilbertBasis`, `VonNeumannAlgebra.FreeHilbertLG`,
  `VonNeumannAlgebra.l2StdGen`, `VonNeumannAlgebra.diagLeftRegularCLM`,
  `VonNeumannAlgebra.l2HilbertBasis`, `VonNeumannAlgebra.IsHilbertLGSubmodule`,
  `VonNeumannAlgebra.murrayVonNeumannDim`.
* `VonNeumannAlgebra.mem_groupVonNeumannAlgebra_iff_commute_rightRegularCLM`,
  `VonNeumannAlgebra.starProjection_mem_groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.groupTrace_starProjection_re`,
  `VonNeumannAlgebra.murrayVonNeumannDim_eq_zero_iff`,
  `VonNeumannAlgebra.murrayVonNeumannDim_eq_rank_iff`,
  `VonNeumannAlgebra.murrayVonNeumannDim_ker_add_range`.
* `VonNeumannAlgebra.FreeL2ChainComplex`, `VonNeumannAlgebra.atiyah_l2_euler_poincare`,
  `VonNeumannAlgebra.zerothL2Betti_eq_inv_card_of_finite`,
  `VonNeumannAlgebra.zerothL2Betti_eq_zero_of_infinite`,
  `VonNeumannAlgebra.intCellularL2Complex`, `VonNeumannAlgebra.freeGroupCellularL2Complex`.
* `Group.groupRingRightMulCLM`, `Group.groupRingMatrixRightMulCLM`, `Group.AtiyahConjecture`,
  `Group.KaplanskyZeroDivisorConjecture`,
  `Group.noZeroDivisors_and_isMulTorsionFree_of_int_ker_dim`,
  `Group.AtiyahConjecture.kaplanskyZeroDivisorConjecture_complex`,
  `Group.not_noZeroDivisors_monoidAlgebra_zmod_two`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal

universe u v

namespace VonNeumannAlgebra

/-! ### Section 1: Hilbert Basis of $\ell^2(G)$, Commutation $R(G)' = L(G)$, and Free Modules -/

section GroupHilbertBasisAndBridge

/-- Orthonormality of the canonical standard basis $(\delta_g)_{g \in G}$ of $\ell^2(G)$. -/
theorem orthonormal_groupDelta (G : Type u) :
    Orthonormal ℂ (groupDelta : G → lp (fun _ : G ↦ ℂ) 2) := by
  classical
  rw [orthonormal_iff_ite]; intro g h
  rw [inner_groupDelta_left, groupDelta_eq_single, lp.single_apply]
  by_cases hgh : g = h
  · subst hgh; simp
  · simp [hgh]

/-- The canonical orthonormal Hilbert basis $(\delta_g)_{g \in G}$ of $\ell^2(G, \mathbb{C})$. -/
noncomputable def groupHilbertBasis (G : Type u) : HilbertBasis G ℂ (lp (fun _ : G ↦ ℂ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_groupDelta G) <| by
    rw [Submodule.eq_bot_iff]; intro ξ hξ; ext g
    have hg := (Submodule.mem_orthogonal (Submodule.span ℂ (Set.range groupDelta)) ξ).mp hξ
      (groupDelta g) (Submodule.subset_span ⟨g, rfl⟩)
    rw [FunLike.coe_zero, Pi.zero_apply]; simpa only [inner_groupDelta_left] using hg

@[simp] theorem groupHilbertBasis_apply (G : Type u) (g : G) :
    groupHilbertBasis G g = groupDelta g := by
  rw [groupHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **Murray–von Neumann commutation theorem for $L(G)$**: a bounded operator on $\ell^2(G)$
belongs to $L(G)$ if and only if it commutes with every right regular unitary $\rho_g$. -/
theorem mem_groupVonNeumannAlgebra_iff_commute_rightRegularCLM {G : Type u} [Group G]
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} :
    T ∈ groupVonNeumannAlgebra G ↔ ∀ g : G, Commute T (rightRegularCLM G g) := by
  refine ⟨fun hT g ↦ show T * rightRegularCLM G g = rightRegularCLM G g * T from
    mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g) T hT,
    fun hT ↦ ?_⟩
  rw [← commutant_commutant (groupVonNeumannAlgebra G), mem_commutant_iff]; intro S hS
  have hSl (g : G) : leftRegularCLM G g * S = S * leftRegularCLM G g :=
    mem_commutant_iff.mp hS (leftRegularCLM G g) (leftRegularCLM_mem_groupVonNeumannAlgebra g)
  apply (groupHilbertBasis G).ext_inner_apply (groupHilbertBasis G); intro w x
  simp only [groupHilbertBasis_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hTx (y z : G) : ⟪groupDelta y, T (groupDelta z)⟫_ℂ = (T (groupDelta 1)) (y * z⁻¹) := by
    have hc := DFunLike.congr_fun (hT z⁻¹).eq (groupDelta (1 : G))
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hc
    rw [show groupDelta z = rightRegularCLM G z⁻¹ (groupDelta (1 : G)) by
      rw [rightRegularCLM_groupDelta, one_mul, inv_inv], hc, inner_groupDelta_left,
      rightRegularCLM_apply]
  have hSy (y z : G) : ⟪groupDelta z, S (groupDelta y)⟫_ℂ = (S (groupDelta 1)) (y⁻¹ * z) := by
    have hc := DFunLike.congr_fun (hSl y).symm (groupDelta (1 : G))
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hc
    rw [show groupDelta y = leftRegularCLM G y (groupDelta (1 : G)) by
      rw [leftRegularCLM_groupDelta, mul_one], hc, inner_groupDelta_left, leftRegularCLM_apply]
  have h1 : HasSum (fun y : G ↦ (T (groupDelta 1)) (y * x⁻¹) * (S (groupDelta 1)) (y⁻¹ * w))
      ⟪groupDelta w, S (T (groupDelta x))⟫_ℂ :=
    (((groupHilbertBasis G).hasSum_inner_smul_apply S (T (groupDelta x))).map
      (innerSL ℂ (groupDelta w)) (innerSL ℂ (groupDelta w)).continuous).congr_fun fun y ↦ by
        simp only [Function.comp_apply, groupHilbertBasis_apply, innerSL_apply_apply,
          inner_smul_right, hTx, hSy, RingHom.id_apply]
  have h2 : HasSum (fun z : G ↦ (S (groupDelta 1)) (x⁻¹ * z) * (T (groupDelta 1)) (w * z⁻¹))
      ⟪groupDelta w, T (S (groupDelta x))⟫_ℂ :=
    (((groupHilbertBasis G).hasSum_inner_smul_apply T (S (groupDelta x))).map
      (innerSL ℂ (groupDelta w)) (innerSL ℂ (groupDelta w)).continuous).congr_fun fun z ↦ by
        simp only [Function.comp_apply, groupHilbertBasis_apply, innerSL_apply_apply,
          inner_smul_right, hTx, hSy, RingHom.id_apply]
  let e : G ≃ G := ⟨fun y ↦ x * y⁻¹ * w, fun z ↦ w * z⁻¹ * x, fun _ ↦ by group, fun _ ↦ by group⟩
  refine h1.unique ((e.hasSum_iff.mpr h2).congr_fun fun y ↦ ?_)
  rw [Function.comp_apply, show x⁻¹ * e y = y⁻¹ * w by dsimp [e]; group,
    show w * (e y)⁻¹ = y * x⁻¹ by dsimp [e]; group, mul_comm]

/-- For any closed right-regular-invariant subspace $U \subseteq \ell^2(G)$, its orthogonal
projection `U.starProjection` belongs to the group von Neumann algebra $L(G)$. -/
theorem starProjection_mem_groupVonNeumannAlgebra {G : Type u} [Group G]
    (U : Submodule ℂ (lp (fun _ : G ↦ ℂ) 2)) (hclosed : IsClosed (U : Set (lp (fun _ : G ↦ ℂ) 2)))
    (hinv : ∀ (g : G) ⦃u : lp (fun _ : G ↦ ℂ) 2⦄, u ∈ U → rightRegularCLM G g u ∈ U) :
    have : CompleteSpace U := hclosed.completeSpace_coe
    U.starProjection ∈ groupVonNeumannAlgebra G := by
  let _ : CompleteSpace U := hclosed.completeSpace_coe
  rw [mem_groupVonNeumannAlgebra_iff_commute_rightRegularCLM]; intro g
  change U.starProjection * rightRegularCLM G g = rightRegularCLM G g * U.starProjection
  ext1 ξ; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (hinv g (Submodule.starProjection_apply_mem U ξ)) ?_
  rw [Submodule.mem_orthogonal]; intro w hw
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    star_rightRegularCLM]
  exact (Submodule.mem_orthogonal U _).mp
    (Submodule.sub_starProjection_mem_orthogonal ξ) _ (hinv g⁻¹ hw)

private lemma re_inner_starProjection_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : Submodule ℂ E) [U.HasOrthogonalProjection] (v : E) :
    (⟪v, U.starProjection v⟫_ℂ).re = ‖U.starProjection v‖ ^ 2 := by
  have hv := Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v)
  have hinner : ⟪v, U.starProjection v⟫_ℂ = (‖U.starProjection v‖ : ℂ) ^ 2 := by
    calc ⟪v, U.starProjection v⟫_ℂ
        = ⟪v, U.starProjection (U.starProjection v)⟫_ℂ := by rw [hv]
      _ = ⟪U.starProjection v, U.starProjection v⟫_ℂ :=
          (Submodule.inner_starProjection_left_eq_right U v (U.starProjection v)).symm
      _ = (‖U.starProjection v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [hinner]; norm_cast

/-- The canonical group trace $\tau_G$ evaluated on an orthogonal projection $P_U \in L(G)$ has
real part $\lVert P_U(\delta_1) \rVert^2$. -/
theorem groupTrace_starProjection_re {G : Type u} [Group G]
    (U : Submodule ℂ (lp (fun _ : G ↦ ℂ) 2)) [U.HasOrthogonalProjection]
    (hmem : U.starProjection ∈ groupVonNeumannAlgebra G) :
    (groupTrace G ⟨U.starProjection, hmem⟩).re = ‖U.starProjection (groupDelta (1 : G))‖ ^ 2 := by
  rw [groupTrace_apply]; exact re_inner_starProjection_self U (groupDelta (1 : G))

end GroupHilbertBasisAndBridge

/-! ### Free Hilbert $L(G)$-Modules and Murray–von Neumann Dimension -/

section FreeHilbertModules

/-- The **free Hilbert $L(G)$-module** $\ell^2(G, \mathbb{C})^{\oplus d}$ of finite rank
$d \in \mathbb{N}$, equipped with the $\ell^2$-product Hilbert norm. -/
abbrev FreeHilbertLG (G : Type u) (d : ℕ) : Type u :=
  PiLp 2 (fun _ : Fin d ↦ lp (fun _ : G ↦ ℂ) 2)

private lemma norm_sq_freeHilbertLG {G : Type u} {d : ℕ} (v : FreeHilbertLG G d) :
    ‖v‖ ^ 2 = ∑ i : Fin d, ‖v i‖ ^ 2 := by
  rw [← show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; norm_cast,
    PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (⟪v i, v i⟫_ℂ).re = ‖v i‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma norm_groupDelta {G : Type u} (g : G) : ‖groupDelta g‖ = 1 := by
  have h : (⟪groupDelta g, groupDelta g⟫_ℂ).re = ‖groupDelta g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h1 : ⟪groupDelta g, groupDelta g⟫_ℂ = 1 := by
    classical rw [inner_groupDelta_left, groupDelta_eq_single, lp.single_apply_self]
  rw [h1, Complex.one_re] at h; nlinarith [norm_nonneg (groupDelta g)]

/-- The $i$-th standard module generator $e_i = (0, \dots, \delta_1, \dots, 0)$ of
`FreeHilbertLG G d`. -/
noncomputable def l2StdGen (G : Type u) [One G] (d : ℕ) (i : Fin d) : FreeHilbertLG G d :=
  PiLp.single 2 i (groupDelta (1 : G))

theorem l2StdGen_def (G : Type u) [One G] (d : ℕ) (i : Fin d) :
    l2StdGen G d i = PiLp.single 2 i (groupDelta (1 : G)) := rfl

@[simp] theorem l2StdGen_apply_self (G : Type u) [One G] (d : ℕ) (i : Fin d) :
    l2StdGen G d i i = groupDelta (1 : G) := by simp [l2StdGen]

@[simp] theorem l2StdGen_apply_ne (G : Type u) [One G] (d : ℕ) {i j : Fin d} (h : j ≠ i) :
    l2StdGen G d i j = 0 := by simp [l2StdGen, h]

@[simp] theorem norm_l2StdGen (G : Type u) [One G] (d : ℕ) (i : Fin d) :
    ‖l2StdGen G d i‖ = 1 := by rw [l2StdGen, PiLp.norm_single, norm_groupDelta]

/-- Diagonal left regular action of $g \in G$ on `FreeHilbertLG G d` as a linear isometric
equivalence. -/
noncomputable def diagLeftRegularEquiv (G : Type u) [Group G] (d : ℕ) (g : G) :
    FreeHilbertLG G d ≃ₗᵢ[ℂ] FreeHilbertLG G d where
  toFun v := WithLp.toLp 2 (fun i : Fin d ↦ lpReindexEquiv (Equiv.mulLeft g⁻¹) (v i))
  invFun v := WithLp.toLp 2 (fun i : Fin d ↦ lpReindexEquiv (Equiv.mulLeft g) (v i))
  map_add' _ _ := by ext i x; rfl
  map_smul' _ _ := by ext i x; rfl
  left_inv v := by ext i x; simp
  right_inv v := by ext i x; simp
  norm_map' v := by
    let w : FreeHilbertLG G d :=
      WithLp.toLp 2 (fun i : Fin d ↦ lpReindexEquiv (Equiv.mulLeft g⁻¹) (v i))
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp ?_
    rw [norm_sq_freeHilbertLG, norm_sq_freeHilbertLG]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖lpReindexEquiv (Equiv.mulLeft g⁻¹) (v i)‖ ^ 2 = ‖v i‖ ^ 2
      rw [LinearIsometryEquiv.norm_map]

@[simp, grind =] theorem diagLeftRegularEquiv_apply {G : Type u} [Group G] {d : ℕ} (g : G)
    (v : FreeHilbertLG G d) (i : Fin d) :
    diagLeftRegularEquiv G d g v i = leftRegularCLM G g (v i) := rfl

@[simp] theorem diagLeftRegularEquiv_symm {G : Type u} [Group G] (d : ℕ) (g : G) :
    (diagLeftRegularEquiv G d g).symm = diagLeftRegularEquiv G d g⁻¹ := by
  ext v i x; change v i (g * x) = v i (g⁻¹⁻¹ * x); rw [inv_inv]

/-- Diagonal left regular unitary representation $\lambda_g^{\oplus d}$ on `FreeHilbertLG G d`. -/
noncomputable def diagLeftRegularCLM (G : Type u) [Group G] (d : ℕ) (g : G) :
    FreeHilbertLG G d →L[ℂ] FreeHilbertLG G d :=
  (diagLeftRegularEquiv G d g).toLinearIsometry.toContinuousLinearMap

theorem diagLeftRegularCLM_def (G : Type u) [Group G] (d : ℕ) (g : G) :
    diagLeftRegularCLM G d g =
      (diagLeftRegularEquiv G d g).toLinearIsometry.toContinuousLinearMap := rfl

@[simp, grind =] theorem diagLeftRegularCLM_apply {G : Type u} [Group G] {d : ℕ} (g : G)
    (v : FreeHilbertLG G d) (i : Fin d) :
    diagLeftRegularCLM G d g v i = leftRegularCLM G g (v i) := rfl

@[simp] theorem diagLeftRegularCLM_one (G : Type u) [Group G] (d : ℕ) :
    diagLeftRegularCLM G d 1 = ContinuousLinearMap.id ℂ (FreeHilbertLG G d) := by
  ext1 v; ext i x; simp

theorem diagLeftRegularCLM_mul {G : Type u} [Group G] {d : ℕ} (g h : G) :
    diagLeftRegularCLM G d (g * h) =
      (diagLeftRegularCLM G d g).comp (diagLeftRegularCLM G d h) := by
  ext1 v; ext i x; simp [mul_assoc]

@[simp] theorem adjoint_diagLeftRegularCLM {G : Type u} [Group G] {d : ℕ} (g : G) :
    ContinuousLinearMap.adjoint (diagLeftRegularCLM G d g) = diagLeftRegularCLM G d g⁻¹ := by
  ext1 v; apply ext_inner_right ℂ; intro w; rw [ContinuousLinearMap.adjoint_inner_left]
  have h := (diagLeftRegularEquiv G d g).inner_map_map (diagLeftRegularEquiv G d g⁻¹ v) w
  rwa [show diagLeftRegularEquiv G d g (diagLeftRegularEquiv G d g⁻¹ v) = v by ext i x; simp] at h

@[simp] theorem star_diagLeftRegularCLM {G : Type u} [Group G] {d : ℕ} (g : G) :
    star (diagLeftRegularCLM G d g) = diagLeftRegularCLM G d g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_diagLeftRegularCLM]

theorem diagLeftRegularCLM_l2StdGen {G : Type u} [Group G] {d : ℕ} (g : G) (i : Fin d) :
    diagLeftRegularCLM G d g (l2StdGen G d i) = PiLp.single 2 i (groupDelta g) := by
  ext j; by_cases hji : j = i <;> simp [hji]

/-- The canonical $(G \times \mathrm{Fin}\,d)$-indexed family $g \cdot e_i$ in `FreeHilbertLG`. -/
noncomputable def l2OrthonormalFamily (G : Type u) [Group G] (d : ℕ) (p : G × Fin d) :
    FreeHilbertLG G d :=
  diagLeftRegularCLM G d p.1 (l2StdGen G d p.2)

theorem l2OrthonormalFamily_def (G : Type u) [Group G] (d : ℕ) (p : G × Fin d) :
    l2OrthonormalFamily G d p = diagLeftRegularCLM G d p.1 (l2StdGen G d p.2) := rfl

@[simp] theorem l2OrthonormalFamily_apply {G : Type u} [Group G] {d : ℕ}
    (p : G × Fin d) (j : Fin d) :
    l2OrthonormalFamily G d p j = if j = p.2 then groupDelta p.1 else 0 := by
  rw [l2OrthonormalFamily, diagLeftRegularCLM_l2StdGen]; by_cases hj : j = p.2 <;> simp [hj]

/-- Orthonormality of $(g \cdot e_i)_{(g, i) \in G \times \mathrm{Fin}\,d}$. -/
theorem orthonormal_l2OrthonormalFamily (G : Type u) [Group G] (d : ℕ) :
    Orthonormal ℂ (l2OrthonormalFamily G d) := by
  classical
  rw [orthonormal_iff_ite]; rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩; rw [PiLp.inner_apply]
  by_cases hi : i₁ = i₂
  · subst hi; rw [Finset.sum_eq_single i₁]
    · simp only [l2OrthonormalFamily_apply, ↓reduceIte, Prod.mk.injEq, and_true]
      exact orthonormal_iff_ite.mp (orthonormal_groupDelta G) g₁ g₂
    · intro j _ hj; simp [l2OrthonormalFamily_apply, hj]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  · rw [ite_eq_right_iff.mpr fun h : (g₁, i₁) = (g₂, i₂) ↦ absurd (congrArg Prod.snd h) hi]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = i₁
    · subst hj; simp [l2OrthonormalFamily_apply, hi]
    · simp [l2OrthonormalFamily_apply, hj]

/-- The canonical orthonormal Hilbert basis $(g \cdot e_i)_{(g, i) \in G \times \mathrm{Fin}\,d}$
of `FreeHilbertLG G d`. -/
noncomputable def l2HilbertBasis (G : Type u) [Group G] (d : ℕ) :
    HilbertBasis (G × Fin d) ℂ (FreeHilbertLG G d) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_l2OrthonormalFamily G d) <| by
    rw [Submodule.eq_bot_iff]; intro v hv; apply PiLp.ext; intro i; ext g
    have hp := (Submodule.mem_orthogonal (Submodule.span ℂ (Set.range (l2OrthonormalFamily G d)))
      v).mp hv (l2OrthonormalFamily G d (g, i)) (Submodule.subset_span ⟨(g, i), rfl⟩)
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hp
    · simp only [PiLp.zero_apply, FunLike.coe_zero, Pi.zero_apply]
      simpa [l2OrthonormalFamily_apply] using hp
    · intro j _ hj; simp [l2OrthonormalFamily_apply, hj]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

@[simp] theorem l2HilbertBasis_apply (G : Type u) [Group G] (d : ℕ) (p : G × Fin d) :
    l2HilbertBasis G d p = l2OrthonormalFamily G d p := by
  rw [l2HilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- A closed $\mathbb{C}$-linear subspace $U \subseteq \ell^2(G)^{\oplus d}$ is a **Hilbert
$L(G)$-submodule** if it is invariant under the diagonal left regular $G$-action. -/
def IsHilbertLGSubmodule (G : Type u) [Group G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) : Prop :=
  IsClosed (U : Set (FreeHilbertLG G d)) ∧
    ∀ (g : G) ⦃u : FreeHilbertLG G d⦄, u ∈ U → diagLeftRegularCLM G d g u ∈ U

theorem isHilbertLGSubmodule_def (G : Type u) [Group G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) :
    IsHilbertLGSubmodule G d U = (IsClosed (U : Set (FreeHilbertLG G d)) ∧
      ∀ (g : G) ⦃u : FreeHilbertLG G d⦄, u ∈ U → diagLeftRegularCLM G d g u ∈ U) := rfl

theorem isHilbertLGSubmodule_iff {G : Type u} [Group G] {d : ℕ}
    {U : Submodule ℂ (FreeHilbertLG G d)} :
    IsHilbertLGSubmodule G d U ↔ IsClosed (U : Set (FreeHilbertLG G d)) ∧
      ∀ (g : G) ⦃u : FreeHilbertLG G d⦄, u ∈ U → diagLeftRegularCLM G d g u ∈ U := Iff.rfl

theorem isHilbertLGSubmodule_bot (G : Type u) [Group G] (d : ℕ) : IsHilbertLGSubmodule G d ⊥ :=
  ⟨Submodule.isClosed_of_finiteDimensional ⊥, fun g _ hu ↦ by
    rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero]⟩

theorem isHilbertLGSubmodule_top (G : Type u) [Group G] (d : ℕ) : IsHilbertLGSubmodule G d ⊤ :=
  ⟨isClosed_univ, fun _ _ _ ↦ trivial⟩

/-- Orthogonal complements preserve `IsHilbertLGSubmodule`. -/
theorem IsHilbertLGSubmodule.orthogonal {G : Type u} [Group G] {d : ℕ}
    {U : Submodule ℂ (FreeHilbertLG G d)} (hU : IsHilbertLGSubmodule G d U) :
    IsHilbertLGSubmodule G d Uᗮ := by
  refine ⟨Submodule.isClosed_orthogonal U, fun g v hv ↦ ?_⟩
  rw [Submodule.mem_orthogonal]; intro u hu
  have hadj : ⟪u, diagLeftRegularCLM G d g v⟫_ℂ = ⟪diagLeftRegularCLM G d g⁻¹ u, v⟫_ℂ := by
    rw [← adjoint_diagLeftRegularCLM, ContinuousLinearMap.adjoint_inner_left]
  rw [hadj]; exact (Submodule.mem_orthogonal U v).mp hv _ (hU.2 g⁻¹ hu)

/-- Intersections preserve `IsHilbertLGSubmodule`. -/
theorem IsHilbertLGSubmodule.inf {G : Type u} [Group G] {d : ℕ}
    {U W : Submodule ℂ (FreeHilbertLG G d)} (hU : IsHilbertLGSubmodule G d U)
    (hW : IsHilbertLGSubmodule G d W) : IsHilbertLGSubmodule G d (U ⊓ W) :=
  ⟨hU.1.inter hW.1, fun g _ ⟨hu, hw⟩ ↦ ⟨hU.2 g hu, hW.2 g hw⟩⟩

/-- Pairwise orthogonal sums preserve `IsHilbertLGSubmodule`. -/
theorem IsHilbertLGSubmodule.sup_of_isOrtho {G : Type u} [Group G] {d : ℕ}
    {U W : Submodule ℂ (FreeHilbertLG G d)} (hU : IsHilbertLGSubmodule G d U)
    (hW : IsHilbertLGSubmodule G d W) (hUW : U ⟂ W) : IsHilbertLGSubmodule G d (U ⊔ W) := by
  refine ⟨Submodule.isClosed_sup_of_isOrtho hU.1 hW.1 hUW, fun g x hx ↦ ?_⟩
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
  rw [map_add]; exact Submodule.add_mem_sup (hU.2 g hu) (hW.2 g hw)

/-- The orthogonal projection onto a Hilbert $L(G)$-submodule commutes with the diagonal left
regular $G$-action. -/
theorem IsHilbertLGSubmodule.starProjection_diagLeftRegularCLM {G : Type u} [Group G] {d : ℕ}
    {U : Submodule ℂ (FreeHilbertLG G d)} (hU : IsHilbertLGSubmodule G d U)
    [U.HasOrthogonalProjection] (g : G) (v : FreeHilbertLG G d) :
    U.starProjection (diagLeftRegularCLM G d g v) =
      diagLeftRegularCLM G d g (U.starProjection v) :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (hU.2 g (Submodule.starProjection_apply_mem U v))
    (by rw [← map_sub]; exact hU.orthogonal.2 g (Submodule.sub_starProjection_mem_orthogonal v))

/-- The **Murray–von Neumann dimension** $\dim_{L(G)}(U) \in [0, d]$ of a subspace
$U \subseteq \ell^2(G)^{\oplus d}$, defined totally via the orthogonal projection onto its
topological closure $\overline{U}$. -/
noncomputable def murrayVonNeumannDim (G : Type u) [One G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) : ℝ :=
  ∑ i : Fin d, ‖U.topologicalClosure.starProjection (l2StdGen G d i)‖ ^ 2

theorem murrayVonNeumannDim_def (G : Type u) [One G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) :
    murrayVonNeumannDim G d U =
      ∑ i : Fin d, ‖U.topologicalClosure.starProjection (l2StdGen G d i)‖ ^ 2 := rfl

/-- Formula for `murrayVonNeumannDim` on any closed subspace using its own `starProjection`. -/
theorem murrayVonNeumannDim_eq_sum_norm_sq {G : Type u} [One G] {d : ℕ}
    (U : Submodule ℂ (FreeHilbertLG G d)) (hU : IsClosed (U : Set (FreeHilbertLG G d)))
    [U.HasOrthogonalProjection] :
    murrayVonNeumannDim G d U = ∑ i : Fin d, ‖U.starProjection (l2StdGen G d i)‖ ^ 2 := by
  rw [murrayVonNeumannDim]
  have hcl : U.topologicalClosure = U := hU.submodule_topologicalClosure_eq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : U.topologicalClosure.starProjection (l2StdGen G d i) =
      U.starProjection (l2StdGen G d i) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_ <;> rw [hcl]
    · exact Submodule.starProjection_apply_mem U _
    · exact Submodule.sub_starProjection_mem_orthogonal _
  rw [heq]

@[simp] theorem murrayVonNeumannDim_topologicalClosure (G : Type u) [One G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) :
    murrayVonNeumannDim G d U.topologicalClosure = murrayVonNeumannDim G d U :=
  murrayVonNeumannDim_eq_sum_norm_sq U.topologicalClosure U.isClosed_topologicalClosure

/-- Inner-product trace formula
$\dim_{L(G)}(U) = \sum_{i = 0}^{d - 1} \mathrm{Re}\,\langle e_i, P_U(e_i) \rangle$ on closed
subspaces. -/
theorem murrayVonNeumannDim_eq_sum_re_inner {G : Type u} [One G] {d : ℕ}
    (U : Submodule ℂ (FreeHilbertLG G d)) (hU : IsClosed (U : Set (FreeHilbertLG G d)))
    [U.HasOrthogonalProjection] :
    murrayVonNeumannDim G d U =
      ∑ i : Fin d, (⟪l2StdGen G d i, U.starProjection (l2StdGen G d i)⟫_ℂ).re := by
  rw [murrayVonNeumannDim_eq_sum_norm_sq U hU]
  exact Finset.sum_congr rfl fun i _ ↦ (re_inner_starProjection_self U (l2StdGen G d i)).symm

@[simp] theorem murrayVonNeumannDim_zero_rank (G : Type u) [One G]
    (U : Submodule ℂ (FreeHilbertLG G 0)) : murrayVonNeumannDim G 0 U = 0 := by
  simp [murrayVonNeumannDim]

@[simp] theorem murrayVonNeumannDim_bot (G : Type u) [One G] (d : ℕ) :
    murrayVonNeumannDim G d ⊥ = 0 := by
  rw [murrayVonNeumannDim_eq_sum_norm_sq ⊥ (Submodule.isClosed_of_finiteDimensional ⊥)]; simp

@[simp] theorem murrayVonNeumannDim_top (G : Type u) [One G] (d : ℕ) :
    murrayVonNeumannDim G d ⊤ = d := by
  rw [murrayVonNeumannDim_eq_sum_norm_sq ⊤ isClosed_univ]; simp [Submodule.starProjection_top]

/-- Nonnegativity $0 \le \dim_{L(G)}(U)$. -/
theorem murrayVonNeumannDim_nonneg (G : Type u) [One G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) : 0 ≤ murrayVonNeumannDim G d U :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Upper bound $\dim_{L(G)}(U) \le d$. -/
theorem murrayVonNeumannDim_le_rank (G : Type u) [One G] (d : ℕ)
    (U : Submodule ℂ (FreeHilbertLG G d)) : murrayVonNeumannDim G d U ≤ d := by
  rw [murrayVonNeumannDim]
  calc ∑ i : Fin d, ‖U.topologicalClosure.starProjection (l2StdGen G d i)‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hle : ‖U.topologicalClosure.starProjection (l2StdGen G d i)‖ ≤ 1 := by
          simpa only [norm_l2StdGen] using
            U.topologicalClosure.norm_starProjection_apply_le (l2StdGen G d i)
        nlinarith [norm_nonneg (U.topologicalClosure.starProjection (l2StdGen G d i))]
    _ = d := by simp

/-- Monotonicity: $U \le W \implies \dim_{L(G)}(U) \le \dim_{L(G)}(W)$. -/
theorem murrayVonNeumannDim_mono {G : Type u} [One G] {d : ℕ}
    {U W : Submodule ℂ (FreeHilbertLG G d)} (hUW : U ≤ W) :
    murrayVonNeumannDim G d U ≤ murrayVonNeumannDim G d W := by
  rw [murrayVonNeumannDim, murrayVonNeumannDim]
  have hcl := Submodule.topologicalClosure_mono hUW
  refine Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  rw [← DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hcl)
    (l2StdGen G d i)]
  exact U.topologicalClosure.norm_starProjection_apply_le _

/-- Orthogonal complement formula $\dim_{L(G)}(U^\perp) = d - \dim_{L(G)}(U)$ for closed
subspaces $U \subseteq \ell^2(G)^{\oplus d}$. -/
theorem murrayVonNeumannDim_orthogonal {G : Type u} [One G] {d : ℕ}
    {U : Submodule ℂ (FreeHilbertLG G d)} (hU : IsClosed (U : Set (FreeHilbertLG G d))) :
    murrayVonNeumannDim G d Uᗮ = (d : ℝ) - murrayVonNeumannDim G d U := by
  let _ : CompleteSpace U := hU.completeSpace_coe
  let _ : CompleteSpace Uᗮ := (Submodule.isClosed_orthogonal U).completeSpace_coe
  rw [murrayVonNeumannDim_eq_sum_norm_sq U hU,
    murrayVonNeumannDim_eq_sum_norm_sq Uᗮ (Submodule.isClosed_orthogonal U)]
  have hsum : (∑ i : Fin d, ‖U.starProjection (l2StdGen G d i)‖ ^ 2) +
      (∑ i : Fin d, ‖Uᗮ.starProjection (l2StdGen G d i)‖ ^ 2) = d := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin d,
          (‖U.starProjection (l2StdGen G d i)‖ ^ 2 + ‖Uᗮ.starProjection (l2StdGen G d i)‖ ^ 2)
        = ∑ i : Fin d, ‖l2StdGen G d i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦
            (U.norm_sq_eq_add_norm_sq_starProjection (l2StdGen G d i)).symm
      _ = d := by simp
  linarith

/-- Orthogonal direct sum additivity: $\dim_{L(G)}(U \sqcup W) = \dim_{L(G)}(U) + \dim_{L(G)}(W)$
for pairwise orthogonal closed subspaces $U \perp W$. -/
theorem murrayVonNeumannDim_sup_of_isOrtho {G : Type u} [One G] {d : ℕ}
    {U W : Submodule ℂ (FreeHilbertLG G d)} (hU : IsClosed (U : Set (FreeHilbertLG G d)))
    (hW : IsClosed (W : Set (FreeHilbertLG G d))) (hUW : U ⟂ W) :
    murrayVonNeumannDim G d (U ⊔ W) = murrayVonNeumannDim G d U + murrayVonNeumannDim G d W := by
  let _ : CompleteSpace U := hU.completeSpace_coe
  let _ : CompleteSpace W := hW.completeSpace_coe
  have hUW_cl : IsClosed (((U ⊔ W : Submodule ℂ (FreeHilbertLG G d)) :
      Set (FreeHilbertLG G d))) := Submodule.isClosed_sup_of_isOrtho hU hW hUW
  let _ : CompleteSpace ↥(U ⊔ W) := hUW_cl.completeSpace_coe
  rw [murrayVonNeumannDim_eq_sum_norm_sq (U ⊔ W) hUW_cl, murrayVonNeumannDim_eq_sum_norm_sq U hU,
    murrayVonNeumannDim_eq_sum_norm_sq W hW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.starProjection_sup_of_isOrtho hUW, add_apply]
  have horth : ⟪U.starProjection (l2StdGen G d i), W.starProjection (l2StdGen G d i)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hUW (Submodule.starProjection_apply_mem U _)
      (W.starProjection (l2StdGen G d i)) (Submodule.starProjection_apply_mem W _))
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- **Faithfulness at $0$**: for a Hilbert $L(G)$-submodule $U \subseteq \ell^2(G)^{\oplus d}$,
$\dim_{L(G)}(U) = 0 \iff U = \bot$. -/
theorem murrayVonNeumannDim_eq_zero_iff {G : Type u} [Group G] {d : ℕ}
    {U : Submodule ℂ (FreeHilbertLG G d)} (hU : IsHilbertLGSubmodule G d U) :
    murrayVonNeumannDim G d U = 0 ↔ U = ⊥ := by
  refine ⟨fun hdim ↦ ?_, fun h ↦ by subst h; exact murrayVonNeumannDim_bot G d⟩
  let _ : CompleteSpace U := hU.1.completeSpace_coe
  rw [murrayVonNeumannDim_eq_sum_norm_sq U hU.1,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hdim
  have he0 (i : Fin d) : U.starProjection (l2StdGen G d i) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hdim i (Finset.mem_univ i)))
  have hb0 : ∀ p : G × Fin d, U.starProjection (l2OrthonormalFamily G d p) = 0 := fun ⟨g, i⟩ ↦ by
    rw [l2OrthonormalFamily, hU.starProjection_diagLeftRegularCLM, he0, map_zero]
  rw [Submodule.eq_bot_iff]; intro u hu
  have hinner (p : G × Fin d) : ⟪l2OrthonormalFamily G d p, u⟫_ℂ = 0 := by
    rw [← Submodule.starProjection_eq_self_iff.mpr hu,
      ← Submodule.inner_starProjection_left_eq_right, hb0, inner_zero_left]
  have hnorm : ‖u‖ ^ 2 = 0 := by
    rw [← (l2HilbertBasis G d).tsum_norm_inner_sq u]; simp only [l2HilbertBasis_apply]
    convert tsum_zero with p; simp [hinner p]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- **Faithfulness at $d$**: for a Hilbert $L(G)$-submodule $U \subseteq \ell^2(G)^{\oplus d}$,
$\dim_{L(G)}(U) = d \iff U = \top$. -/
theorem murrayVonNeumannDim_eq_rank_iff {G : Type u} [Group G] {d : ℕ}
    {U : Submodule ℂ (FreeHilbertLG G d)} (hU : IsHilbertLGSubmodule G d U) :
    murrayVonNeumannDim G d U = d ↔ U = ⊤ := by
  refine ⟨fun hdim ↦ ?_, fun h ↦ by subst h; exact murrayVonNeumannDim_top G d⟩
  have horth_bot : Uᗮ = ⊥ := (murrayVonNeumannDim_eq_zero_iff hU.orthogonal).mp
    (by rw [murrayVonNeumannDim_orthogonal hU.1, hdim, sub_self])
  let _ : CompleteSpace U := hU.1.completeSpace_coe
  rw [Submodule.eq_top_iff']; intro v
  have hmem := Submodule.sub_starProjection_mem_orthogonal (K := U) v
  rw [horth_bot, Submodule.mem_bot, sub_eq_zero] at hmem
  rw [hmem]; exact Submodule.starProjection_apply_mem U v

end FreeHilbertModules

/-! ### Section 2: $L^2$ Rank-Nullity, Chain Complexes, and Atiyah's Formula -/

section RankNullityAndChainComplexes

/-- A bounded $\mathbb{C}$-linear operator $T : \ell^2(G)^{\oplus d_1} \to \ell^2(G)^{\oplus d_2}$
is **$G$-equivariant** if it intertwines the diagonal left regular representations. -/
def IsLGEquivariantCLM {G : Type u} [Group G] {d₁ d₂ : ℕ}
    (T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂) : Prop :=
  ∀ g : G, T.comp (diagLeftRegularCLM G d₁ g) = (diagLeftRegularCLM G d₂ g).comp T

theorem isLGEquivariantCLM_def {G : Type u} [Group G] {d₁ d₂ : ℕ}
    (T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂) :
    IsLGEquivariantCLM T =
      ∀ g : G, T.comp (diagLeftRegularCLM G d₁ g) = (diagLeftRegularCLM G d₂ g).comp T := rfl

theorem isLGEquivariantCLM_iff {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} :
    IsLGEquivariantCLM T ↔
      ∀ g : G, T.comp (diagLeftRegularCLM G d₁ g) = (diagLeftRegularCLM G d₂ g).comp T := Iff.rfl

theorem IsLGEquivariantCLM.apply {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T)
    (g : G) (v : FreeHilbertLG G d₁) :
    T (diagLeftRegularCLM G d₁ g v) = diagLeftRegularCLM G d₂ g (T v) :=
  DFunLike.congr_fun (hT g) v

/-- Hilbert-space adjoints preserve $G$-equivariance. -/
theorem IsLGEquivariantCLM.adjoint {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T) :
    IsLGEquivariantCLM (ContinuousLinearMap.adjoint T) := fun g ↦ by
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_diagLeftRegularCLM, inv_inv] using
    (congrArg ContinuousLinearMap.adjoint (hT g⁻¹)).symm

/-- Polar partial-isometry factors preserve $G$-equivariance. -/
theorem IsLGEquivariantCLM.polarFactor {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T) :
    IsLGEquivariantCLM T.polarFactor := by
  intro g
  let e₁ := diagLeftRegularEquiv G d₁ g; let e₂ := diagLeftRegularEquiv G d₂ g
  have hconj_T : (e₂ : FreeHilbertLG G d₂ →L[ℂ] FreeHilbertLG G d₂).comp
      (T.comp (e₁.symm : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₁)) = T := by
    ext1 v; simp only [ContinuousLinearMap.comp_apply, e₁, e₂, diagLeftRegularEquiv_symm]
    change diagLeftRegularCLM G d₂ g (T (diagLeftRegularCLM G d₁ g⁻¹ v)) = T v
    rw [hT.apply g⁻¹, ← ContinuousLinearMap.comp_apply, ← diagLeftRegularCLM_mul,
      mul_inv_cancel, diagLeftRegularCLM_one, ContinuousLinearMap.id_apply]
  have hp := ContinuousLinearMap.polarFactor_conj e₂ e₁ T
  rw [hconj_T] at hp; ext1 v
  have hv := DFunLike.congr_fun hp (e₁ v)
  simp only [ContinuousLinearMap.comp_apply] at hv ⊢
  rwa [show (e₁.symm : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₁) (e₁ v) = v from
    e₁.symm_apply_apply v] at hv

/-- The kernel of a $G$-equivariant bounded operator is a Hilbert $L(G)$-submodule. -/
theorem IsLGEquivariantCLM.isHilbertLGSubmodule_ker {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T) :
    IsHilbertLGSubmodule G d₁ (LinearMap.ker T.toLinearMap) :=
  ⟨T.isClosed_ker, fun g u hu ↦ by
    rw [LinearMap.mem_ker] at hu ⊢; change T (diagLeftRegularCLM G d₁ g u) = 0
    rw [hT.apply, show T u = 0 from hu, map_zero]⟩

/-- The closed range of a $G$-equivariant bounded operator is a Hilbert $L(G)$-submodule. -/
theorem IsLGEquivariantCLM.isHilbertLGSubmodule_topologicalClosure_range
    {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T) :
    IsHilbertLGSubmodule G d₂ (LinearMap.range T.toLinearMap).topologicalClosure :=
  ⟨(LinearMap.range T.toLinearMap).isClosed_topologicalClosure, fun g _ hy ↦
    (show Set.MapsTo (diagLeftRegularCLM G d₂ g)
        (LinearMap.range T.toLinearMap : Set (FreeHilbertLG G d₂))
        (LinearMap.range T.toLinearMap : Set (FreeHilbertLG G d₂)) by
      rintro _ ⟨x, rfl⟩; exact ⟨diagLeftRegularCLM G d₁ g x, hT.apply g x⟩).closure
        (diagLeftRegularCLM G d₂ g).continuous hy⟩

private lemma toReal_sum_enorm_sq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (f : ι → E) : (∑ i : ι, ‖f i‖ₑ ^ 2).toReal = ∑ i : ι, ‖f i‖ ^ 2 := by
  rw [ENNReal.toReal_sum (fun _ _ ↦ by simp [← ofReal_norm])]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [← ofReal_norm, ENNReal.toReal_pow]

/-- Polar-decomposition dimension identity: for any $G$-equivariant bounded operator $T$, the
initial space $(\ker T)^\perp$ and closed range $\overline{\mathrm{im}\,T}$ have equal
Murray–von Neumann dimension. -/
theorem murrayVonNeumannDim_ker_orthogonal_eq_range {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T) :
    murrayVonNeumannDim G d₁ (LinearMap.ker T.toLinearMap)ᗮ =
      murrayVonNeumannDim G d₂ (LinearMap.range T.toLinearMap).topologicalClosure := by
  let V := T.polarFactor; have hV : IsLGEquivariantCLM V := hT.polarFactor
  have hker_cl := (hT.isHilbertLGSubmodule_ker.orthogonal).1
  let _ : CompleteSpace ↥(LinearMap.ker T.toLinearMap)ᗮ := hker_cl.completeSpace_coe
  have hran_cl := (LinearMap.range T.toLinearMap).isClosed_topologicalClosure
  rw [murrayVonNeumannDim_eq_sum_norm_sq _ hker_cl, murrayVonNeumannDim_eq_sum_norm_sq _ hran_cl]
  have hinit (i : Fin d₁) :
      ‖(LinearMap.ker T.toLinearMap)ᗮ.starProjection (l2StdGen G d₁ i)‖ ^ 2 =
        ‖V (l2StdGen G d₁ i)‖ ^ 2 := by
    rw [← re_inner_starProjection_self]
    have hp := DFunLike.congr_fun T.adjoint_polarFactor_comp_polarFactor (l2StdGen G d₁ i)
    change (ContinuousLinearMap.adjoint V) (V (l2StdGen G d₁ i)) =
      (LinearMap.ker T.toLinearMap)ᗮ.starProjection (l2StdGen G d₁ i) at hp
    rw [← hp, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have hfin (j : Fin d₂) :
      ‖(LinearMap.range T.toLinearMap).topologicalClosure.starProjection (l2StdGen G d₂ j)‖ ^ 2 =
        ‖(ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j)‖ ^ 2 := by
    rw [← re_inner_starProjection_self]
    have hp := DFunLike.congr_fun T.polarFactor_comp_adjoint_polarFactor (l2StdGen G d₂ j)
    change V ((ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j)) =
      (LinearMap.range T.toLinearMap).topologicalClosure.starProjection (l2StdGen G d₂ j) at hp
    rw [← hp, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; norm_cast
  simp_rw [hinit, hfin]; let b₁ := l2HilbertBasis G d₁; let b₂ := l2HilbertBasis G d₂
  have hcoeff (i : Fin d₁) (g : G) (j : Fin d₂) :
      ‖⟪b₂ (g, j), V (l2StdGen G d₁ i)⟫_ℂ‖ₑ ^ 2 =
        ‖⟪b₁ (g⁻¹, i), (ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j)⟫_ℂ‖ₑ ^ 2 := by
    have hinner : ⟪b₂ (g, j), V (l2StdGen G d₁ i)⟫_ℂ =
        ⟪(ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j), b₁ (g⁻¹, i)⟫_ℂ := by
      calc ⟪b₂ (g, j), V (l2StdGen G d₁ i)⟫_ℂ
          = ⟪diagLeftRegularCLM G d₂ g (l2StdGen G d₂ j), V (l2StdGen G d₁ i)⟫_ℂ := by
            simp [b₂, l2OrthonormalFamily]
        _ = ⟪l2StdGen G d₂ j, diagLeftRegularCLM G d₂ g⁻¹ (V (l2StdGen G d₁ i))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_diagLeftRegularCLM]
        _ = ⟪l2StdGen G d₂ j, V (diagLeftRegularCLM G d₁ g⁻¹ (l2StdGen G d₁ i))⟫_ℂ := by
            rw [hV.apply]
        _ = ⟪(ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j), b₁ (g⁻¹, i)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]; simp [b₁, l2OrthonormalFamily]
    simp [← ofReal_norm, show ‖⟪b₂ (g, j), V (l2StdGen G d₁ i)⟫_ℂ‖ =
      ‖⟪b₁ (g⁻¹, i), (ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j)⟫_ℂ‖ by
        rw [hinner, norm_inner_symm]]
  have hen : (∑ i : Fin d₁, ‖V (l2StdGen G d₁ i)‖ₑ ^ 2) =
      ∑ j : Fin d₂, ‖(ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j)‖ₑ ^ 2 := by
    let F₁ : Fin d₁ × (G × Fin d₂) → ℝ≥0∞ := fun p ↦ ‖⟪b₂ p.2, V (l2StdGen G d₁ p.1)⟫_ℂ‖ₑ ^ 2
    let F₂ : Fin d₂ × (G × Fin d₁) → ℝ≥0∞ :=
      fun q ↦ ‖⟪b₁ q.2, (ContinuousLinearMap.adjoint V) (l2StdGen G d₂ q.1)⟫_ℂ‖ₑ ^ 2
    simp_rw [← b₂.tsum_eNorm_inner_sq, ← b₁.tsum_eNorm_inner_sq]
    rw [← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _)]
    change (∑' (i : Fin d₁) (x : G × Fin d₂), F₁ (i, x)) =
      ∑' (j : Fin d₂) (y : G × Fin d₁), F₂ (j, y)
    rw [← tsum_prod' (f := F₁), ← tsum_prod' (f := F₂)]
    let σ : (Fin d₁ × (G × Fin d₂)) ≃ (Fin d₂ × (G × Fin d₁)) :=
      ⟨fun ⟨i, g, j⟩ ↦ ⟨j, g⁻¹, i⟩, fun ⟨j, g, i⟩ ↦ ⟨i, g⁻¹, j⟩,
        fun ⟨_, _, _⟩ ↦ by simp, fun ⟨_, _, _⟩ ↦ by simp⟩
    rw [← σ.tsum_eq]; exact tsum_congr fun ⟨i, g, j⟩ ↦ hcoeff i g j
  rw [← toReal_sum_enorm_sq (fun i ↦ V (l2StdGen G d₁ i)), hen,
    toReal_sum_enorm_sq (fun j ↦ (ContinuousLinearMap.adjoint V) (l2StdGen G d₂ j))]

/-- **$L^2$ Rank-Nullity Theorem**: for every bounded $G$-equivariant linear operator
$T : \ell^2(G)^{\oplus d_1} \to \ell^2(G)^{\oplus d_2}$,
$\dim_{L(G)}(\ker T) + \dim_{L(G)}(\overline{\mathrm{im}\,T}) = d_1$. -/
theorem murrayVonNeumannDim_ker_add_range {G : Type u} [Group G] {d₁ d₂ : ℕ}
    {T : FreeHilbertLG G d₁ →L[ℂ] FreeHilbertLG G d₂} (hT : IsLGEquivariantCLM T) :
    murrayVonNeumannDim G d₁ (LinearMap.ker T.toLinearMap) +
      murrayVonNeumannDim G d₂ (LinearMap.range T.toLinearMap).topologicalClosure = d₁ := by
  rw [← murrayVonNeumannDim_ker_orthogonal_eq_range hT,
    murrayVonNeumannDim_orthogonal T.isClosed_ker]; ring

/-- A **finite free $L^2$-chain complex** $C_\bullet$ of length $N \in \mathbb{N}$ over a group
$G$, assigning ranks $c_p \in \mathbb{N}$ (with $c_p = 0$ for $p > N$) and bounded
$G$-equivariant differentials $\partial_{p+1} : \ell^2(G)^{\oplus c_{p+1}} \to
\ell^2(G)^{\oplus c_p}$ satisfying $\partial_{p+1} \circ \partial_{p+2} = 0$. -/
structure FreeL2ChainComplex (G : Type u) [Group G] (N : ℕ) where
  /-- Rank $c_p \in \mathbb{N}$ of the $p$-th chain module $\ell^2(G)^{\oplus c_p}$. -/
  rank : ℕ → ℕ
  /-- Vanishing of chain ranks strictly above degree $N$. -/
  rank_gt : ∀ p, N < p → rank p = 0
  /-- Bounded $G$-equivariant differential from degree $p + 1$ to degree $p$. -/
  diff : ∀ p, FreeHilbertLG G (rank (p + 1)) →L[ℂ] FreeHilbertLG G (rank p)
  /-- $G$-equivariance of every differential. -/
  equivariant_diff : ∀ p, IsLGEquivariantCLM (diff p)
  /-- Chain complex relation $\partial_{p+1} \circ \partial_{p+2} = 0$. -/
  diff_comp_diff : ∀ p, (diff p).comp (diff (p + 1)) = 0

/-- The closed cycle submodule $Z_p^{(2)}(C_\bullet) \subseteq \ell^2(G)^{\oplus c_p}$. -/
noncomputable def FreeL2ChainComplex.cycles {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) : ∀ p : ℕ, Submodule ℂ (FreeHilbertLG G (C.rank p))
  | 0 => ⊤
  | k + 1 => LinearMap.ker (C.diff k).toLinearMap

/-- The closed boundary submodule $\overline{B_p^{(2)}}(C_\bullet)$. -/
noncomputable def FreeL2ChainComplex.closedBoundaries {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) : Submodule ℂ (FreeHilbertLG G (C.rank p)) :=
  (LinearMap.range (C.diff p).toLinearMap).topologicalClosure

/-- The **reduced $L^2$-homology**
$\mathcal{H}_p^{(2)}(C_\bullet) = Z_p^{(2)}(C_\bullet) \cap \overline{B_p^{(2)}}(C_\bullet)^\perp$
in degree $p$. -/
noncomputable def FreeL2ChainComplex.reducedL2Homology {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) : Submodule ℂ (FreeHilbertLG G (C.rank p)) :=
  C.cycles p ⊓ (C.closedBoundaries p)ᗮ

/-- The **$p$-th $L^2$-Betti number** $b_p^{(2)}(C_\bullet) \ge 0$. -/
noncomputable def FreeL2ChainComplex.l2BettiNumber {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) : ℝ :=
  murrayVonNeumannDim G (C.rank p) (C.reducedL2Homology p)

theorem FreeL2ChainComplex.isHilbertLGSubmodule_cycles {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) : ∀ p : ℕ, IsHilbertLGSubmodule G (C.rank p) (C.cycles p)
  | 0 => isHilbertLGSubmodule_top G (C.rank 0)
  | k + 1 => (C.equivariant_diff k).isHilbertLGSubmodule_ker

theorem FreeL2ChainComplex.isHilbertLGSubmodule_closedBoundaries {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) :
    IsHilbertLGSubmodule G (C.rank p) (C.closedBoundaries p) :=
  (C.equivariant_diff p).isHilbertLGSubmodule_topologicalClosure_range

/-- Reduced $L^2$-homology in every degree is a Hilbert $L(G)$-submodule. -/
theorem FreeL2ChainComplex.isHilbertLGSubmodule_reducedL2Homology {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) :
    IsHilbertLGSubmodule G (C.rank p) (C.reducedL2Homology p) :=
  (C.isHilbertLGSubmodule_cycles p).inf (C.isHilbertLGSubmodule_closedBoundaries p).orthogonal

theorem FreeL2ChainComplex.closedBoundaries_le_cycles {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) : ∀ p : ℕ, C.closedBoundaries p ≤ C.cycles p
  | 0 => le_top
  | k + 1 => Submodule.topologicalClosure_minimal _
      (by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun (C.diff_comp_diff k) x)
      (C.diff k).isClosed_ker

theorem FreeL2ChainComplex.l2BettiNumber_nonneg {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) : 0 ≤ C.l2BettiNumber p :=
  murrayVonNeumannDim_nonneg G (C.rank p) _

/-- Orthogonal Hodge decomposition of cycles:
$b_p^{(2)}(C_\bullet) = \dim_{L(G)}(Z_p^{(2)}) - \dim_{L(G)}(\overline{B_p^{(2)}})$. -/
theorem FreeL2ChainComplex.l2BettiNumber_eq_sub {G : Type u} [Group G] {N : ℕ}
    (C : FreeL2ChainComplex G N) (p : ℕ) :
    C.l2BettiNumber p = murrayVonNeumannDim G (C.rank p) (C.cycles p) -
      murrayVonNeumannDim G (C.rank p) (C.closedBoundaries p) := by
  have hle := C.closedBoundaries_le_cycles p
  have hB := (C.isHilbertLGSubmodule_closedBoundaries p).1
  have hH := (C.isHilbertLGSubmodule_reducedL2Homology p).1
  let _ : CompleteSpace ↥(C.closedBoundaries p) := hB.completeSpace_coe
  have hsup : C.reducedL2Homology p ⊔ C.closedBoundaries p = C.cycles p := by
    refine le_antisymm (sup_le inf_le_left hle) fun z hz ↦ ?_
    have hproj : (C.closedBoundaries p).starProjection z ∈ C.closedBoundaries p :=
      Submodule.starProjection_apply_mem _ z
    rw [← sub_add_cancel z ((C.closedBoundaries p).starProjection z)]
    exact Submodule.add_mem_sup
      ⟨(C.cycles p).sub_mem hz (hle hproj), Submodule.sub_starProjection_mem_orthogonal z⟩ hproj
  have hdim := murrayVonNeumannDim_sup_of_isOrtho hH hB (inf_le_right : C.reducedL2Homology p ⟂ _)
  rw [hsup] at hdim; rw [FreeL2ChainComplex.l2BettiNumber]; linarith [hdim]

/-- **Atiyah's $L^2$-Euler–Poincaré Formula**: for every finite free $L^2$-chain complex
$C_\bullet$ of length $N \in \mathbb{N}$ over $G$,
$\sum_{p = 0}^N (-1)^p b_p^{(2)}(C_\bullet) = \sum_{p = 0}^N (-1)^p c_p$. -/
theorem atiyah_l2_euler_poincare {G : Type u} [Group G] {N : ℕ} (C : FreeL2ChainComplex G N) :
    ∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p * C.l2BettiNumber p =
      ∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p * (C.rank p : ℝ) := by
  have hpartial (M : ℕ) :
      ∑ p ∈ Finset.range (M + 1), (-1 : ℝ) ^ p * C.l2BettiNumber p =
        (∑ p ∈ Finset.range (M + 1), (-1 : ℝ) ^ p * (C.rank p : ℝ)) -
          (-1 : ℝ) ^ M * murrayVonNeumannDim G (C.rank M) (C.closedBoundaries M) := by
    induction M with
    | zero => simp [C.l2BettiNumber_eq_sub 0, FreeL2ChainComplex.cycles]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1),
        C.l2BettiNumber_eq_sub (k + 1)]
      have hrn : murrayVonNeumannDim G (C.rank (k + 1)) (C.cycles (k + 1)) +
          murrayVonNeumannDim G (C.rank k) (C.closedBoundaries k) = C.rank (k + 1) :=
        murrayVonNeumannDim_ker_add_range (C.equivariant_diff k)
      rw [← hrn, show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ]; ring]; ring
  rw [hpartial N]
  have hsub : Subsingleton (FreeHilbertLG G (C.rank (N + 1))) := by
    rw [C.rank_gt (N + 1) (Nat.lt_succ_self N)]; infer_instance
  have hdiff0 : C.diff N = 0 := by ext1 v; rw [Subsingleton.elim v 0, map_zero, zero_apply]
  have hran : LinearMap.range (0 : FreeHilbertLG G (C.rank (N + 1)) →L[ℂ]
      FreeHilbertLG G (C.rank N)).toLinearMap = ⊥ := LinearMap.range_zero
  have hBN : C.closedBoundaries N = ⊥ := by
    rw [FreeL2ChainComplex.closedBoundaries, hdiff0, hran,
      (Submodule.isClosed_of_finiteDimensional ⊥).submodule_topologicalClosure_eq]
  rw [hBN, murrayVonNeumannDim_bot]; ring

/-! ### Explicit $L^2$-Betti Numbers: Finite Groups, Infinite Groups, $\mathbb{Z}$, and $F_n$ -/

/-- The 1-skeleton Cayley $L^2$-differential $\partial_1 : \ell^2(G)^{\oplus m} \to
\ell^2(G)^{\oplus 1}$ sending $e_i \mapsto \delta_1 - \delta_{s_i}$. -/
noncomputable def cayleyOneSkeletonDiff (G : Type u) [Group G] {m : ℕ} (s : Fin m → G) :
    FreeHilbertLG G m →L[ℂ] FreeHilbertLG G 1 :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin 1 ↦ lp (fun _ : G ↦ ℂ) 2)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ∑ i : Fin m, (1 - rightRegularCLM G (s i)⁻¹).comp
          ((ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℂ
              (fun _ : Fin m ↦ lp (fun _ : G ↦ ℂ) 2)).toContinuousLinearMap))

@[simp] theorem cayleyOneSkeletonDiff_apply {G : Type u} [Group G] {m : ℕ} (s : Fin m → G)
    (v : FreeHilbertLG G m) (j : Fin 1) :
    cayleyOneSkeletonDiff G s v j = ∑ i : Fin m, (v i - rightRegularCLM G (s i)⁻¹ (v i)) := by
  simp [cayleyOneSkeletonDiff]

theorem cayleyOneSkeletonDiff_l2StdGen {G : Type u} [Group G] {m : ℕ} (s : Fin m → G)
    (i : Fin m) (j : Fin 1) :
    cayleyOneSkeletonDiff G s (l2StdGen G m i) j = groupDelta 1 - groupDelta (s i) := by
  rw [cayleyOneSkeletonDiff_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

theorem isLGEquivariantCLM_cayleyOneSkeletonDiff (G : Type u) [Group G] {m : ℕ} (s : Fin m → G) :
    IsLGEquivariantCLM (cayleyOneSkeletonDiff G s) := by
  intro g; ext1 v; apply PiLp.ext; intro j
  simp only [ContinuousLinearMap.comp_apply, cayleyOneSkeletonDiff_apply,
    diagLeftRegularCLM_apply, map_sum, map_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := DFunLike.congr_fun (commute_leftRegularCLM_rightRegularCLM g (s i)⁻¹).eq (v i)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hc; rw [hc]

/-- The $1$-skeleton Cayley $L^2$-chain complex associated to $s : \mathrm{Fin}\,m \to G$. -/
noncomputable def cayleyOneSkeletonComplex (G : Type u) [Group G] {m : ℕ} (s : Fin m → G) :
    FreeL2ChainComplex G 1 where
  rank | 0 => 1 | 1 => m | _ + 2 => 0
  rank_gt p hp := by obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩; rfl
  diff | 0 => cayleyOneSkeletonDiff G s | _ + 1 => 0
  equivariant_diff
    | 0 => isLGEquivariantCLM_cayleyOneSkeletonDiff G s
    | _ + 1 => fun _ ↦ by ext1 v; simp
  diff_comp_diff
    | 0 => ContinuousLinearMap.comp_zero _
    | _ + 1 => ContinuousLinearMap.zero_comp _

/-- The **zeroth $L^2$-Betti number** $b_0^{(2)}(G; s)$ on the $1$-skeleton Cayley complex. -/
noncomputable def zerothL2Betti (G : Type u) [Group G] {m : ℕ} (s : Fin m → G) : ℝ :=
  (cayleyOneSkeletonComplex G s).l2BettiNumber 0

theorem zerothL2Betti_def (G : Type u) [Group G] {m : ℕ} (s : Fin m → G) :
    zerothL2Betti G s = (cayleyOneSkeletonComplex G s).l2BettiNumber 0 := rfl

private lemma orthogonal_topologicalClosure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Submodule ℂ E) : S.topologicalClosureᗮ = Sᗮ := by
  ext v; simp only [Submodule.mem_orthogonal]
  refine ⟨fun h u hu ↦ h u (Submodule.le_topologicalClosure S hu), fun h u hu ↦ ?_⟩
  exact inner_eq_zero_symm.mp (closure_minimal (fun w hw ↦ inner_eq_zero_symm.mp (h w hw))
    (isClosed_eq (innerSL ℂ v).continuous continuous_const) hu)

private lemma zerothL2Betti_eq_dim_orthogonal_range {G : Type u} [Group G] {m : ℕ}
    (s : Fin m → G) :
    zerothL2Betti G s =
      murrayVonNeumannDim G 1 (LinearMap.range (cayleyOneSkeletonDiff G s).toLinearMap)ᗮ := by
  dsimp only [zerothL2Betti, FreeL2ChainComplex.l2BettiNumber,
    FreeL2ChainComplex.reducedL2Homology, FreeL2ChainComplex.cycles,
    FreeL2ChainComplex.closedBoundaries, cayleyOneSkeletonComplex]
  rw [top_inf_eq, orthogonal_topologicalClosure_eq]

private lemma mem_orthogonal_range_cayley_iff {G : Type u} [Group G] {m : ℕ}
    (s : Fin m → G) (hs : Subgroup.closure (Set.range s) = ⊤) (η : FreeHilbertLG G 1) :
    η ∈ (LinearMap.range (cayleyOneSkeletonDiff G s).toLinearMap)ᗮ ↔
      ∀ g : G, η 0 g = η 0 1 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun horth g ↦ ?_, fun hconst u hu ↦ ?_⟩
  · let H : Subgroup G :=
      { carrier := {h : G | ∀ x : G, η 0 (x * h) = η 0 x}, one_mem' := fun x ↦ by simp
        mul_mem' := fun {a b} ha hb x ↦ by rw [← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha x ↦ (ha (x * a⁻¹)).symm ▸ by simp [mul_assoc] }
    have hle : Subgroup.closure (Set.range s) ≤ H := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩ x
      have hi := horth _ ⟨l2OrthonormalFamily G m (x, i), rfl⟩
      rw [PiLp.inner_apply, Fin.sum_univ_one] at hi
      change ⟪cayleyOneSkeletonDiff G s (l2OrthonormalFamily G m (x, i)) 0, η 0⟫_ℂ = 0 at hi
      have heq := (isLGEquivariantCLM_cayleyOneSkeletonDiff G s).apply x (l2StdGen G m i)
      change cayleyOneSkeletonDiff G s (l2OrthonormalFamily G m (x, i)) = _ at heq
      rw [show cayleyOneSkeletonDiff G s (l2OrthonormalFamily G m (x, i)) 0 =
          groupDelta x - groupDelta (x * s i) by
        rw [heq, diagLeftRegularCLM_apply, cayleyOneSkeletonDiff_l2StdGen, map_sub,
          leftRegularCLM_groupDelta, leftRegularCLM_groupDelta, mul_one],
        inner_sub_left, inner_groupDelta_left, inner_groupDelta_left, sub_eq_zero] at hi
      exact hi.symm
    rw [hs] at hle; simpa using hle (Subgroup.mem_top g) 1
  · obtain ⟨v, rfl⟩ := hu; change ⟪cayleyOneSkeletonDiff G s v, η⟫_ℂ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_one, cayleyOneSkeletonDiff_apply, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sub_left, sub_eq_zero]
    have hunit : rightRegularCLM G (s i) (η 0) = η 0 := by
      ext x; rw [rightRegularCLM_apply, hconst (x * s i), hconst x]
    have hadj : ⟪rightRegularCLM G (s i)⁻¹ (v i), η 0⟫_ℂ =
        ⟪v i, rightRegularCLM G (s i) (η 0)⟫_ℂ := by
      have hs_star : star (rightRegularCLM G (s i)⁻¹) = rightRegularCLM G (s i) := by
        rw [star_rightRegularCLM, inv_inv]
      rw [← hs_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hadj, hunit]

/-- **Zeroth $L^2$-Betti number of a finite group**: if `s` generates a finite group `G`, then
$b_0^{(2)}(G; s) = \lvert G \rvert^{-1}$. -/
theorem zerothL2Betti_eq_inv_card_of_finite {G : Type u} [Group G] [Finite G] {m : ℕ}
    (s : Fin m → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    zerothL2Betti G s = (Nat.card G : ℝ)⁻¹ := by
  cases nonempty_fintype G
  let ξ₀ : lp (fun _ : G ↦ ℂ) 2 := ∑ g : G, groupDelta g
  have hξ₀_apply (g : G) : ξ₀ g = 1 := by
    classical
    have horth := orthonormal_iff_ite.mp (orthonormal_groupDelta G)
    rw [← inner_groupDelta_left, inner_sum, Finset.sum_eq_single g]
    · rw [horth g g]; simp
    · intro h _ hhg; rw [horth g h, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hhg]
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  let u : FreeHilbertLG G 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ₀)
  have hsub : (LinearMap.range (cayleyOneSkeletonDiff G s).toLinearMap)ᗮ = (ℂ ∙ u) := by
    ext η; rw [mem_orthogonal_range_cayley_iff s hs, Submodule.mem_span_singleton]
    refine ⟨fun h ↦ ⟨η 0 1, ?_⟩, fun ⟨c, hc⟩ g ↦ by subst hc; simp [u, hξ₀_apply]⟩
    apply PiLp.ext; intro j; rw [Subsingleton.elim j 0]; ext g
    simp only [PiLp.smul_apply, FunLike.coe_smul, Pi.smul_apply, u, hξ₀_apply, smul_eq_mul, mul_one]
    exact (h g).symm
  have hu_norm_sq : ‖u‖ ^ 2 = (Nat.card G : ℝ) := by
    rw [← show (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; norm_cast,
      PiLp.inner_apply, Fin.sum_univ_one]
    have hξ : ⟪ξ₀, ξ₀⟫_ℂ = (Nat.card G : ℂ) := by
      dsimp [ξ₀]; rw [sum_inner]
      calc ∑ g : G, ⟪groupDelta g, ∑ h : G, groupDelta h⟫_ℂ
          = ∑ g : G, ξ₀ g := Finset.sum_congr rfl fun g _ ↦ inner_groupDelta_left g ξ₀
        _ = ∑ _g : G, (1 : ℂ) := Finset.sum_congr rfl fun g _ ↦ hξ₀_apply g
        _ = (Nat.card G : ℂ) := by simp [Nat.card_eq_fintype_card]
    change (⟪ξ₀, ξ₀⟫_ℂ).re = (Nat.card G : ℝ); rw [hξ]; norm_cast
  have hu_inner : ⟪u, l2StdGen G 1 0⟫_ℂ = 1 := by
    rw [← inner_conj_symm, PiLp.inner_apply, Fin.sum_univ_one, l2StdGen_apply_self,
      inner_groupDelta_left]
    change (starRingEnd ℂ) (ξ₀ 1) = 1; rw [hξ₀_apply, map_one]
  have hcl : IsClosed (((ℂ ∙ u : Submodule ℂ (FreeHilbertLG G 1)) : Set (FreeHilbertLG G 1))) :=
    (ℂ ∙ u).isClosed_of_finiteDimensional
  let _ : CompleteSpace ↥(ℂ ∙ u) := hcl.completeSpace_coe
  rw [zerothL2Betti_eq_dim_orthogonal_range, hsub, murrayVonNeumannDim_eq_sum_norm_sq _ hcl,
    Fin.sum_univ_one, Submodule.starProjection_singleton, hu_inner, hu_norm_sq]
  have hpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [one_div, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, mul_pow, hu_norm_sq]
  field_simp [ne_of_gt hpos]

/-- **Zeroth $L^2$-Betti number of an infinite finitely generated group**: if `s` generates an
infinite group `G`, then $b_0^{(2)}(G; s) = 0$. -/
theorem zerothL2Betti_eq_zero_of_infinite {G : Type u} [Group G] [Infinite G] {m : ℕ}
    (s : Fin m → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    zerothL2Betti G s = 0 := by
  have hbot : (LinearMap.range (cayleyOneSkeletonDiff G s).toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro η hη
    have hconst := (mem_orthogonal_range_cayley_iff s hs η).mp hη
    have hc : η 0 1 = 0 := by
      by_contra hne
      have hsum : Summable (fun g : G ↦ ‖η 0 g‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp (η 0)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [show (fun g : G ↦ ‖η 0 g‖ ^ (2 : ℝ)) = fun _ : G ↦ ‖η 0 1‖ ^ (2 : ℝ) by
        ext g; rw [hconst g]] at hsum
      obtain ⟨f, hf⟩ := Infinite.natEmbedding G
      have hzero := (hsum.comp_injective hf).tendsto_atTop_zero
      rw [Function.comp_def, tendsto_const_nhds_iff] at hzero
      linarith [Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) 2]
    apply PiLp.ext; intro j; rw [Subsingleton.elim j 0]; ext g; simp [hconst g, hc]
  rw [zerothL2Betti_eq_dim_orthogonal_range, hbot, murrayVonNeumannDim_bot]

/-- Generator-independence of $b_0^{(2)}(G; s)$ across any two finite generating tuples. -/
theorem zerothL2Betti_congr {G : Type u} [Group G] {m₁ m₂ : ℕ} (s₁ : Fin m₁ → G) (s₂ : Fin m₂ → G)
    (hs₁ : Subgroup.closure (Set.range s₁) = ⊤) (hs₂ : Subgroup.closure (Set.range s₂) = ⊤) :
    zerothL2Betti G s₁ = zerothL2Betti G s₂ := by
  by_cases hfin : Finite G
  · rw [zerothL2Betti_eq_inv_card_of_finite s₁ hs₁, zerothL2Betti_eq_inv_card_of_finite s₂ hs₂]
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    rw [zerothL2Betti_eq_zero_of_infinite s₁ hs₁, zerothL2Betti_eq_zero_of_infinite s₂ hs₂]

/-- Standard $1$-dimensional cellular $L^2$-chain complex of `Multiplicative ℤ`. -/
noncomputable def intCellularL2Complex : FreeL2ChainComplex (Multiplicative ℤ) 1 :=
  cayleyOneSkeletonComplex (Multiplicative ℤ) (fun _ : Fin 1 ↦ Multiplicative.ofAdd 1)

private lemma closure_int_gen :
    Subgroup.closure (Set.range (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ))) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro g
  rw [show g = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) from
    Multiplicative.toAdd.injective (by simp)]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) _

/-- Vanishing of the zeroth $L^2$-Betti number of $\mathbb{Z}$: $b_0^{(2)}(\mathbb{Z}) = 0$. -/
theorem l2BettiNumber_intCellularL2Complex_zero :
    intCellularL2Complex.l2BettiNumber 0 = 0 :=
  zerothL2Betti_eq_zero_of_infinite _ closure_int_gen

/-- Vanishing of the first $L^2$-Betti number of $\mathbb{Z}$: $b_1^{(2)}(\mathbb{Z}) = 0$. -/
theorem l2BettiNumber_intCellularL2Complex_one :
    intCellularL2Complex.l2BettiNumber 1 = 0 := by
  have hep := atiyah_l2_euler_poincare intCellularL2Complex
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    one_mul, pow_one, l2BettiNumber_intCellularL2Complex_zero] at hep
  rw [show intCellularL2Complex.rank 0 = 1 from rfl,
    show intCellularL2Complex.rank 1 = 1 from rfl] at hep
  norm_num at hep; linarith

/-- Standard $1$-dimensional cellular $L^2$-chain complex of `FreeGroup (Fin n)`. -/
noncomputable def freeGroupCellularL2Complex (n : ℕ) :
    FreeL2ChainComplex (FreeGroup (Fin n)) 1 :=
  cayleyOneSkeletonComplex (FreeGroup (Fin n)) FreeGroup.of

private lemma infinite_freeGroup_fin {n : ℕ} (hn : 1 ≤ n) : Infinite (FreeGroup (Fin n)) := by
  let φ : FreeGroup (Fin n) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  refine Infinite.of_surjective φ fun z ↦ ⟨(FreeGroup.of ⟨0, hn⟩) ^ (Multiplicative.toAdd z), ?_⟩
  rw [map_zpow, FreeGroup.lift_apply_of]; exact Multiplicative.toAdd.injective (by simp)

/-- Vanishing of the zeroth $L^2$-Betti number of $F_n$ ($n \ge 1$): $b_0^{(2)}(F_n) = 0$. -/
theorem l2BettiNumber_freeGroupCellularL2Complex_zero {n : ℕ} (hn : 1 ≤ n) :
    (freeGroupCellularL2Complex n).l2BettiNumber 0 = 0 := by
  have := infinite_freeGroup_fin hn
  exact zerothL2Betti_eq_zero_of_infinite _ (FreeGroup.closure_range_of (Fin n))

/-- Explicit first $L^2$-Betti number of $F_n$ ($n \ge 1$): $b_1^{(2)}(F_n) = n - 1$. -/
theorem l2BettiNumber_freeGroupCellularL2Complex_one {n : ℕ} (hn : 1 ≤ n) :
    (freeGroupCellularL2Complex n).l2BettiNumber 1 = (n : ℝ) - 1 := by
  have hep := atiyah_l2_euler_poincare (freeGroupCellularL2Complex n)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    one_mul, pow_one, l2BettiNumber_freeGroupCellularL2Complex_zero hn] at hep
  rw [show (freeGroupCellularL2Complex n).rank 0 = 1 from rfl,
    show (freeGroupCellularL2Complex n).rank 1 = n from rfl] at hep
  push_cast at hep; linarith

end RankNullityAndChainComplexes

end VonNeumannAlgebra

/-! ### Section 3: Atiyah & Kaplansky Conjectures and Linnell's Zero-Divisor Reduction -/

namespace Group

open VonNeumannAlgebra

section GroupRingOperatorsAndConjectures

/-- Bounded right-multiplication operator $R_y : \ell^2(G) \to \ell^2(G)$ of a complex group-ring
element $y \in \mathbb{C}[G]$, given by $R_y(\delta_g) = \sum_{h \in G} y(h) \delta_{g h}$. -/
noncomputable def groupRingRightMulCLM {G : Type u} [Group G] (y : MonoidAlgebra ℂ G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  y.coeff.sum fun h c ↦ c • rightRegularCLM G h⁻¹

theorem groupRingRightMulCLM_def {G : Type u} [Group G] (y : MonoidAlgebra ℂ G) :
    groupRingRightMulCLM y = y.coeff.sum (fun h c ↦ c • rightRegularCLM G h⁻¹) := rfl

@[simp] theorem groupRingRightMulCLM_zero (G : Type u) [Group G] :
    groupRingRightMulCLM (0 : MonoidAlgebra ℂ G) = 0 := by
  rw [groupRingRightMulCLM, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

@[simp] theorem groupRingRightMulCLM_single {G : Type u} [Group G] (h : G) (c : ℂ) :
    groupRingRightMulCLM (MonoidAlgebra.single h c) = c • rightRegularCLM G h⁻¹ := by
  rw [groupRingRightMulCLM, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun x (r : ℂ) ↦ r • rightRegularCLM G x⁻¹)
      (zero_smul ℂ (rightRegularCLM G h⁻¹))]

@[simp] theorem groupRingRightMulCLM_one (G : Type u) [Group G] :
    groupRingRightMulCLM (1 : MonoidAlgebra ℂ G) = 1 := by
  rw [MonoidAlgebra.one_def, groupRingRightMulCLM_single, inv_one, rightRegularCLM_one, one_smul]

theorem groupRingRightMulCLM_add {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    groupRingRightMulCLM (x + y) = groupRingRightMulCLM x + groupRingRightMulCLM y := by
  rw [groupRingRightMulCLM, groupRingRightMulCLM, groupRingRightMulCLM, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by ext1 ξ; ext g; simp)
    (fun _ _ _ ↦ by ext1 ξ; ext g; rw [add_apply, FunLike.coe_add]; simp [add_mul])

private lemma groupRingRightMulCLM_sum {G : Type u} [Group G] {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ G) :
    groupRingRightMulCLM (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingRightMulCLM (f i) := by
  let φ : MonoidAlgebra ℂ G →+ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    { toFun := groupRingRightMulCLM, map_zero' := groupRingRightMulCLM_zero G,
      map_add' := groupRingRightMulCLM_add }
  exact map_sum φ f s

theorem groupRingRightMulCLM_sub {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    groupRingRightMulCLM (x - y) = groupRingRightMulCLM x - groupRingRightMulCLM y := by
  have hneg (z : MonoidAlgebra ℂ G) : groupRingRightMulCLM (-z) = -groupRingRightMulCLM z := by
    rw [← add_eq_zero_iff_eq_neg, ← groupRingRightMulCLM_add, neg_add_cancel,
      groupRingRightMulCLM_zero]
  rw [sub_eq_add_neg, groupRingRightMulCLM_add, hneg, ← sub_eq_add_neg]

/-- Right multiplication on $\ell^2(G)$ is an anti-homomorphism: $R_{x y} = R_y \circ R_x$. -/
theorem groupRingRightMulCLM_mul {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    groupRingRightMulCLM (x * y) = (groupRingRightMulCLM y).comp (groupRingRightMulCLM x) := by
  rw [← MonoidAlgebra.ofCoeff_coeff x, ← MonoidAlgebra.ofCoeff_coeff y]
  generalize x.coeff = fx, y.coeff = fy
  induction fx using Finsupp.induction_linear with
  | zero =>
    rw [MonoidAlgebra.ofCoeff_zero, zero_mul, groupRingRightMulCLM_zero,
      ContinuousLinearMap.comp_zero]
  | add f₁ f₂ hf₁ hf₂ =>
    rw [MonoidAlgebra.ofCoeff_add, add_mul, groupRingRightMulCLM_add,
      groupRingRightMulCLM_add, hf₁, hf₂, ContinuousLinearMap.comp_add]
  | single a c =>
    induction fy using Finsupp.induction_linear with
    | zero =>
      rw [MonoidAlgebra.ofCoeff_zero, mul_zero, groupRingRightMulCLM_zero,
        ContinuousLinearMap.zero_comp]
    | add g₁ g₂ hg₁ hg₂ =>
      rw [MonoidAlgebra.ofCoeff_add, mul_add, groupRingRightMulCLM_add,
        groupRingRightMulCLM_add, hg₁, hg₂, ContinuousLinearMap.add_comp]
    | single b d =>
      rw [MonoidAlgebra.ofCoeff_single, MonoidAlgebra.ofCoeff_single,
        MonoidAlgebra.single_mul_single, groupRingRightMulCLM_single,
        groupRingRightMulCLM_single, groupRingRightMulCLM_single, mul_inv_rev,
        rightRegularCLM_mul]
      ext1 ξ; simp [mul_smul, smul_comm c d, ContinuousLinearMap.mul_def]

/-- Every right-multiplication operator $R_y$ commutes with the left regular representation. -/
theorem commute_leftRegularCLM_groupRingRightMulCLM {G : Type u} [Group G]
    (g : G) (y : MonoidAlgebra ℂ G) :
    Commute (leftRegularCLM G g) (groupRingRightMulCLM y) := by
  rw [← MonoidAlgebra.ofCoeff_coeff y]; generalize y.coeff = fy
  induction fy using Finsupp.induction_linear with
  | zero => rw [MonoidAlgebra.ofCoeff_zero, groupRingRightMulCLM_zero]; exact Commute.zero_right _
  | add f₁ f₂ hf₁ hf₂ =>
    rw [MonoidAlgebra.ofCoeff_add, groupRingRightMulCLM_add]; exact hf₁.add_right hf₂
  | single h c =>
    rw [MonoidAlgebra.ofCoeff_single, groupRingRightMulCLM_single]
    exact (commute_leftRegularCLM_rightRegularCLM g h⁻¹).smul_right c

/-- Evaluating $R_y(\delta_1)$ at $g \in G$ recovers the coefficient $y(g)$. -/
@[simp] theorem groupRingRightMulCLM_groupDelta_one_apply {G : Type u} [Group G]
    (y : MonoidAlgebra ℂ G) (g : G) :
    groupRingRightMulCLM y (groupDelta (1 : G)) g = y.coeff g := by
  classical
  have horth := orthonormal_iff_ite.mp (orthonormal_groupDelta G)
  rw [← inner_groupDelta_left, groupRingRightMulCLM, Finsupp.sum,
    show (∑ h ∈ y.coeff.support, y.coeff h • rightRegularCLM G h⁻¹) (groupDelta (1 : G)) =
      ∑ h ∈ y.coeff.support, y.coeff h • groupDelta h by
        rw [sum_apply]; exact Finset.sum_congr rfl fun h _ ↦ by
          rw [smul_apply, rightRegularCLM_groupDelta, one_mul, inv_inv], inner_sum]
  by_cases hg : g ∈ y.coeff.support
  · rw [Finset.sum_eq_single g]
    · rw [inner_smul_right, horth g g]; simp
    · intro h _ hhg
      rw [inner_smul_right, horth g h, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hhg,
        mul_zero]
    · intro hnot; exact absurd hg hnot
  · rw [Finsupp.notMem_support_iff.mp hg]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hgh : g ≠ h := fun heq ↦ hg (heq ▸ hh)
    rw [inner_smul_right, horth g h, ite_eq_right_iff.mpr fun heq ↦ absurd heq hgh, mul_zero]

/-- Faithfulness of $y \mapsto R_y(\delta_1)$: $R_y(\delta_1) = 0 \iff y = 0$. -/
@[simp] theorem groupRingRightMulCLM_groupDelta_one_eq_zero_iff {G : Type u} [Group G]
    (y : MonoidAlgebra ℂ G) :
    groupRingRightMulCLM y (groupDelta (1 : G)) = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_), fun h ↦ by subst h; simp⟩
  simpa [FunLike.coe_zero] using congrArg (fun ξ : lp (fun _ : G ↦ ℂ) 2 ↦ ξ g) h

/-- Bounded right-multiplication operator $R_A : \ell^2(G)^{\oplus m} \to \ell^2(G)^{\oplus n}$
attached to an $m \times n$ matrix $A \in M_{m \times n}(\mathbb{C}[G])$. -/
noncomputable def groupRingMatrixRightMulCLM {G : Type u} [Group G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G)) :
    FreeHilbertLG G m →L[ℂ] FreeHilbertLG G n :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin n ↦ lp (fun _ : G ↦ ℂ) 2)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin n ↦
        ∑ i : Fin m, (groupRingRightMulCLM (A i j)).comp
          ((ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℂ
              (fun _ : Fin m ↦ lp (fun _ : G ↦ ℂ) 2)).toContinuousLinearMap))

@[simp, grind =] theorem groupRingMatrixRightMulCLM_apply {G : Type u} [Group G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G)) (v : FreeHilbertLG G m) (j : Fin n) :
    groupRingMatrixRightMulCLM A v j = ∑ i : Fin m, groupRingRightMulCLM (A i j) (v i) := by
  simp [groupRingMatrixRightMulCLM]

/-- Every matrix right-multiplication operator $R_A$ is left-$G$-equivariant. -/
theorem isLGEquivariantCLM_groupRingMatrixRightMulCLM {G : Type u} [Group G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G)) :
    IsLGEquivariantCLM (groupRingMatrixRightMulCLM A) := by
  intro g; ext1 v; apply PiLp.ext; intro j
  simp only [ContinuousLinearMap.comp_apply, groupRingMatrixRightMulCLM_apply,
    diagLeftRegularCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := DFunLike.congr_fun
    (commute_leftRegularCLM_groupRingRightMulCLM g (A i j)).eq (v i)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hc; exact hc.symm

/-- Functoriality of matrix right multiplication: $R_{A B} = R_B \circ R_A$. -/
theorem groupRingMatrixRightMulCLM_mul {G : Type u} [Group G] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G))
    (B : Matrix (Fin n) (Fin k) (MonoidAlgebra ℂ G)) :
    groupRingMatrixRightMulCLM (A * B) =
      (groupRingMatrixRightMulCLM B).comp (groupRingMatrixRightMulCLM A) := by
  ext1 v; apply PiLp.ext; intro l
  simp only [ContinuousLinearMap.comp_apply, groupRingMatrixRightMulCLM_apply]
  have hlin (i : Fin m) : groupRingRightMulCLM ((A * B) i l) (v i) =
      ∑ j : Fin n, groupRingRightMulCLM (B j l) (groupRingRightMulCLM (A i j) (v i)) := by
    rw [Matrix.mul_apply, groupRingRightMulCLM_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [groupRingRightMulCLM_mul, ContinuousLinearMap.comp_apply]
  simp_rw [hlin, map_sum]; exact Finset.sum_comm

/-- **Atiyah's integrality conjecture for torsion-free groups** (M. F. Atiyah, *Elliptic
operators, discrete groups and von Neumann algebras*, Astérisque **32–33** (1976), 43–72, p. 72):
if $G$ is a torsion-free group, then for every $m, n \in \mathbb{N}$ and every matrix
$A \in M_{m \times n}(\mathbb{C}[G])$, $\dim_{L(G)}(\ker R_A) \in \mathbb{Z}$. -/
def AtiyahConjecture (G : Type u) [Group G] : Prop :=
  IsMulTorsionFree G → ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G)),
    murrayVonNeumannDim G m (LinearMap.ker (groupRingMatrixRightMulCLM A).toLinearMap) ∈
      Set.range (Int.cast : ℤ → ℝ)

theorem atiyahConjecture_def (G : Type u) [Group G] :
    AtiyahConjecture G =
      (IsMulTorsionFree G → ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G)),
        murrayVonNeumannDim G m (LinearMap.ker (groupRingMatrixRightMulCLM A).toLinearMap) ∈
          Set.range (Int.cast : ℤ → ℝ)) := rfl

@[simp, grind =] theorem atiyahConjecture_iff {G : Type u} [Group G] :
    AtiyahConjecture G ↔
      (IsMulTorsionFree G → ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℂ G)),
        murrayVonNeumannDim G m (LinearMap.ker (groupRingMatrixRightMulCLM A).toLinearMap) ∈
          Set.range (Int.cast : ℤ → ℝ)) := Iff.rfl

/-- **Kaplansky's zero-divisor conjecture** (I. Kaplansky, *Problems in the Theory of Rings*,
National Academy of Sciences–National Research Council Publ. **502**, 1957, Problem 1): for a
ring $K$ without nonzero zero divisors and a torsion-free group $G$, the group ring $K[G]$ has no
nonzero zero divisors. -/
def KaplanskyZeroDivisorConjecture (K : Type u) (G : Type v) [Ring K] [Group G] : Prop :=
  NoZeroDivisors K → IsMulTorsionFree G → NoZeroDivisors (MonoidAlgebra K G)

theorem kaplanskyZeroDivisorConjecture_def (K : Type u) (G : Type v) [Ring K] [Group G] :
    KaplanskyZeroDivisorConjecture K G =
      (NoZeroDivisors K → IsMulTorsionFree G → NoZeroDivisors (MonoidAlgebra K G)) := rfl

@[simp, grind =] theorem kaplanskyZeroDivisorConjecture_iff {K : Type u} {G : Type v}
    [Ring K] [Group G] :
    KaplanskyZeroDivisorConjecture K G ↔
      (NoZeroDivisors K → IsMulTorsionFree G → NoZeroDivisors (MonoidAlgebra K G)) := Iff.rfl

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (a : R) :
    ∀ m : ℕ, (1 - a) * (∑ k ∈ Finset.range m, a ^ k) = 1 - a ^ m
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum a k, sub_mul, one_mul, ← pow_succ']
    abel

/-- Any group $G$ whose group ring $K[G]$ over a nontrivial ring $K$ has no nonzero zero divisors
is torsion-free. -/
theorem isMulTorsionFree_of_noZeroDivisors_monoidAlgebra (K : Type u) {G : Type v}
    [Ring K] [Nontrivial K] [Group G] [NoZeroDivisors (MonoidAlgebra K G)] :
    IsMulTorsionFree G := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro g hg hfin
  let m := orderOf g; have hm_pos : 0 < m := orderOf_pos_iff.mpr hfin
  let X : MonoidAlgebra K G := MonoidAlgebra.single g 1
  have hX_pow (k : ℕ) : X ^ k = MonoidAlgebra.single (g ^ k) 1 := by
    induction k with
    | zero => simp [X, MonoidAlgebra.one_def]
    | succ k ih => rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ]
  let ev1 : MonoidAlgebra K G →+ K :=
    { toFun := fun z ↦ z.coeff 1
      map_zero' := by rw [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
      map_add' := fun a b ↦ by rw [MonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply] }
  let u : MonoidAlgebra K G := 1 - X; let v : MonoidAlgebra K G := ∑ k ∈ Finset.range m, X ^ k
  have huv : u * v = 0 := by
    rw [one_sub_mul_geom_sum, hX_pow m, pow_orderOf_eq_one, ← MonoidAlgebra.one_def, sub_self]
  have hu_ne : u ≠ 0 := fun hu0 ↦ one_ne_zero <| by
    classical
    have h0 : ev1 u = 0 := by rw [hu0, map_zero]
    refine (?_ : ev1 u = 1).symm.trans h0
    rw [map_sub]; change (1 : MonoidAlgebra K G).coeff 1 - X.coeff 1 = 1
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      show X.coeff 1 = 0 from Finsupp.single_eq_of_ne (Ne.symm hg), sub_zero]
  have hv_ne : v ≠ 0 := fun hv0 ↦ one_ne_zero <| by
    classical
    have h0 : ev1 v = 0 := by rw [hv0, map_zero]
    refine (?_ : ev1 v = 1).symm.trans h0
    rw [map_sum ev1 (fun k ↦ X ^ k) (Finset.range m), Finset.sum_eq_single 0]
    · change (X ^ 0).coeff 1 = 1
      rw [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro k hk hk0; change (X ^ k).coeff 1 = 0; rw [hX_pow, MonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne
        (Ne.symm (pow_ne_one_of_lt_orderOf hk0 (Finset.mem_range.mp hk)))
    · intro hnot; exact absurd (Finset.mem_range.mpr hm_pos) hnot
  exact (mul_eq_zero.mp huv).elim hu_ne hv_ne

/-- **Linnell's reduction theorem**: if for every $y \in \mathbb{C}[G]$ the right-multiplication
operator $R_y$ on $\ell^2(G)^{\oplus 1}$ satisfies $\dim_{L(G)}(\ker R_y) \in \mathbb{Z}$, then
$\mathbb{C}[G]$ has no nonzero zero divisors and $G$ is torsion-free. -/
theorem noZeroDivisors_and_isMulTorsionFree_of_int_ker_dim {G : Type u} [Group G]
    (hint : ∀ y : MonoidAlgebra ℂ G, murrayVonNeumannDim G 1
      (LinearMap.ker (groupRingMatrixRightMulCLM (Matrix.of fun (_ _ : Fin 1) ↦ y)).toLinearMap) ∈
        Set.range (Int.cast : ℤ → ℝ)) :
    NoZeroDivisors (MonoidAlgebra ℂ G) ∧ IsMulTorsionFree G := by
  have hnd : NoZeroDivisors (MonoidAlgebra ℂ G) := ⟨fun {x y} hxy ↦ by
    by_contra! hne; rcases hne with ⟨hx, hy⟩
    let Ax : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G) := Matrix.of fun _ _ ↦ x
    let Ay : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G) := Matrix.of fun _ _ ↦ y
    let Tx := groupRingMatrixRightMulCLM Ax; let Ty := groupRingMatrixRightMulCLM Ay
    have hcomp : Ty.comp Tx = 0 := by
      have hm := groupRingMatrixRightMulCLM_mul Ax Ay
      have hAB : Ax * Ay = 0 := by
        ext i j; fin_cases i; fin_cases j; simp [Ax, Ay, Matrix.mul_apply, hxy]
      rw [hAB] at hm; exact hm.symm.trans (by ext1 v; apply PiLp.ext; intro j; simp)
    have hran_le_ker :
        (LinearMap.range Tx.toLinearMap).topologicalClosure ≤ LinearMap.ker Ty.toLinearMap :=
      Submodule.topologicalClosure_minimal _
        (by rintro _ ⟨v, rfl⟩; exact DFunLike.congr_fun hcomp v) Ty.isClosed_ker
    have hTx_gen : Tx (l2StdGen G 1 0) ≠ 0 := fun h0 ↦ hx <| by
      simpa only [Tx, groupRingMatrixRightMulCLM_apply, Fin.sum_univ_one, l2StdGen_apply_self, Ax,
        Matrix.of_apply, groupRingRightMulCLM_groupDelta_one_eq_zero_iff] using
        (show Tx (l2StdGen G 1 0) 0 = 0 by rw [h0]; rfl)
    have hTy_gen : Ty (l2StdGen G 1 0) ≠ 0 := fun h0 ↦ hy <| by
      simpa only [Ty, groupRingMatrixRightMulCLM_apply, Fin.sum_univ_one, l2StdGen_apply_self, Ay,
        Matrix.of_apply, groupRingRightMulCLM_groupDelta_one_eq_zero_iff] using
        (show Ty (l2StdGen G 1 0) 0 = 0 by rw [h0]; rfl)
    have hran_ne_bot : (LinearMap.range Tx.toLinearMap).topologicalClosure ≠ ⊥ := fun hbot ↦
      hTx_gen <| (Submodule.mem_bot ℂ).mp <| hbot ▸ Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    have hker_ne_top : LinearMap.ker Ty.toLinearMap ≠ ⊤ := fun htop ↦
      hTy_gen (show l2StdGen G 1 0 ∈ LinearMap.ker Ty.toLinearMap by rw [htop]; trivial)
    have hran_sub := (isLGEquivariantCLM_groupRingMatrixRightMulCLM
      Ax).isHilbertLGSubmodule_topologicalClosure_range
    have hker_sub := (isLGEquivariantCLM_groupRingMatrixRightMulCLM Ay).isHilbertLGSubmodule_ker
    have hpos_ran :
        0 < murrayVonNeumannDim G 1 (LinearMap.range Tx.toLinearMap).topologicalClosure :=
      lt_of_le_of_ne (murrayVonNeumannDim_nonneg G 1 _) fun hzero ↦
        hran_ne_bot ((murrayVonNeumannDim_eq_zero_iff hran_sub).mp hzero.symm)
    have hle_ker := murrayVonNeumannDim_mono hran_le_ker
    have hlt_one : murrayVonNeumannDim G 1 (LinearMap.ker Ty.toLinearMap) < 1 :=
      lt_of_le_of_ne (by simpa using murrayVonNeumannDim_le_rank G 1 _) fun hone ↦
        hker_ne_top ((murrayVonNeumannDim_eq_rank_iff hker_sub).mp (by simpa using hone))
    obtain ⟨k, hk⟩ := hint y
    change (k : ℝ) = murrayVonNeumannDim G 1 (LinearMap.ker Ty.toLinearMap) at hk
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega⟩
  exact ⟨hnd, isMulTorsionFree_of_noZeroDivisors_monoidAlgebra ℂ⟩

/-- **Atiyah's conjecture implies Kaplansky's zero-divisor conjecture over $\mathbb{C}$**: for
every group $G$, `AtiyahConjecture G → KaplanskyZeroDivisorConjecture ℂ G`. -/
theorem AtiyahConjecture.kaplanskyZeroDivisorConjecture_complex {G : Type u} [Group G]
    (hA : AtiyahConjecture G) : KaplanskyZeroDivisorConjecture ℂ G := fun _ htf ↦
  (noZeroDivisors_and_isMulTorsionFree_of_int_ker_dim fun y ↦
    hA htf 1 1 (Matrix.of fun _ _ ↦ y)).1

/-- **Torsion sharpness witness on $\mathbb{Z}/2\mathbb{Z}$**: for `Multiplicative (ZMod 2)`,
$\mathbb{C}[\mathbb{Z}/2\mathbb{Z}]$ has nonzero zero divisors and there exists
$y \in \mathbb{C}[\mathbb{Z}/2\mathbb{Z}]$ with
$\dim_{L(\mathbb{Z}/2\mathbb{Z})}(\ker R_y) \notin \mathbb{Z}$. -/
theorem not_noZeroDivisors_monoidAlgebra_zmod_two :
    ¬ NoZeroDivisors (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) ∧
      ∃ y : MonoidAlgebra ℂ (Multiplicative (ZMod 2)),
        murrayVonNeumannDim (Multiplicative (ZMod 2)) 1
          (LinearMap.ker (groupRingMatrixRightMulCLM
            (Matrix.of fun (_ _ : Fin 1) ↦ y)).toLinearMap) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have hnot_tf : ¬ IsMulTorsionFree (Multiplicative (ZMod 2)) := fun htf ↦ by
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp htf
      (fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)) (isOfFinOrder_of_finite g)
  refine ⟨fun hnd ↦ hnot_tf (@isMulTorsionFree_of_noZeroDivisors_monoidAlgebra ℂ _ _ _ _ hnd), ?_⟩
  by_contra! hall; exact hnot_tf (noZeroDivisors_and_isMulTorsionFree_of_int_ker_dim hall).2

end GroupRingOperatorsAndConjectures
end Group
