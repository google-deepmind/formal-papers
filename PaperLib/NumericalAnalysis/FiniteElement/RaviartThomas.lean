module

public import PaperLib.NumericalAnalysis.FiniteElement.UpwindHDiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Raviart–Thomas and Brezzi–Douglas–Marini Finite Element Spaces, Projectors, and Local Estimates

This module formalizes the polynomial Raviart–Thomas ($\mathrm{RT}_k$) and Brezzi–Douglas–Marini
($\mathrm{BDM}_k$) finite element spaces, Euler's divergence identity for homogeneous polynomials,
the divergence-free $\mathrm{RT}_k \to \mathrm{BDM}_k$ inclusion lemma, local and global
$L^2$-projections with Sobolev and $L^\infty$ approximation properties, the Raviart–Thomas
interpolant with its commuting diagram $\mathrm{div}\,\boldsymbol{\Pi}\mathbf{v} =
P_k\,\mathrm{div}\,\mathbf{v}$, and the classical polynomial inverse and local trace inequalities.

## Main declarations

* `FiniteElement.polyDiv`, `FiniteElement.polyMulX`,
  `FiniteElement.polyDiv_polyMulX_of_isHomogeneous`,
  `FiniteElement.polyDiv_mul_X_of_isHomogeneous`.
* `FiniteElement.localBDMSpace`, `FiniteElement.localRTSpace`,
  `FiniteElement.localBDMSpace_le_localRTSpace`,
  `FiniteElement.localRTSpace_le_localBDMSpace_succ`,
  `FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace`,
  `FiniteElement.polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace`,
  `FiniteElement.mem_localBDMSpace_of_mem_localRTSpace_of_polyDiv_eq_zero`,
  `FiniteElement.localBDMSpace_lt_localRTSpace`,
  `FiniteElement.localBDMSpace_two_zero_lt_localRTSpace_two_zero`.
* `FiniteElement.hDivZeroSpace`, `FiniteElement.globalBDMSpace`, `FiniteElement.globalRTSpace`,
  `FiniteElement.globalPressureSpace`,
  `FiniteElement.mem_globalBDMSpace_of_mem_globalRTSpace_of_div_eq_zero`,
  `FiniteElement.mem_globalBDMSpace_of_mem_globalRTSpace_of_polyDiv_eq_zero`.
* `FiniteElement.IsLocalL2Proj`, `FiniteElement.globalL2Proj`,
  `FiniteElement.HasL2ProjSobolevApprox`, `FiniteElement.HasL2ProjLinftyApprox`.
* `FiniteElement.IsRTInterpolantOnElement`, `FiniteElement.div_rtInterpolant_eq_localL2Proj_div`,
  `FiniteElement.div_rtInterpolant_eq_globalL2Proj_div`, `FiniteElement.HasRTInterpolantApprox`.
* `FiniteElement.HasPolynomialInverseInequality`, `FiniteElement.HasLocalTraceSqrtInequality`,
  `FiniteElement.HasLocalTraceSqrtInequality.norm_sq_le`,
  `FiniteElement.HasLocalTraceSqrtInequality.norm_le_of_inverse`.
* Witnesses: `FiniteElement.exists_isLocalL2Proj_and_not`,
  `FiniteElement.exists_isRTInterpolantOnElement_commuting_witness`,
  `FiniteElement.exists_hasPolynomialInverseInequality_and_not`,
  `FiniteElement.exists_hasLocalTraceSqrtInequality_and_not`.
-/

@[expose] public section

namespace FiniteElement

open scoped RealInnerProductSpace

/-! ### 1. Polynomial $\mathrm{RT}_k$ and $\mathrm{BDM}_k$ Spaces and Euler's Identity -/

section LocalPolynomialSpaces

/-- Polynomial divergence `v ↦ ∑ i, ∂_i (v i)` on vector-valued multivariate polynomials
`Fin d → MvPolynomial (Fin d) ℝ`. -/
noncomputable def polyDiv {d : ℕ} :
    (Fin d → MvPolynomial (Fin d) ℝ) →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun v := ∑ i : Fin d, MvPolynomial.pderiv i (v i)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (MvPolynomial.pderiv i).map_smul c (v i)

/-- Position-vector multiplication `q ↦ (i ↦ q * X i)` mapping scalar polynomials to vector
polynomials in `d` variables. -/
noncomputable def polyMulX {d : ℕ} :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Fin d → MvPolynomial (Fin d) ℝ) where
  toFun q i := q * MvPolynomial.X i
  map_add' _ _ := by ext i; simp [add_mul]
  map_smul' _ _ := by ext i; simp

@[simp, grind =] theorem polyDiv_apply {d : ℕ} (v : Fin d → MvPolynomial (Fin d) ℝ) :
    polyDiv v = ∑ i : Fin d, MvPolynomial.pderiv i (v i) := rfl

@[simp, grind =] theorem polyMulX_apply {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    polyMulX q i = q * MvPolynomial.X i := rfl

/-- Euler's homogeneous polynomial divergence identity: for any homogeneous polynomial `q` of
degree `k` in `d` variables, `div (q · x) = (k + d) • q`. -/
theorem polyDiv_polyMulX_of_isHomogeneous {d k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) :
    polyDiv (polyMulX q) = ((k + d : ℕ) : ℝ) • q := by
  rw [polyDiv_apply]
  have hterm : ∀ i : Fin d,
      MvPolynomial.pderiv i (polyMulX q i) =
        q + MvPolynomial.X i * MvPolynomial.pderiv i q := fun i ↦ by
    rw [polyMulX_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
      mul_comm (MvPolynomial.pderiv i q), add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hq.sum_X_mul_pderiv, ← add_nsmul, add_comm d k, Nat.cast_smul_eq_nsmul]

/-- Explicit coordinate-function form of Euler's homogeneous polynomial divergence identity:
`polyDiv (fun i ↦ q * X i) = ((k + d : ℕ) : ℝ) • q`. -/
theorem polyDiv_mul_X_of_isHomogeneous {d k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) :
    polyDiv (fun i : Fin d ↦ q * MvPolynomial.X i) = ((k + d : ℕ) : ℝ) • q :=
  polyDiv_polyMulX_of_isHomogeneous hq

/-- Local Brezzi–Douglas–Marini polynomial space `\mathrm{BDM}_k = [\mathcal{P}_k(\mathbb{R}^d)]^d`
of vector polynomials whose components have total degree at most `k`. -/
noncomputable def localBDMSpace (d k : ℕ) : Submodule ℝ (Fin d → MvPolynomial (Fin d) ℝ) :=
  Submodule.pi Set.univ fun _ ↦ MvPolynomial.restrictTotalDegree (Fin d) ℝ k

/-- Local Raviart–Thomas polynomial space `\mathrm{RT}_k` generated by `localBDMSpace d k`
together with `q · x` for homogeneous `q` of degree `k`. -/
noncomputable def localRTSpace (d k : ℕ) : Submodule ℝ (Fin d → MvPolynomial (Fin d) ℝ) :=
  localBDMSpace d k ⊔ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ k).map polyMulX

theorem localBDMSpace_def (d k : ℕ) :
    localBDMSpace d k =
      Submodule.pi Set.univ fun _ ↦ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := rfl

theorem localRTSpace_def (d k : ℕ) :
    localRTSpace d k =
      localBDMSpace d k ⊔ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ k).map polyMulX := rfl

@[grind =] theorem mem_localBDMSpace_iff {d k : ℕ} {v : Fin d → MvPolynomial (Fin d) ℝ} :
    v ∈ localBDMSpace d k ↔ ∀ i : Fin d, (v i).totalDegree ≤ k := by
  simp [localBDMSpace_def, Submodule.mem_pi, MvPolynomial.mem_restrictTotalDegree]

theorem mem_localRTSpace_iff {d k : ℕ} {v : Fin d → MvPolynomial (Fin d) ℝ} :
    v ∈ localRTSpace d k ↔
      ∃ p ∈ localBDMSpace d k, ∃ q : MvPolynomial (Fin d) ℝ,
        q.IsHomogeneous k ∧ v = p + polyMulX q := by
  rw [localRTSpace_def, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, r, hr, rfl⟩
    rcases Submodule.mem_map.mp hr with ⟨q, hq, rfl⟩
    exact ⟨p, hp, q, (MvPolynomial.mem_homogeneousSubmodule k q).mp hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, polyMulX q,
      Submodule.mem_map.mpr ⟨q, (MvPolynomial.mem_homogeneousSubmodule k q).mpr hq, rfl⟩, rfl⟩

theorem localBDMSpace_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    localBDMSpace d k₁ ≤ localBDMSpace d k₂ := fun _ hv ↦
  mem_localBDMSpace_iff.mpr fun i ↦ (mem_localBDMSpace_iff.mp hv i).trans hk

theorem localBDMSpace_le_localRTSpace (d k : ℕ) :
    localBDMSpace d k ≤ localRTSpace d k := le_sup_left

private lemma totalDegree_le_of_isHomogeneous {d k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) : q.totalDegree ≤ k := by
  rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs ↦ ?_; by_contra hlt
  exact (MvPolynomial.mem_support_iff.mp hs) (hq.coeff_eq_zero (ne_of_gt (Nat.lt_of_not_ge hlt)))

theorem localRTSpace_le_localBDMSpace_succ (d k : ℕ) :
    localRTSpace d k ≤ localBDMSpace d (k + 1) := fun _ hv ↦ by
  rcases mem_localRTSpace_iff.mp hv with ⟨p, hp, q, hq, rfl⟩
  refine mem_localBDMSpace_iff.mpr fun i ↦ (MvPolynomial.totalDegree_add (p i) _).trans (max_le
    ((mem_localBDMSpace_iff.mp hp i).trans (Nat.le_succ k))
    ((MvPolynomial.totalDegree_mul q (MvPolynomial.X i)).trans
      (Nat.add_le_add (totalDegree_le_of_isHomogeneous hq) (by rw [MvPolynomial.totalDegree_X]))))

theorem localRTSpace_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    localRTSpace d k₁ ≤ localRTSpace d k₂ := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · exact (localRTSpace_le_localBDMSpace_succ d k₁).trans
      ((localBDMSpace_mono hlt).trans (localBDMSpace_le_localRTSpace d k₂))

private lemma coeff_pderiv_eq_zero_of_totalDegree_le {d k : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ k) (i : Fin d) {s : Fin d →₀ ℕ} (hs : k ≤ s.degree) :
    (MvPolynomial.pderiv i f).coeff s = 0 := by
  rw [MvPolynomial.coeff_pderiv]
  have hdeg : k < (s + Finsupp.single i 1).degree := by rw [map_add, Finsupp.degree_single]; omega
  have hnotmem : s + Finsupp.single i 1 ∉ f.support := fun hmem ↦ by
    have hle : (s + Finsupp.single i 1).degree ≤ k :=
      (Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem).trans hf
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnotmem, zero_mul]

/-- Partial derivatives of components of a `localBDMSpace d k` vector field lie in
`\mathcal{P}_{k-1}` (and vanish identically when `k = 0`). -/
theorem pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace {d k : ℕ}
    {v : Fin d → MvPolynomial (Fin d) ℝ} (hv : v ∈ localBDMSpace d k) (i j : Fin d) :
    MvPolynomial.pderiv j (v i) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k - 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_; by_contra hgt
  have hne : (MvPolynomial.pderiv j (v i)).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hs_ge : k ≤ s.degree := by
    have hnot : ¬ s.sum (fun _ e ↦ e) ≤ k - 1 := hgt; change k ≤ s.sum (fun _ e ↦ e); omega
  exact hne (coeff_pderiv_eq_zero_of_totalDegree_le (mem_localBDMSpace_iff.mp hv i) j hs_ge)

/-- The divergence of any polynomial vector field in `localBDMSpace d k` lies in
`\mathcal{P}_{k-1}`. -/
theorem polyDiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace {d k : ℕ}
    {v : Fin d → MvPolynomial (Fin d) ℝ} (hv : v ∈ localBDMSpace d k) :
    polyDiv v ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k - 1) :=
  Submodule.sum_mem _ fun i _ ↦ pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv i i

/-- The divergence of any polynomial vector field in `localRTSpace d k` lies in `\mathcal{P}_k`. -/
theorem polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace {d k : ℕ}
    {v : Fin d → MvPolynomial (Fin d) ℝ} (hv : v ∈ localRTSpace d k) :
    polyDiv v ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
  rcases mem_localRTSpace_iff.mp hv with ⟨p, hp, q, hq, rfl⟩
  rw [map_add, polyDiv_polyMulX_of_isHomogeneous hq]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_) <;>
    rw [MvPolynomial.mem_restrictTotalDegree]
  · have h1 := polyDiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hp
    rw [MvPolynomial.mem_restrictTotalDegree] at h1; exact h1.trans (Nat.sub_le k 1)
  · exact totalDegree_le_of_isHomogeneous hq

/-- Local divergence-free $\mathrm{RT}_k \to \mathrm{BDM}_k$ inclusion lemma: for `0 < d`, any
divergence-free polynomial vector field `v ∈ localRTSpace d k` belongs to `localBDMSpace d k`. -/
theorem mem_localBDMSpace_of_mem_localRTSpace_of_polyDiv_eq_zero {d k : ℕ} (hd : 0 < d)
    {v : Fin d → MvPolynomial (Fin d) ℝ} (hv : v ∈ localRTSpace d k) (hdiv : polyDiv v = 0) :
    v ∈ localBDMSpace d k := by
  rcases mem_localRTSpace_iff.mp hv with ⟨p, hp, q, hq, rfl⟩
  have hq_zero : q = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hdeg : s.degree = k
    · have hcoeff : (polyDiv (p + polyMulX q)).coeff s = 0 := by
        rw [hdiv, AddMonoidAlgebra.coeff_zero, zero_apply]
      rw [map_add, polyDiv_polyMulX_of_isHomogeneous hq, AddMonoidAlgebra.coeff_add,
        add_apply, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hcoeff
      have hp_coeff : (polyDiv p).coeff s = 0 := by
        rw [polyDiv_apply, MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun i _ ↦
          coeff_pderiv_eq_zero_of_totalDegree_le (mem_localBDMSpace_iff.mp hp i) i hdeg.ge
      rw [hp_coeff, zero_add] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    · exact hq.coeff_eq_zero hdeg
  simpa [hq_zero] using hp

/-- Strict inclusion `localBDMSpace d k < localRTSpace d k` for every positive dimension `0 < d`
and degree `k`, witnessed by `x_0^k · x`. -/
theorem localBDMSpace_lt_localRTSpace (d k : ℕ) (hd : 0 < d) :
    localBDMSpace d k < localRTSpace d k := by
  refine lt_of_le_of_ne (localBDMSpace_le_localRTSpace d k) fun heq ↦ ?_
  let i0 : Fin d := ⟨0, hd⟩; let q : MvPolynomial (Fin d) ℝ := MvPolynomial.X i0 ^ k
  have hmem_rt : polyMulX q ∈ localRTSpace d k := mem_localRTSpace_iff.mpr
    ⟨0, Submodule.zero_mem _, q, MvPolynomial.isHomogeneous_X_pow i0 k, (zero_add _).symm⟩
  have hdeg_le : (polyMulX q i0).totalDegree ≤ k := mem_localBDMSpace_iff.mp (heq ▸ hmem_rt) i0
  have hdeg_eq : (polyMulX q i0).totalDegree = k + 1 := by
    rw [show polyMulX q i0 = MvPolynomial.X i0 ^ (k + 1) by simp [polyMulX_apply, q, pow_succ],
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := ℝ)),
      Finsupp.sum_single_index rfl]
  omega

/-- Concrete planar lowest-order strict inclusion `localBDMSpace 2 0 < localRTSpace 2 0`. -/
theorem localBDMSpace_two_zero_lt_localRTSpace_two_zero : localBDMSpace 2 0 < localRTSpace 2 0 :=
  localBDMSpace_lt_localRTSpace 2 0 (by decide)

end LocalPolynomialSpaces

/-! ### 2. Global Broken $H_0(\mathrm{div})$, $\mathrm{RT}_k$, $\mathrm{BDM}_k$, and $M_{h,k}$ -/

section GlobalSpaces

section HDivZero

variable {Elem IntFacet BdryFacet : Type*}
variable {V : Elem → Type*} [∀ T, AddCommGroup (V T)] [∀ T, Module ℝ (V T)]
variable {L2IntS : IntFacet → Type*} [∀ F, AddCommGroup (L2IntS F)] [∀ F, Module ℝ (L2IntS F)]
variable {L2BdryS : BdryFacet → Type*} [∀ F, AddCommGroup (L2BdryS F)] [∀ F, Module ℝ (L2BdryS F)]

/-- Broken $H_0(\mathrm{div}, \Omega)$ conformity submodule enforcing vanishing interior normal
jumps and vanishing boundary normal traces. -/
def hDivZeroSpace
    (normalJumpInt : ∀ F : IntFacet, (∀ T : Elem, V T) →ₗ[ℝ] L2IntS F)
    (normalTraceBdry : ∀ F : BdryFacet, (∀ T : Elem, V T) →ₗ[ℝ] L2BdryS F) :
    Submodule ℝ (∀ T : Elem, V T) :=
  (⨅ F : IntFacet, LinearMap.ker (normalJumpInt F)) ⊓
    (⨅ F : BdryFacet, LinearMap.ker (normalTraceBdry F))

theorem mem_hDivZeroSpace_iff
    {normalJumpInt : ∀ F : IntFacet, (∀ T : Elem, V T) →ₗ[ℝ] L2IntS F}
    {normalTraceBdry : ∀ F : BdryFacet, (∀ T : Elem, V T) →ₗ[ℝ] L2BdryS F}
    {v : ∀ T : Elem, V T} :
    v ∈ hDivZeroSpace normalJumpInt normalTraceBdry ↔
      (∀ F : IntFacet, normalJumpInt F v = 0) ∧ (∀ F : BdryFacet, normalTraceBdry F v = 0) := by
  simp [hDivZeroSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
end HDivZero

section GlobalVelocityAndPressure
variable {Elem : Type*} {V : Elem → Type*} [∀ T, AddCommGroup (V T)] [∀ T, Module ℝ (V T)]
/-- Global broken BDM finite element space `\mathbf{V}_{h,k}^{\mathrm{BDM}}`. -/
def globalBDMSpace (hDiv0 : Submodule ℝ (∀ T : Elem, V T))
    (bPk : ∀ T : Elem, Submodule ℝ (V T)) : Submodule ℝ (∀ T : Elem, V T) :=
  hDiv0 ⊓ Submodule.pi Set.univ bPk

/-- Global broken Raviart–Thomas finite element space `\mathbf{V}_{h,k}^{\mathrm{RT}}`. -/
def globalRTSpace (hDiv0 : Submodule ℝ (∀ T : Elem, V T))
    (rtT : ∀ T : Elem, Submodule ℝ (V T)) : Submodule ℝ (∀ T : Elem, V T) :=
  hDiv0 ⊓ Submodule.pi Set.univ rtT

/-- Global discontinuous zero-mean pressure space `M_{h,k}`. -/
def globalPressureSpace {Q : Elem → Type*} [∀ T, AddCommGroup (Q T)] [∀ T, Module ℝ (Q T)]
    (Pk : ∀ T : Elem, Submodule ℝ (Q T)) (meanMap : (∀ T : Elem, Q T) →ₗ[ℝ] ℝ) :
    Submodule ℝ (∀ T : Elem, Q T) :=
  Submodule.pi Set.univ Pk ⊓ LinearMap.ker meanMap

variable {hDiv0 : Submodule ℝ (∀ T : Elem, V T)} {bPk rtT : ∀ T : Elem, Submodule ℝ (V T)}
@[grind =] theorem mem_globalBDMSpace_iff {v : ∀ T : Elem, V T} :
    v ∈ globalBDMSpace hDiv0 bPk ↔ v ∈ hDiv0 ∧ ∀ T : Elem, v T ∈ bPk T := by
  simp [globalBDMSpace, Submodule.mem_inf, Submodule.mem_pi]

@[grind =] theorem mem_globalRTSpace_iff {v : ∀ T : Elem, V T} :
    v ∈ globalRTSpace hDiv0 rtT ↔ v ∈ hDiv0 ∧ ∀ T : Elem, v T ∈ rtT T := by
  simp [globalRTSpace, Submodule.mem_inf, Submodule.mem_pi]

@[grind =] theorem mem_globalPressureSpace_iff {Q : Elem → Type*} [∀ T, AddCommGroup (Q T)]
    [∀ T, Module ℝ (Q T)] {Pk : ∀ T : Elem, Submodule ℝ (Q T)}
    {meanMap : (∀ T : Elem, Q T) →ₗ[ℝ] ℝ} {q : ∀ T : Elem, Q T} :
    q ∈ globalPressureSpace Pk meanMap ↔ (∀ T : Elem, q T ∈ Pk T) ∧ meanMap q = 0 := by
  simp [globalPressureSpace, Submodule.mem_inf, Submodule.mem_pi, LinearMap.mem_ker]

theorem globalBDMSpace_le_globalRTSpace (hle : ∀ T : Elem, bPk T ≤ rtT T) :
    globalBDMSpace hDiv0 bPk ≤ globalRTSpace hDiv0 rtT := fun _ hv ↦
  let ⟨hdiv0, hvT⟩ := mem_globalBDMSpace_iff.mp hv
  mem_globalRTSpace_iff.mpr ⟨hdiv0, fun T ↦ hle T (hvT T)⟩

theorem globalRTSpace_le_globalBDMSpace_of_le (hle : ∀ T : Elem, rtT T ≤ bPk T) :
    globalRTSpace hDiv0 rtT ≤ globalBDMSpace hDiv0 bPk := fun _ hv ↦
  let ⟨hdiv0, hvT⟩ := mem_globalRTSpace_iff.mp hv
  mem_globalBDMSpace_iff.mpr ⟨hdiv0, fun T ↦ hle T (hvT T)⟩

/-- Global divergence-free $\mathrm{RT}_k \to \mathrm{BDM}_k$ inclusion: if every elementwise
divergence-free $\mathrm{RT}$ field belongs to the local $\mathrm{BDM}$ space, then any globally
divergence-free field in `globalRTSpace` belongs to `globalBDMSpace`. -/
theorem mem_globalBDMSpace_of_mem_globalRTSpace_of_div_eq_zero
    {Q : Elem → Type*} [∀ T, AddCommGroup (Q T)] [∀ T, Module ℝ (Q T)]
    (divT : ∀ T : Elem, V T →ₗ[ℝ] Q T)
    (hLocal : ∀ T : Elem, ∀ w : V T, w ∈ rtT T → divT T w = 0 → w ∈ bPk T)
    {v : ∀ T : Elem, V T} (hv : v ∈ globalRTSpace hDiv0 rtT)
    (hdiv : ∀ T : Elem, divT T (v T) = 0) :
    v ∈ globalBDMSpace hDiv0 bPk :=
  let ⟨hdiv0, hvT⟩ := mem_globalRTSpace_iff.mp hv
  mem_globalBDMSpace_iff.mpr ⟨hdiv0, fun T ↦ hLocal T (v T) (hvT T) (hdiv T)⟩

/-- Concrete polynomial global divergence-free $\mathrm{RT}_k \to \mathrm{BDM}_k$ inclusion over
`Fin d → MvPolynomial (Fin d) ℝ` using Euler's homogeneous divergence identity. -/
theorem mem_globalBDMSpace_of_mem_globalRTSpace_of_polyDiv_eq_zero {d k : ℕ} (hd : 0 < d)
    {hDiv0 : Submodule ℝ (Elem → Fin d → MvPolynomial (Fin d) ℝ)}
    {v : Elem → Fin d → MvPolynomial (Fin d) ℝ}
    (hv : v ∈ globalRTSpace hDiv0 (fun _ ↦ localRTSpace d k))
    (hdiv : ∀ T : Elem, polyDiv (v T) = 0) :
    v ∈ globalBDMSpace hDiv0 (fun _ ↦ localBDMSpace d k) :=
  mem_globalBDMSpace_of_mem_globalRTSpace_of_div_eq_zero (fun _ ↦ polyDiv)
    (fun _ _ hw hdw ↦ mem_localBDMSpace_of_mem_localRTSpace_of_polyDiv_eq_zero hd hw hdw) hv hdiv
end GlobalVelocityAndPressure
end GlobalSpaces

/-! ### 3. Local and Global $L^2$-Projections and Approximation Estimates -/

section L2Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of an orthogonal $L^2$-projection `P : H →ₗ[ℝ] H` onto a submodule `S`:
`P q ∈ S` and `⟪P q - q, r⟫ = 0` for all `r ∈ S`. -/
def IsLocalL2Proj (S : Submodule ℝ H) (P : H →ₗ[ℝ] H) : Prop :=
  (∀ q : H, P q ∈ S) ∧ ∀ q : H, ∀ r ∈ S, ⟪P q - q, r⟫ = 0

variable {S : Submodule ℝ H} {P : H →ₗ[ℝ] H}

theorem isLocalL2Proj_def (S : Submodule ℝ H) (P : H →ₗ[ℝ] H) :
    IsLocalL2Proj S P = ((∀ q : H, P q ∈ S) ∧ ∀ q : H, ∀ r ∈ S, ⟪P q - q, r⟫ = 0) := rfl

@[grind =] theorem isLocalL2Proj_iff :
    IsLocalL2Proj S P ↔ (∀ q : H, P q ∈ S) ∧ ∀ q : H, ∀ r ∈ S, ⟪P q - q, r⟫ = 0 := Iff.rfl

theorem IsLocalL2Proj.mem_range (hP : IsLocalL2Proj S P) (q : H) : P q ∈ S := hP.1 q

theorem IsLocalL2Proj.inner_sub_eq_zero (hP : IsLocalL2Proj S P) (q : H) {r : H} (hr : r ∈ S) :
    ⟪P q - q, r⟫ = 0 := hP.2 q r hr

theorem IsLocalL2Proj.inner_eq (hP : IsLocalL2Proj S P) (q : H) {r : H} (hr : r ∈ S) :
    ⟪P q, r⟫ = ⟪q, r⟫ := by
  have h := hP.inner_sub_eq_zero q hr; rw [inner_sub_left] at h; linarith

theorem IsLocalL2Proj.apply_eq_self (hP : IsLocalL2Proj S P) {r : H} (hr : r ∈ S) : P r = r := by
  have horth : ⟪P r - r, P r - r⟫ = 0 :=
    hP.inner_sub_eq_zero r (Submodule.sub_mem S (hP.mem_range r) hr)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at horth; exact horth

theorem IsLocalL2Proj.idempotent (hP : IsLocalL2Proj S P) (q : H) : P (P q) = P q :=
  hP.apply_eq_self (hP.mem_range q)

theorem IsLocalL2Proj.selfAdjoint (hP : IsLocalL2Proj S P) (q₁ q₂ : H) :
    ⟪P q₁, q₂⟫ = ⟪q₁, P q₂⟫ := by
  calc ⟪P q₁, q₂⟫
    _ = ⟪q₂, P q₁⟫ := real_inner_comm _ _
    _ = ⟪P q₂, P q₁⟫ := (hP.inner_eq q₂ (hP.mem_range q₁)).symm
    _ = ⟪P q₁, P q₂⟫ := real_inner_comm _ _
    _ = ⟪q₁, P q₂⟫ := hP.inner_eq q₁ (hP.mem_range q₂)

theorem IsLocalL2Proj.pythagoras (hP : IsLocalL2Proj S P) (q : H) :
    ‖q‖ ^ 2 = ‖P q‖ ^ 2 + ‖q - P q‖ ^ 2 := by
  have horth : ⟪P q, q - P q⟫ = 0 := by
    have h := hP.inner_sub_eq_zero q (hP.mem_range q)
    rw [real_inner_comm, ← neg_sub (P q) q, inner_neg_left]; linarith
  conv_lhs => rw [show q = P q + (q - P q) by abel]
  rw [norm_add_sq_real, horth]; ring

theorem IsLocalL2Proj.norm_le (hP : IsLocalL2Proj S P) (q : H) : ‖P q‖ ≤ ‖q‖ :=
  le_of_sq_le_sq (by nlinarith [hP.pythagoras q, sq_nonneg ‖q - P q‖]) (norm_nonneg q)

theorem IsLocalL2Proj.norm_sub_le (hP : IsLocalL2Proj S P) (q : H) : ‖q - P q‖ ≤ ‖q‖ :=
  le_of_sq_le_sq (by nlinarith [hP.pythagoras q, sq_nonneg ‖P q‖]) (norm_nonneg q)

theorem IsLocalL2Proj.best_approx (hP : IsLocalL2Proj S P) (q : H) {r : H} (hr : r ∈ S) :
    ‖q - P q‖ ≤ ‖q - r‖ := by
  have horth : ⟪q - P q, P q - r⟫ = 0 := by
    have h := hP.inner_sub_eq_zero q (Submodule.sub_mem S (hP.mem_range q) hr)
    rw [show q - P q = -(P q - q) by abel, inner_neg_left, h, neg_zero]
  refine le_of_sq_le_sq ?_ (norm_nonneg (q - r))
  rw [show q - r = (q - P q) + (P q - r) by abel, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖P q - r‖]

theorem IsLocalL2Proj.unique {P₁ P₂ : H →ₗ[ℝ] H}
    (hP₁ : IsLocalL2Proj S P₁) (hP₂ : IsLocalL2Proj S P₂) : P₁ = P₂ := by
  ext q
  have hmem : P₁ q - P₂ q ∈ S := Submodule.sub_mem S (hP₁.mem_range q) (hP₂.mem_range q)
  have horth : ⟪(P₁ q - q) - (P₂ q - q), P₁ q - P₂ q⟫ = 0 := by
    rw [inner_sub_left, hP₁.inner_sub_eq_zero q hmem, hP₂.inner_sub_eq_zero q hmem, sub_self]
  rw [show (P₁ q - q) - (P₂ q - q) = P₁ q - P₂ q by abel, real_inner_self_eq_norm_sq,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at horth; exact horth

end L2Projection

section GlobalL2Proj

/-- Elementwise global $L^2$-projection `P_k` built from local elementwise projections `PT`. -/
def globalL2Proj {Elem : Type*} {Q : Elem → Type*} [∀ T, AddCommGroup (Q T)]
    [∀ T, Module ℝ (Q T)] (PT : ∀ T : Elem, Q T →ₗ[ℝ] Q T) :
    (∀ T : Elem, Q T) →ₗ[ℝ] (∀ T : Elem, Q T) where
  toFun q T := PT T (q T)
  map_add' q₁ q₂ := funext fun T ↦ map_add (PT T) (q₁ T) (q₂ T)
  map_smul' c q := funext fun T ↦ map_smul (PT T) c (q T)

@[simp, grind =] theorem globalL2Proj_apply {Elem : Type*} {Q : Elem → Type*}
    [∀ T, AddCommGroup (Q T)] [∀ T, Module ℝ (Q T)]
    (PT : ∀ T : Elem, Q T →ₗ[ℝ] Q T) (q : ∀ T : Elem, Q T) (T : Elem) :
    globalL2Proj PT q T = PT T (q T) := rfl

section GlobalL2ProjProps
variable {Elem : Type*} {Q : Elem → Type*} [∀ T, NormedAddCommGroup (Q T)]
  [∀ T, InnerProductSpace ℝ (Q T)] {Pk : ∀ T : Elem, Submodule ℝ (Q T)}
  {PT : ∀ T : Elem, Q T →ₗ[ℝ] Q T}
theorem globalL2Proj_idempotent (hP : ∀ T : Elem, IsLocalL2Proj (Pk T) (PT T))
    (q : ∀ T : Elem, Q T) : globalL2Proj PT (globalL2Proj PT q) = globalL2Proj PT q :=
  funext fun T ↦ (hP T).idempotent (q T)

theorem globalL2Proj_inner_sub_eq_zero [Fintype Elem]
    (hP : ∀ T : Elem, IsLocalL2Proj (Pk T) (PT T))
    (q : ∀ T : Elem, Q T) {r : ∀ T : Elem, Q T} (hr : ∀ T : Elem, r T ∈ Pk T) :
    brokenInner (globalL2Proj PT q - q) r = 0 := by
  rw [brokenInner_def]; exact Finset.sum_eq_zero fun T _ ↦ (hP T).inner_sub_eq_zero (q T) (hr T)

theorem brokenNorm_globalL2Proj_le [Fintype Elem]
    (hP : ∀ T : Elem, IsLocalL2Proj (Pk T) (PT T)) (q : ∀ T : Elem, Q T) :
    brokenNorm (globalL2Proj PT q) ≤ brokenNorm q := by
  rw [brokenNorm_def, brokenNorm_def]; refine Real.sqrt_le_sqrt ?_
  rw [brokenNormSq_def, brokenNormSq_def]
  exact Finset.sum_le_sum fun T _ ↦ by
    rw [globalL2Proj_apply]; have hT := (hP T).norm_le (q T); nlinarith [norm_nonneg (PT T (q T))]
end GlobalL2ProjProps

section L2Approx
variable {Elem : Type*} [Fintype Elem] {Q G : Elem → Type*}
  [∀ T, NormedAddCommGroup (Q T)] [∀ T, Module ℝ (Q T)]
  [∀ T, NormedAddCommGroup (G T)] [∀ T, Module ℝ (G T)]

/-- Global $L^2$-projection Sobolev approximation property:
`‖P_k q - q‖_Ω + h ‖∇(P_k q - q)‖_Ω ≤ C h^{k+1} |q|_{k+1,Ω}`. -/
def HasL2ProjSobolevApprox (Pk : (∀ T : Elem, Q T) →ₗ[ℝ] (∀ T : Elem, Q T))
    (gradQ : ∀ T : Elem, Q T →ₗ[ℝ] G T) (h : ℝ) (k : ℕ) (C : ℝ)
    (seminorm : (∀ T : Elem, Q T) → ℝ) : Prop :=
  0 ≤ C ∧ ∀ q : ∀ T : Elem, Q T,
    brokenNorm (Pk q - q) + h * brokenNorm (fun T ↦ gradQ T ((Pk q - q) T)) ≤
      C * h ^ (k + 1) * seminorm q

variable {Pk : (∀ T : Elem, Q T) →ₗ[ℝ] (∀ T : Elem, Q T)} {gradQ : ∀ T : Elem, Q T →ₗ[ℝ] G T}
  {h : ℝ} {k : ℕ} {C : ℝ} {seminorm : (∀ T : Elem, Q T) → ℝ}

theorem hasL2ProjSobolevApprox_def (Pk : (∀ T : Elem, Q T) →ₗ[ℝ] (∀ T : Elem, Q T))
    (gradQ : ∀ T : Elem, Q T →ₗ[ℝ] G T) (h : ℝ) (k : ℕ) (C : ℝ)
    (seminorm : (∀ T : Elem, Q T) → ℝ) :
    HasL2ProjSobolevApprox Pk gradQ h k C seminorm =
      (0 ≤ C ∧ ∀ q : ∀ T : Elem, Q T,
        brokenNorm (Pk q - q) + h * brokenNorm (fun T ↦ gradQ T ((Pk q - q) T)) ≤
          C * h ^ (k + 1) * seminorm q) := rfl

@[grind =] theorem hasL2ProjSobolevApprox_iff :
    HasL2ProjSobolevApprox Pk gradQ h k C seminorm ↔
      0 ≤ C ∧ ∀ q : ∀ T : Elem, Q T,
        brokenNorm (Pk q - q) + h * brokenNorm (fun T ↦ gradQ T ((Pk q - q) T)) ≤
          C * h ^ (k + 1) * seminorm q := Iff.rfl

theorem HasL2ProjSobolevApprox.norm_sub_le
    (hApprox : HasL2ProjSobolevApprox Pk gradQ h k C seminorm) (hh : 0 ≤ h)
    (q : ∀ T : Elem, Q T) : brokenNorm (Pk q - q) ≤ C * h ^ (k + 1) * seminorm q := by
  linarith [hApprox.2 q, mul_nonneg hh (brokenNorm_nonneg (fun T ↦ gradQ T ((Pk q - q) T)))]

theorem HasL2ProjSobolevApprox.grad_norm_sub_le
    (hApprox : HasL2ProjSobolevApprox Pk gradQ h k C seminorm) (hh : 0 < h)
    (q : ∀ T : Elem, Q T) :
    brokenNorm (fun T ↦ gradQ T ((Pk q - q) T)) ≤ C * h ^ k * seminorm q := by
  have h1 : h * brokenNorm (fun T ↦ gradQ T ((Pk q - q) T)) ≤ h * (C * h ^ k * seminorm q) := by
    have hpow : C * h ^ (k + 1) * seminorm q = h * (C * h ^ k * seminorm q) := by
      rw [pow_succ]; ring
    linarith [hApprox.2 q, brokenNorm_nonneg (Pk q - q)]
  exact le_of_mul_le_mul_left h1 hh
end L2Approx

section LinftyApprox
variable {Qloc : Type*} [AddCommGroup Qloc] [Module ℝ Qloc]

/-- Local $L^\infty$ approximation property of the piecewise-constant $L^2$-projection $P_0$:
`‖q - P_0 q‖_{∞,T} ≤ C h_T ‖q‖_{1,∞,T}`. -/
def HasL2ProjLinftyApprox (P0 : Qloc →ₗ[ℝ] Qloc) (normLinf normW1inf : Qloc → ℝ)
    (hT C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ q : Qloc, normLinf (q - P0 q) ≤ C * hT * normW1inf q

variable {P0 : Qloc →ₗ[ℝ] Qloc} {normLinf normW1inf : Qloc → ℝ} {hT C : ℝ}

theorem hasL2ProjLinftyApprox_def (P0 : Qloc →ₗ[ℝ] Qloc) (normLinf normW1inf : Qloc → ℝ)
    (hT C : ℝ) :
    HasL2ProjLinftyApprox P0 normLinf normW1inf hT C =
      (0 ≤ C ∧ ∀ q : Qloc, normLinf (q - P0 q) ≤ C * hT * normW1inf q) := rfl

@[grind =] theorem hasL2ProjLinftyApprox_iff :
    HasL2ProjLinftyApprox P0 normLinf normW1inf hT C ↔
      0 ≤ C ∧ ∀ q : Qloc, normLinf (q - P0 q) ≤ C * hT * normW1inf q := Iff.rfl

theorem HasL2ProjLinftyApprox.bound (h : HasL2ProjLinftyApprox P0 normLinf normW1inf hT C)
    (q : Qloc) : normLinf (q - P0 q) ≤ C * hT * normW1inf q := h.2 q
end LinftyApprox

end GlobalL2Proj

/-! ### 4. Raviart–Thomas Interpolant and Commuting Diagram -/

section RTInterpolant

variable {Face : Type*} {L2V : Type*} [NormedAddCommGroup L2V] [InnerProductSpace ℝ L2V]
variable {L2F : Face → Type*} [∀ F, NormedAddCommGroup (L2F F)]
  [∀ F, InnerProductSpace ℝ (L2F F)]

/-- Elementwise defining moment conditions of the Raviart–Thomas interpolant `\boldsymbol{\Pi} v`
on a mesh element `T`:
1. `\boldsymbol{\Pi} v ∈ \mathrm{RT}_k(T)`;
2. interior moments `⟪\boldsymbol{\Pi} v - v, w⟫ = 0` for all `w ∈ [\mathcal{P}_{k-1}(T)]^d`;
3. facet normal moments `⟪(\boldsymbol{\Pi} v - v) · n_F, w⟫ = 0` for all `w ∈ \mathcal{P}_k(F)`.
-/
def IsRTInterpolantOnElement (rtSpace bPkMinusOne : Submodule ℝ L2V)
    (PkFace : ∀ F : Face, Submodule ℝ (L2F F))
    (normalTrace : ∀ F : Face, L2V →ₗ[ℝ] L2F F) (v pi_v : L2V) : Prop :=
  pi_v ∈ rtSpace ∧
    (∀ w ∈ bPkMinusOne, ⟪pi_v - v, w⟫ = 0) ∧
    (∀ F : Face, ∀ w ∈ PkFace F, ⟪normalTrace F (pi_v - v), w⟫ = 0)

variable {rtSpace bPkMinusOne : Submodule ℝ L2V} {PkFace : ∀ F : Face, Submodule ℝ (L2F F)}
  {normalTrace : ∀ F : Face, L2V →ₗ[ℝ] L2F F}

theorem isRTInterpolantOnElement_def (rtSpace bPkMinusOne : Submodule ℝ L2V)
    (PkFace : ∀ F : Face, Submodule ℝ (L2F F))
    (normalTrace : ∀ F : Face, L2V →ₗ[ℝ] L2F F) (v pi_v : L2V) :
    IsRTInterpolantOnElement rtSpace bPkMinusOne PkFace normalTrace v pi_v =
      (pi_v ∈ rtSpace ∧ (∀ w ∈ bPkMinusOne, ⟪pi_v - v, w⟫ = 0) ∧
        (∀ F : Face, ∀ w ∈ PkFace F, ⟪normalTrace F (pi_v - v), w⟫ = 0)) := rfl

@[grind =] theorem isRTInterpolantOnElement_iff {v pi_v : L2V} :
    IsRTInterpolantOnElement rtSpace bPkMinusOne PkFace normalTrace v pi_v ↔
      pi_v ∈ rtSpace ∧ (∀ w ∈ bPkMinusOne, ⟪pi_v - v, w⟫ = 0) ∧
        (∀ F : Face, ∀ w ∈ PkFace F, ⟪normalTrace F (pi_v - v), w⟫ = 0) := Iff.rfl

theorem IsRTInterpolantOnElement.mem_rtSpace {v pi_v : L2V}
    (h : IsRTInterpolantOnElement rtSpace bPkMinusOne PkFace normalTrace v pi_v) :
    pi_v ∈ rtSpace := h.1

theorem IsRTInterpolantOnElement.interior_moment {v pi_v : L2V}
    (h : IsRTInterpolantOnElement rtSpace bPkMinusOne PkFace normalTrace v pi_v)
    {w : L2V} (hw : w ∈ bPkMinusOne) : ⟪pi_v - v, w⟫ = 0 := h.2.1 w hw

theorem IsRTInterpolantOnElement.facet_moment {v pi_v : L2V}
    (h : IsRTInterpolantOnElement rtSpace bPkMinusOne PkFace normalTrace v pi_v)
    (F : Face) {w : L2F F} (hw : w ∈ PkFace F) : ⟪normalTrace F (pi_v - v), w⟫ = 0 := h.2.2 F w hw

/-- Elementwise commuting diagram for the Raviart–Thomas interpolant:
`div (\boldsymbol{\Pi} v) = P_k (div v)`. -/
theorem div_rtInterpolant_eq_localL2Proj_div [Fintype Face]
    {L2Q : Type*} [NormedAddCommGroup L2Q] [InnerProductSpace ℝ L2Q] {Pk : Submodule ℝ L2Q}
    (divOp : L2V →ₗ[ℝ] L2Q) (gradScalar : L2Q →ₗ[ℝ] L2V)
    (normalTrace : ∀ F : Face, L2V →ₗ[ℝ] L2F F) (scalarTrace : ∀ F : Face, L2Q →ₗ[ℝ] L2F F)
    {PkProj : L2Q →ₗ[ℝ] L2Q} (hProj : IsLocalL2Proj Pk PkProj)
    (hDivMem : ∀ w ∈ rtSpace, divOp w ∈ Pk)
    (hGradMem : ∀ q ∈ Pk, gradScalar q ∈ bPkMinusOne)
    (hTraceMem : ∀ F : Face, ∀ q ∈ Pk, scalarTrace F q ∈ PkFace F)
    (hGreen : ∀ w : L2V, ∀ q ∈ Pk,
      ⟪divOp w, q⟫ = -⟪w, gradScalar q⟫ + ∑ F : Face, ⟪normalTrace F w, scalarTrace F q⟫)
    {v pi_v : L2V}
    (hRT : IsRTInterpolantOnElement rtSpace bPkMinusOne PkFace normalTrace v pi_v) :
    divOp pi_v = PkProj (divOp v) := by
  have hOrth : ∀ q ∈ Pk, ⟪divOp pi_v - PkProj (divOp v), q⟫ = 0 := fun q hq ↦ by
    have hDiff : ⟪divOp (pi_v - v), q⟫ = 0 := by
      rw [hGreen (pi_v - v) q hq, hRT.interior_moment (hGradMem q hq), neg_zero, zero_add]
      exact Finset.sum_eq_zero fun F _ ↦ hRT.facet_moment F (hTraceMem F q hq)
    have hsplit : divOp pi_v - PkProj (divOp v) =
        divOp (pi_v - v) - (PkProj (divOp v) - divOp v) := by rw [map_sub]; abel
    rw [hsplit, inner_sub_left, hDiff, hProj.inner_sub_eq_zero (divOp v) hq, sub_self]
  have hsq := hOrth (divOp pi_v - PkProj (divOp v))
    (Submodule.sub_mem Pk (hDivMem pi_v hRT.mem_rtSpace) (hProj.mem_range (divOp v)))
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
  exact hsq

end RTInterpolant

section GlobalRTInterpolant

/-- Global broken commuting diagram `div (\boldsymbol{\Pi} v) = P_k (div v)` across all elements
of a mesh. -/
theorem div_rtInterpolant_eq_globalL2Proj_div
    {Elem : Type*} {FaceElem : Elem → Type*} [∀ T, Fintype (FaceElem T)]
    {V Q : Elem → Type*}
    [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℝ (V T)]
    [∀ T, NormedAddCommGroup (Q T)] [∀ T, InnerProductSpace ℝ (Q T)]
    {L2FE : ∀ T : Elem, FaceElem T → Type*}
    [∀ T F, NormedAddCommGroup (L2FE T F)] [∀ T F, InnerProductSpace ℝ (L2FE T F)]
    {rtSpace bPkMinusOne : ∀ T : Elem, Submodule ℝ (V T)}
    {Pk : ∀ T : Elem, Submodule ℝ (Q T)}
    {PkFace : ∀ T : Elem, ∀ F : FaceElem T, Submodule ℝ (L2FE T F)}
    (divT : ∀ T : Elem, V T →ₗ[ℝ] Q T) (gradScalarT : ∀ T : Elem, Q T →ₗ[ℝ] V T)
    (normalTraceT : ∀ T : Elem, ∀ F : FaceElem T, V T →ₗ[ℝ] L2FE T F)
    (scalarTraceT : ∀ T : Elem, ∀ F : FaceElem T, Q T →ₗ[ℝ] L2FE T F)
    (PT : ∀ T : Elem, Q T →ₗ[ℝ] Q T)
    (hProj : ∀ T : Elem, IsLocalL2Proj (Pk T) (PT T))
    (hDivMem : ∀ T : Elem, ∀ w ∈ rtSpace T, divT T w ∈ Pk T)
    (hGradMem : ∀ T : Elem, ∀ q ∈ Pk T, gradScalarT T q ∈ bPkMinusOne T)
    (hTraceMem : ∀ T : Elem, ∀ F : FaceElem T, ∀ q ∈ Pk T, scalarTraceT T F q ∈ PkFace T F)
    (hGreen : ∀ T : Elem, ∀ w : V T, ∀ q ∈ Pk T,
      ⟪divT T w, q⟫ =
        -⟪w, gradScalarT T q⟫ + ∑ F : FaceElem T, ⟪normalTraceT T F w, scalarTraceT T F q⟫)
    {v pi_v : ∀ T : Elem, V T}
    (hRT : ∀ T : Elem,
      IsRTInterpolantOnElement (rtSpace T) (bPkMinusOne T) (PkFace T) (normalTraceT T)
        (v T) (pi_v T)) :
    (fun T : Elem ↦ divT T (pi_v T)) = globalL2Proj PT (fun T : Elem ↦ divT T (v T)) :=
  funext fun T ↦ div_rtInterpolant_eq_localL2Proj_div (divT T) (gradScalarT T) (normalTraceT T)
    (scalarTraceT T) (hProj T) (hDivMem T) (hGradMem T) (hTraceMem T) (hGreen T) (hRT T)

variable {Elem : Type*} {V G : Elem → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, Module ℝ (V T)]
  [∀ T, NormedAddCommGroup (G T)] [∀ T, Module ℝ (G T)]

/-- Elementwise Raviart–Thomas interpolation error estimate:
`‖\boldsymbol{\Pi} v - v‖_T + h_T ‖∇(\boldsymbol{\Pi} v - v)‖_T ≤ C h_T^{k+1} |v|_{k+1,T}`. -/
def HasRTInterpolantApprox (rtInterp : (∀ T : Elem, V T) →ₗ[ℝ] (∀ T : Elem, V T))
    (gradT : ∀ T : Elem, V T →ₗ[ℝ] G T) (hT : Elem → ℝ) (k : ℕ) (C : ℝ)
    (seminorm : Elem → (∀ T : Elem, V T) → ℝ) : Prop :=
  0 ≤ C ∧
    ∀ (v : ∀ T : Elem, V T) (T : Elem),
      ‖(rtInterp v - v) T‖ + hT T * ‖gradT T ((rtInterp v - v) T)‖ ≤
        C * (hT T) ^ (k + 1) * seminorm T v

variable {rtInterp : (∀ T : Elem, V T) →ₗ[ℝ] (∀ T : Elem, V T)}
  {gradT : ∀ T : Elem, V T →ₗ[ℝ] G T} {hT : Elem → ℝ} {k : ℕ} {C : ℝ}
  {seminorm : Elem → (∀ T : Elem, V T) → ℝ}

theorem hasRTInterpolantApprox_def (rtInterp : (∀ T : Elem, V T) →ₗ[ℝ] (∀ T : Elem, V T))
    (gradT : ∀ T : Elem, V T →ₗ[ℝ] G T) (hT : Elem → ℝ) (k : ℕ) (C : ℝ)
    (seminorm : Elem → (∀ T : Elem, V T) → ℝ) :
    HasRTInterpolantApprox rtInterp gradT hT k C seminorm =
      (0 ≤ C ∧ ∀ (v : ∀ T : Elem, V T) (T : Elem),
        ‖(rtInterp v - v) T‖ + hT T * ‖gradT T ((rtInterp v - v) T)‖ ≤
          C * (hT T) ^ (k + 1) * seminorm T v) := rfl

@[grind =] theorem hasRTInterpolantApprox_iff :
    HasRTInterpolantApprox rtInterp gradT hT k C seminorm ↔
      0 ≤ C ∧ ∀ (v : ∀ T : Elem, V T) (T : Elem),
        ‖(rtInterp v - v) T‖ + hT T * ‖gradT T ((rtInterp v - v) T)‖ ≤
          C * (hT T) ^ (k + 1) * seminorm T v := Iff.rfl

theorem HasRTInterpolantApprox.norm_sub_le
    (hApprox : HasRTInterpolantApprox rtInterp gradT hT k C seminorm)
    (v : ∀ T : Elem, V T) {T : Elem} (hh : 0 ≤ hT T) :
    ‖(rtInterp v - v) T‖ ≤ C * (hT T) ^ (k + 1) * seminorm T v := by
  linarith [hApprox.2 v T, mul_nonneg hh (norm_nonneg (gradT T ((rtInterp v - v) T)))]

theorem HasRTInterpolantApprox.grad_norm_sub_le
    (hApprox : HasRTInterpolantApprox rtInterp gradT hT k C seminorm)
    (v : ∀ T : Elem, V T) {T : Elem} (hh : 0 < hT T) :
    ‖gradT T ((rtInterp v - v) T)‖ ≤ C * (hT T) ^ k * seminorm T v := by
  refine le_of_mul_le_mul_left ?_ hh
  have hpow : C * (hT T) ^ (k + 1) * seminorm T v = hT T * (C * (hT T) ^ k * seminorm T v) := by
    rw [pow_succ]; ring
  linarith [hApprox.2 v T, norm_nonneg ((rtInterp v - v) T)]

/-- Scaled squared interpolation error bound on an element `T`:
`h_T⁻¹ ‖v - Π v‖_T² + h_T ‖∇(v - Π v)‖_T² ≤ C² h_T^{2k+1} |v|_{k+1,T}²`. -/
theorem HasRTInterpolantApprox.scaled_sq_le
    (hApprox : HasRTInterpolantApprox rtInterp gradT hT k C seminorm)
    (v : ∀ T : Elem, V T) {T : Elem} (hh : 0 < hT T) :
    (hT T)⁻¹ * ‖(v - rtInterp v) T‖ ^ 2 + hT T * ‖gradT T ((v - rtInterp v) T)‖ ^ 2 ≤
      C ^ 2 * (hT T) ^ (2 * k + 1) * (seminorm T v) ^ 2 := by
  have hb := hApprox.2 v T
  rw [show ‖(v - rtInterp v) T‖ = ‖(rtInterp v - v) T‖ by
        rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev],
    show ‖gradT T ((v - rtInterp v) T)‖ = ‖gradT T ((rtInterp v - v) T)‖ by
        rw [show (v - rtInterp v) T = -((rtInterp v - v) T) by simp [neg_sub], map_neg, norm_neg]]
  have hsq : ‖(rtInterp v - v) T‖ ^ 2 + (hT T * ‖gradT T ((rtInterp v - v) T)‖) ^ 2 ≤
      (C * (hT T) ^ (k + 1) * seminorm T v) ^ 2 := by
    nlinarith [norm_nonneg ((rtInterp v - v) T),
      mul_nonneg hh.le (norm_nonneg (gradT T ((rtInterp v - v) T)))]
  have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hh.le)
  have hlhs : (hT T)⁻¹ * (‖(rtInterp v - v) T‖ ^ 2 + (hT T * ‖gradT T ((rtInterp v - v) T)‖) ^ 2) =
      (hT T)⁻¹ * ‖(rtInterp v - v) T‖ ^ 2 + hT T * ‖gradT T ((rtInterp v - v) T)‖ ^ 2 := by
    field_simp [hh.ne']
  have hrhs : (hT T)⁻¹ * (C * (hT T) ^ (k + 1) * seminorm T v) ^ 2 =
      C ^ 2 * (hT T) ^ (2 * k + 1) * (seminorm T v) ^ 2 := by
    have hpow : (hT T) ^ (2 * k + 1) * hT T = ((hT T) ^ (k + 1)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]; congr 1; omega
    field_simp [hh.ne']; rw [← hpow]; ring
  linarith

end GlobalRTInterpolant

/-! ### 5. Polynomial Inverse and Local Trace Inequalities -/

section InverseInequality

variable {H G : Type*} [NormedAddCommGroup H] [Module ℝ H] [NormedAddCommGroup G] [Module ℝ G]

/-- Local polynomial inverse inequality on an element `T` of diameter `hT > 0`:
`‖grad v‖ ≤ C h_T⁻¹ ‖v‖` for all `v ∈ Pk`. -/
def HasPolynomialInverseInequality (Pk : Submodule ℝ H) (grad : H →ₗ[ℝ] G) (hT C : ℝ) : Prop :=
  0 < hT ∧ 0 ≤ C ∧ ∀ v ∈ Pk, ‖grad v‖ ≤ C * hT⁻¹ * ‖v‖

variable {Pk : Submodule ℝ H} {grad : H →ₗ[ℝ] G} {hT C : ℝ}

theorem hasPolynomialInverseInequality_def (Pk : Submodule ℝ H) (grad : H →ₗ[ℝ] G) (hT C : ℝ) :
    HasPolynomialInverseInequality Pk grad hT C =
      (0 < hT ∧ 0 ≤ C ∧ ∀ v ∈ Pk, ‖grad v‖ ≤ C * hT⁻¹ * ‖v‖) := rfl

@[grind =] theorem hasPolynomialInverseInequality_iff :
    HasPolynomialInverseInequality Pk grad hT C ↔
      0 < hT ∧ 0 ≤ C ∧ ∀ v ∈ Pk, ‖grad v‖ ≤ C * hT⁻¹ * ‖v‖ := Iff.rfl

theorem HasPolynomialInverseInequality.pos_hT (h : HasPolynomialInverseInequality Pk grad hT C) :
    0 < hT := h.1

theorem HasPolynomialInverseInequality.nonneg_const
    (h : HasPolynomialInverseInequality Pk grad hT C) : 0 ≤ C := h.2.1

theorem HasPolynomialInverseInequality.bound (h : HasPolynomialInverseInequality Pk grad hT C)
    {v : H} (hv : v ∈ Pk) : ‖grad v‖ ≤ C * hT⁻¹ * ‖v‖ := h.2.2 v hv

theorem HasPolynomialInverseInequality.mul_hT_le
    (h : HasPolynomialInverseInequality Pk grad hT C) {v : H} (hv : v ∈ Pk) :
    hT * ‖grad v‖ ≤ C * ‖v‖ := by
  have hb := mul_le_mul_of_nonneg_left (h.bound hv) h.pos_hT.le
  have hcancel : hT * (C * hT⁻¹ * ‖v‖) = C * ‖v‖ := by field_simp [h.pos_hT.ne']
  linarith

theorem HasPolynomialInverseInequality.sqrt_hT_mul_le
    (h : HasPolynomialInverseInequality Pk grad hT C) {v : H} (hv : v ∈ Pk) :
    Real.sqrt hT * ‖grad v‖ ≤ C * (Real.sqrt hT)⁻¹ * ‖v‖ := by
  have hb := mul_le_mul_of_nonneg_left (h.bound hv) (Real.sqrt_nonneg hT)
  have hsqrt_pos : 0 < Real.sqrt hT := Real.sqrt_pos.mpr h.pos_hT
  have hcancel : Real.sqrt hT * (C * hT⁻¹ * ‖v‖) = C * (Real.sqrt hT)⁻¹ * ‖v‖ := by
    field_simp [h.pos_hT.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt h.pos_hT.le]; ring
  linarith

end InverseInequality

section LocalTraceInequality

variable {H G B : Type*} [NormedAddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup G] [Module ℝ G] [NormedAddCommGroup B] [Module ℝ B]

/-- Local trace inequality on an element `T` of diameter `hT > 0`:
`‖trace v‖ ≤ C (h_T^{-1/2} ‖v‖ + h_T^{1/2} ‖grad v‖)` for all `v : H`. -/
def HasLocalTraceSqrtInequality (grad : H →ₗ[ℝ] G) (trace : H →ₗ[ℝ] B) (hT C : ℝ) : Prop :=
  0 < hT ∧ 0 ≤ C ∧
    ∀ v : H, ‖trace v‖ ≤ C * ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖)

variable {grad : H →ₗ[ℝ] G} {trace : H →ₗ[ℝ] B} {hT C : ℝ}

theorem hasLocalTraceSqrtInequality_def (grad : H →ₗ[ℝ] G) (trace : H →ₗ[ℝ] B) (hT C : ℝ) :
    HasLocalTraceSqrtInequality grad trace hT C =
      (0 < hT ∧ 0 ≤ C ∧
        ∀ v : H, ‖trace v‖ ≤ C * ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖)) := rfl

@[grind =] theorem hasLocalTraceSqrtInequality_iff :
    HasLocalTraceSqrtInequality grad trace hT C ↔
      0 < hT ∧ 0 ≤ C ∧
        ∀ v : H, ‖trace v‖ ≤ C * ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖) := Iff.rfl

theorem HasLocalTraceSqrtInequality.pos_hT (h : HasLocalTraceSqrtInequality grad trace hT C) :
    0 < hT := h.1

theorem HasLocalTraceSqrtInequality.nonneg_const (h : HasLocalTraceSqrtInequality grad trace hT C) :
    0 ≤ C := h.2.1

theorem HasLocalTraceSqrtInequality.bound (h : HasLocalTraceSqrtInequality grad trace hT C)
    (v : H) : ‖trace v‖ ≤ C * ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖) := h.2.2 v

/-- Squared local trace inequality: `‖trace v‖² ≤ 2 C² (h_T⁻¹ ‖v‖² + h_T ‖grad v‖²)`. -/
theorem HasLocalTraceSqrtInequality.norm_sq_le (h : HasLocalTraceSqrtInequality grad trace hT C)
    (v : H) : ‖trace v‖ ^ 2 ≤ 2 * C ^ 2 * (hT⁻¹ * ‖v‖ ^ 2 + hT * ‖grad v‖ ^ 2) := by
  have hb := h.bound v
  have hsq : ‖trace v‖ ^ 2 ≤ C ^ 2 * ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖) ^ 2 := by
    have h1 : ‖trace v‖ ^ 2 ≤ (C * ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖)) ^ 2 := by
      nlinarith [norm_nonneg (trace v)]
    linarith [mul_pow C ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖) 2]
  have h2ab : ((Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖) ^ 2 ≤
      2 * (hT⁻¹ * ‖v‖ ^ 2 + hT * ‖grad v‖ ^ 2) := by
    rw [show hT⁻¹ * ‖v‖ ^ 2 = ((Real.sqrt hT)⁻¹ * ‖v‖) ^ 2 by
          rw [mul_pow, inv_pow, Real.sq_sqrt h.pos_hT.le],
      show hT * ‖grad v‖ ^ 2 = (Real.sqrt hT * ‖grad v‖) ^ 2 by
          rw [mul_pow, Real.sq_sqrt h.pos_hT.le]]
    nlinarith [sq_nonneg ((Real.sqrt hT)⁻¹ * ‖v‖ - Real.sqrt hT * ‖grad v‖)]
  linarith [mul_le_mul_of_nonneg_left h2ab (sq_nonneg C)]

/-- Discrete trace inequality on polynomial subspaces: combining `HasLocalTraceSqrtInequality`
with `HasPolynomialInverseInequality` yields `‖trace v‖ ≤ C_tr (1 + C_inv) h_T^{-1/2} ‖v‖`. -/
theorem HasLocalTraceSqrtInequality.norm_le_of_inverse {Pk : Submodule ℝ H} {C_tr C_inv : ℝ}
    (hTr : HasLocalTraceSqrtInequality grad trace hT C_tr)
    (hInv : HasPolynomialInverseInequality Pk grad hT C_inv) {v : H} (hv : v ∈ Pk) :
    ‖trace v‖ ≤ C_tr * (1 + C_inv) * (Real.sqrt hT)⁻¹ * ‖v‖ := by
  have hcomb : (Real.sqrt hT)⁻¹ * ‖v‖ + Real.sqrt hT * ‖grad v‖ ≤
      (1 + C_inv) * (Real.sqrt hT)⁻¹ * ‖v‖ := by linarith [hInv.sqrt_hT_mul_le hv]
  linarith [hTr.bound v, mul_le_mul_of_nonneg_left hcomb hTr.nonneg_const]

end LocalTraceInequality

/-! ### 6. Concrete Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private noncomputable def coordProj0 :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private noncomputable def firstAxisSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap

private lemma isLocalL2Proj_coordProj0 : IsLocalL2Proj firstAxisSubmodule coordProj0 := by
  refine ⟨fun q ↦ ?_, fun q r hr ↦ ?_⟩
  · change coordProj0 q 1 = 0; simp [coordProj0]
  · have hr1 : r 1 = 0 := hr; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [coordProj0, dotProduct, Fin.sum_univ_two, hr1, Matrix.vecHead]

private noncomputable def basisVec0 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]

private lemma norm_basisVec0 : ‖basisVec0‖ = 1 := by
  have hsq : ‖basisVec0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [basisVec0, Fin.sum_univ_two]
  nlinarith [norm_nonneg basisVec0]

/-- Non-vacuity and non-tautology witness for `IsLocalL2Proj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isLocalL2Proj_and_not :
    ∃ (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (P Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      S ≠ ⊥ ∧ S ≠ ⊤ ∧ IsLocalL2Proj S P ∧ ¬ IsLocalL2Proj S Q := by
  refine ⟨firstAxisSubmodule, coordProj0, (2 : ℝ) • LinearMap.id, ?_, ?_,
    isLocalL2Proj_coordProj0, fun h ↦ ?_⟩
  · intro hbot
    have hmem : basisVec0 ∈ firstAxisSubmodule := by change basisVec0 1 = 0; simp [basisVec0]
    rw [hbot, Submodule.mem_bot] at hmem
    linarith [norm_basisVec0, show ‖basisVec0‖ = 0 by rw [hmem, norm_zero]]
  · intro htop
    let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    have hmem : e1 1 = 0 := show e1 ∈ firstAxisSubmodule by rw [htop]; trivial
    simp [e1] at hmem
  · have hmem : basisVec0 ∈ firstAxisSubmodule := by change basisVec0 1 = 0; simp [basisVec0]
    have h0 : (2 : ℝ) * 1 = 1 := by
      simpa [basisVec0] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (h.apply_eq_self hmem)
    linarith

/-- Concrete witness for `IsRTInterpolantOnElement` and the commuting diagram
`div (\boldsymbol{\Pi} v) = P_k (div v)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isRTInterpolantOnElement_commuting_witness :
    ∃ (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (divOp P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (v pi_v : EuclideanSpace ℝ (Fin 2)),
      IsLocalL2Proj S P ∧
      IsRTInterpolantOnElement S ⊥ (fun _ : Unit ↦ S) (fun _ ↦ LinearMap.id) v pi_v ∧
      divOp pi_v = P (divOp v) ∧ pi_v ≠ 0 := by
  refine ⟨firstAxisSubmodule, LinearMap.id, coordProj0, basisVec0, basisVec0,
    isLocalL2Proj_coordProj0,
    ⟨by change basisVec0 1 = 0; simp [basisVec0], fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
    by ext i; fin_cases i <;> simp [coordProj0, basisVec0], fun h ↦ ?_⟩
  linarith [norm_basisVec0, show ‖basisVec0‖ = 0 by rw [h, norm_zero]]

/-- Non-vacuity and non-tautology witness for `HasPolynomialInverseInequality` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_hasPolynomialInverseInequality_and_not :
    HasPolynomialInverseInequality (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 1 ∧
    ¬ HasPolynomialInverseInequality (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      ((2 : ℝ) • LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 1 := by
  refine ⟨⟨zero_lt_one, zero_le_one, fun _ _ ↦ by simp⟩, fun h ↦ ?_⟩
  have hb := h.bound (v := basisVec0) trivial
  simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), inv_one, mul_one, norm_basisVec0] at hb
  linarith

/-- Non-vacuity and non-tautology witness for `HasLocalTraceSqrtInequality` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_hasLocalTraceSqrtInequality_and_not :
    HasLocalTraceSqrtInequality
      (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 1 ∧
    ¬ HasLocalTraceSqrtInequality
      (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      ((2 : ℝ) • LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 1 := by
  refine ⟨⟨zero_lt_one, zero_le_one, fun _ ↦ by simp⟩, fun h ↦ ?_⟩
  have hb := h.bound basisVec0
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, norm_zero, mul_zero,
    add_zero, Real.sqrt_one, inv_one, one_mul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_basisVec0] at hb
  linarith

end Witnesses

end FiniteElement
