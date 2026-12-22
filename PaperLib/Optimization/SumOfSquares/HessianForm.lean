module

public import PaperLib.Optimization.SumOfSquares.Biquadratic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Formal Hessian Forms, Convexity–SOS Equivalence, and Cone Closedness

This module develops the formal Hessian form `h_p(X, Y) = Yᵀ (∇² p)(X) Y` and proves the main
equivalence and closedness theorems linking polynomial convexity, SOS-convexity, and bidegree SOS:

1. **Formal Hessian form and Euler–quartic theory**: `hessianForm p`, linearity
   (`hessianFormLinearMap`), bidegree `(d - 2, 2)` for homogeneous `p` of degree `d ≥ 2`, Euler's
   Hessian identity `diagonalRestrictAlgHom σ R (hessianForm p) = (d * (d - 1)) • p`, quartic
   factor-swap symmetry `factorSwapAlgEquiv_hessianForm_of_isHomogeneous_four`, and the
   `K`-linear isomorphism `hessianQuarticEquiv` (`homogeneousSubmodule σ K 4 ≃ₗ[K]
   hessianQuarticSubmodule σ K`) when `(12 : K) ≠ 0`, giving dimension `15` for `σ = Fin 3`.
2. **Convexity and SOS-convexity via `hessianForm`**: global convexity iff
   `0 ≤ eval (Sum.elim x y) (hessianForm p)` (`convexOn_iff_forall_eval_hessianForm_nonneg`, plus
   unit-sphere reduction `convexOn_iff_forall_eval_hessianForm_nonneg_sphere`), and
   `IsSOSConvex p ↔ IsSumSq (hessianForm p)` (`isSOSConvex_iff_isSumSq_hessianForm`, specializing
   to `IsBidegreeSOS m 1 (hessianForm p)` in degree `2 * m + 2`).
3. **Closedness and cone structure**: `convexFormCone` (`𝒞_d`), `sosConvexFormCone` (`𝒮_d`),
   inclusion `𝒮_d ≤ 𝒞_d`, and Carathéodory–compactness closedness of `bidegreeSOSCone`,
   `convexFormCone`, and `sosConvexFormCone` in any Hausdorff real TVS topology (and specifically in
   `moduleTopology`).
4. **Homogeneous nonnegativity/SOS consequences and witnesses**: nonnegativity and SOS membership
   for homogeneous convex/SOS-convex forms of degree `d ≥ 2`, odd-degree vanishing for `d ≥ 3`,
   sharpness counterexamples at `d = 0` (`-1`) and `d = 1` (`X i₀`), and a `Fin 2` quartic
   witness (`X 0 ^ 4 + X 1 ^ 4`).

## Main declarations

* `Optimization.SumOfSquares.hessianForm`, `Optimization.SumOfSquares.hessianFormLinearMap`,
  `Optimization.SumOfSquares.isBihomogeneous_hessianForm_of_isHomogeneous`,
  `Optimization.SumOfSquares.diagonalRestrictAlgHom_hessianForm`,
  `Optimization.SumOfSquares.eval_hessianForm_diag`,
  `Optimization.SumOfSquares.factorSwapAlgEquiv_hessianForm_of_isHomogeneous_four`,
  `Optimization.SumOfSquares.hessianQuarticSubmodule`,
  `Optimization.SumOfSquares.hessianQuarticEquiv`,
  `Optimization.SumOfSquares.finrank_hessianQuarticSubmodule`,
  `Optimization.SumOfSquares.finrank_hessianQuarticSubmodule_fin_three`.
* `Optimization.SumOfSquares.convexOn_iff_forall_eval_hessianForm_nonneg`,
  `Optimization.SumOfSquares.convexOn_iff_forall_posSemidef_hessianMatrix_eval`,
  `Optimization.SumOfSquares.convexOn_iff_forall_eval_hessianForm_nonneg_sphere`,
  `Optimization.SumOfSquares.isSOSConvex_iff_isSumSq_hessianForm`,
  `Optimization.SumOfSquares.isSOSConvex_iff_isBidegreeSOS_hessianForm`,
  `Optimization.SumOfSquares.convexFormCone`, `Optimization.SumOfSquares.sosConvexFormCone`,
  `Optimization.SumOfSquares.sosConvexFormCone_le_convexFormCone`.
* `Optimization.SumOfSquares.isClosed_bidegreeSOSCone`,
  `Optimization.SumOfSquares.isClosed_convexFormCone`,
  `Optimization.SumOfSquares.isClosed_sosConvexFormCone`,
  `Optimization.SumOfSquares.isClosed_bidegreeSOSCone_moduleTopology`,
  `Optimization.SumOfSquares.isClosed_convexFormCone_moduleTopology`,
  `Optimization.SumOfSquares.isClosed_sosConvexFormCone_moduleTopology`.
* `Optimization.SumOfSquares.eval_nonneg_of_isHomogeneous_of_convexOn`,
  `Optimization.SumOfSquares.eq_zero_of_isHomogeneous_odd_of_convexOn`,
  `Optimization.SumOfSquares.isSumSq_of_isHomogeneous_of_isSOSConvex`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_of_isHomogeneous_even_of_isSOSConvex`,
  `Optimization.SumOfSquares.degree_zero_convex_not_nonneg_not_isSumSq`,
  `Optimization.SumOfSquares.degree_one_convex_not_nonneg_not_isSumSq`,
  `Optimization.SumOfSquares.fin_two_quartic_hessianForm_witness`.

## References

* Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo, *Convex Ternary Quartics Are
  SOS-Convex*, arXiv:2404.14440 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Part 1: Formal Hessian form, Euler identity, and quartic symmetry -/

section FormalHessianForm

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The *formal Hessian form* `h_p(X, Y) := ∑ i j, (∂ᵢ ∂ⱼ p)(X) * Yᵢ * Yⱼ` in
`MvPolynomial (σ ⊕ σ) R`. -/
noncomputable def hessianForm (p : MvPolynomial σ R) : MvPolynomial (σ ⊕ σ) R :=
  ∑ i : σ, ∑ j : σ, (pderiv i (pderiv j p)).rename Sum.inl * X (Sum.inr i) * X (Sum.inr j)

/-- Definitional formula for `Optimization.SumOfSquares.hessianForm`. -/
theorem hessianForm_def (p : MvPolynomial σ R) :
    hessianForm p =
      ∑ i : σ, ∑ j : σ, (pderiv i (pderiv j p)).rename Sum.inl * X (Sum.inr i) * X (Sum.inr j) :=
  rfl

/-- Pointwise evaluation of `hessianForm p` at `(x, y)`. -/
@[simp, grind =]
theorem eval_hessianForm (p : MvPolynomial σ R) (x y : σ → R) :
    eval (Sum.elim x y) (hessianForm p) =
      ∑ i : σ, ∑ j : σ, eval x (pderiv i (pderiv j p)) * y i * y j := by
  simp [hessianForm_def, eval_rename, Function.comp_def]

/-- Over `ℝ`, `eval (Sum.elim x y) (hessianForm p)` equals
`y ⬝ᵥ (hessianMatrix p).map (eval x) *ᵥ y`. -/
theorem eval_hessianForm_eq_dotProduct_mulVec (p : MvPolynomial σ ℝ) (x y : σ → ℝ) :
    eval (Sum.elim x y) (hessianForm p) =
      dotProduct y (((hessianMatrix p).map (eval x)) *ᵥ y) := by
  simp only [eval_hessianForm, dotProduct, Matrix.mulVec, Matrix.map_apply,
    hessianMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm]; ring

@[simp] theorem hessianForm_zero : hessianForm (0 : MvPolynomial σ R) = 0 := by
  simp [hessianForm_def]

@[simp] theorem hessianForm_C (c : R) : hessianForm (C c : MvPolynomial σ R) = 0 := by
  simp [hessianForm_def]

@[simp] theorem hessianForm_X (k : σ) : hessianForm (X k : MvPolynomial σ R) = 0 := by
  classical
  simp only [hessianForm_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [pderiv_X_of_ne hkj]

@[simp] theorem hessianForm_add (p q : MvPolynomial σ R) :
    hessianForm (p + q) = hessianForm p + hessianForm q := by
  simp only [hessianForm_def, map_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem hessianForm_smul (c : R) (p : MvPolynomial σ R) :
    hessianForm (c • p) = c • hessianForm p := by
  simp_rw [hessianForm_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, ← smul_eq_C_mul, map_smul,
    smul_mul_assoc, smul_mul_assoc]

@[simp] theorem hessianForm_sub {S : Type*} [CommRing S] (p q : MvPolynomial σ S) :
    hessianForm (p - q) = hessianForm p - hessianForm q := by
  simp only [hessianForm_def, map_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem hessianForm_neg {S : Type*} [CommRing S] (p : MvPolynomial σ S) :
    hessianForm (-p) = -hessianForm p := by
  simp only [hessianForm_def, map_neg, neg_mul, Finset.sum_neg_distrib]

theorem hessianForm_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ R) :
    hessianForm (∑ k ∈ s, f k) = ∑ k ∈ s, hessianForm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hessianForm_add, ih, Finset.sum_insert ha]

theorem hessianForm_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (hessianForm p) = hessianForm (MvPolynomial.map φ p) := by
  simp only [hessianForm_def, map_sum, map_mul, map_rename, map_X, pderiv_map]

variable (σ R)

/-- `hessianForm` as an `R`-linear map `MvPolynomial σ R →ₗ[R] MvPolynomial (σ ⊕ σ) R`. -/
noncomputable def hessianFormLinearMap : MvPolynomial σ R →ₗ[R] MvPolynomial (σ ⊕ σ) R where
  toFun := hessianForm
  map_add' := hessianForm_add
  map_smul' := hessianForm_smul

variable {σ R}

@[simp, grind =]
theorem hessianFormLinearMap_apply (p : MvPolynomial σ R) :
    hessianFormLinearMap σ R p = hessianForm p := rfl

omit [Fintype σ] in
private lemma isBihomogeneous_rename_inl {d : ℕ} {q : MvPolynomial σ R}
    (hq : q.IsWeightedHomogeneous (1 : σ → ℕ) d) :
    IsBihomogeneous d 0 (q.rename (Sum.inl : σ → σ ⊕ σ)) := by
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isBihomogeneous_zero d 0
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | monomial e r he =>
    rw [rename_monomial]
    have h := isBihomogeneous_monomial (σ := σ) (ρ := σ) (e.mapDomain Sum.inl) r
    have hl : degLeft (e.mapDomain (Sum.inl : σ → σ ⊕ σ)) = d := by
      rw [degLeft_def, Finsupp.sum_mapDomain_index
        (fun a ↦ by rcases a with _ | _ <;> simp)
        (fun a _ _ ↦ by rcases a with _ | _ <;> simp)]
      simpa [Finsupp.weight_apply] using he
    have hr : degRight (e.mapDomain (Sum.inl : σ → σ ⊕ σ)) = 0 := by
      rw [degRight_def, Finsupp.sum_mapDomain_index
        (fun a ↦ by rcases a with _ | _ <;> simp)
        (fun a _ _ ↦ by rcases a with _ | _ <;> simp)]
      simp
    rwa [hl, hr] at h

theorem hessianForm_eq_zero_of_isHomogeneous_zero {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous 0) : hessianForm p = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp, hessianForm_C]

theorem hessianForm_eq_zero_of_isHomogeneous_one {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous 1) : hessianForm p = 0 := by
  have hp1 : p ∈ MvPolynomial.homogeneousSubmodule σ R 1 := hp
  rw [homogeneousSubmodule_one_eq_span_X] at hp1
  clear hp
  induction hp1 using Submodule.span_induction with
  | mem _ hx => obtain ⟨k, rfl⟩ := hx; exact hessianForm_X k
  | zero => exact hessianForm_zero
  | add _ _ _ _ hx hy => rw [hessianForm_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [hessianForm_smul, hx, smul_zero]

/-- If `p` is homogeneous of degree `d ≥ 2`, then `hessianForm p` has bidegree `(d - 2, 2)`. -/
theorem isBihomogeneous_hessianForm_of_isHomogeneous {d : ℕ} (hd : 2 ≤ d)
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    IsBihomogeneous (d - 2) 2 (hessianForm p) := by
  rw [hessianForm_def]
  refine IsBihomogeneous.sum _ _ fun i _ ↦ IsBihomogeneous.sum _ _ fun j _ ↦ ?_
  have h1 : (pderiv i (pderiv j p)).IsHomogeneous (d - 2) := by
    have := (hp.pderiv (i := j)).pderiv (i := i)
    rwa [show d - 1 - 1 = d - 2 by omega] at this
  simpa using ((isBihomogeneous_rename_inl h1).mul
    (isBihomogeneous_X_inr i)).mul (isBihomogeneous_X_inr j)

theorem isBihomogeneous_hessianForm_add_two {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous (m + 2)) : IsBihomogeneous m 2 (hessianForm p) := by
  simpa using isBihomogeneous_hessianForm_of_isHomogeneous (by omega) hp

/-- **Euler's Hessian Identity**: `diagonalRestrictAlgHom σ R (hessianForm p) = (d * (d - 1)) • p`.
-/
theorem diagonalRestrictAlgHom_hessianForm {d : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) :
    diagonalRestrictAlgHom σ R (hessianForm p) = (d * (d - 1)) • p := by
  have hmap : diagonalRestrictAlgHom σ R (hessianForm p) =
      ∑ i : σ, X i * ∑ j : σ, X j * pderiv j (pderiv i p) := by
    simp only [hessianForm_def, map_sum, map_mul, diagonalRestrictAlgHom_rename_inl,
      diagonalRestrictAlgHom_X_inr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmap]
  have hinner : ∀ i : σ, ∑ j : σ, X j * pderiv j (pderiv i p) = (d - 1) • pderiv i p :=
    fun i ↦ (hp.pderiv (i := i)).sum_X_mul_pderiv
  simp_rw [hinner, mul_smul_comm, ← Finset.smul_sum, hp.sum_X_mul_pderiv, smul_smul,
    mul_comm d (d - 1)]

theorem eval_hessianForm_diag {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (x : σ → R) :
    eval (Sum.elim x x) (hessianForm p) = ((d * (d - 1) : ℕ) : R) * eval x p := by
  rw [← eval_diagonalRestrictAlgHom, diagonalRestrictAlgHom_hessianForm hp, nsmul_eq_mul,
    map_mul, map_natCast]

private lemma factorSwapAlgEquiv_hessianForm_nat {p : MvPolynomial σ ℕ}
    (hp : p.IsHomogeneous 4) :
    factorSwapAlgEquiv σ ℕ (hessianForm p) = hessianForm p := by
  have h4 : ∀ i j k l : σ,
      pderiv k (pderiv l (pderiv i (pderiv j p))) =
        pderiv i (pderiv j (pderiv k (pderiv l p))) := fun i j k l ↦ by
    calc pderiv k (pderiv l (pderiv i (pderiv j p)))
        = pderiv k (pderiv i (pderiv l (pderiv j p))) := by rw [pderiv_comm l i]
      _ = pderiv i (pderiv k (pderiv l (pderiv j p))) := by rw [pderiv_comm k i]
      _ = pderiv i (pderiv k (pderiv j (pderiv l p))) := by rw [pderiv_comm l j]
      _ = pderiv i (pderiv j (pderiv k (pderiv l p))) := by rw [pderiv_comm k j]
  have hq : ∀ i j : σ, (2 : ℕ) • pderiv i (pderiv j p) =
      ∑ k : σ, ∑ l : σ, pderiv k (pderiv l (pderiv i (pderiv j p))) * X k * X l := fun i j ↦ by
    have heul := diagonalRestrictAlgHom_hessianForm ((hp.pderiv (i := j)).pderiv (i := i))
    simpa [hessianForm_def, diagonalRestrictAlgHom_rename_inl, diagonalRestrictAlgHom_X_inr] using
      heul.symm
  have expand : (2 : ℕ) • hessianForm p =
      ∑ i : σ, ∑ j : σ, ∑ k : σ, ∑ l : σ,
        (pderiv k (pderiv l (pderiv i (pderiv j p)))).rename Sum.inl *
          X (Sum.inl k) * X (Sum.inl l) * X (Sum.inr i) * X (Sum.inr j) := by
    simp only [hessianForm_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← map_nsmul, hq i j, map_sum]
    simp_rw [Finset.sum_mul, map_sum, map_mul, rename_X]
    simp_rw [Finset.sum_mul]
  have hconst : ∀ i j k l : σ,
      ∃ c : ℕ, pderiv k (pderiv l (pderiv i (pderiv j p))) = C c := fun i j k l ↦
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hp.pderiv.pderiv.pderiv.pderiv)⟩
  have hswap_term : ∀ i j k l : σ,
      factorSwapAlgEquiv σ ℕ
        ((pderiv k (pderiv l (pderiv i (pderiv j p)))).rename Sum.inl *
          X (Sum.inl k) * X (Sum.inl l) * X (Sum.inr i) * X (Sum.inr j)) =
        (pderiv i (pderiv j (pderiv k (pderiv l p)))).rename Sum.inl *
          X (Sum.inl i) * X (Sum.inl j) * X (Sum.inr k) * X (Sum.inr l) := fun i j k l ↦ by
    obtain ⟨c, hc⟩ := hconst i j k l
    have hc' : pderiv i (pderiv j (pderiv k (pderiv l p))) = C c := by rw [← h4]; exact hc
    have hfC : factorSwapAlgEquiv σ ℕ (C c) = C c := by
      change (MvPolynomial.renameEquiv ℕ (Equiv.sumComm σ σ)) (C c) = C c
      simp
    simp only [map_mul, factorSwapAlgEquiv_X_inl, factorSwapAlgEquiv_X_inr, hc, hc', rename_C,
      hfC]
    ring
  have h2n : (2 : ℕ) • factorSwapAlgEquiv σ ℕ (hessianForm p) = (2 : ℕ) • hessianForm p := by
    rw [← map_nsmul, expand, map_sum]
    simp_rw [map_sum, hswap_term]
    let S : σ × σ → σ × σ → MvPolynomial (σ ⊕ σ) ℕ := fun u v ↦
      (pderiv u.1 (pderiv u.2 (pderiv v.1 (pderiv v.2 p)))).rename Sum.inl *
        X (Sum.inl u.1) * X (Sum.inl u.2) * X (Sum.inr v.1) * X (Sum.inr v.2)
    have hL : ∑ i : σ, ∑ j : σ, ∑ k : σ, ∑ l : σ,
        (pderiv i (pderiv j (pderiv k (pderiv l p)))).rename Sum.inl *
          X (Sum.inl i) * X (Sum.inl j) * X (Sum.inr k) * X (Sum.inr l) =
        ∑ u : σ × σ, ∑ v : σ × σ, S u v := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Fintype.sum_prod_type']
    have hR : ∑ i : σ, ∑ j : σ, ∑ k : σ, ∑ l : σ,
        (pderiv k (pderiv l (pderiv i (pderiv j p)))).rename Sum.inl *
          X (Sum.inl k) * X (Sum.inl l) * X (Sum.inr i) * X (Sum.inr j) =
        ∑ u : σ × σ, ∑ v : σ × σ, S v u := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Fintype.sum_prod_type']
    rw [hL, hR, Finset.sum_comm]
  ext e
  rw [two_nsmul, two_nsmul] at h2n
  have hc := congrArg (fun q : MvPolynomial (σ ⊕ σ) ℕ ↦ q.coeff e) h2n
  change (factorSwapAlgEquiv σ ℕ (hessianForm p)).coeff e +
      (factorSwapAlgEquiv σ ℕ (hessianForm p)).coeff e =
    (hessianForm p).coeff e + (hessianForm p).coeff e at hc
  omega

/-- **Quartic Symmetry**: for `p.IsHomogeneous 4`, `hessianForm p ∈ symBiquadraticSubmodule σ R`.
-/
theorem factorSwapAlgEquiv_hessianForm_of_isHomogeneous_four {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous 4) :
    factorSwapAlgEquiv σ R (hessianForm p) = hessianForm p := by
  have hp' : p.IsWeightedHomogeneous (1 : σ → ℕ) 4 := hp
  clear hp
  induction hp' using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [hessianForm_add, map_add, ih₁, ih₂]
  | monomial d r hd =>
    have hmon : monomial d r = r • MvPolynomial.map (Nat.castRingHom R) (monomial d (1 : ℕ)) := by
      rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
    have hm4 : (monomial d (1 : ℕ) : MvPolynomial σ ℕ).IsHomogeneous 4 :=
      isWeightedHomogeneous_monomial 1 d 1 hd
    rw [hmon, hessianForm_smul, map_smul, ← hessianForm_map, ← map_factorSwapAlgEquiv,
      factorSwapAlgEquiv_hessianForm_nat hm4]

theorem hessianForm_mem_symBiquadraticSubmodule {p : MvPolynomial σ R} (hp : p.IsHomogeneous 4) :
    hessianForm p ∈ symBiquadraticSubmodule σ R := by
  rw [mem_symBihomogeneousSubmodule_iff, isSymBihomogeneous_iff]
  exact ⟨isBihomogeneous_hessianForm_of_isHomogeneous (by norm_num) hp,
    factorSwapAlgEquiv_hessianForm_of_isHomogeneous_four hp⟩

variable (σ R)

/-- The `R`-submodule `ℋ_{σ, 4}(R)` of Hessian biquadratic forms of quartics. -/
noncomputable def hessianQuarticSubmodule : Submodule R (MvPolynomial (σ ⊕ σ) R) :=
  Submodule.map (hessianFormLinearMap σ R) (MvPolynomial.homogeneousSubmodule σ R 4)

variable {σ R}

@[simp, grind =]
theorem mem_hessianQuarticSubmodule_iff (h : MvPolynomial (σ ⊕ σ) R) :
    h ∈ hessianQuarticSubmodule σ R ↔ ∃ p ∈ MvPolynomial.homogeneousSubmodule σ R 4,
      hessianForm p = h :=
  Iff.rfl

theorem hessianQuarticSubmodule_le_symBiquadraticSubmodule :
    hessianQuarticSubmodule σ R ≤ symBiquadraticSubmodule σ R := by
  rintro h ⟨p, hp, rfl⟩; exact hessianForm_mem_symBiquadraticSubmodule hp

/-- Over any field `K` with `(12 : K) ≠ 0`, `p ↦ hessianForm p` is a `K`-linear equivalence
`homogeneousSubmodule σ K 4 ≃ₗ[K] hessianQuarticSubmodule σ K`. -/
noncomputable def hessianQuarticEquiv (K : Type*) [Field K] (h12 : (12 : K) ≠ 0) :
    MvPolynomial.homogeneousSubmodule σ K 4 ≃ₗ[K] hessianQuarticSubmodule σ K where
  toFun p := ⟨hessianForm p.val, ⟨p.val, p.property, rfl⟩⟩
  map_add' p q := Subtype.ext (hessianForm_add p.val q.val)
  map_smul' c p := Subtype.ext (hessianForm_smul c p.val)
  invFun h := ⟨(12 : K)⁻¹ • diagonalRestrictAlgHom σ K h.val, by
    obtain ⟨p, hp, hph⟩ := h.property
    rw [hessianFormLinearMap_apply] at hph
    rw [← hph, diagonalRestrictAlgHom_hessianForm hp, ← Nat.cast_smul_eq_nsmul K]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hp)⟩
  left_inv p := by
    ext1; dsimp only
    rw [diagonalRestrictAlgHom_hessianForm p.property, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      show ((4 * (4 - 1) : ℕ) : K) = 12 by norm_num, inv_mul_cancel₀ h12, one_smul]
  right_inv h := by
    ext1
    dsimp only
    obtain ⟨p, hp, hph⟩ := h.property
    rw [hessianFormLinearMap_apply] at hph
    have h12p : hessianForm ((4 * (4 - 1)) • p) = (12 : K) • hessianForm p := by
      rw [← Nat.cast_smul_eq_nsmul K (4 * (4 - 1)) p, hessianForm_smul]
      norm_num
    rw [← hph, diagonalRestrictAlgHom_hessianForm hp, hessianForm_smul, h12p, smul_smul,
      inv_mul_cancel₀ h12, one_smul]

theorem finrank_hessianQuarticSubmodule (K : Type*) [Field K] (h12 : (12 : K) ≠ 0) :
    Module.finrank K (hessianQuarticSubmodule σ K) = (Fintype.card σ + 3).choose 4 := by
  rw [← (hessianQuarticEquiv (σ := σ) K h12).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq]
  rfl

theorem finrank_hessianQuarticSubmodule_fin_three (K : Type*) [Field K] (h12 : (12 : K) ≠ 0) :
    Module.finrank K (hessianQuarticSubmodule (Fin 3) K) = 15 := by
  rw [finrank_hessianQuarticSubmodule K h12, Fintype.card_fin]; decide

end FormalHessianForm

/-! ### Part 2: Convexity and SOS-convexity via `hessianForm` -/

section ConvexityAndSOSConvexity

variable {σ : Type*}

private noncomputable def evalLinePoly (p : MvPolynomial σ ℝ) (x y : σ → ℝ) : Polynomial ℝ :=
  aeval (fun i : σ ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) p

private lemma eval_evalLinePoly (p : MvPolynomial σ ℝ) (x y : σ → ℝ) (t : ℝ) :
    (evalLinePoly p x y).eval t = eval (fun i ↦ x i + t * y i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalLinePoly]
  | add _ _ hp hq => simp only [evalLinePoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X _ i hp =>
    simp only [evalLinePoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, eval_X] at hp ⊢
    rw [hp]

private lemma derivative_evalLinePoly [Fintype σ] (p : MvPolynomial σ ℝ) (x y : σ → ℝ) :
    Polynomial.derivative (evalLinePoly p x y) =
      ∑ i : σ, evalLinePoly (pderiv i p) x y * Polynomial.C (y i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalLinePoly]
  | add _ _ hp hq =>
    simp only [evalLinePoly, map_add] at hp hq ⊢
    rw [hp, hq]
    simp only [add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hX : Polynomial.derivative (evalLinePoly (X j : MvPolynomial σ ℝ) x y) =
        Polynomial.C (y j) := by simp [evalLinePoly]
    rw [show evalLinePoly (p * X j) x y = evalLinePoly p x y * evalLinePoly (X j) x y from
      map_mul _ _ _, Polynomial.derivative_mul, hp, hX, Finset.sum_mul]
    have hterm : ∀ i : σ,
        evalLinePoly (pderiv i (p * X j)) x y * Polynomial.C (y i) =
          evalLinePoly (pderiv i p) x y * Polynomial.C (y i) * evalLinePoly (X j) x y +
            (if j = i then evalLinePoly p x y * Polynomial.C (y i) else 0) := fun i ↦ by
      rw [pderiv_mul]
      by_cases hj : j = i
      · subst hj; simp [evalLinePoly, map_add, map_mul]; ring
      · simp [evalLinePoly, hj, pderiv_X_of_ne hj, map_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    simp

private lemma derivative_derivative_evalLinePoly [Fintype σ] (p : MvPolynomial σ ℝ)
    (x y : σ → ℝ) (t : ℝ) :
    (Polynomial.derivative (Polynomial.derivative (evalLinePoly p x y))).eval t =
      eval (Sum.elim (fun i ↦ x i + t * y i) y) (hessianForm p) := by
  have hev_sum : ∀ f : σ → Polynomial ℝ,
      (∑ k : σ, f k).eval t = ∑ k : σ, (f k).eval t :=
    fun f ↦ map_sum (Polynomial.evalRingHom t) f Finset.univ
  rw [derivative_evalLinePoly, map_sum, hev_sum, eval_hessianForm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
    Polynomial.eval_mul, Polynomial.eval_C, derivative_evalLinePoly, hev_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_evalLinePoly, pderiv_comm]
  ring

private lemma polynomial_split_cubic (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3 * Q := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Qp, hQp⟩ := hp; obtain ⟨Qq, hQq⟩ := hq
    refine ⟨Qp + Qq, ?_⟩
    conv_lhs => rw [hQp, hQq]
    simp only [Polynomial.coeff_add, map_add]; ring
  | monomial n a =>
    rcases n with _ | _ | _ | k
    · exact ⟨0, by simp⟩
    · exact ⟨0, by rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp⟩
    · exact ⟨0, by rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp⟩
    · refine ⟨Polynomial.monomial k a, ?_⟩
      simp [Polynomial.X_pow_mul_monomial, Polynomial.coeff_monomial]

/-- Global convexity of `p : MvPolynomial σ ℝ` holds iff `0 ≤ eval (Sum.elim x y) (hessianForm p)`
for all `x, y : σ → ℝ`. -/
theorem convexOn_iff_forall_eval_hessianForm_nonneg [Fintype σ] (p : MvPolynomial σ ℝ) :
    ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p) ↔
      ∀ x y : σ → ℝ, 0 ≤ eval (Sum.elim x y) (hessianForm p) := by
  constructor
  · intro hp x y
    let P := evalLinePoly p x y
    have hline_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ P.eval t) := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
      simp only [P, eval_evalLinePoly]
      have hvec : (fun i ↦ x i + (a * s + b * t) * y i) =
          a • (fun i ↦ x i + s * y i) + b • (fun i ↦ x i + t * y i) := by
        ext i
        have hi : a * x i + b * x i = x i := by rw [← add_mul, hab, one_mul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      simpa only [smul_eq_mul, hvec] using hp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ (P.eval t - 2 * P.eval 0 + P.eval (-t)) / t ^ 2 :=
      fun t _ ↦ by
        have hmid := hline_conv.2 (Set.mem_univ t) (Set.mem_univ (-t))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [show (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (-t) = 0 by simp [smul_eq_mul]] at hmid
        simp only [smul_eq_mul] at hmid
        exact div_nonneg (by linarith) (sq_nonneg t)
    obtain ⟨Q, hQ⟩ := polynomial_split_cubic P
    have hderiv2 : (Polynomial.derivative (Polynomial.derivative P)).eval 0 = 2 * P.coeff 2 := by
      conv_lhs => rw [hQ]
      simp [mul_assoc]
      ring
    have hdiff : ∀ t : ℝ, t ≠ 0 →
        (P.eval t - 2 * P.eval 0 + P.eval (-t)) / t ^ 2 =
          2 * P.coeff 2 + t * (Q.eval t - Q.eval (-t)) := fun t ht ↦ by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      have hev : ∀ u : ℝ, P.eval u = P.coeff 0 + P.coeff 1 * u + P.coeff 2 * u ^ 2 +
          u ^ 3 * Q.eval u := fun u ↦ by
        conv_lhs => rw [hQ]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [hev t, hev 0, hev (-t)]
      field_simp [ht2]; ring
    have htend : Filter.Tendsto (fun t : ℝ ↦ (P.eval t - 2 * P.eval 0 + P.eval (-t)) / t ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * P.coeff 2)) := by
      have htend0 : Filter.Tendsto (fun t : ℝ ↦ 2 * P.coeff 2 + t * (Q.eval t - Q.eval (-t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * P.coeff 2)) := by
        have hq : Filter.Tendsto (fun t : ℝ ↦ 2 * P.coeff 2 + t * (Q.eval t - Q.eval (-t)))
            (nhds 0) (nhds (2 * P.coeff 2 + 0 * (Q.eval 0 - Q.eval (-0)))) :=
          (continuous_const.add (continuous_id.mul
            (Q.continuous.sub (Q.continuous.comp continuous_neg)))).continuousAt.tendsto
        simpa using hq.mono_left nhdsWithin_le_nhds
      exact htend0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hdiff t (ne_of_gt ht)).symm)
    have h0le := ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hnonneg)
    have hhess := derivative_derivative_evalLinePoly p x y 0
    rw [hderiv2] at hhess
    rw [hhess] at h0le
    simpa [P, zero_mul, add_zero] using h0le
  · intro hhess
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    let ψ := evalLinePoly p a (b - a)
    have hderiv_eq : deriv (fun s ↦ ψ.eval s) = fun t ↦ (Polynomial.derivative ψ).eval t :=
      funext fun t ↦ ψ.hasDerivAt t |>.deriv
    have hderiv2_nonneg : ∀ t : ℝ, 0 ≤ deriv^[2] (fun s ↦ ψ.eval s) t := fun t ↦ by
      change 0 ≤ deriv (deriv (fun s ↦ ψ.eval s)) t
      rw [hderiv_eq, ((Polynomial.derivative ψ).hasDerivAt t).deriv,
        derivative_derivative_evalLinePoly]
      exact hhess _ _
    have hψ_conv := convexOn_univ_of_deriv2_nonneg ψ.differentiable
      (by rw [hderiv_eq]; exact (Polynomial.derivative ψ).differentiable) hderiv2_nonneg
    have hineq := hψ_conv.2 (Set.mem_univ 0) (Set.mem_univ 1) hu hv huv
    dsimp only at hineq
    have hev0 : ψ.eval 0 = eval a p := by simp [ψ, eval_evalLinePoly]
    have hev1 : ψ.eval 1 = eval b p := by
      simp only [ψ, eval_evalLinePoly, one_mul, Pi.sub_apply]
      exact congrArg (fun x ↦ eval x p) (funext fun i ↦ by ring)
    have hevv : ψ.eval (u • 0 + v • 1) = eval (u • a + v • b) p := by
      simp only [ψ, eval_evalLinePoly, smul_eq_mul, mul_zero, mul_one, zero_add, Pi.sub_apply]
      refine congrArg (fun x ↦ eval x p) (funext fun i ↦ ?_)
      have hi : u * a i + v * a i = a i := by rw [← add_mul, huv, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hev0, hev1, hevv] at hineq
    simpa [smul_eq_mul] using hineq

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` is globally convex iff its evaluated
Hessian matrix `(hessianMatrix p).map (eval x)` is positive semidefinite at every `x : σ → ℝ`. -/
theorem convexOn_iff_forall_posSemidef_hessianMatrix_eval [Finite σ] (p : MvPolynomial σ ℝ) :
    ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p) ↔
      ∀ x : σ → ℝ, ((hessianMatrix p).map (eval x)).PosSemidef := by
  cases nonempty_fintype σ
  rw [convexOn_iff_forall_eval_hessianForm_nonneg]
  refine ⟨fun h x ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_,
    fun h x y ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.transpose_apply, pderiv_comm]
  · rw [star_trivial, ← eval_hessianForm_eq_dotProduct_mulVec]; exact h x y
  · rw [eval_hessianForm_eq_dotProduct_mulVec]
    simpa [star_trivial] using (h x).dotProduct_mulVec_nonneg y

private lemma exists_unit_smul_of_ne_zero [Fintype σ] {x : σ → ℝ} (hx : x ≠ 0) :
    ∃ (r : ℝ) (u : σ → ℝ), 0 < r ∧ (∑ i : σ, u i ^ 2 = 1) ∧ x = r • u := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hn : 0 < ∑ i : σ, x i ^ 2 := Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let r := Real.sqrt (∑ i : σ, x i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  refine ⟨r, r⁻¹ • x, hr, ?_, by simp [smul_smul, hr.ne']⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']

/-- Sphere reduction for homogeneous convexity: a homogeneous degree-`d` polynomial `p` is convex
iff `hessianForm p` is nonnegative on unit spheres `{u : ∑ uᵢ² = 1}`. -/
theorem convexOn_iff_forall_eval_hessianForm_nonneg_sphere [Fintype σ] {d : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d) :
    ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p) ↔
      ∀ u v : σ → ℝ, (∑ i : σ, u i ^ 2 = 1) → (∑ i : σ, v i ^ 2 = 1) →
        0 ≤ eval (Sum.elim u v) (hessianForm p) := by
  classical
  rw [convexOn_iff_forall_eval_hessianForm_nonneg]
  refine ⟨fun h u v _ _ ↦ h u v, fun hs x y ↦ ?_⟩
  rcases Nat.lt_trichotomy d 2 with hd2 | rfl | hd2
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp [hessianForm_eq_zero_of_isHomogeneous_zero hp]
    · simp [hessianForm_eq_zero_of_isHomogeneous_one hp]
  · have hb : IsBihomogeneous 0 2 (hessianForm p) := by
      simpa using isBihomogeneous_hessianForm_of_isHomogeneous le_rfl hp
    by_cases hy : y = 0
    · subst hy; rw [hb.eval_zero_right (by norm_num)]
    · obtain ⟨ny, v, hny, hv, rfl⟩ := exists_unit_smul_of_ne_zero hy
      obtain ⟨i₀, _⟩ := Function.ne_iff.mp hy
      let u₀ : σ → ℝ := Pi.single i₀ 1
      have hu₀ : ∑ i : σ, u₀ i ^ 2 = 1 := by simp [u₀, Pi.single_apply]
      rw [hb.eval_left_eq_zero x, ← hb.eval_left_eq_zero u₀, hb.eval_smul_right ny]
      exact mul_nonneg (sq_nonneg ny) (hs u₀ v hu₀ hv)
  · have hb := isBihomogeneous_hessianForm_of_isHomogeneous hd2.le hp
    by_cases hy : y = 0
    · subst hy; rw [hb.eval_zero_right (by norm_num)]
    · by_cases hx : x = 0
      · subst hx; rw [hb.eval_zero_left (by omega)]
      · obtain ⟨nx, u, hnx, hu, rfl⟩ := exists_unit_smul_of_ne_zero hx
        obtain ⟨ny, v, _, hv, rfl⟩ := exists_unit_smul_of_ne_zero hy
        rw [hb.eval_smul]
        exact mul_nonneg (mul_nonneg (pow_nonneg hnx.le _) (sq_nonneg _)) (hs u v hu hv)

/-- **Hessian Sum-of-Squares Characterization of SOS-Convexity**: `IsSOSConvex p ↔
IsSumSq (hessianForm p)`. -/
theorem isSOSConvex_iff_isSumSq_hessianForm [Fintype σ] (p : MvPolynomial σ ℝ) :
    IsSOSConvex p ↔ IsSumSq (hessianForm p) := by
  classical
  constructor
  · rintro ⟨s, V, hV⟩
    have heq : hessianForm p =
        ∑ r : Fin s, (∑ j : σ, (V r j).rename Sum.inl * X (Sum.inr j)) ^ 2 := by
      have hsq : ∀ r : Fin s, (∑ j : σ, (V r j).rename Sum.inl * X (Sum.inr j)) ^ 2 =
          ∑ i : σ, ∑ j : σ, ((V r i * V r j).rename Sum.inl) * X (Sum.inr i) * X (Sum.inr j) :=
        fun r ↦ by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hsum : ∀ i : σ, ∑ x : Fin s, ∑ j : σ,
            (V x i * V x j).rename Sum.inl * X (Sum.inr i) * X (Sum.inr j) =
          ∑ j : σ, (∑ x : Fin s, (V x i * V x j)).rename Sum.inl *
            X (Sum.inr i) * X (Sum.inr j) := fun i ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hsum, hessianForm_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hV i) j
      simp only [hessianMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply] at hij
      rw [hij]
    rw [heq]
    exact IsSumSq.sum_sq Finset.univ _
  · intro hsos
    obtain ⟨_, s, g, -, hg⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hsos
    let π : MvPolynomial (σ ⊕ σ) ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
      aeval (Sum.elim (X : σ → MvPolynomial σ ℝ) 0)
    have hπ_inl : ∀ q : MvPolynomial σ ℝ, π (q.rename Sum.inl) = q := fun q ↦ by
      rw [← AlgHom.comp_apply]
      have : π.comp (rename Sum.inl) = AlgHom.id ℝ (MvPolynomial σ ℝ) :=
        MvPolynomial.algHom_ext fun i ↦ by simp [π]
      rw [this, AlgHom.id_apply]
    have hπ_g : ∀ k : Fin s, π (g k) = 0 := fun k ↦ by
      refine MvPolynomial.funext fun x ↦ ?_
      have hcomp : (eval x : MvPolynomial σ ℝ →+* ℝ).comp π.toRingHom =
          (eval (Sum.elim x 0) : MvPolynomial (σ ⊕ σ) ℝ →+* ℝ) :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun v ↦ by rcases v with i | j <;> simp [π])
      have hcomp' := RingHom.congr_fun hcomp (g k)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcomp'
      rw [hcomp']
      have hevH : eval (Sum.elim x 0) (hessianForm p) = 0 := by simp
      rw [hg] at hevH
      simp_rw [map_sum, map_pow] at hevH
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hevH k (Finset.mem_univ k))
    let V : Matrix (Fin s) σ (MvPolynomial σ ℝ) :=
      Matrix.of fun k j ↦ π (pderiv (Sum.inr j) (g k))
    refine ⟨s, V, Matrix.ext fun i j ↦ ?_⟩
    have hp_lhs : π (pderiv (Sum.inr i) (pderiv (Sum.inr j) (hessianForm p))) =
        (2 : ℝ) • hessianMatrix p i j := by
      have hp0 : ∀ (q : MvPolynomial σ ℝ) (r : σ),
          pderiv (Sum.inr r) (q.rename (Sum.inl : σ → σ ⊕ σ)) = 0 := fun q r ↦ by
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X _ _ h₁ => simp [map_mul, h₁, pderiv_X]
      have hpx : ∀ (a b : σ), pderiv (Sum.inr b) (X (Sum.inr a) : MvPolynomial (σ ⊕ σ) ℝ) =
          if a = b then 1 else 0 := fun a b ↦ by
        by_cases h : a = b
        · subst h; simp
        · simp [h]
      have hp2 : ∀ a b : σ,
          pderiv (Sum.inr i) (pderiv (Sum.inr j)
            ((X (Sum.inr a) : MvPolynomial (σ ⊕ σ) ℝ) * X (Sum.inr b))) =
            (if a = j ∧ b = i then 1 else 0) + (if a = i ∧ b = j then 1 else 0) := fun a b ↦ by
        rw [pderiv_mul, hpx a j, hpx b j]
        by_cases haj : a = j <;> by_cases hbj : b = j
        · simp only [haj, hbj, ↓reduceIte, one_mul, mul_one, map_add, hpx]
          by_cases hij : j = i <;> simp [hij]
        · simp only [haj, hbj, ↓reduceIte, one_mul]
          by_cases hbi : b = i <;> simp [hbi]
        · simp only [haj, hbj, ↓reduceIte, zero_mul, mul_one, zero_add, hpx]
          by_cases hai : a = i <;> simp [hai]
        · simp [haj, hbj]
      have hp_deriv : pderiv (Sum.inr i) (pderiv (Sum.inr j) (hessianForm p)) =
          (2 : ℝ) • (pderiv i (pderiv j p)).rename Sum.inl := by
        simp only [hessianForm_def, map_sum]
        have hterm : ∀ a b : σ,
            pderiv (Sum.inr i) (pderiv (Sum.inr j)
              ((pderiv a (pderiv b p)).rename Sum.inl * X (Sum.inr a) * X (Sum.inr b))) =
              (pderiv a (pderiv b p)).rename Sum.inl *
                ((if a = j ∧ b = i then 1 else 0) +
                  (if a = i ∧ b = j then 1 else 0)) := fun a b ↦ by
          rw [mul_assoc, pderiv_mul, hp0, zero_mul, zero_add, pderiv_mul, hp0, zero_mul,
            zero_add, hp2]
        simp_rw [hterm]
        have h1 : ∑ a : σ, ∑ b : σ, (pderiv a (pderiv b p)).rename Sum.inl *
            (if a = j ∧ b = i then (1 : MvPolynomial (σ ⊕ σ) ℝ) else 0) =
            (pderiv j (pderiv i p)).rename Sum.inl := by
          simp [ite_and]
        have h2 : ∑ a : σ, ∑ b : σ, (pderiv a (pderiv b p)).rename Sum.inl *
            (if a = i ∧ b = j then (1 : MvPolynomial (σ ⊕ σ) ℝ) else 0) =
            (pderiv i (pderiv j p)).rename Sum.inl := by
          simp [ite_and]
        simp_rw [mul_add, Finset.sum_add_distrib, h1, h2, pderiv_comm j i, ← two_smul ℝ]
      rw [hp_deriv, map_smul, hπ_inl, hessianMatrix_apply]
    have hp_rhs : π (pderiv (Sum.inr i) (pderiv (Sum.inr j) (∑ k : Fin s, g k ^ 2))) =
        (2 : ℝ) • (Vᵀ * V) i j := by
      have hsq : ∀ k : Fin s, pderiv (Sum.inr i) (pderiv (Sum.inr j) (g k ^ 2)) =
          (2 : ℝ) • (pderiv (Sum.inr i) (g k) * pderiv (Sum.inr j) (g k) +
            g k * pderiv (Sum.inr i) (pderiv (Sum.inr j) (g k))) := fun k ↦ by
        rw [sq, pderiv_mul, mul_comm (pderiv (Sum.inr j) (g k)) (g k), ← two_smul ℝ,
          smul_eq_C_mul, pderiv_C_mul, pderiv_mul, add_comm, ← smul_eq_C_mul]
      rw [map_sum, map_sum, map_sum]
      simp_rw [hsq, map_smul, map_add, map_mul, hπ_g, zero_mul, add_zero]
      rw [← Finset.smul_sum]
      congr 1
    have h2eq : (2 : ℝ) • hessianMatrix p i j = (2 : ℝ) • (Vᵀ * V) i j := by
      rw [← hp_lhs, ← hp_rhs, hg]
    exact smul_right_injective (MvPolynomial σ ℝ) (by norm_num : (2 : ℝ) ≠ 0) h2eq

theorem isSOSConvex_iff_isBidegreeSOS_hessianForm [Fintype σ] {m : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous (2 * m + 2)) :
    IsSOSConvex p ↔ IsBidegreeSOS m 1 (hessianForm p) := by
  rw [isSOSConvex_iff_isSumSq_hessianForm, isBidegreeSOS_iff_isBihomogeneous_and_isSumSq]
  have hb : IsBihomogeneous (2 * m) (2 * 1) (hessianForm p) := by
    simpa using isBihomogeneous_hessianForm_of_isHomogeneous (by omega) hp
  exact ⟨fun hs ↦ ⟨hb, hs⟩, fun h ↦ h.2⟩

variable (σ)

/-- The pointed cone `𝒞_d` of globally convex degree-`d` homogeneous polynomials. -/
noncomputable def convexFormCone (d : ℕ) :
    PointedCone ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d) where
  carrier := {p | ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p.val)}
  zero_mem' := by
    change ConvexOn ℝ Set.univ (fun _ : σ → ℝ ↦ (0 : ℝ))
    exact convexOn_const 0 convex_univ
  add_mem' {p q} hp hq := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hx := hp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hy := hq.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [Submodule.coe_add, map_add, smul_eq_mul] at hx hy ⊢
    linarith
  smul_mem' c {p} hp := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hp2 :=
      mul_le_mul_of_nonneg_left (hp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab) c.val_nonneg
    have hsm : ∀ z : σ → ℝ, eval z (c • p).val = (c : ℝ) * eval z p.val := fun z ↦ by
      rw [Submodule.coe_smul_of_tower]
      change eval z ((c : ℝ) • p.val) = (c : ℝ) * eval z p.val
      rw [smul_eq_C_mul, map_mul, eval_C]
    simp only [smul_eq_mul, hsm] at hp2 ⊢
    linarith

/-- The pointed cone `𝒮_d` of SOS-convex degree-`d` homogeneous polynomials. -/
noncomputable def sosConvexFormCone (d : ℕ) :
    PointedCone ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d) where
  carrier := {p | IsSOSConvex p.val}
  zero_mem' := isSOSConvex_zero
  add_mem' hp hq := hp.add hq
  smul_mem' c _ hp := hp.smul c.val_nonneg

variable {σ}

@[simp, grind =]
theorem mem_convexFormCone_iff (d : ℕ) (p : MvPolynomial.homogeneousSubmodule σ ℝ d) :
    p ∈ convexFormCone σ d ↔ ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p.val) := Iff.rfl

@[simp, grind =]
theorem mem_sosConvexFormCone_iff (d : ℕ) (p : MvPolynomial.homogeneousSubmodule σ ℝ d) :
    p ∈ sosConvexFormCone σ d ↔ IsSOSConvex p.val := Iff.rfl

theorem sosConvexFormCone_le_convexFormCone [Finite σ] (d : ℕ) :
    sosConvexFormCone σ d ≤ convexFormCone σ d :=
  fun _ hp ↦ hp.convexOn

end ConvexityAndSOSConvexity

/-! ### Part 3: Homogeneous nonnegativity and SOS consequences -/

section NonnegativityAndSOSConsequences

variable {σ : Type*}

/-- Every homogeneous convex polynomial of degree `d ≥ 2` is globally nonnegative. -/
theorem eval_nonneg_of_isHomogeneous_of_convexOn [Finite σ] {d : ℕ} (hd : 2 ≤ d)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p)) :
    ∀ x : σ → ℝ, 0 ≤ eval x p := by
  cases nonempty_fintype σ
  intro x
  have hhess := (convexOn_iff_forall_eval_hessianForm_nonneg p).mp hconv x x
  rw [eval_hessianForm_diag hp x] at hhess
  have hdpos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hd)
  exact nonneg_of_mul_nonneg_right hhess hdpos

/-- Every homogeneous convex polynomial of odd degree `d ≥ 3` vanishes identically. -/
theorem eq_zero_of_isHomogeneous_odd_of_convexOn [Finite σ] {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p)) : p = 0 := by
  cases nonempty_fintype σ
  have hb := isBihomogeneous_hessianForm_of_isHomogeneous (by omega) hp
  have hhess := (convexOn_iff_forall_eval_hessianForm_nonneg p).mp hconv
  have hodd' : Odd (d - 2) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩
  refine MvPolynomial.funext fun x ↦ ?_
  have h1 := hhess x x
  have h2 := hhess (-x) x
  have hneg : eval (Sum.elim (-x) x) (hessianForm p) =
      -eval (Sum.elim x x) (hessianForm p) := by
    have hsmul := hb.eval_smul_left (-1) x x
    rw [neg_one_smul, hodd'.neg_one_pow] at hsmul
    simpa using hsmul
  have h0 : eval (Sum.elim x x) (hessianForm p) = 0 := by linarith
  rw [eval_hessianForm_diag hp x] at h0
  have hdne : ((d * (d - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (by omega) (by omega)).ne'
  exact (mul_eq_zero.mp h0).resolve_left hdne

/-- Every homogeneous SOS-convex polynomial of degree `d ≥ 2` is a sum of squares. -/
theorem isSumSq_of_isHomogeneous_of_isSOSConvex [Finite σ] {d : ℕ} (hd : 2 ≤ d)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d) (hsos : IsSOSConvex p) : IsSumSq p := by
  cases nonempty_fintype σ
  rw [isSOSConvex_iff_isSumSq_hessianForm] at hsos
  obtain ⟨_, r, g, -, hg⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hsos
  have hdiag := congrArg (diagonalRestrictAlgHom σ ℝ) hg
  rw [diagonalRestrictAlgHom_hessianForm hp, map_sum] at hdiag
  have hdpos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hd)
  let c : ℝ := Real.sqrt (((d * (d - 1) : ℕ) : ℝ)⁻¹)
  have hc : c ^ 2 = ((d * (d - 1) : ℕ) : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hdpos.le)
  have hp_eq : p = ∑ k : Fin r, (C c * diagonalRestrictAlgHom σ ℝ (g k)) ^ 2 := by
    have h1 : (C (c ^ 2) : MvPolynomial σ ℝ) * (((d * (d - 1)) : ℕ) • p) = p := by
      rw [nsmul_eq_mul, ← mul_assoc, ← C_eq_natCast, ← map_mul, hc, inv_mul_cancel₀ hdpos.ne',
        map_one, one_mul]
    rw [← h1, hdiag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_pow, map_pow, mul_pow]
  rw [hp_eq]
  exact IsSumSq.sum_sq Finset.univ _

theorem isBoundedDegreeSOS_of_isHomogeneous_even_of_isSOSConvex [Finite σ] {m : ℕ} (hm : 1 ≤ m)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous (2 * m)) (hsos : IsSOSConvex p) :
    IsBoundedDegreeSOS m p :=
  isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le
    (isSumSq_of_isHomogeneous_of_isSOSConvex (by omega) hp hsos) hp.totalDegree_le

end NonnegativityAndSOSConsequences

/-! ### Part 4: Closedness via Carathéodory compactness -/

section Closedness

private lemma isClosed_coneHull_of_compact_notMem_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC_comp : IsCompact C) (h0 : (0 : E) ∉ C) :
    IsClosed {v : E | ∃ r : ℝ, 0 ≤ r ∧ ∃ c ∈ C, v = r • c} := by
  by_cases hC_ne : C.Nonempty
  · obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hC_comp.exists_isMinOn hC_ne continuous_norm.continuousOn
    have hδ : 0 < ‖c₀‖ := norm_pos_iff.mpr fun h0c ↦ h0 (h0c ▸ hc₀_mem)
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    let R : ℝ := ‖x‖ + 1
    let KR : Set E := (fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc 0 (R / ‖c₀‖) ×ˢ C)
    have hKR_comp : IsCompact KR := (isCompact_Icc.prod hC_comp).image continuous_smul
    refine ⟨Metric.ball (0 : E) R ∩ KRᶜ, ?_,
      Metric.isOpen_ball.inter hKR_comp.isClosed.isOpen_compl, ?_⟩
    · rintro y ⟨hyB, hyKR⟩ ⟨r, hr, c, hcC, rfl⟩
      have hle : r * ‖c₀‖ ≤ ‖r • c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (hc₀_min hcC) hr
      have hy_norm : ‖r • c‖ ≤ R := by
        simpa [dist_zero_right] using (Metric.mem_ball.mp hyB).le
      have hr_le : r ≤ R / ‖c₀‖ := (le_div_iff₀ hδ).mpr (hle.trans hy_norm)
      exact hyKR ⟨(r, c), ⟨⟨hr, hr_le⟩, hcC⟩, rfl⟩
    · refine ⟨Metric.mem_ball.mpr (by simp [R, dist_zero_right]), fun hxKR ↦ hx ?_⟩
      obtain ⟨⟨r, c⟩, ⟨⟨hr, _⟩, hcC⟩, rfl⟩ := hxKR
      exact ⟨r, hr, c, hcC, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
    simp [hC_ne]

private noncomputable def bihomCoordEquiv {σ ρ : Type*} [Fintype σ] [Fintype ρ] (d₁ d₂ : ℕ) :
    bihomogeneousSubmodule σ ρ ℝ d₁ d₂ ≃ₗ[ℝ]
      ({e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂} → ℝ) :=
  (bihomMonomialBasis σ ρ ℝ d₁ d₂).repr.trans
    (@Finsupp.linearEquivFunOnFinite ℝ ℝ {e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂}
      (finite_bihomExp σ ρ d₁ d₂) _ _ _)

private lemma isClosed_bidegreeSOSCone_coord {σ ρ : Type*} [Fintype σ] [Fintype ρ] (a b : ℕ) :
    IsClosed (bihomCoordEquiv (σ := σ) (ρ := ρ) (2 * a) (2 * b) ''
      (bidegreeSOSCone σ ρ a b : Set (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)))) := by
  classical
  let ιW := {e : σ ⊕ ρ →₀ ℕ // degLeft e = a ∧ degRight e = b}
  let ιV := {e : σ ⊕ ρ →₀ ℕ // degLeft e = 2 * a ∧ degRight e = 2 * b}
  have := finite_bihomExp σ ρ a b
  have := finite_bihomExp σ ρ (2 * a) (2 * b)
  cases nonempty_fintype ιW
  cases nonempty_fintype ιV
  let EW := ιW → ℝ
  let EV := ιV → ℝ
  let bW := bihomMonomialBasis σ ρ ℝ a b
  let eW := bihomCoordEquiv (σ := σ) (ρ := ρ) a b
  let eV := bihomCoordEquiv (σ := σ) (ρ := ρ) (2 * a) (2 * b)
  let S : Set EV :=
    eV '' (bidegreeSOSCone σ ρ a b : Set (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)))
  change IsClosed S
  by_cases hEmpty : IsEmpty ιW
  · have hS0 : S = {0} := by
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨F, hFb, rfl⟩
        rw [SetLike.mem_coe, mem_bidegreeSOSCone_iff, isBidegreeSOS_iff] at hFb
        obtain ⟨_, g, hg, hFg⟩ := hFb
        have hg0 : ∀ k, g k = 0 := fun k ↦ by
          have hgW : (⟨g k, (mem_bihomogeneousSubmodule_iff _ _ _).mpr (hg k)⟩ :
              bihomogeneousSubmodule σ ρ ℝ a b) = 0 :=
            eW.injective (funext fun i ↦ hEmpty.elim i)
          exact congrArg Subtype.val hgW
        have hF0 : F = 0 := Subtype.ext (by simpa [hg0] using hFg)
        simp [hF0]
      · rintro rfl
        exact ⟨0, (mem_bidegreeSOSCone_iff a b 0).mpr (isBidegreeSOS_zero a b), map_zero eV⟩
    rw [hS0]; exact isClosed_singleton
  · rw [not_isEmpty_iff] at hEmpty
    let sqMap : EW → EV := fun c v ↦
      ∑ i : ιW, ∑ j : ιW, c i * c j * ((bW i).val * (bW j).val).coeff v.val
    have hsqMap_eq : ∀ c : EW,
        sqMap c = eV ⟨(eW.symm c).val ^ 2, (mem_bihomogeneousSubmodule_iff _ _ _).mpr <| by
          have hcB : IsBihomogeneous a b (eW.symm c).val :=
            (mem_bihomogeneousSubmodule_iff _ _ _).mp (eW.symm c).property
          simpa only [mul_comm 2] using hcB.pow 2⟩ := fun c ↦ by
      ext v
      have hW_exp : (eW.symm c).val = ∑ i : ιW, c i • (bW i).val := by
        have hrepr := (bW.sum_repr (eW.symm c)).symm
        have hcoe : ∀ i : ιW, bW.repr (eW.symm c) i = c i :=
          fun i ↦ congrFun (eW.apply_symm_apply c) i
        simp_rw [hcoe] at hrepr
        simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrepr
      have hsq : (eW.symm c).val ^ 2 =
          ∑ i : ιW, ∑ j : ιW, (c i * c j) • ((bW i).val * (bW j).val) := by
        rw [sq, hW_exp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_C_mul]; rw [map_mul]; ring
      have hev : eV ⟨(eW.symm c).val ^ 2, (mem_bihomogeneousSubmodule_iff _ _ _).mpr <| by
          have hcB : IsBihomogeneous a b (eW.symm c).val :=
            (mem_bihomogeneousSubmodule_iff _ _ _).mp (eW.symm c).property
          simpa only [mul_comm 2] using hcB.pow 2⟩ v = ((eW.symm c).val ^ 2).coeff v.val := by
        simp [eV, bihomCoordEquiv]
      rw [hev, hsq, coeff_sum]
      simp only [sqMap, coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
    have hsq_cont : Continuous sqMap := by
      rw [continuous_pi_iff]; intro v; dsimp only [sqMap]; fun_prop
    let U : Set EW := Metric.sphere (0 : EW) 1
    have hU_ne : U.Nonempty := by
      obtain ⟨i₀⟩ := hEmpty
      refine ⟨Pi.single i₀ 1, ?_⟩
      dsimp only [U, EW]
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
    let K : Set EV := sqMap '' U
    let C : Set EV := convexHull ℝ K
    have hC_comp : IsCompact C := ((isCompact_sphere (0 : EW) 1).image hsq_cont).convexHull
    have hC_ne : C.Nonempty := (hU_ne.image sqMap).convexHull
    have h0_not_C : (0 : EV) ∉ C := by
      intro h0C
      obtain ⟨κ, _, z, w, hzK, -, hwpos, hwsum, hzsum⟩ := eq_pos_convex_span_of_mem_convexHull h0C
      have hne_κ : Nonempty κ := by
        by_contra hκ; simp [not_nonempty_iff.1 hκ] at hwsum
      obtain ⟨k₀⟩ := hne_κ
      choose c hcU hcz using fun k ↦ hzK (Set.mem_range_self k)
      have hpoly0 : ∑ k : κ, w k • (eW.symm (c k)).val ^ 2 = 0 := by
        have hz_eq : ∑ k : κ, w k • eV.symm (z k) = 0 :=
          eV.injective (by simpa [map_sum, map_smul, eV.apply_symm_apply] using hzsum)
        have hval := congrArg Subtype.val hz_eq
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at hval
        refine hval.symm.trans ?_ |>.symm
        exact Finset.sum_congr rfl fun k _ ↦ by
          congr 1; rw [← hcz k, hsqMap_eq (c k), eV.symm_apply_apply]
      have hg_zero : (eW.symm (c k₀)).val = 0 := MvPolynomial.funext fun x ↦ by
        have hev := congrArg (eval x) hpoly0
        simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_pow, map_zero] at hev
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun k _ ↦ mul_nonneg (hwpos k).le (sq_nonneg _)).mp hev k₀
            (Finset.mem_univ k₀))).resolve_left (hwpos k₀).ne')
      have hc0 : c k₀ = 0 := by
        rw [← eW.apply_symm_apply (c k₀)]
        exact congrArg eW (Subtype.ext hg_zero) |>.trans (map_zero eW)
      have hnorm := hcU k₀
      simp [U, hc0] at hnorm
    have hS_cone : S = {v : EV | ∃ r : ℝ, 0 ≤ r ∧ ∃ c ∈ C, v = r • c} := by
      ext v
      constructor
      · rintro ⟨F, hFb, rfl⟩
        rw [SetLike.mem_coe, mem_bidegreeSOSCone_iff, isBidegreeSOS_iff] at hFb
        obtain ⟨r, g, hg, hFg⟩ := hFb
        by_cases hF0 : F = 0
        · subst hF0; obtain ⟨c₀, hc₀⟩ := hC_ne; exact ⟨0, le_rfl, c₀, hc₀, by simp⟩
        · let sPos : Finset (Fin r) := Finset.univ.filter fun k ↦ g k ≠ 0
          have hsPos_ne : sPos.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hg0 : ∀ k, g k = 0 := fun k ↦ by
              by_contra hnk
              have hkmem : k ∈ sPos := by simp [sPos, hnk]
              simp [hempty] at hkmem
            exact hF0 (Subtype.ext (by simpa [hg0] using hFg))
          let cVec : Fin r → EW :=
            fun k ↦ eW ⟨g k, (mem_bihomogeneousSubmodule_iff _ _ _).mpr (hg k)⟩
          have hcVec_ne : ∀ k ∈ sPos, cVec k ≠ 0 := fun k hk h0 ↦ (Finset.mem_filter.mp hk).2
            (congrArg Subtype.val (eW.injective (by simpa [cVec] using h0) :
              (⟨g k, (mem_bihomogeneousSubmodule_iff _ _ _).mpr (hg k)⟩ :
                bihomogeneousSubmodule σ ρ ℝ a b) = 0))
          let rK : Fin r → ℝ := fun k ↦ ‖cVec k‖ ^ 2
          have hrK_pos : ∀ k ∈ sPos, 0 < rK k := fun k hk ↦
            sq_pos_of_pos (norm_pos_iff.mpr (hcVec_ne k hk))
          let R : ℝ := ∑ k ∈ sPos, rK k
          have hR_pos : 0 < R := Finset.sum_pos hrK_pos hsPos_ne
          let uK : Fin r → EW := fun k ↦ (‖cVec k‖⁻¹) • cVec k
          have huK_mem : ∀ k ∈ sPos, uK k ∈ U := fun k hk ↦ by
            have hnk := norm_pos_iff.mpr (hcVec_ne k hk)
            simp [U, uK, norm_smul, inv_mul_cancel₀ hnk.ne']
          let cComb : EV := ∑ k ∈ sPos, (rK k / R) • sqMap (uK k)
          have hcComb_mem : cComb ∈ C := (convex_convexHull ℝ K).sum_mem
            (fun k hk ↦ div_nonneg (hrK_pos k hk).le hR_pos.le)
            (by rw [← Finset.sum_div, div_self hR_pos.ne'])
            (fun k hk ↦ subset_convexHull ℝ K ⟨uK k, huK_mem k hk, rfl⟩)
          refine ⟨R, hR_pos.le, cComb, hcComb_mem, eV.symm.injective <| Subtype.ext ?_⟩
          rw [eV.symm_apply_apply, map_smul, Submodule.coe_smul]
          simp only [cComb, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
            Finset.smul_sum]
          have hterm : ∀ k ∈ sPos, (R • (rK k / R) • eV.symm (sqMap (uK k))).val = g k ^ 2 :=
            fun k hk ↦ by
              have hnk := norm_ne_zero_iff.mpr (hcVec_ne k hk)
              have hval1 : (R • (rK k / R) • eV.symm (sqMap (uK k))).val =
                  rK k • (eW.symm (uK k)).val ^ 2 := by
                rw [Submodule.coe_smul, Submodule.coe_smul, smul_smul, mul_div_cancel₀ _ hR_pos.ne',
                  hsqMap_eq (uK k), eV.symm_apply_apply]
              have hu_eq : (eW.symm (uK k)).val = (‖cVec k‖⁻¹) • g k := by
                have hsm : eW.symm (uK k) = (‖cVec k‖⁻¹) • eW.symm (cVec k) := map_smul eW.symm _ _
                have hval := congrArg (fun x : bihomogeneousSubmodule σ ρ ℝ a b ↦ x.val) hsm
                simpa [cVec, eW.symm_apply_apply] using hval
              rw [hval1, hu_eq, smul_pow, smul_smul, show rK k * (‖cVec k‖⁻¹) ^ 2 = 1 by
                dsimp [rK]; rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hnk)], one_smul]
          rw [Finset.sum_congr rfl fun k hk ↦ by simpa [Submodule.coe_smul] using hterm k hk,
            hFg]
          have hsPos_eq : sPos = Finset.univ.filter fun k ↦ g k ^ 2 ≠ 0 := by
            ext k; simp [sPos]
          rw [hsPos_eq]
          exact (Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun k ↦ g k ^ 2)).symm
      · rintro ⟨r, hr, c, hcC, rfl⟩
        have hcS : c ∈ S := by
          have hsub : K ⊆ S := by
            rintro _ ⟨u, -, rfl⟩
            rw [hsqMap_eq u]
            have huB : IsBihomogeneous a b (eW.symm u).val :=
              (mem_bihomogeneousSubmodule_iff _ _ _).mp (eW.symm u).property
            exact ⟨_, (mem_bidegreeSOSCone_iff a b _).mpr (isBidegreeSOS_sq huB), rfl⟩
          have hS_conv : Convex ℝ S := by
            intro v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁ ht₂ _
            obtain ⟨F₁, hF₁, rfl⟩ := hv₁
            obtain ⟨F₂, hF₂, rfl⟩ := hv₂
            rw [← map_smul, ← map_smul, ← map_add]
            rw [SetLike.mem_coe, mem_bidegreeSOSCone_iff] at hF₁ hF₂
            exact ⟨t₁ • F₁ + t₂ • F₂,
              (mem_bidegreeSOSCone_iff a b _).mpr ((hF₁.smul ht₁).add (hF₂.smul ht₂)), rfl⟩
          exact (convexHull_min hsub hS_conv) hcC
        obtain ⟨F, hF, rfl⟩ := hcS
        rw [SetLike.mem_coe, mem_bidegreeSOSCone_iff] at hF
        exact ⟨r • F, (mem_bidegreeSOSCone_iff a b _).mpr (hF.smul hr), map_smul eV r F⟩
    rw [hS_cone]
    exact isClosed_coneHull_of_compact_notMem_zero hC_comp h0_not_C

/-- `bidegreeSOSCone σ ρ a b` is closed in any Hausdorff real TVS topology on
`bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)`. -/
theorem isClosed_bidegreeSOSCone {σ ρ : Type*} [Finite σ] [Finite ρ] (a b : ℕ)
    [TopologicalSpace (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))]
    [IsTopologicalAddGroup (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))]
    [ContinuousSMul ℝ (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))]
    [T2Space (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))] :
    IsClosed (bidegreeSOSCone σ ρ a b : Set (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))) := by
  cases nonempty_fintype σ
  cases nonempty_fintype ρ
  let eV := bihomCoordEquiv (σ := σ) (ρ := ρ) (2 * a) (2 * b)
  have hpre : eV ⁻¹' (eV '' (bidegreeSOSCone σ ρ a b :
      Set (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)))) =
      (bidegreeSOSCone σ ρ a b : Set (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))) :=
    eV.injective.preimage_image _
  rw [← hpre]
  exact (isClosed_bidegreeSOSCone_coord a b).preimage eV.toLinearMap.continuous_of_finiteDimensional

/-- `convexFormCone σ d` is closed in any Hausdorff real TVS topology on
`homogeneousSubmodule σ ℝ d`. -/
theorem isClosed_convexFormCone {σ : Type*} [Finite σ] (d : ℕ)
    [TopologicalSpace (MvPolynomial.homogeneousSubmodule σ ℝ d)]
    [IsTopologicalAddGroup (MvPolynomial.homogeneousSubmodule σ ℝ d)]
    [ContinuousSMul ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d)]
    [T2Space (MvPolynomial.homogeneousSubmodule σ ℝ d)] :
    IsClosed (convexFormCone σ d : Set (MvPolynomial.homogeneousSubmodule σ ℝ d)) := by
  cases nonempty_fintype σ
  have heq : (convexFormCone σ d : Set (MvPolynomial.homogeneousSubmodule σ ℝ d)) =
      ⋂ x : σ → ℝ, ⋂ y : σ → ℝ,
        {p : MvPolynomial.homogeneousSubmodule σ ℝ d |
          0 ≤ eval (Sum.elim x y) (hessianForm p.val)} := by
    ext p; simp [convexOn_iff_forall_eval_hessianForm_nonneg]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  let L : MvPolynomial.homogeneousSubmodule σ ℝ d →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ eval (Sum.elim x y) (hessianForm p.val)
      map_add' := fun p q ↦ by simp [hessianForm_add]
      map_smul' := fun c p ↦ by simp [hessianForm_smul] }
  exact isClosed_le continuous_const L.continuous_of_finiteDimensional

/-- `sosConvexFormCone σ d` is closed in any Hausdorff real TVS topology on
`homogeneousSubmodule σ ℝ d`. -/
theorem isClosed_sosConvexFormCone {σ : Type*} [Finite σ] (d : ℕ)
    [TopologicalSpace (MvPolynomial.homogeneousSubmodule σ ℝ d)]
    [IsTopologicalAddGroup (MvPolynomial.homogeneousSubmodule σ ℝ d)]
    [ContinuousSMul ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d)]
    [T2Space (MvPolynomial.homogeneousSubmodule σ ℝ d)] :
    IsClosed (sosConvexFormCone σ d : Set (MvPolynomial.homogeneousSubmodule σ ℝ d)) := by
  cases nonempty_fintype σ
  rcases d with _ | _ | d'
  · have htop : (sosConvexFormCone σ 0 : Set (MvPolynomial.homogeneousSubmodule σ ℝ 0)) =
        Set.univ := by
      ext p
      simp only [SetLike.mem_coe, mem_sosConvexFormCone_iff, Set.mem_univ, iff_true]
      rw [isSOSConvex_iff_isSumSq_hessianForm,
        hessianForm_eq_zero_of_isHomogeneous_zero p.property]
      exact IsSumSq.zero
    rw [htop]; exact isClosed_univ
  · have htop : (sosConvexFormCone σ 1 : Set (MvPolynomial.homogeneousSubmodule σ ℝ 1)) =
        Set.univ := by
      ext p
      simp only [SetLike.mem_coe, mem_sosConvexFormCone_iff, Set.mem_univ, iff_true]
      rw [isSOSConvex_iff_isSumSq_hessianForm,
        hessianForm_eq_zero_of_isHomogeneous_one p.property]
      exact IsSumSq.zero
    rw [htop]; exact isClosed_univ
  · rcases Nat.even_or_odd (d' + 2) with ⟨m, hm⟩ | hodd
    · obtain ⟨m', rfl⟩ : ∃ m', d' = 2 * m' := ⟨m - 1, by omega⟩
      have hmem : ∀ p : MvPolynomial.homogeneousSubmodule σ ℝ (2 * m' + 2),
          hessianForm p.val ∈ bihomogeneousSubmodule σ σ ℝ (2 * m') 2 := fun p ↦
        (mem_bihomogeneousSubmodule_iff _ _ _).mpr
          (isBihomogeneous_hessianForm_add_two p.property)
      let L : MvPolynomial.homogeneousSubmodule σ ℝ (2 * m' + 2) →ₗ[ℝ]
          ({e : σ ⊕ σ →₀ ℕ // degLeft e = 2 * m' ∧ degRight e = 2} → ℝ) :=
        { toFun := fun p ↦
            bihomCoordEquiv (σ := σ) (ρ := σ) (2 * m') 2 ⟨hessianForm p.val, hmem p⟩
          map_add' := fun p q ↦ by
            rw [← map_add]; exact congrArg _ (Subtype.ext (hessianForm_add p.val q.val))
          map_smul' := fun c p ↦ by
            rw [← map_smul]; exact congrArg _ (Subtype.ext (hessianForm_smul c p.val)) }
      have hpre : (sosConvexFormCone σ (2 * m' + 2) :
          Set (MvPolynomial.homogeneousSubmodule σ ℝ (2 * m' + 2))) =
          L ⁻¹' (bihomCoordEquiv (σ := σ) (ρ := σ) (2 * m') 2 ''
            (bidegreeSOSCone σ σ m' 1 :
              Set (bihomogeneousSubmodule σ σ ℝ (2 * m') (2 * 1)))) := by
        ext p
        change IsSOSConvex p.val ↔ _
        rw [isSOSConvex_iff_isBidegreeSOS_hessianForm (m := m') p.property]
        constructor
        · intro h
          exact ⟨⟨hessianForm p.val, hmem p⟩, (mem_bidegreeSOSCone_iff m' 1 _).mpr h, rfl⟩
        · rintro ⟨F, hF, hFeq⟩
          have heq : F = ⟨hessianForm p.val, hmem p⟩ :=
            (bihomCoordEquiv (σ := σ) (ρ := σ) (2 * m') 2).injective hFeq
          rw [SetLike.mem_coe, mem_bidegreeSOSCone_iff] at hF
          rw [heq] at hF
          exact hF
      rw [hpre]
      exact (isClosed_bidegreeSOSCone_coord (σ := σ) (ρ := σ) m' 1).preimage
        L.continuous_of_finiteDimensional
    · have hbot : (sosConvexFormCone σ (d' + 2) :
          Set (MvPolynomial.homogeneousSubmodule σ ℝ (d' + 2))) = {0} := by
        have hd3 : 3 ≤ d' + 2 := by
          rcases Nat.eq_zero_or_pos d' with rfl | hd'
          · exact absurd hodd (by decide)
          · omega
        ext p
        simp only [SetLike.mem_coe, mem_sosConvexFormCone_iff, Set.mem_singleton_iff]
        exact ⟨fun hp ↦ Subtype.ext (eq_zero_of_isHomogeneous_odd_of_convexOn hd3 hodd
          p.property hp.convexOn), fun h0 ↦ by subst h0; exact isSOSConvex_zero⟩
      rw [hbot]; exact isClosed_singleton

theorem isClosed_bidegreeSOSCone_moduleTopology {σ ρ : Type*} [Finite σ] [Finite ρ] (a b : ℕ) :
    @IsClosed (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))
      (moduleTopology ℝ (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)))
      (bidegreeSOSCone σ ρ a b : Set (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))) := by
  let _ : TopologicalSpace (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)) :=
    moduleTopology ℝ (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))
  have : IsModuleTopology ℝ (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup ℝ (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))
  have := TauCeti.t2Space_moduleTopology (R := ℝ)
    (V := bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b))
  exact isClosed_bidegreeSOSCone a b

theorem isClosed_convexFormCone_moduleTopology {σ : Type*} [Finite σ] (d : ℕ) :
    @IsClosed (MvPolynomial.homogeneousSubmodule σ ℝ d)
      (moduleTopology ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d))
      (convexFormCone σ d : Set (MvPolynomial.homogeneousSubmodule σ ℝ d)) := by
  let _ : TopologicalSpace (MvPolynomial.homogeneousSubmodule σ ℝ d) :=
    moduleTopology ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d)
  have : IsModuleTopology ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d)
  have := TauCeti.t2Space_moduleTopology (R := ℝ) (V := MvPolynomial.homogeneousSubmodule σ ℝ d)
  exact isClosed_convexFormCone d

theorem isClosed_sosConvexFormCone_moduleTopology {σ : Type*} [Finite σ] (d : ℕ) :
    @IsClosed (MvPolynomial.homogeneousSubmodule σ ℝ d)
      (moduleTopology ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d))
      (sosConvexFormCone σ d : Set (MvPolynomial.homogeneousSubmodule σ ℝ d)) := by
  let _ : TopologicalSpace (MvPolynomial.homogeneousSubmodule σ ℝ d) :=
    moduleTopology ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d)
  have : IsModuleTopology ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup ℝ (MvPolynomial.homogeneousSubmodule σ ℝ d)
  have := TauCeti.t2Space_moduleTopology (R := ℝ) (V := MvPolynomial.homogeneousSubmodule σ ℝ d)
  exact isClosed_sosConvexFormCone d

end Closedness

/-! ### Part 5: Sharpness and concrete `Fin 2` witnesses -/

section HessianWitnesses

/-- Degree-`0` sharpness witness: `-1` is homogeneous of degree `0`, SOS-convex, and convex, yet
neither nonnegative nor a sum of squares. -/
theorem degree_zero_convex_not_nonneg_not_isSumSq (σ : Type*) [Finite σ] :
    (-1 : MvPolynomial σ ℝ).IsHomogeneous 0 ∧
      IsSOSConvex (-1 : MvPolynomial σ ℝ) ∧
      ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x (-1 : MvPolynomial σ ℝ)) ∧
      ¬ (∀ x : σ → ℝ, 0 ≤ eval x (-1 : MvPolynomial σ ℝ)) ∧
      ¬ IsSumSq (-1 : MvPolynomial σ ℝ) := by
  have hhom : (-1 : MvPolynomial σ ℝ).IsHomogeneous 0 := (isHomogeneous_one σ ℝ).neg
  have hsos : IsSOSConvex (-1 : MvPolynomial σ ℝ) := by
    simpa only [← C_1, ← map_neg] using isSOSConvex_C (σ := σ) (-1)
  have hneg : ¬ (∀ x : σ → ℝ, 0 ≤ eval x (-1 : MvPolynomial σ ℝ)) := fun h ↦ by
    have := h 0; simp at this; norm_num at this
  exact ⟨hhom, hsos, hsos.convexOn, hneg,
    fun h ↦ hneg fun x ↦ MvPolynomial.isSumSq_eval_nonneg h x⟩

/-- Degree-`1` sharpness witness: for `i₀ : σ`, `X i₀` is homogeneous of degree `1`, SOS-convex,
and convex, yet neither nonnegative nor a sum of squares. -/
theorem degree_one_convex_not_nonneg_not_isSumSq {σ : Type*} [Finite σ] (i₀ : σ) :
    (X i₀ : MvPolynomial σ ℝ).IsHomogeneous 1 ∧
      IsSOSConvex (X i₀ : MvPolynomial σ ℝ) ∧
      ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x (X i₀ : MvPolynomial σ ℝ)) ∧
      ¬ (∀ x : σ → ℝ, 0 ≤ eval x (X i₀ : MvPolynomial σ ℝ)) ∧
      ¬ IsSumSq (X i₀ : MvPolynomial σ ℝ) := by
  have hsos : IsSOSConvex (X i₀ : MvPolynomial σ ℝ) := isSOSConvex_X i₀
  have hneg : ¬ (∀ x : σ → ℝ, 0 ≤ eval x (X i₀ : MvPolynomial σ ℝ)) := fun h ↦ by
    have := h fun _ ↦ -1; simp at this; norm_num at this
  exact ⟨isHomogeneous_X ℝ i₀, hsos, hsos.convexOn, hneg,
    fun h ↦ hneg fun x ↦ MvPolynomial.isSumSq_eval_nonneg h x⟩

/-- Concrete `Fin 2` positive witness: `X 0 ^ 4 + X 1 ^ 4` is quartic, SOS-convex, and has
symmetric biquadratic Hessian form in `Σ_{1, 1}`. -/
theorem fin_two_quartic_hessianForm_witness :
    let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 1 ^ 4
    p.IsHomogeneous 4 ∧
      IsSymBiquadratic (hessianForm p) ∧
      IsBidegreeSOS 1 1 (hessianForm p) ∧
      IsSOSConvex p := by
  let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 1 ^ 4
  have hp4 : p.IsHomogeneous 4 :=
    ((isHomogeneous_X ℝ (0 : Fin 2)).pow 4).add ((isHomogeneous_X ℝ (1 : Fin 2)).pow 4)
  have hsos : IsSOSConvex p :=
    (isSOSConvex_X_pow_even (0 : Fin 2) 2).add (isSOSConvex_X_pow_even (1 : Fin 2) 2)
  exact ⟨hp4, hessianForm_mem_symBiquadraticSubmodule hp4,
    (isSOSConvex_iff_isBidegreeSOS_hessianForm (m := 1) hp4).mp hsos, hsos⟩

end HessianWitnesses

end Optimization.SumOfSquares
