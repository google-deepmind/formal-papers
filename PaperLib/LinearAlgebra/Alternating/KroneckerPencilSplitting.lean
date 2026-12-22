module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.LinearAlgebra.Alternating.PencilPolyKernel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Splitting and Block-Equation Solvers for Kronecker Alternating Pencils

This module provides the algebraic building blocks for decomposing constant-corank alternating
bilinear pencils into canonical Kronecker blocks:

* `LinearMap.BilinForm.skewPencilEquivCons`: prepending an orthogonal block to a canonical pencil
  equivalence.
* `LinearMap.BilinForm.finrank_eq_zero_of_ker_eq_bot`: triviality of a nondegenerate pencil over
  an algebraically closed field.
* `LinearMap.BilinForm.exists_nonzero_isPencilPolyKernel`: existence of a nonzero polynomial
  pencil kernel chain when every `1 • A + t • B` is degenerate over an infinite field.
* `LinearMap.BilinForm.kronecker_matA_apply`, `LinearMap.BilinForm.kronecker_matB_apply`, and
  `LinearMap.BilinForm.exists_canonical_kronecker_solution`: explicit closed-form solver for the
  coupled functional equations `B y_j - A y_{j+1} = ψ_j` on pure Kronecker pencils with block
  indices at least `m`.
* `LinearMap.BilinForm.exists_isotropic_shift_coeffs`: explicit closed-form solver for the
  coupled skew-symmetric shift equations `c i j - c j i = α i j`,
  `c i (j + 1) - c j (i + 1) = β i j`.
* `LinearMap.BilinForm.exists_dual_vectors_of_linearIndependent`: existence of dual vectors for
  linearly independent linear functionals.

## Source correspondence

Companion exposition:
* `skewPencilEquivCons`.
* `finrank_eq_zero_of_ker_eq_bot`, `exists_nonzero_isPencilPolyKernel`.
* `kronecker_matA_apply`, `kronecker_matB_apply`,
  `exists_canonical_kronecker_solution`.
* `exists_isotropic_shift_coeffs`,
  `exists_dual_vectors_of_linearIndependent`.
-/

public section

namespace PaperLib.KroneckerPencil

open LinearMap (BilinForm)
open LinearMap.BilinForm
open SkewPencilBlock
open scoped Matrix

universe u v

section Splitting

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Skew-symmetry `F x y = -F y x` for an alternating bilinear form `F`. -/
theorem isAlt_swap {F : BilinForm K V} (hF : F.IsAlt) (x y : V) : F x y = -F y x := by
  have h := hF (x + y)
  simp only [map_add, LinearMap.add_apply, hF x, hF y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Construct a `SkewPencilEquiv` onto `b :: blocks` from an orthogonal direct-sum decomposition
`V = K₁ ⊕ W` where `K₁` is represented by a basis `v : Fin b.dim → V` with Gram matrices
`b.matA, b.matB` and `W` is equivalent to `blocks`. -/
noncomputable def skewPencilEquivCons
    {A B : BilinForm K V} (hA : A.IsAlt) (hB : B.IsAlt)
    {b : SkewPencilBlock K} {blocks : List (SkewPencilBlock K)}
    {K₁ W : Submodule K V} (hcompl : IsCompl K₁ W)
    (horthA : ∀ x ∈ K₁, ∀ y ∈ W, A x y = 0)
    (horthB : ∀ x ∈ K₁, ∀ y ∈ W, B x y = 0)
    (v : Fin b.dim → V) (hv_mem : ∀ i, v i ∈ K₁)
    (hv_li : LinearIndependent K v) (hv_span : Submodule.span K (Set.range v) = K₁)
    (hvA : ∀ i j, A (v i) (v j) = b.matA i j)
    (hvB : ∀ i j, B (v i) (v j) = b.matB i j)
    (eW : SkewPencilEquiv (A.restrict W) (B.restrict W)
      (canonicalPencilA blocks) (canonicalPencilB blocks)) :
    SkewPencilEquiv A B (canonicalPencilA (b :: blocks)) (canonicalPencilB (b :: blocks)) := by
  let bK₁ : Module.Basis (Fin b.dim) K K₁ :=
    Module.Basis.mk (v := fun i ↦ ⟨v i, hv_mem i⟩)
      (LinearIndependent.of_comp K₁.subtype hv_li)
      (by
        intro ⟨x, hx⟩ _
        have hx' : x ∈ Submodule.span K (Set.range v) := hv_span.symm ▸ hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        obtain ⟨c, rfl⟩ := hx'
        have hmem : (⟨∑ i, c i • v i, hx⟩ : K₁) = ∑ i, c i • (⟨v i, hv_mem i⟩ : K₁) := by
          ext; simp
        rw [hmem]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let eK₁ : K₁ ≃ₗ[K] (Fin b.dim → K) := bK₁.equivFun
  let eProd : V ≃ₗ[K] K₁ × W := (Submodule.prodEquivOfIsCompl K₁ W hcompl).symm
  let eSplit : ((Fin b.dim → K) × SkewPencilCarrier K blocks) ≃ₗ[K]
      SkewPencilCarrier K (b :: blocks) :=
    { toFun := fun p i ↦ Fin.cases p.1 (fun j ↦ p.2 j) i
      invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
      map_add' := fun p q ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      map_smul' := fun r p ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      left_inv := fun ⟨f, g⟩ ↦ by
        ext i <;> rfl
      right_inv := fun f ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl }
  let e : V ≃ₗ[K] SkewPencilCarrier K (b :: blocks) :=
    eProd.trans ((eK₁.prodCongr eW.toLinearEquiv).trans eSplit)
  have he_symm : ∀ x : SkewPencilCarrier K (b :: blocks),
      e.symm x = (∑ i : Fin b.dim, x 0 i • v i) +
        (eW.toLinearEquiv.symm (fun j ↦ x j.succ) : V) := by
    intro x
    let x0 : Fin b.dim → K := x 0
    have h1 : (bK₁.equivFun.symm x0 : V) = ∑ i : Fin b.dim, x0 i • v i := by
      rw [Module.Basis.equivFun_symm_apply]
      simp [bK₁]
    have h2 : e.symm x = (bK₁.equivFun.symm x0 : V) +
        (eW.toLinearEquiv.symm (fun j ↦ x j.succ) : V) := rfl
    rw [h2, h1]
  have hgram : ∀ (F : BilinForm K V) (hF : F.IsAlt) (M : Matrix (Fin b.dim) (Fin b.dim) K)
      (hFM : ∀ i j, F (v i) (v j) = M i j)
      (hForth : ∀ x ∈ K₁, ∀ y ∈ W, F x y = 0)
      (P : BilinForm K (SkewPencilCarrier K blocks))
      (hFeW : ∀ w₁ w₂ : W, P (eW w₁) (eW w₂) = F w₁ w₂)
      (x y : SkewPencilCarrier K (b :: blocks)),
      dotProduct (x 0) (M *ᵥ y 0) + P (fun j ↦ x j.succ) (fun j ↦ y j.succ) =
        F (e.symm x) (e.symm y) := by
    intro F hF M hFM hForth P hFeW x y
    rw [he_symm x, he_symm y]
    set k₁ : V := ∑ i : Fin b.dim, x 0 i • v i
    set k₂ : V := ∑ i : Fin b.dim, y 0 i • v i
    set w₁ : W := eW.toLinearEquiv.symm (fun j ↦ x j.succ)
    set w₂ : W := eW.toLinearEquiv.symm (fun j ↦ y j.succ)
    have hk₁ : k₁ ∈ K₁ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv_mem i)
    have hk₂ : k₂ ∈ K₁ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv_mem i)
    have hFkw : F k₁ (w₂ : V) = 0 := hForth k₁ hk₁ w₂ w₂.property
    have hFwk : F (w₁ : V) k₂ = 0 := by
      rw [isAlt_swap hF, hForth k₂ hk₂ w₁ w₁.property, neg_zero]
    have hFkk : F k₁ k₂ = dotProduct (x 0) (M *ᵥ y 0) := by
      simp only [k₁, k₂, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hFM i j]; ring
    have hFww : F (w₁ : V) (w₂ : V) = P (fun j ↦ x j.succ) (fun j ↦ y j.succ) := by
      have h := hFeW w₁ w₂
      have hw₁ : eW.toLinearEquiv w₁ = fun j : Fin blocks.length ↦ x j.succ :=
        eW.toLinearEquiv.apply_symm_apply _
      have hw₂ : eW.toLinearEquiv w₂ = fun j : Fin blocks.length ↦ y j.succ :=
        eW.toLinearEquiv.apply_symm_apply _
      rw [hw₁, hw₂] at h
      exact h.symm
    simp only [map_add, LinearMap.add_apply, hFkw, hFwk, add_zero, zero_add, hFkk, hFww]
  refine
    { toLinearEquiv := e
      map_first' := fun x y ↦ ?_
      map_second' := fun x y ↦ ?_ }
  · have h := hgram A hA b.matA hvA horthA (canonicalPencilA blocks)
      (fun w₁ w₂ ↦ eW.map_first w₁ w₂) (e x) (e y)
    simp only [LinearEquiv.symm_apply_apply, canonicalPencilA_apply] at h ⊢
    rw [← h]
    exact Fin.sum_univ_succ (n := blocks.length)
      (fun i : Fin (b :: blocks).length ↦ e x i ⬝ᵥ ((b :: blocks).get i).matA *ᵥ e y i)
  · have h := hgram B hB b.matB hvB horthB (canonicalPencilB blocks)
      (fun w₁ w₂ ↦ eW.map_second w₁ w₂) (e x) (e y)
    simp only [LinearEquiv.symm_apply_apply, canonicalPencilB_apply] at h ⊢
    rw [← h]
    exact Fin.sum_univ_succ (n := blocks.length)
      (fun i : Fin (b :: blocks).length ↦ e x i ⬝ᵥ ((b :: blocks).get i).matB *ᵥ e y i)

/-- Base case `r = 0`: over an algebraically closed field, if `μ • A + lam • B` is
nondegenerate for every `(μ, lam) ≠ (0, 0)`, then `V` is trivial. -/
theorem finrank_eq_zero_of_ker_eq_bot [IsAlgClosed K] [FiniteDimensional K V]
    {A B : BilinForm K V}
    (hr : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      Module.finrank K (LinearMap.ker (μ • A + lam • B)) = 0) :
    Module.finrank K V = 0 := by
  by_contra hne
  set n := Module.finrank K V
  let b : Module.Basis (Fin n) K V := Module.finBasis K V
  let MA : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ A (b i) (b j)
  let MB : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ B (b i) (b j)
  have hker_det : ∀ μ lam : K, (μ, lam) ≠ (0, 0) → (μ • MA + lam • MB).det ≠ 0 := by
    intro μ lam hne' hdet
    have hdetT : (μ • MA + lam • MB)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    let x : V := b.equivFun.symm v
    have hx0 : x ≠ 0 := by
      intro hx
      have h1 := congrArg b.equivFun hx
      simp only [x, LinearEquiv.apply_symm_apply, map_zero] at h1
      exact hv0 h1
    have hxker : x ∈ LinearMap.ker (μ • A + lam • B) := by
      rw [LinearMap.mem_ker]
      apply b.ext
      intro j
      have hEval : ((μ • A + lam • B) x) (b j) = ((μ • MA + lam • MB)ᵀ *ᵥ v) j := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
          Matrix.smul_apply, MA, MB, Matrix.of_apply, x,
          Module.Basis.equivFun_symm_apply, map_sum, map_smul, LinearMap.sum_apply]
        congr 1; ext i; ring
      rw [hEval, hMv, Pi.zero_apply, LinearMap.zero_apply]
    have hbot : LinearMap.ker (μ • A + lam • B) = ⊥ :=
      Submodule.finrank_eq_zero.mp (hr μ lam hne')
    exact hx0 (by rwa [hbot, Submodule.mem_bot] at hxker)
  have hMA : MA.det ≠ 0 := by
    simpa using hker_det 1 0 (by simp)
  let C : Matrix (Fin n) (Fin n) K := -(MB * MA⁻¹)
  have hdeg : C.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    simp [n, hne]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root C.charpoly hdeg
  have hdetC : (Matrix.scalar (Fin n) t - C).det = 0 := by
    have h2 : Polynomial.eval t C.charpoly = (Matrix.scalar (Fin n) t - C).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom,
        RingHom.map_det (Polynomial.evalRingHom t) C.charmatrix]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, hij]
    rw [← h2]
    exact ht
  have hdetProd : (t • MA + (1 : K) • MB).det = 0 := by
    have hmul : (Matrix.scalar (Fin n) t - C) * MA = t • MA + (1 : K) • MB := by
      have hinv : MA⁻¹ * MA = 1 := Matrix.nonsing_inv_mul MA (isUnit_iff_ne_zero.mpr hMA)
      simp only [C, sub_neg_eq_add, Matrix.add_mul, Matrix.scalar_apply,
        Matrix.mul_assoc, hinv, one_smul]
      ext i j
      simp
    rw [← hmul, Matrix.det_mul, hdetC, zero_mul]
  exact hker_det t 1 (by simp) hdetProd

/-- Existence of a nonzero polynomial pencil kernel chain whenever every `1 • A + t • B`
has nontrivial kernel over an infinite field `K`. -/
theorem exists_nonzero_isPencilPolyKernel [Infinite K] [FiniteDimensional K V]
    {A B : BilinForm K V}
    (hker : ∀ t : K, 0 < Module.finrank K (LinearMap.ker ((1 : K) • A + t • B))) :
    ∃ m : ℕ, ∃ c : ℕ → V, IsPencilPolyKernel A B m c ∧ ∃ k ≤ m, c k ≠ 0 := by
  set n := Module.finrank K V
  let b : Module.Basis (Fin n) K V := Module.finBasis K V
  let MA : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ A (b j) (b i)
  let MB : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ B (b j) (b i)
  let M : Matrix (Fin n) (Fin n) (Polynomial K) :=
    MA.map Polynomial.C + (Polynomial.X : Polynomial K) • MB.map Polynomial.C
  have hdet_eval : ∀ t : K, M.det.eval t = (MA + t • MB).det := by
    intro t
    change Polynomial.evalRingHom t M.det = (MA + t • MB).det
    rw [RingHom.map_det (Polynomial.evalRingHom t) M]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.add_apply, Matrix.smul_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, smul_eq_mul]
  have hdet_zero : M.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun t _ ↦ ?_
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hdet_eval t]
    have hne : LinearMap.ker ((1 : K) • A + t • B) ≠ ⊥ := by
      intro hbot
      have h0 := hker t
      rw [hbot, finrank_bot] at h0
      exact Nat.lt_irrefl 0 h0
    obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [LinearMap.mem_ker] at hxker
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨b.equivFun x, ?_, ?_⟩
    · intro hv
      exact hx0 (b.equivFun.injective (by simpa using hv))
    · ext i
      have hi := LinearMap.congr_fun hxker (b i)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_smul, LinearMap.zero_apply,
        smul_eq_mul] at hi
      have hsum : x = ∑ j, b.equivFun x j • b j := (b.sum_equivFun x).symm
      conv_lhs at hi => rw [hsum]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, MA, MB,
        Matrix.of_apply, Pi.zero_apply]
      rw [← hi, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext j; ring
  let F := FractionRing (Polynomial K)
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  let MF : Matrix (Fin n) (Fin n) F := M.map ι
  have hMF_det : MF.det = 0 := by
    change (ι.mapMatrix M).det = 0
    rw [← RingHom.map_det ι M, hdet_zero, map_zero]
  obtain ⟨w, hw0, hMFw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMF_det
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial K)) w
  let p : Fin n → Polynomial K := fun i ↦ (hs i).choose
  have hp_spec : ∀ i, ι (p i) = (s : Polynomial K) • w i := fun i ↦ (hs i).choose_spec
  have hp0 : ∃ i, p i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw0
    ext i
    have hsi : (s : Polynomial K) • w i = 0 := by
      rw [← hp_spec i, hall i, map_zero]
    rw [Algebra.smul_def] at hsi
    have hsne : ι (s : Polynomial K) ≠ 0 := by
      intro h0
      have hs0 : (s : Polynomial K) = 0 :=
        IsFractionRing.injective (Polynomial K) F (h0.trans (map_zero ι).symm)
      exact nonZeroDivisors.ne_zero s.property hs0
    exact (mul_eq_zero.mp hsi).resolve_left hsne
  have hMp : M *ᵥ p = 0 := by
    funext i
    apply IsFractionRing.injective (Polynomial K) F
    rw [Pi.zero_apply, map_zero]
    have h1 : ι ((M *ᵥ p) i) = (MF *ᵥ (fun j ↦ ι (p j))) i := by
      simp [Matrix.mulVec, dotProduct, MF, Matrix.map_apply, map_sum, map_mul]
    rw [h1]
    have h2 : (fun j ↦ ι (p j)) = (ι (s : Polynomial K)) • w := by
      ext j
      rw [hp_spec j, Algebra.smul_def, Pi.smul_apply, smul_eq_mul]
    rw [h2, Matrix.mulVec_smul, hMFw, smul_zero, Pi.zero_apply]
  let m : ℕ := Finset.univ.sup (fun i ↦ (p i).natDegree)
  let c : ℕ → V := fun k ↦ ∑ j, (p j).coeff k • b j
  refine ⟨m, c, (isPencilPolyKernel_iff A B m c).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    apply Finset.sum_eq_zero
    intro j _
    have hdeg : (p j).natDegree < k :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i ↦ (p i).natDegree) (Finset.mem_univ j)) hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_smul]
  · apply b.ext
    intro i
    have h0 := congrArg (Polynomial.lcoeff K 0) (congrFun hMp i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Pi.zero_apply, map_zero, map_sum, Polynomial.lcoeff_apply,
      add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, smul_eq_mul, mul_assoc,
      Polynomial.coeff_X_mul_zero, add_zero] at h0
    simp only [c, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply]
    simpa [MA, Matrix.of_apply, mul_comm] using h0
  · intro k
    apply b.ext
    intro i
    have hk := congrArg (Polynomial.lcoeff K (k + 1)) (congrFun hMp i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Pi.zero_apply, map_zero, map_sum, Polynomial.lcoeff_apply,
      add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, smul_eq_mul, mul_assoc,
      Polynomial.coeff_X_mul] at hk
    simp only [c, LinearMap.add_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [← Finset.sum_add_distrib]
    simpa [MA, MB, Matrix.of_apply, mul_comm] using hk
  · obtain ⟨i₀, hi₀⟩ := hp0
    refine ⟨(p i₀).natDegree,
      Finset.le_sup (f := fun i ↦ (p i).natDegree) (Finset.mem_univ i₀), ?_⟩
    intro hc0
    have hcoeff := congrArg (fun v ↦ b.equivFun v i₀) hc0
    simp only [c, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_zero, Pi.zero_apply] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hi₀ hcoeff

/-- Explicit `matA *ᵥ y` formulas on a Kronecker block `kronecker M`. -/
private lemma kronecker_matA_mulVec_lt {M : ℕ}
    (y : Fin (kronecker M : SkewPencilBlock K).dim → K) (i : ℕ) (hi : i < M) :
    ((kronecker M : SkewPencilBlock K).matA *ᵥ y) ⟨i, by simp; omega⟩ =
      y ⟨M + 1 + i, by simp; omega⟩ := by
  have h := kronecker_mulVec_first (K := K) (m := M) 1 0 y i (le_of_lt hi)
  simpa [hi] using h

private lemma kronecker_matA_mulVec_mid {M : ℕ}
    (y : Fin (kronecker M : SkewPencilBlock K).dim → K) :
    ((kronecker M : SkewPencilBlock K).matA *ᵥ y) ⟨M, by simp; omega⟩ = 0 := by
  have h := kronecker_mulVec_first (K := K) (m := M) 1 0 y M le_rfl
  simpa using h

private lemma kronecker_matA_mulVec_upper {M : ℕ}
    (y : Fin (kronecker M : SkewPencilBlock K).dim → K) (t : ℕ) (ht : t < M) :
    ((kronecker M : SkewPencilBlock K).matA *ᵥ y) ⟨M + 1 + t, by simp; omega⟩ =
      -y ⟨t, by simp; omega⟩ := by
  have h := kronecker_mulVec_last (K := K) (m := M) 1 0 y t ht
  simpa using h

/-- Explicit `matB *ᵥ y` formulas on a Kronecker block `kronecker M`. -/
private lemma kronecker_matB_mulVec_zero {M : ℕ}
    (y : Fin (kronecker M : SkewPencilBlock K).dim → K) :
    ((kronecker M : SkewPencilBlock K).matB *ᵥ y) ⟨0, by simp⟩ = 0 := by
  have h := kronecker_mulVec_first (K := K) (m := M) 0 1 y 0 (Nat.zero_le M)
  simpa using h

private lemma kronecker_matB_mulVec_pos {M : ℕ}
    (y : Fin (kronecker M : SkewPencilBlock K).dim → K) (i : ℕ) (hi0 : 0 < i) (hiM : i ≤ M) :
    ((kronecker M : SkewPencilBlock K).matB *ᵥ y) ⟨i, by simp; omega⟩ =
      y ⟨M + i, by simp; omega⟩ := by
  have h := kronecker_mulVec_first (K := K) (m := M) 0 1 y i hiM
  simpa [hi0] using h

private lemma kronecker_matB_mulVec_upper {M : ℕ}
    (y : Fin (kronecker M : SkewPencilBlock K).dim → K) (t : ℕ) (ht : t < M) :
    ((kronecker M : SkewPencilBlock K).matB *ᵥ y) ⟨M + 1 + t, by simp; omega⟩ =
      -y ⟨t + 1, by simp; omega⟩ := by
  have h := kronecker_mulVec_last (K := K) (m := M) 0 1 y t ht
  simpa using h

/-- Entry formula for `(kronecker M).matA`. -/
theorem kronecker_matA_apply {M : ℕ} (i j : Fin (kronecker M : SkewPencilBlock K).dim) :
    (kronecker M : SkewPencilBlock K).matA i j =
      if i.val < M ∧ j.val = M + 1 + i.val then 1
      else if j.val < M ∧ i.val = M + 1 + j.val then -1 else 0 := by
  have hmul : (kronecker M : SkewPencilBlock K).matA i j =
      ((kronecker M : SkewPencilBlock K).matA *ᵥ Pi.single j (1 : K)) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul]
  rcases i with ⟨i, hi_dim⟩
  simp only [dim] at hi_dim
  by_cases hi : i < M
  · rw [kronecker_matA_mulVec_lt _ i hi, Pi.single_apply]
    have h2 : ¬(j.val < M ∧ i = M + 1 + j.val) := by omega
    simp only [hi, true_and, h2, ↓reduceIte]
    by_cases hij : j.val = M + 1 + i
    · have hjEq : (⟨M + 1 + i, by simp; omega⟩ :
          Fin (kronecker M : SkewPencilBlock K).dim) = j := Fin.ext hij.symm
      simp [hij, hjEq]
    · have hjNe : (⟨M + 1 + i, by simp; omega⟩ :
          Fin (kronecker M : SkewPencilBlock K).dim) ≠ j := fun h ↦ hij (congrArg Fin.val h).symm
      simp [hij, hjNe]
  · by_cases him : i = M
    · subst i
      rw [kronecker_matA_mulVec_mid]
      have h2 : ¬(j.val < M ∧ M = M + 1 + j.val) := by omega
      simp [h2]
    · set t := i - (M + 1)
      have ht : t < M := by omega
      have hiEq : (⟨i, by simp; omega⟩ : Fin (kronecker M : SkewPencilBlock K).dim) =
          ⟨M + 1 + t, by simp; omega⟩ := Fin.ext (by simp [t]; omega)
      conv_lhs => rw [hiEq]
      rw [kronecker_matA_mulVec_upper _ t ht, Pi.single_apply]
      have h1 : ¬(i < M ∧ j.val = M + 1 + i) := by omega
      simp only [h1, ↓reduceIte]
      by_cases hjt : j.val = t
      · have hjEq : (⟨t, by simp; omega⟩ :
            Fin (kronecker M : SkewPencilBlock K).dim) = j := Fin.ext hjt.symm
        have h2 : j.val < M ∧ i = M + 1 + j.val := by omega
        simp [h2, hjEq]
      · have hjNe : (⟨t, by simp; omega⟩ :
            Fin (kronecker M : SkewPencilBlock K).dim) ≠ j := fun h ↦ hjt (congrArg Fin.val h).symm
        have h2 : ¬(j.val < M ∧ i = M + 1 + j.val) := by omega
        simp [h2, hjNe]

/-- Entry formula for `(kronecker M).matB`. -/
theorem kronecker_matB_apply {M : ℕ} (i j : Fin (kronecker M : SkewPencilBlock K).dim) :
    (kronecker M : SkewPencilBlock K).matB i j =
      if 0 < i.val ∧ i.val ≤ M ∧ j.val + 1 = M + 1 + i.val then 1
      else if 0 < j.val ∧ j.val ≤ M ∧ i.val + 1 = M + 1 + j.val then -1 else 0 := by
  have hmul : (kronecker M : SkewPencilBlock K).matB i j =
      ((kronecker M : SkewPencilBlock K).matB *ᵥ Pi.single j (1 : K)) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul]
  rcases i with ⟨i, hi_dim⟩
  simp only [dim] at hi_dim
  by_cases hi0 : i = 0
  · subst i
    rw [kronecker_matB_mulVec_zero]
    have h2 : ¬(0 < j.val ∧ j.val ≤ M ∧ 0 + 1 = M + 1 + j.val) := by omega
    simp [h2]
  · by_cases hiM : i ≤ M
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      rw [kronecker_matB_mulVec_pos _ i hipos hiM, Pi.single_apply]
      have h2 : ¬(0 < j.val ∧ j.val ≤ M ∧ i + 1 = M + 1 + j.val) := by omega
      simp only [hipos, hiM, true_and, h2, ↓reduceIte]
      by_cases hij : j.val + 1 = M + 1 + i
      · have hjEq : (⟨M + i, by simp; omega⟩ :
            Fin (kronecker M : SkewPencilBlock K).dim) = j := Fin.ext (by dsimp; omega)
        simp [hij, hjEq]
      · have hjNe : (⟨M + i, by simp; omega⟩ :
            Fin (kronecker M : SkewPencilBlock K).dim) ≠ j :=
          fun h ↦ hij (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hij, hjNe]
    · set t := i - (M + 1)
      have ht : t < M := by omega
      have hiEq : (⟨i, by simp; omega⟩ : Fin (kronecker M : SkewPencilBlock K).dim) =
          ⟨M + 1 + t, by simp; omega⟩ := Fin.ext (by simp [t]; omega)
      conv_lhs => rw [hiEq]
      rw [kronecker_matB_mulVec_upper _ t ht, Pi.single_apply]
      have h1 : ¬(0 < i ∧ i ≤ M ∧ j.val + 1 = M + 1 + i) := by omega
      simp only [h1, ↓reduceIte]
      by_cases hjt : j.val = t + 1
      · have hjEq : (⟨t + 1, by simp; omega⟩ :
            Fin (kronecker M : SkewPencilBlock K).dim) = j := Fin.ext hjt.symm
        have h2 : 0 < j.val ∧ j.val ≤ M ∧ i + 1 = M + 1 + j.val := by omega
        simp [h2, hjEq]
      · have hjNe : (⟨t + 1, by simp; omega⟩ :
            Fin (kronecker M : SkewPencilBlock K).dim) ≠ j := fun h ↦ hjt (congrArg Fin.val h).symm
        have h2 : ¬(0 < j.val ∧ j.val ≤ M ∧ i + 1 = M + 1 + j.val) := by omega
        simp [h2, hjNe]

/-- On a single Kronecker block `kronecker M` with `m ≤ M` and `1 ≤ m`, solve
`-(matB *ᵥ y j) + (matA *ᵥ y (j + 1)) = rhs j` for all `j : Fin (m - 1)`. -/
private lemma exists_kronecker_block_solution {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    (rhs : Fin (m - 1) → Fin (kronecker M : SkewPencilBlock K).dim → K) :
    ∃ y : Fin m → Fin (kronecker M : SkewPencilBlock K).dim → K,
      ∀ (j : Fin (m - 1)),
        -((kronecker M : SkewPencilBlock K).matB *ᵥ y ⟨j.val, by omega⟩) +
          ((kronecker M : SkewPencilBlock K).matA *ᵥ y ⟨j.val + 1, by omega⟩) = rhs j := by
  let β : ℕ → ℕ → K := fun j i ↦
    if hj : j < m - 1 then
      if hi : i ≤ M then rhs ⟨j, hj⟩ ⟨i, by simp; omega⟩ else 0
    else 0
  let α : ℕ → ℕ → K := fun j t ↦
    if hj : j < m - 1 then
      if ht : t < M then rhs ⟨j, hj⟩ ⟨M + 1 + t, by simp; omega⟩ else 0
    else 0
  let a : ℕ → ℕ → K := fun j i ↦
    -∑ s ∈ Finset.range j, α s (i + j - 1 - s)
  let b : ℕ → ℕ → K := fun j t ↦
    if t < j then ∑ s ∈ Finset.range (t + 1), β (j - 1 - s) (t - s)
    else -∑ s ∈ Finset.range (m - 1 - j), β (j + s) (t + 1 + s)
  let y : Fin m → Fin (kronecker M : SkewPencilBlock K).dim → K := fun j k ↦
    if k.val ≤ M then a j.val k.val else b j.val (k.val - (M + 1))
  refine ⟨y, fun j ↦ ?_⟩
  ext ⟨k, hk⟩
  simp only [Pi.add_apply, Pi.neg_apply]
  by_cases hk0 : k = 0
  · subst hk0
    rw [kronecker_matB_mulVec_zero, neg_zero, zero_add,
      kronecker_matA_mulVec_lt _ 0 (by omega)]
    have hge : ¬(M + 1 + 0 ≤ M) := by omega
    simp only [y, hge, ↓reduceIte, Nat.add_sub_cancel_left]
    have hlt : 0 < j.val + 1 := Nat.succ_pos _
    simp only [b, hlt, ↓reduceIte, Nat.add_sub_cancel]
    simp [β, j.isLt]
  · by_cases hkM : k < M
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [kronecker_matB_mulVec_pos _ k hkpos (le_of_lt hkM),
        kronecker_matA_mulVec_lt _ k hkM]
      have h1 : ¬(M + k ≤ M) := by omega
      have h2 : ¬(M + 1 + k ≤ M) := by omega
      simp only [y, h1, h2, ↓reduceIte]
      have hsub1 : M + k - (M + 1) = k - 1 := by omega
      have hsub2 : M + 1 + k - (M + 1) = k := by omega
      rw [hsub1, hsub2]
      by_cases hkj : k ≤ j.val
      · have hlt1 : k - 1 < j.val := by omega
        have hlt2 : k < j.val + 1 := by omega
        simp only [b, hlt1, hlt2, ↓reduceIte]
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
        have hsum : ∑ s ∈ Finset.range (k + 1), β (j.val + 1 - 1 - s) (k - s) =
            β j.val k + ∑ s ∈ Finset.range k, β (j.val - 1 - s) (k - 1 - s) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.add_sub_cancel, Nat.sub_zero]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          have hs1 : j.val - (s + 1) = j.val - 1 - s := by omega
          have hs2 : k - (s + 1) = k - 1 - s := by omega
          rw [hs1, hs2]
        rw [hsum]
        have hβ : β j.val k = rhs j ⟨k, hk⟩ := by
          simp [β, j.isLt, le_of_lt hkM]
        rw [hβ]; ring
      · have hge1 : ¬(k - 1 < j.val) := by omega
        have hge2 : ¬(k < j.val + 1) := by omega
        simp only [b, hge1, hge2, ↓reduceIte, neg_neg]
        have hrange : m - 1 - j.val = (m - 1 - (j.val + 1)) + 1 := by omega
        rw [hrange, Finset.sum_range_succ']
        have htail : ∑ s ∈ Finset.range (m - 1 - (j.val + 1)),
            β (j.val + (s + 1)) (k - 1 + 1 + (s + 1)) =
            ∑ s ∈ Finset.range (m - 1 - (j.val + 1)), β (j.val + 1 + s) (k + 1 + s) := by
          apply Finset.sum_congr rfl
          intro s _
          have hs1 : j.val + (s + 1) = j.val + 1 + s := by omega
          have hs2 : k - 1 + 1 + (s + 1) = k + 1 + s := by omega
          rw [hs1, hs2]
        have hhead : β (j.val + 0) (k - 1 + 1 + 0) = rhs j ⟨k, hk⟩ := by
          have hk' : k - 1 + 1 + 0 = k := by omega
          rw [add_zero, hk']
          simp [β, j.isLt, le_of_lt hkM]
        rw [htail, hhead]; ring
    · by_cases hkEq : k = M
      · have hEqM : (⟨k, hk⟩ : Fin (kronecker M : SkewPencilBlock K).dim) =
            ⟨M, by simp; omega⟩ := Fin.ext hkEq
        rw [hEqM, kronecker_matB_mulVec_pos _ M (by omega) le_rfl,
          kronecker_matA_mulVec_mid, add_zero]
        have h1 : ¬(M + M ≤ M) := by omega
        simp only [y, h1, ↓reduceIte]
        have hsub : M + M - (M + 1) = M - 1 := by omega
        rw [hsub]
        have hge : ¬(M - 1 < j.val) := by omega
        simp only [b, hge, ↓reduceIte, neg_neg]
        have hrange : m - 1 - j.val = (m - 1 - (j.val + 1)) + 1 := by omega
        rw [hrange, Finset.sum_range_succ']
        have hzero : ∑ s ∈ Finset.range (m - 1 - (j.val + 1)),
            β (j.val + (s + 1)) (M - 1 + 1 + (s + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro s _
          have hgt : ¬(M - 1 + 1 + (s + 1) ≤ M) := by omega
          simp [β, hgt]
        rw [hzero, zero_add]
        have hhead : β (j.val + 0) (M - 1 + 1 + 0) = rhs j ⟨M, by simp; omega⟩ := by
          have hM' : M - 1 + 1 + 0 = M := by omega
          rw [add_zero, hM']
          simp [β, j.isLt]
        exact hhead
      · set t := k - (M + 1)
        have ht : t < M := by
          simp only [dim] at hk
          omega
        have hkdef : k = M + 1 + t := by omega
        have hEqk : (⟨k, hk⟩ : Fin (kronecker M : SkewPencilBlock K).dim) =
            ⟨M + 1 + t, by simp; omega⟩ := Fin.ext hkdef
        rw [hEqk, kronecker_matB_mulVec_upper _ t ht,
          kronecker_matA_mulVec_upper _ t ht, neg_neg]
        have hle1 : t + 1 ≤ M := by omega
        have hle2 : t ≤ M := le_of_lt ht
        simp only [y, hle1, hle2, ↓reduceIte, a]
        rw [Finset.sum_range_succ]
        have htail : ∑ s ∈ Finset.range j.val, α s (t + (j.val + 1) - 1 - s) =
            ∑ s ∈ Finset.range j.val, α s (t + 1 + j.val - 1 - s) := by
          apply Finset.sum_congr rfl
          intro s _
          congr 1; omega
        rw [htail]
        have hlast : α j.val (t + (j.val + 1) - 1 - j.val) = rhs j ⟨M + 1 + t, by simp; omega⟩ := by
          have hs : t + (j.val + 1) - 1 - j.val = t := by omega
          rw [hs]
          simp [α, j.isLt, ht]
        rw [hlast]; ring

/-- On a canonical pure Kronecker pencil whose blocks all have `m ≤ b.halfIndex`, solve
`B y_j - A y_{j+1} = ψ_j` for all `j : Fin (m - 1)`. -/
theorem exists_canonical_kronecker_solution {m : ℕ} (hm : 1 ≤ m)
    (blocks : List (SkewPencilBlock K))
    (hKron : ∀ b ∈ blocks, b.IsKronecker)
    (hmin : ∀ b ∈ blocks, m ≤ b.halfIndex)
    (ψ : Fin (m - 1) → Module.Dual K (SkewPencilCarrier K blocks)) :
    ∃ y : Fin m → SkewPencilCarrier K blocks,
      ∀ j : Fin (m - 1),
        canonicalPencilB blocks (y ⟨j.val, by omega⟩) -
          canonicalPencilA blocks (y ⟨j.val + 1, by omega⟩) = ψ j := by
  have hblock : ∀ idx : Fin blocks.length,
      ∃ y_idx : Fin m → Fin (blocks.get idx).dim → K,
        ∀ j : Fin (m - 1),
          -((blocks.get idx).matB *ᵥ y_idx ⟨j.val, by omega⟩) +
            ((blocks.get idx).matA *ᵥ y_idx ⟨j.val + 1, by omega⟩) =
              fun k ↦ ψ j (Pi.single idx (Pi.single k 1)) := by
    intro idx
    have hmem : blocks.get idx ∈ blocks := List.get_mem blocks idx
    have hk : (blocks.get idx).IsKronecker := hKron _ hmem
    have hle : m ≤ (blocks.get idx).halfIndex := hmin _ hmem
    have hsolve : ∀ (b : SkewPencilBlock K), b.IsKronecker → m ≤ b.halfIndex →
        ∀ (rhs : Fin (m - 1) → Fin b.dim → K),
          ∃ y_b : Fin m → Fin b.dim → K,
            ∀ j : Fin (m - 1),
              -(b.matB *ᵥ y_b ⟨j.val, by omega⟩) + (b.matA *ᵥ y_b ⟨j.val + 1, by omega⟩) =
                  rhs j := by
      intro b hbk hble rhs
      cases b with
      | kronecker M => exact exists_kronecker_block_solution hm (by simpa using hble) rhs
      | jordanFinite _ _ => simp at hbk
      | jordanInfty _ => simp at hbk
    exact hsolve (blocks.get idx) hk hle (fun j k ↦ ψ j (Pi.single idx (Pi.single k 1)))
  choose y_idx hy_idx using hblock
  refine ⟨fun j idx ↦ y_idx idx j, fun j ↦ ?_⟩
  apply LinearMap.ext; intro x
  simp only [LinearMap.sub_apply, canonicalPencilB_apply, canonicalPencilA_apply]
  have hx : x = ∑ idx : Fin blocks.length,
      ∑ k : Fin (blocks.get idx).dim, x idx k • Pi.single idx (Pi.single k (1 : K)) := by
    ext idx k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single idx]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hk'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro idx' _ hidx'
      apply Finset.sum_eq_zero
      intro k' _
      simp [hidx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
  congr 1; ext idx
  have hdot : ∀ (M : Matrix (Fin (blocks.get idx).dim) (Fin (blocks.get idx).dim) K)
      (hT : Mᵀ = -M) (u v : Fin (blocks.get idx).dim → K),
      dotProduct u (M *ᵥ v) = -dotProduct v (M *ᵥ u) := by
    intro M hT u v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    congr 1; ext j
    rw [← Finset.sum_neg_distrib]
    congr 1; ext i
    have hji : M i j = -M j i := by
      have h := congrFun (congrFun hT j) i
      simpa [Matrix.transpose_apply] using h
    rw [hji]; ring
  rw [hdot _ (blocks.get idx).transpose_matB, hdot _ (blocks.get idx).transpose_matA]
  have hcomb : -dotProduct (x idx) ((blocks.get idx).matB *ᵥ y_idx idx ⟨j.val, by omega⟩) -
      -dotProduct (x idx) ((blocks.get idx).matA *ᵥ y_idx idx ⟨j.val + 1, by omega⟩) =
      dotProduct (x idx) (-((blocks.get idx).matB *ᵥ y_idx idx ⟨j.val, by omega⟩) +
        ((blocks.get idx).matA *ᵥ y_idx idx ⟨j.val + 1, by omega⟩)) := by
    simp only [dotProduct, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  rw [hcomb, hy_idx idx j]
  rfl

/-- Closed-form solution to the coupled skew-symmetric shift equations
`c i j - c j i = α i j` and `c i (j + 1) - c j (i + 1) = β i j` for skew-symmetric `α, β`. -/
theorem exists_isotropic_shift_coeffs {m : ℕ}
    (α β : Fin m → Fin m → K)
    (hα_diag : ∀ i, α i i = 0) (hα_skew : ∀ i j, α j i = -α i j)
    (hβ_diag : ∀ i, β i i = 0) (hβ_skew : ∀ i j, β j i = -β i j) :
    ∃ c : Fin m → Fin (m + 1) → K,
      (∀ i j : Fin m, c i j.castSucc - c j i.castSucc = α i j) ∧
      (∀ i j : Fin m, c i j.succ - c j i.succ = β i j) := by
  let αe : ℕ → ℕ → K := fun a b ↦
    if ha : a < m then if hb : b < m then α ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  let βe : ℕ → ℕ → K := fun a b ↦
    if ha : a < m then if hb : b < m then β ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  let f : ℕ → ℕ → K := fun a b ↦
    ∑ t ∈ Finset.Icc (a + 1) ((a + b) / 2), (βe (t - 1) (a + b - t) - αe t (a + b - t))
  let c : Fin m → Fin (m + 1) → K := fun i k ↦
    if i.val ≤ (i.val + k.val) / 2 then f i.val k.val else f k.val i.val - αe k.val i.val
  have h1 : ∀ i j : Fin m, c i j.castSucc - c j i.castSucc = α i j := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hi : i.val ≤ (i.val + j.val) / 2 := by omega
      have hj : ¬(j.val ≤ (j.val + i.val) / 2) := by omega
      simp only [c, Fin.val_castSucc, hi, hj, ↓reduceIte]
      have hαe : αe i.val j.val = α i j := by simp [αe, i.isLt, j.isLt]
      rw [hαe]; ring
    · have heq : i = j := Fin.ext hij
      subst heq
      rw [sub_self, hα_diag]
    · have hi : ¬(i.val ≤ (i.val + j.val) / 2) := by omega
      have hj : j.val ≤ (j.val + i.val) / 2 := by omega
      simp only [c, Fin.val_castSucc, hi, hj, ↓reduceIte]
      have hαe : αe j.val i.val = α j i := by simp [αe, i.isLt, j.isLt]
      rw [hαe, hα_skew i j]; ring
  have h2 : ∀ i j : Fin m, c i j.succ - c j i.succ = β i j := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hi : i.val ≤ (i.val + (j.val + 1)) / 2 := by omega
      by_cases hstep : j.val = i.val + 1
      · have hj : j.val ≤ (j.val + (i.val + 1)) / 2 := by omega
        simp only [c, Fin.val_succ, hi, hj, ↓reduceIte, f]
        have hmid1 : (i.val + (j.val + 1)) / 2 = i.val + 1 := by omega
        have hmid2 : (j.val + (i.val + 1)) / 2 = i.val + 1 := by omega
        rw [hmid1, hmid2, Finset.Icc_self, Finset.sum_singleton]
        have hemp : Finset.Icc (j.val + 1) (i.val + 1) = ∅ :=
          Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, sub_zero]
        have hs1 : i.val + 1 - 1 = i.val := by omega
        have hs2 : i.val + (j.val + 1) - (i.val + 1) = j.val := by omega
        rw [hs1, hs2]
        have hβe : βe i.val j.val = β i j := by simp [βe, i.isLt, j.isLt]
        have hαe : αe (i.val + 1) j.val = 0 := by
          have hj1 : j = ⟨i.val + 1, by omega⟩ := Fin.ext hstep
          simp [αe, j.isLt, show i.val + 1 < m by omega, ← hj1, hα_diag]
        rw [hβe, hαe, sub_zero]
      · have hj : ¬(j.val ≤ (j.val + (i.val + 1)) / 2) := by omega
        simp only [c, Fin.val_succ, hi, hj, ↓reduceIte]
        have hfstep : f i.val (j.val + 1) =
            (βe i.val j.val - αe (i.val + 1) j.val) + f (i.val + 1) j.val := by
          simp only [f]
          have hsum_eq : i.val + (j.val + 1) = (i.val + 1) + j.val := by omega
          rw [hsum_eq]
          have hle : i.val + 1 ≤ ((i.val + 1) + j.val) / 2 := by omega
          rw [← Finset.insert_Icc_add_one_left_eq_Icc hle,
            Finset.sum_insert (by simp)]
          have hs1 : i.val + 1 - 1 = i.val := by omega
          have hs2 : i.val + 1 + j.val - (i.val + 1) = j.val := by omega
          rw [hs1, hs2]
        rw [hfstep]
        have hβe : βe i.val j.val = β i j := by simp [βe, i.isLt, j.isLt]
        rw [hβe]; ring
    · have heq : i = j := Fin.ext hij
      subst heq
      rw [sub_self, hβ_diag]
    · have hj : j.val ≤ (j.val + (i.val + 1)) / 2 := by omega
      have hswap : c j i.succ - c i j.succ = β j i := by
        by_cases hstep : i.val = j.val + 1
        · have hi : i.val ≤ (i.val + (j.val + 1)) / 2 := by omega
          simp only [c, Fin.val_succ, hi, hj, ↓reduceIte, f]
          have hmid1 : (j.val + (i.val + 1)) / 2 = j.val + 1 := by omega
          have hmid2 : (i.val + (j.val + 1)) / 2 = j.val + 1 := by omega
          rw [hmid1, hmid2, Finset.Icc_self, Finset.sum_singleton]
          have hemp : Finset.Icc (i.val + 1) (j.val + 1) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, sub_zero]
          have hs1 : j.val + 1 - 1 = j.val := by omega
          have hs2 : j.val + (i.val + 1) - (j.val + 1) = i.val := by omega
          rw [hs1, hs2]
          have hβe : βe j.val i.val = β j i := by simp [βe, i.isLt, j.isLt]
          have hαe : αe (j.val + 1) i.val = 0 := by
            have hi1 : i = ⟨j.val + 1, by omega⟩ := Fin.ext hstep
            simp [αe, i.isLt, show j.val + 1 < m by omega, ← hi1, hα_diag]
          rw [hβe, hαe, sub_zero]
        · have hi : ¬(i.val ≤ (i.val + (j.val + 1)) / 2) := by omega
          simp only [c, Fin.val_succ, hi, hj, ↓reduceIte]
          have hfstep : f j.val (i.val + 1) =
              (βe j.val i.val - αe (j.val + 1) i.val) + f (j.val + 1) i.val := by
            simp only [f]
            have hsum_eq : j.val + (i.val + 1) = (j.val + 1) + i.val := by omega
            rw [hsum_eq]
            have hle : j.val + 1 ≤ ((j.val + 1) + i.val) / 2 := by omega
            rw [← Finset.insert_Icc_add_one_left_eq_Icc hle,
              Finset.sum_insert (by simp)]
            have hs1 : j.val + 1 - 1 = j.val := by omega
            have hs2 : j.val + 1 + i.val - (j.val + 1) = i.val := by omega
            rw [hs1, hs2]
          rw [hfstep]
          have hβe : βe j.val i.val = β j i := by simp [βe, i.isLt, j.isLt]
          rw [hβe]; ring
      rw [hβ_skew i j] at hswap
      linear_combination -hswap
  exact ⟨c, h1, h2⟩

/-- Surjectivity of evaluation along linearly independent functionals `φ : Fin m → Dual K V`. -/
theorem exists_dual_vectors_of_linearIndependent {m : ℕ}
    (φ : Fin m → Module.Dual K V) (hli : LinearIndependent K φ) :
    ∃ w : Fin m → V, ∀ i j : Fin m, φ i (w j) = if i = j then 1 else 0 := by
  let Φ : V →ₗ[K] (Fin m → K) :=
    { toFun := fun v i ↦ φ i v
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun r v ↦ by ext i; simp }
  have hsurj : Function.Surjective Φ := by
    by_contra hnsurj
    have hlt : LinearMap.range Φ ≠ ⊤ := fun htop ↦
      hnsurj (LinearMap.range_eq_top.mp htop)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
    have hCne : C ≠ ⊥ := by
      intro hbot
      apply hlt
      simpa [hbot] using hC.sup_eq_top
    obtain ⟨x₀, hx₀C, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
    let bC := Module.Basis.ofVectorSpace K C
    have hC_pos : ∃ i₀, bC.repr ⟨x₀, hx₀C⟩ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx₀0
      have h0 : (⟨x₀, hx₀C⟩ : C) = 0 := bC.repr.injective (by ext i; simp [hall i])
      exact congrArg Subtype.val h0
    obtain ⟨i₀, hi₀⟩ := hC_pos
    let ψ : Module.Dual K (Fin m → K) :=
      (bC.coord i₀).comp (Submodule.projectionOnto C (LinearMap.range Φ) hC.symm)
    have hψ0 : ψ ≠ 0 := by
      intro h0
      have h1 := LinearMap.congr_fun h0 x₀
      have hproj : Submodule.projectionOnto C (LinearMap.range Φ) hC.symm x₀ = ⟨x₀, hx₀C⟩ :=
        Submodule.projectionOnto_apply_left hC.symm ⟨x₀, hx₀C⟩
      simp only [ψ, LinearMap.comp_apply, hproj, Module.Basis.coord_apply,
        LinearMap.zero_apply] at h1
      exact hi₀ h1
    have hψker : ∀ y ∈ LinearMap.range Φ, ψ y = 0 := by
      intro y hy
      have hproj : Submodule.projectionOnto C (LinearMap.range Φ) hC.symm y = 0 :=
        Submodule.projectionOnto_apply_right hC.symm ⟨y, hy⟩
      simp [ψ, hproj]
    let c : Fin m → K := fun i ↦ ψ (Pi.single i 1)
    have hc0 : ∑ i : Fin m, c i • φ i = 0 := by
      ext v
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hv : Φ v = ∑ i : Fin m, φ i v • Pi.single i (1 : K) := by
        ext j; simp [Φ, Pi.single_apply]
      have h0 : ψ (Φ v) = 0 := hψker (Φ v) ⟨v, rfl⟩
      rw [hv, map_sum] at h0
      simpa [c, map_smul, smul_eq_mul, mul_comm] using h0
    have hall := Fintype.linearIndependent_iff.mp hli c hc0
    apply hψ0
    apply LinearMap.ext; intro x
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : K) := by
      ext j; simp [Pi.single_apply]
    rw [hx, map_sum]
    simp [c, map_smul, hall]
  choose w hw using fun j : Fin m ↦ hsurj (Pi.single j 1)
  refine ⟨w, fun i j ↦ ?_⟩
  have h := congrFun (hw j) i
  simpa [Φ, Pi.single_apply, eq_comm] using h

/-- Inductive step when a nonzero common kernel vector `v₀ ∈ ker A ∩ ker B` exists (`m = 0`). -/
theorem step_m_zero [FiniteDimensional K V]
    {A B : BilinForm K V} (hA : A.IsAlt) (hB : B.IsAlt) {r : ℕ}
    (hr : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      Module.finrank K (LinearMap.ker (μ • A + lam • B)) = r + 1)
    {v₀ : V} (hv₀ : v₀ ≠ 0) (hAv₀ : A v₀ = 0) (hBv₀ : B v₀ = 0)
    (ih : ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {A' B' : BilinForm K W}, A'.IsAlt → B'.IsAlt →
      (∀ μ lam : K, (μ, lam) ≠ (0, 0) →
        Module.finrank K (LinearMap.ker (μ • A' + lam • B')) = r) →
      ∃ blocks : List (SkewPencilBlock K),
        (∀ b ∈ blocks, b.IsKronecker) ∧
        Nonempty (SkewPencilEquiv A' B' (canonicalPencilA blocks) (canonicalPencilB blocks))) :
    ∃ blocks : List (SkewPencilBlock K),
      (∀ b ∈ blocks, b.IsKronecker) ∧
      Nonempty (SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks)) := by
  let K₁ : Submodule K V := K ∙ v₀
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl K₁
  have hK₁_le : ∀ μ lam : K, K₁ ≤ LinearMap.ker (μ • A + lam • B) := by
    intro μ lam x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [LinearMap.mem_ker]
    ext y
    simp [hAv₀, hBv₀]
  have hW_finrank : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      Module.finrank K (LinearMap.ker (μ • A.restrict W + lam • B.restrict W)) = r := by
    intro μ lam hne
    let L : BilinForm K V := μ • A + lam • B
    let LW : BilinForm K W := μ • A.restrict W + lam • B.restrict W
    have hL_ker_eq : ∀ w : W, w ∈ LinearMap.ker LW ↔ (w : V) ∈ LinearMap.ker L := by
      intro w
      constructor
      · intro hw
        rw [LinearMap.mem_ker] at hw ⊢
        ext x
        have hx : x ∈ K₁ ⊔ W := by rw [hcompl.sup_eq_top]; trivial
        obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
        have hLk : L (w : V) k = 0 := by
          have hLalt : L.IsAlt := fun z ↦ by simp [L, hA z, hB z]
          rw [isAlt_swap hLalt]
          have hkm : k ∈ LinearMap.ker L := hK₁_le μ lam hk
          rw [LinearMap.mem_ker] at hkm
          simp [hkm]
        have hLu : L (w : V) u = 0 := by
          have h := LinearMap.congr_fun hw ⟨u, hu⟩
          simpa [LW, L] using h
        rw [map_add, hLk, hLu, add_zero, LinearMap.zero_apply]
      · intro hw
        rw [LinearMap.mem_ker] at hw ⊢
        ext u
        have h := LinearMap.congr_fun hw (u : V)
        simpa [LW, L] using h
    let eKer : LinearMap.ker L ≃ₗ[K] K₁ × LinearMap.ker LW :=
      { toFun := fun ⟨x, hx⟩ ↦
          let p := (Submodule.prodEquivOfIsCompl K₁ W hcompl).symm x
          (p.1, ⟨p.2, (hL_ker_eq p.2).mpr (by
            have hsum : (p.1 : V) + (p.2 : V) = x := by
              simpa [p] using (Submodule.prodEquivOfIsCompl K₁ W hcompl).apply_symm_apply x
            have hp2 : (p.2 : V) = x - (p.1 : V) := by rw [← hsum, add_sub_cancel_left]
            rw [hp2]
            exact Submodule.sub_mem _ hx (hK₁_le μ lam p.1.property))⟩)
        invFun := fun ⟨k, w⟩ ↦ ⟨(k : V) + (w.val : V),
          Submodule.add_mem _ (hK₁_le μ lam k.property) ((hL_ker_eq w.val).mp w.property)⟩
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp
        map_smul' := fun _ ⟨_, _⟩ ↦ by ext <;> simp
        left_inv := fun ⟨x, _⟩ ↦ by
          ext
          simpa using (Submodule.prodEquivOfIsCompl K₁ W hcompl).apply_symm_apply x
        right_inv := fun ⟨k, w⟩ ↦ by
          ext
          · have h := (Submodule.prodEquivOfIsCompl K₁ W hcompl).symm_apply_apply (k, w.val)
            exact congrArg (fun p : K₁ × W ↦ (p.1 : V)) h
          · have h := (Submodule.prodEquivOfIsCompl K₁ W hcompl).symm_apply_apply (k, w.val)
            exact congrArg (fun p : K₁ × W ↦ (p.2 : V)) h }
    have hdim := LinearEquiv.finrank_eq eKer
    rw [hr μ lam hne, Module.finrank_prod, finrank_span_singleton hv₀] at hdim
    change Module.finrank K (LinearMap.ker LW) = r
    omega
  obtain ⟨blocks', hKron', ⟨eW⟩⟩ :=
    ih (W := W) (A' := A.restrict W) (B' := B.restrict W)
      (fun w ↦ hA (w : V)) (fun w ↦ hB (w : V)) hW_finrank
  refine ⟨kronecker 0 :: blocks', ?_, ⟨?_⟩⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp
    · exact hKron' b hb'
  · have hv_li : LinearIndependent K
        (fun _ : Fin (kronecker 0 : SkewPencilBlock K).dim ↦ v₀) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [Finset.sum_eq_single i] at hg
      · exact (smul_eq_zero.mp hg).resolve_right hv₀
      · intro j _ hji
        exfalso
        apply hji
        have hj0 : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
        exact hj0.trans hi0.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    refine skewPencilEquivCons hA hB hcompl ?_ ?_ (fun _ ↦ v₀)
      (fun _ ↦ Submodule.subset_span (Set.mem_singleton v₀)) hv_li ?_ ?_ ?_ eW
    · intro x hx y _
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [hAv₀]
    · intro x hx y _
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [hBv₀]
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, rfl⟩
        exact Submodule.subset_span (Set.mem_singleton v₀)
      · rw [Submodule.span_le]
        rintro _ rfl
        exact Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩
    · intro i j
      simp [hAv₀, kronecker_matA_apply]
    · intro i j
      have hi : ¬(0 < i.val ∧ i.val ≤ 0 ∧ j.val + 1 = 0 + 1 + i.val) := by omega
      have hj : ¬(0 < j.val ∧ j.val ≤ 0 ∧ i.val + 1 = 0 + 1 + j.val) := by omega
      rw [hBv₀, LinearMap.zero_apply, kronecker_matB_apply]
      simp only [hi, hj, ↓reduceIte]

/-- Assemble a Kronecker block `kronecker m` (`m > 0`) and its orthogonal complement `W ≃ Vbar`
from a totally isotropic polynomial kernel chain `u : Fin (m + 1) → V` and a totally isotropic dual
chain `w'' : Fin m → V` satisfying the Kronecker chain relations. -/
theorem step_m_pos_assemble
    {A B : BilinForm K V} (hA : A.IsAlt) (hB : B.IsAlt)
    {m : ℕ} (hm : 0 < m)
    {u : Fin (m + 1) → V} (hu_li : LinearIndependent K u)
    (hAum : A (u ⟨m, Nat.lt_succ_self m⟩) = 0)
    (hBu0 : B (u 0) = 0)
    (hAuu : ∀ i j : Fin (m + 1), A (u i) (u j) = 0)
    (hBuu : ∀ i j : Fin (m + 1), B (u i) (u j) = 0)
    {w'' : Fin m → V}
    (hw''_dual : ∀ i j : Fin m, A (u i.castSucc) (w'' j) = if i = j then 1 else 0)
    (hBu_w'' : ∀ i j : Fin m, B (u i.succ) (w'' j) = if i = j then 1 else 0)
    (hw''_isoA : ∀ i j : Fin m, A (w'' i) (w'' j) = 0)
    (hw''_isoB : ∀ i j : Fin m, B (w'' i) (w'' j) = 0)
    (hw''_chain_all : ∀ j : Fin (m - 1),
      B (w'' ⟨j.val, by omega⟩) = A (w'' ⟨j.val + 1, by omega⟩))
    (hU_le_Uperp : Submodule.span K (Set.range u) ≤
      ⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)))
    (hAU_perp : ∀ x ∈ Submodule.span K (Set.range u),
      ∀ y ∈ ⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)), A x y = 0)
    (hBU_perp : ∀ x ∈ Submodule.span K (Set.range u),
      ∀ y ∈ ⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)), B x y = 0)
    {blocks' : List (SkewPencilBlock K)} (hKron' : ∀ b ∈ blocks', b.IsKronecker)
    {Abar Bbar : BilinForm K
      (↥(⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V) ⧸
        (Submodule.span K (Set.range u)).comap
          (⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V).subtype)}
    (hAbar_apply : ∀ x y : ↥(⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V),
      Abar (((Submodule.span K (Set.range u)).comap
        (⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V).subtype).mkQ x)
        (((Submodule.span K (Set.range u)).comap
          (⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V).subtype).mkQ y) = A x y)
    (hBbar_apply : ∀ x y : ↥(⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V),
      Bbar (((Submodule.span K (Set.range u)).comap
        (⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V).subtype).mkQ x)
        (((Submodule.span K (Set.range u)).comap
          (⨅ i : Fin m, LinearMap.ker (A (u i.castSucc)) : Submodule K V).subtype).mkQ y) = B x y)
    (eBar : SkewPencilEquiv Abar Bbar (canonicalPencilA blocks') (canonicalPencilB blocks')) :
    ∃ blocks : List (SkewPencilBlock K),
      (∀ b ∈ blocks, b.IsKronecker) ∧
      Nonempty (SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks)) := by
  let φ : Fin m → Module.Dual K V := fun i ↦ A (u i.castSucc)
  let U : Submodule K V := Submodule.span K (Set.range u)
  let Uperp : Submodule K V := ⨅ i : Fin m, LinearMap.ker (φ i)
  let U' : Submodule K Uperp := U.comap Uperp.subtype
  let Vbar := Uperp ⧸ U'
  let q : Uperp →ₗ[K] Vbar := U'.mkQ
  let vBasis : Fin (kronecker m : SkewPencilBlock K).dim → V := fun k ↦
    if hk : k.val ≤ m then u ⟨k.val, by omega⟩
    else w'' ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩
  let K₁ : Submodule K V := Submodule.span K (Set.range vBasis)
  let W : Submodule K V :=
    Uperp ⊓ (⨅ i : Fin m, LinearMap.ker (A (w'' i))) ⊓
      LinearMap.ker (B (w'' ⟨m - 1, by omega⟩))
  let π : V →ₗ[K] V :=
    { toFun := fun v ↦
        (∑ i : Fin m, (-A (w'' i) v) • u i.castSucc) +
          (-B (w'' ⟨m - 1, by omega⟩) v) • u ⟨m, Nat.lt_succ_self m⟩ +
          ∑ j : Fin m, φ j v • w'' j
      map_add' := fun x y ↦ by
        simp only [map_add, neg_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r x ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_add,
          smul_smul, mul_neg] }
  have hπ_mem : ∀ v : V, π v ∈ K₁ := by
    intro v
    have hu_mem : ∀ i : Fin (m + 1), u i ∈ K₁ := fun i ↦ by
      refine Submodule.subset_span ⟨⟨i.val, by simp only [dim_kronecker]; omega⟩, ?_⟩
      simp [vBasis, show i.val ≤ m by omega]
    have hw_mem : ∀ j : Fin m, w'' j ∈ K₁ := fun j ↦ by
      refine Submodule.subset_span ⟨⟨m + 1 + j.val, by simp only [dim_kronecker]; omega⟩, ?_⟩
      simp [vBasis, show ¬(m + 1 + j.val ≤ m) by omega]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu_mem _))
        (Submodule.smul_mem _ _ (hu_mem _)))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw_mem _))
  have hsub_memW : ∀ v : V, v - π v ∈ W := by
    intro v
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hφπ : φ i (π v) = φ i v := by
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
          show ∀ k : Fin (m + 1), φ i (u k) = 0 from fun k ↦ hAuu i.castSucc k,
          mul_zero, Finset.sum_const_zero, zero_add, show ∀ j, φ i (w'' j) = if i = j then 1 else 0
            from hw''_dual i,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hφπ, sub_self]
    · refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hAπ : A (w'' i) (π v) = A (w'' i) v := by
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
          hw''_isoA, mul_zero, Finset.sum_const_zero, add_zero]
        have hAwm : A (w'' i) (u ⟨m, Nat.lt_succ_self m⟩) = 0 := by
          rw [isAlt_swap hA, hAum, LinearMap.zero_apply, neg_zero]
        rw [hAwm, mul_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · rw [isAlt_swap hA (w'' i) (u i.castSucc), hw''_dual]
          simp
        · intro k _ hne
          rw [isAlt_swap hA (w'' i) (u k.castSucc), hw''_dual]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hAπ, sub_self]
    · change v - π v ∈ LinearMap.ker (B (w'' ⟨m - 1, by omega⟩))
      rw [LinearMap.mem_ker, map_sub]
      have hBπ : B (w'' ⟨m - 1, by omega⟩) (π v) = B (w'' ⟨m - 1, by omega⟩) v := by
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
          hw''_isoB, mul_zero, Finset.sum_const_zero, add_zero]
        have hsum0 : ∑ i : Fin m, -A (w'' i) v * B (w'' ⟨m - 1, by omega⟩) (u i.castSucc) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [isAlt_swap hB (w'' ⟨m - 1, by omega⟩) (u i.castSucc)]
          rcases Fin.eq_zero_or_eq_succ i.castSucc with h0 | ⟨i', hi'⟩
          · rw [h0, hBu0, LinearMap.zero_apply, neg_zero, mul_zero]
          · rw [hi', hBu_w'']
            have hne : i' ≠ ⟨m - 1, by omega⟩ := by
              intro heq
              have hv := congrArg Fin.val hi'
              simp [heq] at hv
              omega
            simp [hne]
        rw [hsum0, zero_add, isAlt_swap hB (w'' ⟨m - 1, by omega⟩) (u ⟨m, Nat.lt_succ_self m⟩)]
        have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).succ :=
          by ext; simp; omega
        rw [hlast, hBu_w'']
        simp
      rw [hBπ, sub_self]
  have hπ_id_K₁ : ∀ x ∈ K₁, π x = x := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [ha]) hx
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.val ≤ m
    · simp only [vBasis, hk, ↓reduceDIte]
      by_cases hlt : k.val < m
      · have hEq : (⟨k.val, by omega⟩ : Fin (m + 1)) = (⟨k.val, hlt⟩ : Fin m).castSucc := rfl
        rw [hEq]
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk,
          show ∀ j : Fin m, φ j (u (⟨k.val, hlt⟩ : Fin m).castSucc) = 0 from fun j ↦ hAuu _ _,
          zero_smul, Finset.sum_const_zero, add_zero]
        have hBm : B (w'' ⟨m - 1, by omega⟩) (u (⟨k.val, hlt⟩ : Fin m).castSucc) = 0 := by
          rw [isAlt_swap hB]
          rcases Fin.eq_zero_or_eq_succ (⟨k.val, hlt⟩ : Fin m).castSucc with h0 | ⟨i', hi'⟩
          · rw [h0, hBu0, LinearMap.zero_apply, neg_zero]
          · rw [hi', hBu_w'']
            have hne : i' ≠ ⟨m - 1, by omega⟩ := by
              intro heq
              have hv := congrArg Fin.val hi'
              simp [heq] at hv
              omega
            simp [hne]
        rw [hBm, neg_zero, zero_smul, add_zero]
        rw [Finset.sum_eq_single ⟨k.val, hlt⟩]
        · rw [isAlt_swap hA (w'' ⟨k.val, hlt⟩), hw''_dual]
          simp
        · intro i _ hne
          rw [isAlt_swap hA (w'' i), hw''_dual]
          simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hkEq : (⟨k.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hkEq]
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk,
          show ∀ j : Fin m, φ j (u ⟨m, Nat.lt_succ_self m⟩) = 0 from fun j ↦ hAuu _ _,
          zero_smul, Finset.sum_const_zero, add_zero]
        have hsum0 : ∑ i : Fin m, (-A (w'' i) (u ⟨m, Nat.lt_succ_self m⟩)) • u i.castSucc = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [isAlt_swap hA, hAum, LinearMap.zero_apply, neg_zero, neg_zero, zero_smul]
        rw [hsum0, zero_add, isAlt_swap hB]
        have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).succ :=
          by ext; simp; omega
        rw [hlast, hBu_w'']
        simp
    · simp only [vBasis, hk, ↓reduceDIte]
      let j : Fin m := ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩
      change π (w'' j) = w'' j
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hw''_isoA, hw''_isoB, neg_zero, zero_smul,
        Finset.sum_const_zero, zero_add, show ∀ i, φ i (w'' j) = if i = j then 1 else 0
          from fun i ↦ hw''_dual i j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hπ_zero_W : ∀ v ∈ W, π v = 0 := by
    intro v ⟨⟨hv1, hv2⟩, hv3⟩
    have h1 : ∀ i : Fin m, φ i v = 0 :=
      fun i ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv1 i)
    have h2 : ∀ i : Fin m, A (w'' i) v = 0 :=
      fun i ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv2 i)
    have h3 : B (w'' ⟨m - 1, by omega⟩) v = 0 := LinearMap.mem_ker.mp hv3
    simp [π, h1, h2, h3]
  have hcompl : IsCompl K₁ W := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxK, hxW⟩
      rw [← hπ_id_K₁ x hxK, hπ_zero_W x hxW]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      rw [← add_sub_cancel (π v) v]
      exact Submodule.add_mem_sup (hπ_mem v) (hsub_memW v)
  have horthA : ∀ x ∈ K₁, ∀ y ∈ W, A x y = 0 := by
    intro x hx y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [ha]) hx
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.val ≤ m
    · simp only [vBasis, hk, ↓reduceDIte]
      exact hAU_perp _ (Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩) y hy.1.1
    · simp only [vBasis, hk, ↓reduceDIte]
      exact LinearMap.mem_ker.mp
        ((Submodule.mem_iInf _).mp hy.1.2 ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩)
  have horthB : ∀ x ∈ K₁, ∀ y ∈ W, B x y = 0 := by
    intro x hx y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [ha]) hx
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.val ≤ m
    · simp only [vBasis, hk, ↓reduceDIte]
      exact hBU_perp _ (Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩) y hy.1.1
    · simp only [vBasis, hk, ↓reduceDIte]
      set j := k.val - (m + 1)
      have hj : j < m := by have := k.isLt; simp at this; omega
      by_cases hlast : j = m - 1
      · have hEq : (⟨j, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hlast
        rw [hEq]
        exact LinearMap.mem_ker.mp hy.2
      · have hlt : j < m - 1 := by omega
        rw [show (⟨j, hj⟩ : Fin m) = ⟨(⟨j, hlt⟩ : Fin (m - 1)).val, by omega⟩ from rfl,
          hw''_chain_all ⟨j, hlt⟩]
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hy.1.2 ⟨j + 1, by omega⟩)
  have hv_li : LinearIndependent K vBasis := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hA_u : ∀ i : Fin m, d ⟨m + 1 + i.val, by simp only [dim_kronecker]; omega⟩ = 0 := by
      intro i
      have h := congrArg (φ i) hd
      rw [map_sum, map_zero] at h
      rw [Finset.sum_eq_single ⟨m + 1 + i.val, by simp only [dim_kronecker]; omega⟩] at h
      · simp only [vBasis, show ¬(m + 1 + i.val ≤ m) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, map_smul, smul_eq_mul,
          show φ i (w'' i) = 1 from by simpa using hw''_dual i i, mul_one] at h
        exact h
      · intro k _ hne
        by_cases hk : k.val ≤ m
        · simp [vBasis, hk, show φ i (u ⟨k.val, by omega⟩) = 0 from hAuu i.castSucc _]
        · simp only [vBasis, hk, ↓reduceDIte, map_smul, smul_eq_mul]
          have hne' : i ≠ ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩ := fun heq ↦
            hne (Fin.ext (by have h1 := congrArg Fin.val heq; dsimp only at h1 ⊢; omega))
          have hφ0 : φ i (w'' ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩) = 0 := by
            change A (u i.castSucc)
              (w'' ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩) = 0
            rw [hw''_dual]; simp [hne']
          rw [hφ0, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsumU : ∑ i : Fin (m + 1), d ⟨i.val, by simp only [dim_kronecker]; omega⟩ • u i = 0 := by
      rw [← hd]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (kronecker m : SkewPencilBlock K).dim ↦ k.val ≤ m)]
      have hrest : ∑ k ∈ Finset.univ.filter
          (fun k : Fin (kronecker m : SkewPencilBlock K).dim ↦ ¬k.val ≤ m),
          d k • vBasis k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hgt : ¬k.val ≤ m := (Finset.mem_filter.mp hk).2
        have hk' : k = ⟨m + 1 + (k.val - (m + 1)), by have := k.isLt; simp at this; omega⟩ :=
          by ext; simp; omega
        rw [hk', hA_u ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩, zero_smul]
      rw [hrest, add_zero]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.val, by have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.val, by simp only [dim_kronecker]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by ext; simp⟩)
        (fun k hk ↦ by
          have hle : k.val ≤ m := (Finset.mem_filter.mp hk).2
          simp [vBasis, hle])
    have hu_zero := Fintype.linearIndependent_iff.mp hu_li
      (fun i ↦ d ⟨i.val, by simp only [dim_kronecker]; omega⟩) hsumU
    intro k
    by_cases hk : k.val ≤ m
    · exact hu_zero ⟨k.val, by omega⟩
    · have hk' : k = ⟨m + 1 + (k.val - (m + 1)), by have := k.isLt; simp at this; omega⟩ :=
        by ext; simp; omega
      rw [hk']
      exact hA_u ⟨k.val - (m + 1), by have := k.isLt; simp at this; omega⟩
  have hvA : ∀ i j : Fin (kronecker m : SkewPencilBlock K).dim,
      A (vBasis i) (vBasis j) = (kronecker m : SkewPencilBlock K).matA i j := by
    intro i j
    simp only [kronecker_matA_apply]
    by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m
    · have h1 : ¬(i.val < m ∧ j.val = m + 1 + i.val) := by omega
      have h2 : ¬(j.val < m ∧ i.val = m + 1 + j.val) := by omega
      simp [vBasis, hi, hj, h1, h2, hAuu]
    · have h2 : ¬(j.val < m ∧ i.val = m + 1 + j.val) := by omega
      simp only [vBasis, hi, hj, ↓reduceDIte, h2, ↓reduceIte]
      by_cases hilt : i.val < m
      · have hEq : A (u ⟨i.val, by omega⟩)
            (w'' ⟨j.val - (m + 1), by have := j.isLt; simp at this; omega⟩) =
            A (u (⟨i.val, hilt⟩ : Fin m).castSucc)
              (w'' ⟨j.val - (m + 1), by have := j.isLt; simp at this; omega⟩) := rfl
        rw [hEq, hw''_dual]
        have hiff : (⟨i.val, hilt⟩ : Fin m) =
            ⟨j.val - (m + 1), by have := j.isLt; simp at this; omega⟩ ↔
            i.val < m ∧ j.val = m + 1 + i.val := by
          simp only [Fin.ext_iff, hilt, true_and]
          omega
        simp [hiff]
      · have hiEq : (⟨i.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; omega)
        simp [hiEq, hAum, hilt]
    · have h1 : ¬(i.val < m ∧ j.val = m + 1 + i.val) := by omega
      simp only [vBasis, hi, hj, ↓reduceDIte, h1, ↓reduceIte]
      rw [isAlt_swap hA]
      by_cases hjlt : j.val < m
      · have hEq : A (u ⟨j.val, by omega⟩)
            (w'' ⟨i.val - (m + 1), by have := i.isLt; simp at this; omega⟩) =
            A (u (⟨j.val, hjlt⟩ : Fin m).castSucc)
              (w'' ⟨i.val - (m + 1), by have := i.isLt; simp at this; omega⟩) := rfl
        rw [hEq, hw''_dual]
        have hiff : (⟨j.val, hjlt⟩ : Fin m) =
            ⟨i.val - (m + 1), by have := i.isLt; simp at this; omega⟩ ↔
            j.val < m ∧ i.val = m + 1 + j.val := by
          simp only [Fin.ext_iff, hjlt, true_and]
          omega
        by_cases hc : j.val < m ∧ i.val = m + 1 + j.val
        · simp [hiff.mpr hc, hc]
        · simp [hiff.not.mpr hc, hc]
      · have hjEq : (⟨j.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; omega)
        simp [hjEq, hAum, hjlt]
    · have h1 : ¬(i.val < m ∧ j.val = m + 1 + i.val) := by omega
      have h2 : ¬(j.val < m ∧ i.val = m + 1 + j.val) := by omega
      simp [vBasis, hi, hj, h1, h2, hw''_isoA]
  have hvB : ∀ i j : Fin (kronecker m : SkewPencilBlock K).dim,
      B (vBasis i) (vBasis j) = (kronecker m : SkewPencilBlock K).matB i j := by
    intro i j
    simp only [kronecker_matB_apply]
    by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m
    · have h1 : ¬(0 < i.val ∧ j.val + 1 = m + 1 + i.val) := by omega
      have h2 : ¬(0 < j.val ∧ i.val + 1 = m + 1 + j.val) := by omega
      simp [vBasis, hi, hj, h1, h2, hBuu]
    · simp only [vBasis, hi, hj, ↓reduceDIte, false_and, and_false, ↓reduceIte, true_and]
      by_cases hipos : 0 < i.val
      · have hEq : (⟨i.val, by omega⟩ : Fin (m + 1)) = (⟨i.val - 1, by omega⟩ : Fin m).succ := by
          ext; simp; omega
        rw [hEq, hBu_w'']
        have hiff : (⟨i.val - 1, by omega⟩ : Fin m) =
            ⟨j.val - (m + 1), by have := j.isLt; simp at this; omega⟩ ↔
            0 < i.val ∧ j.val + 1 = m + 1 + i.val := by
          simp only [Fin.ext_iff, hipos, true_and]
          omega
        simp [hiff]
      · have hi0 : (⟨i.val, by omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp only [Fin.val_zero]; omega)
        simp [hi0, hBu0, hipos]
    · simp only [vBasis, hi, hj, ↓reduceDIte, false_and, and_false, ↓reduceIte, true_and]
      rw [isAlt_swap hB]
      by_cases hjpos : 0 < j.val
      · have hEq : (⟨j.val, by omega⟩ : Fin (m + 1)) = (⟨j.val - 1, by omega⟩ : Fin m).succ := by
          ext; simp; omega
        rw [hEq, hBu_w'']
        have hiff : (⟨j.val - 1, by omega⟩ : Fin m) =
            ⟨i.val - (m + 1), by have := i.isLt; simp at this; omega⟩ ↔
            0 < j.val ∧ i.val + 1 = m + 1 + j.val := by
          simp only [Fin.ext_iff, hjpos, true_and]
          omega
        by_cases hc : 0 < j.val ∧ i.val + 1 = m + 1 + j.val
        · simp [hiff.mpr hc, hc]
        · simp [hiff.not.mpr hc, hc]
      · have hj0 : (⟨j.val, by omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp only [Fin.val_zero]; omega)
        simp [hj0, hBu0, hjpos]
    · simp [vBasis, hi, hj, hw''_isoB]
  let fW : W →ₗ[K] Vbar :=
    { toFun := fun x ↦ q ⟨(x : V), x.property.1.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfW_bij : Function.Bijective fW := by
    constructor
    · intro x₁ x₂ h
      have hsub : fW (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have hmemU : ((x₁ - x₂ : W) : V) ∈ U := (Submodule.Quotient.mk_eq_zero U').mp hsub
      have hmemK₁ : ((x₁ - x₂ : W) : V) ∈ K₁ := by
        refine Submodule.span_le.mpr ?_ hmemU
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span
          ⟨⟨i.val, by simp only [dim_kronecker]; omega⟩, by simp [vBasis, show i.val ≤ m by omega]⟩
      have h0 : ((x₁ - x₂ : W) : V) = 0 := by
        have hd := hcompl.disjoint
        rw [disjoint_iff, Submodule.eq_bot_iff] at hd
        exact hd _ ⟨hmemK₁, (x₁ - x₂).property⟩
      exact sub_eq_zero.mp (Subtype.ext h0)
    · intro zbar
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U' zbar
      refine ⟨⟨(x : V) - π (x : V), hsub_memW (x : V)⟩, ?_⟩
      change q ⟨(x : V) - π (x : V), _⟩ = q x
      have hπU : π (x : V) ∈ U := by
        have hφ0 : ∀ j : Fin m, φ j (x : V) = 0 := fun j ↦
          LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp x.property j)
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hφ0, zero_smul, Finset.sum_const_zero,
          add_zero]
        exact Submodule.add_mem _
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      have hq0 : q ⟨π (x : V), hU_le_Uperp hπU⟩ = 0 := (Submodule.Quotient.mk_eq_zero U').mpr hπU
      rw [show (⟨(x : V) - π (x : V), (hsub_memW (x : V)).1.1⟩ : Uperp) =
        x - ⟨π (x : V), hU_le_Uperp hπU⟩ by ext; rfl, map_sub, hq0, sub_zero]
  let eWbar : SkewPencilEquiv (A.restrict W) (B.restrict W) Abar Bbar :=
    { toLinearEquiv := LinearEquiv.ofBijective fW hfW_bij
      map_first' := fun x y ↦ hAbar_apply ⟨x, x.property.1.1⟩ ⟨y, y.property.1.1⟩
      map_second' := fun x y ↦ hBbar_apply ⟨x, x.property.1.1⟩ ⟨y, y.property.1.1⟩ }
  refine ⟨kronecker m :: blocks', ?_, ⟨?_⟩⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp
    · exact hKron' b hb'
  · exact skewPencilEquivCons hA hB hcompl horthA horthB vBasis
      (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) hv_li rfl hvA hvB (eWbar.trans eBar)

end Splitting

end PaperLib.KroneckerPencil
