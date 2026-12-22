module

public import PaperLib.LinearAlgebra.LeonardPair.ParamArray
import PaperLib.LinearAlgebra.LeonardPair.TridiagonalRelations
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Terwilliger Parameter-Array Classification and Fundamental Invariants

Complete characterization of parameter arrays of Leonard systems over an arbitrary field $K$,
isomorphism classification, and the fundamental invariants $\beta$ and $\kappa$ for diameter
$d \ge 3$ under standard Lean axioms:

1. **Necessity, isomorphism classification, and bidiagonal realization**
   (`Module.End.LeonardSys.isAdmissible_paramArray`,
   `Module.End.LeonardSys.isIsomorphic_iff_paramArray_eq`,
   `Module.End.ParamArray.IsAdmissible.exists_leonardSys`,
   `Module.End.ParamArray.exists_leonardSys_fin_iff_isAdmissible`,
   `Module.End.ParamArray.exists_leonardSys_iff_isAdmissible`).
2. **Fundamental constant $\beta$, auxiliary scalars $(\gamma, \varrho)$, and invariant value
   $\kappa$ for $d \ge 3$** (`Module.End.ParamArray.fundConst`, `Module.End.ParamArray.gamma`,
   `Module.End.ParamArray.rho`, `Module.End.ParamArray.invVal`,
   `Module.End.ParamArray.IsAdmissible.existsUnique_gamma_rho`,
   `Module.End.ParamArray.IsAdmissible.invVal_eq`, `Module.End.LeonardSys.fundConst`,
   `Module.End.LeonardSys.invVal`, `Module.End.FormsLeonardPair.fundConst`,
   `Module.End.FormsLeonardPair.invVal`).

## Main declarations

- `Module.End.LeonardSys.isAdmissible_paramArray`,
  `Module.End.LeonardSys.isIsomorphic_iff_paramArray_eq`,
  `Module.End.ParamArray.IsAdmissible.exists_leonardSys`,
  `Module.End.ParamArray.exists_leonardSys_fin_iff_isAdmissible`,
  `Module.End.ParamArray.exists_leonardSys_iff_isAdmissible`.
- `Module.End.ParamArray.fundConst`, `Module.End.ParamArray.gamma`,
  `Module.End.ParamArray.rho`, `Module.End.ParamArray.invVal`,
  `Module.End.ParamArray.IsAdmissible.existsUnique_gamma_rho`,
  `Module.End.ParamArray.IsAdmissible.invVal_eq`.
- `Module.End.LeonardSys.fundConst`, `Module.End.LeonardSys.invVal`,
  `Module.End.LeonardSys.fundConst_eq_of_associated`,
  `Module.End.LeonardSys.invVal_eq_of_associated`,
  `Module.End.FormsLeonardPair.fundConst`, `Module.End.FormsLeonardPair.invVal`.

## References

* Kazumasa Nomura, Paul Terwilliger, *Compatibility and companions for Leonard pairs*,
  arXiv:2112.13326 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

universe u

namespace Module.End

private lemma fin_rev_mk {n i j : ℕ} (hi : i < n + 1) (h : i + j = n) :
    Fin.rev (⟨i, hi⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)

private lemma ddown_theta_ratio {K : Type*} [Field K] {d : ℕ} (θ : Fin (d + 1) → K)
    {i : ℕ} (hi : i + 3 ≤ d) :
    (θ (Fin.rev ⟨i, by omega⟩) - θ (Fin.rev ⟨i + 3, by omega⟩)) /
      (θ (Fin.rev ⟨i + 1, by omega⟩) - θ (Fin.rev ⟨i + 2, by omega⟩)) =
    (θ ⟨d - 3 - i, by omega⟩ - θ ⟨d - 3 - i + 3, by omega⟩) /
      (θ ⟨d - 3 - i + 1, by omega⟩ - θ ⟨d - 3 - i + 2, by omega⟩) := by
  rw [fin_rev_mk (by omega) (show i + (d - 3 - i + 3) = d by omega),
    fin_rev_mk (by omega) (show i + 3 + (d - 3 - i) = d by omega),
    fin_rev_mk (by omega) (show i + 1 + (d - 3 - i + 2) = d by omega),
    fin_rev_mk (by omega) (show i + 2 + (d - 3 - i + 1) = d by omega),
    ← neg_sub (θ ⟨d - 3 - i, _⟩), ← neg_sub (θ ⟨d - 3 - i + 1, _⟩), neg_div_neg_eq]

section Classification
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {d : ℕ}

private lemma etaPoly_apply_eq_sum_splitTransMat {R₀ : Type*} [Field R₀] {W : Type*}
    [AddCommGroup W] [Module R₀ W] {n : ℕ} (A : Module.End R₀ W) (θ : Fin (n + 1) → R₀)
    (v₀ : W) (m : Fin (n + 1)) : (aeval A (etaPoly θ m)) v₀ =
      ∑ i : Fin (n + 1), splitTransMat θ i m • (aeval A (tauPoly θ i)) v₀ := by
  rw [etaPoly_eq_sum_splitTransCoeff_tauPoly θ m.isLt.le, map_sum, LinearMap.sum_apply,
    ← sum_filter_of_ne (p := fun i : Fin (n + 1) ↦ (i : ℕ) < m + 1) (fun i _ hne ↦ by
      by_contra h; exact hne (by rw [splitTransMat_apply, splitTransCoeff_eq_zero_of_lt θ
        (by omega), zero_smul]))]
  refine sum_bij (fun r hr ↦ (⟨r, lt_of_lt_of_le (mem_range.mp hr) m.isLt⟩ : Fin (n + 1)))
    (fun r hr ↦ mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i, mem_range.mpr (mem_filter.mp hi).2, rfl⟩) fun r _ ↦ by
      simp [map_mul, Algebra.algebraMap_eq_smul_one, splitTransMat_apply]

private lemma leonardSys_phi_formula (Ψ : LeonardSys K V d) (hd : 1 ≤ d)
    {β : K} (hrec : IsBetaRecurrent β Ψ.theta) (k : Fin d) :
    Ψ.secondSplitSeq k = Ψ.firstSplitSeq ⟨0, hd⟩ * Ψ.paramArray.symSum ((k : ℕ) + 1) +
      (Ψ.thetaStar k.succ - Ψ.thetaStar 0) * (Ψ.theta (Fin.rev k.castSucc) - Ψ.theta 0) := by
  have hEstar := Ψ.isStandardOrdering_Estar.isPrimIdempotentOrdering
  have hv₀_mem := hEstar.someBasis_mem_range 0; have hv₀_ne := hEstar.someBasis.ne_zero 0
  let w := Ψ.splitBasisOfMemRange hv₀_mem hv₀_ne
  let wdd := Ψ.ddown.splitBasisOfMemRange hv₀_mem hv₀_ne
  have hw := Ψ.isSplitBasis_splitBasisOfMemRange hv₀_mem hv₀_ne
  have hwdd := Ψ.ddown.isSplitBasis_splitBasisOfMemRange hv₀_mem hv₀_ne
  have hch : w.toMatrix wdd = splitTransMat Ψ.theta := by
    ext r m; rw [Module.Basis.toMatrix_apply, show wdd m =
        ∑ i : Fin (d + 1), splitTransMat Ψ.theta i m • w i by
      rw [show wdd m = (aeval Ψ.A (etaPoly Ψ.theta m)) (hEstar.someBasis 0) by
        rw [Ψ.ddown.splitBasisOfMemRange_apply hv₀_mem hv₀_ne m, Ψ.ddown_A, Ψ.ddown_theta,
          etaPoly_def], etaPoly_apply_eq_sum_splitTransMat]
      exact sum_congr rfl fun i _ ↦ by rw [Ψ.splitBasisOfMemRange_apply hv₀_mem hv₀_ne i],
      w.repr_sum_self]
  have hmul : Matrix.splitUpperBidiag Ψ.thetaStar Ψ.firstSplitSeq * splitTransMat Ψ.theta =
      splitTransMat Ψ.theta * Matrix.splitUpperBidiag Ψ.thetaStar Ψ.secondSplitSeq := by
    have hdd2 := hwdd.2; simp only [LeonardSys.ddown_Astar, LeonardSys.ddown_thetaStar,
      LeonardSys.ddown_firstSplitSeq] at hdd2
    rw [← hw.2, ← hdd2, ← hch, linearMap_toMatrix_mul_basis_toMatrix (b := wdd) (b' := w)
      (c' := w), basis_toMatrix_mul_linearMap_toMatrix (c := w) (c' := wdd) (b' := wdd)]
  have h0i := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) K ↦ M 0 k.succ) hmul
  rw [Matrix.splitUpperBidiag_mul_apply, Matrix.mul_splitUpperBidiag_apply] at h0i
  simp only [Fin.val_zero, show (0 : ℕ) < d by omega, ↓reduceDIte, show 1 ≤ (k.succ : ℕ) by simp,
    show (⟨0, by omega⟩ : Fin d) = ⟨0, hd⟩ from rfl,
    show (⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩ : Fin (d + 1)) = k.castSucc from
      Fin.ext (by simp),
    show (⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩ : Fin d) = k from Fin.ext (by simp),
    show (⟨0 + 1, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ from rfl] at h0i
  have h0k := splitTransMat_zero_ne_zero Ψ.injective_theta k.castSucc
  have hstep : splitTransMat Ψ.theta 0 k.succ =
      (Ψ.theta 0 - Ψ.theta (Fin.rev k.castSucc)) * splitTransMat Ψ.theta 0 k.castSucc :=
    splitTransCoeff_zero_succ Ψ.theta k.castSucc.isLt
  rw [← splitTransMat_one_div_zero_eq_symSum Ψ.paramArray hd Ψ.injective_theta hrec k,
    LeonardSys.paramArray_theta]
  apply mul_right_cancel₀ h0k; rw [add_mul, mul_assoc, div_mul_cancel₀ _ h0k]
  linear_combination -h0i - (Ψ.thetaStar k.succ - Ψ.thetaStar 0) * hstep

namespace LeonardSys

/-- Necessity in Terwilliger's classification theorem: the parameter array of every Leonard system
satisfies `ParamArray.IsAdmissible`. -/
theorem isAdmissible_paramArray (Φ : LeonardSys K V d) : Φ.paramArray.IsAdmissible := by
  obtain ⟨β, _, _, _, _, hTR⟩ := Φ.formsLeonardPair.exists_isTridiagonalRelationPair
  let hE := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  let hEs := Φ.isStandardOrdering_Estar.isPrimIdempotentOrdering
  have hb := Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range hE.someBasis_mem_range
  have hbs := Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range hEs.someBasis_mem_range
  have hrθ : ∀ i (hi : i + 3 ≤ d), (Φ.theta ⟨i, by omega⟩ - Φ.theta ⟨i + 3, by omega⟩) /
      (Φ.theta ⟨i + 1, by omega⟩ - Φ.theta ⟨i + 2, by omega⟩) = β + 1 := fun i hi ↦ by
    have hθ : ∀ j, basisDiag Φ.A hE.someBasis j = Φ.theta j := fun j ↦ by
      rw [basisDiag_apply, hE.toMatrix_eq_diagonal hE.someBasis_mem_range,
        Matrix.diagonal_apply_eq, Φ.theta_def]
    simpa only [hθ] using hTR.ratio_basisDiag_eq hb hbs i hi
  have hrθs : ∀ i (hi : i + 3 ≤ d), (Φ.thetaStar ⟨i, by omega⟩ - Φ.thetaStar ⟨i + 3, by omega⟩) /
      (Φ.thetaStar ⟨i + 1, by omega⟩ - Φ.thetaStar ⟨i + 2, by omega⟩) = β + 1 := fun i hi ↦ by
    have hθs : ∀ j, basisDiag Φ.Astar hEs.someBasis j = Φ.thetaStar j := fun j ↦ by
      rw [basisDiag_apply, hEs.toMatrix_eq_diagonal hEs.someBasis_mem_range,
        Matrix.diagonal_apply_eq, Φ.thetaStar_def]
    simpa only [hθs] using hTR.ratio_dual_basisDiag_eq hb hbs i hi
  have hrec : IsBetaRecurrent β Φ.theta := fun i hi ↦ by
    linear_combination (div_eq_iff (sub_ne_zero.mpr (Φ.injective_theta.ne
      (Fin.ne_of_val_ne (by simp))))).mp (hrθ i hi)
  have hrec_dd : IsBetaRecurrent β Φ.ddown.theta := (isBetaRecurrent_def β _).mpr fun i hi ↦ by
    have hdd := (ddown_theta_ratio Φ.theta hi).trans (hrθ (d - 3 - i) (by omega))
    simp only [ddown_theta, Function.comp_apply]; linear_combination (div_eq_iff
      (sub_ne_zero.mpr (Φ.injective_theta.ne (Fin.rev_injective.ne (Fin.ne_of_val_ne (by simp)))))
      ).mp hdd
  refine ⟨⟨Φ.injective_theta, Φ.injective_thetaStar⟩,
    ⟨Φ.firstSplitSeq_ne_zero, Φ.secondSplitSeq_ne_zero⟩, fun hd k ↦ ?_,
    fun hd k ↦ leonardSys_phi_formula Φ hd hrec k, ⟨β, hrθ, hrθs⟩⟩
  have h := leonardSys_phi_formula Φ.ddown hd hrec_dd k
  have hS_dd : Φ.ddown.paramArray = Φ.paramArray.ddown := by
    rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl
  rw [hS_dd, Φ.paramArray.ddown_symSum] at h
  simpa [ddown_secondSplitSeq, ddown_firstSplitSeq, ddown_theta, ddown_thetaStar, Fin.rev_rev,
    Fin.rev_zero] using h

/-- Complete isomorphism classification: two Leonard systems of diameter `d` over `K` are
isomorphic if and only if their parameter arrays coincide. -/
theorem isIsomorphic_iff_paramArray_eq (Φ : LeonardSys K V d) (Φ' : LeonardSys K V' d) :
    Φ.IsIsomorphic Φ' ↔ Φ.paramArray = Φ'.paramArray := by
  refine ⟨fun h ↦ h.paramArray_eq.symm, fun hP ↦ ?_⟩
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  obtain ⟨b', hb'⟩ := Φ'.exists_isSplitBasis_firstSplitSeq
  let σ : Module.End K V ≃ₐ[K] Module.End K V' :=
    (LinearMap.toMatrixAlgEquiv b).trans (LinearMap.toMatrixAlgEquiv b').symm
  have hθ : Φ.theta = Φ'.theta := congrArg ParamArray.theta hP
  have hθs : Φ.thetaStar = Φ'.thetaStar := congrArg ParamArray.thetaStar hP
  have hφ : Φ.firstSplitSeq = Φ'.firstSplitSeq := by
    rw [← Φ.paramArray_varphi, ← Φ'.paramArray_varphi, hP]
  have hA : σ Φ.A = Φ'.A := (LinearMap.toMatrixAlgEquiv b').injective (by
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    change LinearMap.toMatrix b b Φ.A = LinearMap.toMatrix b' b' Φ'.A; rw [hb.1, hb'.1, hθ])
  have hAs : σ Φ.Astar = Φ'.Astar := (LinearMap.toMatrixAlgEquiv b').injective (by
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    change LinearMap.toMatrix b b Φ.Astar = LinearMap.toMatrix b' b' Φ'.Astar
    rw [hb.2, hb'.2, hθs, hφ])
  exact ⟨σ, hA, hAs, fun i ↦ by rw [Φ.E_eq_primitiveIdempotent, Φ'.E_eq_primitiveIdempotent,
      primitiveIdempotent_def, primitiveIdempotent_def, ← aeval_algHom_apply, hA, hθ],
    fun i ↦ by rw [Φ.Estar_eq_primitiveIdempotent, Φ'.Estar_eq_primitiveIdempotent,
      primitiveIdempotent_def, primitiveIdempotent_def, ← aeval_algHom_apply, hAs, hθs]⟩

end LeonardSys

private lemma transpose_splitLowerBidiag (θ : Fin (d + 1) → K) :
    (Matrix.splitLowerBidiag θ)ᵀ = Matrix.splitUpperBidiag θ (fun _ ↦ 1) := by
  ext i j; by_cases hij : (i : ℕ) = (j : ℕ)
  · obtain rfl : i = j := Fin.ext hij; rfl
  · simp [Matrix.splitLowerBidiag_def, Matrix.splitUpperBidiag_def, hij, eq_comm]

private lemma splitLowerBidiag_mul_apply (θ : Fin (d + 1) → K)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (s m : Fin (d + 1)) :
    (Matrix.splitLowerBidiag θ * M) s m = θ s * M s m +
      if hs : 1 ≤ (s : ℕ) then M ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩ m else 0 := by
  rw [← Matrix.transpose_apply (Matrix.splitLowerBidiag θ * M) m s, Matrix.transpose_mul,
    transpose_splitLowerBidiag]
  simpa [mul_comm] using Matrix.mul_splitUpperBidiag_apply Mᵀ θ (fun _ ↦ 1) m s

private lemma mul_splitLowerBidiag_apply (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (θ : Fin (d + 1) → K) (k j : Fin (d + 1)) :
    (M * Matrix.splitLowerBidiag θ) k j = M k j * θ j +
      if hj : (j : ℕ) < d then M k ⟨(j : ℕ) + 1, by omega⟩ else 0 := by
  rw [← Matrix.transpose_apply (M * Matrix.splitLowerBidiag θ) j k, Matrix.transpose_mul,
    transpose_splitLowerBidiag]
  simpa [mul_comm] using Matrix.splitUpperBidiag_mul_apply θ (fun _ ↦ 1) Mᵀ j k

private def bidiagEigCoeff (θ : Fin (d + 1) → K) (m : Fin (d + 1)) : ℕ → K
  | 0 => 1
  | r + 1 => if h : (m : ℕ) + (r + 1) < d + 1 then
      (θ m - θ ⟨(m : ℕ) + (r + 1), h⟩)⁻¹ * bidiagEigCoeff θ m r else 0

private def bidiagEigMat (θ : Fin (d + 1) → K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun r m ↦ if (m : ℕ) ≤ (r : ℕ) then bidiagEigCoeff θ m ((r : ℕ) - (m : ℕ)) else 0

private lemma splitLowerBidiag_mul_bidiagEigMat {θ : Fin (d + 1) → K}
    (hθ : Function.Injective θ) :
    Matrix.splitLowerBidiag θ * bidiagEigMat θ = bidiagEigMat θ * Matrix.diagonal θ := by
  ext s m; rw [splitLowerBidiag_mul_apply, Matrix.mul_diagonal]
  rcases lt_trichotomy (s : ℕ) (m : ℕ) with hlt | heq | hgt
  · simp only [bidiagEigMat, Matrix.of_apply, show ¬ (m : ℕ) ≤ (s : ℕ) by omega, ↓reduceIte,
      mul_zero, zero_mul, zero_add]
    by_cases hs : 1 ≤ (s : ℕ) <;> simp [hs, show ¬ (m : ℕ) ≤ (s : ℕ) - 1 by omega]
  · obtain rfl : s = m := Fin.ext heq
    simp only [bidiagEigMat, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self, bidiagEigCoeff,
      mul_one, one_mul]
    by_cases hs : 1 ≤ (s : ℕ) <;> [simp [hs, show ¬ (s : ℕ) ≤ (s : ℕ) - 1 by omega]; simp [hs]]
  · have hs1 : 1 ≤ (s : ℕ) := by omega
    have hne : θ m - θ s ≠ 0 := sub_ne_zero.mpr (hθ.ne (Fin.ne_of_val_ne (by omega)))
    have hstep : bidiagEigMat θ s m =
        (θ m - θ s)⁻¹ * bidiagEigMat θ ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩ m := by
      simp only [bidiagEigMat, Matrix.of_apply, show (m : ℕ) ≤ (s : ℕ) by omega,
        show (m : ℕ) ≤ (s : ℕ) - 1 by omega, ↓reduceIte]
      have hlt_s : (m : ℕ) + ((s : ℕ) - 1 - (m : ℕ) + 1) < d + 1 := by have := s.isLt; omega
      rw [show (s : ℕ) - (m : ℕ) = ((s : ℕ) - 1 - (m : ℕ)) + 1 by omega, bidiagEigCoeff]
      simp only [hlt_s, ↓reduceDIte, show (⟨(m : ℕ) + ((s : ℕ) - 1 - (m : ℕ) + 1), hlt_s⟩ :
        Fin (d + 1)) = s from Fin.ext (by simp; omega)]
    simp only [hs1, ↓reduceDIte]; rw [hstep]; apply mul_left_cancel₀ hne
    linear_combination -(bidiagEigMat θ ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩ m * (θ m - θ s)) *
      inv_mul_cancel₀ hne

private noncomputable def basisOfIsUnitMat (w : Module.Basis (Fin (d + 1)) K V)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hM : IsUnit M.det) :
    Module.Basis (Fin (d + 1)) K V :=
  w.map (LinearEquiv.ofLinearMap (Matrix.toLin w w M) (Matrix.toLin w w M⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv _ hM, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul _ hM, Matrix.toLin_one]))

private lemma toMatrix_basisOfIsUnitMat (w : Module.Basis (Fin (d + 1)) K V)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hM : IsUnit M.det) (X : Module.End K V) :
    LinearMap.toMatrix (basisOfIsUnitMat w hM) (basisOfIsUnitMat w hM) X =
      M⁻¹ * LinearMap.toMatrix w w X * M := by
  have h1 : w.toMatrix (basisOfIsUnitMat w hM) = M := by
    ext i j; change w.repr (Matrix.toLin w w M (w j)) i = M i j
    rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  have h2 : (basisOfIsUnitMat w hM).toMatrix w = M⁻¹ := by
    have hflip := Module.Basis.toMatrix_mul_toMatrix_flip (basisOfIsUnitMat w hM) w
    rw [h1] at hflip
    rw [← Matrix.one_mul M⁻¹, ← hflip, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM,
      Matrix.mul_one]
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    (b := basisOfIsUnitMat w hM) (b' := w) (c := basisOfIsUnitMat w hM) (c' := w) X
  rw [h1, h2] at h; exact h.symm

private lemma upper_half_of_splitBidiag {A Astar : Module.End K V}
    (w : Module.Basis (Fin (d + 1)) K V) {θ θstar : Fin (d + 1) → K} {φ : Fin d → K}
    (hθ : Function.Injective θ) (hφ : ∀ k : Fin d, φ k ≠ 0)
    (hA : LinearMap.toMatrix w w A = Matrix.splitLowerBidiag θ)
    (hAs : LinearMap.toMatrix w w Astar = Matrix.splitUpperBidiag θstar φ) :
    ∃ hE : IsPrimIdempotentOrdering A (primitiveIdempotent A θ), hE.eigenvalueSeq = θ ∧
      (∀ i j : Fin (d + 1), (i : ℕ) + 1 < (j : ℕ) →
        primitiveIdempotent A θ i * Astar * primitiveIdempotent A θ j = 0) ∧
      (∀ k : Fin d,
        primitiveIdempotent A θ k.castSucc * Astar * primitiveIdempotent A θ k.succ ≠ 0) := by
  let L := bidiagEigMat θ
  have hLT : Lᵀ.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij ↦ by
    simp only [L, Matrix.transpose_apply, bidiagEigMat, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hij h),
    fun i ↦ by simp [L, bidiagEigMat, bidiagEigCoeff]⟩
  have hL_det : IsUnit L.det := by rw [← Matrix.det_transpose]; exact hLT.isUnit_det
  have hLinv_T : (L⁻¹)ᵀ.IsUpperUnitriangular := by
    rw [Matrix.transpose_nonsing_inv]; exact hLT.inv
  let b := basisOfIsUnitMat w hL_det
  have hAb : LinearMap.toMatrix b b A = Matrix.diagonal θ := by
    rw [toMatrix_basisOfIsUnitMat w hL_det, hA, Matrix.mul_assoc,
      splitLowerBidiag_mul_bidiagEigMat hθ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL_det,
      Matrix.one_mul]
  have hAsb : LinearMap.toMatrix b b Astar = L⁻¹ * Matrix.splitUpperBidiag θstar φ * L := by
    rw [toMatrix_basisOfIsUnitMat w hL_det, hAs]
  have hdiagA : (LinearMap.toMatrix b b A).IsDiag := by
    rw [hAb]; exact fun _ _ h ↦ Matrix.diagonal_apply_ne θ h
  have hE : IsPrimIdempotentOrdering A (primitiveIdempotent A θ) :=
    isPrimIdempotentOrdering_iff_exists_basis.mpr ⟨b, hdiagA, by simpa [hAb] using hθ,
      fun i ↦ by simp [hAb]⟩
  have hb_mem : ∀ i, b i ∈ LinearMap.range (primitiveIdempotent A θ i) := fun i ↦ by
    have hb_eig : ∀ j, A (b j) = θ j • b j := fun j ↦ by
      simpa [hAb] using apply_basis_of_isDiag hdiagA j
    exact ⟨b i, by rw [primitiveIdempotent_apply_eigenbasis hθ hb_eig i i]; simp⟩
  have hE_eig : hE.eigenvalueSeq = θ := funext fun i ↦ by
    have hdiag := hE.toMatrix_eq_diagonal hb_mem; rw [hAb] at hdiag
    simpa using (congrArg (fun M : Matrix _ _ K ↦ M i i) hdiag).symm
  have hML_lt : ∀ r j : Fin (d + 1), (r : ℕ) + 1 < (j : ℕ) →
      (Matrix.splitUpperBidiag θstar φ * L) r j = 0 := fun r j hrj ↦ by
    rw [Matrix.splitUpperBidiag_mul_apply,
      show L r j = 0 from by
        have := r.isLt; have := j.isLt
        exact hLT.isUpperTriangular (Fin.lt_def.mpr (by simp at hrj ⊢; omega)),
      mul_zero, zero_add]
    split_ifs with hr
    · rw [show L ⟨(r : ℕ) + 1, by omega⟩ j = 0 from
        hLT.isUpperTriangular (Fin.lt_def.mpr (by simp; omega)), mul_zero]
    · rfl
  have hML_sup : ∀ k : Fin d, (Matrix.splitUpperBidiag θstar φ * L) k.castSucc k.succ = φ k := by
    intro k; have hd1 : L k.succ k.succ = 1 := hLT.apply_diag k.succ
    rw [Matrix.splitUpperBidiag_mul_apply,
      show L k.castSucc k.succ = 0 from hLT.isUpperTriangular (Fin.lt_def.mpr (by simp)),
      mul_zero, zero_add]; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
    rw [show (⟨(k : ℕ), k.isLt⟩ : Fin d) = k from rfl,
      show (⟨(k : ℕ) + 1, by omega⟩ : Fin (d + 1)) = k.succ from rfl, hd1, mul_one]
  refine ⟨hE, hE_eig, fun i j hij ↦ ?_, fun k h0 ↦ hφ k ?_⟩
  · rw [hE.sandwich_eq_zero_iff hb_mem, hAsb, Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_eq_zero fun r _ ↦ ?_
    rcases lt_or_ge (i : ℕ) (r : ℕ) with hir | hir
    · rw [show L⁻¹ i r = 0 from hLinv_T.isUpperTriangular (Fin.lt_def.mpr hir), zero_mul]
    · rw [hML_lt r j (by omega), mul_zero]
  · have hd2 : L⁻¹ k.castSucc k.castSucc = 1 := hLinv_T.apply_diag k.castSucc
    rw [hE.sandwich_eq_zero_iff hb_mem, hAsb, Matrix.mul_assoc, Matrix.mul_apply] at h0
    rw [sum_eq_single k.castSucc (fun r _ hr ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
      · rw [hML_lt r k.succ (by simp at hlt ⊢; omega), mul_zero]
      · rw [show L⁻¹ k.castSucc r = 0 from hLinv_T.isUpperTriangular (Fin.lt_def.mpr hgt),
          zero_mul]) (by simp), hd2, one_mul, hML_sup k] at h0; exact h0

private lemma splitLowerBidiag_mul_splitTransMat (θ : Fin (d + 1) → K) :
    Matrix.splitLowerBidiag θ * splitTransMat θ =
      splitTransMat θ * Matrix.splitLowerBidiag (θ ∘ Fin.rev) := by
  classical
  ext k j; rw [splitLowerBidiag_mul_apply, mul_splitLowerBidiag_apply, Function.comp_apply]
  by_cases hj : (j : ℕ) < d
  · simp only [hj, ↓reduceDIte]; rcases k with ⟨_ | k', hk'⟩
    · simp only [show ¬ 1 ≤ (⟨0, hk'⟩ : Fin (d + 1)).val by simp, ↓reduceDIte, add_zero,
        splitTransMat_apply, show (⟨0, hk'⟩ : Fin (d + 1)) = 0 from rfl, Fin.val_zero]
      rw [splitTransCoeff_zero_succ θ j.isLt]; ring
    · simp only [show 1 ≤ (⟨k' + 1, hk'⟩ : Fin (d + 1)).val by simp, ↓reduceDIte,
        splitTransMat_apply, Nat.add_sub_cancel, splitTransCoeff_succ_succ θ hk' j.isLt]; ring
  · have hj_eq : (j : ℕ) = d := by have := j.isLt; omega
    have hrev_j : Fin.rev j = 0 := Fin.ext (by simp [Fin.val_rev, hj_eq])
    simp only [hj, ↓reduceDIte, add_zero, hrev_j]
    have hlin : ∑ i ∈ range (d + 1), C (splitTransCoeff θ i (d + 1)) * tauPoly θ i = 0 := by
      have hpoly := etaPoly_eq_sum_splitTransCoeff_tauPoly θ (le_refl (d + 1))
      rw [sum_range_succ, splitTransCoeff_self, map_one, one_mul] at hpoly
      have hdeg_eq : etaPoly θ (d + 1) = tauPoly θ (d + 1) := by
        rw [etaPoly_def, tauPoly_def, tauPoly_def,
          filter_true_of_mem fun (i : Fin (d + 1)) _ ↦ i.isLt]
        exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
      linear_combination -hdeg_eq.symm.trans hpoly
    have hstep : ∀ t : ℕ, t ≤ d → splitTransCoeff θ (d - t) (d + 1) = 0 := fun t ↦ by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht; have hc := congrArg (lcoeff K (d - t)) hlin
        simp only [map_sum, map_zero, lcoeff_apply] at hc; rw [sum_eq_single (d - t)] at hc
        · have hlc := (monic_tauPoly θ (d - t)).leadingCoeff
          rw [leadingCoeff, natDegree_tauPoly θ (by omega)] at hlc
          rwa [coeff_C_mul, hlc, mul_one] at hc
        · intro i hi hne; rw [coeff_C_mul]; rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [coeff_eq_zero_of_natDegree_lt (by
              rw [natDegree_tauPoly θ (by have := mem_range.mp hi; omega)]; omega), mul_zero]
          · have := mem_range.mp hi
            rw [show i = d - (d - i) by omega, ih (d - i) (by omega) (by omega), zero_mul]
        · exact fun h ↦ absurd (mem_range.mpr (by omega)) h
    have h0 : splitTransCoeff θ k (d + 1) = 0 := by
      have := k.isLt; simpa [show d - (d - (k : ℕ)) = k by omega] using hstep (d - k) (by omega)
    rcases k with ⟨_ | k', hk'⟩
    · simp only [show ¬ 1 ≤ (⟨0, hk'⟩ : Fin (d + 1)).val by simp, ↓reduceDIte, add_zero,
        splitTransMat_apply, hj_eq, show (⟨0, hk'⟩ : Fin (d + 1)) = 0 from rfl]; ring
    · have h0' := splitTransCoeff_succ_succ θ hk' (Nat.lt_succ_self d)
      rw [h0, show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = j from Fin.ext hj_eq.symm, hrev_j]
        at h0'
      simp only [show 1 ≤ (⟨k' + 1, hk'⟩ : Fin (d + 1)).val by simp, ↓reduceDIte,
        splitTransMat_apply, Nat.add_sub_cancel, hj_eq]; linear_combination -h0'

private lemma isStandardOrdering_of_admissible_splitBidiag {P : ParamArray K d}
    (hP : P.IsAdmissible) (w : Module.Basis (Fin (d + 1)) K V) {A Astar : Module.End K V}
    (hA : LinearMap.toMatrix w w A = Matrix.splitLowerBidiag P.theta)
    (hAs : LinearMap.toMatrix w w Astar = Matrix.splitUpperBidiag P.thetaStar P.varphi) :
    ∃ hE : IsStandardOrdering A Astar (primitiveIdempotent A P.theta),
      hE.1.eigenvalueSeq = P.theta := by
  obtain ⟨hE1, hE1_eig, h1z, h1nz⟩ := upper_half_of_splitBidiag w hP.1.1 hP.2.1.1 hA hAs
  let R := splitTransMat P.theta
  have hR_unit : IsUnit R.det :=
    Matrix.IsUpperUnitriangular.isUnit_det ((Matrix.isUpperUnitriangular_def _).mpr
      ⟨fun i j hij ↦ splitTransCoeff_eq_zero_of_lt P.theta hij,
        fun i ↦ splitTransCoeff_self P.theta i⟩)
  let wdd := basisOfIsUnitMat w hR_unit
  have hAdd : LinearMap.toMatrix wdd wdd A = Matrix.splitLowerBidiag (P.theta ∘ Fin.rev) := by
    rw [toMatrix_basisOfIsUnitMat w hR_unit, hA, Matrix.mul_assoc,
      splitLowerBidiag_mul_splitTransMat, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_unit,
      Matrix.one_mul]
  have hAsdd : LinearMap.toMatrix wdd wdd Astar = Matrix.splitUpperBidiag P.thetaStar P.phi := by
    rw [toMatrix_basisOfIsUnitMat w hR_unit, hAs, Matrix.mul_assoc,
      hP.splitUpperBidiag_mul_splitTransMat, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_unit,
      Matrix.one_mul]
  obtain ⟨_, _, h2z, h2nz⟩ := upper_half_of_splitBidiag wdd (hP.1.1.comp Fin.rev_injective)
    hP.2.1.2 hAdd hAsdd
  have hprim_rev : ∀ i : Fin (d + 1),
      primitiveIdempotent A (P.theta ∘ Fin.rev) i = primitiveIdempotent A P.theta (Fin.rev i) :=
    fun i ↦ by
      simp only [primitiveIdempotent_def, lagrangePoly_def]; congr 1
      exact Finset.prod_bij (fun j _ ↦ Fin.rev j) (fun j hj ↦ Finset.mem_erase.mpr
        ⟨Fin.rev_injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨Fin.rev j, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (by rw [← Fin.rev_rev j, h]), Finset.mem_univ _⟩,
          Fin.rev_rev j⟩) (fun j _ ↦ by simp)
  refine ⟨⟨hE1, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, hE1_eig⟩
  · rcases lt_or_gt_of_ne (show (i : ℕ) ≠ (j : ℕ) from fun h ↦ by simp [h] at hij) with hlt | hgt
    · exact h1z i j (by rw [abs_of_neg (by omega)] at hij; omega)
    · rw [← Fin.rev_rev i, ← Fin.rev_rev j, ← hprim_rev, ← hprim_rev]
      exact h2z (Fin.rev i) (Fin.rev j) (by
        have := i.isLt; have := j.isLt
        rw [abs_of_nonneg (by omega)] at hij; simp [Fin.val_rev]; omega)
  · rcases lt_or_gt_of_ne (show (i : ℕ) ≠ (j : ℕ) from fun h ↦ by simp [h] at hij) with hlt | hgt
    · have heq : (i : ℕ) + 1 = (j : ℕ) := by rw [abs_of_neg (by omega)] at hij; omega
      let k : Fin d := ⟨i, by have := j.isLt; omega⟩
      rw [show i = k.castSucc from Fin.ext rfl, show j = k.succ from Fin.ext heq.symm]
      exact h1nz k
    · have heq : (j : ℕ) + 1 = (i : ℕ) := by rw [abs_of_nonneg (by omega)] at hij; omega
      have hri : (Fin.rev i : ℕ) < d := by have := i.isLt; rw [Fin.val_rev]; omega
      let k : Fin d := ⟨Fin.rev i, hri⟩
      rw [← Fin.rev_rev i, ← Fin.rev_rev j, ← hprim_rev, ← hprim_rev,
        show Fin.rev i = k.castSucc from Fin.ext rfl,
        show Fin.rev j = k.succ from Fin.ext (by have := i.isLt; simp [k, Fin.val_rev]; omega)]
      exact h2nz k

namespace ParamArray

/-- Sufficiency in Terwilliger's classification theorem: every admissible parameter array `P` of
diameter `d` over `K` is realized by an explicit Leonard system on `Fin (d + 1) → K`. -/
theorem IsAdmissible.exists_leonardSys {P : ParamArray K d} (hP : P.IsAdmissible) :
    ∃ Φ : LeonardSys K (Fin (d + 1) → K) d, Φ.paramArray = P := by
  let V₀ := Fin (d + 1) → K; let w := Pi.basisFun K (Fin (d + 1))
  let A : Module.End K V₀ := Matrix.toLin w w (Matrix.splitLowerBidiag P.theta)
  let Astar : Module.End K V₀ := Matrix.toLin w w (Matrix.splitUpperBidiag P.thetaStar P.varphi)
  have hA : LinearMap.toMatrix w w A = Matrix.splitLowerBidiag P.theta := by simp [A]
  have hAs : LinearMap.toMatrix w w Astar = Matrix.splitUpperBidiag P.thetaStar P.varphi := by
    simp [Astar]
  obtain ⟨hE, hE_eig⟩ := isStandardOrdering_of_admissible_splitBidiag hP w hA hAs
  have hs := Matrix.bidiagSymmScale_ne_zero hP.2.1.1
  let τ := scaledEndTranspose w (Matrix.bidiagSymmScale P.varphi) hs
  let B : Module.End K V₀ := (τ Astar).unop; let Bstar : Module.End K V₀ := (τ A).unop
  have hB : LinearMap.toMatrix w w B = Matrix.splitLowerBidiag P.thetaStar := by
    rw [toMatrix_unop_scaledEndTranspose, ← Matrix.unop_scaledTranspose _ hs, hAs,
      Matrix.unop_scaledTranspose_splitUpperBidiag]
  have hBs : LinearMap.toMatrix w w Bstar = Matrix.splitUpperBidiag P.theta P.varphi := by
    rw [toMatrix_unop_scaledEndTranspose, ← Matrix.unop_scaledTranspose _ hs, hA,
      Matrix.unop_scaledTranspose_splitLowerBidiag]
  obtain ⟨hE_dual, hE_dual_eig⟩ := isStandardOrdering_of_admissible_splitBidiag hP.dual w hB hBs
  have hτ_inv : ∀ X : Module.End K V₀, (τ (τ X).unop).unop = X :=
    unop_scaledEndTranspose_unop w _ hs
  have hτ_prim : ∀ i, (τ (primitiveIdempotent B P.thetaStar i)).unop =
      primitiveIdempotent Astar P.thetaStar i := fun i ↦ by
    rw [primitiveIdempotent_def, primitiveIdempotent_def]
    induction (lagrangePoly P.thetaStar i) using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial m c =>
      have hpow : (τ (B ^ m)).unop = Astar ^ m := by
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, map_mul, MulOpposite.unop_mul, ihm, hτ_inv, ← pow_succ']
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
        ← Algebra.smul_def, map_smul, MulOpposite.unop_smul, hpow]
  have hE_B : IsPrimIdempotentOrdering B (primitiveIdempotent B P.thetaStar) :=
    hE_dual.isPrimIdempotentOrdering
  have hsumA : Astar = ∑ i : Fin (d + 1), P.thetaStar i •
      primitiveIdempotent Astar P.thetaStar i := by
    have h1 := congrArg (fun X ↦ (τ X).unop) (hE_dual_eig ▸ hE_B.sum_eigenvalueSeq_smul.symm)
    rw [hτ_inv] at h1; change Astar = MulOpposite.opAddEquiv.symm (τ (∑ i : Fin (d + 1), _)) at h1
    rw [map_sum, map_sum] at h1; refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    change (τ (P.thetaStar i • primitiveIdempotent B P.thetaStar i)).unop = _
    rw [map_smul, MulOpposite.unop_smul, hτ_prim]
  have hprim_ord : IsPrimIdempotentOrdering Astar (primitiveIdempotent Astar P.thetaStar) := by
    have hne : ∀ i, primitiveIdempotent Astar P.thetaStar i ≠ 0 := fun i h0 ↦ hE_B.ne_zero i
      (by rw [← hτ_inv (primitiveIdempotent B P.thetaStar i), hτ_prim, h0, map_zero,
        MulOpposite.unop_zero])
    refine ⟨hne, fun i j ↦ ?_, ?_, ⟨P.thetaStar, hP.1.2, fun i ↦ ?_, hsumA⟩⟩
    · have h1 := congrArg (fun X ↦ (τ X).unop) (hE_B.mul_eq_ite j i)
      rw [map_mul, MulOpposite.unop_mul, hτ_prim, hτ_prim] at h1
      by_cases hij : i = j
      · subst hij; simpa [hτ_prim] using h1
      · simpa [hij, Ne.symm hij] using h1
    · have h1 := congrArg (fun X ↦ (τ X).unop) hE_B.sum_eq_one
      change MulOpposite.opAddEquiv.symm (τ (∑ i : Fin (d + 1), _)) = (τ 1).unop at h1
      rw [map_sum, map_sum, map_one, MulOpposite.unop_one] at h1
      exact (Finset.sum_congr rfl fun i _ ↦ (hτ_prim i).symm).trans h1
    · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ : ∃ v₀ : V₀,
          v₀ ∈ LinearMap.range (primitiveIdempotent Astar P.thetaStar i) ∧ v₀ ≠ 0 := by
        by_contra! hall; exact hne i (LinearMap.ext fun x ↦ hall _ ⟨x, rfl⟩)
      have hidem : ∀ u ∈ LinearMap.range (primitiveIdempotent Astar P.thetaStar i),
          primitiveIdempotent Astar P.thetaStar i u = u := by
        rintro _ ⟨x, rfl⟩
        have hsq := congrArg (fun X ↦ (τ X).unop) (hE_B.mul_self i)
        rw [map_mul, MulOpposite.unop_mul, hτ_prim] at hsq; exact LinearMap.congr_fun hsq x
      rw [finrank_eq_one_iff_of_ne_zero' ⟨v₀, hv₀_mem⟩
        (fun h0 ↦ hv₀_ne (congrArg Subtype.val h0))]
      rintro ⟨u, hu_mem⟩
      obtain ⟨T, _, hTv₀⟩ := LinearMap.exists_extend_of_notMem
        (0 : (⊥ : Submodule K V₀) →ₗ[K] V₀) (by simp [hv₀_ne] : v₀ ∉ (⊥ : Submodule K V₀)) u
      have hslice := congrArg (fun X ↦ (τ X).unop)
        (hE_B.sandwich_self_eq_smul hE_B.someBasis_mem_range (τ T).unop i)
      rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hτ_prim, hτ_inv, map_smul,
        MulOpposite.unop_smul, hτ_prim, ← mul_assoc] at hslice
      exact ⟨LinearMap.toMatrix hE_B.someBasis hE_B.someBasis (τ T).unop i i, Subtype.ext (by
        simpa [mul_apply_eq_comp, hidem v₀ hv₀_mem, hTv₀, hidem u hu_mem] using
          (LinearMap.congr_fun hslice v₀).symm)⟩
  have hEs : IsStandardOrdering Astar A (primitiveIdempotent Astar P.thetaStar) :=
    ⟨hprim_ord, fun i j hij ↦ by
      have h1 := congrArg (fun X ↦ (τ X).unop)
        (hE_dual.mul_eq_zero_of_dist_gt_one (i := j) (j := i) (by rwa [abs_sub_comm]))
      change (τ (primitiveIdempotent B P.thetaStar j * Bstar *
        primitiveIdempotent B P.thetaStar i)).unop = (τ 0).unop at h1
      rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hτ_prim, hτ_prim,
        hτ_inv, map_zero, MulOpposite.unop_zero] at h1; simpa [mul_assoc] using h1,
    fun i j hij h0 ↦ hE_dual.mul_ne_zero_of_dist_eq_one (i := j) (j := i) (by rwa [abs_sub_comm])
      (by have h1 := congrArg (fun X ↦ (τ X).unop) h0
          have hτ_p' : ∀ r, (τ (primitiveIdempotent Astar P.thetaStar r)).unop =
              primitiveIdempotent B P.thetaStar r := fun r ↦ by rw [← hτ_prim, hτ_inv]
          rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hτ_p', hτ_p',
            map_zero, MulOpposite.unop_zero] at h1
          change primitiveIdempotent B P.thetaStar j * Bstar *
            primitiveIdempotent B P.thetaStar i = 0; simpa [mul_assoc] using h1)⟩
  let Φ : LeonardSys K V₀ d := ⟨A, primitiveIdempotent A P.theta, Astar,
    primitiveIdempotent Astar P.thetaStar, hE, hEs⟩
  have hΦ_θs : Φ.thetaStar = P.thetaStar := (hprim_ord.eq_eigenvalueSeq hsumA).symm
  refine ⟨Φ, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ParamArray.ext hE_eig hΦ_θs (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · have hsb : Φ.IsSplitBasis w P.varphi := ⟨by rw [show Φ.theta = P.theta from hE_eig]; exact hA,
      by rw [hΦ_θs]; exact hAs⟩
    exact Φ.isAdmissible_paramArray.eq_of_varphi_zero_eq hP hd hE_eig hΦ_θs
      (congrFun hsb.eq_firstSplitSeq.symm ⟨0, hd⟩)

/-- Classification on `Fin (d + 1) → K`: `P` is the parameter array of a Leonard system on
`Fin (d + 1) → K` if and only if `P.IsAdmissible`. -/
theorem exists_leonardSys_fin_iff_isAdmissible (P : ParamArray K d) :
    (∃ Φ : LeonardSys K (Fin (d + 1) → K) d, Φ.paramArray = P) ↔ P.IsAdmissible :=
  ⟨fun ⟨Φ, hΦ⟩ ↦ hΦ ▸ Φ.isAdmissible_paramArray, IsAdmissible.exists_leonardSys⟩

end ParamArray

end Classification

/-- Universe-polymorphic classification theorem: `P` is the parameter array of some Leonard system
over `K` if and only if `P.IsAdmissible`. -/
theorem ParamArray.exists_leonardSys_iff_isAdmissible {K : Type u} [Field K] {d : ℕ}
    (P : ParamArray K d) :
    (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (Φ : LeonardSys K V d),
      Φ.paramArray = P) ↔ P.IsAdmissible :=
  ⟨fun ⟨_, _, _, Φ, hΦ⟩ ↦ hΦ ▸ Φ.isAdmissible_paramArray, fun hP ↦
    let ⟨Φ, hΦ⟩ := hP.exists_leonardSys; ⟨Fin (d + 1) → K, inferInstance, inferInstance, Φ, hΦ⟩⟩

section FundamentalInvariants

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

namespace ParamArray

/-- Fundamental constant $\beta = (\theta_0 - \theta_3)/(\theta_1 - \theta_2) - 1$ (`3 ≤ d`). -/
noncomputable def fundConst (P : ParamArray K d) (hd : 3 ≤ d) : K :=
  (P.theta ⟨0, by omega⟩ - P.theta ⟨3, by omega⟩) /
    (P.theta ⟨1, by omega⟩ - P.theta ⟨2, by omega⟩) - 1

lemma fundConst_def (P : ParamArray K d) (hd : 3 ≤ d) :
    P.fundConst hd = (P.theta ⟨0, by omega⟩ - P.theta ⟨3, by omega⟩) /
      (P.theta ⟨1, by omega⟩ - P.theta ⟨2, by omega⟩) - 1 := rfl

/-- Constant $\gamma = \theta_0 - \beta \theta_1 + \theta_2$ (`3 ≤ d`). -/
noncomputable def gamma (P : ParamArray K d) (hd : 3 ≤ d) : K :=
  P.theta ⟨0, by omega⟩ - P.fundConst hd * P.theta ⟨1, by omega⟩ + P.theta ⟨2, by omega⟩

lemma gamma_def (P : ParamArray K d) (hd : 3 ≤ d) :
    P.gamma hd = P.theta ⟨0, by omega⟩ - P.fundConst hd * P.theta ⟨1, by omega⟩ +
      P.theta ⟨2, by omega⟩ := rfl

/-- Constant $\varrho = \theta_0^2 - \beta \theta_0 \theta_1 + \theta_1^2 - \gamma(\theta_0 +
\theta_1)$ (`3 ≤ d`). -/
noncomputable def rho (P : ParamArray K d) (hd : 3 ≤ d) : K :=
  P.theta ⟨0, by omega⟩ ^ 2 - P.fundConst hd * P.theta ⟨0, by omega⟩ * P.theta ⟨1, by omega⟩ +
    P.theta ⟨1, by omega⟩ ^ 2 - P.gamma hd * (P.theta ⟨0, by omega⟩ + P.theta ⟨1, by omega⟩)

lemma rho_def (P : ParamArray K d) (hd : 3 ≤ d) :
    P.rho hd = P.theta ⟨0, by omega⟩ ^ 2 -
      P.fundConst hd * P.theta ⟨0, by omega⟩ * P.theta ⟨1, by omega⟩ + P.theta ⟨1, by omega⟩ ^ 2 -
      P.gamma hd * (P.theta ⟨0, by omega⟩ + P.theta ⟨1, by omega⟩) := rfl

/-- Invariant value $\kappa = \gamma^2 + (2 - \beta)\varrho$ (`3 ≤ d`). -/
noncomputable def invVal (P : ParamArray K d) (hd : 3 ≤ d) : K :=
  P.gamma hd ^ 2 + (2 - P.fundConst hd) * P.rho hd

lemma invVal_def (P : ParamArray K d) (hd : 3 ≤ d) :
    P.invVal hd = P.gamma hd ^ 2 + (2 - P.fundConst hd) * P.rho hd := rfl

/-- Every four-term ratio of `P.theta` equals `P.fundConst hd + 1` when `P.IsAdmissible`. -/
theorem IsAdmissible.theta_ratio_eq_fundConst_add_one {P : ParamArray K d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) (i : ℕ) (hi : i + 3 ≤ d) :
    (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
      (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = P.fundConst hd + 1 := by
  rcases hP.2.2.2.2 with ⟨β, hθ, _⟩
  rw [fundConst, hθ 0 (by omega), sub_add_cancel]; exact hθ i hi

/-- Every four-term ratio of `P.thetaStar` equals `P.fundConst hd + 1` when `P.IsAdmissible`. -/
theorem IsAdmissible.thetaStar_ratio_eq_fundConst_add_one {P : ParamArray K d}
    (hP : P.IsAdmissible) (hd : 3 ≤ d) (i : ℕ) (hi : i + 3 ≤ d) :
    (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
      (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩) = P.fundConst hd + 1 := by
  rcases hP.2.2.2.2 with ⟨β, hθ, hθs⟩
  rw [fundConst, hθ 0 (by omega), sub_add_cancel]; exact hθs i hi

/-- For `P.IsAdmissible` and `3 ≤ d`, `P.theta` is `(P.fundConst hd, P.gamma hd)`-recurrent. -/
theorem IsAdmissible.isBetaGammaRecurrent_theta {P : ParamArray K d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) : IsBetaGammaRecurrent (P.fundConst hd) (P.gamma hd) P.theta := by
  obtain ⟨γ, hγ⟩ := (isBetaRecurrent_iff_exists_isBetaGammaRecurrent _ P.theta).mp fun i hi ↦ by
    linear_combination (div_eq_iff (sub_ne_zero.mpr (hP.1.1.ne (Fin.ne_of_val_ne (by simp))))).mp
      (hP.theta_ratio_eq_fundConst_add_one hd i hi)
  rwa [show P.gamma hd = γ from hγ 0 (by omega)]

/-- For `P.IsAdmissible` and `3 ≤ d`, `P.rho hd` satisfies the symmetric quadratic relation on all
adjacent eigenvalue pairs. -/
theorem IsAdmissible.rho_eq {P : ParamArray K d} (hP : P.IsAdmissible) (hd : 3 ≤ d) (i : Fin d) :
    P.theta i.castSucc ^ 2 - P.fundConst hd * P.theta i.castSucc * P.theta i.succ +
      P.theta i.succ ^ 2 - P.gamma hd * (P.theta i.castSucc + P.theta i.succ) = P.rho hd := by
  obtain ⟨ϱ, hϱ⟩ := exists_askeyWilsonPoly_eq_zero_of_isBetaGammaRecurrent
    (hP.isBetaGammaRecurrent_theta hd)
  exact (hϱ i).trans (hϱ ⟨0, by omega⟩).symm

/-- Existence and uniqueness of `(γ, ϱ)` for an admissible parameter array (`3 ≤ d`). -/
theorem IsAdmissible.existsUnique_gamma_rho {P : ParamArray K d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) :
    ∃! p : K × K, IsBetaGammaRecurrent (P.fundConst hd) p.1 P.theta ∧
      ∀ i : Fin d, P.theta i.castSucc ^ 2 - P.fundConst hd * P.theta i.castSucc * P.theta i.succ +
        P.theta i.succ ^ 2 - p.1 * (P.theta i.castSucc + P.theta i.succ) = p.2 :=
  ⟨⟨P.gamma hd, P.rho hd⟩, ⟨hP.isBetaGammaRecurrent_theta hd, hP.rho_eq hd⟩,
    fun ⟨γ, ϱ⟩ ⟨hγ, hϱ⟩ ↦ Prod.ext (hγ 0 (by omega)).symm (by
      have h0 := hϱ ⟨0, by omega⟩; rw [(hγ 0 (by omega)).symm] at h0; exact h0.symm)⟩

/-- Three-point formula $\kappa = (\theta_{i-1} - \theta_{i+1})^2 +
(\beta + 2)(\theta_i - \theta_{i-1})(\theta_i - \theta_{i+1})$ for `1 ≤ i` and `i + 1 ≤ d`. -/
theorem IsAdmissible.invVal_eq {P : ParamArray K d} (hP : P.IsAdmissible) (hd : 3 ≤ d)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ d) :
    P.invVal hd = (P.theta ⟨i - 1, by omega⟩ - P.theta ⟨i + 1, by omega⟩) ^ 2 +
      (P.fundConst hd + 2) * (P.theta ⟨i, by omega⟩ - P.theta ⟨i - 1, by omega⟩) *
        (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 1, by omega⟩) := by
  have hγ : P.gamma hd = P.theta ⟨i - 1, by omega⟩ - P.fundConst hd * P.theta ⟨i, by omega⟩ +
      P.theta ⟨i + 1, by omega⟩ := by
    simpa [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] using
      (hP.isBetaGammaRecurrent_theta hd (i - 1) (by omega)).symm
  have hϱ1 := (hP.rho_eq hd ⟨i - 1, by omega⟩).symm
  rw [show (⟨i - 1, by omega⟩ : Fin d).castSucc = ⟨i - 1, by omega⟩ from rfl,
    show (⟨i - 1, by omega⟩ : Fin d).succ = ⟨i, by omega⟩ from Fin.ext (by simp; omega)] at hϱ1
  rw [invVal, hϱ1, hγ]; ring

/-- `fundConst` is invariant under `ParamArray.dual` for admissible parameter arrays. -/
theorem IsAdmissible.dual_fundConst {P : ParamArray K d} (hP : P.IsAdmissible) (hd : 3 ≤ d) :
    P.dual.fundConst hd = P.fundConst hd := by
  rw [fundConst, ParamArray.dual_def]; dsimp only
  rw [hP.thetaStar_ratio_eq_fundConst_add_one hd 0 (by omega), add_sub_cancel_right]

/-- `fundConst` is invariant under `ParamArray.down`. -/
@[simp, grind =] lemma down_fundConst (P : ParamArray K d) (hd : 3 ≤ d) :
    P.down.fundConst hd = P.fundConst hd := by simp [fundConst_def, ParamArray.down_def]

/-- `fundConst` is invariant under `ParamArray.ddown` for admissible parameter arrays. -/
theorem IsAdmissible.ddown_fundConst {P : ParamArray K d} (hP : P.IsAdmissible) (hd : 3 ≤ d) :
    P.ddown.fundConst hd = P.fundConst hd := by
  rw [fundConst, ParamArray.ddown_def]; dsimp only [Function.comp_apply]
  rw [ddown_theta_ratio P.theta (i := 0) (by omega),
    hP.theta_ratio_eq_fundConst_add_one hd (d - 3 - 0) (by omega), add_sub_cancel_right]

/-- `fundConst` is invariant under every nondegenerate affine transformation. -/
theorem affine_fundConst (P : ParamArray K d) (hd : 3 ≤ d) {ξ : K} (ζ ξstar ζstar : K)
    (hξ : ξ ≠ 0) : (P.affine ξ ζ ξstar ζstar).fundConst hd = P.fundConst hd := by
  have hsub : ∀ a b : K, ξ * a + ζ - (ξ * b + ζ) = ξ * (a - b) := fun a b ↦ by ring
  simp only [fundConst, ParamArray.affine_def, hsub, mul_div_mul_left _ _ hξ]

/-- `invVal` is invariant under `ParamArray.down`. -/
@[simp, grind =] lemma down_invVal (P : ParamArray K d) (hd : 3 ≤ d) :
    P.down.invVal hd = P.invVal hd := by
  simp [invVal_def, rho_def, gamma_def, fundConst_def, ParamArray.down_def]

/-- `invVal` is invariant under `ParamArray.ddown` for admissible parameter arrays. -/
theorem IsAdmissible.ddown_invVal {P : ParamArray K d} (hP : P.IsAdmissible) (hd : 3 ≤ d) :
    P.ddown.invVal hd = P.invVal hd := by
  rw [hP.ddown.invVal_eq hd 1 (le_refl 1) (by omega), hP.ddown_fundConst hd,
    hP.invVal_eq hd (d - 1) (by omega) (by omega)]
  simp only [ParamArray.ddown_def, Function.comp_apply,
    show Fin.rev (⟨0, by omega⟩ : Fin (d + 1)) = ⟨d - 1 + 1, by omega⟩ from
      Fin.ext (by simp; omega),
    show Fin.rev (⟨1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ from Fin.ext (by simp),
    show Fin.rev (⟨2, by omega⟩ : Fin (d + 1)) = ⟨d - 1 - 1, by omega⟩ from
      Fin.ext (by simp [Fin.val_rev]; omega)]; ring

/-- `invVal` scales by `ξ ^ 2` under a nondegenerate affine transformation. -/
theorem IsAdmissible.affine_invVal {P : ParamArray K d} (hP : P.IsAdmissible) (hd : 3 ≤ d)
    {ξ ξstar : K} (ζ ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (P.affine ξ ζ ξstar ζstar).invVal hd = ξ ^ 2 * P.invVal hd := by
  rw [(hP.affine ζ ζstar hξ hξstar).invVal_eq hd 1 (le_refl 1) (by omega),
    P.affine_fundConst hd ζ ξstar ζstar hξ, hP.invVal_eq hd 1 (le_refl 1) (by omega)]
  simp only [ParamArray.affine_def]; ring

end ParamArray

namespace LeonardSys

/-- Fundamental constant $\beta$ of a Leonard system of diameter `d ≥ 3`. -/
noncomputable def fundConst (Φ : LeonardSys K V d) (hd : 3 ≤ d) : K := Φ.paramArray.fundConst hd

lemma fundConst_def (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.fundConst hd = Φ.paramArray.fundConst hd := rfl

/-- Invariant value $\kappa$ of a Leonard system of diameter `d ≥ 3`. -/
noncomputable def invVal (Φ : LeonardSys K V d) (hd : 3 ≤ d) : K := Φ.paramArray.invVal hd

lemma invVal_def (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.invVal hd = Φ.paramArray.invVal hd := rfl

/-- `LeonardSys.fundConst` is invariant under `LeonardSys.dual`. -/
theorem dual_fundConst (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.dual.fundConst hd = Φ.fundConst hd := by
  rw [fundConst, fundConst, Φ.dual_paramArray]; exact Φ.isAdmissible_paramArray.dual_fundConst hd

/-- `LeonardSys.fundConst` is invariant under `LeonardSys.down`. -/
@[simp, grind =] lemma down_fundConst (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.down.fundConst hd = Φ.fundConst hd := by
  rw [fundConst, fundConst, Φ.down_paramArray]; exact Φ.paramArray.down_fundConst hd

/-- `LeonardSys.fundConst` is invariant under `LeonardSys.ddown`. -/
theorem ddown_fundConst (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.ddown.fundConst hd = Φ.fundConst hd := by
  rw [fundConst, fundConst, Φ.ddown_paramArray]
  exact Φ.isAdmissible_paramArray.ddown_fundConst hd

/-- `LeonardSys.fundConst` is invariant under nondegenerate affine transformations. -/
theorem affine_fundConst (Φ : LeonardSys K V d) (hd : 3 ≤ d)
    (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).fundConst hd = Φ.fundConst hd := by
  rw [fundConst, fundConst, Φ.affine_paramArray]
  exact Φ.paramArray.affine_fundConst hd ζ ξstar ζstar hξ

/-- `LeonardSys.invVal` is invariant under `LeonardSys.down`. -/
@[simp, grind =] lemma down_invVal (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.down.invVal hd = Φ.invVal hd := by
  rw [invVal, invVal, Φ.down_paramArray]; exact Φ.paramArray.down_invVal hd

/-- `LeonardSys.invVal` is invariant under `LeonardSys.ddown`. -/
theorem ddown_invVal (Φ : LeonardSys K V d) (hd : 3 ≤ d) :
    Φ.ddown.invVal hd = Φ.invVal hd := by
  rw [invVal, invVal, Φ.ddown_paramArray]; exact Φ.isAdmissible_paramArray.ddown_invVal hd

/-- `LeonardSys.invVal` scales by `ξ ^ 2` under a nondegenerate affine transformation. -/
theorem affine_invVal (Φ : LeonardSys K V d) (hd : 3 ≤ d)
    (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).invVal hd = ξ ^ 2 * Φ.invVal hd := by
  rw [invVal, invVal, Φ.affine_paramArray]
  exact Φ.isAdmissible_paramArray.affine_invVal hd ζ ζstar hξ hξstar

/-- All Leonard systems associated to the same Leonard pair `(A, Astar)` share `fundConst`. -/
theorem fundConst_eq_of_associated {Φ Φ' : LeonardSys K V d} (hd : 3 ≤ d)
    (hA : Φ'.A = Φ.A) (hAs : Φ'.Astar = Φ.Astar) : Φ'.fundConst hd = Φ.fundConst hd := by
  rcases Φ.eq_of_associated hA hAs with rfl | rfl | rfl | rfl
  · rfl
  · exact Φ.down_fundConst hd
  · exact Φ.ddown_fundConst hd
  · rw [Φ.down.ddown_fundConst hd, Φ.down_fundConst hd]

/-- All Leonard systems associated to the same Leonard pair `(A, Astar)` share `invVal`. -/
theorem invVal_eq_of_associated {Φ Φ' : LeonardSys K V d} (hd : 3 ≤ d)
    (hA : Φ'.A = Φ.A) (hAs : Φ'.Astar = Φ.Astar) : Φ'.invVal hd = Φ.invVal hd := by
  rcases Φ.eq_of_associated hA hAs with rfl | rfl | rfl | rfl
  · rfl
  · exact Φ.down_invVal hd
  · exact Φ.ddown_invVal hd
  · rw [Φ.down.ddown_invVal hd, Φ.down_invVal hd]

end LeonardSys

namespace FormsLeonardPair

/-- Intrinsic fundamental constant $\beta$ of a Leonard pair `(A, Astar)`
(`dim V = d + 1 ≥ 4`). -/
noncomputable def fundConst {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    (hdim : Module.finrank K V = d + 1) (hd : 3 ≤ d) : K :=
  (h.exists_leonardSys_of_finrank_eq hdim).choose.fundConst hd

lemma fundConst_def {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    (hdim : Module.finrank K V = d + 1) (hd : 3 ≤ d) :
    h.fundConst hdim hd = (h.exists_leonardSys_of_finrank_eq hdim).choose.fundConst hd := rfl

/-- `FormsLeonardPair.fundConst` agrees with `Φ.fundConst hd` on every associated Leonard system.
-/
theorem fundConst_eq {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    (hdim : Module.finrank K V = d + 1) (hd : 3 ≤ d)
    (Φ : LeonardSys K V d) (hA : Φ.A = A) (hAs : Φ.Astar = Astar) :
    h.fundConst hdim hd = Φ.fundConst hd :=
  let hspec := (h.exists_leonardSys_of_finrank_eq hdim).choose_spec
  Φ.fundConst_eq_of_associated hd (hspec.1.trans hA.symm) (hspec.2.trans hAs.symm)

/-- Intrinsic invariant value $\kappa$ of a Leonard pair `(A, Astar)` (`dim V = d + 1 ≥ 4`). -/
noncomputable def invVal {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    (hdim : Module.finrank K V = d + 1) (hd : 3 ≤ d) : K :=
  (h.exists_leonardSys_of_finrank_eq hdim).choose.invVal hd

lemma invVal_def {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    (hdim : Module.finrank K V = d + 1) (hd : 3 ≤ d) :
    h.invVal hdim hd = (h.exists_leonardSys_of_finrank_eq hdim).choose.invVal hd := rfl

/-- `FormsLeonardPair.invVal` agrees with `Φ.invVal hd` on every associated Leonard system. -/
theorem invVal_eq {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    (hdim : Module.finrank K V = d + 1) (hd : 3 ≤ d)
    (Φ : LeonardSys K V d) (hA : Φ.A = A) (hAs : Φ.Astar = Astar) :
    h.invVal hdim hd = Φ.invVal hd :=
  let hspec := (h.exists_leonardSys_of_finrank_eq hdim).choose_spec
  Φ.invVal_eq_of_associated hd (hspec.1.trans hA.symm) (hspec.2.trans hAs.symm)

end FormsLeonardPair

/-- Positive non-vacuity witness at diameter `d = 3` over `ℚ` (Krawtchouk-type admissible
parameter array realizing an explicit Leonard system on `Fin 4 → ℚ` with `β = 2` and `κ = 0`). -/
theorem ParamArray.exists_isAdmissible_fin_three :
    ∃ (P : ParamArray ℚ 3) (Φ : LeonardSys ℚ (Fin 4 → ℚ) 3),
      P.IsAdmissible ∧ Φ.paramArray = P ∧ P.fundConst (le_refl 3) = 2 ∧
        P.invVal (le_refl 3) = 0 := by
  let P : ParamArray ℚ 3 := ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![3, 4, 3], ![6, 8, 6]⟩
  have hS : P.symSum 1 = 1 ∧ P.symSum 2 = (4 : ℚ) / 3 ∧ P.symSum 3 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [ParamArray.symSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num [P, Fin.rev])
  have hP : P.IsAdmissible := by
    refine ⟨⟨by decide, by decide⟩, ⟨fun k ↦ by fin_cases k <;> norm_num [P],
        fun k ↦ by fin_cases k <;> norm_num [P]⟩, ?_, ?_, ⟨2, ?_, ?_⟩⟩
    · intro _ k; fin_cases k <;> [rw [hS.1]; rw [hS.2.1]; rw [hS.2.2]] <;> norm_num [P]
    · intro _ k; fin_cases k <;> [rw [hS.1]; rw [hS.2.1]; rw [hS.2.2]] <;> norm_num [P]
    · intro i hi; obtain rfl : i = 0 := by omega
      norm_num [P]
    · intro i hi; obtain rfl : i = 0 := by omega
      norm_num [P]
  obtain ⟨Φ, hΦ⟩ := hP.exists_leonardSys
  refine ⟨P, Φ, hP, hΦ, by norm_num [ParamArray.fundConst, P], ?_⟩
  rw [hP.invVal_eq (le_refl 3) 1 (le_refl 1) (by omega)]; norm_num [ParamArray.fundConst, P]

/-- Negative witness: a parameter array at diameter `d = 3` over `ℚ` with a vanishing split entry
fails `ParamArray.IsAdmissible`. -/
theorem ParamArray.exists_not_isAdmissible_fin_three :
    ∃ P : ParamArray ℚ 3, ¬ P.IsAdmissible :=
  ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 1], ![1, 1, 1]⟩, fun h ↦ h.2.1.1 0 rfl⟩

end FundamentalInvariants

end Module.End
