module

public import PaperLib.RingTheory.LocallyFiniteDerivation.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.MvPolynomial.Rescale

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler

/-!
# Classification and Linearization of Locally Finite Plane Automorphisms

Over an algebraically closed field `K` of characteristic zero, this module classifies locally
finite `K`-algebra automorphisms of the bivariate polynomial algebra `K[X_0, X_1]` up to
conjugation (`AlgEquiv.isLocallyFinite_plane_classification`) and deduces Furter–Maubach's
semisimple linearization theorem (`AlgEquiv.IsSemisimple.exists_conj_eq_diag`):

1. **Tame Jung dichotomy exclusion**: every locally finite automorphism has bounded `X_0`-orbit
   degrees, so Jung's amalgamated-product dichotomy
   (`PlaneAutomorphism.exists_conj_mem_or_exp_growth`) conjugates it into the affine or Jonquières
   subgroup; over `IsAlgClosed K`, every affine plane automorphism conjugates into the Jonquières
   subgroup by upper-triangularizing its linear part.
2. **Jonquières canonical form reduction**: eliminating translations and non-resonant univariate
   monomials splits into triangular translations `(X_0, X_1 + f(X_0))`, non-fixed shift-scalings
   `(X_0 + 1, μ X_1)`, non-root-of-unity resonant shears `(β X_0, β^m X_1 + β^m X_0^m)` (`m ≥ 2`),
   root-of-unity resonant shears `(ζ X_0, ζ^m X_1 + X_0^m g(X_0^d))`, and linear normal forms
   `(μ_1 X_0, μ_2 X_1)` or `(μ(X_0 + X_1), μ X_1)`.
3. **Semisimple linearization**: every finite-dimensional invariant subspace of a semisimple plane
   automorphism carries a semisimple restriction, ruling out every non-diagonal normal form and
   conjugating every semisimple automorphism to `MvPolynomial.rescaleEquiv ![μ₁, μ₂]`.

## Main declarations

- `AlgEquiv.isLocallyFinite_plane_classification`.
- `AlgEquiv.IsSemisimple.exists_conj_eq_diag`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

/-! ### 1. Elementary plane automorphism helpers -/

namespace AlgEquiv

open MvPolynomial MvPolynomial.PlaneAutomorphism

section PlaneHelpers

private lemma algEquiv_C {K : Type*} [Field K]
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (r : K) :
    σ (C r) = C r := by
  rw [← algebraMap_eq, σ.commutes, algebraMap_eq]

private lemma algEquiv_aeval {K : Type*} [Field K]
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (x : MvPolynomial (Fin 2) K)
    (P : K[X]) :
    σ (Polynomial.aeval x P) = Polynomial.aeval (σ x) P :=
  (Polynomial.aeval_algHom_apply σ.toAlgHom x P).symm

private noncomputable def mkUpperEl {K : Type*} [Field K] (Q : K[X]) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let fwd : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![X 0 + Polynomial.aeval (X 1) Q, X 1]
  let inv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![X 0 - Polynomial.aeval (X 1) Q, X 1]
  AlgEquiv.ofAlgHom fwd inv
    (algHom_ext fun i ↦ by
      fin_cases i
      · change fwd (inv (X 0)) = X 0
        rw [show inv (X 0) = X 0 - Polynomial.aeval (X 1) Q by simp [inv],
          map_sub, ← Polynomial.aeval_algHom_apply fwd (X 1) Q]
        simp [fwd]
      · change fwd (inv (X 1)) = X 1
        simp [fwd, inv])
    (algHom_ext fun i ↦ by
      fin_cases i
      · change inv (fwd (X 0)) = X 0
        rw [show fwd (X 0) = X 0 + Polynomial.aeval (X 1) Q by simp [fwd],
          map_add, ← Polynomial.aeval_algHom_apply inv (X 1) Q]
        simp [inv]
      · change inv (fwd (X 1)) = X 1
        simp [fwd, inv])

@[simp]
private lemma mkUpperEl_X_zero {K : Type*} [Field K] (Q : K[X]) :
    mkUpperEl Q (X 0) = X 0 + Polynomial.aeval (X 1) Q := by
  simp [mkUpperEl]

@[simp]
private lemma mkUpperEl_X_one {K : Type*} [Field K] (Q : K[X]) :
    mkUpperEl Q (X 1) = X 1 := by
  simp [mkUpperEl]

@[simp]
private lemma mkUpperEl_symm_X_zero {K : Type*} [Field K] (Q : K[X]) :
    (mkUpperEl Q).symm (X 0) = X 0 - Polynomial.aeval (X 1) Q := by
  simp [mkUpperEl]

@[simp]
private lemma mkUpperEl_symm_X_one {K : Type*} [Field K] (Q : K[X]) :
    (mkUpperEl Q).symm (X 1) = X 1 := by
  simp [mkUpperEl]

private lemma totalDegree_le_of_isLocallyFinite {K : Type*} [Field K]
    {ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K} (hψ : ψ.IsLocallyFinite) :
    ∃ M : ℕ, ∀ n : ℕ, ((ψ ^ n) (X 0)).totalDegree ≤ M := by
  classical
  have : Module.Finite K (ψ.orbitSubmodule (X 0)) := hψ (X 0)
  obtain ⟨S, hS⟩ :=
    Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (ψ.orbitSubmodule (X 0)))
  refine ⟨S.sup MvPolynomial.totalDegree, fun n ↦ ?_⟩
  have hpow : (ψ ^ n) (X 0) = (⇑ψ)^[n] (X 0) := by
    induction n with
    | zero => rfl
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ_apply', ih]
  have hmem : (ψ ^ n) (X 0) ∈ Submodule.span K (S : Set (MvPolynomial (Fin 2) K)) := by
    rw [hS, hpow]
    exact ψ.iterate_mem_orbitSubmodule (X 0) n
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ ?_)
    (fun r _ _ hu ↦ ?_) hmem
  · intro p hp
    exact Finset.le_sup (f := MvPolynomial.totalDegree) (Finset.mem_coe.mp hp)
  · exact le_trans (totalDegree_add _ _) (max_le hu hv)
  · exact le_trans (totalDegree_smul_le _ _) hu

private lemma exists_conj_mem_jonquieres_of_isLocallyFinite {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (hψ : ψ.IsLocallyFinite) :
    ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      σ * ψ * σ⁻¹ ∈ jonquieresSubgroup K := by
  rcases exists_conj_mem_or_exp_growth ψ with ⟨σ, hA | hJ⟩ | ⟨σ, hexp⟩
  · by_cases hJ : σ * ψ * σ⁻¹ ∈ jonquieresSubgroup K
    · exact ⟨σ, hJ⟩
    · let ψ₁ := σ * ψ * σ⁻¹
      have hψ₁A : ψ₁ ∈ affineSubgroup (Fin 2) K := hA
      obtain ⟨hdeg0, hdeg1⟩ := (mem_affineSubgroup_iff_totalDegree_le_one ψ₁).mp hψ₁A
      have ha10 : (ψ₁ (X 1)).coeff (Finsupp.single 0 1) ≠ 0 :=
        coeff_X_zero_ne_zero_of_mem_affine_not_jonquieres hψ₁A hJ
      set a₀₀ := (ψ₁ (X 0)).coeff (Finsupp.single 0 1)
      set a₀₁ := (ψ₁ (X 0)).coeff (Finsupp.single 1 1)
      set c₀ := (ψ₁ (X 0)).coeff 0
      set a₁₀ := (ψ₁ (X 1)).coeff (Finsupp.single 0 1)
      set a₁₁ := (ψ₁ (X 1)).coeff (Finsupp.single 1 1)
      set c₁ := (ψ₁ (X 1)).coeff 0
      have hψ₁0 := eq_linear_of_totalDegree_le_one hdeg0
      have hψ₁1 := eq_linear_of_totalDegree_le_one hdeg1
      let P : K[X] :=
        Polynomial.X ^ 2 - Polynomial.C (a₀₀ + a₁₁) * Polynomial.X +
          Polynomial.C (a₀₀ * a₁₁ - a₀₁ * a₁₀)
      have hP_deg : P.natDegree = 2 := by
        have hdeg_lin : (Polynomial.C (a₀₀ + a₁₁) * Polynomial.X -
            Polynomial.C (a₀₀ * a₁₁ - a₀₁ * a₁₀) : K[X]).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
        have hP_eq : P = Polynomial.X ^ 2 - (Polynomial.C (a₀₀ + a₁₁) * Polynomial.X -
            Polynomial.C (a₀₀ * a₁₁ - a₀₁ * a₁₀)) := by
          simp only [P]; ring
        rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
          Polynomial.natDegree_X_pow (R := K) 2]
        rw [Polynomial.natDegree_X_pow (R := K) 2]
        exact Nat.lt_of_le_of_lt hdeg_lin Nat.one_lt_two
      have hP_deg_pos : P.degree ≠ 0 :=
        ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (hP_deg.symm ▸ by decide))
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root P hP_deg_pos
      have hlam_eq : lam ^ 2 - (a₀₀ + a₁₁) * lam + (a₀₀ * a₁₁ - a₀₁ * a₁₀) = 0 := by
        simpa [P, Polynomial.IsRoot.def] using hlam
      have hdet_τ : (0 : K) * (lam - a₀₀) - 1 * a₁₀ ≠ 0 := by simp [ha10]
      let τ := mkAffineAut (0 : K) 1 0 a₁₀ (lam - a₀₀) 0 hdet_τ
      have hτ_A : τ ∈ affineSubgroup (Fin 2) K := mkAffineAut_mem_affineSubgroup _ _ _ _ _ _ _
      have hconj_A : τ⁻¹ * ψ₁ * τ ∈ affineSubgroup (Fin 2) K :=
        (affineSubgroup (Fin 2) K).mul_mem
          ((affineSubgroup (Fin 2) K).mul_mem ((affineSubgroup (Fin 2) K).inv_mem hτ_A) hψ₁A)
          hτ_A
      have hconj_X1 :
          (τ⁻¹ * ψ₁ * τ) (X 1) = C lam * X 1 + C (a₁₀ * c₀ + (lam - a₀₀) * c₁) := by
        change τ.symm (ψ₁ (τ (X 1))) = _
        apply τ.injective
        rw [τ.apply_symm_apply, map_add, map_mul, algEquiv_C, algEquiv_C, mkAffineAut_X_one,
          C_0, add_zero, map_add, map_mul, map_mul, algEquiv_C, algEquiv_C, hψ₁0, hψ₁1]
        have heq1 : a₁₀ * a₀₀ + (lam - a₀₀) * a₁₀ = lam * a₁₀ := by ring
        have heq2 : a₁₀ * a₀₁ + (lam - a₀₀) * a₁₁ = lam * (lam - a₀₀) := by
          linear_combination -hlam_eq
        calc (C a₁₀ : MvPolynomial (Fin 2) K) * (C a₀₀ * X 0 + C a₀₁ * X 1 + C c₀) +
              C (lam - a₀₀) * (C a₁₀ * X 0 + C a₁₁ * X 1 + C c₁) =
            C (a₁₀ * a₀₀ + (lam - a₀₀) * a₁₀) * X 0 +
              C (a₁₀ * a₀₁ + (lam - a₀₀) * a₁₁) * X 1 +
              C (a₁₀ * c₀ + (lam - a₀₀) * c₁) := by
                simp only [C_add, C_mul]; ring
          _ = C (lam * a₁₀) * X 0 + C (lam * (lam - a₀₀)) * X 1 +
                C (a₁₀ * c₀ + (lam - a₀₀) * c₁) := by rw [heq1, heq2]
          _ = C lam * (C a₁₀ * X 0 + C (lam - a₀₀) * X 1) +
                C (a₁₀ * c₀ + (lam - a₀₀) * c₁) := by
                simp only [C_mul]; ring
      have hconj_J : τ⁻¹ * ψ₁ * τ ∈ jonquieresSubgroup K := by
        by_contra hnotJ
        have hne := coeff_X_zero_ne_zero_of_mem_affine_not_jonquieres hconj_A hnotJ
        rw [hconj_X1, AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, coeff_X,
          coeff_C] at hne
        simp [Finsupp.single_eq_single_iff] at hne
      refine ⟨τ⁻¹ * σ, ?_⟩
      have heq : (τ⁻¹ * σ) * ψ * (τ⁻¹ * σ)⁻¹ = τ⁻¹ * ψ₁ * τ := by
        simp only [ψ₁]; group
      rwa [heq]
  · exact ⟨σ, hJ⟩
  · exfalso
    obtain ⟨M, hM⟩ := totalDegree_le_of_isLocallyFinite ((isLocallyFinite_conj_iff ψ σ).mpr hψ)
    have hlt : M < 2 ^ (M + 1) := lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
    have hle := le_trans (hexp (M + 1)) (hM (M + 1))
    omega

private lemma exists_poly_comp_X_add_one_sub_C_mul {K : Type*} [Field K] [CharZero K]
    (α : K) (P : K[X]) :
    ∃ Q : K[X], Q.comp (Polynomial.X + 1) - Polynomial.C α * Q = P := by
  by_cases hα : α = 1
  · subst hα
    suffices h : ∀ N : ℕ, ∀ P : K[X], P.natDegree ≤ N →
        ∃ Q : K[X], Q.comp (Polynomial.X + 1) - Polynomial.C (1 : K) * Q = P from
      h P.natDegree P le_rfl
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro P hPN
      by_cases hP0 : P = 0
      · exact ⟨0, by simp [hP0]⟩
      · set d := P.natDegree
        have hd_ne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        let c : K := P.leadingCoeff * ((d + 1 : ℕ) : K)⁻¹
        let Q₀ : K[X] := Polynomial.C c * Polynomial.X ^ (d + 1)
        let R : K[X] := Q₀.comp (Polynomial.X + 1) - Polynomial.C 1 * Q₀
        have hR_eq : R = Polynomial.C c *
            ∑ j ∈ Finset.range (d + 1),
              Polynomial.C ((d + 1).choose j : K) * Polynomial.X ^ j := by
          have hbin : (Polynomial.X + (1 : K[X])) ^ (d + 1) =
              ∑ j ∈ Finset.range (d + 2),
                Polynomial.C ((d + 1).choose j : K) * Polynomial.X ^ j := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [one_pow, mul_one, mul_comm (Polynomial.X ^ j), Polynomial.C_eq_natCast]
          have hsplit : (Polynomial.X + (1 : K[X])) ^ (d + 1) - Polynomial.X ^ (d + 1) =
              ∑ j ∈ Finset.range (d + 1),
                Polynomial.C ((d + 1).choose j : K) * Polynomial.X ^ j := by
            rw [hbin, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, map_one, one_mul,
              add_sub_cancel_right]
          simp only [R, Q₀, Polynomial.C_1, one_mul, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub, hsplit]
        have hR_coeff_hi : ∀ k : ℕ, d < k → R.coeff k = 0 := fun k hk ↦ by
          rw [hR_eq, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          have hsum0 : (∑ j ∈ Finset.range (d + 1),
              (Polynomial.C ((d + 1).choose j : K) * Polynomial.X ^ j).coeff k) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Polynomial.coeff_C_mul_X_pow]
              split_ifs with hjk
              · have hj' := Finset.mem_range.mp hj; omega
              · rfl
          rw [hsum0, mul_zero]
        have hR_coeff_d : R.coeff d = P.leadingCoeff := by
          rw [hR_eq, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_C_mul_X_pow]
          simp_rw [eq_comm (a := d)]
          rw [Finset.sum_ite_eq']
          split_ifs with hd_mem
          · have hch : (d + 1).choose d = d + 1 := by
              rw [← Nat.choose_symm (Nat.le_succ d), show d + 1 - d = 1 by omega,
                Nat.choose_one_right]
            rw [hch, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
          · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_mem
        let P' := P - R
        have hP'_lt : P' = 0 ∨ P'.natDegree < d := by
          by_cases hP'0 : P' = 0
          · exact Or.inl hP'0
          · right
            have hdeg_le : P'.natDegree ≤ d := by
              rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro k hk
              have hPk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
              rw [show P' = P - R from rfl, Polynomial.coeff_sub, hPk, hR_coeff_hi k hk, sub_zero]
            have hc_d : P'.coeff d = 0 := by
              rw [show P' = P - R from rfl, Polynomial.coeff_sub, hR_coeff_d,
                Polynomial.coeff_natDegree, sub_self]
            exact lt_of_le_of_ne hdeg_le fun hEq ↦
              (Polynomial.leadingCoeff_ne_zero.mpr hP'0) (by rwa [Polynomial.leadingCoeff, hEq])
        rcases hP'_lt with hP'0 | hP'lt
        · exact ⟨Q₀, by
            rw [← sub_eq_zero,
              show Q₀.comp (Polynomial.X + 1) - Polynomial.C 1 * Q₀ - P = -P' from by
                simp only [R, P']; ring,
              hP'0, neg_zero]⟩
        · obtain ⟨Q₁, hQ₁⟩ := ih P'.natDegree (lt_of_lt_of_le hP'lt hPN) P' le_rfl
          refine ⟨Q₀ + Q₁, ?_⟩
          have hP_eq : P = R + P' := (add_sub_cancel _ _).symm
          rw [Polynomial.add_comp, mul_add, hP_eq, ← hQ₁]
          simp only [R]
          ring
  · suffices h : ∀ N : ℕ, ∀ P : K[X], P.natDegree ≤ N →
        ∃ Q : K[X], Q.comp (Polynomial.X + 1) - Polynomial.C α * Q = P from
      h P.natDegree P le_rfl
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro P hPN
      by_cases hP0 : P = 0
      · exact ⟨0, by simp [hP0]⟩
      · set d := P.natDegree
        have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
        let c : K := P.leadingCoeff * (1 - α)⁻¹
        let Q₀ : K[X] := Polynomial.C c * Polynomial.X ^ d
        let R : K[X] := Q₀.comp (Polynomial.X + 1) - Polynomial.C α * Q₀
        have hdeg_x1 : (Polynomial.X + (1 : K[X])).natDegree = 1 := by
          rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
        have hR_deg : R.natDegree ≤ d := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
            refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
            rw [Polynomial.natDegree_pow, hdeg_x1, mul_one]
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
              (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))
        have hR_coeff_d : R.coeff d = P.leadingCoeff := by
          have hmon : ((Polynomial.X + (1 : K[X])) ^ d).Monic := by
            simpa only [Polynomial.C_1] using (Polynomial.monic_X_add_C (1 : K)).pow d
          have hdeg : ((Polynomial.X + (1 : K[X])) ^ d).natDegree = d := by
            rw [Polynomial.natDegree_pow, hdeg_x1, mul_one]
          have hcd : ((Polynomial.X + (1 : K[X])) ^ d).coeff d = 1 := by
            simpa only [hdeg] using hmon.coeff_natDegree
          simp only [R, Q₀, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.X_comp, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_self, hcd, mul_one]
          dsimp only [c]
          calc c - α * c = (1 - α) * (P.leadingCoeff * (1 - α)⁻¹) := by ring
            _ = P.leadingCoeff := by
                rw [mul_comm P.leadingCoeff, ← mul_assoc, mul_inv_cancel₀ h1α, one_mul]
        let P' := P - R
        have hP'_lt : P' = 0 ∨ P'.natDegree < d := by
          by_cases hP'0 : P' = 0
          · exact Or.inl hP'0
          · right
            have hdeg_le : P'.natDegree ≤ d :=
              le_trans (Polynomial.natDegree_sub_le _ _) (max_le le_rfl hR_deg)
            have hc_d : P'.coeff d = 0 := by
              rw [show P' = P - R from rfl, Polynomial.coeff_sub, hR_coeff_d,
                Polynomial.coeff_natDegree, sub_self]
            exact lt_of_le_of_ne hdeg_le fun hEq ↦
              (Polynomial.leadingCoeff_ne_zero.mpr hP'0) (by rwa [Polynomial.leadingCoeff, hEq])
        rcases hP'_lt with hP'0 | hP'lt
        · exact ⟨Q₀, by
            rw [← sub_eq_zero,
              show Q₀.comp (Polynomial.X + 1) - Polynomial.C α * Q₀ - P = -P' from by
                simp only [R, P']; ring,
              hP'0, neg_zero]⟩
        · obtain ⟨Q₁, hQ₁⟩ := ih P'.natDegree (lt_of_lt_of_le hP'lt hPN) P' le_rfl
          refine ⟨Q₀ + Q₁, ?_⟩
          have hP_eq : P = R + P' := (add_sub_cancel _ _).symm
          rw [Polynomial.add_comp, mul_add, hP_eq, ← hQ₁]
          simp only [R]
          ring

private lemma exists_poly_cancel_nonresonant {K : Type*} [Field K] (α β : Kˣ) (P : K[X]) :
    ∃ Q P' : K[X],
      (∀ k : ℕ, P'.coeff k ≠ 0 → (β : K) ^ k = (α : K)) ∧
      Polynomial.C (α : K) * Q - Q.comp (Polynomial.C (β : K) * Polynomial.X) + P = P' := by
  classical
  let Q : K[X] := ∑ k ∈ P.support,
    if (β : K) ^ k = (α : K) then 0 else
      Polynomial.C (P.coeff k / ((β : K) ^ k - (α : K))) * Polynomial.X ^ k
  let P' := Polynomial.C (α : K) * Q - Q.comp (Polynomial.C (β : K) * Polynomial.X) + P
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if (β : K) ^ k = (α : K) then 0 else P.coeff k / ((β : K) ^ k - (α : K)) := fun k ↦ by
    simp only [Q, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ P.support,
        (if (β : K) ^ j = (α : K) then (0 : K[X]) else
          Polynomial.C (P.coeff j / ((β : K) ^ j - (α : K))) * Polynomial.X ^ j).coeff k =
        if j = k then
          (if (β : K) ^ k = (α : K) then 0 else P.coeff k / ((β : K) ^ k - (α : K)))
        else 0 := fun j _ ↦ by
      by_cases hjk : j = k
      · subst hjk
        by_cases hres : (β : K) ^ j = (α : K)
        · simp [hres]
        · simp [hres]
      · by_cases hres : (β : K) ^ j = (α : K)
        · simp [hres, hjk]
        · simp [hres, hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hk hres
    · rfl
    · rfl
    · rfl
    · simp only [Polynomial.notMem_support_iff.mp hk, zero_div]
  have hcomp_coeff : ∀ k : ℕ,
      (Q.comp (Polynomial.C (β : K) * Polynomial.X)).coeff k = (β : K) ^ k * Q.coeff k :=
    fun k ↦ by rw [Polynomial.comp_C_mul_X_coeff, mul_comm]
  refine ⟨Q, P', fun k hk ↦ ?_, rfl⟩
  by_contra hne
  apply hk
  simp only [P', Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    hcomp_coeff, hQ_coeff]
  have hif : (if (β : K) ^ k = (α : K) then (0 : K) else P.coeff k / ((β : K) ^ k - (α : K))) =
      P.coeff k / ((β : K) ^ k - (α : K)) := by
    by_cases h : (β : K) ^ k = (α : K)
    · exact absurd h hne
    · simp [h]
  rw [hif]
  have hsub : (β : K) ^ k - (α : K) ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

private lemma jonquieres_classify_finOrder {K : Type*} [Field K]
    (α β : Kˣ) (P : K[X])
    (hres : ∀ k : ℕ, P.coeff k ≠ 0 → (β : K) ^ k = (α : K))
    (hfin : IsOfFinOrder β) :
    P = 0 ∨
      ∃ (d m : ℕ) (g : K[X]), IsPrimitiveRoot (β : K) d ∧ 1 ≤ d ∧
        (α : K) = (β : K) ^ m ∧
        P = Polynomial.X ^ m * g.comp (Polynomial.X ^ d) := by
  classical
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · right
    have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
    obtain ⟨k₀, hk₀⟩ := hsupp
    let d := orderOf β
    have hd1 : 1 ≤ d := hfin.orderOf_pos
    have hprim_u : IsPrimitiveRoot β d := IsPrimitiveRoot.orderOf β
    have hprim : IsPrimitiveRoot (β : K) d :=
      ⟨by rw [← Units.val_pow_eq_pow_val, hprim_u.pow_eq_one, Units.val_one],
       fun l hl ↦ hprim_u.dvd_of_pow_eq_one l (Units.ext (by simpa using hl))⟩
    let m := k₀ % d
    have hm_lt : m < d := Nat.mod_lt k₀ hd1
    have hα_eq : (α : K) = (β : K) ^ m := by
      have hk₀_eq : (β : K) ^ k₀ = (α : K) := hres k₀ (Polynomial.mem_support_iff.mp hk₀)
      have hdiv : (β : K) ^ k₀ = (β : K) ^ m := by
        conv_lhs => rw [← Nat.div_add_mod k₀ d]
        rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
      exact hk₀_eq.symm.trans hdiv
    have hmod_eq : ∀ k ∈ P.support, k % d = m := fun k hk ↦ by
      have hk_eq : (β : K) ^ k = (β : K) ^ m :=
        (hres k (Polynomial.mem_support_iff.mp hk)).trans hα_eq
      have hkm : (β : K) ^ (k % d) = (β : K) ^ m := by
        rwa [show (β : K) ^ (k % d) = (β : K) ^ k by
          conv_rhs => rw [← Nat.div_add_mod k d]
          rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]]
      have hk_lt : k % d < d := Nat.mod_lt k hd1
      exact hprim.pow_inj hk_lt hm_lt hkm
    let g : K[X] := ∑ k ∈ P.support, Polynomial.C (P.coeff k) * Polynomial.X ^ ((k - m) / d)
    refine ⟨d, m, g, hprim, hd1, hα_eq, ?_⟩
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmk : k % d = m := hmod_eq k hk
    have hdiv_d : d ∣ k - m := by
      have heq : k = d * (k / d) + m := by rw [← hmk]; exact (Nat.div_add_mod k d).symm
      exact ⟨k / d, by omega⟩
    have hm_le : m ≤ k := by rw [← hmk]; exact Nat.mod_le k d
    have hk_eq : m + d * ((k - m) / d) = k := by
      rw [Nat.mul_div_cancel' hdiv_d, add_comm, Nat.sub_add_cancel hm_le]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
    rw [mul_left_comm (Polynomial.X ^ m), ← pow_add, hk_eq]

private lemma jonquieres_classify_nonFinOrder {K : Type*} [Field K]
    (α β : Kˣ) (P : K[X])
    (hres : ∀ k : ℕ, P.coeff k ≠ 0 → (β : K) ^ k = (α : K))
    (hnfin : ¬ IsOfFinOrder β) :
    P = 0 ∨ ∃ (k : ℕ) (c : K), c ≠ 0 ∧ (α : K) = (β : K) ^ k ∧
      P = Polynomial.C c * Polynomial.X ^ k := by
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · right
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hP0
    have hc : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    have hα_eq : (β : K) ^ k = (α : K) := hres k hc
    refine ⟨k, P.coeff k, hc, hα_eq.symm, ?_⟩
    ext j
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · subst hj; rfl
    · by_contra hne0
      have hj_eq : (β : K) ^ j = (β : K) ^ k := (hres j hne0).trans hα_eq.symm
      apply hnfin
      rw [isOfFinOrder_iff_pow_eq_one]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · refine ⟨k - j, by omega, Units.ext ?_⟩
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        have hmul : (β : K) ^ (k - j) * (β : K) ^ j = (β : K) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), hj_eq]
        exact mul_right_cancel₀ (pow_ne_zero j β.ne_zero) (hmul.trans (one_mul _).symm)
      · refine ⟨j - k, by omega, Units.ext ?_⟩
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        have hmul : (β : K) ^ (j - k) * (β : K) ^ k = (β : K) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), ← hj_eq]
        exact mul_right_cancel₀ (pow_ne_zero k β.ne_zero) (hmul.trans (one_mul _).symm)

end PlaneHelpers

/-! ### 2. Classification of locally finite automorphisms of `K[X_0, X_1]` -/

section PlaneLFAClassification

open MvPolynomial MvPolynomial.PlaneAutomorphism

private lemma conj_jonquieres_beta_eq_one {K : Type*} [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (α : Kˣ) (c : K) (P : K[X])
    (hψ0 : ψ (X 0) = C (α : K) * X 0 + Polynomial.aeval (X 1) P)
    (hψ1 : ψ (X 1) = X 1 + C c) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      let ψ' := φ * ψ * φ⁻¹
      (∃ f : K[X], ψ' (X 0) = X 0 ∧ ψ' (X 1) = X 1 + Polynomial.aeval (X 0) f) ∨
      (∃ μ : Kˣ, ψ' (X 0) = X 0 + 1 ∧ ψ' (X 1) = C (μ : K) * X 1) ∨
      (∃ μ₁ μ₂ : Kˣ, ψ' (X 0) = C (μ₁ : K) * X 0 ∧ ψ' (X 1) = C (μ₂ : K) * X 1) := by
  let sw := swapAut (R := K) (0 : Fin 2) 1
  by_cases hc : c = 0
  · have hψ1' : ψ (X 1) = X 1 := by rw [hψ1, hc, C_0, add_zero]
    by_cases hα : (α : K) = 1
    · refine ⟨sw, Or.inl ⟨P, ?_, ?_⟩⟩
      · change sw (ψ (sw.symm (X 0))) = X 0
        rw [swapAut_symm, swapAut_X_left, hψ1', swapAut_X_right]
      · change sw (ψ (sw.symm (X 1))) = X 1 + Polynomial.aeval (X 0) P
        rw [swapAut_symm, swapAut_X_right, hψ0, hα, C_1, one_mul, map_add, swapAut_X_left,
          algEquiv_aeval, swapAut_X_right]
    · let Q : K[X] := Polynomial.C (1 - (α : K))⁻¹ * P
      let τ := mkUpperEl Q
      refine ⟨τ, Or.inr (Or.inr ⟨α, 1, ?_, ?_⟩)⟩
      · change τ (ψ (τ.symm (X 0))) = C (α : K) * X 0
        rw [mkUpperEl_symm_X_zero, map_sub, hψ0, algEquiv_aeval, hψ1',
          map_sub, map_add, map_mul, algEquiv_C, mkUpperEl_X_zero,
          algEquiv_aeval, algEquiv_aeval, mkUpperEl_X_one]
        have hQ : (C (α : K) * Polynomial.aeval (X (1 : Fin 2)) Q +
            Polynomial.aeval (X (1 : Fin 2)) P -
            Polynomial.aeval (X (1 : Fin 2)) Q : MvPolynomial (Fin 2) K) = 0 := by
          simp only [Q, map_mul, Polynomial.aeval_C, algebraMap_eq]
          have hinv : (C (1 - (α : K))⁻¹ * (C (α : K) - 1) : MvPolynomial (Fin 2) K) = -1 := by
            have h1α : 1 - (α : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
            have hK : (1 - (α : K))⁻¹ * ((α : K) - 1) = -1 := by
              rw [show (α : K) - 1 = -(1 - (α : K)) by ring, mul_neg, inv_mul_cancel₀ h1α]
            rw [← C_1, ← map_sub C, ← C_mul, hK, map_neg C, C_1]
          calc (C (α : K) : MvPolynomial (Fin 2) K) *
                (C (1 - (α : K))⁻¹ * Polynomial.aeval (X (1 : Fin 2)) P) +
                Polynomial.aeval (X (1 : Fin 2)) P -
                C (1 - (α : K))⁻¹ * Polynomial.aeval (X (1 : Fin 2)) P
              = (C (1 - (α : K))⁻¹ * (C (α : K) - 1) + 1) *
                  Polynomial.aeval (X (1 : Fin 2)) P := by ring
            _ = 0 := by rw [hinv, neg_add_cancel, zero_mul]
        rw [← add_zero (C (α : K) * X 0), ← hQ]
        ring
      · change τ (ψ (τ.symm (X 1))) = C ((1 : Kˣ) : K) * X 1
        rw [mkUpperEl_symm_X_one, hψ1', mkUpperEl_X_one, Units.val_one, C_1, one_mul]
  · let uc := Units.mk0 c hc
    let s := rescaleEquiv ![1, uc]
    let ψ₁ := s * ψ * s⁻¹
    let P₁ : K[X] := P.comp (Polynomial.C c * Polynomial.X)
    have hs1 : s (X 1) = C c * X 1 := by simp [s, uc]
    have hψ₁0 : ψ₁ (X 0) = C (α : K) * X 0 + Polynomial.aeval (X 1) P₁ := by
      change s (ψ (s.symm (X 0))) = _
      have hs0s : s.symm (X 0) = X 0 := by simp [s]
      have hs0 : s (X 0) = X 0 := by simp [s]
      rw [hs0s, hψ0, map_add, map_mul, algEquiv_C, hs0, algEquiv_aeval, hs1]
      congr 1
      simp only [P₁, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_eq]
    have hψ₁1 : ψ₁ (X 1) = X 1 + 1 := by
      change s (ψ (s.symm (X 1))) = _
      have hs1s : s.symm (X 1) = C c⁻¹ * X 1 := by simp [s, uc]
      rw [hs1s, map_mul, algEquiv_C, hψ1, mul_add, map_add, map_mul, algEquiv_C, hs1,
        ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul, map_one]
    obtain ⟨Q, hQ⟩ := exists_poly_comp_X_add_one_sub_C_mul (α : K) P₁
    let τ := mkUpperEl Q
    refine ⟨sw * (τ * s), Or.inr (Or.inl ⟨α, ?_, ?_⟩)⟩
    · change sw (τ (ψ₁ (τ.symm (sw.symm (X 0))))) = X 0 + 1
      rw [swapAut_symm, swapAut_X_left, mkUpperEl_symm_X_one, hψ₁1, map_add, map_one,
        mkUpperEl_X_one, map_add, map_one, swapAut_X_right]
    · change sw (τ (ψ₁ (τ.symm (sw.symm (X 1))))) = C (α : K) * X 1
      rw [swapAut_symm, swapAut_X_right, mkUpperEl_symm_X_zero, map_sub, hψ₁0,
        algEquiv_aeval, hψ₁1, map_sub, map_add, map_mul, algEquiv_C, mkUpperEl_X_zero,
        algEquiv_aeval, algEquiv_aeval, map_add, map_one, mkUpperEl_X_one]
      have hv := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) hQ
      simp only [map_sub, map_mul, Polynomial.aeval_C, algebraMap_eq,
        Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_one] at hv
      have hre : (C (α : K) : MvPolynomial (Fin 2) K) * (X 0 + Polynomial.aeval (X 1) Q) +
          Polynomial.aeval (X 1) P₁ - Polynomial.aeval (X 1 + 1) Q = C (α : K) * X 0 := by
        rw [← hv]; ring
      calc sw (C (α : K) * (X 0 + Polynomial.aeval (X 1) Q) + Polynomial.aeval (X 1) P₁ -
            Polynomial.aeval (X 1 + 1) Q)
          = sw (C (α : K) * X 0) := congrArg sw hre
        _ = C (α : K) * X 1 := by rw [map_mul, algEquiv_C, swapAut_X_left]

/-- **Classification of Locally Finite Plane Automorphisms**: over an algebraically closed field `K`
of characteristic zero, every locally finite `K`-algebra automorphism of `K[X_0, X_1]` is
conjugate to a triangular translation `(X_0, X_1 + f(X_0))`, a shift-scaling `(X_0 + 1, μ X_1)`,
a non-root-of-unity resonant shear `(β X_0, β^m X_1 + β^m X_0^m)` (`m ≥ 2`), a root-of-unity
resonant shear `(ζ X_0, ζ^m X_1 + X_0^m g(X_0^d))`, or a linear normal form `(μ₁ X_0, μ₂ X_1)` or
`(μ(X_0 + X_1), μ X_1)`. -/
theorem isLocallyFinite_plane_classification {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (hψ : ψ.IsLocallyFinite) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      let ψ' := φ * ψ * φ⁻¹
      (∃ f : K[X], ψ' (X 0) = X 0 ∧ ψ' (X 1) = X 1 + Polynomial.aeval (X 0) f) ∨
      (∃ μ : Kˣ, ψ' (X 0) = X 0 + 1 ∧ ψ' (X 1) = C (μ : K) * X 1) ∨
      ((∃ (β : Kˣ) (m : ℕ), (∀ d : ℕ, 1 ≤ d → β ^ d ≠ 1) ∧ 2 ≤ m ∧
          ψ' (X 0) = C (β : K) * X 0 ∧
          ψ' (X 1) = C ((β : K) ^ m) * X 1 + C ((β : K) ^ m) * X 0 ^ m) ∨
       (∃ (ζ : Kˣ) (d m : ℕ) (g : K[X]), IsPrimitiveRoot (ζ : K) d ∧ 1 ≤ d ∧
          ψ' (X 0) = C (ζ : K) * X 0 ∧
          ψ' (X 1) = C ((ζ : K) ^ m) * X 1 + X 0 ^ m * Polynomial.aeval (X 0 ^ d) g)) ∨
      ((∃ μ₁ μ₂ : Kˣ, ψ' (X 0) = C (μ₁ : K) * X 0 ∧ ψ' (X 1) = C (μ₂ : K) * X 1) ∨
       (∃ μ : Kˣ, ψ' (X 0) = C (μ : K) * (X 0 + X 1) ∧ ψ' (X 1) = C (μ : K) * X 1)) := by
  obtain ⟨σ₀, hJ⟩ := exists_conj_mem_jonquieres_of_isLocallyFinite hψ
  let ψ₀ := σ₀ * ψ * σ₀⁻¹
  rcases hJ with ⟨α, β, c, P, hψ₀0, hψ₀1⟩
  by_cases hβ1 : (β : K) = 1
  · have hψ₀1' : ψ₀ (X 1) = X 1 + C c := by rw [hψ₀1, hβ1, C_1, one_mul]
    obtain ⟨φ₁, hφ₁⟩ := conj_jonquieres_beta_eq_one ψ₀ α c P hψ₀0 hψ₀1'
    refine ⟨φ₁ * σ₀, ?_⟩
    have hmul : (φ₁ * σ₀) * ψ * (φ₁ * σ₀)⁻¹ = φ₁ * ψ₀ * φ₁⁻¹ := by simp only [ψ₀]; group
    rcases hφ₁ with h1 | h2 | h4
    · left; simpa only [hmul] using h1
    · right; left; simpa only [hmul] using h2
    · right; right; right; left; simpa only [hmul] using h4
  · let t := c / (1 - (β : K))
    let sh := mkAffineAut (1 : K) 0 0 0 1 t (by simp)
    let ψ₁ := sh * ψ₀ * sh⁻¹
    have hsh0 : sh (X 0) = X 0 := by simp [sh]
    have hsh1 : sh (X 1) = X 1 + C t := by simp [sh]
    have hsh0s : sh.symm (X 0) = X 0 := by rw [mkAffineAut_symm_X_zero]; simp
    have hsh1s : sh.symm (X 1) = X 1 - C t := by rw [mkAffineAut_symm_X_one]; simp
    have hψ₁1 : ψ₁ (X 1) = C (β : K) * X 1 := by
      change sh (ψ₀ (sh.symm (X 1))) = _
      rw [hsh1s, map_sub, hψ₀1, algEquiv_C, map_sub, map_add, map_mul, algEquiv_C, algEquiv_C,
        algEquiv_C, hsh1]
      have hconst : (β : K) * t + c - t = 0 := by
        have h1β : 1 - (β : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
        dsimp only [t]; field_simp; ring
      have hc0 : (C ((β : K) * t + c - t) : MvPolynomial (Fin 2) K) = 0 := by rw [hconst, C_0]
      calc (C (β : K) : MvPolynomial (Fin 2) K) * (X 1 + C t) + C c - C t =
          C (β : K) * X 1 + (C ((β : K) * t + c - t) : MvPolynomial (Fin 2) K) := by
            simp only [map_add, map_sub, map_mul]; ring
        _ = C (β : K) * X 1 := by rw [hc0, add_zero]
    have hψ₁0_ex : ∃ P₁ : K[X], ψ₁ (X 0) = C (α : K) * X 0 + Polynomial.aeval (X 1) P₁ := by
      refine ⟨P.comp (Polynomial.X + Polynomial.C t), ?_⟩
      change sh (ψ₀ (sh.symm (X 0))) = _
      rw [hsh0s, hψ₀0, map_add, map_mul, algEquiv_C, hsh0, algEquiv_aeval, hsh1]
      simp [Polynomial.aeval_comp, algebraMap_eq]
    obtain ⟨P₁, hψ₁0⟩ := hψ₁0_ex
    obtain ⟨Q, P', hres, hQ_eq⟩ := exists_poly_cancel_nonresonant α β P₁
    let τ := mkUpperEl Q
    let ψ₂ := τ * ψ₁ * τ⁻¹
    have hψ₂1 : ψ₂ (X 1) = C (β : K) * X 1 := by
      change τ (ψ₁ (τ.symm (X 1))) = _
      rw [mkUpperEl_symm_X_one, hψ₁1, map_mul, algEquiv_C, mkUpperEl_X_one]
    have hψ₂0 : ψ₂ (X 0) = C (α : K) * X 0 + Polynomial.aeval (X 1) P' := by
      change τ (ψ₁ (τ.symm (X 0))) = _
      rw [mkUpperEl_symm_X_zero, map_sub, hψ₁0, algEquiv_aeval, hψ₁1, map_sub, map_add,
        map_mul, algEquiv_C, mkUpperEl_X_zero, algEquiv_aeval, algEquiv_aeval, map_mul,
        algEquiv_C, mkUpperEl_X_one]
      have hP'ev : Polynomial.aeval (X (1 : Fin 2)) P' =
          C (α : K) * Polynomial.aeval (X 1) Q -
            Polynomial.aeval (C (β : K) * X 1) Q + Polynomial.aeval (X 1) P₁ := by
        rw [← hQ_eq]
        simp [Polynomial.aeval_comp, algebraMap_eq]
      rw [hP'ev]
      ring
    let sw := swapAut (R := K) (0 : Fin 2) 1
    by_cases hfin : IsOfFinOrder β
    · rcases jonquieres_classify_finOrder α β P' hres hfin with rfl |
          ⟨d, m, g, hprim, hd1, hα_eq, rfl⟩
      · refine ⟨τ * (sh * σ₀), Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, ?_, ?_⟩)))⟩
        · have heq : (τ * (sh * σ₀)) * ψ * (τ * (sh * σ₀))⁻¹ = ψ₂ := by
            simp only [ψ₂, ψ₁, ψ₀]; group
          rw [heq, hψ₂0, map_zero, add_zero]
        · have heq : (τ * (sh * σ₀)) * ψ * (τ * (sh * σ₀))⁻¹ = ψ₂ := by
            simp only [ψ₂, ψ₁, ψ₀]; group
          rw [heq, hψ₂1]
      · refine ⟨sw * (τ * (sh * σ₀)), Or.inr (Or.inr (Or.inl (Or.inr
            ⟨β, d, m, g, hprim, hd1, ?_, ?_⟩)))⟩
        · change sw (ψ₂ (sw.symm (X 0))) = C (β : K) * X 0
          rw [swapAut_symm, swapAut_X_left, hψ₂1, map_mul, algEquiv_C, swapAut_X_right]
        · change sw (ψ₂ (sw.symm (X 1))) = _
          rw [swapAut_symm, swapAut_X_right, hψ₂0, hα_eq, map_add, map_mul, algEquiv_C,
            swapAut_X_left, algEquiv_aeval, swapAut_X_right]
          simp [Polynomial.aeval_comp, map_mul, map_pow]
    · rcases jonquieres_classify_nonFinOrder α β P' hres hfin with rfl | ⟨k, ck, hck, hα_eq, rfl⟩
      · refine ⟨τ * (sh * σ₀), Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, ?_, ?_⟩)))⟩
        · have heq : (τ * (sh * σ₀)) * ψ * (τ * (sh * σ₀))⁻¹ = ψ₂ := by
            simp only [ψ₂, ψ₁, ψ₀]; group
          rw [heq, hψ₂0, map_zero, add_zero]
        · have heq : (τ * (sh * σ₀)) * ψ * (τ * (sh * σ₀))⁻¹ = ψ₂ := by
            simp only [ψ₂, ψ₁, ψ₀]; group
          rw [heq, hψ₂1]
      · rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
        · have hk_eq : k = 0 := by omega
          subst hk_eq
          have hα1 : (α : K) = 1 := by simpa using hα_eq
          let uck := Units.mk0 ck hck
          let s := rescaleEquiv ![uck, 1]
          have hs0s : s.symm (X 0) = C ck⁻¹ * X 0 := by simp [s, uck]
          have hs0 : s (X 0) = C ck * X 0 := by simp [s, uck]
          have hs1s : s.symm (X 1) = X 1 := by simp [s]
          have hs1 : s (X 1) = X 1 := by simp [s]
          refine ⟨s * (τ * (sh * σ₀)), Or.inr (Or.inl ⟨β, ?_, ?_⟩)⟩
          · change s (ψ₂ (s.symm (X 0))) = X 0 + 1
            rw [hs0s, map_mul, algEquiv_C, hψ₂0, hα1, C_1, one_mul, Polynomial.aeval_mul,
              Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one, algebraMap_eq,
              map_mul, algEquiv_C, map_add, hs0, algEquiv_C, mul_add, ← mul_assoc, ← C_mul,
              inv_mul_cancel₀ hck, C_1, one_mul]
          · change s (ψ₂ (s.symm (X 1))) = C (β : K) * X 1
            rw [hs1s, hψ₂1, map_mul, algEquiv_C, hs1]
        · have hαβ : (α : K) = (β : K) := by simpa using hα_eq
          let uc := Units.mk0 ((β : K)⁻¹ * ck) (mul_ne_zero (inv_ne_zero β.ne_zero) hck)
          let s := rescaleEquiv ![uc, 1]
          have hs0s : s.symm (X 0) = C ((uc⁻¹ : Kˣ) : K) * X 0 := by simp [s]
          have hs0 : s (X 0) = C (uc : K) * X 0 := by simp [s]
          have hs1s : s.symm (X 1) = X 1 := by simp [s]
          have hs1 : s (X 1) = X 1 := by simp [s]
          refine ⟨s * (τ * (sh * σ₀)), Or.inr (Or.inr (Or.inr (Or.inr ⟨β, ?_, ?_⟩)))⟩
          · change s (ψ₂ (s.symm (X 0))) = C (β : K) * (X 0 + X 1)
            rw [hs0s, map_mul, algEquiv_C, hψ₂0, hαβ, Polynomial.aeval_mul, Polynomial.aeval_C,
              Polynomial.aeval_X_pow, pow_one, algebraMap_eq, map_mul, algEquiv_C, map_add,
              map_mul, algEquiv_C, hs0, map_mul, algEquiv_C, hs1, mul_add]
            have huc_val : ((uc⁻¹ : Kˣ) : K) * ck = (β : K) := by
              rw [Units.val_inv_eq_inv_val, Units.val_mk0]
              field_simp [hck, β.ne_zero]
            have huc_conj : ((uc⁻¹ : Kˣ) : K) * (β : K) * (uc : K) = (β : K) := by
              rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, huc_conj, ← mul_assoc, ← C_mul,
              huc_val, mul_add]
          · change s (ψ₂ (s.symm (X 1))) = C (β : K) * X 1
            rw [hs1s, hψ₂1, map_mul, algEquiv_C, hs1]
        · have hk2' : 2 ≤ k := hk2
          let uck := Units.mk0 (ck * ((β : K) ^ k)⁻¹)
            (mul_ne_zero hck (inv_ne_zero (pow_ne_zero k β.ne_zero)))
          let s := rescaleEquiv ![1, uck]
          have hs0s : s.symm (X 0) = X 0 := by simp [s]
          have hs0 : s (X 0) = X 0 := by simp [s]
          have hs1s : s.symm (X 1) = C ((uck⁻¹ : Kˣ) : K) * X 1 := by simp [s]
          have hs1 : s (X 1) = C (uck : K) * X 1 := by simp [s]
          refine ⟨s * (sw * (τ * (sh * σ₀))),
            Or.inr (Or.inr (Or.inl (Or.inl ⟨β, k, ?_, hk2', ?_, ?_⟩)))⟩
          · intro d hd hpow
            apply hfin
            rw [isOfFinOrder_iff_pow_eq_one]
            exact ⟨d, by omega, hpow⟩
          · change s (sw (ψ₂ (sw.symm (s.symm (X 0))))) = C (β : K) * X 0
            rw [hs0s, swapAut_symm, swapAut_X_left, hψ₂1, map_mul, algEquiv_C, swapAut_X_right,
              map_mul, algEquiv_C, hs0]
          · change s (sw (ψ₂ (sw.symm (s.symm (X 1))))) =
              C ((β : K) ^ k) * X 1 + C ((β : K) ^ k) * X 0 ^ k
            rw [hs1s, map_mul, algEquiv_C, swapAut_symm, swapAut_X_right, map_mul, algEquiv_C,
              hψ₂0, hα_eq, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
              algebraMap_eq, map_mul sw, algEquiv_C, map_add sw, map_mul sw, algEquiv_C,
              swapAut_X_left, map_mul sw, algEquiv_C, map_pow sw, swapAut_X_right, map_mul s,
              algEquiv_C, map_add s, map_mul s, algEquiv_C, hs1, map_mul s, algEquiv_C,
              map_pow s, hs0, mul_add]
            have hck_eq : ((uck⁻¹ : Kˣ) : K) * ck = (β : K) ^ k := by
              rw [Units.val_inv_eq_inv_val, Units.val_mk0]
              field_simp [hck, pow_ne_zero k β.ne_zero]
            have huck_inv : ((uck⁻¹ : Kˣ) : K) * (β : K) ^ k * (uck : K) = (β : K) ^ k := by
              rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, huck_inv, ← mul_assoc, ← C_mul,
              hck_eq]

end PlaneLFAClassification

/-! ### 3. Furter–Maubach linearization of semisimple plane automorphisms -/

section SemisimpleLinearization

open MvPolynomial

private lemma eq_zero_of_semisimple_step {K : Type*} [Field K]
    {σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (hσ : σ.IsSemisimple) (μ : K) {u v : MvPolynomial (Fin 2) K}
    (hu : σ u = μ • u) (hv : σ v = μ • v + u) : u = 0 := by
  let V : Submodule K (MvPolynomial (Fin 2) K) :=
    Submodule.span K ({u, v} : Set (MvPolynomial (Fin 2) K))
  have : Module.Finite K V := Module.Finite.span_of_finite K (Set.toFinite _)
  have hV : ∀ x ∈ V, σ x ∈ V := fun x hx ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      rw [map_add]; exact Submodule.add_mem _ h1 h2) (fun r _ _ h1 ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ r h1) hx
    rintro y (hy_eq | hy_eq)
    · rw [hy_eq, hu]
      exact Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_insert u {v}))
    · rw [hy_eq, hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ μ
          (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
        (Submodule.subset_span (Set.mem_insert u {v}))
  have hss : Module.End.IsSemisimple (σ.toLinearMap.restrict hV) := hσ.restrict_isSemisimple V hV
  let T : Module.End K V := σ.toLinearMap.restrict hV - algebraMap K (Module.End K V) μ
  have hT_ss : T.IsSemisimple := (Module.End.isSemisimple_sub_algebraMap_iff).mpr hss
  have huV : u ∈ V := Submodule.subset_span (Set.mem_insert u {v})
  have hvV : v ∈ V := Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hTu : T ⟨u, huV⟩ = 0 := by
    apply Subtype.ext
    change σ u - μ • u = 0
    rw [hu, sub_self]
  have hTv : T ⟨v, hvV⟩ = ⟨u, huV⟩ := by
    apply Subtype.ext
    change σ v - μ • v = u
    rw [hv, add_sub_cancel_left]
  have hT_nil : IsNilpotent T := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    change (T ^ 2) ⟨x, hx⟩ = 0
    have hmem : ∀ y ∈ V, ∀ hy : y ∈ V, (T ^ 2) ⟨y, hy⟩ = 0 := fun y hy ↦ by
      refine Submodule.span_induction ?_ (fun hy0 ↦ by
        have : (⟨0, hy0⟩ : V) = 0 := Subtype.ext rfl
        rw [this, map_zero])
        (fun a b ha hb iha ihb hab ↦ by
          have : (⟨a + b, hab⟩ : V) = ⟨a, ha⟩ + ⟨b, hb⟩ := Subtype.ext rfl
          rw [this, map_add, iha ha, ihb hb, add_zero])
        (fun r a ha iha hra ↦ by
          have : (⟨r • a, hra⟩ : V) = r • ⟨a, ha⟩ := Subtype.ext rfl
          rw [this, LinearMap.map_smul, iha ha, smul_zero]) hy
      rintro z (hz_eq | hz_eq) h0
      · have hpair : (⟨z, h0⟩ : V) = ⟨u, huV⟩ := Subtype.ext hz_eq
        rw [hpair, sq, mul_apply_eq_comp, hTu, map_zero]
      · have hpair : (⟨z, h0⟩ : V) = ⟨v, hvV⟩ := Subtype.ext hz_eq
        rw [hpair, sq, mul_apply_eq_comp, hTv, hTu]
    exact hmem x hx hx
  have hT0 : T = 0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hT_nil hT_ss
  have hz := LinearMap.congr_fun hT0 ⟨v, hvV⟩
  rw [hTv, LinearMap.zero_apply] at hz
  exact congrArg Subtype.val hz

/-- **Furter–Maubach Semisimple Linearization**: over an algebraically closed field `K` of
characteristic zero, every semisimple `K`-algebra automorphism `σ` of `K[X_0, X_1]` is conjugate
to a diagonal linear automorphism `(μ₁ X_0, μ₂ X_1)`. -/
theorem IsSemisimple.exists_conj_eq_diag {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K} (hσ : σ.IsSemisimple) :
    ∃ (φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (μ₁ μ₂ : Kˣ),
      φ * σ * φ⁻¹ = MvPolynomial.rescaleEquiv ![μ₁, μ₂] := by
  obtain ⟨φ, hφ⟩ := isLocallyFinite_plane_classification σ hσ.isLocallyFinite
  let σ' := φ * σ * φ⁻¹
  have hσ' : σ'.IsSemisimple := (isSemisimple_conj_iff σ φ).mpr hσ
  rcases hφ with ⟨f, h0, h1⟩ | ⟨μ, h0, h1⟩ |
      (⟨β, m, _, _, h0, h1⟩ | ⟨ζ, d, m, g, hprim, _, h0, h1⟩) |
      (⟨μ₁, μ₂, h0, h1⟩ | ⟨μ, h0, h1⟩)
  · have h0' : σ' (X 0) = X 0 := h0
    have h1' : σ' (X 1) = X 1 + Polynomial.aeval (X 0) f := h1
    have hf0 : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) f = 0 := by
      refine eq_zero_of_semisimple_step hσ' 1 (v := X 1) ?_ ?_
      · rw [algEquiv_aeval, h0', one_smul]
      · simpa [one_smul] using h1'
    refine ⟨φ, 1, 1, ?_⟩
    apply AlgEquiv.ext
    intro p
    change σ'.toAlgHom p = (rescaleEquiv ![(1 : Kˣ), 1]).toAlgHom p
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) p
    fin_cases i
    · change σ' (X 0) = rescaleEquiv ![(1 : Kˣ), 1] (X 0)
      simp [h0']
    · change σ' (X 1) = rescaleEquiv ![(1 : Kˣ), 1] (X 1)
      simp [h1', hf0]
  · exfalso
    have h0' : σ' (X 0) = X 0 + 1 := h0
    have h10 : (1 : MvPolynomial (Fin 2) K) = 0 :=
      eq_zero_of_semisimple_step hσ' 1 (v := X 0) (by simp) (by simpa [one_smul] using h0')
    exact one_ne_zero h10
  · exfalso
    have h0' : σ' (X 0) = C (β : K) * X 0 := h0
    have h1' : σ' (X 1) = C ((β : K) ^ m) * X 1 + C ((β : K) ^ m) * X 0 ^ m := h1
    have hu : C ((β : K) ^ m) * X (0 : Fin 2) ^ m = 0 := by
      refine eq_zero_of_semisimple_step hσ' ((β : K) ^ m) (v := X 1) ?_ ?_
      · simp only [map_mul, algEquiv_C, map_pow, h0', mul_pow, smul_eq_C_mul]
      · rw [h1', smul_eq_C_mul]
    have hbm : C ((β : K) ^ m) * (X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K) ≠ 0 := by
      rw [← smul_eq_C_mul]
      exact smul_ne_zero (pow_ne_zero m β.ne_zero) (pow_ne_zero m (X_ne_zero 0))
    exact hbm hu
  · have h0' : σ' (X 0) = C (ζ : K) * X 0 := h0
    have h1' : σ' (X 1) = C ((ζ : K) ^ m) * X 1 +
        X (0 : Fin 2) ^ m * Polynomial.aeval (X 0 ^ d) g := h1
    have hg0 : X (0 : Fin 2) ^ m *
        Polynomial.aeval (X (0 : Fin 2) ^ d : MvPolynomial (Fin 2) K) g = 0 := by
      refine eq_zero_of_semisimple_step hσ' ((ζ : K) ^ m) (v := X 1) ?_ ?_
      · simp only [map_mul, map_pow, algEquiv_aeval, h0', mul_pow, smul_eq_C_mul]
        rw [← C_pow (ζ : K) d, hprim.pow_eq_one, C_1, one_mul]
        ring
      · rw [h1', smul_eq_C_mul]
    refine ⟨φ, ζ, ζ ^ m, ?_⟩
    apply AlgEquiv.ext
    intro p
    change σ'.toAlgHom p = (rescaleEquiv ![ζ, ζ ^ m]).toAlgHom p
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) p
    fin_cases i
    · change σ' (X 0) = rescaleEquiv ![ζ, ζ ^ m] (X 0)
      simp [h0']
    · change σ' (X 1) = rescaleEquiv ![ζ, ζ ^ m] (X 1)
      simp [h1', hg0]
  · refine ⟨φ, μ₁, μ₂, ?_⟩
    apply AlgEquiv.ext
    intro p
    change σ'.toAlgHom p = (rescaleEquiv ![μ₁, μ₂]).toAlgHom p
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) p
    fin_cases i
    · change σ' (X 0) = rescaleEquiv ![μ₁, μ₂] (X 0)
      simp [σ', h0]
    · change σ' (X 1) = rescaleEquiv ![μ₁, μ₂] (X 1)
      simp [σ', h1]
  · exfalso
    have h0' : σ' (X 0) = C (μ : K) * (X 0 + X 1) := h0
    have h1' : σ' (X 1) = C (μ : K) * X 1 := h1
    have hX1 : C (μ : K) * X (1 : Fin 2) = 0 := by
      refine eq_zero_of_semisimple_step hσ' (μ : K) (v := X 0) ?_ ?_
      · rw [map_mul, algEquiv_C, h1', smul_eq_C_mul]
      · rw [h0', mul_add, smul_eq_C_mul]
    have hne : C (μ : K) * (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := by
      rw [← smul_eq_C_mul]
      exact smul_ne_zero μ.ne_zero (X_ne_zero 1)
    exact hne hX1

end SemisimpleLinearization

end AlgEquiv
