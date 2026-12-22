module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.MvPolynomial.FischerInner.Discriminant
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Wick Normal-Ordering Identity, Bombieri's Inequality, and Beauzamy's Product Bound

This module develops the Wick normal-ordering identity for the Fischer–Bombieri (apolar) inner
product and norm on `MvPolynomial`, Bombieri's supermultiplicative and submultiplicative product
inequalities for homogeneous polynomials, and Beauzamy's weighted coefficient bound:
1. **Wick normal-ordering identities**: coordinate commutation `MvPolynomial.diffOp_X_mul`, the
   polarized Wick identity `MvPolynomial.fischerInner_mul_polarized`, and the Wick norm-squared
   expansion `MvPolynomial.fischerNorm_mul_sq_eq_sum_hasseDeriv`.
2. **Bombieri's inequalities and Bombieri norm**: Bombieri's lower bound
   `MvPolynomial.mul_fischerNorm_le_fischerNorm_mul` for homogeneous `P` and arbitrary `Q`,
   Bombieri's upper bound `MvPolynomial.fischerNorm_mul_le_sqrt_choose_mul` for homogeneous forms
   of degrees `k` and `l`, the normalized Bombieri norm `MvPolynomial.bombieriNorm` with its
   two-sided inequalities, and the inhomogeneous counterexample
   `MvPolynomial.exists_fischerNorm_mul_lt_mul_fischerNorm`.
3. **Beauzamy's product bound**: `MvPolynomial.fischerNorm_mul_le_beauzamy_of_isHomogeneous` and
   `MvPolynomial.fischerNorm_mul_le_beauzamy` bounding `‖P * f‖_F` in terms of `‖f‖_F`,
   `(1 + deg f) ^ (k / 2)`, and `∑ α, ‖c_α(P)‖ * √(α!)`.

## Main declarations

- `MvPolynomial.diffOp_X_mul`, `MvPolynomial.fischerInner_mul_polarized`,
  `MvPolynomial.fischerNorm_mul_sq_eq_sum_hasseDeriv`
- `MvPolynomial.mul_fischerNorm_le_fischerNorm_mul`,
  `MvPolynomial.fischerNorm_mul_le_sqrt_choose_mul`,
  `MvPolynomial.bombieriNorm`, `MvPolynomial.bombieriNorm_def`,
  `MvPolynomial.mul_bombieriNorm_le_bombieriNorm_mul`,
  `MvPolynomial.bombieriNorm_mul_le_mul_bombieriNorm`,
  `MvPolynomial.exists_fischerNorm_mul_lt_mul_fischerNorm`
- `MvPolynomial.fischerNorm_monomial`, `MvPolynomial.fischerNorm_sum_le`,
  `MvPolynomial.fischerNorm_mul_le_beauzamy_of_isHomogeneous`,
  `MvPolynomial.fischerNorm_mul_le_beauzamy`

## References

* J. M. Aldaz, H. Render, *Fischer decompositions for entire functions of sufficiently low
  order*, arXiv:2403.10419 (2024) (source licensed under CC BY 4.0).
-/

namespace MvPolynomial

/-! ### 1. Wick Normal-Ordering Identity -/

section WickSemiring
variable {σ R : Type*} [CommSemiring R]

/-- Commutation of `diffOp H` with multiplication by `X i`:
`H(∂)(X_i * Q) = X_i * (H(∂) Q) + (∂^{(e_i)} H)(∂) Q`. -/
public theorem diffOp_X_mul (H Q : MvPolynomial σ R) (i : σ) :
    diffOp H (X i * Q) =
      X i * diffOp H Q + diffOp (hasseDeriv (Finsupp.single i 1) H) Q := by
  classical
  induction H using MvPolynomial.induction_on generalizing Q with
  | C r =>
    have hne : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := by simp
    simp only [diffOp_C, hasseDeriv_C hne, map_zero, LinearMap.zero_apply, add_zero]
    change r • (X i * Q) = X i * (r • Q)
    rw [mul_smul_comm]
  | add H₁ H₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    ring
  | mul_X H j ih =>
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe, pderiv_mul, pderiv_X]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, one_mul, map_add, ih]
      have hd : hasseDeriv (Finsupp.single j 1) (H * X j) =
          H + hasseDeriv (Finsupp.single j 1) H * X j := by
        rw [hasseDeriv_mul_X]
        simp [Finsupp.single_eq_same]
      rw [hd, map_add, LinearMap.add_apply, diffOp_mul, mul_apply_eq_comp, diffOp_X,
        Derivation.coeFn_coe]
      exact add_left_comm _ _ _
    · simp only [Pi.single_eq_of_ne (Ne.symm hji), zero_mul, zero_add, ih]
      have hd : hasseDeriv (Finsupp.single i 1) (H * X j) =
          hasseDeriv (Finsupp.single i 1) H * X j := by
        rw [hasseDeriv_mul_X]
        simp [Finsupp.single_eq_of_ne hji]
      rw [hd, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
      rfl

end WickSemiring

section WickRCLike
variable {σ 𝕜 : Type*} [RCLike 𝕜]

private lemma fischerInner_mul_right (p f g : MvPolynomial σ 𝕜) :
    fischerInner f (p * g) = fischerInner (diffOp (map (starRingEnd 𝕜) p) f) g := by
  rw [← fischerInner_conj_symm, fischerInner_mul_left, fischerInner_conj_symm]

private lemma hasseDeriv_eq_zero_of_forall_not_le {P : MvPolynomial σ 𝕜} {γ : σ →₀ ℕ}
    (hγ : ∀ α ∈ P.support, ¬ γ ≤ α) : hasseDeriv γ P = 0 := by
  ext m
  rw [hasseDeriv_coeff, AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hm : P.coeff (m + γ) = 0
  · rw [hm, mul_zero]
  · exact False.elim (hγ (m + γ) (mem_support_iff.mpr hm) le_add_self)

private noncomputable def wickTerm (γ : σ →₀ ℕ) (P₁ P₂ Q₁ Q₂ : MvPolynomial σ 𝕜) : 𝕜 :=
  (multiFactorial γ : 𝕜) *
    fischerInner (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₂)) Q₁)
      (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁)) Q₂)

private lemma wickTerm_eq_zero_of_forall_not_le {γ : σ →₀ ℕ} {P₁ P₂ Q₁ Q₂ : MvPolynomial σ 𝕜}
    (hγ : ∀ α ∈ P₁.support, ¬ γ ≤ α) : wickTerm γ P₁ P₂ Q₁ Q₂ = 0 := by
  simp [wickTerm, hasseDeriv_eq_zero_of_forall_not_le hγ]

private lemma sum_wickTerm_eq_of_subset {s₁ s₂ : Finset (σ →₀ ℕ)} (hsub : s₁ ⊆ s₂)
    {P₁ : MvPolynomial σ 𝕜} (hs₁ : ∀ α ∈ P₁.support, ∀ γ ≤ α, γ ∈ s₁)
    (P₂ Q₁ Q₂ : MvPolynomial σ 𝕜) :
    (∑ γ ∈ s₁, wickTerm γ P₁ P₂ Q₁ Q₂) = ∑ γ ∈ s₂, wickTerm γ P₁ P₂ Q₁ Q₂ :=
  Finset.sum_subset hsub fun γ _ hγ ↦
    wickTerm_eq_zero_of_forall_not_le fun α hα hγα ↦ hγ (hs₁ α hα γ hγα)

private noncomputable def supportDownset [DecidableEq σ] (P : MvPolynomial σ 𝕜) :
    Finset (σ →₀ ℕ) :=
  P.support.biUnion Finset.Iic

private lemma mem_supportDownset_of_le [DecidableEq σ] {P : MvPolynomial σ 𝕜} {α γ : σ →₀ ℕ}
    (hα : α ∈ P.support) (hγα : γ ≤ α) : γ ∈ supportDownset P :=
  Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_Iic.mpr hγα⟩

private lemma fischerInner_mul_polarized_aux [DecidableEq σ]
    (P₁ P₂ Q₁ Q₂ : MvPolynomial σ 𝕜) :
    fischerInner (P₁ * Q₁) (P₂ * Q₂) =
      ∑ γ ∈ supportDownset P₁, wickTerm γ P₁ P₂ Q₁ Q₂ := by
  induction P₁ using MvPolynomial.induction_on generalizing P₂ Q₁ Q₂ with
  | C r =>
    have hsub : supportDownset (C r : MvPolynomial σ 𝕜) ⊆ {0} := by
      intro γ hγ
      rcases Finset.mem_biUnion.mp hγ with ⟨α, hα, hγα⟩
      have hα0 : α = 0 := by
        by_contra hne
        exact mem_support_iff.mp hα (by simp [coeff_C, hne])
      subst hα0
      exact Finset.mem_singleton.mpr (nonpos_iff_eq_zero.mp (Finset.mem_Iic.mp hγα))
    rw [sum_wickTerm_eq_of_subset hsub (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα),
      Finset.sum_singleton]
    simp only [wickTerm, multiFactorial_zero, Nat.cast_one, one_mul, hasseDeriv_zero,
      LinearMap.id_coe, id_eq, map_C, diffOp_C]
    change fischerInner (C r * Q₁) (P₂ * Q₂) =
      fischerInner (diffOp (map (starRingEnd 𝕜) P₂) Q₁) (starRingEnd 𝕜 r • Q₂)
    rw [← smul_eq_C_mul, fischerInner_smul_left, fischerInner_smul_right,
      RCLike.star_def, fischerInner_mul_right]
  | add P₁' P₁'' ih' ih'' =>
    let S := supportDownset P₁' ∪ supportDownset P₁''
    have hsub_add : supportDownset (P₁' + P₁'') ⊆ S := by
      intro γ hγ
      rcases Finset.mem_biUnion.mp hγ with ⟨α, hα, hγα⟩
      rcases Finset.mem_union.mp (support_add hα) with hα' | hα''
      · exact Finset.mem_union_left _ (mem_supportDownset_of_le hα' (Finset.mem_Iic.mp hγα))
      · exact Finset.mem_union_right _ (mem_supportDownset_of_le hα'' (Finset.mem_Iic.mp hγα))
    rw [add_mul, fischerInner_add_left, ih', ih'',
      sum_wickTerm_eq_of_subset hsub_add (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα),
      sum_wickTerm_eq_of_subset Finset.subset_union_left
        (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα),
      sum_wickTerm_eq_of_subset Finset.subset_union_right
        (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [wickTerm, map_add, LinearMap.add_apply, fischerInner_add_right]
    ring
  | mul_X P₁' i ih' =>
    let S₁ := supportDownset P₁'
    let S₂ := S₁.image (· + Finsupp.single i 1)
    let S := S₁ ∪ S₂
    have hsub_mul : supportDownset (P₁' * X i) ⊆ S := by
      intro γ hγ
      rcases Finset.mem_biUnion.mp hγ with ⟨α, hα, hγα⟩
      have hγα' := Finset.mem_Iic.mp hγα
      have hα_supp : α ∈ (P₁'.support.image (· + Finsupp.single i 1)) := by
        rw [mem_support_iff, coeff_mul] at hα
        obtain ⟨x, hx_anti, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
        have hx1 : x.1 ∈ P₁'.support := mem_support_iff.mpr (left_ne_zero_of_mul hx_ne)
        have hx2_ne : (X i : MvPolynomial σ 𝕜).coeff x.2 ≠ 0 := right_ne_zero_of_mul hx_ne
        have hx2 : x.2 = Finsupp.single i 1 := by
          by_contra hne
          exact hx2_ne (by rw [coeff_X, ite_eq_right hne])
        refine Finset.mem_image.mpr ⟨x.1, hx1, ?_⟩
        rw [← hx2, Finset.mem_antidiagonal.mp hx_anti]
      rcases Finset.mem_image.mp hα_supp with ⟨β, hβ, rfl⟩
      by_cases hγi : γ i = 0
      · refine Finset.mem_union_left _ (mem_supportDownset_of_le hβ (Finsupp.le_def.mpr fun j ↦ ?_))
        have hj := Finsupp.le_def.mp hγα' j
        rcases eq_or_ne j i with rfl | hji
        · omega
        · simpa [Finsupp.single_eq_of_ne hji] using hj
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨γ - Finsupp.single i 1,
          mem_supportDownset_of_le hβ (Finsupp.le_def.mpr fun j ↦ ?_), ?_⟩)
        · have hj := Finsupp.le_def.mp hγα' j
          rcases eq_or_ne j i with rfl | hji
          · simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same] at hj ⊢
            omega
          · simpa [Finsupp.single_eq_of_ne hji] using hj
        · ext j
          rcases eq_or_ne j i with rfl | hji
          · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [Finsupp.single_eq_of_ne hji]
    have h1 := sum_wickTerm_eq_of_subset (P₁ := P₁' * X i) (P₂ := P₂) (Q₁ := Q₁) (Q₂ := Q₂)
      hsub_mul (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα)
    have h2 := sum_wickTerm_eq_of_subset (P₁ := P₁') (P₂ := P₂) (Q₁ := X i * Q₁) (Q₂ := Q₂)
      (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
      (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα)
    rw [h1, mul_assoc, ih', h2]
    have hcomp_single (γ : σ →₀ ℕ) :
        hasseDeriv (Finsupp.single i 1) (hasseDeriv γ P₂) =
          ((γ i + 1 : ℕ) : 𝕜) • hasseDeriv (γ + Finsupp.single i 1) P₂ := by
      have hc := LinearMap.congr_fun (hasseDeriv_comp (R := 𝕜) (Finsupp.single i 1) γ) P₂
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
      have hprod : ((Finsupp.single i 1 : σ →₀ ℕ).prod fun j k ↦ (k + γ j).choose k) =
          γ i + 1 := by
        rw [Finsupp.prod_single_index (by simp), add_comm, Nat.choose_one_right]
      rw [hprod, ← Nat.cast_smul_eq_nsmul 𝕜, add_comm (Finsupp.single i 1) γ] at hc
      exact hc
    have hsplit : (∑ γ ∈ S, wickTerm γ P₁' P₂ (X i * Q₁) Q₂) =
        (∑ γ ∈ S, (multiFactorial γ : 𝕜) *
          fischerInner (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₂)) Q₁)
            (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁' * X i)) Q₂)) +
        ∑ γ ∈ S, (multiFactorial (γ + Finsupp.single i 1) : 𝕜) *
          fischerInner (diffOp (map (starRingEnd 𝕜) (hasseDeriv (γ + Finsupp.single i 1) P₂)) Q₁)
            (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁')) Q₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp only [wickTerm]
      rw [diffOp_X_mul, fischerInner_add_left, mul_add]
      congr 1
      · rw [fischerInner_X_mul_left]
        congr 2
        rw [map_mul, map_X, diffOp_mul, mul_apply_eq_comp, diffOp_X]
        change (pderiv i).toLinearMap (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁')) Q₂) =
          diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁')) ((pderiv i).toLinearMap Q₂)
        rw [← diffOp_X, ← mul_apply_eq_comp, ← diffOp_mul, mul_comm, diffOp_mul,
          mul_apply_eq_comp, diffOp_X]
      · rw [hasseDeriv_map, hcomp_single, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul,
          map_smul, LinearMap.smul_apply, fischerInner_smul_left, RCLike.star_def,
          map_natCast, map_natCast, ← mul_assoc, ← Nat.cast_mul, mul_comm (multiFactorial γ),
          ← multiFactorial_add_single]
    rw [hsplit]
    have hshift :
        (∑ γ ∈ S, (multiFactorial (γ + Finsupp.single i 1) : 𝕜) *
          fischerInner (diffOp (map (starRingEnd 𝕜) (hasseDeriv (γ + Finsupp.single i 1) P₂)) Q₁)
            (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁')) Q₂)) =
        ∑ δ ∈ S, if δ ∈ S₂ then
          (multiFactorial δ : 𝕜) *
            fischerInner (diffOp (map (starRingEnd 𝕜) (hasseDeriv δ P₂)) Q₁)
              (diffOp (map (starRingEnd 𝕜) (hasseDeriv (δ - Finsupp.single i 1) P₁')) Q₂)
        else 0 := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun γ _ hγ ↦ by
        simp [hasseDeriv_eq_zero_of_forall_not_le fun α hα hγα ↦
          hγ (mem_supportDownset_of_le hα hγα)]),
        ← Finset.sum_filter]
      have hfilt : S.filter (· ∈ S₂) = S₂ := by
        ext δ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact Finset.mem_union_right _
      rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hsub : γ + Finsupp.single i 1 - Finsupp.single i 1 = γ := add_tsub_cancel_right _ _
      rw [hsub]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    dsimp only [wickTerm]
    have hhd : hasseDeriv δ (P₁' * X i) =
        (if δ ∈ S₂ then hasseDeriv (δ - Finsupp.single i 1) P₁' else 0) +
          hasseDeriv δ P₁' * X i := by
      rw [hasseDeriv_mul_X]
      congr 1
      by_cases hδ2 : δ ∈ S₂
      · rcases Finset.mem_image.mp hδ2 with ⟨γ, _, rfl⟩
        simp [hδ2, Finsupp.single_eq_same]
      · rw [ite_eq_right hδ2]
        split_ifs with hδi
        · rfl
        · exact hasseDeriv_eq_zero_of_forall_not_le fun α hα hle ↦ hδ2 (by
            refine Finset.mem_image.mpr ⟨δ - Finsupp.single i 1,
              mem_supportDownset_of_le hα hle, ?_⟩
            ext j
            rcases eq_or_ne j i with rfl | hji
            · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · simp [Finsupp.single_eq_of_ne hji])
    rw [hhd, map_add, map_add, LinearMap.add_apply, fischerInner_add_right]
    split_ifs <;> simp [mul_add, add_comm]

/-- **Polarized Wick normal-ordering identity**: for `P₁, P₂, Q₁, Q₂ : MvPolynomial σ 𝕜` and any
finset `s : Finset (σ →₀ ℕ)` containing `{γ | γ ≤ α}` for all `α ∈ P₁.support`,
`⟨P₁ * Q₁, P₂ * Q₂⟩_F = ∑ γ ∈ s, γ! * ⟨(∂^{(γ)} P₂)^*(∂) Q₁, (∂^{(γ)} P₁)^*(∂) Q₂⟩_F`. -/
public theorem fischerInner_mul_polarized (P₁ P₂ Q₁ Q₂ : MvPolynomial σ 𝕜) {s : Finset (σ →₀ ℕ)}
    (hs : ∀ α ∈ P₁.support, ∀ γ ≤ α, γ ∈ s) :
    fischerInner (P₁ * Q₁) (P₂ * Q₂) =
      ∑ γ ∈ s, (multiFactorial γ : 𝕜) *
        fischerInner (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₂)) Q₁)
          (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P₁)) Q₂) := by
  classical
  have hsub : supportDownset P₁ ⊆ s := by
    intro γ hγ
    rcases Finset.mem_biUnion.mp hγ with ⟨α, hα, hγα⟩
    exact hs α hα γ (Finset.mem_Iic.mp hγα)
  rw [fischerInner_mul_polarized_aux P₁ P₂ Q₁ Q₂]
  exact sum_wickTerm_eq_of_subset hsub (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα)
    P₂ Q₁ Q₂

/-- **Wick normal-ordering norm-squared identity**: for arbitrary `P, Q : MvPolynomial σ 𝕜` and any
finset `s : Finset (σ →₀ ℕ)` containing `{γ | γ ≤ α}` for all `α ∈ P.support`,
`‖P * Q‖_F ^ 2 = ∑ γ ∈ s, γ! * ‖(∂^{(γ)} P)^*(∂) Q‖_F ^ 2`. -/
public theorem fischerNorm_mul_sq_eq_sum_hasseDeriv (P Q : MvPolynomial σ 𝕜) {s : Finset (σ →₀ ℕ)}
    (hs : ∀ α ∈ P.support, ∀ γ ≤ α, γ ∈ s) :
    fischerNorm (P * Q) ^ 2 =
      ∑ γ ∈ s, (multiFactorial γ : ℝ) *
        fischerNorm (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P)) Q) ^ 2 := by
  apply (RCLike.ofReal_injective (K := 𝕜))
  rw [← fischerInner_self_eq_fischerNorm_sq, fischerInner_mul_polarized P P Q Q hs,
    RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [RCLike.ofReal_mul, RCLike.ofReal_natCast, ← fischerInner_self_eq_fischerNorm_sq]

/-! ### 2. Bombieri's Inequalities and Normalized Bombieri Norm -/

private lemma hasseDeriv_eq_C_of_isHomogeneous {P : MvPolynomial σ 𝕜} {k : ℕ}
    (hP : P.IsHomogeneous k) {γ : σ →₀ ℕ} (hγ : γ.degree = k) :
    hasseDeriv γ P = C (P.coeff γ) := by
  classical
  ext m
  rw [hasseDeriv_coeff, coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm_pos : 0 < m.degree := by
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨j, Finsupp.mem_support_iff.mpr hj, Nat.pos_of_ne_zero hj⟩
    have hdeg : (m + γ).degree ≠ k := by
      rw [map_add, hγ]; omega
    rw [ite_eq_right hm, hP.coeff_eq_zero hdeg, mul_zero]

/-- **Bombieri's supermultiplicative lower bound**: for any homogeneous polynomial `P` of degree
`k` and any polynomial `Q` (not necessarily homogeneous), `‖P‖_F * ‖Q‖_F ≤ ‖P * Q‖_F`. -/
public theorem mul_fischerNorm_le_fischerNorm_mul {P : MvPolynomial σ 𝕜} {k : ℕ}
    (hP : P.IsHomogeneous k) (Q : MvPolynomial σ 𝕜) :
    fischerNorm P * fischerNorm Q ≤ fischerNorm (P * Q) := by
  classical
  have hsq : (fischerNorm P * fischerNorm Q) ^ 2 ≤ fischerNorm (P * Q) ^ 2 := by
    rw [fischerNorm_mul_sq_eq_sum_hasseDeriv P Q (s := supportDownset P)
      (fun _ hα _ hγα ↦ mem_supportDownset_of_le hα hγα)]
    have hsub : P.support ⊆ supportDownset P := fun α hα ↦ mem_supportDownset_of_le hα le_rfl
    have hle :
        (∑ γ ∈ P.support, (multiFactorial γ : ℝ) *
          fischerNorm (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P)) Q) ^ 2) ≤
        ∑ γ ∈ supportDownset P, (multiFactorial γ : ℝ) *
          fischerNorm (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P)) Q) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    refine le_trans ?_ hle
    have hterm :
        (∑ γ ∈ P.support, (multiFactorial γ : ℝ) *
          fischerNorm (diffOp (map (starRingEnd 𝕜) (hasseDeriv γ P)) Q) ^ 2) =
        (∑ γ ∈ P.support, (multiFactorial γ : ℝ) * ‖P.coeff γ‖ ^ 2) * fischerNorm Q ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hdeg : γ.degree = k := by
        rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hγ)
      rw [hasseDeriv_eq_C_of_isHomogeneous hP hdeg, map_C, diffOp_C]
      change (multiFactorial γ : ℝ) * fischerNorm (starRingEnd 𝕜 (P.coeff γ) • Q) ^ 2 = _
      rw [fischerNorm_smul]
      simp [mul_pow, mul_assoc]
    rw [hterm, mul_pow, fischerNorm_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact le_of_sq_le_sq hsq (fischerNorm_nonneg _)

private lemma multiFactorial_eq_mul_prod_choose {α β ν : σ →₀ ℕ}
    (h : α + β = ν) :
    multiFactorial ν =
      multiFactorial α * multiFactorial β * ∏ i ∈ ν.support, (ν i).choose (α i) := by
  classical
  have hα : α.support ⊆ ν.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff, ← h, add_apply]
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    omega
  have hβ : β.support ⊆ ν.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff, ← h, add_apply]
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    omega
  rw [multiFactorial_def, multiFactorial_def, multiFactorial_def,
    Finsupp.prod_of_support_subset α hα _ (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset β hβ _ (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset ν Finset.Subset.rfl _ (fun _ _ ↦ Nat.factorial_zero),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : α i + β i = ν i := by rw [← add_apply, h]
  have hle : α i ≤ ν i := hi ▸ Nat.le_add_right _ _
  have hsub : ν i - α i = β i := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hch
  linarith

private lemma sum_Iic_filter_degree_prod_choose [DecidableEq σ] (s : Finset σ) (ν : σ →₀ ℕ)
    (hν : ν.support ⊆ s) (k : ℕ) :
    (∑ α ∈ (Finset.Iic ν).filter (fun α ↦ α.degree = k), ∏ i ∈ s, (ν i).choose (α i)) =
      (∑ i ∈ s, ν i).choose k := by
  induction s using Finset.induction_on generalizing ν k with
  | empty =>
    have hν0 : ν = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hν)
    subst hν0
    simp only [Finset.sum_empty]
    by_cases hk : k = 0
    · subst hk
      have hfilt : (Finset.Iic (0 : σ →₀ ℕ)).filter (fun α ↦ α.degree = 0) = {0} := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_Iic, nonpos_iff_eq_zero, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
      rw [hfilt]; simp
    · have hfilt : (Finset.Iic (0 : σ →₀ ℕ)).filter (fun α ↦ α.degree = k) = ∅ := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_Iic, nonpos_iff_eq_zero, Finset.notMem_empty,
            iff_false]
        rintro ⟨rfl, hdeg⟩
        exact hk hdeg.symm
      rw [hfilt, Finset.sum_empty, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  | @insert a s ha ih =>
    let ν₀ : σ →₀ ℕ := ν.erase a
    have hν₀ : ν₀.support ⊆ s := by
      intro i hi
      have hi' : i ≠ a ∧ i ∈ ν.support := by
        simpa only [ν₀, Finsupp.support_erase, Finset.mem_erase] using hi
      exact Finset.mem_of_mem_insert_of_ne (hν hi'.2) hi'.1
    have hsum_ins : ∑ i ∈ insert a s, ν i = (∑ i ∈ s, ν₀ i) + ν a := by
      rw [Finset.sum_insert ha, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finsupp.erase_ne (fun h : i = a ↦ ha (h ▸ hi))]
    rw [hsum_ins, Nat.add_choose_eq]
    have hbij :
        (∑ α ∈ (Finset.Iic ν).filter (fun α ↦ α.degree = k),
          ∏ i ∈ insert a s, (ν i).choose (α i)) =
        ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ p.2 ≤ ν a),
          (∑ α₀ ∈ (Finset.Iic ν₀).filter (fun α₀ ↦ α₀.degree = p.1),
            ∏ i ∈ s, (ν₀ i).choose (α₀ i)) * (ν a).choose p.2 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij
        (fun α hα ↦ ⟨(α.degree - α a, α a), α.erase a⟩) ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_Iic] at hα
        have hle_a : α a ≤ ν a := Finsupp.le_def.mp hα.1 a
        have hdeg_a : α a ≤ α.degree := by
          have hsum : α.erase a + Finsupp.single a (α a) = α := by
            ext i
            rcases eq_or_ne i a with rfl | hia
            · simp
            · simp [Finsupp.erase_ne hia, Finsupp.single_eq_of_ne hia]
          conv_rhs => rw [← hsum]
          rw [map_add, Finsupp.degree_single]
          exact Nat.le_add_left _ _
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_Iic]
        refine ⟨⟨by omega, hle_a⟩, Finsupp.le_def.mpr fun i ↦ ?_, ?_⟩
        · rcases eq_or_ne i a with rfl | hia
          · simp [ν₀]
          · simp only [ν₀, Finsupp.erase_ne hia]
            exact Finsupp.le_def.mp hα.1 i
        · have hdeg_er : (α.erase a).degree + α a = α.degree := by
            have hsum : α.erase a + Finsupp.single a (α a) = α := by
              ext i
              rcases eq_or_ne i a with rfl | hia
              · simp
              · simp [Finsupp.erase_ne hia, Finsupp.single_eq_of_ne hia]
            conv_rhs => rw [← hsum]
            rw [map_add, Finsupp.degree_single]
          omega
      · intro α₁ hα₁ α₂ hα₂ heq
        have hp := Sigma.mk.inj_iff.mp heq
        have ha_eq : α₁ a = α₂ a := congrArg (Prod.snd ∘ Sigma.fst) heq
        have her_eq : α₁.erase a = α₂.erase a := eq_of_heq hp.2
        ext i
        rcases eq_or_ne i a with rfl | hia
        · exact ha_eq
        · simpa [Finsupp.erase_ne hia] using DFunLike.congr_fun her_eq i
      · rintro ⟨⟨m, j⟩, α₀⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
          Finset.mem_Iic] at hmem
        let α : σ →₀ ℕ := α₀ + Finsupp.single a j
        have hα₀_a : α₀ a = 0 := by
          have := Finsupp.le_def.mp hmem.2.1 a
          simpa [ν₀] using this
        have hα_a : α a = j := by simp [α, hα₀_a]
        have hα_er : α.erase a = α₀ := by
          ext i
          rcases eq_or_ne i a with rfl | hia
          · simp [hα₀_a]
          · simp [α, Finsupp.erase_ne hia]
        have hα_deg : α.degree = k := by
          simp only [α, map_add, Finsupp.degree_single]
          omega
        refine ⟨α, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Iic]
          refine ⟨Finsupp.le_def.mpr fun i ↦ ?_, hα_deg⟩
          rcases eq_or_ne i a with rfl | hia
          · rw [hα_a]; exact hmem.1.2
          · simp only [α, add_apply, Finsupp.single_eq_of_ne hia, add_zero]
            have := Finsupp.le_def.mp hmem.2.1 i
            simpa [ν₀, Finsupp.erase_ne hia] using this
        · refine Sigma.ext (Prod.ext ?_ hα_a) (heq_of_eq hα_er)
          dsimp only
          rw [hα_deg, hα_a]
          omega
      · intro α _
        rw [Finset.prod_insert ha, mul_comm ((ν a).choose (α a))]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [ν₀, Finsupp.erase_ne hia]
    rw [hbij]
    have hrew :
        (∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ p.2 ≤ ν a),
          (∑ α₀ ∈ (Finset.Iic ν₀).filter (fun α₀ ↦ α₀.degree = p.1),
            ∏ i ∈ s, (ν₀ i).choose (α₀ i)) * (ν a).choose p.2) =
        ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ p.2 ≤ ν a),
          (∑ i ∈ s, ν₀ i).choose p.1 * (ν a).choose p.2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [ih ν₀ hν₀ p.1]
    rw [hrew]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
    rw [Nat.choose_eq_zero_of_lt hnot, mul_zero]

/-- **Bombieri's submultiplicative upper bound**: for homogeneous polynomials `P` of degree `k`
and `Q` of degree `l`, `‖P * Q‖_F ≤ √((k + l).choose k) * ‖P‖_F * ‖Q‖_F`. -/
public theorem fischerNorm_mul_le_sqrt_choose_mul {P Q : MvPolynomial σ 𝕜} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) :
    fischerNorm (P * Q) ≤ Real.sqrt ((k + l).choose k) * fischerNorm P * fischerNorm Q := by
  classical
  have hsq : fischerNorm (P * Q) ^ 2 ≤
      (Real.sqrt ((k + l).choose k) * fischerNorm P * fischerNorm Q) ^ 2 := by
    rw [fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hcoeff_bound : ∀ ν ∈ (P * Q).support,
        (multiFactorial ν : ℝ) * ‖(P * Q).coeff ν‖ ^ 2 ≤
          (((k + l).choose k : ℕ) : ℝ) *
            ∑ x ∈ (Finset.antidiagonal ν).filter (fun x ↦ x.1 ∈ P.support ∧ x.2 ∈ Q.support),
              ((multiFactorial x.1 : ℝ) * ‖P.coeff x.1‖ ^ 2) *
                ((multiFactorial x.2 : ℝ) * ‖Q.coeff x.2‖ ^ 2) := by
      intro ν hν
      have hν_deg : ν.degree = k + l := by
        rw [Finsupp.degree_eq_weight_one]; exact (hP.mul hQ) (mem_support_iff.mp hν)
      let S := (Finset.antidiagonal ν).filter (fun x ↦ x.1 ∈ P.support ∧ x.2 ∈ Q.support)
      have hcoeff_eq : (P * Q).coeff ν = ∑ x ∈ S, P.coeff x.1 * Q.coeff x.2 := by
        rw [coeff_mul]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
        simp only [S, Finset.mem_filter, hx, true_and, not_and] at hnot
        by_cases hx1 : x.1 ∈ P.support
        · rw [notMem_support_iff.mp (hnot hx1), mul_zero]
        · rw [notMem_support_iff.mp hx1, zero_mul]
      have hnorm_le : ‖(P * Q).coeff ν‖ ≤ ∑ x ∈ S, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
        rw [hcoeff_eq]
        exact (norm_sum_le S _).trans (Finset.sum_le_sum fun x _ ↦ by rw [norm_mul])
      let u : (σ →₀ ℕ) × (σ →₀ ℕ) → ℝ := fun x ↦
        Real.sqrt ((multiFactorial ν : ℝ) /
          ((multiFactorial x.1 : ℝ) * (multiFactorial x.2 : ℝ)))
      let v : (σ →₀ ℕ) × (σ →₀ ℕ) → ℝ := fun x ↦
        Real.sqrt ((multiFactorial x.1 : ℝ) * (multiFactorial x.2 : ℝ)) *
          (‖P.coeff x.1‖ * ‖Q.coeff x.2‖)
      have hprod_eq : ∀ x ∈ S, Real.sqrt (multiFactorial ν) * (‖P.coeff x.1‖ * ‖Q.coeff x.2‖) =
          u x * v x := by
        intro x _
        dsimp only [u, v]
        have hpos1 : (0 : ℝ) < multiFactorial x.1 := Nat.cast_pos.mpr (multiFactorial_pos x.1)
        have hpos2 : (0 : ℝ) < multiFactorial x.2 := Nat.cast_pos.mpr (multiFactorial_pos x.2)
        have hpos12 : (0 : ℝ) < (multiFactorial x.1 : ℝ) * (multiFactorial x.2 : ℝ) :=
          mul_pos hpos1 hpos2
        rw [← mul_assoc (u x), ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hpos12.le),
          div_mul_cancel₀ _ hpos12.ne']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
      have hleft :
          (multiFactorial ν : ℝ) * ‖(P * Q).coeff ν‖ ^ 2 ≤ (∑ x ∈ S, u x * v x) ^ 2 := by
        have h1 : Real.sqrt (multiFactorial ν) * ‖(P * Q).coeff ν‖ ≤ ∑ x ∈ S, u x * v x := by
          calc Real.sqrt (multiFactorial ν) * ‖(P * Q).coeff ν‖
              ≤ Real.sqrt (multiFactorial ν) * ∑ x ∈ S, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ :=
                mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)
            _ = ∑ x ∈ S, Real.sqrt (multiFactorial ν) * (‖P.coeff x.1‖ * ‖Q.coeff x.2‖) :=
                Finset.mul_sum _ _ _
            _ = ∑ x ∈ S, u x * v x := Finset.sum_congr rfl hprod_eq
        calc (multiFactorial ν : ℝ) * ‖(P * Q).coeff ν‖ ^ 2
            = (Real.sqrt (multiFactorial ν) * ‖(P * Q).coeff ν‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          _ ≤ (∑ x ∈ S, u x * v x) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
      have hu_sum : (∑ x ∈ S, u x ^ 2) ≤ (((k + l).choose k : ℕ) : ℝ) := by
        have hu_sq : ∀ x ∈ S, u x ^ 2 =
            ((∏ i ∈ ν.support, (ν i).choose (x.1 i) : ℕ) : ℝ) := by
          intro x hx
          dsimp only [u]
          rw [Real.sq_sqrt (by positivity)]
          have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
          have hmf := multiFactorial_eq_mul_prod_choose hadd
          have hpos1 : (0 : ℝ) < multiFactorial x.1 := Nat.cast_pos.mpr (multiFactorial_pos x.1)
          have hpos2 : (0 : ℝ) < multiFactorial x.2 := Nat.cast_pos.mpr (multiFactorial_pos x.2)
          rw [hmf]
          push_cast
          rw [mul_div_cancel_left₀ _ (by positivity)]
        rw [Finset.sum_congr rfl hu_sq, ← Nat.cast_sum]
        refine Nat.cast_le.mpr ?_
        have hsum_nat :
            (∑ x ∈ S, ∏ i ∈ ν.support, (ν i).choose (x.1 i)) ≤
              ∑ α ∈ (Finset.Iic ν).filter (fun α ↦ α.degree = k),
                ∏ i ∈ ν.support, (ν i).choose (α i) := by
          refine Finset.sum_le_sum_of_injOn Prod.fst ?_ ?_ (fun _ _ ↦ le_rfl)
            (fun _ _ _ ↦ Nat.zero_le _)
          · intro x₁ hx₁ x₂ hx₂ hf
            have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx₁).1
            have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx₂).1
            exact Prod.ext hf (add_left_cancel (h1.trans (hf ▸ h2.symm)))
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            have hx' := Finset.mem_filter.mp hx
            have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx'.1
            have hdeg1 : x.1.degree = k := by
              rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hx'.2.1)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr (le_iff_exists_add.mpr ⟨x.2, hadd.symm⟩), hdeg1⟩
        refine hsum_nat.trans ?_
        rw [sum_Iic_filter_degree_prod_choose ν.support ν Finset.Subset.rfl k]
        have hsum_ν : ∑ i ∈ ν.support, ν i = ν.degree := rfl
        rw [hsum_ν, hν_deg]
      have hv_sum : (∑ x ∈ S, v x ^ 2) =
          ∑ x ∈ S, ((multiFactorial x.1 : ℝ) * ‖P.coeff x.1‖ ^ 2) *
            ((multiFactorial x.2 : ℝ) * ‖Q.coeff x.2‖ ^ 2) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [v]
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
        ring
      calc (multiFactorial ν : ℝ) * ‖(P * Q).coeff ν‖ ^ 2
          ≤ (∑ x ∈ S, u x * v x) ^ 2 := hleft
        _ ≤ (∑ x ∈ S, u x ^ 2) * (∑ x ∈ S, v x ^ 2) := hcs
        _ ≤ (((k + l).choose k : ℕ) : ℝ) * ∑ x ∈ S,
              ((multiFactorial x.1 : ℝ) * ‖P.coeff x.1‖ ^ 2) *
                ((multiFactorial x.2 : ℝ) * ‖Q.coeff x.2‖ ^ 2) := by
          rw [hv_sum]
          exact mul_le_mul_of_nonneg_right hu_sum (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc (∑ ν ∈ (P * Q).support, (multiFactorial ν : ℝ) * ‖(P * Q).coeff ν‖ ^ 2)
        ≤ ∑ ν ∈ (P * Q).support, (((k + l).choose k : ℕ) : ℝ) *
            ∑ x ∈ (Finset.antidiagonal ν).filter (fun x ↦ x.1 ∈ P.support ∧ x.2 ∈ Q.support),
              ((multiFactorial x.1 : ℝ) * ‖P.coeff x.1‖ ^ 2) *
                ((multiFactorial x.2 : ℝ) * ‖Q.coeff x.2‖ ^ 2) :=
          Finset.sum_le_sum hcoeff_bound
      _ = (((k + l).choose k : ℕ) : ℝ) *
            ∑ ν ∈ (P * Q).support,
              ∑ x ∈ (Finset.antidiagonal ν).filter (fun x ↦ x.1 ∈ P.support ∧ x.2 ∈ Q.support),
                ((multiFactorial x.1 : ℝ) * ‖P.coeff x.1‖ ^ 2) *
                  ((multiFactorial x.2 : ℝ) * ‖Q.coeff x.2‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (((k + l).choose k : ℕ) : ℝ) * (fischerNorm P ^ 2 * fischerNorm Q ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsig :
              (∑ ν ∈ (P * Q).support,
                ∑ x ∈ (Finset.antidiagonal ν).filter (fun x ↦ x.1 ∈ P.support ∧ x.2 ∈ Q.support),
                  ((multiFactorial x.1 : ℝ) * ‖P.coeff x.1‖ ^ 2) *
                    ((multiFactorial x.2 : ℝ) * ‖Q.coeff x.2‖ ^ 2)) =
              ∑ p ∈ (P * Q).support.sigma
                  (fun ν ↦ (Finset.antidiagonal ν).filter
                    (fun x ↦ x.1 ∈ P.support ∧ x.2 ∈ Q.support)),
                ((multiFactorial p.2.1 : ℝ) * ‖P.coeff p.2.1‖ ^ 2) *
                  ((multiFactorial p.2.2 : ℝ) * ‖Q.coeff p.2.2‖ ^ 2) :=
            Finset.sum_sigma' _ _ _
          rw [fischerNorm_def, fischerNorm_def,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
            Finset.sum_mul_sum, ← Finset.sum_product', hsig]
          refine Finset.sum_le_sum_of_injOn (fun p ↦ p.2) ?_ ?_
            (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
          · rintro ⟨ν₁, x₁⟩ hp₁ ⟨ν₂, x₂⟩ hp₂ hxeq
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
              Finset.mem_antidiagonal] at hp₁ hp₂
            dsimp only at hxeq
            have hν_eq : ν₁ = ν₂ := hp₁.2.1.symm.trans (hxeq ▸ hp₂.2.1)
            subst hν_eq hxeq
            rfl
          · intro q hq
            rcases Finset.mem_image.mp hq with ⟨⟨ν, x⟩, hp, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hp
            exact Finset.mem_product.mpr hp.2.2
      _ = (Real.sqrt ((k + l).choose k) * fischerNorm P * fischerNorm Q) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (fischerNorm_nonneg P)) (fischerNorm_nonneg Q))

/-- Bombieri's normalized degree-`m` norm `‖P‖_{B, m} = (m!)^(-1/2) * ‖P‖_F`. -/
@[expose] public noncomputable def bombieriNorm (m : ℕ) (P : MvPolynomial σ 𝕜) : ℝ :=
  (Real.sqrt (m.factorial : ℝ))⁻¹ * fischerNorm P

/-- Definitional unfolding of `MvPolynomial.bombieriNorm`. -/
public theorem bombieriNorm_def (m : ℕ) (P : MvPolynomial σ 𝕜) :
    bombieriNorm m P = (Real.sqrt (m.factorial : ℝ))⁻¹ * fischerNorm P := rfl

/-- Bombieri's lower bound in normalized Bombieri norm:
`((k + l).choose k) ^ (-1/2) * ‖P‖_{B, k} * ‖Q‖_{B, l} ≤ ‖P * Q‖_{B, k + l}`. -/
public theorem mul_bombieriNorm_le_bombieriNorm_mul {P Q : MvPolynomial σ 𝕜} {k l : ℕ}
    (hP : P.IsHomogeneous k) :
    (Real.sqrt ((k + l).choose k : ℝ))⁻¹ * bombieriNorm k P * bombieriNorm l Q ≤
      bombieriNorm (k + l) (P * Q) := by
  simp only [bombieriNorm_def]
  have hfac : ((k + l).factorial : ℝ) = ((k + l).choose k : ℝ) * (k.factorial : ℝ) *
      (l.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have hsqrt : Real.sqrt ((k + l).factorial : ℝ) =
      Real.sqrt ((k + l).choose k : ℝ) * Real.sqrt (k.factorial : ℝ) *
        Real.sqrt (l.factorial : ℝ) := by
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hpos_ch : (0 : ℝ) < Real.sqrt ((k + l).choose k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right k l)))
  have hpos_k : (0 : ℝ) < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hpos_l : (0 : ℝ) < Real.sqrt (l.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos l))
  calc (Real.sqrt ((k + l).choose k : ℝ))⁻¹ * ((Real.sqrt (k.factorial : ℝ))⁻¹ * fischerNorm P) *
        ((Real.sqrt (l.factorial : ℝ))⁻¹ * fischerNorm Q)
      = (Real.sqrt ((k + l).choose k : ℝ) * Real.sqrt (k.factorial : ℝ) *
          Real.sqrt (l.factorial : ℝ))⁻¹ * (fischerNorm P * fischerNorm Q) := by
        rw [mul_inv, mul_inv]
        ring
    _ = (Real.sqrt ((k + l).factorial : ℝ))⁻¹ * (fischerNorm P * fischerNorm Q) := by
        rw [hsqrt]
    _ ≤ (Real.sqrt ((k + l).factorial : ℝ))⁻¹ * fischerNorm (P * Q) :=
        mul_le_mul_of_nonneg_left (mul_fischerNorm_le_fischerNorm_mul hP Q) (by positivity)

/-- Bombieri's submultiplicative upper bound in normalized Bombieri norm:
`‖P * Q‖_{B, k + l} ≤ ‖P‖_{B, k} * ‖Q‖_{B, l}`. -/
public theorem bombieriNorm_mul_le_mul_bombieriNorm {P Q : MvPolynomial σ 𝕜} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) :
    bombieriNorm (k + l) (P * Q) ≤ bombieriNorm k P * bombieriNorm l Q := by
  simp only [bombieriNorm_def]
  have hfac : ((k + l).factorial : ℝ) = ((k + l).choose k : ℝ) * (k.factorial : ℝ) *
      (l.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have hsqrt : Real.sqrt ((k + l).factorial : ℝ) =
      Real.sqrt ((k + l).choose k : ℝ) * Real.sqrt (k.factorial : ℝ) *
        Real.sqrt (l.factorial : ℝ) := by
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hpos_ch : (0 : ℝ) < Real.sqrt ((k + l).choose k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right k l)))
  calc (Real.sqrt ((k + l).factorial : ℝ))⁻¹ * fischerNorm (P * Q)
      ≤ (Real.sqrt ((k + l).factorial : ℝ))⁻¹ *
          (Real.sqrt ((k + l).choose k : ℝ) * fischerNorm P * fischerNorm Q) :=
        mul_le_mul_of_nonneg_left (fischerNorm_mul_le_sqrt_choose_mul hP hQ) (by positivity)
    _ = ((Real.sqrt ((k + l).choose k : ℝ))⁻¹ * Real.sqrt ((k + l).choose k : ℝ)) *
          ((Real.sqrt (k.factorial : ℝ))⁻¹ * fischerNorm P) *
          ((Real.sqrt (l.factorial : ℝ))⁻¹ * fischerNorm Q) := by
        rw [hsqrt, mul_inv, mul_inv]
        ring
    _ = ((Real.sqrt (k.factorial : ℝ))⁻¹ * fischerNorm P) *
          ((Real.sqrt (l.factorial : ℝ))⁻¹ * fischerNorm Q) := by
        rw [inv_mul_cancel₀ hpos_ch.ne', one_mul]

/-- Sharpness counterexample showing supermultiplicativity `‖P‖_F * ‖Q‖_F ≤ ‖P * Q‖_F` fails for
inhomogeneous polynomials: `P = 1 + X_0` and `Q = 1 - X_0` in `ℝ[X_0]` satisfy
`‖P * Q‖_F ^ 2 = 3 < 4 = ‖P‖_F ^ 2 * ‖Q‖_F ^ 2`. -/
public theorem exists_fischerNorm_mul_lt_mul_fischerNorm :
    ∃ P Q : MvPolynomial (Fin 1) ℝ,
      fischerNorm (P * Q) < fischerNorm P * fischerNorm Q := by
  let P : MvPolynomial (Fin 1) ℝ := 1 + X 0
  let Q : MvPolynomial (Fin 1) ℝ := 1 - X 0
  have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h1 : (1 : MvPolynomial (Fin 1) ℝ) = monomial 0 1 := rfl
  have hx : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hx2 : (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ) = monomial (Finsupp.single 0 2) 1 :=
    X_pow_eq_monomial
  have hP_sq : fischerNorm P ^ 2 = 2 := by
    rw [fischerNorm_sq_eq_re_fischerInner]
    dsimp only [P]
    simp only [h1, hx, fischerInner_add_left, fischerInner_add_right, fischerInner_monomial,
      ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm]
    norm_num
  have hQ_sq : fischerNorm Q ^ 2 = 2 := by
    rw [fischerNorm_sq_eq_re_fischerInner]
    dsimp only [Q]
    simp only [h1, hx, fischerInner_sub_left, fischerInner_sub_right, fischerInner_monomial,
      ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm]
    norm_num
  have hPQ : P * Q = 1 - X 0 ^ 2 := by
    dsimp only [P, Q]; ring
  have hPQ_sq : fischerNorm (P * Q) ^ 2 = 3 := by
    rw [hPQ, fischerNorm_sq_eq_re_fischerInner]
    simp only [h1, hx2, fischerInner_sub_left, fischerInner_sub_right, fischerInner_monomial,
      ↓reduceIte, ite_eq_right h02, ite_eq_right h02.symm]
    norm_num
  refine ⟨P, Q, ?_⟩
  have hsq : fischerNorm (P * Q) ^ 2 < (fischerNorm P * fischerNorm Q) ^ 2 := by
    rw [mul_pow, hPQ_sq, hP_sq, hQ_sq]
    norm_num
  by_contra! hle
  have := pow_le_pow_left₀ (mul_nonneg (fischerNorm_nonneg P) (fischerNorm_nonneg Q)) hle 2
  linarith

/-! ### 3. Beauzamy's Product Bound -/

/-- Fischer norm of a single monomial: `‖c X^α‖_F = ‖c‖ * √(α!)`. -/
@[simp, grind =]
public theorem fischerNorm_monomial (α : σ →₀ ℕ) (c : 𝕜) :
    fischerNorm (monomial α c) = ‖c‖ * Real.sqrt (multiFactorial α) := by
  classical
  have hsq : fischerNorm (monomial α c) ^ 2 = (‖c‖ * Real.sqrt (multiFactorial α)) ^ 2 := by
    rw [fischerNorm_sq_eq_re_fischerInner, fischerInner_monomial]
    simp only [↓reduceIte]
    rw [mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_natCast,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  exact ((sq_eq_sq₀ (fischerNorm_nonneg _) (by positivity)).mp hsq)

/-- Finite-sum triangle inequality for `fischerNorm`. -/
public theorem fischerNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ 𝕜) :
    fischerNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, fischerNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (fischerNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma choose_add_le_one_add_pow (k m : ℕ) : (k + m).choose k ≤ (1 + m) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k + 1) m)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at h2
    have hfac1 : (k + 1 + m).factorial = (k + m + 1) * (k + m).factorial := by
      rw [show k + 1 + m = (k + m) + 1 by omega, Nat.factorial_succ]
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hmul : ((k + 1) * (k + 1 + m).choose (k + 1)) * (k.factorial * m.factorial) =
        ((k + m + 1) * (k + m).choose k) * (k.factorial * m.factorial) := by
      calc ((k + 1) * (k + 1 + m).choose (k + 1)) * (k.factorial * m.factorial)
          = (k + 1 + m).choose (k + 1) * ((k + 1) * k.factorial) * m.factorial := by ring
        _ = (k + 1 + m).choose (k + 1) * (k + 1).factorial * m.factorial := by rw [← hfac2]
        _ = (k + 1 + m).factorial := h1
        _ = (k + m + 1) * (k + m).factorial := hfac1
        _ = (k + m + 1) * ((k + m).choose k * k.factorial * m.factorial) := by rw [← h2]
        _ = ((k + m + 1) * (k + m).choose k) * (k.factorial * m.factorial) := by ring
    have hrec : (k + 1) * (k + 1 + m).choose (k + 1) = (k + m + 1) * (k + m).choose k :=
      Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    have hstep : (k + 1) * (k + 1 + m).choose (k + 1) ≤ (k + 1) * (1 + m) ^ (k + 1) := by
      rw [hrec]
      calc (k + m + 1) * (k + m).choose k
          ≤ ((k + 1) * (1 + m)) * (1 + m) ^ k :=
            Nat.mul_le_mul (by nlinarith) ih
        _ = (k + 1) * (1 + m) ^ (k + 1) := by
            rw [pow_succ', mul_assoc]
    exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos k)

/-- **Beauzamy's product bound (homogeneous case)**: if `P` is homogeneous of degree `k` and `f`
is homogeneous of degree `m`, then
`‖P * f‖_F ≤ ‖f‖_F * (1 + m) ^ (k / 2) * ∑ α ∈ P.support, ‖c_α(P)‖ * √(α!)`. -/
public theorem fischerNorm_mul_le_beauzamy_of_isHomogeneous {P f : MvPolynomial σ 𝕜} {k m : ℕ}
    (hP : P.IsHomogeneous k) (hf : f.IsHomogeneous m) :
    fischerNorm (P * f) ≤
      fischerNorm f * (1 + (m : ℝ)) ^ ((k : ℝ) / 2) *
        ∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (multiFactorial α) := by
  classical
  have hsqrt_le : Real.sqrt ((k + m).choose k : ℝ) ≤ (1 + (m : ℝ)) ^ ((k : ℝ) / 2) := by
    have hnat : ((k + m).choose k : ℝ) ≤ (1 + (m : ℝ)) ^ k := by
      exact_mod_cast choose_add_le_one_add_pow k m
    calc Real.sqrt ((k + m).choose k : ℝ)
        ≤ Real.sqrt ((1 + (m : ℝ)) ^ k) := Real.sqrt_le_sqrt hnat
      _ = ((1 + (m : ℝ)) ^ k) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      _ = ((1 + (m : ℝ)) ^ (k : ℝ)) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_natCast]
      _ = (1 + (m : ℝ)) ^ ((k : ℝ) * ((1 : ℝ) / 2)) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = (1 + (m : ℝ)) ^ ((k : ℝ) / 2) := by ring_nf
  calc fischerNorm (P * f)
      = fischerNorm (∑ α ∈ P.support, monomial α (P.coeff α) * f) := by
        conv_lhs => rw [P.as_sum, Finset.sum_mul]
    _ ≤ ∑ α ∈ P.support, fischerNorm (monomial α (P.coeff α) * f) :=
        fischerNorm_sum_le P.support _
    _ ≤ ∑ α ∈ P.support,
          Real.sqrt ((k + m).choose k) * fischerNorm (monomial α (P.coeff α)) * fischerNorm f := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        have hmon : (monomial α (P.coeff α)).IsHomogeneous k := by
          intro β hβ
          rw [coeff_monomial] at hβ
          split_ifs at hβ with h
          · subst h; exact hP (mem_support_iff.mp hα)
          · exact False.elim (hβ rfl)
        exact fischerNorm_mul_le_sqrt_choose_mul hmon hf
    _ ≤ ∑ α ∈ P.support,
          fischerNorm f * (1 + (m : ℝ)) ^ ((k : ℝ) / 2) *
            (‖P.coeff α‖ * Real.sqrt (multiFactorial α)) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [fischerNorm_monomial]
        have hmul :
            Real.sqrt ((k + m).choose k) * (‖P.coeff α‖ * Real.sqrt (multiFactorial α)) *
              fischerNorm f =
            fischerNorm f * Real.sqrt ((k + m).choose k) *
              (‖P.coeff α‖ * Real.sqrt (multiFactorial α)) := by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_le (fischerNorm_nonneg f)) (by positivity)
    _ = fischerNorm f * (1 + (m : ℝ)) ^ ((k : ℝ) / 2) *
          ∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (multiFactorial α) := by
        rw [← Finset.mul_sum]

private lemma fischerNorm_sum_sq_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    (u : ι → MvPolynomial σ 𝕜)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → fischerInner (u i) (u j) = 0) :
    fischerNorm (∑ i ∈ s, u i) ^ 2 = ∑ i ∈ s, fischerNorm (u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih (fun a ha b hb hab ↦
      horth a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)]
    apply (RCLike.ofReal_injective (K := 𝕜))
    rw [RCLike.ofReal_add, ← fischerInner_self_eq_fischerNorm_sq,
      ← fischerInner_self_eq_fischerNorm_sq, ← fischerInner_self_eq_fischerNorm_sq,
      fischerInner_add_left, fischerInner_add_right, fischerInner_add_right]
    have h1 : fischerInner (u i) (∑ j ∈ s, u j) = 0 := by
      have hsum : ∀ t : Finset ι, (∀ j ∈ t, fischerInner (u i) (u j) = 0) →
          fischerInner (u i) (∑ j ∈ t, u j) = 0 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha iht =>
          rw [Finset.sum_insert ha, fischerInner_add_right,
            ht a (Finset.mem_insert_self a t), iht (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)),
            add_zero]
      exact hsum s fun j hj ↦ horth i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    have h2 : fischerInner (∑ j ∈ s, u j) (u i) = 0 := by
      rw [← fischerInner_conj_symm, h1, star_zero]
    rw [h1, h2]
    ring

/-- **Beauzamy's product bound (general polynomial `f`)**: for homogeneous `P` of degree `k` and
arbitrary `f : MvPolynomial σ 𝕜`,
`‖P * f‖_F ≤ ‖f‖_F * (1 + f.totalDegree) ^ (k / 2) * ∑ α ∈ P.support, ‖c_α(P)‖ * √(α!)`. -/
public theorem fischerNorm_mul_le_beauzamy {P f : MvPolynomial σ 𝕜} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    fischerNorm (P * f) ≤
      fischerNorm f * (1 + (f.totalDegree : ℝ)) ^ ((k : ℝ) / 2) *
        ∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (multiFactorial α) := by
  let D := f.totalDegree
  let C_P : ℝ := ∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (multiFactorial α)
  have hC_P : 0 ≤ C_P := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hf_decomp : f = ∑ m ∈ Finset.range (D + 1), homogeneousComponent m f :=
    (sum_homogeneousComponent f).symm
  have hf_orth : fischerNorm f ^ 2 = ∑ m ∈ Finset.range (D + 1),
      fischerNorm (homogeneousComponent m f) ^ 2 := by
    conv_lhs => rw [hf_decomp]
    exact fischerNorm_sum_sq_of_pairwise_orthogonal _ _ fun m₁ _ m₂ _ hne ↦
      (homogeneousComponent_isHomogeneous m₁ f).fischerInner_eq_zero_of_ne
        (homogeneousComponent_isHomogeneous m₂ f) hne
  have hPf_orth : fischerNorm (P * f) ^ 2 = ∑ m ∈ Finset.range (D + 1),
      fischerNorm (P * homogeneousComponent m f) ^ 2 := by
    conv_lhs => rw [hf_decomp, Finset.mul_sum]
    exact fischerNorm_sum_sq_of_pairwise_orthogonal _ _ fun m₁ _ m₂ _ hne ↦
      (hP.mul (homogeneousComponent_isHomogeneous m₁ f)).fischerInner_eq_zero_of_ne
        (hP.mul (homogeneousComponent_isHomogeneous m₂ f)) (by omega)
  have hsq : fischerNorm (P * f) ^ 2 ≤
      (fischerNorm f * (1 + (D : ℝ)) ^ ((k : ℝ) / 2) * C_P) ^ 2 := by
    rw [hPf_orth]
    calc ∑ m ∈ Finset.range (D + 1), fischerNorm (P * homogeneousComponent m f) ^ 2
        ≤ ∑ m ∈ Finset.range (D + 1),
            (fischerNorm (homogeneousComponent m f) * (1 + (m : ℝ)) ^ ((k : ℝ) / 2) * C_P) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact pow_le_pow_left₀ (fischerNorm_nonneg _)
            (fischerNorm_mul_le_beauzamy_of_isHomogeneous hP
              (homogeneousComponent_isHomogeneous m f)) 2
      _ ≤ ∑ m ∈ Finset.range (D + 1),
            (fischerNorm (homogeneousComponent m f) * (1 + (D : ℝ)) ^ ((k : ℝ) / 2) * C_P) ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmD : (m : ℝ) ≤ (D : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
          have hpow : (1 + (m : ℝ)) ^ ((k : ℝ) / 2) ≤ (1 + (D : ℝ)) ^ ((k : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          exact pow_le_pow_left₀
            (mul_nonneg
              (mul_nonneg (fischerNorm_nonneg _) (Real.rpow_nonneg (by positivity) _)) hC_P)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (fischerNorm_nonneg _)) hC_P) 2
      _ = (∑ m ∈ Finset.range (D + 1), fischerNorm (homogeneousComponent m f) ^ 2) *
            ((1 + (D : ℝ)) ^ ((k : ℝ) / 2) * C_P) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = (fischerNorm f * (1 + (D : ℝ)) ^ ((k : ℝ) / 2) * C_P) ^ 2 := by
          rw [← hf_orth]
          ring
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (fischerNorm_nonneg f) (Real.rpow_nonneg (by positivity) _)) hC_P)

end WickRCLike
end MvPolynomial
