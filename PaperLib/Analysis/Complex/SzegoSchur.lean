module

public import Mathlib.Analysis.Complex.Polynomial.Basic

import PaperLib.Analysis.Complex.HalfPlaneStability.Polarization

/-!
# Szegő's Schur Product Theorem for Complex Polynomials

This module develops the degree-`n` Schur–Szegő composition product `Polynomial.schurProduct` on
`Polynomial ℂ` and proves Szegő's disk zero-freeness preservation theorem (cf. Barvinok,
*Combinatorics and Complexity of Partition Functions*), strictly in Lean with standard axioms.

The proof reduces general radii `(r₁, r₂)` to the unit disk by rescaling, maps the closed unit
disk into the closed upper half-plane via the Cayley–Möbius transform, invokes Walsh symmetric
multi-affine polarization (`MvPolynomial.IsHalfPlaneStable.symmPolarize`), identifies the polarized
form uniquely among symmetric multi-affine polynomials via its diagonal specialization, and pairs
the resulting multi-affine open-polydisc zero-freeness with the reciprocal root factorization of the
second factor.

## Main declarations

* **Schur product algebra (`Polynomial`)**: `Polynomial.schurProduct`,
  `Polynomial.schurProduct_def`, `Polynomial.coeff_schurProduct`,
  `Polynomial.natDegree_schurProduct_le`, `Polynomial.schurProduct_comm`,
  `Polynomial.schurProduct_assoc`, `Polynomial.schurProduct_zero_left`,
  `Polynomial.schurProduct_zero_right`, `Polynomial.schurProduct_add_left`,
  `Polynomial.schurProduct_add_right`, `Polynomial.schurProduct_smul_left`,
  `Polynomial.schurProduct_smul_right`, `Polynomial.schurProduct_C_mul_left`,
  `Polynomial.schurProduct_C_mul_right`, `Polynomial.schurProduct_C_mul_X_pow_comp`,
  `Polynomial.schurProduct_comp_C_mul_X_left`, `Polynomial.schurProduct_comp_C_mul_X_right`,
  `Polynomial.schurProduct_one_add_X_pow_right`, `Polynomial.schurProduct_one_add_X_pow_left`,
  `Polynomial.schurProduct_one_add_C_mul_X_pow`,
  `Polynomial.schurProduct_one_add_C_mul_X_pow_self`.
* **Cayley–Möbius transfer and multi-affine polarization**:
  `Polynomial.schurProduct_multiAffine_eval_ne_zero`.
* **Szegő's Schur product theorem and iterated products**:
  `Polynomial.schurProduct_eval_ne_zero_unit`, `Polynomial.schurProduct_eval_ne_zero`,
  `Polynomial.list_foldl_schurProduct_natDegree_le`, `Polynomial.coeff_list_foldl_schurProduct`,
  `Polynomial.list_foldl_schurProduct_eval_ne_zero`, `Polynomial.coeff_fin_prod_schurProduct`,
  `Polynomial.fin_prod_schurProduct_eval_ne_zero`,
  `Polynomial.natIterate_schurProduct_natDegree_le`, `Polynomial.coeff_natIterate_schurProduct`,
  `Polynomial.natIterate_schurProduct_eval_ne_zero`.
* **Witnesses and sharpness counterexamples**:
  `Polynomial.schurProduct_witness_quadratic`, `Polynomial.schurProduct_radius_sharp_linear`,
  `Polynomial.schurProduct_radius_sharp`, `Polynomial.schurProduct_degree_sharp`.

## References

* Alexander Barvinok, *Approximating permanents and hafnians*, arXiv:1601.07518 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### 1. The Degree-`n` Schur Product Algebra -/

section SchurAlgebra

/-- Degree-`n` Schur (Hadamard–Szegő) composition product of two complex polynomials:
`∑ k ≤ n, (f.coeff k * g.coeff k / C(n, k)) * X ^ k`. -/
noncomputable def schurProduct (n : ℕ) (f g : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), C (f.coeff k * g.coeff k / (n.choose k : ℂ)) * X ^ k

/-- Definitional unfolding of `Polynomial.schurProduct`. -/
theorem schurProduct_def (n : ℕ) (f g : Polynomial ℂ) :
    schurProduct n f g =
      ∑ k ∈ Finset.range (n + 1), C (f.coeff k * g.coeff k / (n.choose k : ℂ)) * X ^ k := rfl

/-- Closed-form coefficient formula for `Polynomial.schurProduct`. -/
@[simp, grind =]
theorem coeff_schurProduct (n : ℕ) (f g : Polynomial ℂ) (k : ℕ) :
    (schurProduct n f g).coeff k =
      if k ≤ n then f.coeff k * g.coeff k / (n.choose k : ℂ) else 0 := by
  rw [schurProduct_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right hjk.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hkj ↦ ?_
    exact hkn (hkj ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- The degree of `schurProduct n f g` is at most `n`. -/
theorem natDegree_schurProduct_le (n : ℕ) (f g : Polynomial ℂ) :
    (schurProduct n f g).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_schurProduct, ite_eq_right (not_le_of_gt hk)]

/-- Commutativity of `Polynomial.schurProduct`. -/
theorem schurProduct_comm (n : ℕ) (f g : Polynomial ℂ) :
    schurProduct n f g = schurProduct n g f := by
  ext k; simp only [coeff_schurProduct]; split_ifs <;> ring

/-- Associativity of `Polynomial.schurProduct`. -/
theorem schurProduct_assoc (n : ℕ) (f g h : Polynomial ℂ) :
    schurProduct n (schurProduct n f g) h = schurProduct n f (schurProduct n g h) := by
  ext k; simp only [coeff_schurProduct]; split_ifs <;> ring

@[simp]
theorem schurProduct_zero_left (n : ℕ) (g : Polynomial ℂ) :
    schurProduct n 0 g = 0 := by
  ext k; simp

@[simp]
theorem schurProduct_zero_right (n : ℕ) (f : Polynomial ℂ) :
    schurProduct n f 0 = 0 := by
  ext k; simp

theorem schurProduct_add_left (n : ℕ) (f₁ f₂ g : Polynomial ℂ) :
    schurProduct n (f₁ + f₂) g = schurProduct n f₁ g + schurProduct n f₂ g := by
  ext k; simp only [coeff_schurProduct, coeff_add]; split_ifs <;> ring

theorem schurProduct_add_right (n : ℕ) (f g₁ g₂ : Polynomial ℂ) :
    schurProduct n f (g₁ + g₂) = schurProduct n f g₁ + schurProduct n f g₂ := by
  ext k; simp only [coeff_schurProduct, coeff_add]; split_ifs <;> ring

theorem schurProduct_C_mul_left (n : ℕ) (c : ℂ) (f g : Polynomial ℂ) :
    schurProduct n (C c * f) g = C c * schurProduct n f g := by
  ext k; simp only [coeff_schurProduct, coeff_C_mul]; split_ifs <;> ring

theorem schurProduct_C_mul_right (n : ℕ) (c : ℂ) (f g : Polynomial ℂ) :
    schurProduct n f (C c * g) = C c * schurProduct n f g := by
  ext k; simp only [coeff_schurProduct, coeff_C_mul]; split_ifs <;> ring

theorem schurProduct_smul_left (n : ℕ) (c : ℂ) (f g : Polynomial ℂ) :
    schurProduct n (c • f) g = c • schurProduct n f g := by
  rw [smul_eq_C_mul, smul_eq_C_mul, schurProduct_C_mul_left]

theorem schurProduct_smul_right (n : ℕ) (c : ℂ) (f g : Polynomial ℂ) :
    schurProduct n f (c • g) = c • schurProduct n f g := by
  rw [smul_eq_C_mul, smul_eq_C_mul, schurProduct_C_mul_right]

private lemma coeff_comp_C_mul_X (f : Polynomial ℂ) (r : ℂ) (k : ℕ) :
    (f.comp (C r * X)).coeff k = r ^ k * f.coeff k := by
  conv_lhs => rw [f.as_sum_range, sum_comp, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (f.natDegree + 1),
      ((monomial i (f.coeff i)).comp (C r * X)).coeff k =
        if i = k then r ^ k * f.coeff k else 0 := fun i _ ↦ by
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases hik : i = k
    · subst hik; simp [mul_comm]
    · simp [hik, Ne.symm hik]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ ite_eq_right hik)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot), ite_eq_left rfl]
  · have hfk : f.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hfk, mul_zero]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hik ↦ by
      rw [hik] at hi; exact hk (Finset.mem_range.mp hi)

/-- Rescaling `X ↦ r * X` commutes cleanly with `Polynomial.schurProduct`. -/
theorem schurProduct_C_mul_X_pow_comp (n : ℕ) (f g : Polynomial ℂ) (a b : ℂ) :
    schurProduct n (f.comp (C a * X)) (g.comp (C b * X)) =
      (schurProduct n f g).comp (C (a * b) * X) := by
  ext k
  simp only [coeff_schurProduct, coeff_comp_C_mul_X]
  split_ifs <;> ring

theorem schurProduct_comp_C_mul_X_left (n : ℕ) (f g : Polynomial ℂ) (r : ℂ) :
    schurProduct n (f.comp (C r * X)) g = (schurProduct n f g).comp (C r * X) := by
  simpa using schurProduct_C_mul_X_pow_comp n f g r 1

theorem schurProduct_comp_C_mul_X_right (n : ℕ) (f g : Polynomial ℂ) (r : ℂ) :
    schurProduct n f (g.comp (C r * X)) = (schurProduct n f g).comp (C r * X) := by
  simpa using schurProduct_C_mul_X_pow_comp n f g 1 r

private lemma coeff_one_add_C_mul_X_pow (n : ℕ) (α : ℂ) (k : ℕ) :
    ((1 + C α * X) ^ n).coeff k = if k ≤ n then (n.choose k : ℂ) * α ^ k else 0 := by
  have hbin : (1 + C α * X) ^ n =
      ∑ j ∈ Finset.range (n + 1), C ((n.choose j : ℂ) * α ^ j) * X ^ j := by
    rw [add_comm (1 : Polynomial ℂ), add_pow, Finset.sum_congr rfl fun j _ ↦ ?_]
    rw [one_pow, mul_one, mul_pow, ← C_pow, C_mul, ← map_natCast C]
    ring
  rw [hbin, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right hjk.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot), ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hkj ↦ ?_
    exact hkn (hkj ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- `(1 + C α * X) ^ n` acts via rescaling `X ↦ α * X` under `schurProduct n` on polynomials of
degree at most `n`. -/
theorem schurProduct_one_add_C_mul_X_pow {n : ℕ} {f : Polynomial ℂ}
    (hf : f.natDegree ≤ n) (α : ℂ) :
    schurProduct n f ((1 + C α * X) ^ n) = f.comp (C α * X) := by
  ext k
  rw [coeff_schurProduct, coeff_comp_C_mul_X, coeff_one_add_C_mul_X_pow]
  split_ifs with hkn
  · have hch : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    field_simp [hch]
  · have hfk : f.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf (lt_of_not_ge hkn))
    rw [hfk, mul_zero]

/-- `(1 + X) ^ n` is the multiplicative unit for `schurProduct n` on polynomials of degree `≤ n`. -/
theorem schurProduct_one_add_X_pow_right {n : ℕ} {f : Polynomial ℂ} (hf : f.natDegree ≤ n) :
    schurProduct n f ((1 + X) ^ n) = f := by
  have h := schurProduct_one_add_C_mul_X_pow hf 1
  simpa using h

theorem schurProduct_one_add_X_pow_left {n : ℕ} {f : Polynomial ℂ} (hf : f.natDegree ≤ n) :
    schurProduct n ((1 + X) ^ n) f = f := by
  rw [schurProduct_comm]; exact schurProduct_one_add_X_pow_right hf

/-- Self-consistency of binomial powers under `schurProduct n`. -/
theorem schurProduct_one_add_C_mul_X_pow_self (n : ℕ) (α β : ℂ) :
    schurProduct n ((1 + C α * X) ^ n) ((1 + C β * X) ^ n) = (1 + C (α * β) * X) ^ n := by
  have hdeg : ((1 + C α * X) ^ n).natDegree ≤ n := by
    have h1 : (1 + C α * X : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left n h1)
  rw [schurProduct_one_add_C_mul_X_pow hdeg β]
  simp [add_comp, mul_comp, pow_comp, mul_assoc]

end SchurAlgebra

/-! ### 2. Cayley–Möbius Transfer and Multi-Affine Disk Polarization -/

section CayleyPolarization

private noncomputable def cayleyToDisk (w : ℂ) : ℂ :=
  (w - Complex.I) / (w + Complex.I)

private noncomputable def cayleyToUpper (z : ℂ) : ℂ :=
  Complex.I * (1 + z) / (1 - z)

private lemma add_I_ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  linarith

private lemma norm_cayleyToDisk_lt_one_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    ‖cayleyToDisk w‖ < 1 := by
  have hne : w + Complex.I ≠ 0 := add_I_ne_zero_of_im_pos hw
  have hden_pos : 0 < ‖w + Complex.I‖ := norm_pos_iff.mpr hne
  rw [cayleyToDisk, norm_div, div_lt_one hden_pos,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, sub_zero, add_zero]
  nlinarith

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma im_cayleyToUpper_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (cayleyToUpper z).im := by
  have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
  have hnormSq_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  have hnormSq_lt : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have him : (cayleyToUpper z).im = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    rw [cayleyToUpper, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply z, Complex.normSq_apply (1 - z)]
    field_simp [hnormSq_pos.ne']
    ring
  rw [him]
  exact div_pos (sub_pos.mpr hnormSq_lt) hnormSq_pos

private lemma cayleyToUpper_sub_I {z : ℂ} (hz : 1 - z ≠ 0) :
    cayleyToUpper z - Complex.I = (2 * Complex.I / (1 - z)) * z := by
  rw [cayleyToUpper]
  field_simp [hz]
  ring

private lemma cayleyToUpper_add_I {z : ℂ} (hz : 1 - z ≠ 0) :
    cayleyToUpper z + Complex.I = 2 * Complex.I / (1 - z) := by
  rw [cayleyToUpper]
  field_simp [hz]
  ring

private noncomputable def finIndicator (n : ℕ) (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ j ∈ S, Finsupp.single j 1

private lemma finIndicator_apply (n : ℕ) (S : Finset (Fin n)) (j : Fin n) :
    finIndicator n S j = if j ∈ S then 1 else 0 := by
  classical
  unfold finIndicator
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, add_apply, ih]
    by_cases hjk : j = k
    · subst hjk; simp [hk]
    · simp [hjk]

private lemma finIndicator_inj {n : ℕ} {S T : Finset (Fin n)}
    (h : finIndicator n S = finIndicator n T) : S = T := by
  ext j
  have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h
  simp only [finIndicator_apply] at hj
  split_ifs at hj with h1 h2 <;> simp_all

private lemma prod_X_fin_eq_monomial (n : ℕ) (S : Finset (Fin n)) :
    (∏ j ∈ S, MvPolynomial.X j : MvPolynomial (Fin n) ℂ) =
      MvPolynomial.monomial (finIndicator n S) 1 := by
  classical
  unfold finIndicator
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma mapDomain_finIndicator {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (finIndicator n S).mapDomain σ = finIndicator n (S.image σ) := by
  classical
  ext j
  rw [Finsupp.mapDomain_equiv_apply, finIndicator_apply, finIndicator_apply]
  have hmem : σ.symm j ∈ S ↔ j ∈ S.image σ := by
    simp only [Finset.mem_image]
    exact ⟨fun h ↦ ⟨σ.symm j, h, by simp⟩, fun ⟨i, hi, hij⟩ ↦ by subst hij; simpa using hi⟩
  split_ifs with h1 h2 <;> simp_all

private lemma exists_perm_image_eq_of_card_eq {n : ℕ} {S T : Finset (Fin n)}
    (hcard : S.card = T.card) : ∃ σ : Equiv.Perm (Fin n), S.image σ = T := by
  have h1 : Fintype.card {j : Fin n // j ∈ S} = Fintype.card {j : Fin n // j ∈ T} := by
    simpa [Fintype.card_coe] using hcard
  have h2 : Fintype.card {j : Fin n // j ∉ S} = Fintype.card {j : Fin n // j ∉ T} := by
    have hs : Fintype.card {j : Fin n // j ∉ S} = (Sᶜ : Finset (Fin n)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Finset.mem_compl).symm)
    have ht : Fintype.card {j : Fin n // j ∉ T} = (Tᶜ : Finset (Fin n)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Finset.mem_compl).symm)
    rw [hs, ht, Finset.card_compl, Finset.card_compl, hcard]
  let e₁ : {j : Fin n // j ∈ S} ≃ {j : Fin n // j ∈ T} := Fintype.equivOfCardEq h1
  let e₂ : {j : Fin n // j ∉ S} ≃ {j : Fin n // j ∉ T} := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, ?_⟩
  ext j
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hσ : σ i = (e₁ ⟨i, hi⟩ : Fin n) := by
      simp [σ, Equiv.sumCompl, hi]
    rw [hσ]
    exact (e₁ ⟨i, hi⟩).property
  · intro hj
    refine ⟨(e₁.symm ⟨j, hj⟩ : Fin n), (e₁.symm ⟨j, hj⟩).property, ?_⟩
    have hi := (e₁.symm ⟨j, hj⟩).property
    have hσ : σ (e₁.symm ⟨j, hj⟩ : Fin n) = (e₁ ⟨(e₁.symm ⟨j, hj⟩ : Fin n), hi⟩ : Fin n) := by
      simp [σ, Equiv.sumCompl, hi]
    rw [hσ]
    simp

private lemma eq_zero_of_isSymmetric_of_degreeOf_le_one_of_eval_diag {n : ℕ}
    {D : MvPolynomial (Fin n) ℂ}
    (hDsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ D = D)
    (hDdeg : ∀ j : Fin n, D.degreeOf j ≤ 1)
    (hdiag : ∀ w : ℂ, MvPolynomial.eval (fun _ ↦ w) D = 0) :
    D = 0 := by
  classical
  let S₀ : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
  have hS₀_card : ∀ k ≤ n, (S₀ k).card = k := fun k hk ↦ by
    have hsub : S₀ k = (Finset.range k).attach.map
        ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le (Finset.mem_range.mp i.property) hk⟩,
          fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext j
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hj ↦ ⟨j.val, Finset.mem_range.mpr hj, rfl⟩,
        fun ⟨i, hi, hij⟩ ↦ by subst hij; exact Finset.mem_range.mp hi⟩
    rw [hsub, Finset.card_map, Finset.card_attach, Finset.card_range]
  let c : ℕ → ℂ := fun k ↦ D.coeff (finIndicator n (S₀ k))
  have hcoeff_S : ∀ S : Finset (Fin n), D.coeff (finIndicator n S) = c S.card := fun S ↦ by
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    obtain ⟨σ, hσ⟩ := exists_perm_image_eq_of_card_eq (hS₀_card S.card hle)
    have h1 := congrArg (fun Q : MvPolynomial (Fin n) ℂ ↦ Q.coeff (finIndicator n S)) (hDsym σ)
    conv_lhs at h1 =>
      rw [← hσ, ← mapDomain_finIndicator, MvPolynomial.coeff_rename_mapDomain _ σ.injective]
    exact h1.symm
  have hD_eq : D = ∑ k ∈ Finset.range (n + 1),
      MvPolynomial.C (c k) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∏ j ∈ S, MvPolynomial.X j := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum, prod_X_fin_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases hall : ∀ j : Fin n, m j ≤ 1
    · set S : Finset (Fin n) := Finset.univ.filter fun j ↦ m j = 1
      have hm_eq : finIndicator n S = m := by
        ext j
        rw [finIndicator_apply]
        have hj := hall j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> omega
      have hcard_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      rw [← hm_eq, hcoeff_S S]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            if finIndicator n S = finIndicator n T then c k else 0) =
          if k = S.card then c (S.card) else 0 := fun k _ ↦ by
        by_cases hk : k = S.card
        · subst hk
          have hcongr : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard S.card,
              (if finIndicator n S = finIndicator n T then c S.card else 0) =
              if T = S then c S.card else 0 := fun T _ ↦ by
            by_cases hTS : T = S
            · subst hTS; simp
            · have hne : finIndicator n S ≠ finIndicator n T :=
                fun h ↦ hTS (finIndicator_inj h).symm
              simp [hne, hTS]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩), ite_eq_left rfl]
        · rw [ite_eq_right hk]
          refine Finset.sum_eq_zero fun T hT ↦ ite_eq_right fun heq ↦ hk ?_
          rw [← (Finset.mem_powersetCard.mp hT).2, finIndicator_inj heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_le))]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hm0 : D.coeff m = 0 := by
        by_contra hne
        have := (MvPolynomial.monomial_le_degreeOf j₀
          (MvPolynomial.mem_support_iff.mpr hne)).trans (hDdeg j₀)
        omega
      rw [hm0]
      refine (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun T _ ↦
        ite_eq_right fun heq ↦ ?_).symm
      have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j₀) heq
      rw [finIndicator_apply] at hj
      split_ifs at hj <;> omega
  let q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (n + 1), C (c k * (n.choose k : ℂ)) * X ^ k
  have hq_eval : ∀ w : ℂ, q.eval w = 0 := fun w ↦ by
    have h0 := hdiag w
    rw [hD_eq, map_sum] at h0
    have heval : q.eval w = MvPolynomial.eval (fun _ ↦ w)
        (∑ k ∈ Finset.range (n + 1), MvPolynomial.C (c k) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, MvPolynomial.X j) := by
      rw [eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, MvPolynomial.eval_C, map_sum]
      have hprod : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          MvPolynomial.eval (fun _ : Fin n ↦ w)
            (∏ j ∈ S, MvPolynomial.X j : MvPolynomial (Fin n) ℂ) = w ^ k := fun S hS ↦ by
        rw [map_prod]; simp [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [heval]
    simpa [map_sum] using h0
  have hq_zero : q = 0 := Polynomial.funext fun r ↦ by simpa using hq_eval r
  have hc_zero : ∀ k ≤ n, c k = 0 := fun k hk ↦ by
    have hcoeff : q.coeff k = 0 := by rw [hq_zero, coeff_zero]
    rw [finsetSum_coeff] at hcoeff
    simp_rw [coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right hjk.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot),
      ite_eq_left rfl] at hcoeff
    have hch : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    exact (mul_eq_zero.mp hcoeff).resolve_right hch
  rw [hD_eq]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [hc_zero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), map_zero, zero_mul]

private lemma eq_of_isSymmetric_of_degreeOf_le_one_of_eval_diag {n : ℕ}
    {A B : MvPolynomial (Fin n) ℂ}
    (hAsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ A = A)
    (hBsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ B = B)
    (hAdeg : ∀ j : Fin n, A.degreeOf j ≤ 1)
    (hBdeg : ∀ j : Fin n, B.degreeOf j ≤ 1)
    (hdiag : ∀ w : ℂ, MvPolynomial.eval (fun _ ↦ w) A = MvPolynomial.eval (fun _ ↦ w) B) :
    A = B := by
  refine sub_eq_zero.mp (eq_zero_of_isSymmetric_of_degreeOf_le_one_of_eval_diag ?_ ?_ ?_)
  · intro σ; rw [map_sub, hAsym σ, hBsym σ]
  · intro j; exact (MvPolynomial.degreeOf_sub_le j A B).trans (max_le (hAdeg j) (hBdeg j))
  · intro w; rw [map_sub, hdiag w, sub_self]

/-- **Multi-affine unit-polydisc polarization lemma (Szegő–Grace form)**:
if `f : Polynomial ℂ` has `f.natDegree ≤ n` and no zeros in the closed unit disk `{z | ‖z‖ ≤ 1}`,
then its multi-affine polarization `∑ k ≤ n, (f.coeff k / C(n, k)) * e_k(z_0, ..., z_{n-1})` does
not vanish on the open unit polydisc `{z | ∀ j, ‖z j‖ < 1}`. -/
theorem schurProduct_multiAffine_eval_ne_zero {n : ℕ} {f : Polynomial ℂ}
    (hf_deg : f.natDegree ≤ n) (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → f.eval z ≠ 0)
    {z : Fin n → ℂ} (hz : ∀ j : Fin n, ‖z j‖ < 1) :
    ∑ k ∈ Finset.range (n + 1),
      (f.coeff k / (n.choose k : ℂ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, z j ≠ 0 := by
  classical
  let P : MvPolynomial (Option Empty) ℂ :=
    ∑ k ∈ Finset.range (n + 1),
      MvPolynomial.C (f.coeff k) *
        (MvPolynomial.X none - MvPolynomial.C Complex.I) ^ k *
        (MvPolynomial.X none + MvPolynomial.C Complex.I) ^ (n - k)
  have hP_deg : P.degreeOf none ≤ n := by
    refine (MvPolynomial.degreeOf_sum_le none _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : (MvPolynomial.X (none : Option Empty) - MvPolynomial.C Complex.I :
        MvPolynomial (Option Empty) ℂ).degreeOf none ≤ 1 :=
      (MvPolynomial.degreeOf_sub_le none _ _).trans
        (max_le (by rw [MvPolynomial.degreeOf_X_self]) (by simp))
    have hadd : (MvPolynomial.X (none : Option Empty) + MvPolynomial.C Complex.I :
        MvPolynomial (Option Empty) ℂ).degreeOf none ≤ 1 :=
      (MvPolynomial.degreeOf_add_le none _ _).trans
        (max_le (by rw [MvPolynomial.degreeOf_X_self]) (by simp))
    have h1 : (MvPolynomial.C (f.coeff k) *
        (MvPolynomial.X none - MvPolynomial.C Complex.I) ^ k).degreeOf none ≤ k :=
      (MvPolynomial.degreeOf_mul_le none _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add]
        exact (MvPolynomial.degreeOf_pow_le none _ _).trans
          (by simpa using Nat.mul_le_mul_left k hsub))
    have h2 : ((MvPolynomial.X (none : Option Empty) + MvPolynomial.C Complex.I :
        MvPolynomial (Option Empty) ℂ) ^ (n - k)).degreeOf none ≤ n - k :=
      (MvPolynomial.degreeOf_pow_le none _ _).trans
        (by simpa using Nat.mul_le_mul_left (n - k) hadd)
    exact (MvPolynomial.degreeOf_mul_le none _ _).trans (by omega)
  have hP_eval : ∀ w : Option Empty → ℂ,
      MvPolynomial.eval w P =
        ∑ k ∈ Finset.range (n + 1),
          f.coeff k * (w none - Complex.I) ^ k * (w none + Complex.I) ^ (n - k) := fun w ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [map_mul, map_pow, map_sub, map_add]
  have hP_stab : P.IsHalfPlaneStable := by
    refine MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun w hw ↦ ?_
    have hw_im : 0 < (w none).im := hw none
    have hden : w none + Complex.I ≠ 0 := add_I_ne_zero_of_im_pos hw_im
    have hpow_eq : ∀ k ∈ Finset.range (n + 1),
        f.coeff k * (w none - Complex.I) ^ k * (w none + Complex.I) ^ (n - k) =
          (w none + Complex.I) ^ n * (f.coeff k * cayleyToDisk (w none) ^ k) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [cayleyToDisk, div_pow]
      have hn : (w none + Complex.I) ^ n =
          (w none + Complex.I) ^ k * (w none + Complex.I) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
      rw [hn]
      field_simp [pow_ne_zero k hden]
    rw [hP_eval w, Finset.sum_congr rfl hpow_eq, ← Finset.mul_sum,
      ← eval_eq_sum_range' (Nat.lt_succ_of_le hf_deg)]
    exact mul_ne_zero (pow_ne_zero n hden)
      (hf _ (norm_cayleyToDisk_lt_one_of_im_pos hw_im).le)
  let Q := MvPolynomial.symmPolarize n P
  have hQ_stab : Q.IsHalfPlaneStable := hP_stab.symmPolarize hP_deg
  let e : Empty ⊕ Fin n ≃ Fin n := Equiv.emptySum Empty (Fin n)
  let A : MvPolynomial (Fin n) ℂ := MvPolynomial.rename e Q
  have hA_stab : A.IsHalfPlaneStable := hQ_stab.rename e
  have hQ_sym : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.rename (Sum.map id σ) Q = Q := fun σ ↦ by
    ext m
    let τ : Equiv.Perm (Empty ⊕ Fin n) := Equiv.sumCongr (Equiv.refl Empty) σ
    have hτ : (Sum.map id σ : Empty ⊕ Fin n → Empty ⊕ Fin n) = τ := rfl
    have hid : MvPolynomial.rename τ.symm (MvPolynomial.rename τ Q) = Q := by
      simp [MvPolynomial.rename_rename]
    have hcoeff_ren : (MvPolynomial.rename (Sum.map id σ) Q).coeff m =
        Q.coeff (m.mapDomain τ.symm) := by
      rw [hτ]
      conv_rhs => rw [← hid, MvPolynomial.coeff_rename_mapDomain _ τ.symm.injective]
    rw [hcoeff_ren, MvPolynomial.coeff_symmPolarize, MvPolynomial.coeff_symmPolarize]
    have hmap_inr : ∀ j : Fin n, (m.mapDomain τ.symm) (Sum.inr j) = m (Sum.inr (σ j)) := fun j ↦ by
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
    have hall_iff : (∀ j : Fin n, (m.mapDomain τ.symm) (Sum.inr j) ≤ 1) ↔
        ∀ j : Fin n, m (Sum.inr j) ≤ 1 := by
      simp_rw [hmap_inr]
      exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩
    have hcol_eq :
        (m.mapDomain τ.symm).mapDomain (Sum.elim Option.some (fun _ ↦ none)) =
          m.mapDomain (Sum.elim Option.some (fun _ ↦ none)) := by
      refine Finsupp.ext fun o ↦ ?_
      rcases o with _ | i
      · rw [← Finsupp.mapDomain_comp]
        have hcomp : Sum.elim Option.some (fun _ : Fin n ↦ (none : Option Empty)) ∘ ⇑τ.symm =
            Sum.elim Option.some (fun _ : Fin n ↦ none) := by
          ext (i | j) <;> [exact Empty.elim i; rfl]
        rw [hcomp]
      · exact Empty.elim i
    have hsum_eq : ∑ j : Fin n, (m.mapDomain τ.symm) (Sum.inr j) =
        ∑ j : Fin n, m (Sum.inr j) := by
      simp_rw [hmap_inr]
      exact Equiv.sum_comp σ (fun j ↦ m (Sum.inr j))
    by_cases hall : ∀ j : Fin n, m (Sum.inr j) ≤ 1
    · rw [ite_eq_left (hall_iff.mpr hall), ite_eq_left hall, hsum_eq, hcol_eq]
    · rw [ite_eq_right (mt hall_iff.mp hall), ite_eq_right hall]
  have hA_sym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ A = A := fun σ ↦ by
    dsimp [A]
    rw [MvPolynomial.rename_rename]
    have hcomp : σ ∘ e = e ∘ Sum.map id σ := by ext (i | j) <;> [exact Empty.elim i; rfl]
    rw [hcomp, ← MvPolynomial.rename_rename, hQ_sym σ]
  have hA_deg : ∀ j : Fin n, A.degreeOf j ≤ 1 := fun j ↦ by
    dsimp [A]
    refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp
      (by rwa [MvPolynomial.support_rename_of_injective e.injective] at hm)
    have hse : e.symm j = Sum.inr j := rfl
    rw [Finsupp.mapDomain_equiv_apply, hse]
    exact (MvPolynomial.monomial_le_degreeOf (Sum.inr j) hs).trans
      (MvPolynomial.degreeOf_symmPolarize_inr_le n P j)
  let B : MvPolynomial (Fin n) ℂ :=
    ∑ k ∈ Finset.range (n + 1),
      MvPolynomial.C (f.coeff k / (n.choose k : ℂ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∏ j ∈ S, (MvPolynomial.X j - MvPolynomial.C Complex.I)) *
            (∏ j ∈ Sᶜ, (MvPolynomial.X j + MvPolynomial.C Complex.I))
  have hB_sym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ B = B := fun σ ↦ by
    dsimp [B]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, MvPolynomial.rename_C, map_sum]
    congr 1
    let φ : Finset (Fin n) ≃ Finset (Fin n) :=
      ⟨Finset.map σ.toEmbedding, Finset.map σ.symm.toEmbedding,
        fun S ↦ by ext j; simp, fun S ↦ by ext j; simp⟩
    have hφ : ∀ S : Finset (Fin n), φ S = S.map σ.toEmbedding := fun _ ↦ rfl
    refine Finset.sum_equiv φ (fun S ↦ by simp [hφ]) fun S _ ↦ ?_
    rw [map_mul, map_prod, map_prod, hφ]
    have hcompl : (S.map σ.toEmbedding)ᶜ = (Sᶜ).map σ.toEmbedding := by
      ext j
      simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hj
        exact ⟨σ.symm j, fun hs ↦ hj ⟨σ.symm j, hs, by simp⟩, by simp⟩
      · rintro ⟨i, hi, rfl⟩ ⟨i', hi', hii'⟩
        exact hi ((σ.injective hii') ▸ hi')
    rw [hcompl]
    have h1 : ∏ j ∈ S, MvPolynomial.rename σ (MvPolynomial.X j - MvPolynomial.C Complex.I) =
        ∏ j ∈ S.map σ.toEmbedding, (MvPolynomial.X j - MvPolynomial.C Complex.I) := by
      rw [Finset.prod_map]
      simp only [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C, Equiv.coe_toEmbedding]
    have h2 : ∏ j ∈ Sᶜ, MvPolynomial.rename σ (MvPolynomial.X j + MvPolynomial.C Complex.I) =
        ∏ j ∈ (Sᶜ).map σ.toEmbedding, (MvPolynomial.X j + MvPolynomial.C Complex.I) := by
      rw [Finset.prod_map]
      simp only [map_add, MvPolynomial.rename_X, MvPolynomial.rename_C, Equiv.coe_toEmbedding]
    rw [h1, h2]
  have hB_deg : ∀ j : Fin n, B.degreeOf j ≤ 1 := fun j ↦ by
    dsimp [B]
    refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    have hdeg_notMem : ∀ (T : Finset (Fin n)) (c : ℂ), j ∉ T →
        (∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.C c) : MvPolynomial (Fin n) ℂ).degreeOf j =
          0 := fun T c hjT ↦ by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le j T _).trans ?_)
      refine Nat.le_zero.mpr (Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero ?_)
      have hij : i ≠ j := fun h ↦ hjT (h ▸ hi)
      exact (MvPolynomial.degreeOf_add_le j _ _).trans
        (max_le (by rw [MvPolynomial.degreeOf_X_of_ne hij.symm]) (by simp))
    have hdeg_mem : ∀ (T : Finset (Fin n)) (c : ℂ), j ∈ T →
        (∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.C c) : MvPolynomial (Fin n) ℂ).degreeOf j ≤
          1 := fun T c hjT ↦ by
      rw [← Finset.mul_prod_erase T _ hjT]
      refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
      have h1 : (MvPolynomial.X j + MvPolynomial.C c : MvPolynomial (Fin n) ℂ).degreeOf j ≤ 1 :=
        (MvPolynomial.degreeOf_add_le j _ _).trans
          (max_le (by rw [MvPolynomial.degreeOf_X_self]) (by simp))
      have h2 := hdeg_notMem (T.erase j) c (Finset.notMem_erase j T)
      omega
    refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    simp_rw [sub_eq_add_neg, ← MvPolynomial.C_neg]
    by_cases hjS : j ∈ S
    · have h1 := hdeg_mem S (-Complex.I) hjS
      have h2 := hdeg_notMem Sᶜ Complex.I (Finset.notMem_compl.mpr hjS)
      omega
    · have h1 := hdeg_notMem S (-Complex.I) hjS
      have h2 := hdeg_mem Sᶜ Complex.I (Finset.mem_compl.mpr hjS)
      omega
  have hdiag : ∀ w : ℂ, MvPolynomial.eval (fun _ ↦ w) A = MvPolynomial.eval (fun _ ↦ w) B := by
    intro w
    have hAe : MvPolynomial.eval (fun _ ↦ w) A =
        MvPolynomial.eval (Sum.elim Empty.elim (fun _ ↦ w)) Q := by
      dsimp [A]
      rw [MvPolynomial.eval_rename]
      have hfun : (fun _ : Fin n ↦ w) ∘ ⇑e = Sum.elim Empty.elim (fun _ ↦ w) := by
        ext x
        rcases x with i | j
        · exact Empty.elim i
        · rfl
      rw [hfun]
    rw [hAe, MvPolynomial.eval_symmPolarize_diag hP_deg Empty.elim w, hP_eval]
    dsimp [B]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, MvPolynomial.eval_C, map_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        MvPolynomial.eval (fun _ : Fin n ↦ w)
          ((∏ j ∈ S, (MvPolynomial.X j - MvPolynomial.C Complex.I)) *
            (∏ j ∈ Sᶜ, (MvPolynomial.X j + MvPolynomial.C Complex.I))) =
          (w - Complex.I) ^ k * (w + Complex.I) ^ (n - k) := fun S hS ↦ by
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hScc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hSc]
      simp [map_mul, map_prod, hSc, hScc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hch : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    field_simp [hch]
  have hAB : A = B := eq_of_isSymmetric_of_degreeOf_le_one_of_eval_diag hA_sym hB_sym hA_deg hB_deg
    hdiag
  have hB_stab : B.IsHalfPlaneStable := hAB ▸ hA_stab
  let w : Fin n → ℂ := fun j ↦ cayleyToUpper (z j)
  have hw_im : ∀ j : Fin n, 0 < (w j).im := fun j ↦ im_cayleyToUpper_pos_of_norm_lt_one (hz j)
  have hw_ne : MvPolynomial.eval w B ≠ 0 := hB_stab.eval_ne_zero hw_im
  let α : Fin n → ℂ := fun j ↦ 2 * Complex.I / (1 - z j)
  have hα_ne : ∀ j : Fin n, α j ≠ 0 := fun j ↦
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (one_sub_ne_zero_of_norm_lt_one (hz j))
  have hB_eval : MvPolynomial.eval w B = (∏ j : Fin n, α j) *
      ∑ k ∈ Finset.range (n + 1),
        (f.coeff k / (n.choose k : ℂ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, z j := by
    dsimp [B]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, map_sum, mul_left_comm (∏ j : Fin n, α j)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, map_prod, map_prod]
    have h1 : ∏ j ∈ S, (MvPolynomial.eval w (MvPolynomial.X j - MvPolynomial.C Complex.I)) =
        (∏ j ∈ S, α j) * ∏ j ∈ S, z j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [w, α, cayleyToUpper_sub_I (one_sub_ne_zero_of_norm_lt_one (hz j))]
    have h2 : ∏ j ∈ Sᶜ, (MvPolynomial.eval w (MvPolynomial.X j + MvPolynomial.C Complex.I)) =
        ∏ j ∈ Sᶜ, α j := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [w, α, cayleyToUpper_add_I (one_sub_ne_zero_of_norm_lt_one (hz j))]
    rw [h1, h2, ← Finset.prod_mul_prod_compl S α]
    ring
  rw [hB_eval] at hw_ne
  exact right_ne_zero_of_mul hw_ne

end CayleyPolarization

/-! ### 3. Szegő's Schur Product Theorem and Iterated Products -/

section SzegoSchurTheorem

private lemma prod_one_sub_C_mul_X_eq {n : ℕ} (u : Fin n → ℂ) :
    (∏ j : Fin n, (1 - C (u j) * X)) =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℂ) ^ k * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, u j) *
          X ^ k := by
  have h1 : ∀ j : Fin n, (1 - C (u j) * X : Polynomial ℂ) = 1 + C (-u j) * X := fun j ↦ by
    rw [map_neg, neg_mul, sub_eq_add_neg]
  simp_rw [h1]
  rw [Finset.prod_one_add]
  have hterm : ∀ S : Finset (Fin n),
      (∏ j ∈ S, (C (-u j) * X : Polynomial ℂ)) =
        C ((-1 : ℂ) ^ S.card * ∏ j ∈ S, u j) * X ^ S.card := fun S ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_neg]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := Finset.card) (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilter : (Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilter]
  have hcard_eq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      C ((-1 : ℂ) ^ S.card * ∏ j ∈ S, u j) * X ^ S.card =
        C ((-1 : ℂ) ^ k * ∏ j ∈ S, u j) * X ^ k := fun S hS ↦ by
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hcard_eq, ← Finset.sum_mul]
  congr 1
  rw [map_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by rw [map_mul]

private lemma coeff_prod_one_sub_C_mul_X {n : ℕ} (u : Fin n → ℂ) {k : ℕ} (hk : k ≤ n) :
    (∏ j : Fin n, (1 - C (u j) * X)).coeff k =
      (-1 : ℂ) ^ k * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, u j := by
  rw [prod_one_sub_C_mul_X_eq, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right hjk.symm)
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot), ite_eq_left rfl]

/-- **Szegő's Schur product theorem on the closed unit disk**: if `f, g : Polynomial ℂ` have
degree at most `n` and neither has a zero in `{z : ℂ | ‖z‖ ≤ 1}`, then `schurProduct n f g` has
no zero in `{w : ℂ | ‖w‖ ≤ 1}`. -/
theorem schurProduct_eval_ne_zero_unit {n : ℕ} {f g : Polynomial ℂ}
    (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ n)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → f.eval z ≠ 0) (hg : ∀ z : ℂ, ‖z‖ ≤ 1 → g.eval z ≠ 0) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → (schurProduct n f g).eval w ≠ 0 := by
  intro w hw
  have hg0 : g.eval 0 ≠ 0 := hg 0 (by simp)
  have hg_ne : g ≠ 0 := fun h ↦ hg0 (by simp [h])
  have hsplit := IsAlgClosed.splits g
  have hcard : Multiset.card g.roots = g.natDegree := hsplit.natDegree_eq_card_roots.symm
  let m : ℕ := g.natDegree
  let rlist : List ℂ := g.roots.toList
  have hrlist_len : rlist.length = m := by simp [rlist, m, hcard]
  let ρ : Fin m → ℂ := fun i ↦ rlist[Fin.cast hrlist_len.symm i]
  have hρ_list : List.ofFn ρ = rlist := by
    refine List.ext_get (by simp [hrlist_len]) fun i hi1 hi2 ↦ by simp [ρ]
  have hprod_roots : (g.roots.map fun r ↦ X - C r).prod = ∏ i : Fin m, (X - C (ρ i)) := by
    have hmset : (g.roots : Multiset ℂ) = ↑rlist := (Multiset.coe_toList g.roots).symm
    conv_lhs => rw [hmset, ← hρ_list]
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  have hg_fac_m : g = C g.leadingCoeff * ∏ i : Fin m, (X - C (ρ i)) := by
    rw [← hprod_roots]; exact hsplit.eq_prod_roots
  have hρ_norm : ∀ i : Fin m, 1 < ‖ρ i‖ := fun i ↦ by
    have hmem : ρ i ∈ g.roots := by
      have hmem_l : ρ i ∈ rlist := by
        rw [← hρ_list]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact Multiset.mem_toList.mp hmem_l
    by_contra hle
    push Not at hle
    exact hg (ρ i) hle (isRoot_of_mem_roots hmem)
  have hρ_ne : ∀ i : Fin m, ρ i ≠ 0 := fun i h0 ↦ by
    have := hρ_norm i
    rw [h0, norm_zero] at this
    linarith
  have hfac_rw : ∀ i : Fin m, (X - C (ρ i) : Polynomial ℂ) =
      C (-ρ i) * (1 - C ((ρ i)⁻¹) * X) := fun i ↦ by
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    have hinv : (-ρ i) * (ρ i)⁻¹ = -1 := by field_simp [hρ_ne i]
    simp [hinv]
    ring
  have hg_fac_m' : g = C (g.leadingCoeff * ∏ i : Fin m, -ρ i) *
      ∏ i : Fin m, (1 - C ((ρ i)⁻¹) * X) := by
    conv_lhs =>
      rw [hg_fac_m, Finset.prod_congr rfl fun i _ ↦ hfac_rw i, Finset.prod_mul_distrib,
        ← map_prod, ← mul_assoc, ← C_mul]
  have heval0 : g.eval 0 = g.leadingCoeff * ∏ i : Fin m, -ρ i := by
    have h0 := congrArg (eval 0) hg_fac_m'
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X, mul_zero, sub_zero,
      Finset.prod_const_one, mul_one] at h0
    exact h0
  let u : Fin n → ℂ := fun j ↦ if h : (j : ℕ) < m then (ρ ⟨j, h⟩)⁻¹ else 0
  have hu_norm : ∀ j : Fin n, ‖u j‖ < 1 := fun j ↦ by
    dsimp [u]
    split_ifs with hjm
    · rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (hρ_norm ⟨j, hjm⟩)
    · simp
  have hprod_eq : ∏ j : Fin n, (1 - C (u j) * X) = ∏ i : Fin m, (1 - C ((ρ i)⁻¹) * X) := by
    let ι_emb : Fin m ↪ Fin n :=
      ⟨Fin.castLE hg_deg, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have h1 : ∏ i : Fin m, (1 - C ((ρ i)⁻¹) * X) =
        ∏ j ∈ Finset.univ.map ι_emb, (1 - C (u j) * X) := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (ι_emb i : ℕ) < m := i.isLt
      have hval : (⟨(ι_emb i : ℕ), hi⟩ : Fin m) = i := Fin.ext rfl
      simp only [u, dite_eq_left hi, hval]
    rw [h1, ← Finset.prod_mul_prod_compl (Finset.univ.map ι_emb) (fun j ↦ 1 - C (u j) * X)]
    have hcomp1 : ∏ j ∈ (Finset.univ.map ι_emb)ᶜ, (1 - C (u j) * X) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjnot : ¬ (j : ℕ) < m := fun hjm ↦ by
        rw [Finset.mem_compl, Finset.mem_map] at hj
        exact hj ⟨⟨j, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [u, hjnot]
    rw [hcomp1, mul_one]
  have hg_fac_n : g = C (g.eval 0) * ∏ j : Fin n, (1 - C (u j) * X) := by
    conv_lhs => rw [hg_fac_m']
    rw [← heval0, hprod_eq]
  have hg_coeff : ∀ k ≤ n, g.coeff k = g.eval 0 * (-1 : ℂ) ^ k *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, u j := fun k hk ↦ by
    conv_lhs => rw [hg_fac_n]
    rw [coeff_C_mul, coeff_prod_one_sub_C_mul_X u hk, mul_assoc]
  let z : Fin n → ℂ := fun j ↦ -w * u j
  have hz_norm : ∀ j : Fin n, ‖z j‖ < 1 := fun j ↦ by
    calc ‖-w * u j‖ = ‖w‖ * ‖u j‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖u j‖ := mul_le_of_le_one_left (norm_nonneg (u j)) hw
      _ < 1 := hu_norm j
  have hma := schurProduct_multiAffine_eval_ne_zero hf_deg hf hz_norm
  have hschur_eval : (schurProduct n f g).eval w = g.eval 0 *
      ∑ k ∈ Finset.range (n + 1),
        (f.coeff k / (n.choose k : ℂ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, z j := by
    rw [schurProduct_def, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_mul, eval_C, eval_pow, eval_X, hg_coeff k hkn]
    have hprod_z : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∏ j ∈ S, z j = (-1 : ℂ) ^ k * w ^ k * ∏ j ∈ S, u j := fun S hS ↦ by
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hzw : ∀ j ∈ S, z j = (-1 * w) * u j := fun j _ ↦ by ring
      rw [Finset.prod_congr rfl hzw, Finset.prod_mul_distrib, Finset.prod_const, hSc, mul_pow]
    rw [Finset.sum_congr rfl hprod_z, ← Finset.mul_sum]
    ring
  rw [hschur_eval]
  exact mul_ne_zero hg0 hma

/-- **Szegő's Schur product theorem**:
if `f, g : Polynomial ℂ` have degree at most `n`, `0 < r₁`, `0 < r₂`, `f` has no zeros on
`{z : ℂ | ‖z‖ ≤ r₁}`, and `g` has no zeros on `{z : ℂ | ‖z‖ ≤ r₂}`, then `schurProduct n f g`
has no zeros on `{w : ℂ | ‖w‖ ≤ r₁ * r₂}`. -/
theorem schurProduct_eval_ne_zero {n : ℕ} {f g : Polynomial ℂ} {r₁ r₂ : ℝ}
    (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ n)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r₁ → f.eval z ≠ 0)
    (hg : ∀ z : ℂ, ‖z‖ ≤ r₂ → g.eval z ≠ 0) :
    ∀ w : ℂ, ‖w‖ ≤ r₁ * r₂ → (schurProduct n f g).eval w ≠ 0 := by
  intro w hw
  let f₁ : Polynomial ℂ := f.comp (C (r₁ : ℂ) * X)
  let g₁ : Polynomial ℂ := g.comp (C (r₂ : ℂ) * X)
  have hf₁_deg : f₁.natDegree ≤ n := by
    refine le_trans natDegree_comp_le ?_
    have hlin : (C (r₁ : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hf_deg)
  have hg₁_deg : g₁.natDegree ≤ n := by
    refine le_trans natDegree_comp_le ?_
    have hlin : (C (r₂ : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hg_deg)
  have hf₁ : ∀ z : ℂ, ‖z‖ ≤ 1 → f₁.eval z ≠ 0 := fun z hz ↦ by
    rw [eval_comp, eval_mul, eval_C, eval_X]
    refine hf _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    exact mul_le_of_le_one_right hr₁.le hz
  have hg₁ : ∀ z : ℂ, ‖z‖ ≤ 1 → g₁.eval z ≠ 0 := fun z hz ↦ by
    rw [eval_comp, eval_mul, eval_C, eval_X]
    refine hg _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
    exact mul_le_of_le_one_right hr₂.le hz
  let w₁ : ℂ := w / ((r₁ * r₂ : ℝ) : ℂ)
  have hr₁₂ : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  have hw₁ : ‖w₁‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₁₂.le]
    exact (div_le_one hr₁₂).mpr hw
  have hunit := schurProduct_eval_ne_zero_unit hf₁_deg hg₁_deg hf₁ hg₁ w₁ hw₁
  have hcomp : (schurProduct n f₁ g₁).eval w₁ = (schurProduct n f g).eval w := by
    dsimp [f₁, g₁, w₁]
    rw [schurProduct_C_mul_X_pow_comp, eval_comp, eval_mul, eval_C, eval_X]
    have hne₁ : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hne₂ : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
    have hmul : (r₁ : ℂ) * (r₂ : ℂ) * (w / ((r₁ * r₂ : ℝ) : ℂ)) = w := by
      push_cast; field_simp [hne₁, hne₂]
    rw [hmul]
  rwa [← hcomp]

/-- Degree bound for a `List.foldl` of Schur products. -/
theorem list_foldl_schurProduct_natDegree_le {n : ℕ} {f : Polynomial ℂ}
    (hf_deg : f.natDegree ≤ n) (gs : List (Polynomial ℂ)) :
    (gs.foldl (schurProduct n) f).natDegree ≤ n := by
  induction gs generalizing f with
  | nil => exact hf_deg
  | cons g gs ih =>
    rw [List.foldl_cons]
    exact ih (natDegree_schurProduct_le n f g)

/-- Closed-form coefficient formula for a `List.foldl` of Schur products. -/
theorem coeff_list_foldl_schurProduct (n : ℕ) (f : Polynomial ℂ) (gs : List (Polynomial ℂ))
    {k : ℕ} (hk : k ≤ n) :
    (gs.foldl (schurProduct n) f).coeff k =
      f.coeff k * (gs.map fun g ↦ g.coeff k).prod / (n.choose k : ℂ) ^ gs.length := by
  induction gs generalizing f with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih, coeff_schurProduct, ite_eq_left hk, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring

/-- **Iterated Szegő theorem for lists**: folding `schurProduct n` over a list of polynomials of
degree at most `n`, zero-free on closed disks of radii `rs`, preserves `natDegree ≤ n` and
nonvanishing on the closed disk of radius `r₀ * rs.prod`. -/
theorem list_foldl_schurProduct_eval_ne_zero {n : ℕ} {f : Polynomial ℂ} {r₀ : ℝ}
    {gs : List (Polynomial ℂ)} {rs : List ℝ}
    (hf_deg : f.natDegree ≤ n) (hr₀ : 0 < r₀)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r₀ → f.eval z ≠ 0)
    (hgr : List.Forall₂ (fun g r ↦ g.natDegree ≤ n ∧ 0 < r ∧
      (∀ z : ℂ, ‖z‖ ≤ r → g.eval z ≠ 0)) gs rs) :
    (gs.foldl (schurProduct n) f).natDegree ≤ n ∧
      ∀ w : ℂ, ‖w‖ ≤ r₀ * rs.prod → (gs.foldl (schurProduct n) f).eval w ≠ 0 := by
  induction hgr generalizing f r₀ with
  | nil => simpa using ⟨hf_deg, hf⟩
  | @cons g r gs rs hg _ ih =>
    rcases hg with ⟨hg_deg, hr, hgz⟩
    rw [List.foldl_cons, List.prod_cons]
    have hstep := ih (natDegree_schurProduct_le n f g) (mul_pos hr₀ hr)
      (schurProduct_eval_ne_zero hf_deg hg_deg hr₀ hr hf hgz)
    simpa [mul_assoc] using hstep

/-- Closed-form coefficient formula for a `Fin k`-indexed iterated Schur product. -/
theorem coeff_fin_prod_schurProduct (n k : ℕ) (f : Polynomial ℂ) (g : Fin k → Polynomial ℂ)
    {m : ℕ} (hm : m ≤ n) :
    ((List.ofFn g).foldl (schurProduct n) f).coeff m =
      f.coeff m * (∏ i : Fin k, (g i).coeff m) / (n.choose m : ℂ) ^ k := by
  rw [coeff_list_foldl_schurProduct n f (List.ofFn g) hm, List.length_ofFn,
    List.map_ofFn, List.prod_ofFn]
  rfl

/-- **Iterated Szegő theorem for finite families**: folding `schurProduct n` over `g : Fin k → ℂ[X]`
with closed-disk zero-freeness radii `r : Fin k → ℝ` preserves `natDegree ≤ n` and nonvanishing on
the closed disk of radius `r₀ * ∏ i, r i`. -/
theorem fin_prod_schurProduct_eval_ne_zero {n k : ℕ} {f : Polynomial ℂ} {r₀ : ℝ}
    {g : Fin k → Polynomial ℂ} {r : Fin k → ℝ}
    (hf_deg : f.natDegree ≤ n) (hr₀ : 0 < r₀)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r₀ → f.eval z ≠ 0)
    (hg_deg : ∀ i : Fin k, (g i).natDegree ≤ n)
    (hr : ∀ i : Fin k, 0 < r i)
    (hg : ∀ i : Fin k, ∀ z : ℂ, ‖z‖ ≤ r i → (g i).eval z ≠ 0) :
    ((List.ofFn g).foldl (schurProduct n) f).natDegree ≤ n ∧
      ∀ w : ℂ, ‖w‖ ≤ r₀ * ∏ i : Fin k, r i →
        ((List.ofFn g).foldl (schurProduct n) f).eval w ≠ 0 := by
  induction k generalizing f r₀ with
  | zero => simpa using ⟨hf_deg, hf⟩
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons, Fin.prod_univ_succ]
    have hstep := ih (natDegree_schurProduct_le n f (g 0)) (mul_pos hr₀ (hr 0))
      (schurProduct_eval_ne_zero hf_deg (hg_deg 0) hr₀ (hr 0) hf (hg 0))
      (fun i ↦ hg_deg i.succ) (fun i ↦ hr i.succ) (fun i ↦ hg i.succ)
    simpa [mul_assoc] using hstep

/-- Equivalence between `Nat.iterate (fun p ↦ schurProduct n p g) k f` and `List.foldl` over
a constant `Fin k` family. -/
theorem natIterate_schurProduct_eq_foldl (n k : ℕ) (f g : Polynomial ℂ) :
    (fun p ↦ schurProduct n p g)^[k] f =
      (List.ofFn (fun _ : Fin k ↦ g)).foldl (schurProduct n) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, List.ofFn_succ, List.foldl_cons, ih]

theorem natIterate_schurProduct_natDegree_le {n : ℕ} (k : ℕ) {f : Polynomial ℂ}
    (hf_deg : f.natDegree ≤ n) (g : Polynomial ℂ) :
    ((fun p ↦ schurProduct n p g)^[k] f).natDegree ≤ n := by
  rw [natIterate_schurProduct_eq_foldl]
  exact list_foldl_schurProduct_natDegree_le hf_deg _

/-- Closed-form coefficient formula for uniform `k`-fold Schur iteration. -/
theorem coeff_natIterate_schurProduct (n k : ℕ) (f g : Polynomial ℂ) {m : ℕ} (hm : m ≤ n) :
    ((fun p ↦ schurProduct n p g)^[k] f).coeff m =
      f.coeff m * g.coeff m ^ k / (n.choose m : ℂ) ^ k := by
  rw [natIterate_schurProduct_eq_foldl, coeff_fin_prod_schurProduct n k f _ hm]
  simp

/-- **Uniform iterated Szegő theorem**: `k`-fold iteration
`Nat.iterate (fun p ↦ schurProduct n p g) k f` preserves `natDegree ≤ n` and is zero-free on
`{w : ℂ | ‖w‖ ≤ r₀ * r₁ ^ k}`. -/
theorem natIterate_schurProduct_eval_ne_zero {n k : ℕ} {f g : Polynomial ℂ} {r₀ r₁ : ℝ}
    (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ n)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r₀ → f.eval z ≠ 0)
    (hg : ∀ z : ℂ, ‖z‖ ≤ r₁ → g.eval z ≠ 0) :
    ((fun p ↦ schurProduct n p g)^[k] f).natDegree ≤ n ∧
      ∀ w : ℂ, ‖w‖ ≤ r₀ * r₁ ^ k →
        ((fun p ↦ schurProduct n p g)^[k] f).eval w ≠ 0 := by
  rw [natIterate_schurProduct_eq_foldl]
  have hres := fin_prod_schurProduct_eval_ne_zero (g := fun _ : Fin k ↦ g) (r := fun _ : Fin k ↦ r₁)
    hf_deg hr₀ hf (fun _ ↦ hg_deg) (fun _ ↦ hr₁) (fun _ ↦ hg)
  simpa using hres

end SzegoSchurTheorem

/-! ### 4. Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Positive quadratic witness:** `f = (1 + X) ^ 2` (zero-free on `‖z‖ ≤ 1 / 2`) and
`g = (1 + C (1 / 2 : ℂ) * X) ^ 2` (zero-free on `‖z‖ ≤ 1`) satisfy
`schurProduct 2 f g = (1 + C (1 / 2 : ℂ) * X) ^ 2`, which is nonvanishing on `‖w‖ ≤ 1 / 2`. -/
theorem schurProduct_witness_quadratic :
    let f : Polynomial ℂ := (1 + X) ^ 2
    let g : Polynomial ℂ := (1 + C (1 / 2 : ℂ) * X) ^ 2
    f.natDegree ≤ 2 ∧ g.natDegree ≤ 2 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → f.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → g.eval z ≠ 0) ∧
      schurProduct 2 f g = g ∧
      ∀ w : ℂ, ‖w‖ ≤ (1 / 2 : ℝ) * 1 → (schurProduct 2 f g).eval w ≠ 0 := by
  intro f g
  have hf_deg : f.natDegree ≤ 2 := by
    refine (natDegree_pow_le).trans ?_
    have h1 : (1 + X : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    omega
  have hg_deg : g.natDegree ≤ 2 := by
    refine (natDegree_pow_le).trans ?_
    have h1 : (1 + C (1 / 2 : ℂ) * X : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    omega
  have hf_nz : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → f.eval z ≠ 0 := fun z hz h0 ↦ by
    have hz1 : 1 + z = 0 := by simpa [f] using h0
    have hzn : z = -1 := eq_neg_of_add_eq_zero_right hz1
    rw [hzn, norm_neg, norm_one] at hz
    norm_num at hz
  have hg_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → g.eval z ≠ 0 := fun z hz h0 ↦ by
    have hz1 : 1 + (1 / 2 : ℂ) * z = 0 := by simpa [g] using h0
    have hzn : z = -2 := by linear_combination 2 * hz1
    rw [hzn, norm_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real] at hz
    norm_num at hz
  have hschur : schurProduct 2 f g = g := by
    simpa [f, g] using schurProduct_one_add_X_pow_left hg_deg
  refine ⟨hf_deg, hg_deg, hf_nz, hg_nz, hschur, ?_⟩
  exact schurProduct_eval_ne_zero hf_deg hg_deg (by norm_num) one_pos hf_nz hg_nz

/-- **Concrete degree-1 radius sharpness witness:** `f = 1 + X` and `g = 1 + X` are zero-free on
`‖z‖ ≤ r` for every `r < 1`, while `schurProduct 1 (1 + X) (1 + X) = 1 + X` vanishes at `-1`. -/
theorem schurProduct_radius_sharp_linear :
    (∀ {r : ℝ}, r < 1 → ∀ z : ℂ, ‖z‖ ≤ r → (1 + X : Polynomial ℂ).eval z ≠ 0) ∧
      schurProduct 1 (1 + X) (1 + X) = 1 + X ∧
      (schurProduct 1 (1 + X) (1 + X)).eval (-1) = 0 := by
  refine ⟨fun {r} hr z hz h0 ↦ ?_, ?_, ?_⟩
  · have hz1 : z = -1 := eq_neg_of_add_eq_zero_right (by simpa using h0)
    rw [hz1, norm_neg, norm_one] at hz
    linarith
  · simpa using schurProduct_one_add_X_pow_right (n := 1) (f := 1 + X)
      ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
  · rw [show schurProduct 1 (1 + X) (1 + X) = 1 + X by
      simpa using schurProduct_one_add_X_pow_right (n := 1) (f := 1 + X)
        ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))]
    simp

/-- **General radius sharpness for every `n ≥ 1` and `r₁, r₂, ε > 0`:** one cannot enlarge the
zero-free disk radius `r₁ * r₂` to `(1 + ε) * (r₁ * r₂)`. -/
theorem schurProduct_radius_sharp {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ ε : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hε : 0 < ε) :
    ∃ f g : Polynomial ℂ, f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
      (∀ z : ℂ, ‖z‖ ≤ r₁ → f.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₂ → g.eval z ≠ 0) ∧
      ∃ w : ℂ, r₁ * r₂ < ‖w‖ ∧ ‖w‖ ≤ (1 + ε) * (r₁ * r₂) ∧ (schurProduct n f g).eval w = 0 := by
  let δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 3 := min_le_right _ _
  have hsq_le : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
  let a₁ : ℝ := (1 + δ) * r₁
  let a₂ : ℝ := (1 + δ) * r₂
  have ha₁_gt : r₁ < a₁ := lt_mul_of_one_lt_left hr₁ (by linarith)
  have ha₂_gt : r₂ < a₂ := lt_mul_of_one_lt_left hr₂ (by linarith)
  have ha₁_pos : 0 < a₁ := hr₁.trans ha₁_gt
  have ha₂_pos : 0 < a₂ := hr₂.trans ha₂_gt
  let α : ℂ := ((a₁ : ℂ)⁻¹)
  let β : ℂ := ((a₂ : ℂ)⁻¹)
  let f : Polynomial ℂ := (1 + C α * X) ^ n
  let g : Polynomial ℂ := (1 + C β * X) ^ n
  have hdeg_lin : ∀ c : ℂ, (1 + C c * X : Polynomial ℂ).natDegree ≤ 1 := fun c ↦
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hf_deg : f.natDegree ≤ n :=
    (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left n (hdeg_lin α))
  have hg_deg : g.natDegree ≤ n :=
    (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left n (hdeg_lin β))
  have hf_nz : ∀ z : ℂ, ‖z‖ ≤ r₁ → f.eval z ≠ 0 := fun z hz h0 ↦ by
    have hpow : (1 + α * z) ^ n = 0 := by simpa [f] using h0
    have hlin : 1 + α * z = 0 := eq_zero_of_pow_eq_zero hpow
    have hza : z = -(a₁ : ℂ) := by
      have : (a₁ : ℂ) * (1 + α * z) = 0 := by rw [hlin, mul_zero]
      have ha₁c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁_pos.ne'
      simp only [α, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha₁c, one_mul] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [hza, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha₁_pos.le] at hz
    linarith
  have hg_nz : ∀ z : ℂ, ‖z‖ ≤ r₂ → g.eval z ≠ 0 := fun z hz h0 ↦ by
    have hpow : (1 + β * z) ^ n = 0 := by simpa [g] using h0
    have hlin : 1 + β * z = 0 := eq_zero_of_pow_eq_zero hpow
    have hza : z = -(a₂ : ℂ) := by
      have : (a₂ : ℂ) * (1 + β * z) = 0 := by rw [hlin, mul_zero]
      have ha₂c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂_pos.ne'
      simp only [β, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha₂c, one_mul] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [hza, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha₂_pos.le] at hz
    linarith
  let w : ℂ := -((a₁ * a₂ : ℝ) : ℂ)
  have ha₁₂_pos : 0 < a₁ * a₂ := mul_pos ha₁_pos ha₂_pos
  have hw_norm : ‖w‖ = a₁ * a₂ := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha₁₂_pos.le]
  have hw_gt : r₁ * r₂ < ‖w‖ := by
    rw [hw_norm]; exact mul_lt_mul'' ha₁_gt ha₂_gt hr₁.le hr₂.le
  have hw_le : ‖w‖ ≤ (1 + ε) * (r₁ * r₂) := by
    rw [hw_norm]
    calc a₁ * a₂ = ((1 + δ) * (1 + δ)) * (r₁ * r₂) := by dsimp [a₁, a₂]; ring
      _ ≤ (1 + ε) * (r₁ * r₂) := mul_le_mul_of_nonneg_right hsq_le (mul_pos hr₁ hr₂).le
  have hschur_w : (schurProduct n f g).eval w = 0 := by
    rw [show schurProduct n f g = (1 + C (α * β) * X) ^ n from
      schurProduct_one_add_C_mul_X_pow_self n α β]
    have ha₁c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁_pos.ne'
    have ha₂c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂_pos.ne'
    have hzero : 1 + α * β * w = 0 := by
      dsimp [α, β, w]; push_cast; field_simp [ha₁c, ha₂c]; ring
    simp [eval_pow, hzero, Nat.ne_of_gt hn]
  exact ⟨f, g, hf_deg, hg_deg, hf_nz, hg_nz, w, hw_gt, hw_le, hschur_w⟩

/-- **Degree-bound sharpness witness:** for `n = 1`, `f = g = (1 + C (1 / 2 : ℂ) * X) ^ 2` have
degree `2 > 1` and are zero-free on the closed unit disk `‖z‖ ≤ 1`, yet `schurProduct 1 f g = 1 + X`
vanishes at `-1` inside the closed unit disk. -/
theorem schurProduct_degree_sharp :
    let f : Polynomial ℂ := (1 + C (1 / 2 : ℂ) * X) ^ 2
    1 < f.natDegree ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → f.eval z ≠ 0) ∧
      schurProduct 1 f f = 1 + X ∧
      ‖(-1 : ℂ)‖ ≤ (1 : ℝ) * 1 ∧
      (schurProduct 1 f f).eval (-1) = 0 := by
  intro f
  have hf_eq : f = 1 + X + C (1 / 4 : ℂ) * X ^ 2 := by
    dsimp [f]
    rw [sq, mul_add, add_mul, add_mul, one_mul, mul_one]
    have h2 : C (1 / 2 : ℂ) * X + C (1 / 2 : ℂ) * X = X := by
      rw [← add_mul, ← C_add]
      norm_num
    have h4 : C (1 / 2 : ℂ) * X * (C (1 / 2 : ℂ) * X) = C (1 / 4 : ℂ) * X ^ 2 := by
      calc C (1 / 2 : ℂ) * X * (C (1 / 2 : ℂ) * X)
          = C ((1 / 2 : ℂ) * (1 / 2 : ℂ)) * X ^ 2 := by rw [C_mul]; ring
        _ = C (1 / 4 : ℂ) * X ^ 2 := by norm_num
    linear_combination h2 + h4
  have hf_deg : 1 < f.natDegree := by
    have hcoeff2 : f.coeff 2 = (1 / 4 : ℂ) := by
      rw [hf_eq, coeff_add, coeff_add, coeff_one, coeff_X, coeff_C_mul_X_pow]
      norm_num
    have hne : f.coeff 2 ≠ 0 := by rw [hcoeff2]; norm_num
    exact lt_of_lt_of_le (by norm_num) (le_natDegree_of_ne_zero hne)
  have hf_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → f.eval z ≠ 0 := fun z hz h0 ↦ by
    have hz1 : 1 + (1 / 2 : ℂ) * z = 0 := by simpa [f] using h0
    have hzn : z = -2 := by linear_combination 2 * hz1
    rw [hzn, norm_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real] at hz
    norm_num at hz
  have hschur : schurProduct 1 f f = 1 + X := by
    ext k
    rw [coeff_schurProduct]
    have hc0 : f.coeff 0 = 1 := by
      rw [hf_eq, coeff_add, coeff_add, coeff_one, coeff_X, coeff_C_mul_X_pow]; norm_num
    have hc1 : f.coeff 1 = 1 := by
      rw [hf_eq, coeff_add, coeff_add, coeff_one, coeff_X, coeff_C_mul_X_pow]; norm_num
    have h1_coeff : ∀ j : ℕ, (1 : Polynomial ℂ).coeff j = if j = 0 then 1 else 0 := fun j ↦ by
      rw [← C_1, coeff_C]
    rcases k with _ | _ | k
    · simp [hc0]
    · simp [hc1, h1_coeff]
    · simp [show ¬ (k + 2 ≤ 1) by omega, h1_coeff, coeff_X]
  refine ⟨hf_deg, hf_nz, hschur, by norm_num, ?_⟩
  rw [hschur]; simp

end Witnesses

end Polynomial
