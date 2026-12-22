module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import PaperLib.RingTheory.Groebner.GenericInitial.UpperUnitriangular

import Mathlib.Algebra.CharZero.Infinite
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Galligo's Theorem: Borel-Fixedness, Quasi-Stability, and Strong Stability

This module establishes Borel-fixedness under elementary upper-triangular shears
(`Matrix.transvection`), quasi-stability over arbitrary infinite fields, and characteristic-zero
strong stability of generic initial ideals (Galligo's theorem) for ascending monomial orders
admitting degree weights.

## Main declarations

- Borel-fixedness, quasi-stability, and strong stability (Galligo's theorem):
  `MonomialOrder.initialIdeal_linearSubstMap_transvection_genericInitialIdeal`,
  `MonomialOrder.genericInitialIdeal_quasiStable_step`,
  `MonomialOrder.genericInitialIdeal_stronglyStable_step`.

## References

* Yun Gao, Sui-Chung Ng, *A hyperplane restriction theorem for holomorphic mappings and its
  application for the gap conjecture*, arXiv:2110.07673 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder Matrix

/-! ### Borel-fixedness, quasi-stability, and strong stability (Galligo's theorem) -/

namespace MonomialOrder

section BorelGalligo
variable {n : ℕ} {K : Type*} [Field K]

private theorem linearSubst_C (M : Matrix (Fin n) (Fin n) K) (a : K) :
    linearSubst M (C a) = C a := by
  simp [linearSubst_eq_aeval]

private theorem linearSubst_transvection_X (i j : Fin n) (t : K) (k : Fin n) :
    linearSubst (Matrix.transvection i j t) (X k) =
      if k = i then X i + C t * X j else X k := by
  rw [linearSubst_X]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    map_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ l : Fin n, C (if k = l then (1 : K) else 0) * X l = X k := by
    rw [Finset.sum_eq_single k (fun l _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  have h2 : ∑ l : Fin n, C (if i = k ∧ j = l then t else 0) * X l =
      if k = i then C t * X j else 0 := by
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, Finset.sum_eq_single j
        (fun l _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
    · rw [ite_eq_right hki]; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hki]
  rw [h1, h2]; by_cases hki : k = i <;> simp [hki]

private theorem linearSubst_transvection_monomial {i j : Fin n} (hij : i < j) (t : K)
    (γ : Fin n →₀ ℕ) :
    linearSubst (Matrix.transvection i j t) (monomial γ 1) =
      ∑ r ∈ Finset.range (γ i + 1),
        monomial (γ - r • Finsupp.single i 1 + r • Finsupp.single j 1)
          ((Nat.choose (γ i) r : K) * t ^ r) := by
  classical
  let B := Matrix.transvection i j t
  let γ' : Fin n →₀ ℕ := γ - Finsupp.single i (γ i)
  have hγ : γ = γ' + Finsupp.single i (γ i) := by
    ext k; simp only [γ', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hfix : linearSubst B (monomial γ' 1) = monomial γ' 1 := by
    rw [monomial_eq, map_mul, linearSubst_C, map_one, one_mul, one_mul, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [map_pow, linearSubst_transvection_X i j t k, ite_eq_right]
    rintro rfl; simp [γ', Finsupp.mem_support_iff] at hk
  have hXi : linearSubst B (monomial (Finsupp.single i (γ i)) 1) = (C t * X j + X i) ^ (γ i) := by
    rw [← X_pow_eq_monomial, map_pow, linearSubst_transvection_X i j t i, ite_eq_left rfl,
      add_comm]
  conv_lhs => rw [hγ]
  rw [show monomial (γ' + Finsupp.single i (γ i)) (1 : K) =
      monomial γ' 1 * monomial (Finsupp.single i (γ i)) 1 by rw [monomial_mul_monomial, mul_one],
    map_mul, hfix, hXi, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : γ' + Finsupp.single j r + Finsupp.single i (γ i - r) =
      γ - r • Finsupp.single i 1 + r • Finsupp.single j 1 := by
    ext k; simp only [γ', FunLike.coe_add, Finsupp.coe_tsub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : k = i <;> by_cases h2 : k = j
    · exact False.elim (ne_of_lt hij (h1.symm.trans h2))
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  rw [mul_pow, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial, ← C_eq_natCast]
  calc monomial γ' 1 * (C (t ^ r) * monomial (Finsupp.single j r) 1 *
          monomial (Finsupp.single i (γ i - r)) 1 * C ((γ i).choose r : K))
      = monomial γ' 1 * monomial (Finsupp.single j r) 1 *
          monomial (Finsupp.single i (γ i - r)) 1 * C (((γ i).choose r : K) * t ^ r) := by
        rw [map_mul]; ring
    _ = monomial (γ' + Finsupp.single j r + Finsupp.single i (γ i - r))
          (((γ i).choose r : K) * t ^ r) := by
        rw [monomial_mul_monomial, monomial_mul_monomial, mul_comm _ (C _), C_mul_monomial, mul_one,
          mul_one, mul_one]
    _ = _ := by rw [hexp]

private theorem coeff_linearSubst_transvection_monomial_of_le {i j : Fin n} (hij : i < j)
    (t : K) (γ : Fin n →₀ ℕ) {r : ℕ} (hr : r ≤ γ i) :
    (linearSubst (Matrix.transvection i j t) (monomial γ 1)).coeff
      (γ - r • Finsupp.single i 1 + r • Finsupp.single j 1) = (Nat.choose (γ i) r : K) * t ^ r := by
  classical
  rw [linearSubst_transvection_monomial hij t γ, coeff_sum, Finset.sum_eq_single r]
  · simp
  · intro r' _ hne
    rw [coeff_monomial, ite_eq_right fun heq ↦ hne <| by
      have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq; simp [ne_of_lt hij] at hj; omega]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

private theorem exists_of_coeff_linearSubst_transvection_monomial_ne_zero {i j : Fin n}
    (hij : i < j) (t : K) {γ δ : Fin n →₀ ℕ}
    (hne : (linearSubst (Matrix.transvection i j t) (monomial γ 1)).coeff δ ≠ 0) :
    ∃ r ≤ γ i, δ = γ - r • Finsupp.single i 1 + r • Finsupp.single j 1 := by
  classical
  rw [linearSubst_transvection_monomial hij t γ, coeff_sum] at hne
  obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [coeff_monomial] at hterm
  by_cases heq : δ = γ - r • Finsupp.single i 1 + r • Finsupp.single j 1
  · exact ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), heq⟩
  · exact False.elim (hterm (ite_eq_right heq))

private theorem toSyn_shear_le {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending)
    {i j : Fin n} (hij : i < j) {γ : Fin n →₀ ℕ} {r : ℕ} (hr : r ≤ γ i) :
    m.toSyn γ ≤ m.toSyn (γ - r • Finsupp.single i 1 + r • Finsupp.single j 1) := by
  have hsplit : γ = (γ - r • Finsupp.single i 1) + r • Finsupp.single i 1 := by
    ext k; simp only [FunLike.coe_add, Finsupp.coe_tsub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_nsmul, map_nsmul]
  exact add_le_add_right (nsmul_le_nsmul_right (le_of_lt (hm_asc i j hij)) r) _

private theorem toSyn_shear_lt {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending)
    {i j : Fin n} (hij : i < j) {γ : Fin n →₀ ℕ} {r : ℕ} (hr0 : 0 < r) (hr : r ≤ γ i) :
    m.toSyn γ < m.toSyn (γ - r • Finsupp.single i 1 + r • Finsupp.single j 1) := by
  have hsplit : γ = (γ - r • Finsupp.single i 1) + r • Finsupp.single i 1 := by
    ext k; simp only [FunLike.coe_add, Finsupp.coe_tsub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_nsmul, map_nsmul]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0)
  rw [succ_nsmul (m.toSyn (Finsupp.single i 1)), succ_nsmul (m.toSyn (Finsupp.single j 1))]
  exact add_lt_add_right (add_lt_add_of_le_of_lt
    (nsmul_le_nsmul_right (le_of_lt (hm_asc i j hij)) r') (hm_asc i j hij)) _

private theorem perm_eq_one_of_forall_le {α β : Type*} [Finite α] [LinearOrder β]
    (f : α → β) (hf : Function.Injective f) (σ : Equiv.Perm α)
    (hle : ∀ s : α, f (σ s) ≤ f s) : σ = 1 := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  by_contra hne
  have hsupp : (Finset.univ.filter fun s : α ↦ σ s ≠ s).Nonempty := by
    obtain ⟨s, hs⟩ : ∃ s, σ s ≠ s := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  obtain ⟨s₀, hs₀mem, hs₀max⟩ := Finset.exists_max_image _ f hsupp
  have hs₀ne : σ s₀ ≠ s₀ := (Finset.mem_filter.mp hs₀mem).2
  let s₁ := σ⁻¹ s₀
  have hs₁eq : σ s₁ = s₀ := σ.apply_symm_apply s₀
  have hs₁ne : s₁ ≠ s₀ := fun h ↦ hs₀ne (h ▸ hs₁eq)
  have hlt : f s₀ < f s₁ := lt_of_le_of_ne (hs₁eq ▸ hle s₁) fun heq ↦ hs₁ne (hf heq).symm
  exact not_le_of_gt hlt (hs₀max s₁ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hs₁eq.symm ▸ hs₁ne.symm⟩))

private noncomputable def monomialActionMatrix (M : Matrix (Fin n) (Fin n) K) (q : ℕ) :
    Matrix (degreeMonomials n q) (degreeMonomials n q) K :=
  Matrix.of fun γ δ ↦ (linearSubst M (monomial γ.val 1)).coeff δ.val

private theorem det_submatrix_monomialAction_transvection_self {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) {i j : Fin n} (hij : i < j) (t : K) (q : ℕ)
    (S : Finset (degreeMonomials n q)) :
    ((monomialActionMatrix (Matrix.transvection i j t) q).submatrix
      (Subtype.val : S → degreeMonomials n q) (Subtype.val : S → degreeMonomials n q)).det = 1 := by
  classical
  let M := (monomialActionMatrix (Matrix.transvection i j t) q).submatrix
    (Subtype.val : S → degreeMonomials n q) (Subtype.val : S → degreeMonomials n q)
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm S)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    simpa [M, monomialActionMatrix] using
      coeff_linearSubst_transvection_monomial_of_le hij t s.val.val (Nat.zero_le (s.val.val i))
  · intro σ _ hσne
    suffices h0 : ∏ s : S, M (σ s) s = 0 by rw [h0, smul_zero]
    by_contra hprod
    refine hσne (perm_eq_one_of_forall_le (fun s : S ↦ m.toSyn s.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (m.toSyn.injective h))) σ fun s ↦ ?_)
    obtain ⟨r, hr, hseq⟩ := exists_of_coeff_linearSubst_transvection_monomial_ne_zero hij t
      (Finset.prod_ne_zero_iff.mp hprod s (Finset.mem_univ s))
    exact hseq ▸ toSyn_shear_le hm_asc hij hr
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem linearIndependent_cols_of_left_mul {ι₁ ι₂ κ : Type*} [Fintype ι₂]
    {P : Matrix ι₁ ι₂ K} {B : Matrix ι₂ κ K} {C : Matrix ι₁ κ K} (hPB : C = P * B)
    {T : Finset κ} (hC : LinearIndependent K (fun t : T ↦ C.col t.val)) :
    LinearIndependent K (fun t : T ↦ B.col t.val) := by
  rw [Fintype.linearIndependent_iff] at hC ⊢
  intro c hc; refine hC c (funext fun s ↦ ?_)
  have h1 : ∑ t : T, c t * C s t.val = ∑ k : ι₂, P s k * ∑ t : T, c t * B k t.val := by
    calc ∑ t : T, c t * C s t.val = ∑ t : T, ∑ k : ι₂, c t * (P s k * B k t.val) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hPB, Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ k : ι₂, ∑ t : T, P s k * (c t * B k t.val) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k : ι₂, P s k * ∑ t : T, c t * B k t.val :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  have h2 : ∀ k : ι₂, ∑ t : T, c t * B k t.val = 0 := fun k ↦ by
    simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Pi.zero_apply] using congrFun hc k
  simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
    h2, mul_zero, Finset.sum_const_zero] using h1

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem det_monomialAction_eq_zero_of_lt [Infinite K]
    {m : MonomialOrder (Fin n)} (hm_wt : m.HasDegreeWeight)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (q : ℕ) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    {T : Finset (degreeMonomials n q)} (e : genericPivotCols m I q ≃ T)
    (hlt : FinsetLexLt m ((genericPivotCols m I q).image Subtype.val) (T.image Subtype.val)) :
    ((monomialActionMatrix B q).submatrix (Subtype.val : genericPivotCols m I q → _)
      (fun s ↦ (e s).val)).det = 0 := by
  classical
  let R := MvPolynomial (Fin n × Fin n) K
  let F := FractionRing R
  let S := genericPivotCols m I q
  obtain ⟨A, hA, hA_gin⟩ := exists_matrix_initialIdeal_eq_genericInitialIdeal m hI
  have hleadA : leadingExponentsOfDeg m (I.linearSubstMap A) q = S.image Subtype.val := by
    have heq : leadingExponentsOfDeg m (I.linearSubstMap A) q =
        leadingExponentsOfDeg m (m.genericInitialIdeal I) q := by
      ext α; simp [mem_leadingExponentsOfDeg, hA_gin,
        initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m]
    exact heq.trans (leadingExponentsOfDeg_genericInitialIdeal m hI q)
  have hex_row : ∀ s : S, ∃ f ∈ (I.linearSubstMap A).homogeneousPiece q,
      f.coeff s.val.val = 1 ∧ ∀ δ : degreeMonomials n q, m.toSyn s.val.val < m.toSyn δ.val →
        f.coeff δ.val = 0 := fun s ↦ by
    have hmem := (mem_leadingExponentsOfDeg.mp (hleadA ▸ Finset.mem_image_of_mem _ s.property)).2
    obtain ⟨f, hfI, hfhom, hf0, hfdeg⟩ := (monomial_mem_initialIdeal_iff_exists_homogeneous
      hI.linearSubstMap (mem_degreeMonomials.mp s.val.property)).mp hmem
    have hc0 : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf0
    refine ⟨C (m.leadingCoeff f)⁻¹ * f,
      ⟨Ideal.mul_mem_left _ _ hfI, (zero_add q) ▸ (isHomogeneous_C _ _).mul hfhom⟩, ?_,
      fun δ hδ ↦ ?_⟩
    · rw [coeff_C_mul, ← hfdeg]; exact inv_mul_cancel₀ hc0
    · rw [coeff_C_mul]
      have h0 : f.coeff δ.val = 0 := by
        by_contra hne; exact not_lt_of_ge (hfdeg ▸ m.le_degree (mem_support_iff.mpr hne)) hδ
      rw [h0, mul_zero]
  choose fRow hfRow_mem hfRow_diag hfRow_gt using hex_row
  obtain ⟨w, hw⟩ := hm_wt q
  let W : ℕ := Finset.univ.sup w
  let wt : degreeMonomials n q → ℕ := fun α ↦ ∑ k : Fin n, w k * α.val k
  let eExp : degreeMonomials n q → ℕ := fun α ↦ ∑ k : Fin n, (W - w k) * α.val k
  have heExp_add : ∀ α : degreeMonomials n q, eExp α + wt α = q * W := fun α ↦ by
    have hsum : ∑ k : Fin n, ((W - w k) * α.val k + w k * α.val k) = ∑ k : Fin n, W * α.val k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← add_mul, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ k))]
    rw [← Finset.sum_add_distrib, hsum, ← Finset.mul_sum, mul_comm]
    have hdeg : ∑ k : Fin n, α.val k = q :=
      ((Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
        Finsupp.notMem_support_iff.mp hk).symm).trans (mem_degreeMonomials.mp α.property)
    rw [hdeg]
  let E_poly : Matrix S (degreeMonomials n q) (Polynomial K) :=
    Matrix.of fun s δ ↦
      if δ = s.val then 1
      else if m.toSyn δ.val < m.toSyn s.val.val then
        Polynomial.C ((fRow s).coeff δ.val) * Polynomial.X ^ (wt s.val - wt δ)
      else 0
  let H : Polynomial K :=
    ((E_poly * (monomialActionMatrix B q).map Polynomial.C).submatrix id
      (fun s : S ↦ (e s).val)).det
  have hH_eval0 : H.eval 0 = ((monomialActionMatrix B q).submatrix (Subtype.val : S → _)
      (fun s : S ↦ (e s).val)).det := by
    have hE0 : E_poly.map (Polynomial.evalRingHom 0) =
        Matrix.of fun (s : S) (δ : degreeMonomials n q) ↦ if δ = s.val then (1 : K) else 0 := by
      ext s δ; simp only [Matrix.map_apply, E_poly, Matrix.of_apply]
      split_ifs with h1 h2
      · simp
      · have hpos : 0 < wt s.val - wt δ := Nat.sub_pos_of_lt
          (hw δ.val s.val.val (mem_degreeMonomials.mp δ.property)
              (mem_degreeMonomials.mp s.val.property) h2)
        simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
          Polynomial.eval_X, zero_pow (Nat.ne_of_gt hpos), mul_zero]
      · simp
    change (Polynomial.evalRingHom 0) H = _
    rw [← det_submatrix_map, Matrix.map_mul, hE0]
    have hmapC : ((monomialActionMatrix B q).map Polynomial.C).map (Polynomial.evalRingHom 0) =
        monomialActionMatrix B q := by ext a b; simp
    rw [hmapC]; congr 1; ext s₁ s₂
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_ite_eq']
  have hH_vanish : ∀ v : K, v ≠ 0 → H.eval v = 0 := fun v hv ↦ by
    let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun k ↦ v ^ (W - w k)
    have hD_det : IsUnit D.det := IsUnit.mk0 _ (by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ hv)
    let M : Matrix (Fin n) (Fin n) K := A * D * B
    have hM_det : IsUnit M.det := by
      rw [Matrix.det_mul, Matrix.det_mul]; exact (hA.mul hD_det).mul hB
    let E_v : Matrix S (degreeMonomials n q) K := E_poly.map (Polynomial.evalRingHom v)
    let C_v : Matrix S (degreeMonomials n q) K :=
      Matrix.of fun s δ ↦ (linearSubst (D * B) (fRow s)).coeff δ.val
    have hscale : Matrix.diagonal (fun s : S ↦ v ^ eExp s.val) * (E_v * monomialActionMatrix B q) =
        C_v := by
      rw [← Matrix.mul_assoc]; ext s δ
      have hDB : linearSubst (D * B) (fRow s) =
          linearSubst B (linearSubst D (fRow s)) := by rw [linearSubst_mul]; rfl
      have hDf : linearSubst D (fRow s) =
          degreeRowPoly fun μ : degreeMonomials n q ↦ v ^ eExp μ * (fRow s).coeff μ.val := by
        conv_lhs => rw [← degreeRowPoly_coeff_eq (hfRow_mem s).2]
        rw [degreeRowPoly_def, map_sum, degreeRowPoly_def]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [show monomial μ.val ((fRow s).coeff μ.val) =
            C ((fRow s).coeff μ.val) * monomial μ.val 1 by
          rw [C_mul_monomial, mul_one], map_mul, linearSubst_C, linearSubst_diagonal_monomial]
        have hprod : (μ.val.prod fun k d ↦ (v ^ (W - w k)) ^ d) = v ^ eExp μ := by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]; rfl
        rw [hprod, smul_eq_C_mul, mul_left_comm, C_mul_monomial, mul_one, C_mul_monomial]
      rw [Matrix.mul_apply]; simp only [Matrix.diagonal_mul, C_v, Matrix.of_apply, hDB, hDf,
        degreeRowPoly_def, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [show monomial μ.val (v ^ eExp μ * (fRow s).coeff μ.val) =
          C (v ^ eExp μ * (fRow s).coeff μ.val) * monomial μ.val 1 by rw [C_mul_monomial, mul_one],
        map_mul, linearSubst_C, coeff_C_mul]
      congr 1; simp only [E_v, Matrix.map_apply, E_poly, Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1; simp [hfRow_diag s]
      · have hwt : wt μ ≤ wt s.val := le_of_lt
          (hw μ.val s.val.val (mem_degreeMonomials.mp μ.property)
            (mem_degreeMonomials.mp s.val.property) h2)
        have hexp_eq : eExp s.val + (wt s.val - wt μ) = eExp μ := by
          have := heExp_add s.val; have := heExp_add μ; omega
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [← mul_assoc, mul_comm (v ^ eExp s.val), mul_assoc, ← pow_add, hexp_eq, mul_comm]
      · have hgt : m.toSyn s.val.val < m.toSyn μ.val :=
          lt_of_le_of_ne (not_lt.mp h2) fun heq ↦ h1 (Subtype.ext (m.toSyn.injective heq)).symm
        simp [hfRow_gt s μ hgt]
    have hCv_det0 : (C_v.submatrix id (fun s : S ↦ (e s).val)).det = 0 := by
      by_contra hdet_ne
      have hli_Cv : LinearIndependent K (fun t : T ↦ C_v.col t.val) :=
        (exists_minor_ne_zero_iff_linearIndependent_cols C_v T).mp ⟨fun t ↦ e.symm t, by
          have heq : C_v.submatrix (fun t ↦ e.symm t) (Subtype.val : T → _) =
              (C_v.submatrix id (fun s : S ↦ (e s).val)).submatrix e.symm e.symm := by
            ext a b; simp [Matrix.submatrix_apply]
          rw [heq, Matrix.det_submatrix_equiv_self]; exact hdet_ne⟩
      have hsp := evalDegreeMatrix_span_and_rank hI q (RingHom.id K) hM_det
      rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (MvPolynomial (Fin n) K) from
        RingHom.ext MvPolynomial.map_id, Ideal.map_id,
        ← genericDegreeMatrix_map_aeval I q M] at hsp
      let B_M := (genericDegreeMatrix I q).map (aeval (Function.uncurry M))
      have hCv_in : ∀ s : S, ∃ c : Fin (Module.finrank K (I.homogeneousPiece q)) → K,
          ∀ δ : degreeMonomials n q, C_v s δ = ∑ k, c k * B_M k δ := fun s ↦ by
        have hfM : linearSubst (D * B) (fRow s) ∈ (I.linearSubstMap M).homogeneousPiece q := by
          rw [show M = A * (D * B) from Matrix.mul_assoc A D B, Ideal.linearSubstMap_mul]
          exact ⟨Ideal.mem_map_of_mem _ (hfRow_mem s).1, (hfRow_mem s).2.linearSubst _⟩
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hsp.1.symm ▸ hfM)
        refine ⟨c, fun δ ↦ ?_⟩
        have hcoeff := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff δ.val) hc.symm
        simp only [coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply] at hcoeff
        simpa [C_v, B_M, show ∀ k, (∑ α : degreeMonomials n q, monomial α.val (B_M k α)) =
          degreeRowPoly (B_M.row k) from fun _ ↦ rfl, coeff_degreeRowPoly] using hcoeff
      choose Pmat hPmat using hCv_in
      have hPB : C_v = Matrix.of Pmat * B_M := Matrix.ext fun s δ ↦ hPmat s δ
      have hli_BM := linearIndependent_cols_of_left_mul hPB hli_Cv
      obtain ⟨rT, hrT⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols B_M T).mpr hli_BM
      have hpoly_ne : ((genericDegreeMatrix I q).submatrix rT (Subtype.val : T → _)).det ≠ 0 :=
        fun h0 ↦ hrT (by
          rw [show B_M = (genericDegreeMatrix I q).map (aeval (Function.uncurry M)).toRingHom
            from rfl, det_submatrix_map, h0, map_zero])
      have hF_ne : (((genericDegreeMatrix I q).map (algebraMap R F)).submatrix rT
          (Subtype.val : T → _)).det ≠ 0 := fun h0 ↦
        hpoly_ne (IsFractionRing.injective R F (by
          rw [← det_submatrix_map (algebraMap R F) (genericDegreeMatrix I q) rT Subtype.val, h0,
            map_zero]))
      rcases finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m
          ((genericDegreeMatrix I q).map (algebraMap R F))
          ((exists_minor_ne_zero_iff_linearIndependent_cols _ T).mp ⟨rT, hF_ne⟩) with hlt' | heq'
      · rw [← genericPivotCols_def] at hlt'; exact finsetLexLt_asymm hlt hlt'
      · rw [← genericPivotCols_def] at heq'; exact finsetLexLt_irrefl m _ (heq' ▸ hlt)
    have hEv_det0 : ((E_v * monomialActionMatrix B q).submatrix id
        (fun s : S ↦ (e s).val)).det = 0 := by
      have hmul : (Matrix.diagonal (fun s : S ↦ v ^ eExp s.val) *
          ((E_v * monomialActionMatrix B q).submatrix id (fun s : S ↦ (e s).val))).det = 0 := by
        have heq : Matrix.diagonal (fun s : S ↦ v ^ eExp s.val) *
            ((E_v * monomialActionMatrix B q).submatrix id (fun s : S ↦ (e s).val)) =
            C_v.submatrix id (fun s : S ↦ (e s).val) := by
          rw [← hscale]; ext s₁ s₂; simp [Matrix.diagonal_mul, Matrix.submatrix_apply]
        rw [heq]; exact hCv_det0
      rw [Matrix.det_mul, Matrix.det_diagonal] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ hv)
    change (Polynomial.evalRingHom v) H = 0
    rw [← det_submatrix_map, Matrix.map_mul]
    have hmapC : ((monomialActionMatrix B q).map Polynomial.C).map (Polynomial.evalRingHom v) =
        monomialActionMatrix B q := by ext a b; simp
    rw [hmapC]; exact hEv_det0
  have hH0 : H = 0 := Polynomial.eq_zero_of_infinite_isRoot H <|
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun v hv ↦
      hH_vanish v (Set.mem_sdiff_singleton.mp hv).2
  rw [← hH_eval0, hH0, Polynomial.eval_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Borel-fixedness (Galligo's theorem).** Over an infinite field `K`, for an ascending monomial
order `m` with degree weights and a homogeneous ideal `I`, the generic initial ideal
`m.genericInitialIdeal I` is fixed under every elementary upper-triangular transvection
`X_i ↦ X_i + t X_j` (`i < j`). -/
theorem initialIdeal_linearSubstMap_transvection_genericInitialIdeal [Infinite K]
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending) (hm_wt : m.HasDegreeWeight)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {i j : Fin n} (hij : i < j) (t : K) :
    m.initialIdeal ((m.genericInitialIdeal I).linearSubstMap (Matrix.transvection i j t)) =
      m.genericInitialIdeal I := by
  classical
  let B := Matrix.transvection i j t
  have hB : IsUnit B.det := by
    rw [Matrix.det_transvection_of_ne i j (ne_of_lt hij) t]; exact isUnit_one
  have hlead : ∀ q : ℕ, leadingExponentsOfDeg m ((m.genericInitialIdeal I).linearSubstMap B) q =
      leadingExponentsOfDeg m (m.genericInitialIdeal I) q := fun q ↦ by
    let S := genericPivotCols m I q
    let M : Matrix S (degreeMonomials n q) K :=
      (monomialActionMatrix B q).submatrix Subtype.val id
    have hspan_gin : Submodule.span K (Set.range fun s : S ↦ monomial s.val.val (1 : K)) =
        (m.genericInitialIdeal I).homogeneousPiece q := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨s, h⟩ ↦ h ▸
        ⟨(mem_genericPivotCols_iff hI).mp s.property,
          isHomogeneous_monomial 1 (mem_degreeMonomials.mp s.val.property)⟩) fun f ⟨hfI, hfhom⟩ ↦ ?_
      rw [← degreeRowPoly_coeff_eq hfhom, degreeRowPoly_def]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      by_cases h0 : f.coeff α.val = 0
      · simp [h0]
      · have hαS : α ∈ S := (mem_genericPivotCols_iff hI).mpr
          ((isMonomialIdeal_genericInitialIdeal m I).mem_iff.mp hfI α.val (mem_support_iff.mpr h0))
        rw [show monomial α.val (f.coeff α.val) = f.coeff α.val • monomial α.val 1 by
          rw [smul_eq_C_mul, C_mul_monomial, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hαS⟩, rfl⟩)
    have hspan_M : Submodule.span K (Set.range fun s : S ↦
        ∑ α : degreeMonomials n q, monomial α.val (M s α)) =
        ((m.genericInitialIdeal I).linearSubstMap B).homogeneousPiece q := by
      have hrow : ∀ s : S, ∑ α : degreeMonomials n q, monomial α.val (M s α) =
          linearSubst B (monomial s.val.val (1 : K)) := fun s ↦
        degreeRowPoly_coeff_eq
          ((isHomogeneous_monomial 1 (mem_degreeMonomials.mp s.val.property)).linearSubst B)
      simp_rw [hrow]
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨s, h⟩ ↦ h ▸ by
        have hs : monomial s.val.val (1 : K) ∈ (m.genericInitialIdeal I).homogeneousPiece q :=
          hspan_gin ▸ Submodule.subset_span ⟨s, rfl⟩
        exact ⟨Ideal.mem_map_of_mem _ hs.1, hs.2.linearSubst B⟩) fun f ⟨hfI, hfhom⟩ ↦ ?_
      have hinv : linearSubst B⁻¹ f ∈ Submodule.span K (Set.range fun s : S ↦
          monomial s.val.val (1 : K)) :=
        hspan_gin.symm ▸ ⟨(Ideal.mem_linearSubstMap_iff hB).mp hfI, hfhom.linearSubst B⁻¹⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hinv
      rw [show f = linearSubst B (linearSubst B⁻¹ f) from
        ((linearSubstEquiv B hB).apply_symm_apply f).symm, ← hc, map_sum]
      exact Submodule.sum_mem _ fun s _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    have hdetS : (M.submatrix id (Subtype.val : S → _)).det ≠ 0 := by
      have h1 := det_submatrix_monomialAction_transvection_self hm_asc hij t q S
      exact (show (M.submatrix id (Subtype.val : S → _)).det = 1 from h1) ▸ one_ne_zero
    have hS_li := (exists_minor_ne_zero_iff_linearIndependent_cols M S).mp ⟨id, hdetS⟩
    have hpiv : greedyPivotCols m M = S := by
      rcases finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m M hS_li with hlt | heq
      · exfalso
        let T := greedyPivotCols m M
        have hTcard : T.card = S.card := by
          rw [card_greedyPivotCols]
          have h1 : S.card ≤ M.rank := by
            rw [← Fintype.card_coe, ← finrank_span_eq_card hS_li, ← Matrix.finrank_span_range_col]
            exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨s, h⟩ ↦ ⟨s.val, h⟩)
          have h2 : M.rank ≤ S.card := (Submodule.finrank_le _).trans
            (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
          exact le_antisymm h2 h1
        obtain ⟨rT, hrT⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols M T).mpr
          (linearIndependent_cols_greedyPivotCols m M)
        have hrT_inj : Function.Injective rT := fun a b hab ↦ by
          by_contra hne
          exact hrT (Matrix.det_zero_of_row_eq hne
            (funext fun j ↦ by simp [Matrix.submatrix_apply, hab]))
        let σ : S ≃ T := (Equiv.ofBijective rT
          ((Fintype.bijective_iff_injective_and_card rT).mpr
            ⟨hrT_inj, by simpa using hTcard⟩)).symm
        have hzero := det_monomialAction_eq_zero_of_lt hm_wt hI q B hB σ hlt
        have heq_sub : M.submatrix rT (Subtype.val : T → _) =
            ((monomialActionMatrix B q).submatrix (Subtype.val : S → _)
              (fun s : S ↦ (σ s).val)).submatrix σ.symm σ.symm := by
          ext a b; simp [M, Matrix.submatrix_apply, σ]
        rw [heq_sub, Matrix.det_submatrix_equiv_self] at hrT
        exact hrT hzero
      · exact heq.symm
    rw [← image_greedyPivotCols_eq_leadingExponentsOfDeg m
        (isHomogeneous_genericInitialIdeal m I).linearSubstMap M hspan_M, hpiv,
      leadingExponentsOfDeg_genericInitialIdeal m hI q, genericPivotExponents_def]
  ext p
  rw [mem_initialIdeal_iff_forall_monomial, (isMonomialIdeal_genericInitialIdeal m I).mem_iff]
  refine forall₂_congr fun α _ ↦ ?_
  have hiff := Finset.ext_iff.mp (hlead α.degree) α
  rw [mem_leadingExponentsOfDeg, mem_leadingExponentsOfDeg,
    initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m] at hiff
  exact ⟨fun h ↦ (hiff.mp ⟨rfl, h⟩).2, fun h ↦ (hiff.mpr ⟨rfl, h⟩).2⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Quasi-stability in ALL characteristics** (Galligo's theorem). If `monomial α 1 ∈ Gin_m(I)`
and `i < j`, then shifting the full `i`-th exponent of `α` to `j` remains in `Gin_m(I)`. -/
theorem genericInitialIdeal_quasiStable_step [Infinite K]
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending) (hm_wt : m.HasDegreeWeight)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {α : Fin n →₀ ℕ} (hα : monomial α (1 : K) ∈ m.genericInitialIdeal I)
    {i j : Fin n} (hij : i < j) :
    monomial (α - α i • Finsupp.single i 1 + α i • Finsupp.single j 1) (1 : K) ∈
      m.genericInitialIdeal I := by
  classical
  let B := Matrix.transvection i j (1 : K)
  let f := linearSubst B (monomial α (1 : K))
  let β := α - α i • Finsupp.single i 1 + α i • Finsupp.single j 1
  have hfβ : f.coeff β = 1 := by
    simpa [f, B, β] using coeff_linearSubst_transvection_monomial_of_le hij (1 : K) α le_rfl
  have hf0 : f ≠ 0 := fun h0 ↦ one_ne_zero (hfβ.symm.trans (by rw [h0]; simp))
  have hfdeg : m.degree f = β := m.toSyn.injective <| le_antisymm
    (m.degree_le_iff.mpr fun δ hδ ↦ by
      obtain ⟨r, _, hδeq⟩ := exists_of_coeff_linearSubst_transvection_monomial_ne_zero hij 1
        (mem_support_iff.mp hδ)
      have hstep : β = δ - (α i - r) • Finsupp.single i 1 + (α i - r) • Finsupp.single j 1 := by
        ext k; simp only [β, hδeq, FunLike.coe_add, Finsupp.coe_tsub, FunLike.coe_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        by_cases h1 : k = i <;> by_cases h2 : k = j
        · exact False.elim (ne_of_lt hij (h1.symm.trans h2))
        · subst h1; simp [h2]
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
      have hle_i : α i - r ≤ δ i := by simp [hδeq, Ne.symm (ne_of_lt hij)]
      exact hstep ▸ toSyn_shear_le hm_asc hij hle_i)
    (m.le_degree (mem_support_iff.mpr (hfβ ▸ one_ne_zero)))
  have hfmem : f ∈ (m.genericInitialIdeal I).linearSubstMap B := Ideal.mem_map_of_mem _ hα
  have hlt := monomial_degree_mem_initialIdeal (m := m) hfmem hf0
  rwa [hfdeg, initialIdeal_linearSubstMap_transvection_genericInitialIdeal hm_asc hm_wt hI hij 1]
    at hlt

private theorem det_submatrix_monomialAction_transvection_swap
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending) {q : ℕ}
    {i j : Fin n} (hij : i < j) {α' β' : degreeMonomials n q}
    (hβeq : β'.val = α'.val - Finsupp.single i 1 + Finsupp.single j 1) (hαi : 0 < α'.val i)
    {S T : Finset (degreeMonomials n q)} (hαS : α' ∈ S) (hβS : β' ∉ S)
    (e : S ≃ T) (heα : (e ⟨α', hαS⟩).val = β') (he_other : ∀ s : S, s.val ≠ α' →
        (e s).val = s.val) :
    ((monomialActionMatrix (Matrix.transvection i j (1 : K)) q).submatrix
      (Subtype.val : S → _) (fun s : S ↦ (e s).val)).det = (α'.val i : K) := by
  classical
  let B := Matrix.transvection i j (1 : K)
  let N := (monomialActionMatrix B q).submatrix (Subtype.val : S → _) (fun s : S ↦ (e s).val)
  change N.det = (α'.val i : K)
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm S)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨α', hαS⟩ : S))]
    have hdiag_α : N ⟨α', hαS⟩ ⟨α', hαS⟩ = (α'.val i : K) := by
      change (linearSubst B (monomial α'.val 1)).coeff (e ⟨α', hαS⟩).val.val = (α'.val i : K)
      rw [heα, hβeq]
      simpa using coeff_linearSubst_transvection_monomial_of_le hij (1 : K) α'.val hαi
    have hdiag_other : ∀ s ∈ Finset.univ.erase (⟨α', hαS⟩ : S), N s s = 1 := fun s hs ↦ by
      have hne : s.val ≠ α' := fun h ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext h)
      change (linearSubst B (monomial s.val.val 1)).coeff (e s).val.val = 1
      rw [he_other s hne]
      simpa using coeff_linearSubst_transvection_monomial_of_le hij (1 : K) s.val.val
        (Nat.zero_le (s.val.val i))
    rw [hdiag_α, Finset.prod_eq_one hdiag_other, mul_one]
  · intro σ _ hσne
    suffices h0 : ∏ s : S, N (σ s) s = 0 by rw [h0, smul_zero]
    by_contra hprod
    refine hσne (perm_eq_one_of_forall_le (fun s : S ↦ m.toSyn s.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (m.toSyn.injective h))) σ fun s ↦ ?_)
    obtain ⟨r, hr, hseq⟩ := exists_of_coeff_linearSubst_transvection_monomial_ne_zero hij 1
      (Finset.prod_ne_zero_iff.mp hprod s (Finset.mem_univ s))
    by_cases hsα : s.val = α'
    · have hes : (e s).val = β' := by rw [show s = ⟨α', hαS⟩ from Subtype.ext hsα, heα]
      have hβ' : β'.val = (σ s).val.val - r • Finsupp.single i 1 + r • Finsupp.single j 1 :=
        (congrArg Subtype.val hes) ▸ hseq
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp only [zero_smul, tsub_zero, add_zero] at hβ'
        exact False.elim (hβS ((show (σ s).val = β' from Subtype.ext hβ'.symm) ▸ (σ s).property))
      · have hstep : α'.val = (σ s).val.val - (r - 1) • Finsupp.single i 1 +
            (r - 1) • Finsupp.single j 1 := by
          ext k; have hk := congrArg (fun g : Fin n →₀ ℕ ↦ g k) (hβeq.symm.trans hβ')
          simp only [FunLike.coe_add, Finsupp.coe_tsub, FunLike.coe_smul, Pi.add_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
            mul_ite, mul_one, mul_zero] at hk ⊢
          by_cases hki : k = i <;> by_cases hkj : k = j
          · exact False.elim (ne_of_lt hij (hki.symm.trans hkj))
          · subst hki; simp [hkj] at hk ⊢; omega
          · subst hkj; simp [hki] at hk ⊢; omega
          · simpa [hki, hkj] using hk
        rw [show s.val.val = α'.val from congrArg Subtype.val hsα, hstep]
        exact toSyn_shear_le hm_asc hij (by omega)
    · have hseq' : s.val.val = (σ s).val.val - r • Finsupp.single i 1 + r • Finsupp.single j 1 :=
        (congrArg Subtype.val (he_other s hsα)) ▸ hseq
      exact hseq' ▸ toSyn_shear_le hm_asc hij hr
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem degree_sub_single_add_single {α : Fin n →₀ ℕ} {i j : Fin n} (hαi : 0 < α i) :
    (α - Finsupp.single i 1 + Finsupp.single j 1).degree = α.degree := by
  have h1 : (α - Finsupp.single i 1) + Finsupp.single i 1 = α := by
    ext k; simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]
  have hdeg1 := congrArg Finsupp.degree h1
  rw [map_add, Finsupp.degree_single] at hdeg1
  rw [map_add, Finsupp.degree_single, hdeg1]

private noncomputable def swapFinsetEquiv {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∉ S) :
    S ≃ (insert b (S.erase a) : Finset α) where
  toFun s := if h : s.val = a then ⟨b, Finset.mem_insert_self _ _⟩
    else ⟨s.val, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, s.property⟩)⟩
  invFun t := if h : t.val = b then ⟨a, ha⟩
    else ⟨t.val, (Finset.mem_erase.mp ((Finset.mem_insert.mp t.property).resolve_left h)).2⟩
  left_inv s := by
    by_cases h : s.val = a
    · simp [h, Subtype.ext_iff]
    · have hne : s.val ≠ b := fun h2 ↦ hb (h2 ▸ s.property); simp [h, hne]
  right_inv t := by
    by_cases h : t.val = b
    · simp [h, Subtype.ext_iff]
    · have hne : t.val ≠ a :=
        (Finset.mem_erase.mp ((Finset.mem_insert.mp t.property).resolve_left h)).1
      simp [h, hne]

private theorem exists_finsetLexLt_swap {m : MonomialOrder (Fin n)} {q : ℕ}
    {S : Finset (degreeMonomials n q)} {α' β' : degreeMonomials n q}
    (hαS : α' ∈ S) (hβS : β' ∉ S) (hlt : m.toSyn α'.val < m.toSyn β'.val) :
    ∃ (T : Finset (degreeMonomials n q)) (e : S ≃ T),
      FinsetLexLt m (S.image Subtype.val) (T.image Subtype.val) ∧
      (e ⟨α', hαS⟩).val = β' ∧
      ∀ s : S, s.val ≠ α' → (e s).val = s.val := by
  classical
  refine ⟨insert β' (S.erase α'), swapFinsetEquiv hαS hβS, ?_,
    by simp [swapFinsetEquiv], fun s hs ↦ by simp [swapFinsetEquiv, hs]⟩
  refine ⟨β'.val, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), fun h ↦ hβS (by
      obtain ⟨γ, hγ, heq⟩ := Finset.mem_image.mp h
      exact (show γ = β' from Subtype.ext heq) ▸ hγ), fun δ hδ ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨γ, hγS, rfl⟩
    refine ⟨γ, Or.inr ⟨fun h ↦ ?_, hγS⟩, rfl⟩
    subst h
    exact lt_irrefl _ (hlt.trans hδ)
  · rintro ⟨γ, rfl | ⟨_, hγS⟩, rfl⟩
    · exact False.elim (lt_irrefl _ hδ)
    · exact ⟨γ, hγS, rfl⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem genericInitialIdeal_stronglyStable_step_aux [Infinite K]
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending) (hm_wt : m.HasDegreeWeight)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {q : ℕ} {α' β' : degreeMonomials n q}
    (hα : monomial α'.val (1 : K) ∈ m.genericInitialIdeal I)
    (hβ_not : monomial β'.val (1 : K) ∉ m.genericInitialIdeal I)
    {i j : Fin n} (hij : i < j)
    (hβeq : β'.val = α'.val - Finsupp.single i 1 + Finsupp.single j 1) (hαi : 0 < α'.val i) :
    (α'.val i : K) = 0 := by
  have hαS : α' ∈ genericPivotCols m I q := (mem_genericPivotCols_iff hI).mpr hα
  have hβS : β' ∉ genericPivotCols m I q := fun h ↦ hβ_not ((mem_genericPivotCols_iff hI).mp h)
  have hαltβ : m.toSyn α'.val < m.toSyn β'.val := by
    rw [hβeq]
    have h1 := toSyn_shear_lt hm_asc hij Nat.one_pos hαi
    rwa [one_smul, one_smul] at h1
  obtain ⟨T, e, hltST, heα, he_other⟩ := exists_finsetLexLt_swap hαS hβS hαltβ
  have hB : IsUnit (Matrix.transvection i j (1 : K)).det := by
    rw [Matrix.det_transvection_of_ne i j (ne_of_lt hij) 1]; exact isUnit_one
  have hdet0 := det_monomialAction_eq_zero_of_lt hm_wt hI q (Matrix.transvection i j 1) hB e hltST
  have hdet_eq := det_submatrix_monomialAction_transvection_swap (K := K) hm_asc hij
    hβeq hαi hαS hβS e heα he_other
  exact hdet_eq.symm.trans hdet0

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Strong stability in characteristic 0** (Galligo's theorem). Over a field `K` of characteristic
0, if `monomial α 1 ∈ Gin_m(I)` and `i < j` with `0 < α i`, then
`monomial (α - single i 1 + single j 1) 1 ∈ Gin_m(I)`. -/
theorem genericInitialIdeal_stronglyStable_step [CharZero K]
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending) (hm_wt : m.HasDegreeWeight)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {α : Fin n →₀ ℕ} (hα : monomial α (1 : K) ∈ m.genericInitialIdeal I)
    {i j : Fin n} (hij : i < j) (hαi : 0 < α i) :
    monomial (α - Finsupp.single i 1 + Finsupp.single j 1) (1 : K) ∈
      m.genericInitialIdeal I := by
  by_contra hβ_not
  let α' : degreeMonomials n α.degree := ⟨α, mem_degreeMonomials.mpr rfl⟩
  let β' : degreeMonomials n α.degree :=
    ⟨α - Finsupp.single i 1 + Finsupp.single j 1,
      mem_degreeMonomials.mpr (degree_sub_single_add_single hαi)⟩
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hαi))
    (genericInitialIdeal_stronglyStable_step_aux hm_asc hm_wt hI (α' := α') (β' := β')
      hα hβ_not hij rfl hαi)

end BorelGalligo

end MonomialOrder
