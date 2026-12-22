module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ModularityLifting.RealCyclotomicUnits
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Dedekind Group Determinant and Two-Power Dirichlet `L`-Value Logarithm Sums

This module establishes the analytic-algebraic regulator identities underlying Sinnott's circular
unit index formula in `2`-power cyclotomic extensions:

1. **Dedekind group determinant for unit regulators** (`Matrix.norm_det_dedekind_matrix`): for any
   finite commutative group `G` and `f : G → ℝ`, the matrix with `1`-row all `1`'s and `τ ≠ 1` row
   `f (τ * σ) - f σ` has determinant norm `|G| * ∏_{χ ≠ 1} ‖∑_{σ ∈ G} χ(σ) f(σ)‖`.
2. **Primitive even Dirichlet `L(1, ψ)` logarithm formula**: for any primitive even nontrivial
   Dirichlet character `ψ` modulo `N ≥ 1`, `‖gaussSum ψ ZMod.stdAddChar‖ = √N` and
   `gaussSum ψ⁻¹ ZMod.stdAddChar * LFunction ψ 1` equals the negative cyclotomic logarithm sum over
   `(ZMod N)ˣ` (`DirichletCharacter.gaussSum_mul_LFunction_one_of_even_isPrimitive`,
   `DirichletCharacter.norm_LFunction_one_of_even_isPrimitive`).
3. **Two-power conductor classification, cyclotomic coset reduction, and nonvanishing**: every even
   nontrivial character `ψ` modulo `2 ^ n` has conductor `2 ^ m` with `3 ≤ m ≤ n`
   (`DirichletCharacter.conductor_twoPow_even_ne_one`); summing `log ‖1 - ζ_r^k z‖` over `r`-th
   roots of unity (`Complex.prod_one_sub_exp_shift`, `Real.sum_log_norm_one_sub_exp_shift`) reduces
   the `(ZMod (2 ^ n))ˣ` logarithm sum of `ψ` to the primitive `(ZMod ψ.conductor)ˣ` logarithm sum
   (`DirichletCharacter.sum_log_norm_twoPow_eq_primitive`), yielding its exact norm
   `√ψ.conductor * ‖LFunction ψ 1‖` (`DirichletCharacter.norm_sum_log_norm_twoPow`) and
   nonvanishing (`DirichletCharacter.sum_log_norm_twoPow_ne_zero`).

## Main declarations

- `Matrix.norm_det_dedekind_matrix`: Dedekind group determinant identity for finite abelian groups.
- `DirichletCharacter.gaussSum_mul_LFunction_one_of_even_isPrimitive`,
  `DirichletCharacter.norm_LFunction_one_of_even_isPrimitive`: explicit cyclotomic logarithm
  formula and norm formula for `L(1, ψ)` of primitive even nontrivial Dirichlet characters.
- `Complex.prod_one_sub_exp_shift`, `Real.sum_log_norm_one_sub_exp_shift`: root-of-unity shift
  factorization of `1 - z ^ r` and its logarithmic norm sum.
- `DirichletCharacter.conductor_twoPow_even_ne_one`,
  `DirichletCharacter.sum_log_norm_twoPow_eq_primitive`,
  `DirichletCharacter.norm_sum_log_norm_twoPow`,
  `DirichletCharacter.sum_log_norm_twoPow_ne_zero`: `2`-power conductor lower bound, coset
  reduction to `ψ.primitiveCharacter`, exact norm formula, and nonvanishing at `s = 1`.
-/

public section

open scoped ComplexConjugate

namespace Matrix

/-! ### 1. Dedekind Group Determinant -/

private lemma sum_char_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ σ : G, (χ σ : ℂ) = 0 := by
  have hne : ∃ τ : G, (χ τ : ℂ) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext fun τ ↦ Units.ext (hall τ))
  obtain ⟨τ, hτ⟩ := hne
  have hmul : (χ τ : ℂ) * ∑ σ : G, (χ σ : ℂ) = ∑ σ : G, (χ σ : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    simp [map_mul]
  have hsub : ((χ τ : ℂ) - 1) * ∑ σ : G, (χ σ : ℂ) = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hτ)

private lemma norm_det_charMatrix_ne_zero {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (e : G ≃ (G →* ℂˣ)) :
    ‖(Matrix.of fun σ ρ : G ↦ (e ρ σ : ℂ)).det‖ ≠ 0 := by
  let U : Matrix G G ℂ := Matrix.of fun σ ρ ↦ (e ρ σ : ℂ)
  have hUU : U.conjTranspose * U = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
    ext ρ₁ ρ₂
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have hterm (σ : G) : U.conjTranspose ρ₁ σ * U σ ρ₂ = (((e ρ₁)⁻¹ * e ρ₂) σ : ℂ) := by
      simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, Complex.star_def,
        MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
      have hunit : ‖(e ρ₁ σ : ℂ)‖ = 1 := by
        have hpow : (e ρ₁ σ) ^ Fintype.card G = 1 := by
          rw [← map_pow, pow_card_eq_one, map_one]
        have h1 := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) hpow
        simp only [Units.val_pow_eq_pow_val, Units.val_one, norm_pow, norm_one] at h1
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1
      have hconj : conj (e ρ₁ σ : ℂ) = (e ρ₁ σ : ℂ)⁻¹ := by
        have hmul : (e ρ₁ σ : ℂ) * conj (e ρ₁ σ : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
        exact eq_inv_of_mul_eq_one_right hmul
      rw [hconj]
    simp_rw [hterm]
    by_cases hρ : ρ₁ = ρ₂
    · subst hρ; simp [inv_mul_cancel]
    · simp only [hρ, ↓reduceIte, smul_zero]
      exact sum_char_eq_zero_of_ne_one fun h ↦ hρ (e.injective (inv_mul_eq_one.mp h))
  have hdetUU := congrArg Matrix.det hUU
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
    Matrix.det_one, mul_one] at hdetUU
  intro h0
  have hU0 : U.det = 0 := norm_eq_zero.mp h0
  rw [hU0, mul_zero] at hdetUU
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hdetUU.symm

/-- **Dedekind group determinant identity** for unit regulator matrices: for any finite commutative
group `G` and `f : G → ℝ`, the `G × G` complex matrix with row `1` equal to `1` and row `τ ≠ 1`
equal to `f (τ * σ) - f σ` has determinant norm
`|G| * ∏ χ ∈ univ.erase 1, ‖∑ σ : G, χ σ * f σ‖`. -/
theorem norm_det_dedekind_matrix {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)] (f : G → ℝ) :
    ‖(Matrix.of fun τ σ : G ↦
        if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)).det‖ =
      (Fintype.card G : ℝ) *
        ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
  have hne_exp : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have henough : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  have hcard_dual : Fintype.card (G →* ℂˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  have he_ex : ∃ e : G ≃ (G →* ℂˣ), e 1 = 1 := by
    let e0 : G ≃ (G →* ℂˣ) := Fintype.equivOfCardEq hcard_dual.symm
    exact ⟨e0.trans (Equiv.swap (e0 1) 1), by simp⟩
  obtain ⟨e, he1⟩ := he_ex
  let M : Matrix G G ℂ := Matrix.of fun τ σ ↦
    if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)
  let U : Matrix G G ℂ := Matrix.of fun σ ρ ↦ (e ρ σ : ℂ)
  let W : Matrix G G ℂ := Matrix.of fun τ ρ ↦ (e ρ τ⁻¹ : ℂ)
  let L : Matrix G G ℂ := Matrix.of fun τ ρ ↦ if τ = ρ then 1 else if ρ = 1 then -1 else 0
  let R : Matrix G G ℂ := Matrix.of fun ρ₁ ρ₂ ↦ if ρ₁ = ρ₂ then 1 else if ρ₁ = 1 then -1 else 0
  let D : G → ℂ := fun ρ ↦
    if ρ = 1 then (Fintype.card G : ℂ) else ∑ σ : G, (e ρ σ : ℂ) * (f σ : ℂ)
  have hfact : M * U = L * W * R * Matrix.diagonal D := by
    ext τ ρ
    have hLWR : (L * W * R) τ ρ =
        if ρ = 1 then (if τ = 1 then 1 else 0)
        else if τ = 1 then 0 else (e ρ τ⁻¹ : ℂ) - 1 := by
      have hLW (τ' ρ' : G) : (L * W) τ' ρ' =
          if τ' = 1 then (1 : ℂ) else (e ρ' τ'⁻¹ : ℂ) - 1 := by
        rw [Matrix.mul_apply]
        by_cases hτ' : τ' = 1
        · subst hτ'
          rw [Finset.sum_eq_single (1 : G)]
          · simp [L, W]
          · intro x _ hx; simp [L, hx, Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hτ', ↓reduceIte]
          have hsum : ∑ x : G, L τ' x * W x ρ' = L τ' τ' * W τ' ρ' + L τ' 1 * W 1 ρ' := by
            rw [← Finset.sum_subset (Finset.subset_univ {τ', 1})]
            · rw [Finset.sum_pair hτ']
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [L, Ne.symm hx.1, hx.2]
          rw [hsum]; simp [L, W, hτ']; ring
      rw [Matrix.mul_apply]
      by_cases hρ : ρ = 1
      · subst hρ
        rw [Finset.sum_eq_single (1 : G)]
        · rw [hLW]; simp [R, he1]
        · intro x _ hx; simp [R, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hρ, ↓reduceIte]
        have hsum : ∑ x : G, (L * W) τ x * R x ρ =
            (L * W) τ ρ * R ρ ρ + (L * W) τ 1 * R 1 ρ := by
          rw [← Finset.sum_subset (Finset.subset_univ {ρ, 1})]
          · rw [Finset.sum_pair hρ]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [R, hx.1, hx.2]
        rw [hsum, hLW τ ρ, hLW τ 1]
        by_cases hτ : τ = 1
        · simp [R, hτ, Ne.symm hρ]
        · simp [R, hτ, he1, Ne.symm hρ]
    rw [Matrix.mul_diagonal, hLWR, Matrix.mul_apply]
    by_cases hρ : ρ = 1
    · subst hρ
      by_cases hτ : τ = 1
      · subst hτ; simp [M, U, D, he1]
      · simp only [M, U, D, Matrix.of_apply, he1, hτ, ↓reduceIte, MonoidHom.one_apply,
          Units.val_one, mul_one, zero_mul, Complex.ofReal_sub, Finset.sum_sub_distrib]
        have hshift : ∑ σ : G, (f (τ * σ) : ℂ) = ∑ σ : G, (f σ : ℂ) :=
          Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
        rw [hshift, sub_self]
    · have heρ_ne : e ρ ≠ 1 := fun h ↦ hρ (e.injective (h.trans he1.symm))
      by_cases hτ : τ = 1
      · subst hτ
        simp only [M, U, Matrix.of_apply, hρ, ↓reduceIte, one_mul, zero_mul]
        exact sum_char_eq_zero_of_ne_one heρ_ne
      · simp only [M, U, D, Matrix.of_apply, hτ, hρ, ↓reduceIte, Complex.ofReal_sub, sub_mul,
          Finset.sum_sub_distrib]
        have hshift : ∑ σ : G, (f (τ * σ) : ℂ) * (e ρ σ : ℂ) =
            (e ρ τ⁻¹ : ℂ) * ∑ σ : G, (e ρ σ : ℂ) * (f σ : ℂ) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
          simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
          have hinv : (e ρ τ⁻¹ : ℂ) * (e ρ τ : ℂ) = 1 := by
            rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
          linear_combination (f (τ * σ) : ℂ) * (e ρ σ : ℂ) * hinv.symm
        rw [hshift, show ∑ σ : G, (f σ : ℂ) * (e ρ σ : ℂ) =
          ∑ σ : G, (e ρ σ : ℂ) * (f σ : ℂ) from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
        ring
  have hdetL : L.det = 1 := by
    rw [L.twoBlockTriangular_det' (fun τ ↦ τ = 1) (fun i hi j hj ↦ by
      simp [L, hi, hj, Ne.symm hj])]
    have h1 : L.toBlock (fun τ ↦ τ = 1) (fun τ ↦ τ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, L, hi, hj, Matrix.one_apply]
    have h2 : L.toBlock (fun τ ↦ ¬ τ = 1) (fun τ ↦ ¬ τ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, L, hj, Matrix.one_apply]
    rw [h1, h2]
    convert (by rw [Matrix.det_one, Matrix.det_one, mul_one] :
      (1 : Matrix {τ : G // τ = 1} _ ℂ).det * (1 : Matrix {τ : G // ¬τ = 1} _ ℂ).det = 1)
  have hdetR : R.det = 1 := by
    rw [R.twoBlockTriangular_det (fun ρ ↦ ρ = 1) (fun i hi j hj ↦ by
      simp [R, hi, hj])]
    have h1 : R.toBlock (fun ρ ↦ ρ = 1) (fun ρ ↦ ρ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, R, hi, hj, Matrix.one_apply]
    have h2 : R.toBlock (fun ρ ↦ ¬ ρ = 1) (fun ρ ↦ ¬ ρ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, R, hi, Matrix.one_apply]
    rw [h1, h2]
    convert (by rw [Matrix.det_one, Matrix.det_one, mul_one] :
      (1 : Matrix {ρ : G // ρ = 1} _ ℂ).det * (1 : Matrix {ρ : G // ¬ρ = 1} _ ℂ).det = 1)
  have hnormW : ‖W.det‖ = ‖U.det‖ := by
    have hW : W = U.submatrix (Equiv.inv G) id := by ext τ ρ; rfl
    rw [hW, Matrix.det_permute, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.inv G)) with h | h <;> simp [h]
  have hnormU_ne : ‖U.det‖ ≠ 0 := norm_det_charMatrix_ne_zero e
  have hdet_eq := congrArg (fun A ↦ ‖A.det‖) hfact
  simp only [Matrix.det_mul, Matrix.det_diagonal, hdetL, hdetR, one_mul, mul_one, norm_mul,
    hnormW, norm_prod] at hdet_eq
  rw [mul_comm ‖U.det‖] at hdet_eq
  have hM := mul_right_cancel₀ hnormU_ne hdet_eq
  rw [hM, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G))]
  have hD1 : ‖D 1‖ = (Fintype.card G : ℝ) := by simp [D]
  rw [hD1]
  congr 1
  refine Finset.prod_nbij' (fun ρ ↦ e ρ) (fun χ ↦ e.symm χ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    refine Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hρ).1 (e.injective (h.trans he1.symm)),
        Finset.mem_univ _⟩
  · intro χ hχ
    refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hχ).1 (by
      rw [← he1, ← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩
  · intro ρ _; exact e.symm_apply_apply ρ
  · intro χ _; exact e.apply_symm_apply χ
  · intro ρ hρ
    have hρ1 : ρ ≠ 1 := (Finset.mem_erase.mp hρ).1
    simp [D, hρ1]

end Matrix

/-! ### 2. Primitive Even Dirichlet `L(1, ψ)` Logarithm Formula -/

namespace DirichletCharacter

/-- **Explicit cyclotomic logarithm formula for `DirichletCharacter.LFunction ψ 1`** of a primitive
even nontrivial complex Dirichlet character `ψ` modulo `N ≥ 1`. -/
theorem gaussSum_mul_LFunction_one_of_even_isPrimitive {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hψ : ψ.IsPrimitive) (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    gaussSum ψ⁻¹ ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 =
      -∑ a : (ZMod N)ˣ,
        ψ⁻¹ (a : ZMod N) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((a : ZMod N).val : ℝ) / N))‖ : ℝ) : ℂ) := by
  have hN1 : 1 < N := by
    by_contra! hle
    have h1 : N = 1 := le_antisymm hle (Nat.pos_of_ne_zero (NeZero.ne N))
    have hcond : ψ.conductor = 1 := hψ.trans h1
    exact hψ_ne (eq_one_iff_conductor_eq_one.mpr hcond)
  have hfact : Fact (1 < N) := ⟨hN1⟩
  let ψ' : DirichletCharacter ℂ N := ψ⁻¹
  have hψ_inv_prim : ψ'.IsPrimitive := by
    rw [IsPrimitive, conductor_inv]
    exact hψ
  have hψ_inv_even : ψ'.Even := by
    rw [DirichletCharacter.Even]
    change ψ⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv', hψ_even, inv_one]
  have hdft_eq : (ZMod.dft (⇑ψ') : ZMod N → ℂ) =
      fun k ↦ gaussSum ψ' ZMod.stdAddChar * ψ k := by
    ext k
    rw [hψ_inv_prim.fourierTransform_eq_inv_mul_gaussSum]
    have hinv : ψ'⁻¹ = ψ := inv_inv ψ
    rw [hinv]
    have hneg : ψ (-k) = ψ k := by
      rw [← neg_one_mul, map_mul, hψ_even, one_mul]
    rw [hneg, mul_comm]
  have hlhs : ZMod.LFunction (ZMod.dft (⇑ψ')) 1 =
      gaussSum ψ' ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 := by
    rw [hdft_eq, DirichletCharacter.LFunction, ZMod.LFunction, ZMod.LFunction]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  change gaussSum ψ' ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 = _
  rw [← hlhs, ZMod.LFunction_dft (⇑ψ') (Or.inl (MulChar.map_zero ψ'))]
  have hpair : ∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1 =
      ∑ j : ZMod N, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
    have hneg_sum : ∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1 =
        ∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle j) 1 := by
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j ↦ ?_
      simp only [Equiv.neg_apply]
      have hje : ψ' (-j) = ψ' j := by rw [← neg_one_mul, map_mul, hψ_inv_even, one_mul]
      rw [hje]
    have h2 : (2 : ℂ) * ∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1 =
        (2 : ℂ) * ∑ j : ZMod N, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
      calc (2 : ℂ) * ∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1
          = (∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle j) 1) +
              (∑ j : ZMod N, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1) := by
            rw [← hneg_sum]; ring
        _ = ∑ j : ZMod N, ψ' j *
              (HurwitzZeta.expZeta (ZMod.toAddCircle j) 1 +
                HurwitzZeta.expZeta (-ZMod.toAddCircle j) 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_neg, ← mul_add]
        _ = (2 : ℂ) * ∑ j : ZMod N, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [HurwitzZeta.cosZeta_eq]; ring
    exact mul_left_cancel₀ two_ne_zero h2
  rw [hpair, ← Finset.sum_neg_distrib]
  have hdrop : ∑ j : ZMod N, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 =
      ∑ a : (ZMod N)ˣ,
        ψ' (a : ZMod N) * HurwitzZeta.cosZeta (ZMod.toAddCircle (a : ZMod N)) 1 := by
    have hsub : ∑ j : ZMod N, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 =
        ∑ j ∈ (Finset.univ : Finset (ZMod N)).filter (fun j ↦ j.val.Coprime N),
          ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
      have hnu : ¬ IsUnit j := by
        rintro ⟨u, rfl⟩
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ZMod.val_coe_unit_coprime u⟩)
      rw [MulChar.map_nonunit _ hnu, zero_mul]
    rw [hsub]
    refine (Finset.sum_nbij (fun a : (ZMod N)ˣ ↦ (a : ZMod N)) ?_ ?_ ?_ ?_).symm
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ZMod.val_coe_unit_coprime a⟩
    · intro a _ b _ hab
      exact Units.ext hab
    · intro j hj
      have hcop : j.val.Coprime N := (Finset.mem_filter.mp hj).2
      refine ⟨ZMod.unitOfCoprime j.val hcop, Finset.mem_univ _, ?_⟩
      dsimp only
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro _ _
      rfl
  rw [hdrop]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hval_pos : 0 < (a : ZMod N).val :=
    Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero (a : ZMod N)).mp h0)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha0 : (0 : ℝ) < ((a : ZMod N).val : ℝ) / N := div_pos (by exact_mod_cast hval_pos) hN_pos
  have ha1 : ((a : ZMod N).val : ℝ) / N < 1 :=
    (div_lt_one hN_pos).mpr (by exact_mod_cast ZMod.val_lt (a : ZMod N))
  rw [ZMod.toAddCircle_apply, Iwasawa.cosZeta_apply_one ha0 ha1]
  push_cast
  ring

/-- Norm of `DirichletCharacter.LFunction ψ 1` for a primitive even nontrivial Dirichlet character
`ψ` modulo `N ≥ 1`. -/
theorem norm_LFunction_one_of_even_isPrimitive {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hψ : ψ.IsPrimitive) (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    ‖DirichletCharacter.LFunction ψ 1‖ =
      (1 / Real.sqrt N) *
        ‖∑ a : (ZMod N)ˣ, ψ⁻¹ (a : ZMod N) *
            ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              (((a : ZMod N).val : ℝ) / N))‖ : ℝ) : ℂ)‖ := by
  have hψ_inv_prim : ψ⁻¹.IsPrimitive := by
    rw [IsPrimitive, conductor_inv]
    exact hψ
  have h := congrArg norm (gaussSum_mul_LFunction_one_of_even_isPrimitive hψ hψ_even hψ_ne)
  rw [norm_mul, norm_gaussSum_stdAddChar hψ_inv_prim, norm_neg] at h
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne']
  exact h.symm

end DirichletCharacter

/-! ### 3. Cyclotomic Shift Product and Two-Power Coset Reduction -/

namespace Complex

/-- **Root-of-unity shift factorization**: for any `r ≥ 1` and `z : ℂ`,
`∏ k : Fin r, (1 - exp(2πi k / r) * z) = 1 - z ^ r`. -/
theorem prod_one_sub_exp_shift {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    ∏ k : Fin r,
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (r : ℂ)) * z) =
      1 - z ^ r := by
  have hr_pos : 0 < r := hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ : IsPrimitiveRoot ζ r := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp r hr_ne
  have hpoly := X_pow_sub_C_eq_prod hζ hr_pos (rfl : z ^ r = z ^ r)
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    one_pow, Polynomial.eval_prod] at heval
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦
    1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ)) * z), heval]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpow : ζ ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (r : ℂ)) := by
    dsimp only [ζ]
    rw [← exp_natCast_mul]
    congr 1
    ring
  rw [hpow]

end Complex

namespace Real

/-- **Logarithmic root-of-unity shift sum**: for `r ≥ 1` and `z : ℂ` with `z ^ r ≠ 1`,
`∑ k : Fin r, log ‖1 - exp(2πi k / r) * z‖ = log ‖1 - z ^ r‖`. -/
theorem sum_log_norm_one_sub_exp_shift {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : z ^ r ≠ 1) :
    ∑ k : Fin r,
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (r : ℂ)) * z‖ =
      Real.log ‖1 - z ^ r‖ := by
  have hprod := Complex.prod_one_sub_exp_shift hr z
  have h1zr : 1 - z ^ r ≠ 0 := sub_ne_zero.mpr hz.symm
  have hprod_ne :
      ∏ k : Fin r,
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (r : ℂ)) * z) ≠ 0 :=
    hprod ▸ h1zr
  have hfac_ne (k : Fin r) :
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (r : ℂ)) * z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hprod_ne k (Finset.mem_univ k))
  rw [← hprod, norm_prod, Real.log_prod fun k _ ↦ hfac_ne k]

end Real

namespace DirichletCharacter

private lemma eq_one_of_level_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  ext u
  have hu : u = 1 := Subsingleton.elim u 1
  rw [hu, Units.val_one, map_one, map_one]

private lemma eq_one_of_level_four_of_neg_one {χ : DirichletCharacter ℂ 4}
    (h : χ (-1 : ZMod 4) = 1) : χ = 1 := by
  ext u
  have hlt : (u : ZMod 4).val < 4 := ZMod.val_lt (u : ZMod 4)
  have hcop : (u : ZMod 4).val.Coprime 4 := ZMod.val_coe_unit_coprime u
  have hval : (u : ZMod 4).val = 1 ∨ (u : ZMod 4).val = 3 := by
    interval_cases hv : (u : ZMod 4).val
    · simp at hcop
    · exact Or.inl rfl
    · exfalso; exact (by decide : ¬ Nat.Coprime 2 4) hcop
    · exact Or.inr rfl
  rcases hval with hv1 | hv3
  · have hu1 : (u : ZMod 4) = 1 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod 4), hv1, Nat.cast_one]
    rw [hu1, map_one, map_one]
  · have hu3 : (u : ZMod 4) = -1 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod 4), hv3]
      decide
    rw [hu3, h, MulChar.one_apply isUnit_one.neg]

/-- Every even nontrivial Dirichlet character modulo `2 ^ n` has conductor `2 ^ m` with
`3 ≤ m ≤ n` (in particular, `n ≥ 3`). -/
theorem conductor_twoPow_even_ne_one {n : ℕ}
    {ψ : DirichletCharacter ℂ (2 ^ n)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    ∃ m, 3 ≤ m ∧ m ≤ n ∧ ψ.conductor = 2 ^ m := by
  obtain ⟨m, hmn, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ψ.conductor_dvd_level
  refine ⟨m, ?_, hmn, hm_eq⟩
  by_contra! hm_lt
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hψ_ne (eq_one_iff_conductor_eq_one.mpr hm_eq)
  · have hprim1 : ∀ (c : ℕ) (χ : DirichletCharacter ℂ c), c = 2 → χ = 1 := by
      rintro _ χ rfl
      exact eq_one_of_level_two χ
    have h0 : ψ.primitiveCharacter = 1 := hprim1 ψ.conductor ψ.primitiveCharacter hm_eq
    have hψ1 : ψ = 1 := by
      rw [← ψ.changeLevel_primitiveCharacter, h0, map_one]
    exact hψ_ne hψ1
  · have hneg1 : ψ.primitiveCharacter (-1 : ZMod ψ.conductor) = 1 := by
      have hcop : IsCoprime (-1 : ℤ) (2 ^ n : ℕ) := isCoprime_one_left.neg_left
      have heq := ψ.primitiveCharacter_apply_of_isCoprime hcop
      simp only [Int.cast_neg, Int.cast_one] at heq
      exact heq.trans hψ_even
    have hprim1 : ∀ (c : ℕ) (χ : DirichletCharacter ℂ c),
        c = 4 → χ (-1 : ZMod c) = 1 → χ = 1 := by
      rintro _ χ rfl h
      exact eq_one_of_level_four_of_neg_one h
    have h0 : ψ.primitiveCharacter = 1 := hprim1 ψ.conductor ψ.primitiveCharacter hm_eq hneg1
    have hψ1 : ψ = 1 := by
      rw [← ψ.changeLevel_primitiveCharacter, h0, map_one]
    exact hψ_ne hψ1

private lemma exp_two_pi_I_val_div_ne_one {f : ℕ} (hf_gt1 : 1 < f) (b : (ZMod f)ˣ) :
    Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod f).val : ℝ) / f)) ≠ 1 := by
  have : NeZero f := ⟨by omega⟩
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hbk_c : ((((b : ZMod f).val : ℝ) / f : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc (2 * Real.pi * Complex.I : ℂ) * (((b : ZMod f).val : ℝ) / f : ℝ)
        = 2 * Real.pi * Complex.I * (((b : ZMod f).val : ℝ) / f) := by push_cast; ring
      _ = k * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * k := by ring
  have hbk : ((b : ZMod f).val : ℝ) / f = (k : ℝ) := by exact_mod_cast hbk_c
  have hb_pos : 0 < (b : ZMod f).val := by
    have : Fact (1 < f) := ⟨hf_gt1⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ b.ne_zero ((ZMod.val_eq_zero (b : ZMod f)).mp h0)
  have hf_pos : 0 < f := by omega
  have hf_r_pos : (0 : ℝ) < f := by exact_mod_cast hf_pos
  have h0_lt : (0 : ℝ) < (k : ℝ) := by
    rw [← hbk]
    exact div_pos (by exact_mod_cast hb_pos) hf_r_pos
  have h_lt1 : (k : ℝ) < 1 := by
    rw [← hbk, div_lt_one hf_r_pos]
    exact_mod_cast ZMod.val_lt (b : ZMod f)
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0_lt
  have hk1 : k < 1 := by exact_mod_cast h_lt1
  omega

/-- **Two-power coset reduction**: for any even nontrivial Dirichlet character `ψ` modulo `2 ^ n`,
the `(ZMod (2 ^ n))ˣ` cyclotomic logarithm sum of `ψ` reduces directly to the
`(ZMod ψ.conductor)ˣ` cyclotomic logarithm sum of `ψ.primitiveCharacter`. -/
theorem sum_log_norm_twoPow_eq_primitive {n : ℕ}
    {ψ : DirichletCharacter ℂ (2 ^ n)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
    ∑ a : (ZMod (2 ^ n))ˣ,
        ψ⁻¹ (a : ZMod (2 ^ n)) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((a : ZMod (2 ^ n)).val : ℝ) / (2 ^ n)))‖ : ℝ) : ℂ) =
      ∑ b : (ZMod ψ.conductor)ˣ,
        ψ.primitiveCharacter⁻¹ (b : ZMod ψ.conductor) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((b : ZMod ψ.conductor).val : ℝ) / ψ.conductor))‖ : ℝ) : ℂ) := by
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  obtain ⟨m, hm3, hmn, hcond⟩ := conductor_twoPow_even_ne_one hψ_even hψ_ne
  set f : ℕ := ψ.conductor
  have hf_pos : 0 < f := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have hf_gt1 : 1 < f := by
    rw [show f = 2 ^ m from hcond]
    exact one_lt_pow₀ (by decide) (by omega)
  set r : ℕ := 2 ^ (n - m)
  have hr1 : 1 ≤ r := Nat.one_le_pow (n - m) 2 (by decide)
  have hf_mul_r : f * r = 2 ^ n := by
    rw [show f = 2 ^ m from hcond, show r = 2 ^ (n - m) from rfl, ← pow_add,
      Nat.add_sub_of_le hmn]
  have hdvd : f ∣ 2 ^ n := ψ.conductor_dvd_level
  have hcop_lift (b : (ZMod f)ˣ) (k : Fin r) :
      ((b : ZMod f).val + (k : ℕ) * f).Coprime (2 ^ n) := by
    have hcop_f : (b : ZMod f).val.Coprime f := ZMod.val_coe_unit_coprime b
    have h2_dvd_f : 2 ∣ f := by
      rw [show f = 2 ^ m from hcond]
      exact dvd_pow_self 2 (by omega)
    have hcop_2 : (b : ZMod f).val.Coprime 2 := hcop_f.of_dvd_right h2_dvd_f
    have hcop_sum_2 : ((b : ZMod f).val + (k : ℕ) * f).Coprime 2 := by
      obtain ⟨c, hc⟩ := h2_dvd_f
      have hrewrite : (b : ZMod f).val + (k : ℕ) * f = (b : ZMod f).val + ((k : ℕ) * c) * 2 := by
        calc (b : ZMod f).val + (k : ℕ) * f
            = (b : ZMod f).val + (k : ℕ) * (2 * c) :=
              congrArg (fun t ↦ (b : ZMod f).val + (k : ℕ) * t) hc
          _ = (b : ZMod f).val + ((k : ℕ) * c) * 2 := by ring
      rw [hrewrite]
      exact (Nat.coprime_add_mul_right_left (b : ZMod f).val 2 ((k : ℕ) * c)).mpr hcop_2
    exact hcop_sum_2.pow_right n
  let toUnit : (ZMod f)ˣ × Fin r → (ZMod (2 ^ n))ˣ :=
    fun p ↦ ZMod.unitOfCoprime ((p.1 : ZMod f).val + (p.2 : ℕ) * f) (hcop_lift p.1 p.2)
  have htoUnit_val (b : (ZMod f)ˣ) (k : Fin r) :
      (toUnit (b, k) : ZMod (2 ^ n)).val = (b : ZMod f).val + (k : ℕ) * f := by
    have hlt_b : (b : ZMod f).val < f := ZMod.val_lt (b : ZMod f)
    have hlt_k : (k : ℕ) + 1 ≤ r := k.isLt
    have hlt_sum : (b : ZMod f).val + (k : ℕ) * f < 2 ^ n := by
      calc (b : ZMod f).val + (k : ℕ) * f
          < f + (k : ℕ) * f := by omega
        _ = ((k : ℕ) + 1) * f := by ring
        _ ≤ r * f := Nat.mul_le_mul_right f hlt_k
        _ = 2 ^ n := by rw [mul_comm, hf_mul_r]
    change (ZMod.unitOfCoprime _ (hcop_lift b k) : ZMod (2 ^ n)).val = _
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt_sum]
  let fromUnit : (ZMod (2 ^ n))ˣ → (ZMod f)ˣ × Fin r :=
    fun a ↦ (ZMod.unitsMap hdvd a, ⟨(a : ZMod (2 ^ n)).val / f, by
      refine Nat.div_lt_of_lt_mul ?_
      rw [hf_mul_r]
      exact ZMod.val_lt (a : ZMod (2 ^ n))⟩)
  let equivUnits : (ZMod f)ˣ × Fin r ≃ (ZMod (2 ^ n))ˣ :=
    { toFun := toUnit
      invFun := fromUnit
      left_inv := fun ⟨b, k⟩ ↦ by
        refine Prod.ext (Units.ext ?_) (Fin.ext ?_)
        · dsimp only [fromUnit]
          rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
          rw [← ZMod.natCast_zmod_val (toUnit (b, k) : ZMod (2 ^ n)), htoUnit_val,
            Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, map_natCast, map_natCast]
          have hf0 : (f : ZMod f) = 0 := ZMod.natCast_self f
          rw [hf0, mul_zero, add_zero, ZMod.natCast_zmod_val]
        · dsimp only [fromUnit]
          rw [htoUnit_val, Nat.add_mul_div_right _ _ hf_pos,
            (Nat.div_eq_zero_iff.mpr (Or.inr (ZMod.val_lt (b : ZMod f)))), zero_add]
      right_inv := fun a ↦ by
        apply Units.ext
        apply ZMod.val_injective
        dsimp only [fromUnit]
        rw [htoUnit_val]
        have hmod : (ZMod.unitsMap hdvd a : ZMod f).val = (a : ZMod (2 ^ n)).val % f := by
          rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
          conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod (2 ^ n))]
          rw [map_natCast, ZMod.val_natCast]
        rw [hmod]
        exact Nat.mod_add_div' (a : ZMod (2 ^ n)).val f }
  rw [← equivUnits.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hchar (k : Fin r) :
      ψ⁻¹ (equivUnits (b, k) : ZMod (2 ^ n)) = ψ.primitiveCharacter⁻¹ (b : ZMod f) := by
    have hmap : ZMod.unitsMap hdvd (equivUnits (b, k)) = b :=
      congrArg Prod.fst (equivUnits.symm_apply_apply (b, k))
    have hψ_val : ψ (equivUnits (b, k) : ZMod (2 ^ n)) = ψ.primitiveCharacter (b : ZMod f) := by
      conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
      rw [changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, hmap,
        MulChar.coe_toUnitHom]
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hψ_val]
  simp_rw [hchar, ← Finset.mul_sum]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod f).val : ℝ) / (2 ^ n)))
  have hzr_eq : z ^ r =
      Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod f).val : ℝ) / f)) := by
    dsimp only [z]
    rw [← Complex.exp_natCast_mul]
    congr 1
    have hfr_c : (f : ℂ) * (r : ℂ) = (2 : ℂ) ^ n := by exact_mod_cast hf_mul_r
    have hf_c_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
    have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [← hfr_c]
    field_simp
  have hzr_ne : z ^ r ≠ 1 := hzr_eq ▸ exp_two_pi_I_val_div_ne_one hf_gt1 b
  have hterm_eq (k : Fin r) :
      Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
          (((equivUnits (b, k) : ZMod (2 ^ n)).val : ℝ) / (2 ^ n)))‖ =
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (r : ℂ)) * z‖ := by
    congr 2
    dsimp only [z]
    rw [← Complex.exp_add]
    congr 2
    change 2 * Real.pi * Complex.I * (((toUnit (b, k) : ZMod (2 ^ n)).val : ℝ) / (2 ^ n)) = _
    rw [htoUnit_val]
    have hfr_c : (f : ℂ) * (r : ℂ) = (2 : ℂ) ^ n := by exact_mod_cast hf_mul_r
    have hf_c_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
    have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [← hfr_c]
    field_simp
    ring
  simp_rw [hterm_eq]
  rw [Real.sum_log_norm_one_sub_exp_shift hr1 hzr_ne, hzr_eq]

private lemma LFunction_twoPow_eq_primitiveCharacter {n : ℕ}
    {ψ : DirichletCharacter ℂ (2 ^ n)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction ψ s =
      @DirichletCharacter.LFunction ψ.conductor ⟨ψ.conductor_ne_zero⟩ ψ.primitiveCharacter s := by
  obtain ⟨m, hm3, _, hcond⟩ := conductor_twoPow_even_ne_one hψ_even hψ_ne
  have hf_ne : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hψ0_ne : ψ.primitiveCharacter ≠ 1 := by
    intro h0
    apply hψ_ne
    rw [← ψ.changeLevel_primitiveCharacter, h0, map_one]
  conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
  rw [LFunction_changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter (Or.inl hψ0_ne)]
  have hprod :
      ∏ p ∈ (2 ^ n).primeFactors, (1 - ψ.primitiveCharacter (p : ℕ) * (p : ℂ) ^ (-s)) = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 2 ^ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
      (hp_prime.dvd_of_dvd_pow hp_dvd)
    subst hp2
    have hnot_unit : ¬ IsUnit ((2 : ℕ) : ZMod ψ.conductor) := by
      rw [ZMod.isUnit_iff_coprime, hcond]
      intro hcop
      have h2_dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      have h21 : 2 ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl h2_dvd
      omega
    rw [MulChar.map_nonunit _ hnot_unit, zero_mul, sub_zero]
  rw [hprod, mul_one]

/-- **Exact norm of the `(ZMod (2 ^ n))ˣ` cyclotomic logarithm sum**: for any even nontrivial
Dirichlet character `ψ` modulo `2 ^ n`, the Euclidean norm of the `(ZMod (2 ^ n))ˣ` logarithm sum
equals `√ψ.conductor * ‖DirichletCharacter.LFunction ψ 1‖`. -/
theorem norm_sum_log_norm_twoPow {n : ℕ}
    {ψ : DirichletCharacter ℂ (2 ^ n)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    ‖∑ a : (ZMod (2 ^ n))ˣ,
        ψ⁻¹ (a : ZMod (2 ^ n)) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((a : ZMod (2 ^ n)).val : ℝ) / (2 ^ n)))‖ : ℝ) : ℂ)‖ =
      Real.sqrt ψ.conductor * ‖DirichletCharacter.LFunction ψ 1‖ := by
  have hf_ne : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hψ0_prim : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ0_even : ψ.primitiveCharacter.Even := by
    rw [DirichletCharacter.Even]
    have hcop : IsCoprime (-1 : ℤ) (2 ^ n : ℕ) := isCoprime_one_left.neg_left
    have heq := ψ.primitiveCharacter_apply_of_isCoprime hcop
    simp only [Int.cast_neg, Int.cast_one] at heq
    exact heq.trans hψ_even
  have hψ0_ne : ψ.primitiveCharacter ≠ 1 := by
    intro h0
    apply hψ_ne
    rw [← ψ.changeLevel_primitiveCharacter, h0, map_one]
  rw [sum_log_norm_twoPow_eq_primitive hψ_even hψ_ne]
  have hprim := congrArg norm
    (gaussSum_mul_LFunction_one_of_even_isPrimitive hψ0_prim hψ0_even hψ0_ne)
  have hψ0_inv_prim : ψ.primitiveCharacter⁻¹.IsPrimitive := by
    rw [IsPrimitive, conductor_inv]
    exact hψ0_prim
  rw [norm_mul, norm_gaussSum_stdAddChar hψ0_inv_prim, norm_neg] at hprim
  rw [← hprim, LFunction_twoPow_eq_primitiveCharacter hψ_even hψ_ne 1]

/-- **Nonvanishing of the `(ZMod (2 ^ n))ˣ` cyclotomic logarithm sum**: for any even nontrivial
Dirichlet character `ψ` modulo `2 ^ n`, its `(ZMod (2 ^ n))ˣ` logarithm sum is nonzero, by
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`. -/
theorem sum_log_norm_twoPow_ne_zero {n : ℕ}
    {ψ : DirichletCharacter ℂ (2 ^ n)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    ∑ a : (ZMod (2 ^ n))ˣ,
        ψ⁻¹ (a : ZMod (2 ^ n)) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((a : ZMod (2 ^ n)).val : ℝ) / (2 ^ n)))‖ : ℝ) : ℂ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_sum_log_norm_twoPow hψ_even hψ_ne]
  have hsqrt_ne : Real.sqrt ψ.conductor ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero)).ne'
  have hL_ne : DirichletCharacter.LFunction ψ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ_ne) (by simp)
  exact mul_ne_zero hsqrt_ne (norm_ne_zero_iff.mpr hL_ne)

end DirichletCharacter

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private def evenCharModEightIntHom : (ZMod 8)ˣ →* ℤˣ where
  toFun u := if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 7 then 1 else -1
  map_one' := by decide
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> decide

private noncomputable def evenCharModEight : DirichletCharacter ℂ 8 :=
  MulChar.ofUnitHom ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp evenCharModEightIntHom)

/-- Non-vacuity witness at `n = 3` (`2 ^ 3 = 8`): there exists an even nontrivial primitive
Dirichlet character modulo `8` with nonzero `(ZMod 8)ˣ` cyclotomic logarithm sum. -/
theorem exists_even_twoPow_three_sum_log_norm_ne_zero :
    ∃ ψ : DirichletCharacter ℂ (2 ^ 3),
      ψ.Even ∧ ψ ≠ 1 ∧ ψ.IsPrimitive ∧
      ∑ a : (ZMod (2 ^ 3))ˣ,
          ψ⁻¹ (a : ZMod (2 ^ 3)) *
            ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              (((a : ZMod (2 ^ 3)).val : ℝ) / (2 ^ 3)))‖ : ℝ) : ℂ) ≠ 0 := by
  let ψ : DirichletCharacter ℂ (2 ^ 3) := evenCharModEight
  have hψ_even : ψ.Even := by
    rw [DirichletCharacter.Even]
    let u7 : (ZMod 8)ˣ := ZMod.unitOfCoprime 7 (by decide)
    have hu7 : (-1 : ZMod 8) = (u7 : ZMod 8) := by
      dsimp only [u7]
      rw [ZMod.coe_unitOfCoprime]
      decide
    change evenCharModEight (-1 : ZMod 8) = 1
    rw [hu7, evenCharModEight, MulChar.ofUnitHom_coe]
    have h7 : evenCharModEightIntHom u7 = 1 := by decide
    simp [h7]
  have hψ_ne : ψ ≠ 1 := by
    intro h1
    let u3 : (ZMod 8)ˣ := ZMod.unitOfCoprime 3 (by decide)
    have heval := congrArg (fun χ : DirichletCharacter ℂ 8 ↦ χ (u3 : ZMod 8)) h1
    change evenCharModEight (u3 : ZMod 8) = (1 : DirichletCharacter ℂ 8) (u3 : ZMod 8) at heval
    rw [evenCharModEight, MulChar.ofUnitHom_coe, MulChar.one_apply u3.isUnit] at heval
    have h3 : evenCharModEightIntHom u3 = -1 := by decide
    simp only [MonoidHom.comp_apply, h3] at heval
    norm_num at heval
  obtain ⟨m, hm3, hmn, hcond⟩ :=
    DirichletCharacter.conductor_twoPow_even_ne_one (n := 3) hψ_even hψ_ne
  have hm_eq : m = 3 := le_antisymm hmn hm3
  have hprim : ψ.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, hcond, hm_eq]
  exact ⟨ψ, hψ_even, hψ_ne, hprim,
    DirichletCharacter.sum_log_norm_twoPow_ne_zero (n := 3) hψ_even hψ_ne⟩

end Witnesses
