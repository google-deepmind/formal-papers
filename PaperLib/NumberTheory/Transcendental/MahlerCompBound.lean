module

public import PaperLib.NumberTheory.Transcendental.MahlerMeasure

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Mahler Measure under Prime-Power Substitutions

This module establishes basic coefficient/product estimates for `Polynomial.mahlerMeasure` on
`ℤ[X]` and `ℂ[X]`, unitary scaling invariance `M(P(ζ X)) = M(P(X))` for `‖ζ‖ = 1`, and the
prime-power substitution divisibility bound: if `P₁, P₂, Q ∈ ℤ[X]` are nonzero with `P₁`
primitive, `r` is a prime with `P₁.natDegree ^ 2 < r`, `P₁ ∣ P₂`, and `P₂ = Q(X ^ r)`, then
`M(P₁) ^ r ≤ M(P₂)`. A concrete compiling counterexample demonstrates that the primitivity
hypothesis on `P₁` cannot be omitted.

## Main declarations

- `Polynomial.mahlerMeasure_comp_C_mul_X`, `Polynomial.logMahlerMeasure_comp_C_mul_X`:
  invariance of Mahler measure and logarithmic Mahler measure under `X ↦ ζ X` for `‖ζ‖ = 1`.
- `Polynomial.norm_coeff_le_two_pow_mul_mahlerMeasure`,
  `Polynomial.mahlerMeasure_map_intCast_le_sum_natAbs`,
  `Polynomial.le_mahlerMeasure_map_intCast_mul_left`,
  `Polynomial.le_mahlerMeasure_map_intCast_mul_right`,
  `Polynomial.mahlerMeasure_map_intCast_X_pow_mul`: coefficient, `ℓ¹`, product-monotonicity,
  and `X ^ k`-factorization properties for integer and complex Mahler measures.
- `Polynomial.mahlerMeasure_pow_le_of_dvd_comp_pow`: if `P₁, P₂, Q ∈ ℤ[X]` with `P₁ ≠ 0`,
  `P₁.IsPrimitive`, `P₂ ≠ 0`, `r` prime, `P₁.natDegree ^ 2 < r`, `P₁ ∣ P₂`, and
  `P₂ = Q.comp (X ^ r)`, then `M(P₁) ^ r ≤ M(P₂)`.
- `Polynomial.not_mahlerMeasure_pow_le_of_dvd_comp_pow_without_isPrimitive`: explicit
  counterexample (`P₁ = 2(X - 1)`, `P₂ = 2(X ^ 2 - 1)`, `r = 2`) showing `M(P₂) = 2 < 4 = M(P₁) ^ 2`
  when `P₁.IsPrimitive` is dropped.
- `Polynomial.mahlerMeasure_pow_le_of_dvd_comp_pow_witness`: concrete positive witness
  (`P₁ = X - 2`, `Q = X - 4`, `P₂ = X ^ 2 - 4`, `r = 2`).

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section CoefficientAndScalingHelpers

/-- Unitary scaling invariance of `Polynomial.mahlerMeasure`: if `ζ : ℂ` satisfies `‖ζ‖ = 1`,
then `(p.comp (C ζ * X)).mahlerMeasure = p.mahlerMeasure`. -/
theorem mahlerMeasure_comp_C_mul_X {ζ : ℂ} (hζ : ‖ζ‖ = 1) (p : ℂ[X]) :
    (p.comp (C ζ * X)).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  nth_rw 1 2 [(IsAlgClosed.splits p).eq_prod_roots]
  rw [mul_comp, C_comp, mahlerMeasure_mul, mahlerMeasure_mul]
  congr 1
  have hprod :
      ((p.roots.map fun z ↦ X - C z).prod).comp (C ζ * X) =
        (p.roots.map fun z ↦ C ζ * X - C z).prod := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp, ih]
  rw [hprod, prod_mahlerMeasure_eq_mahlerMeasure_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, sub_eq_add_neg, ← map_neg,
    mahlerMeasure_C_mul_X_add_C, mahlerMeasure_X_sub_C, hζ, norm_neg]

/-- Unitary scaling invariance of `Polynomial.logMahlerMeasure`: if `ζ : ℂ` satisfies `‖ζ‖ = 1`,
then `(p.comp (C ζ * X)).logMahlerMeasure = p.logMahlerMeasure`. -/
theorem logMahlerMeasure_comp_C_mul_X {ζ : ℂ} (hζ : ‖ζ‖ = 1) (p : ℂ[X]) :
    (p.comp (C ζ * X)).logMahlerMeasure = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_comp_C_mul_X hζ]

/-- Coarse coefficient bound via `2 ^ deg p`: `‖p.coeff n‖ ≤ 2 ^ p.natDegree * p.mahlerMeasure`
for every `p : ℂ[X]` and `n : ℕ`. -/
theorem norm_coeff_le_two_pow_mul_mahlerMeasure (n : ℕ) (p : ℂ[X]) :
    ‖p.coeff n‖ ≤ (2 : ℝ) ^ p.natDegree * p.mahlerMeasure := by
  refine (p.norm_coeff_le_choose_mul_mahlerMeasure n).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ p.mahlerMeasure_nonneg
  have hle : p.natDegree.choose n ≤ 2 ^ p.natDegree := by
    by_cases hn : n ≤ p.natDegree
    · calc p.natDegree.choose n
          ≤ ∑ k ∈ Finset.range (p.natDegree + 1), p.natDegree.choose k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ p.natDegree := Nat.sum_range_choose p.natDegree
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]
      exact Nat.zero_le _
  exact_mod_cast hle

/-- `ℓ¹` coefficient upper bound on `ℤ[X]`: the Mahler measure of `p : ℤ[X]` is at most
`∑ i ∈ p.support, |(p.coeff i : ℝ)|`. -/
theorem mahlerMeasure_map_intCast_le_sum_natAbs (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∑ i ∈ p.support, ((p.coeff i).natAbs : ℝ) := by
  refine (mahlerMeasure_le_sum_norm_coeff (p.map (Int.castRingHom ℂ))).trans_eq ?_
  rw [sum_def, support_map_of_injective p (RingHom.injective_int _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Multiplicative monotonicity for `ℤ[X]` under right multiplication by a nonzero polynomial. -/
theorem le_mahlerMeasure_map_intCast_mul_left (p : ℤ[X]) {q : ℤ[X]} (hq : q ≠ 0) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ((p * q).map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [Polynomial.map_mul]
  exact le_mahlerMeasure_mul_left (one_le_mahlerMeasure_of_ne_zero hq)

/-- Multiplicative monotonicity for `ℤ[X]` under left multiplication by a nonzero polynomial. -/
theorem le_mahlerMeasure_map_intCast_mul_right {p : ℤ[X]} (hp : p ≠ 0) (q : ℤ[X]) :
    (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ((p * q).map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [Polynomial.map_mul]
  exact le_mahlerMeasure_mul_right (one_le_mahlerMeasure_of_ne_zero hp)

/-- Multiplying an integer polynomial by `X ^ k` preserves its Mahler measure. -/
theorem mahlerMeasure_map_intCast_X_pow_mul (k : ℕ) (p : ℤ[X]) :
    ((X ^ k * p).map (Int.castRingHom ℂ)).mahlerMeasure =
      (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hX : (X : ℂ[X]).mahlerMeasure = 1 := by
    simpa using mahlerMeasure_X_sub_C (0 : ℂ)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, mahlerMeasure_mul,
    mahlerMeasure_pow, hX, one_pow, one_mul]

end CoefficientAndScalingHelpers

section PrimePowerCompBound

private lemma finrank_adjoin_pair_lt_sq
    {P₁ : ℤ[X]} (hP₁ : P₁ ≠ 0) {α₁ α₂ : ℂ} (hα_ne : α₁ ≠ α₂)
    (hα₁ : aeval α₁ P₁ = 0) (hα₂ : aeval α₂ P₁ = 0) :
    let K₁ := IntermediateField.adjoin ℚ ({α₁} : Set ℂ)
    let K₁₂ := IntermediateField.adjoin K₁ ({α₂} : Set ℂ)
    Module.finrank ℚ (K₁₂.restrictScalars ℚ) < P₁.natDegree ^ 2 := by
  have hP₁Q : P₁.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP₁
  have haeval_Q (z : ℂ) (hz : aeval z P₁ = 0) :
      aeval z (P₁.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← algebraMap_int_eq, aeval_map_algebraMap]
  have hα₁_alg : IsAlgebraic ℚ α₁ := ⟨_, hP₁Q, haeval_Q α₁ hα₁⟩
  have hα₂_alg : IsAlgebraic ℚ α₂ := ⟨_, hP₁Q, haeval_Q α₂ hα₂⟩
  have hα₁_int : IsIntegral ℚ α₁ := hα₁_alg.isIntegral
  have hα₂_int : IsIntegral ℚ α₂ := hα₂_alg.isIntegral
  set F₁ := minpoly ℚ α₁
  set F₂ := minpoly ℚ α₂
  have hF₁_dvd : F₁ ∣ P₁.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α₁ (haeval_Q α₁ hα₁)
  have hF₂_dvd : F₂ ∣ P₁.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α₂ (haeval_Q α₂ hα₂)
  have hF₁_pos : 0 < F₁.natDegree := minpoly.natDegree_pos hα₁_int
  have hF₂_pos : 0 < F₂.natDegree := minpoly.natDegree_pos hα₂_int
  have hP₁Q_deg : (P₁.map (Int.castRingHom ℚ)).natDegree = P₁.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) P₁
  have hF₁_le : F₁.natDegree ≤ P₁.natDegree := by
    rw [← hP₁Q_deg]
    exact natDegree_le_of_dvd hF₁_dvd hP₁Q
  let K₁ := IntermediateField.adjoin ℚ ({α₁} : Set ℂ)
  let K₁₂ := IntermediateField.adjoin K₁ ({α₂} : Set ℂ)
  let L := K₁₂.restrictScalars ℚ
  have hfin₁ : Module.finrank ℚ K₁ = F₁.natDegree := IntermediateField.adjoin.finrank hα₁_int
  have : FiniteDimensional ℚ K₁ := IntermediateField.adjoin.finiteDimensional hα₁_int
  have hα₂_int_K₁ : IsIntegral K₁ α₂ := hα₂_int.tower_top
  have : FiniteDimensional K₁ K₁₂ := IntermediateField.adjoin.finiteDimensional hα₂_int_K₁
  have hfin₂ : Module.finrank K₁ K₁₂ = (minpoly K₁ α₂).natDegree :=
    IntermediateField.adjoin.finrank hα₂_int_K₁
  have hfinL : Module.finrank ℚ L = F₁.natDegree * (minpoly K₁ α₂).natDegree := by
    change Module.finrank ℚ K₁₂ = _
    rw [← Module.finrank_mul_finrank ℚ K₁ K₁₂, hfin₁, hfin₂]
  dsimp only
  change Module.finrank ℚ L < P₁.natDegree ^ 2
  rw [hfinL]
  by_cases hF_eq : F₁ = F₂
  · have hF₁_ge2 : 2 ≤ F₁.natDegree := by
      by_contra hlt
      have hdeg1 : F₁.natDegree = 1 := by omega
      have hF₁_mon : F₁.Monic := minpoly.monic hα₁_int
      have hlin : F₁ = X + C (F₁.coeff 0) := by
        have hle := eq_X_add_C_of_degree_le_one
          (le_of_eq (by rw [degree_eq_natDegree hF₁_mon.ne_zero, hdeg1, Nat.cast_one]))
        have hc1 : F₁.coeff 1 = 1 := by
          rw [← hdeg1]
          exact hF₁_mon.leadingCoeff
        rw [hc1, C_1, one_mul] at hle
        exact hle
      have hev1 : α₁ + (F₁.coeff 0 : ℂ) = 0 := by
        have := minpoly.aeval ℚ α₁
        change aeval α₁ F₁ = 0 at this
        rw [hlin] at this
        simpa using this
      have hev2 : α₂ + (F₁.coeff 0 : ℂ) = 0 := by
        have := minpoly.aeval ℚ α₂
        change aeval α₂ F₂ = 0 at this
        rw [← hF_eq, hlin] at this
        simpa using this
      exact hα_ne (by linear_combination hev1 - hev2)
    let α₁' : K₁ := ⟨α₁, IntermediateField.mem_adjoin_simple_self ℚ α₁⟩
    have hroot1 : (F₁.map (algebraMap ℚ K₁)).IsRoot α₁' := by
      rw [IsRoot.def, eval_map, ← aeval_def]
      apply (FaithfulSMul.algebraMap_injective K₁ ℂ)
      rw [← aeval_algebraMap_apply, map_zero]
      exact minpoly.aeval ℚ α₁
    obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr hroot1
    have hF₁K_ne : F₁.map (algebraMap ℚ K₁) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hα₁_int)
    have hG_ne : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hF₁K_ne)
    have hG_deg : G.natDegree = F₁.natDegree - 1 := by
      have hdeg_eq := congrArg Polynomial.natDegree hG
      rw [natDegree_map_eq_of_injective (algebraMap ℚ K₁).injective,
        natDegree_mul (X_sub_C_ne_zero α₁') hG_ne, natDegree_X_sub_C] at hdeg_eq
      omega
    have hG_ev : aeval α₂ G = 0 := by
      have hev : aeval α₂ (F₁.map (algebraMap ℚ K₁)) = 0 := by
        rw [aeval_map_algebraMap, hF_eq]
        exact minpoly.aeval ℚ α₂
      rw [hG, map_mul, aeval_sub, aeval_X, aeval_C] at hev
      have hsub : α₂ - algebraMap K₁ ℂ α₁' ≠ 0 := sub_ne_zero.mpr hα_ne.symm
      exact (mul_eq_zero.mp hev).resolve_left hsub
    have hm_le : (minpoly K₁ α₂).natDegree ≤ F₁.natDegree - 1 := by
      rw [← hG_deg]
      exact natDegree_le_of_dvd (minpoly.dvd K₁ α₂ hG_ev) hG_ne
    calc F₁.natDegree * (minpoly K₁ α₂).natDegree
        ≤ F₁.natDegree * (F₁.natDegree - 1) := Nat.mul_le_mul_left _ hm_le
      _ < F₁.natDegree * F₁.natDegree :=
          Nat.mul_lt_mul_of_pos_left (by omega) hF₁_pos
      _ ≤ P₁.natDegree * P₁.natDegree := Nat.mul_le_mul hF₁_le hF₁_le
      _ = P₁.natDegree ^ 2 := (sq _).symm
  · have hirr₁ : Irreducible F₁ := minpoly.irreducible hα₁_int
    have hirr₂ : Irreducible F₂ := minpoly.irreducible hα₂_int
    have hcop : IsCoprime F₁ F₂ :=
      (EuclideanDomain.dvd_or_coprime F₁ F₂ hirr₁).resolve_left fun hd ↦
        hF_eq (eq_of_monic_of_associated (minpoly.monic hα₁_int) (minpoly.monic hα₂_int)
          (hirr₁.associated_of_dvd hirr₂ hd))
    have hmul_dvd : F₁ * F₂ ∣ P₁.map (Int.castRingHom ℚ) := hcop.mul_dvd hF₁_dvd hF₂_dvd
    have hsum_le : F₁.natDegree + F₂.natDegree ≤ P₁.natDegree := by
      rw [← hP₁Q_deg, ← natDegree_mul (minpoly.ne_zero hα₁_int) (minpoly.ne_zero hα₂_int)]
      exact natDegree_le_of_dvd hmul_dvd hP₁Q
    have hm_le : (minpoly K₁ α₂).natDegree ≤ F₂.natDegree := by
      have hF₂K_ne : F₂.map (algebraMap ℚ K₁) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hα₂_int)
      have hF₂K_ev : aeval α₂ (F₂.map (algebraMap ℚ K₁)) = 0 := by
        rw [aeval_map_algebraMap]
        exact minpoly.aeval ℚ α₂
      rw [← natDegree_map_eq_of_injective (algebraMap ℚ K₁).injective (p := F₂)]
      exact natDegree_le_of_dvd (minpoly.dvd K₁ α₂ hF₂K_ev) hF₂K_ne
    have hF₁_lt : F₁.natDegree < P₁.natDegree := by omega
    have hF₂_lt : F₂.natDegree < P₁.natDegree := by omega
    calc F₁.natDegree * (minpoly K₁ α₂).natDegree
        ≤ F₁.natDegree * F₂.natDegree := Nat.mul_le_mul_left _ hm_le
      _ < P₁.natDegree * P₁.natDegree := Nat.mul_lt_mul'' hF₁_lt hF₂_lt
      _ = P₁.natDegree ^ 2 := (sq _).symm

private lemma finrank_adjoin_pair_lt_r
    {P₁ : ℤ[X]} (hP₁ : P₁ ≠ 0) {r : ℕ} (hr : Nat.Prime r) (hdeg : P₁.natDegree ^ 2 < r)
    {α₁ α₂ : ℂ} (hα₁0 : α₁ ≠ 0) (hα₁ : aeval α₁ P₁ = 0) (hα₂ : aeval α₂ P₁ = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) {k : ℕ} (hk0 : 0 < k) (hkr : k < r)
    (hdiv : α₂ = ζ ^ k * α₁) : False := by
  have hk_cop : Nat.Coprime k r :=
    ((hr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk0 hkr)).symm
  have hη : IsPrimitiveRoot (ζ ^ k) r := hζ.pow_of_coprime k hk_cop
  have hη_ne_one : ζ ^ k ≠ 1 := by
    intro h
    have hdvd1 : r ∣ 1 := hη.dvd_of_pow_eq_one 1 (by simpa using h)
    rw [Nat.dvd_one] at hdvd1
    have : 2 ≤ r := hr.two_le
    omega
  have hα_ne : α₁ ≠ α₂ := by
    intro h
    rw [← h] at hdiv
    have : ζ ^ k = 1 := mul_right_cancel₀ hα₁0 (by simpa using hdiv.symm)
    exact hη_ne_one this
  have hP₁Q : P₁.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP₁
  have haeval_Q (z : ℂ) (hz : aeval z P₁ = 0) :
      aeval z (P₁.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← algebraMap_int_eq, aeval_map_algebraMap]
  have hα₁_alg : IsAlgebraic ℚ α₁ := ⟨_, hP₁Q, haeval_Q α₁ hα₁⟩
  have hα₂_alg : IsAlgebraic ℚ α₂ := ⟨_, hP₁Q, haeval_Q α₂ hα₂⟩
  have hα₁_int : IsIntegral ℚ α₁ := hα₁_alg.isIntegral
  have hα₂_int : IsIntegral ℚ α₂ := hα₂_alg.isIntegral
  let K₁ := IntermediateField.adjoin ℚ ({α₁} : Set ℂ)
  let K₁₂ := IntermediateField.adjoin K₁ ({α₂} : Set ℂ)
  let L := K₁₂.restrictScalars ℚ
  have : FiniteDimensional ℚ K₁ := IntermediateField.adjoin.finiteDimensional hα₁_int
  have hα₂_int_K₁ : IsIntegral K₁ α₂ := hα₂_int.tower_top
  have : FiniteDimensional K₁ K₁₂ := IntermediateField.adjoin.finiteDimensional hα₂_int_K₁
  have : FiniteDimensional ℚ K₁₂ := Module.Finite.trans K₁ K₁₂
  have hL_lt : Module.finrank ℚ L < P₁.natDegree ^ 2 :=
    finrank_adjoin_pair_lt_sq hP₁ hα_ne hα₁ hα₂
  have hα₁_mem : α₁ ∈ L := by
    change α₁ ∈ K₁₂
    exact IntermediateField.algebraMap_mem K₁₂ ⟨α₁, IntermediateField.mem_adjoin_simple_self ℚ α₁⟩
  have hα₂_mem : α₂ ∈ L := IntermediateField.mem_adjoin_simple_self K₁ α₂
  have hη_mem : ζ ^ k ∈ L := by
    have hEq : ζ ^ k = α₂ / α₁ := eq_div_of_mul_eq hα₁0 hdiv.symm
    rw [hEq]
    exact div_mem hα₂_mem hα₁_mem
  let ηL : L := ⟨ζ ^ k, hη_mem⟩
  have : NeZero (r : ℚ) := ⟨by exact_mod_cast hr.ne_zero⟩
  have hηL_alg : minpoly ℚ ηL = cyclotomic r ℚ := by
    have hmp : minpoly ℚ ηL = minpoly ℚ (ζ ^ k) :=
      (minpoly.algHom_eq (Subalgebra.val L.toSubalgebra) Subtype.val_injective ηL).symm
    rw [hmp]
    exact (hη.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hr.pos)).symm
  have hηL_int : IsIntegral ℚ ηL := by
    have hζk_Q : IsIntegral ℚ (algebraMap L ℂ ηL) := (hη.isIntegral hr.pos).tower_top
    exact isIntegral_algebraMap_iff.mp hζk_Q
  have hfin_eta : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ηL} : Set L)) = r - 1 := by
    rw [IntermediateField.adjoin.finrank hηL_int, hηL_alg, natDegree_cyclotomic,
      Nat.totient_prime hr]
  have : FiniteDimensional ℚ L := by
    change FiniteDimensional ℚ K₁₂
    infer_instance
  have hr_le : r - 1 ≤ Module.finrank ℚ L := by
    rw [← hfin_eta]
    exact Submodule.finrank_le (IntermediateField.adjoin ℚ ({ηL} : Set L)).toSubalgebra.toSubmodule
  omega

private lemma not_isUnit_natCast_prime_integralClosure
    (r p : ℕ) (hp_prime : Nat.Prime p) :
    ¬ IsUnit (p : integralClosure ℤ (CyclotomicField r ℚ)) := by
  let A := integralClosure ℤ (CyclotomicField r ℚ)
  rintro ⟨u, hu⟩
  have huK : algebraMap ℚ (CyclotomicField r ℚ) (p : ℚ) * ((u⁻¹ : Aˣ) : CyclotomicField r ℚ) =
      1 := by
    have h1 : ((u : A) * (u⁻¹ : Aˣ) : A) = 1 := Units.mul_inv u
    rw [hu] at h1
    simpa using congrArg (algebraMap A (CyclotomicField r ℚ)) h1
  have hpQ_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  have hu_eq : ((u⁻¹ : Aˣ) : CyclotomicField r ℚ) =
      algebraMap ℚ (CyclotomicField r ℚ) ((p : ℚ)⁻¹) := by
    have hpalg : algebraMap ℚ (CyclotomicField r ℚ) (p : ℚ) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ (CyclotomicField r ℚ)) (RingHom.injective _)).mpr hpQ_ne
    apply mul_left_cancel₀ hpalg
    rw [huK, ← map_mul, mul_inv_cancel₀ hpQ_ne, map_one]
  have hint_pinv : IsIntegral ℤ ((p : ℚ)⁻¹) :=
    isIntegral_algebraMap_iff.mp (hu_eq ▸ (u⁻¹ : Aˣ).val.property)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_pinv
  have hzp : z * (p : ℤ) = 1 := by
    have : ((z : ℚ) * (p : ℚ)) = 1 := by
      rw [← eq_intCast (Int.castRingHom ℚ) z, ← algebraMap_int_eq, hz, inv_mul_cancel₀ hpQ_ne]
    exact_mod_cast this
  have hp2 : 2 ≤ p := hp_prime.two_le
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hzp with ⟨_, hp1⟩ | ⟨_, hp1⟩ <;> omega

private lemma isPrimitive_of_map_eq_prod_comp_rootsOfUnity
    {P₁ R : ℤ[X]} (hP₁_prim : P₁.IsPrimitive) {r : ℕ} (hr : Nat.Prime r)
    {ζK : CyclotomicField r ℚ} (hζK : IsPrimitiveRoot ζK r) (hR_ne : R ≠ 0)
    (hR_mapA :
      R.map (algebraMap ℤ (integralClosure ℤ (CyclotomicField r ℚ))) =
        ∏ j ∈ Finset.range r, (P₁.map (algebraMap ℤ (integralClosure ℤ (CyclotomicField r ℚ)))).comp
          (C (⟨ζK, hζK.isIntegral hr.pos⟩ ^ j) * X)) :
    R.IsPrimitive := by
  let A := integralClosure ℤ (CyclotomicField r ℚ)
  let ζA : A := ⟨ζK, hζK.isIntegral hr.pos⟩
  by_contra hnot_prim
  rw [Polynomial.IsPrimitive] at hnot_prim
  push Not at hnot_prim
  obtain ⟨c, hc_dvd, hc_nunit⟩ := hnot_prim
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, C_0, zero_dvd_iff] at hc_dvd
    exact hR_ne hc_dvd
  have hc_abs : 2 ≤ c.natAbs := by
    by_contra hlt
    have h1 : c.natAbs = 1 := by omega
    exact hc_nunit (Int.isUnit_iff_natAbs_eq.mpr h1)
  let p : ℕ := c.natAbs.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd_c : (p : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  have hp_dvd_R : C (p : ℤ) ∣ R := ((C_dvd_iff_dvd_coeff (p : ℤ) R).mpr fun n ↦
    hp_dvd_c.trans ((C_dvd_iff_dvd_coeff c R).mp hc_dvd n))
  have hspan_ne : Ideal.span {(p : A)} ≠ ⊤ :=
    mt Ideal.span_singleton_eq_top.mp (not_isUnit_natCast_prime_integralClosure r p hp_prime)
  obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal _ hspan_ne
  have : 𝔭.IsMaximal := h𝔭_max
  let F := A ⧸ 𝔭
  let π : A →+* F := Ideal.Quotient.mk 𝔭
  have hp_mem : (p : A) ∈ 𝔭 := h𝔭_le (Ideal.subset_span rfl)
  have hπp : π (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
  have hR_mod : (R.map (algebraMap ℤ A)).map π = 0 := by
    obtain ⟨T, hT⟩ := hp_dvd_R
    have hmap_p : π (algebraMap ℤ A p) = 0 := by
      rw [map_natCast]
      exact hπp
    have hC0 : ((C (p : ℤ)).map (algebraMap ℤ A)).map π = 0 := by
      rw [Polynomial.map_C, Polynomial.map_C, hmap_p, C_0]
    rw [hT, Polynomial.map_mul, Polynomial.map_mul, hC0, zero_mul]
  rw [hR_mapA] at hR_mod
  simp only [Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_map] at hR_mod
  rw [Finset.prod_eq_zero_iff] at hR_mod
  obtain ⟨j, -, hj0⟩ := hR_mod
  have hπζ_pow : π ζA ^ r = 1 := by
    rw [← map_pow]
    have hζA_pow : ζA ^ r = 1 := Subtype.ext hζK.pow_eq_one
    rw [hζA_pow, map_one]
  have hπζ_ne : π ζA ≠ 0 := by
    intro h0
    simp [h0, hr.ne_zero] at hπζ_pow
  rw [map_pow, comp_C_mul_X_eq_zero_iff
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j hπζ_ne))] at hj0
  have hp_dvd_P₁ : C (p : ℤ) ∣ P₁ := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    have hn0 : π (algebraMap ℤ A (P₁.coeff n)) = 0 := by
      have := congrArg (fun f : F[X] ↦ f.coeff n) hj0
      simpa [Polynomial.coeff_map] using this
    by_contra hndvd
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    obtain ⟨u, v, huv⟩ := hp_int_prime.coprime_iff_not_dvd.mpr hndvd
    have h1 := congrArg (fun z : ℤ ↦ π (algebraMap ℤ A z)) huv
    simp only [map_add, map_mul, map_one] at h1
    have hpz : π (algebraMap ℤ A p) = 0 := by
      rw [map_natCast]
      exact hπp
    rw [hpz, hn0, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  exact (Int.isUnit_iff_natAbs_eq.not.mpr (by have := hp_prime.two_le; omega))
    (isPrimitive_iff_isUnit_of_C_dvd.mp hP₁_prim p hp_dvd_P₁)

private lemma cyclotomic_prod_comp_galois_fixed
    (P₁ : ℤ[X]) {r : ℕ} (hr : Nat.Prime r) {ζK : CyclotomicField r ℚ}
    (hζK : IsPrimitiveRoot ζK r) (σ : CyclotomicField r ℚ ≃ₐ[ℚ] CyclotomicField r ℚ) :
    (∏ j ∈ Finset.range r,
        (P₁.map (algebraMap ℤ (CyclotomicField r ℚ))).comp (C (ζK ^ j) * X)).map
        (σ : CyclotomicField r ℚ →+* CyclotomicField r ℚ) =
      ∏ j ∈ Finset.range r,
        (P₁.map (algebraMap ℤ (CyclotomicField r ℚ))).comp (C (ζK ^ j) * X) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hσζ : IsPrimitiveRoot (σ ζK) r := hζK.map_of_injective σ.injective
  obtain ⟨k, _, hk_eq⟩ := hζK.eq_pow_of_pow_eq_one hσζ.pow_eq_one
  have hk_cop : Nat.Coprime k r := (hζK.pow_iff_coprime hr.pos k).mp (hk_eq.symm ▸ hσζ)
  simp only [Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_map]
  have hcompZ :
      (σ : CyclotomicField r ℚ →+* CyclotomicField r ℚ).comp
        (algebraMap ℤ (CyclotomicField r ℚ)) =
        algebraMap ℤ (CyclotomicField r ℚ) := RingHom.ext_int _ _
  have hσ_app : (σ : CyclotomicField r ℚ →+* CyclotomicField r ℚ) ζK = ζK ^ k := by
    change σ ζK = ζK ^ k
    exact hk_eq.symm
  have hrewrite :
      ∏ j ∈ Finset.range r,
          (P₁.map ((σ : CyclotomicField r ℚ →+* CyclotomicField r ℚ).comp
            (algebraMap ℤ (CyclotomicField r ℚ)))).comp
            (C ((σ : CyclotomicField r ℚ →+* CyclotomicField r ℚ) (ζK ^ j)) * X) =
        ∏ j ∈ Finset.range r,
          (P₁.map (algebraMap ℤ (CyclotomicField r ℚ))).comp (C (ζK ^ (k * j)) * X) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hcompZ, map_pow, hσ_app, ← pow_mul]
  rw [hrewrite]
  refine Finset.prod_bij (fun j _ ↦ (k * j) % r) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hr.pos)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hmod : (k * j₁ : ZMod r) = (k * j₂ : ZMod r) := by
      simpa [← ZMod.natCast_eq_natCast_iff] using congrArg (Nat.cast (R := ZMod r)) heq
    have hunit : IsUnit (k : ZMod r) := (ZMod.isUnit_iff_coprime k r).mpr hk_cop
    have hj_eq : (j₁ : ZMod r) = (j₂ : ZMod r) := hunit.mul_left_cancel hmod
    exact (ZMod.val_natCast_of_lt hj₁).symm.trans
      ((congrArg ZMod.val hj_eq).trans (ZMod.val_natCast_of_lt hj₂))
  · intro b hb
    rw [Finset.mem_range] at hb
    have hunit : IsUnit (k : ZMod r) := (ZMod.isUnit_iff_coprime k r).mpr hk_cop
    obtain ⟨u, hu⟩ := hunit
    let j : ℕ := ((u⁻¹ : (ZMod r)ˣ) * (b : ZMod r)).val
    refine ⟨j, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hj_cast : (j : ZMod r) = (u⁻¹ : (ZMod r)ˣ) * (b : ZMod r) := ZMod.natCast_zmod_val _
    have hmul : ((k * j) % r : ZMod r) = (b : ZMod r) := by
      simp only [ZMod.natCast_mod, Nat.cast_mul, hj_cast, ← hu]
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact (ZMod.val_natCast_of_lt (Nat.mod_lt _ hr.pos)).symm.trans
      ((congrArg ZMod.val hmul).trans (ZMod.val_natCast_of_lt hb))
  · intro j _
    have hpow : ζK ^ (k * j) = ζK ^ ((k * j) % r) := by
      conv_lhs => rw [← Nat.div_add_mod (k * j) r, pow_add, pow_mul, hζK.pow_eq_one, one_pow,
        one_mul]
    rw [hpow]

private lemma exists_primitive_int_prod_comp_rootsOfUnity
    {P₁ : ℤ[X]} (hP₁ : P₁ ≠ 0) (hP₁_prim : P₁.IsPrimitive) {r : ℕ} (hr : Nat.Prime r)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) :
    ∃ R : ℤ[X], R.IsPrimitive ∧
      R.map (Int.castRingHom ℂ) =
        ∏ j ∈ Finset.range r, (P₁.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (r : ℚ) := ⟨by exact_mod_cast hr.ne_zero⟩
  have : IsCyclotomicExtension {r} ℚ (CyclotomicField r ℚ) :=
    CyclotomicField.isCyclotomicExtension r ℚ
  let ζK : CyclotomicField r ℚ := IsCyclotomicExtension.zeta r ℚ (CyclotomicField r ℚ)
  have hζK : IsPrimitiveRoot ζK r := IsCyclotomicExtension.zeta_spec r ℚ (CyclotomicField r ℚ)
  let φ : CyclotomicField r ℚ →ₐ[ℚ] ℂ :=
    (hζK.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat hr.pos)).symm
      ⟨ζ, (mem_primitiveRoots hr.pos).mpr hζ⟩
  have hφζ : φ ζK = ζ := by
    have h1 := (hζK.embeddingsEquivPrimitiveRoots ℂ
      (cyclotomic.irreducible_rat hr.pos)).apply_symm_apply
      ⟨ζ, (mem_primitiveRoots hr.pos).mpr hζ⟩
    exact congrArg Subtype.val h1
  let A := integralClosure ℤ (CyclotomicField r ℚ)
  have hζK_int : IsIntegral ℤ ζK := hζK.isIntegral hr.pos
  let ζA : A := ⟨ζK, hζK_int⟩
  let RA : A[X] := ∏ j ∈ Finset.range r, (P₁.map (algebraMap ℤ A)).comp (C (ζA ^ j) * X)
  let RK : (CyclotomicField r ℚ)[X] :=
    ∏ j ∈ Finset.range r, (P₁.map (algebraMap ℤ (CyclotomicField r ℚ))).comp (C (ζK ^ j) * X)
  have hRA_map : RA.map (algebraMap A (CyclotomicField r ℚ)) = RK := by
    simp only [RA, RK, Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcompZ :
        (algebraMap A (CyclotomicField r ℚ)).comp (algebraMap ℤ A) =
          algebraMap ℤ (CyclotomicField r ℚ) :=
      RingHom.ext_int _ _
    rw [hcompZ]
    rfl
  have hRK_map : RK.map φ.toRingHom =
      ∏ j ∈ Finset.range r, (P₁.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X) := by
    simp only [RK, Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcompZ : φ.toRingHom.comp (algebraMap ℤ (CyclotomicField r ℚ)) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcompZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, hφζ]
  have hRK_gal : ∀ σ : CyclotomicField r ℚ ≃ₐ[ℚ] CyclotomicField r ℚ,
      RK.map (σ : CyclotomicField r ℚ →+* CyclotomicField r ℚ) = RK :=
    fun σ ↦ cyclotomic_prod_comp_galois_fixed P₁ hr hζK σ
  have : FiniteDimensional ℚ (CyclotomicField r ℚ) :=
    IsCyclotomicExtension.finiteDimensional {r} ℚ (CyclotomicField r ℚ)
  have : IsGalois ℚ (CyclotomicField r ℚ) :=
    IsCyclotomicExtension.isGalois {r} ℚ (CyclotomicField r ℚ)
  have hRK_mem_int : ∀ n : ℕ, ∃ z : ℤ, algebraMap ℤ (CyclotomicField r ℚ) z = RK.coeff n := by
    intro n
    have hfixed : ∀ σ : CyclotomicField r ℚ ≃ₐ[ℚ] CyclotomicField r ℚ,
        σ (RK.coeff n) = RK.coeff n := by
      intro σ
      have := congrArg (fun p : (CyclotomicField r ℚ)[X] ↦ p.coeff n) (hRK_gal σ)
      simpa [Polynomial.coeff_map] using this
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (RK.coeff n)).mpr hfixed
    have hint_K : IsIntegral ℤ (algebraMap ℚ (CyclotomicField r ℚ) q) := by
      rw [hq, ← hRA_map, Polynomial.coeff_map]
      exact (RA.coeff n).property
    have hint_q : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hint_K
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
    refine ⟨z, ?_⟩
    rw [IsScalarTower.algebraMap_eq ℤ ℚ (CyclotomicField r ℚ), RingHom.comp_apply, hz, hq]
  classical
  let R : ℤ[X] := ∑ n ∈ RK.support, monomial n (Classical.choose (hRK_mem_int n))
  have hR_mapK : R.map (algebraMap ℤ (CyclotomicField r ℚ)) = RK := by
    ext n
    simp only [R, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ RK.support
    · rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm])
        (fun h ↦ absurd hn h)]
      simp only [coeff_monomial_same]
      exact Classical.choose_spec (hRK_mem_int n)
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
        simp [hmn]]
      simp only [map_zero]
      exact (notMem_support_iff.mp hn).symm
  have hR_mapA : R.map (algebraMap ℤ A) = RA := by
    apply Polynomial.map_injective (algebraMap A (CyclotomicField r ℚ)) Subtype.val_injective
    rw [Polynomial.map_map,
      show (algebraMap A (CyclotomicField r ℚ)).comp (algebraMap ℤ A) =
        algebraMap ℤ (CyclotomicField r ℚ) from RingHom.ext_int _ _,
      hR_mapK, hRA_map]
  have hR_mapC : R.map (Int.castRingHom ℂ) =
      ∏ j ∈ Finset.range r, (P₁.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X) := by
    have hcompZ : φ.toRingHom.comp (algebraMap ℤ (CyclotomicField r ℚ)) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    conv_lhs => rw [← hcompZ, ← Polynomial.map_map, hR_mapK, hRK_map]
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hR_mapC
    have hprod_ne :
        ∏ j ∈ Finset.range r, (P₁.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [ne_eq, comp_C_mul_X_eq_zero_iff
        (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j (hζ.ne_zero hr.ne_zero)))]
      exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP₁
    exact hprod_ne hR_mapC.symm
  exact ⟨R, isPrimitive_of_map_eq_prod_comp_rootsOfUnity hP₁_prim hr hζK hR_ne hR_mapA, hR_mapC⟩

private lemma mahlerMeasure_pow_le_of_dvd_comp_pow_of_coeff_zero_ne_zero
    {P₁ P₂ Q : ℤ[X]} (hP₁ : P₁ ≠ 0) (hP₁_prim : P₁.IsPrimitive) (hP₂ : P₂ ≠ 0)
    (hP₁_c0 : P₁.coeff 0 ≠ 0) {r : ℕ} (hr : Nat.Prime r) (hdeg : P₁.natDegree ^ 2 < r)
    (hdvd : P₁ ∣ P₂) (hcomp : P₂ = Q.comp (X ^ r)) :
    (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ r ≤
      (P₂.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne_zero
  obtain ⟨R, hR_prim, hR_map⟩ := exists_primitive_int_prod_comp_rootsOfUnity hP₁ hP₁_prim hr hζ
  let f : ℕ → ℂ[X] := fun j ↦ (P₁.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X)
  have hf_ne : ∀ j : ℕ, f j ≠ 0 := by
    intro j
    rw [ne_eq, comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j (hζ.ne_zero hr.ne_zero)))]
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP₁
  have hP₂C : P₂.map (Int.castRingHom ℂ) = (Q.map (Int.castRingHom ℂ)).comp (X ^ r) := by
    rw [hcomp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hf_dvd : ∀ j ∈ Finset.range r, f j ∣ P₂.map (Int.castRingHom ℂ) := by
    intro j _
    obtain ⟨T, hT⟩ := hdvd
    have hT_map : P₂.map (Int.castRingHom ℂ) =
        P₁.map (Int.castRingHom ℂ) * T.map (Int.castRingHom ℂ) := by
      rw [hT, Polynomial.map_mul]
    have hcomp_inv :
        (P₂.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X) = P₂.map (Int.castRingHom ℂ) := by
      rw [hP₂C, comp_assoc, pow_comp, X_comp, mul_pow, ← C_pow, ← pow_mul, mul_comm j r, pow_mul,
        hζ.pow_eq_one, one_pow, map_one, one_mul]
    rw [← hcomp_inv, hT_map, mul_comp]
    exact dvd_mul_right _ _
  have hf_cop : Set.Pairwise (Finset.range r : Set ℕ) fun i j ↦ IsCoprime (f i) (f j) := by
    intro i hi j hj hij
    have hi_lt : i < r := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj_lt : j < r := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    suffices hlt : ∀ {a b : ℕ}, a < b → b < r → IsCoprime (f a) (f b) by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt h hj_lt
      · exact (hlt h hi_lt).symm
    intro a b hab hb_lt
    refine EuclideanDomain.isCoprime_of_dvd (by simp [hf_ne a]) fun d hd_nu _ hda hdb ↦ ?_
    have hdu : ¬ IsUnit d := hd_nu
    have hd_deg : d.degree ≠ 0 := fun h ↦ hdu (isUnit_iff_degree_eq_zero.mpr h)
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root d hd_deg
    have hβa : (f a).IsRoot β := hβ.dvd hda
    have hβb : (f b).IsRoot β := hβ.dvd hdb
    have hβ0 : β ≠ 0 := by
      intro h0
      rw [IsRoot.def, eval_comp, eval_mul, eval_C, eval_X, h0, mul_zero, eval_map,
        eval₂_at_zero] at hβa
      exact hP₁_c0 (by simpa using hβa)
    have hαa0 : ζ ^ a * β ≠ 0 := mul_ne_zero (pow_ne_zero a (hζ.ne_zero hr.ne_zero)) hβ0
    have ha_root : aeval (ζ ^ a * β) P₁ = 0 := by
      simpa [f, IsRoot.def, eval_comp, eval_map, aeval_def] using hβa
    have hb_root : aeval (ζ ^ b * β) P₁ = 0 := by
      simpa [f, IsRoot.def, eval_comp, eval_map, aeval_def] using hβb
    have hrel : ζ ^ b * β = ζ ^ (b - a) * (ζ ^ a * β) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    exact finrank_adjoin_pair_lt_r hP₁ hr hdeg hαa0 ha_root hb_root hζ (Nat.sub_pos_of_lt hab)
      (by omega) hrel
  have hRC_dvd : R.map (Int.castRingHom ℂ) ∣ P₂.map (Int.castRingHom ℂ) := by
    rw [hR_map]
    exact Finset.prod_dvd_of_coprime hf_cop hf_dvd
  have hRQ_dvd : R.map (Int.castRingHom ℚ) ∣ P₂.map (Int.castRingHom ℚ) := by
    have hdiv :=
      EuclideanDomain.div_add_mod (P₂.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ))
    set rem := P₂.map (Int.castRingHom ℚ) % R.map (Int.castRingHom ℚ)
    by_cases hrem : rem = 0
    · rw [hrem, add_zero] at hdiv
      exact ⟨_, hdiv.symm⟩
    · exfalso
      have hRQ_ne : R.map (Int.castRingHom ℚ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hR_prim.ne_zero
      have hrem_deg : rem.degree < (R.map (Int.castRingHom ℚ)).degree :=
        EuclideanDomain.mod_lt _ hRQ_ne
      have hdivC : P₂.map (Int.castRingHom ℂ) =
          R.map (Int.castRingHom ℂ) *
            ((P₂.map (Int.castRingHom ℚ) / R.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) +
          rem.map (algebraMap ℚ ℂ) := by
        have hcompC : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
          RingHom.ext_int _ _
        have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hdiv.symm
        simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hcompC] using h
      have hremC_dvd : R.map (Int.castRingHom ℂ) ∣ rem.map (algebraMap ℚ ℂ) :=
        (dvd_add_right (dvd_mul_right _ _)).mp (hdivC ▸ hRC_dvd)
      have hremC_ne : rem.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hrem
      have hdeg_le := Polynomial.degree_le_of_dvd hremC_dvd hremC_ne
      rw [degree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at hdeg_le
      have hR_deg : (R.map (Int.castRingHom ℂ)).degree = (R.map (Int.castRingHom ℚ)).degree := by
        rw [degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)),
          degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
      rw [hR_deg] at hdeg_le
      exact (not_lt_of_ge hdeg_le) hrem_deg
  have hR_dvd : R ∣ P₂ :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast R P₂ hR_prim).mpr hRQ_dvd
  obtain ⟨S, hS⟩ := hR_dvd
  have hS_ne : S ≠ 0 := right_ne_zero_of_mul (hS ▸ hP₂)
  have hRM : (R.map (Int.castRingHom ℂ)).mahlerMeasure =
      (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ r := by
    rw [hR_map, mahlerMeasure_finset_prod]
    calc ∏ j ∈ Finset.range r, ((P₁.map (Int.castRingHom ℂ)).comp (C (ζ ^ j) * X)).mahlerMeasure
        = ∏ _ ∈ Finset.range r, (P₁.map (Int.castRingHom ℂ)).mahlerMeasure := by
          refine Finset.prod_congr rfl fun j _ ↦ mahlerMeasure_comp_C_mul_X ?_ _
          rw [norm_pow, hζ.norm'_eq_one hr.ne_zero, one_pow]
      _ = (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ r := by
          rw [Finset.prod_const, Finset.card_range]
  calc (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ r
      = (R.map (Int.castRingHom ℂ)).mahlerMeasure := hRM.symm
    _ ≤ ((R * S).map (Int.castRingHom ℂ)).mahlerMeasure :=
        le_mahlerMeasure_map_intCast_mul_left R hS_ne
    _ = (P₂.map (Int.castRingHom ℂ)).mahlerMeasure := by rw [← hS]

/-- **Mahler measure under prime-power substitutions.** If `P₁, P₂, Q ∈ ℤ[X]` are nonzero with
`P₁` primitive, `r` is a prime with `P₁.natDegree ^ 2 < r`, `P₁ ∣ P₂`, and `P₂ = Q(X ^ r)`,
then `M(P₁) ^ r ≤ M(P₂)`. -/
theorem mahlerMeasure_pow_le_of_dvd_comp_pow
    {P₁ P₂ Q : ℤ[X]} (hP₁ : P₁ ≠ 0) (hP₁_prim : P₁.IsPrimitive) (hP₂ : P₂ ≠ 0)
    {r : ℕ} (hr : Nat.Prime r) (hdeg : P₁.natDegree ^ 2 < r)
    (hdvd : P₁ ∣ P₂) (hcomp : P₂ = Q.comp (X ^ r)) :
    (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ r ≤
      (P₂.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let k : ℕ := P₁.rootMultiplicity 0
  have hXdvd : X ^ k ∣ P₁ := by
    simpa [k] using pow_rootMultiplicity_dvd P₁ 0
  have hXndvd : ¬ X ^ (k + 1) ∣ P₁ := by
    simpa [k] using pow_rootMultiplicity_not_dvd hP₁ 0
  obtain ⟨P₁', hP₁_eq⟩ := hXdvd
  have hP₁'_ne : P₁' ≠ 0 := right_ne_zero_of_mul (hP₁_eq ▸ hP₁)
  have hP₁'_prim : P₁'.IsPrimitive :=
    Polynomial.isPrimitive_of_dvd hP₁_prim ⟨X ^ k, by rw [hP₁_eq, mul_comm]⟩
  have hP₁'_deg : P₁'.natDegree ≤ P₁.natDegree := by
    rw [hP₁_eq, natDegree_mul (pow_ne_zero k X_ne_zero) hP₁'_ne]
    omega
  have hP₁'_dvd : P₁' ∣ P₂ := Dvd.dvd.trans ⟨X ^ k, by rw [hP₁_eq, mul_comm]⟩ hdvd
  have hM_eq : (P₁.map (Int.castRingHom ℂ)).mahlerMeasure =
      (P₁'.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [hP₁_eq, mahlerMeasure_map_intCast_X_pow_mul]
  have hP₁'_c0 : P₁'.coeff 0 ≠ 0 := by
    rw [ne_eq, ← X_dvd_iff]
    intro hX
    apply hXndvd
    rw [hP₁_eq, pow_succ]
    exact mul_dvd_mul_left (X ^ k) hX
  rw [hM_eq]
  exact mahlerMeasure_pow_le_of_dvd_comp_pow_of_coeff_zero_ne_zero hP₁'_ne hP₁'_prim hP₂ hP₁'_c0
    hr (lt_of_le_of_lt (Nat.pow_le_pow_left hP₁'_deg 2) hdeg) hP₁'_dvd hcomp

end PrimePowerCompBound

section SharpnessAndWitnesses

/-- **Essentiality of primitivity:** without the hypothesis `P₁.IsPrimitive`, the prime-power
Mahler measure inequality `M(P₁) ^ r ≤ M(P₂)` fails. Concretely, `P₁ = 2(X - 1)`,
`Q = 2(X - 1)`, `P₂ = 2(X ^ 2 - 1)`, and `r = 2` satisfy every other hypothesis while
`M(P₂) = 2 < 4 = M(P₁) ^ 2`. -/
theorem not_mahlerMeasure_pow_le_of_dvd_comp_pow_without_isPrimitive :
    ∃ (P₁ P₂ Q : ℤ[X]) (r : ℕ),
      P₁ ≠ 0 ∧ P₂ ≠ 0 ∧ Nat.Prime r ∧ P₁.natDegree ^ 2 < r ∧
      P₁ ∣ P₂ ∧ P₂ = Q.comp (X ^ r) ∧
      (P₂.map (Int.castRingHom ℂ)).mahlerMeasure <
        (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ r := by
  let P₁ : ℤ[X] := C 2 * (X - 1)
  let Q : ℤ[X] := C 2 * (X - 1)
  let P₂ : ℤ[X] := Q.comp (X ^ 2)
  refine ⟨P₁, P₂, Q, 2, ?_, ?_, Nat.prime_two, ?_, ?_, rfl, ?_⟩
  · intro h
    have := congrArg (fun f : ℤ[X] ↦ f.coeff 1) h
    norm_num [P₁, mul_sub] at this
  · intro h
    have := congrArg (fun f : ℤ[X] ↦ f.coeff 2) h
    norm_num [P₂, Q, mul_sub, sub_comp] at this
  · have hdeg1 : P₁.natDegree = 1 := by
      have hlin : P₁ = C 2 * X + C (-2) := by
        simp only [P₁, mul_sub, mul_one, C_neg, C_ofNat]
        ring
      rw [hlin]
      exact natDegree_linear (by norm_num)
    rw [hdeg1]
    norm_num
  · refine ⟨X + 1, ?_⟩
    simp only [P₂, Q, P₁, mul_comp, C_comp, sub_comp, X_comp, one_comp]
    ring
  · have hM₁ : (P₁.map (Int.castRingHom ℂ)).mahlerMeasure = 2 := by
      have hm : P₁.map (Int.castRingHom ℂ) = C (2 : ℂ) * (X - C 1) := by
        rw [show P₁ = C (2 : ℤ) * (X - C 1) by simp [P₁], Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        norm_num
      rw [hm, mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sub_C]
      norm_num
    have hM₂ : (P₂.map (Int.castRingHom ℂ)).mahlerMeasure = 2 := by
      have hP₂_eq : P₂ = C 2 * (X ^ 2 - 1) := by
        simp only [P₂, Q, mul_comp, C_comp, sub_comp, X_comp, one_comp]
      have hm : P₂.map (Int.castRingHom ℂ) = C (2 : ℂ) * (X ^ 2 - 1) := by
        rw [hP₂_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        norm_num
      rw [hm, mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sq_sub_one]
      norm_num
    rw [hM₁, hM₂]
    norm_num

/-- Concrete positive witness for `Polynomial.mahlerMeasure_pow_le_of_dvd_comp_pow`:
`P₁ = X - 2`, `Q = X - 4`, `P₂ = X ^ 2 - 4`, `r = 2` satisfy all hypotheses and yield
`M(P₁) ^ 2 = 4 ≤ 4 = M(P₂)`. -/
theorem mahlerMeasure_pow_le_of_dvd_comp_pow_witness :
    let P₁ : ℤ[X] := X - C 2
    let Q : ℤ[X] := X - C 4
    let P₂ : ℤ[X] := Q.comp (X ^ 2)
    P₁ ≠ 0 ∧ P₁.IsPrimitive ∧ P₂ ≠ 0 ∧ Nat.Prime 2 ∧ P₁.natDegree ^ 2 < 2 ∧
      P₁ ∣ P₂ ∧ P₂ = Q.comp (X ^ 2) ∧
      (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 = 4 ∧
      (P₂.map (Int.castRingHom ℂ)).mahlerMeasure = 4 ∧
      (P₁.map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 ≤
        (P₂.map (Int.castRingHom ℂ)).mahlerMeasure := by
  dsimp only
  have hP₁ : (X - C (2 : ℤ)).IsPrimitive := (monic_X_sub_C 2).isPrimitive
  have hP₁_ne : (X - C (2 : ℤ)) ≠ 0 := X_sub_C_ne_zero 2
  have hP₂_eq : (X - C (4 : ℤ)).comp (X ^ 2) = (X - C 2) * (X + C 2) := by
    rw [sub_comp, X_comp, C_comp]
    have h4 : C (4 : ℤ) = C 2 ^ 2 := by
      rw [← C_pow]
      norm_num
    rw [h4]
    ring
  have hP₂_ne : ((X - C (4 : ℤ)).comp (X ^ 2)) ≠ 0 := by
    rw [hP₂_eq]
    exact mul_ne_zero (X_sub_C_ne_zero 2) (X_add_C_ne_zero 2)
  have hdeg : (X - C (2 : ℤ)).natDegree ^ 2 < 2 := by
    rw [natDegree_X_sub_C]
    norm_num
  have hdvd : (X - C (2 : ℤ)) ∣ (X - C (4 : ℤ)).comp (X ^ 2) := ⟨X + C 2, hP₂_eq⟩
  have hM₁ : ((X - C (2 : ℤ)).map (Int.castRingHom ℂ)).mahlerMeasure = 2 := by
    have hmap : (X - C (2 : ℤ)).map (Int.castRingHom ℂ) = X - C (2 : ℂ) := by
      simp [C_ofNat]
    rw [hmap, mahlerMeasure_X_sub_C_two]
  have hM₂ : (((X - C (4 : ℤ)).comp (X ^ 2)).map (Int.castRingHom ℂ)).mahlerMeasure = 4 := by
    rw [hP₂_eq, Polynomial.map_mul]
    have hmap_sub : (X - C (2 : ℤ)).map (Int.castRingHom ℂ) = X - C (2 : ℂ) := by simp [C_ofNat]
    have hmap_add : (X + C (2 : ℤ)).map (Int.castRingHom ℂ) = X + C (2 : ℂ) := by simp [C_ofNat]
    rw [hmap_sub, hmap_add, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_add_C]
    norm_num
  refine ⟨hP₁_ne, hP₁, hP₂_ne, Nat.prime_two, hdeg, hdvd, rfl, ?_, hM₂, ?_⟩
  · rw [hM₁]; norm_num
  · exact mahlerMeasure_pow_le_of_dvd_comp_pow hP₁_ne hP₁ hP₂_ne Nat.prime_two hdeg hdvd rfl

end SharpnessAndWitnesses

end Polynomial

