module

public import PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian
public import Mathlib.LinearAlgebra.Dimension.Localization

import PaperLib.Algebra.OreExtension.Opposite
import Mathlib.Algebra.Polynomial.Expand

/-!
# The Skew Hilbert Basis Theorem, Strong Rank Condition, and Curtis–Ore Skew Fraction Rings

This module contrasts ascending chain conditions against noncommutative localization for an Ore
extension `R[X; σ, δ]` (`TauCeti.OreExtension σ δ`), building on the leading-ideal and Hopfian
infrastructure re-exported from `PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian`:

1. **Leading-coefficient left ideals (`PaperLib.OreExtension.leadingIdeal`,
   `PaperLib.OreExtension.leadingIdeal_mono_ideal`)**: for any left ideal
   `I : Ideal (OreExtension σ δ)` and degree bound `n : ℕ`, the subset
   `{a : R | ∃ p ∈ I, p.natDegree ≤ n ∧ coeff p n = a}` is a left ideal of `R` monotonic in `I` and
   shifting along `σ` via `σ (leadingIdeal I n) ⊆ leadingIdeal I (n + 1)`.
2. **Noetherian Hopfianness and the skew Hilbert basis theorem
   (`PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing`,
   `PaperLib.OreExtension.isNoetherianRing`, `isNoetherianRing_of_bijective`,
   `isNoetherianRing_mulOpposite_of_bijective`,
   `not_isNoetherianRing_oreExtension_polynomial_rat_sq`)**: every surjective ring endomorphism of a
   left Noetherian ring is bijective; consequently `OreExtension σ δ` is left Noetherian whenever
   `R` is left Noetherian and `σ` is surjective (re-exported as
   `PaperLib.OreExtension.isNoetherianRing` from
   `PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian`), and `(OreExtension σ δ)ᵐᵒᵖ` is left
   Noetherian whenever `Rᵐᵒᵖ` is left Noetherian and `σ` is bijective. Over `Polynomial ℚ` with the
   injective non-surjective endomorphism `T ↦ T ^ 2`, `OreExtension σ 0` fails to be left
   Noetherian.
3. **Strong rank condition, left Ore domains, and the Curtis–Ore theorem
   (`OreLocalization.numeratorRingHom_injective`, `OreLocalization.strongRankCondition_of_oreSet`,
   `OreLocalization.strongRankCondition_iff_nonempty_oreSet`,
   `nonempty_oreSet_nonZeroDivisors_of_strongRankCondition`, `strongRankCondition_of_injective`,
   `nonempty_oreSet_nonZeroDivisors`, `exists_oreSet_and_injective_numeratorRingHom`)**: a domain
   satisfies `StrongRankCondition` if and only if its nonzero elements `R⁰` form a left Ore set, in
   which case `R[R⁰⁻¹]` is a division ring into which `R` embeds via `numeratorRingHom`. Over any
   left Ore domain `R` with an injective twist `σ` (without assuming surjectivity of `σ` or
   Noetherianity of `R`), `OreExtension σ δ` is again a left Ore domain satisfying
   `StrongRankCondition`. We conclude with a non-Noetherian left Ore domain witness over
   `MvPolynomial ℕ ℚ` and a non-Ore domain witness on `FreeAlgebra ℚ (Fin 2)`.

## Main declarations

- `PaperLib.OreExtension.leadingIdeal`, `PaperLib.OreExtension.mem_leadingIdeal_iff`,
  `PaperLib.OreExtension.leadingIdeal_mono_ideal`,
  `PaperLib.OreExtension.map_mem_leadingIdeal_succ`,
  `PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing`, and
  `PaperLib.OreExtension.isNoetherianRing` (re-exported from
  `PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian`): degree-`n` leading-coefficient left
  ideals of left ideals in `OreExtension σ δ`, Hopfianness of left Noetherian rings, and the left
  skew Hilbert basis theorem.
- `TauCeti.OreExtension.isNoetherianRing_of_bijective`,
  `TauCeti.OreExtension.isNoetherianRing_mulOpposite_of_bijective`: bijective-twist and opposite
  skew Hilbert basis theorems.
- `TauCeti.OreExtension.not_isNoetherianRing_oreExtension_polynomial_rat_sq`: failure of left
  Noetherianity over `Polynomial ℚ` for the injective non-surjective twist `T ↦ T ^ 2`.
- `OreLocalization.numeratorRingHom_injective`, `OreLocalization.strongRankCondition_of_oreSet`,
  `OreLocalization.strongRankCondition_iff_nonempty_oreSet`: equivalence of `StrongRankCondition`
  and the left Ore condition on domains, plus injectivity of `numeratorRingHom : R →+* R[R⁰⁻¹]`.
- `TauCeti.OreExtension.nonempty_oreSet_nonZeroDivisors_of_strongRankCondition`,
  `TauCeti.OreExtension.strongRankCondition_of_injective`,
  `TauCeti.OreExtension.nonempty_oreSet_nonZeroDivisors`,
  `TauCeti.OreExtension.exists_oreSet_and_injective_numeratorRingHom`: Curtis–Ore theorem and
  skew-fraction division ring embedding.
- `TauCeti.OreExtension.mvPolynomial_nat_rat_shift_ore_not_noetherian`,
  `TauCeti.OreExtension.freeAlgebra_rat_fin_two_not_strongRankCondition_and_isEmpty_oreSet`:
  non-Noetherian Ore domain witness and free-algebra non-Ore domain witness.
-/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

/-! ### 1. Noetherian Hopfianness and the skew Hilbert basis theorem -/

namespace TauCeti.OreExtension

section SkewHilbertBasis

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Specialization of `PaperLib.OreExtension.isNoetherianRing` to bijective twists. -/
theorem isNoetherianRing_of_bijective [IsNoetherianRing R] (hσ : Function.Bijective σ) :
    IsNoetherianRing (OreExtension σ δ) :=
  PaperLib.OreExtension.isNoetherianRing hσ.surjective

/-- **Opposite skew Hilbert basis theorem**: if `Rᵐᵒᵖ` is left Noetherian (equivalently, `R` is
right Noetherian) and `σ : R →ₐ[k] R` is bijective, then `(OreExtension σ δ)ᵐᵒᵖ` is left
Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_bijective [IsNoetherianRing Rᵐᵒᵖ]
    (hσ : Function.Bijective σ) :
    IsNoetherianRing (OreExtension σ δ)ᵐᵒᵖ := by
  let eσ : R ≃ₐ[k] R := AlgEquiv.ofBijective σ hσ
  have _ : IsNoetherianRing (OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ)) :=
    isNoetherianRing_of_bijective (oppositeTwist_bijective eσ)
  exact isNoetherianRing_of_ringEquiv _
    (mulOppositeAlgEquivOfBijective hσ δ).toRingEquiv.symm

end SkewHilbertBasis

section NonSurjectiveNoetherianCounterexample

/-- Over the Noetherian ring `Polynomial ℚ` equipped with the injective non-surjective `ℚ`-algebra
endomorphism `σ : f(T) ↦ f(T ^ 2)` and zero derivation, the skew polynomial ring
`OreExtension σ 0` is not left Noetherian, showing that surjectivity of `σ` cannot be dropped from
`PaperLib.OreExtension.isNoetherianRing`. -/
theorem not_isNoetherianRing_oreExtension_polynomial_rat_sq :
    let σ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ :=
      Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)
    IsNoetherianRing (Polynomial ℚ) ∧ Function.Injective σ ∧ ¬ Function.Surjective σ ∧
      ¬ IsNoetherianRing (OreExtension σ 0) := by
  intro σ
  have hσ_app : ∀ p : Polynomial ℚ, σ p = Polynomial.expand ℚ 2 p := fun p ↦ by
    rw [← Polynomial.comp_eq_aeval, ← Polynomial.expand_eq_comp_X_pow]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro f g hfg
    apply Polynomial.expand_injective (R := ℚ) (n := 2) (by positivity)
    rw [← hσ_app, ← hσ_app, hfg]
  · intro hsurj
    obtain ⟨f, hf⟩ := hsurj Polynomial.X
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hf
    rw [hσ_app, Polynomial.coeff_expand (by positivity), Polynomial.coeff_X_one] at hc
    simp at hc
  · intro hNoeth
    let gen : ℕ → OreExtension σ 0 := fun k ↦ monomial (k + 1) Polynomial.X
    let chain : ℕ →o Ideal (OreExtension σ 0) :=
      { toFun := fun n ↦ Ideal.span (gen '' Set.Iio n)
        monotone' := fun m n hmn ↦ Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn)) }
    obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition chain
    have hmem_succ : gen N ∈ chain (N + 1) :=
      Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩
    have hmem_N : gen N ∈ chain N := by
      rw [hN (N + 1) (Nat.le_succ N)]
      exact hmem_succ
    have hmul_pres : ∀ (q x : OreExtension σ 0),
        ((∀ i : ℕ, (coeff x i).coeff 0 = 0) ∧ (coeff x (N + 1)).coeff 1 = 0) →
          (∀ i : ℕ, (coeff (q * x) i).coeff 0 = 0) ∧ (coeff (q * x) (N + 1)).coeff 1 = 0 := by
      intro q
      induction q using induction_on_mul with
      | C a =>
        intro x ihx
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [coeff_C_mul, Polynomial.mul_coeff_zero, ihx.1 i, mul_zero]
        · rw [coeff_C_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ihx.1 (N + 1), ihx.2,
            mul_zero, mul_zero, add_zero]
      | X =>
        intro x ihx
        refine ⟨fun i ↦ ?_, ?_⟩
        · cases i with
          | zero => simp
          | succ i =>
            rw [coeff_X_mul_succ]
            simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
            rw [hσ_app, Polynomial.coeff_expand (by positivity)]
            simp [ihx.1 i]
        · rw [coeff_X_mul_succ]
          simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
          rw [hσ_app, Polynomial.coeff_expand (by positivity)]
          simp
      | add q₁ q₂ h₁ h₂ =>
        intro x ihx
        rw [add_mul]
        exact ⟨fun i ↦ by simp [(h₁ x ihx).1 i, (h₂ x ihx).1 i],
          by simp [(h₁ x ihx).2, (h₂ x ihx).2]⟩
      | mul q₁ q₂ h₁ h₂ =>
        intro x ihx
        rw [mul_assoc]
        exact h₁ (q₂ * x) (h₂ x ihx)
    have hvanish : ∀ p ∈ chain N,
        (∀ i : ℕ, (coeff p i).coeff 0 = 0) ∧ (coeff p (N + 1)).coeff 1 = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨j, hj, rfl⟩
        have hj' : j ≠ N := ne_of_lt hj
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [show gen j = monomial (j + 1) Polynomial.X from rfl, coeff_monomial]
          split_ifs <;> simp
        · rw [show gen j = monomial (j + 1) Polynomial.X from rfl, coeff_monomial]
          simp [hj']
      · simp
      · intro x y _ _ hx hy
        exact ⟨fun i ↦ by simp [hx.1 i, hy.1 i], by simp [hx.2, hy.2]⟩
      · intro q x _ ihx
        exact hmul_pres q x ihx
    exact one_ne_zero ((by simp [gen] : (coeff (gen N) (N + 1)).coeff 1 = 1).symm.trans
      (hvanish (gen N) hmem_N).2)

end NonSurjectiveNoetherianCounterexample

end TauCeti.OreExtension

/-! ### 2. Strong rank condition, left Ore domains, and Curtis–Ore localization -/

namespace OreLocalization

section Ring

variable {R : Type*} [Ring R]

/-- When the non-zero-divisors `R⁰` of a ring `R` form a left Ore set, the canonical ring
homomorphism `numeratorRingHom : R →+* R[R⁰⁻¹]` sending `r` to `r /ₒ 1` is injective. -/
theorem numeratorRingHom_injective [OreSet R⁰] :
    Function.Injective (numeratorRingHom (R := R) (S := R⁰)) :=
  numeratorHom_inj inf_le_left

private lemma exists_common_left_denom [OreSet R⁰] {m : ℕ} (v : Fin m → R[R⁰⁻¹]) :
    ∃ (s : R⁰) (r : Fin m → R), ∀ i : Fin m, v i = r i /ₒ s := by
  induction m with
  | zero => exact ⟨1, Fin.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨s₀, r₀, h₀⟩ := ih (fun j ↦ v j.castSucc)
    obtain ⟨r_last, s_last, h_last⟩ : ∃ (rl : R) (sl : R⁰), v (Fin.last m) = rl /ₒ sl := by
      induction v (Fin.last m) using OreLocalization.ind with | _ rl sl => exact ⟨rl, sl, rfl⟩
    rcases oreCondition (s₀ : R) s_last with ⟨t, u, htu⟩
    refine ⟨u * s₀, Fin.snoc (fun i ↦ (u : R) * r₀ i) (t * r_last), fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, h_last, OreLocalization.expand r_last s_last t]
      · congr 1
        exact Subtype.ext htu.symm
      · rw [← htu]
        exact (u * s₀).property
    · rw [Fin.snoc_castSucc, h₀ j, OreLocalization.expand' (r₀ j) s₀ u, Submonoid.smul_def,
        smul_eq_mul]

end Ring

section Domain

variable {R : Type*} [Ring R] [IsDomain R]

/-- Every left Ore domain satisfies the strong rank condition. -/
theorem strongRankCondition_of_oreSet [OreSet R⁰] : StrongRankCondition R := by
  rw [strongRankCondition_iff_succ]
  intro n f hf
  let Q := R[R⁰⁻¹]
  let φ : R →+* Q := numeratorRingHom (R := R) (S := R⁰)
  let F : (Fin (n + 1) → Q) →ₗ[Q] (Fin n → Q) :=
    { toFun := fun v j ↦ ∑ i : Fin (n + 1), v i * φ (f (Pi.single i 1) j)
      map_add' := fun v w ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hF_not_inj : ¬ Function.Injective F :=
    (strongRankCondition_iff_succ Q).mp inferInstance n F
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hF_not_inj
  push Not at hF_not_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hF_not_inj
  rw [LinearMap.mem_ker] at hv_ker
  obtain ⟨s, r, hr⟩ := exists_common_left_denom v
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hv_ne
    ext i
    simp [hr i, hr0]
  have hfr_zero : f r = 0 := by
    have hr_decomp : r = ∑ i : Fin (n + 1), r i • Pi.single i (1 : R) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    ext j
    have hFj := congrFun hv_ker j
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hFj
    have hterm : ∀ i : Fin (n + 1),
        v i * φ (f (Pi.single i 1) j) = (1 /ₒ s) * φ (r i * f (Pi.single i 1) j) := by
      intro i
      rw [hr i]
      dsimp only [φ]
      rw [numeratorRingHom_apply, numeratorRingHom_apply, mul_div_one,
        OreLocalization.one_div_mul, one_mul]
    have hsum : (∑ i : Fin (n + 1), v i * φ (f (Pi.single i 1) j)) =
        (∑ i : Fin (n + 1), r i * f (Pi.single i 1) j) /ₒ s := by
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
      dsimp only [φ]
      rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
    rw [hsum, ← zero_oreDiv' s, oreDiv_eq_iff] at hFj
    rcases hFj with ⟨u, w, hu, hw⟩
    simp only [Submonoid.smul_def, smul_eq_mul, mul_zero] at hu hw
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, zero_mul] at hw
      exact mul_ne_zero (nonZeroDivisors.coe_ne_zero u) (nonZeroDivisors.coe_ne_zero s) hw
    have hsum0 : ∑ i : Fin (n + 1), r i * f (Pi.single i 1) j = 0 :=
      (mul_eq_zero.mp hu.symm).resolve_left hw_ne
    rw [hr_decomp, map_sum, Finset.sum_apply]
    simpa [smul_eq_mul] using hsum0
  exact hr_ne (hf (hfr_zero.trans f.map_zero.symm))

/-- A domain satisfies the strong rank condition if and only if its multiplicative submonoid of
nonzero elements `R⁰` satisfies the left Ore condition. -/
theorem strongRankCondition_iff_nonempty_oreSet :
    StrongRankCondition R ↔ Nonempty (OreSet R⁰) :=
  ⟨fun _ ↦ nonempty_oreSet_of_strongRankCondition, fun ⟨_⟩ ↦ strongRankCondition_of_oreSet⟩

end Domain

end OreLocalization

namespace TauCeti.OreExtension

section CurtisOre

variable {k R : Type*} [CommSemiring k] [Ring R] [IsDomain R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- **Curtis–Ore theorem** (from `StrongRankCondition R`): if `R` is a domain satisfying the strong
rank condition and `σ : R →ₐ[k] R` is injective, then the nonzero elements `(OreExtension σ δ)⁰`
form a left Ore set in `OreExtension σ δ` for every `σ`-derivation `δ`. -/
theorem nonempty_oreSet_nonZeroDivisors_of_strongRankCondition [StrongRankCondition R]
    (hσ : Function.Injective σ) :
    Nonempty (OreLocalization.OreSet (OreExtension σ δ)⁰) := by
  let _ : IsDomain (OreExtension σ δ) := isDomain hσ
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro p qs
  rcases qs with ⟨q, hq_mem⟩
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq_mem
  by_cases hp : p = 0
  · exact ⟨0, 1, by simp [hp]⟩
  · set d : ℕ := max p.natDegree q.natDegree
    have h_add : d + 1 + (d + 1) = 2 * d + 2 := by omega
    let eIdx : Fin (2 * d + 2) ≃ Fin (d + 1) ⊕ Fin (d + 1) :=
      (finCongr h_add.symm).trans finSumFinEquiv.symm
    let basisPoly : Fin (d + 1) ⊕ Fin (d + 1) → OreExtension σ δ
      | Sum.inl i => X ^ (i : ℕ) * p
      | Sum.inr i => X ^ (i : ℕ) * q
    let L : (Fin (2 * d + 2) → R) →ₗ[R] (Fin (2 * d + 1) → R) :=
      { toFun := fun c m ↦
          ∑ idx : Fin (2 * d + 2), c idx * coeff (basisPoly (eIdx idx)) m
        map_add' := fun c₁ c₂ ↦ by ext m; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by ext m; simp [mul_assoc, Finset.mul_sum] }
    have hL_not_inj : ¬ Function.Injective L :=
      (strongRankCondition_iff_succ R).mp inferInstance (2 * d + 1) L
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hL_not_inj
    push Not at hL_not_inj
    obtain ⟨c, hc_ker, hc_ne⟩ := hL_not_inj
    rw [LinearMap.mem_ker] at hc_ker
    let uCoeff : Fin (d + 1) → R := fun i ↦ c (eIdx.symm (Sum.inl i))
    let wCoeff : Fin (d + 1) → R := fun i ↦ c (eIdx.symm (Sum.inr i))
    let u : OreExtension σ δ := ∑ i : Fin (d + 1), monomial (i : ℕ) (uCoeff i)
    let v : OreExtension σ δ := ∑ i : Fin (d + 1), monomial (i : ℕ) (-wCoeff i)
    have h_comb_eq : u * p - v * q =
        ∑ idx : Fin (2 * d + 2), C (c idx) * basisPoly (eIdx idx) := by
      have hu_mul : u * p = ∑ i : Fin (d + 1), C (uCoeff i) * (X ^ (i : ℕ) * p) := by
        simp only [u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, mul_assoc]
      have hv_mul : v * q = -∑ i : Fin (d + 1), C (wCoeff i) * (X ^ (i : ℕ) * q) := by
        simp only [v, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, map_neg, neg_mul, neg_mul, mul_assoc]
      rw [hu_mul, hv_mul, sub_neg_eq_add]
      symm
      rw [← eIdx.symm.sum_comp]
      simp [basisPoly, uCoeff, wCoeff, Fintype.sum_sum_type]
    have h_comb_zero : u * p - v * q = 0 := by
      ext n
      rw [h_comb_eq, finsetSum_coeff, coeff_zero]
      by_cases hn : n < 2 * d + 1
      · have hLn := congrFun hc_ker ⟨n, hn⟩
        simpa [L] using hLn
      · refine Finset.sum_eq_zero fun idx _ ↦ ?_
        rw [coeff_C_mul]
        have hdeg_le : (basisPoly (eIdx idx)).natDegree ≤ 2 * d := by
          cases hsum : eIdx idx with
          | inl i =>
            have hp_le : p.natDegree ≤ d := le_max_left _ _
            exact (natDegree_X_pow_mul_le p i).trans (by omega)
          | inr i =>
            have hq_le : q.natDegree ≤ d := le_max_right _ _
            exact (natDegree_X_pow_mul_le q i).trans (by omega)
        rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have huv_eq : u * p = v * q := sub_eq_zero.mp h_comb_zero
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! huv0
      rcases huv0 with ⟨hu0, hv0⟩
      apply hc_ne
      ext idx
      cases h : eIdx idx with
      | inl i =>
        rw [eIdx.eq_symm_apply.mpr h]
        have hui := congrArg (fun f ↦ coeff f (i : ℕ)) hu0
        simp only [u, finsetSum_coeff, coeff_monomial, Fin.val_inj, coeff_zero] at hui
        simpa [uCoeff] using hui
      | inr i =>
        rw [eIdx.eq_symm_apply.mpr h]
        have hvi := congrArg (fun f ↦ coeff f (i : ℕ)) hv0
        simp only [v, finsetSum_coeff, coeff_monomial, Fin.val_inj, coeff_zero] at hvi
        have hneg : -wCoeff i = 0 := by simpa using hvi
        exact neg_eq_zero.mp hneg
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul] at huv_eq
      have hv0 : v = 0 := (mul_eq_zero.mp huv_eq.symm).resolve_right hq
      exact huv_ne.elim (fun h ↦ h hu0) (fun h ↦ h hv0)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu_ne⟩, huv_eq⟩

/-- Over a domain satisfying `StrongRankCondition`, any Ore extension by an injective twist
satisfies `StrongRankCondition`. -/
theorem strongRankCondition_of_injective [StrongRankCondition R] (hσ : Function.Injective σ) :
    StrongRankCondition (OreExtension σ δ) := by
  let _ : IsDomain (OreExtension σ δ) := isDomain hσ
  obtain ⟨_⟩ := nonempty_oreSet_nonZeroDivisors_of_strongRankCondition (δ := δ) hσ
  exact OreLocalization.strongRankCondition_of_oreSet

/-- **Curtis–Ore theorem** (from `OreSet R⁰`): if `R` is a left Ore domain and `σ : R →ₐ[k] R` is
injective, then `(OreExtension σ δ)⁰` is a left Ore set in `OreExtension σ δ`. -/
theorem nonempty_oreSet_nonZeroDivisors [OreLocalization.OreSet R⁰] (hσ : Function.Injective σ) :
    Nonempty (OreLocalization.OreSet (OreExtension σ δ)⁰) := by
  have _ : StrongRankCondition R := OreLocalization.strongRankCondition_of_oreSet
  exact nonempty_oreSet_nonZeroDivisors_of_strongRankCondition hσ

/-- Over a left Ore domain `R` with an injective twist `σ`, `OreExtension σ δ` admits a left Ore
set structure on `(OreExtension σ δ)⁰` whose left Ore localization
`(OreExtension σ δ)[(OreExtension σ δ)⁰⁻¹]` is a division ring into which `OreExtension σ δ` embeds
injectively via `OreLocalization.numeratorRingHom`. -/
theorem exists_oreSet_and_injective_numeratorRingHom [OreLocalization.OreSet R⁰]
    (hσ : Function.Injective σ) :
    ∃ (_ : OreLocalization.OreSet (OreExtension σ δ)⁰)
      (_ : DivisionRing (OreExtension σ δ)[(OreExtension σ δ)⁰⁻¹]),
      Function.Injective
        (OreLocalization.numeratorRingHom (R := OreExtension σ δ)
          (S := (OreExtension σ δ)⁰)) := by
  let _ : IsDomain (OreExtension σ δ) := isDomain hσ
  obtain ⟨hO⟩ := nonempty_oreSet_nonZeroDivisors (δ := δ) hσ
  exact ⟨hO, inferInstance, OreLocalization.numeratorRingHom_injective⟩

end CurtisOre

/-! ### 3. Non-Noetherian Ore witness and free-algebra non-Ore witness -/

section LocalizationWitnesses

/-- Over the non-Noetherian commutative polynomial ring `MvPolynomial ℕ ℚ` in countably infinitely
many variables equipped with the injective shift endomorphism `T_i ↦ T_{i + 1}`, the skew
polynomial ring `OreExtension σ 0` is a non-Noetherian domain satisfying both
`StrongRankCondition` and the left Ore condition. -/
theorem mvPolynomial_nat_rat_shift_ore_not_noetherian :
    let σ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
      MvPolynomial.aeval (fun i : ℕ ↦ MvPolynomial.X (i + 1))
    IsDomain (OreExtension σ 0) ∧ StrongRankCondition (OreExtension σ 0) ∧
      Nonempty (OreLocalization.OreSet (OreExtension σ 0)⁰) ∧
      ¬ IsNoetherianRing (OreExtension σ 0) := by
  intro σ
  have hσ_inj : Function.Injective σ := by
    have hren : σ = MvPolynomial.rename (fun i : ℕ ↦ i + 1) :=
      (MvPolynomial.rename_eq_aeval (fun i : ℕ ↦ i + 1)).symm
    rw [hren]
    exact MvPolynomial.rename_injective _ (fun _ _ h ↦ Nat.succ.inj h)
  refine ⟨isDomain hσ_inj, strongRankCondition_of_injective hσ_inj,
    nonempty_oreSet_nonZeroDivisors_of_strongRankCondition hσ_inj, fun hNoeth ↦ ?_⟩
  let gen : ℕ → OreExtension σ 0 := fun i ↦ C (MvPolynomial.X i)
  let chain : ℕ →o Ideal (OreExtension σ 0) :=
    { toFun := fun m ↦ Ideal.span (gen '' Set.Iio m)
      monotone' := fun m n hmn ↦ Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn)) }
  obtain ⟨M, hM⟩ := WellFoundedGT.monotone_chain_condition chain
  have hmem_succ : gen M ∈ chain (M + 1) :=
    Ideal.subset_span ⟨M, Nat.lt_succ_self M, rfl⟩
  have hmem_M : gen M ∈ chain M := by
    rw [hM (M + 1) (Nat.le_succ M)]
    exact hmem_succ
  let evalM : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ :=
    MvPolynomial.aeval (fun i : ℕ ↦ if i = M then (1 : ℚ) else 0)
  have hmul_pres : ∀ (q x : OreExtension σ 0),
      evalM (coeff x 0) = 0 → evalM (coeff (q * x) 0) = 0 := by
    intro q
    induction q using induction_on_mul with
    | C a =>
      intro x hx
      rw [coeff_C_mul, map_mul, hx, mul_zero]
    | X =>
      intro x _
      simp
    | add q₁ q₂ h₁ h₂ =>
      intro x hx
      rw [add_mul, coeff_add, map_add, h₁ x hx, h₂ x hx, add_zero]
    | mul q₁ q₂ h₁ h₂ =>
      intro x hx
      rw [mul_assoc]
      exact h₁ (q₂ * x) (h₂ x hx)
  have hvanish : ∀ p ∈ chain M, evalM (coeff p 0) = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hi, rfl⟩
      have hi_ne : i ≠ M := ne_of_lt hi
      simp [gen, evalM, hi_ne]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro q x _ ihx
      exact hmul_pres q x ihx
  have h1 : evalM (coeff (gen M) 0) = 1 := by
    simp [gen, evalM]
  exact one_ne_zero (h1.symm.trans (hvanish (gen M) hmem_M))

/-- The free associative algebra `FreeAlgebra ℚ (Fin 2)` on two noncommuting indeterminates is a
domain (via `FreeAlgebra.instIsDomain`) that fails both `StrongRankCondition` and the left Ore
condition on its nonzero elements. -/
theorem freeAlgebra_rat_fin_two_not_strongRankCondition_and_isEmpty_oreSet :
    ¬ StrongRankCondition (FreeAlgebra ℚ (Fin 2)) ∧
      IsEmpty (OreLocalization.OreSet (FreeAlgebra ℚ (Fin 2))⁰) := by
  have hisEmpty : IsEmpty (OreLocalization.OreSet (FreeAlgebra ℚ (Fin 2))⁰) := by
    rw [← not_nonempty_iff, OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
    push Not
    refine ⟨FreeAlgebra.ι ℚ 0,
      ⟨FreeAlgebra.ι ℚ 1, mem_nonZeroDivisors_of_ne_zero (FreeAlgebra.ι_ne_zero 1)⟩, ?_⟩
    rintro v ⟨u, hu⟩ huv
    have hu_ne : u ≠ 0 := nonZeroDivisors.ne_zero hu
    let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)
    have he_inj : e u ≠ 0 := fun h0 ↦ hu_ne (e.injective (h0.trans e.map_zero.symm))
    obtain ⟨w, hw⟩ : ∃ w : FreeMonoid (Fin 2), (e u).coeff w ≠ 0 := by
      by_contra! hall
      exact he_inj (MonoidAlgebra.ext (Finsupp.ext hall))
    have hmul_eq := congrArg e huv
    rw [map_mul, map_mul] at hmul_eq
    have he0 : e (FreeAlgebra.ι ℚ 0) = MonoidAlgebra.single (FreeMonoid.of 0) 1 := by
      simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    have he1 : e (FreeAlgebra.ι ℚ 1) = MonoidAlgebra.single (FreeMonoid.of 1) 1 := by
      simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    rw [he0, he1] at hmul_eq
    have hcoeff := congrArg (fun f : MonoidAlgebra ℚ (FreeMonoid (Fin 2)) ↦
      f.coeff (w * FreeMonoid.of 0)) hmul_eq
    have hlhs : (e u * MonoidAlgebra.single (FreeMonoid.of 0) 1).coeff (w * FreeMonoid.of 0) =
        (e u).coeff w := by
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul w]
      · exact mul_one _
      · intro m' _
        exact mul_right_cancel_iff
    have hrhs : (e v * MonoidAlgebra.single (FreeMonoid.of 1) 1).coeff (w * FreeMonoid.of 0) =
        0 := by
      refine MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d hd ↦ ?_
      have hlist := congrArg FreeMonoid.toList hd
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlist
      have hlast := List.append_inj_right' hlist rfl
      simp at hlast
    exact hw (hlhs.symm.trans (hcoeff.trans hrhs))
  exact ⟨fun hSRC ↦ hisEmpty.false
    (nonempty_oreSet_of_strongRankCondition (R := FreeAlgebra ℚ (Fin 2))).some, hisEmpty⟩

end LocalizationWitnesses

end TauCeti.OreExtension
