module

public import PaperLib.Probability.Distributions.WickComplex
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Isserlis–Wick Pair-Partition Formula for Centered Gaussian Families

This module develops the symmetric pair-block weight `ProbabilityTheory.pairBlockWeight`, proves
real and complex Isserlis–Wick pair-partition formulas for centered multivariate Gaussian laws
`multivariateGaussian 0 S`, centered jointly Gaussian random families, and continuous linear
functionals on Gaussian Banach spaces, and establishes Wick's theorem and infinite-product
realization for Hermitian complex Gaussian mode families on any additive commutative group.

## Main declarations

- **Symmetric pair-block weight & finset Wick**: `pairBlockWeight`, `pairBlockWeight_pair`,
  `pairBlockWeight_pairCov_eq_blockPairCov`, `sum_isPairing_pairBlockWeight_equiv`,
  `integral_prod_finset_linForm_stdRealGaussianPi`, `integral_mul_linForm_stdRealGaussianPi`.
- **Multivariate & Banach-space Isserlis–Wick**: `integral_prod_linear_multivariateGaussian_zero`,
  `integral_prod_eval_multivariateGaussian_zero`, `IsGaussian.integral_prod_sub_dual`,
  `integral_mul_of_hasLaw_multivariateGaussian_zero`,
  `integral_prod_of_hasLaw_multivariateGaussian_zero`.
- **Hermitian Gaussian modes**: `IsHermitianGaussianModes`, `isHermitianGaussianModes_iff`,
  `IsHermitianGaussianModes.integral_prod_eq_sum_isPairing`, `hermitianGaussianSpaceMeasure`,
  `IsHermitianGaussianModes.integral_prod_eq_card_compatible_isPairing`,
  `exists_isHermitianGaussianModes`, `exists_isHermitianGaussianModes_int`,
  `not_isHermitianGaussianModes_const_one`, `integral_pow_four_rademacher_ne_isserlis_pairing`.

## References

* Joren Brunekreef, Luca Lionni, Johannes Thürigen, *One-matrix differential reformulation of
  two-matrix models*, arXiv:2108.00540 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Matrix WithLp
open scoped BigOperators Nat Real

namespace ProbabilityTheory

/-! ### 1. Symmetric Pair-Block Weight and Pairing Reindexing -/

section PairBlockWeight

/-- Symmetric weight `(2 : 𝕂)⁻¹ * ∑ p ∈ B.offDiag, K p.1 p.2` assigned to a finite block `B` by
a kernel `K : α → α → 𝕂`. When `K` is symmetric on `{x, y}` (`x ≠ y`), this equals `K x y`. -/
noncomputable def pairBlockWeight {α 𝕂 : Type*} [Field 𝕂]
    (K : α → α → 𝕂) (B : Finset α) : 𝕂 := (2 : 𝕂)⁻¹ * ∑ p ∈ B.offDiag, K p.1 p.2

theorem pairBlockWeight_def {α 𝕂 : Type*} [Field 𝕂] (K : α → α → 𝕂) (B : Finset α) :
    pairBlockWeight K B = (2 : 𝕂)⁻¹ * ∑ p ∈ B.offDiag, K p.1 p.2 := rfl

@[simp, grind =] theorem pairBlockWeight_empty {α 𝕂 : Type*} [Field 𝕂] (K : α → α → 𝕂) :
    pairBlockWeight K (∅ : Finset α) = 0 := by simp [pairBlockWeight_def]

@[simp, grind =] theorem pairBlockWeight_singleton {α 𝕂 : Type*} [Field 𝕂] (K : α → α → 𝕂) (x : α) :
    pairBlockWeight K ({x} : Finset α) = 0 := by simp [pairBlockWeight_def]

/-- On `{x, y}` (`x ≠ y`) with `K x y = K y x`, `pairBlockWeight K {x, y} = K x y`. -/
@[simp, grind =]
theorem pairBlockWeight_pair {α 𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] [DecidableEq α]
    {K : α → α → 𝕂} {x y : α} (hxy : x ≠ y) (hsym : K x y = K y x) :
    pairBlockWeight K {x, y} = K x y := by
  have hoff : ({x, y} : Finset α).offDiag = {(x, y), (y, x)} := by
    ext ⟨u, v⟩; simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]; grind
  rw [pairBlockWeight_def, hoff, Finset.sum_pair (fun h ↦ hxy (Prod.mk.inj h).1), ← hsym,
    ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

/-- `pairBlockWeight` for `pairCov c` coincides with `blockPairCov c`. -/
@[simp, grind =]
theorem pairBlockWeight_pairCov_eq_blockPairCov {α : Type*} {r : ℕ}
    (c : α → Fin r → ℂ) (B : Finset α) :
    pairBlockWeight (pairCov c) B = blockPairCov c B := by
  rw [pairBlockWeight_def, blockPairCov_def, one_div]

/-- `pairBlockWeight` commutes with ring homomorphisms between fields. -/
theorem map_pairBlockWeight {α 𝕂 𝕃 : Type*} [Field 𝕂] [Field 𝕃] (f : 𝕂 →+* 𝕃)
    (K : α → α → 𝕂) (B : Finset α) :
    f (pairBlockWeight K B) = pairBlockWeight (fun u v ↦ f (K u v)) B := by
  simp [pairBlockWeight_def, map_mul, map_inv₀, map_ofNat, map_sum]

@[simp, grind =]
theorem ofReal_pairBlockWeight {α : Type*} (K : α → α → ℝ) (B : Finset α) :
    ((pairBlockWeight K B : ℝ) : ℂ) = pairBlockWeight (fun u v ↦ (K u v : ℂ)) B :=
  map_pairBlockWeight Complex.ofRealHom K B

private def finsetUnivEquiv (α : Type*) [Fintype α] : (Finset.univ : Finset α) ≃ α :=
  ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩

/-- Congruence of `pairBlockWeight` when two kernels agree on distinct elements of `B`. -/
theorem pairBlockWeight_congr {α 𝕂 : Type*} [Field 𝕂] {K₁ K₂ : α → α → 𝕂} {B : Finset α}
    (hK : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → K₁ u v = K₂ u v) :
    pairBlockWeight K₁ B = pairBlockWeight K₂ B :=
  congrArg _ (Finset.sum_congr rfl fun p hp ↦
    let ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp hp; hK p.1 hu p.2 hv hne)

/-- Congruence of `∏ B ∈ P.parts, pairBlockWeight K B` when kernels agree off the diagonal. -/
theorem prod_pairBlockWeight_congr {α 𝕂 : Type*} [DecidableEq α] [Field 𝕂]
    {s : Finset α} {P : Finpartition s} {K₁ K₂ : α → α → 𝕂}
    (hK : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → K₁ u v = K₂ u v) :
    ∏ B ∈ P.parts, pairBlockWeight K₁ B = ∏ B ∈ P.parts, pairBlockWeight K₂ B :=
  Finset.prod_congr rfl fun _ hB ↦
    pairBlockWeight_congr fun u hu v hv hne ↦ hK u (P.le hB hu) v (P.le hB hv) hne

private lemma filter_isPairing_empty {α : Type*} [DecidableEq α] :
    (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
      {Finpartition.empty (Finset α)} := by
  ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  obtain rfl : P = Finpartition.empty (Finset α) := by
    ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
  simp [Finpartition.isPairing_iff]

private lemma sum_isPairing_pairBlockWeight_equiv_card {α β 𝕂 : Type*}
    [DecidableEq α] [DecidableEq β] [Field 𝕂] [CharZero 𝕂] :
    ∀ (n : ℕ) (s : Finset α) (t : Finset β), #s = n → ∀ (e : s ≃ t)
      (K₁ : α → α → 𝕂) (K₂ : β → β → 𝕂),
      (∀ u v, K₁ u v = K₁ v u) → (∀ x y, K₂ x y = K₂ y x) →
      (∀ u v : s, (u : α) ≠ v → K₁ u.val v.val = K₂ (e u).val (e v).val) →
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
          ∏ B ∈ P.parts, pairBlockWeight K₁ B) =
        ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition t ↦ Q.IsPairing),
          ∏ C ∈ Q.parts, pairBlockWeight K₂ C
  | 0, s, t, hs, e, _, _, _, _, _ => by
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    obtain rfl : t = ∅ := Finset.card_eq_zero.mp (by simpa using (Fintype.card_congr e).symm)
    rw [filter_isPairing_empty, filter_isPairing_empty]; simp
  | 1, s, t, hs, e, _, _, _, _, _ => by
    have ht : #t = 1 := by simpa [hs] using (Fintype.card_congr e).symm
    rw [filter_eq_empty_iff.mpr fun _ _ ↦
        Finpartition.not_isPairing_of_not_even (hs ▸ by decide),
      filter_eq_empty_iff.mpr fun _ _ ↦
        Finpartition.not_isPairing_of_not_even (ht ▸ by decide), sum_empty, sum_empty]
  | n + 2, s, t, hs, e, K₁, K₂, hsym₁, hsym₂, hK => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let x : α := hne.choose; have hx : x ∈ s := hne.choose_spec
    let x' : β := (e ⟨x, hx⟩).val; have hx' : x' ∈ t := (e ⟨x, hx⟩).property
    rw [Finpartition.sum_filter_isPairing_eq_sum_erase hx (pairBlockWeight K₁),
      Finpartition.sum_filter_isPairing_eq_sum_erase hx' (pairBlockWeight K₂)]
    refine Finset.sum_bij (fun y hy ↦ (e ⟨y, mem_of_mem_erase hy⟩).val) ?_ ?_ ?_ ?_
    · exact fun y hy ↦ mem_erase.mpr ⟨fun hEq ↦ (mem_erase.mp hy).1
        (congrArg Subtype.val (e.injective (Subtype.ext hEq))),
        (e ⟨y, mem_of_mem_erase hy⟩).property⟩
    · exact fun _ _ _ _ hEq ↦ congrArg Subtype.val (e.injective (Subtype.ext hEq))
    · intro z hz
      refine ⟨(e.symm ⟨z, mem_of_mem_erase hz⟩).val, mem_erase.mpr ⟨fun hEq ↦ ?_,
        (e.symm ⟨z, mem_of_mem_erase hz⟩).property⟩, by simp⟩
      have h2 := congrArg (fun u ↦ (e u).val)
        (Subtype.ext hEq : e.symm ⟨z, mem_of_mem_erase hz⟩ = ⟨x, hx⟩)
      exact (mem_erase.mp hz).1 (by simpa using h2)
    · intro y hy
      have hy_ne_x : x ≠ y := (mem_erase.mp hy).1.symm
      have hy'_ne_x' : x' ≠ (e ⟨y, mem_of_mem_erase hy⟩).val := fun h ↦
        hy_ne_x (congrArg Subtype.val (e.injective (Subtype.ext h)))
      rw [pairBlockWeight_pair hy_ne_x (hsym₁ x y), pairBlockWeight_pair hy'_ne_x' (hsym₂ _ _),
        hK ⟨x, hx⟩ ⟨y, mem_of_mem_erase hy⟩ hy_ne_x]
      congr 1
      let e' : ((s.erase x).erase y) ≃ ((t.erase x').erase (e ⟨y, mem_of_mem_erase hy⟩).val) :=
        { toFun u := ⟨(e ⟨u.val, mem_of_mem_erase (mem_of_mem_erase u.property)⟩).val,
            mem_erase.mpr ⟨fun h ↦ (mem_erase.mp u.property).1
              (congrArg Subtype.val (e.injective (Subtype.ext h))),
            mem_erase.mpr ⟨fun h ↦ (mem_erase.mp (mem_of_mem_erase u.property)).1
              (congrArg Subtype.val (e.injective (Subtype.ext h))), (e ⟨u.val, _⟩).property⟩⟩⟩
          invFun v := ⟨(e.symm ⟨v.val, mem_of_mem_erase (mem_of_mem_erase v.property)⟩).val,
            mem_erase.mpr ⟨fun h ↦ (mem_erase.mp v.property).1 (by
              simpa using congrArg (fun w ↦ (e w).val)
                (Subtype.ext h : e.symm ⟨v.val, _⟩ = ⟨y, mem_of_mem_erase hy⟩)),
            mem_erase.mpr ⟨fun h ↦ (mem_erase.mp (mem_of_mem_erase v.property)).1 (by
              simpa using congrArg (fun w ↦ (e w).val)
                (Subtype.ext h : e.symm ⟨v.val, _⟩ = ⟨x, hx⟩)),
              (e.symm ⟨v.val, _⟩).property⟩⟩⟩
          left_inv _ := Subtype.ext (by simp)
          right_inv _ := Subtype.ext (by simp) }
      exact sum_isPairing_pairBlockWeight_equiv_card n _ _
        (by rw [card_erase_of_mem hy, card_erase_of_mem hx, hs]; omega) e' K₁ K₂ hsym₁ hsym₂
        fun u v huv ↦ hK ⟨u.val, mem_of_mem_erase (mem_of_mem_erase u.property)⟩
          ⟨v.val, mem_of_mem_erase (mem_of_mem_erase v.property)⟩ huv

/-- Reindexing equivalence for pair-partition sums of `pairBlockWeight`: if `e : s ≃ t` is a
bijection between two finsets and `K₁`, `K₂` are symmetric kernels agreeing under `e` off the
diagonal, then the pair-partition sums over `s` and `t` coincide. -/
theorem sum_isPairing_pairBlockWeight_equiv {α β 𝕂 : Type*}
    [DecidableEq α] [DecidableEq β] [Field 𝕂] [CharZero 𝕂]
    {s : Finset α} {t : Finset β} (e : s ≃ t) {K₁ : α → α → 𝕂}
    {K₂ : β → β → 𝕂} (hsym₁ : ∀ u v : α, K₁ u v = K₁ v u)
    (hsym₂ : ∀ x y : β, K₂ x y = K₂ y x)
    (hK : ∀ u v : s, (u : α) ≠ v → K₁ u.val v.val = K₂ (e u).val (e v).val) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K₁ B) =
      ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition t ↦ Q.IsPairing),
        ∏ C ∈ Q.parts, pairBlockWeight K₂ C :=
  sum_isPairing_pairBlockWeight_equiv_card #s s t rfl e K₁ K₂ hsym₁ hsym₂ hK

/-- Any finite product of complex linear functionals of `stdRealGaussianPi r` indexed by an
arbitrary finset `s : Finset α` is integrable. -/
theorem integrable_prod_finset_linForm_stdRealGaussianPi {α : Type*} {r : ℕ}
    (s : Finset α) (c : α → Fin r → ℂ) :
    Integrable (fun g : Fin r → ℝ ↦ ∏ u ∈ s, ∑ b : Fin r, c u b * (g b : ℂ))
      (stdRealGaussianPi r) := by
  classical
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  refine (integrable_prod_linForm_stdRealGaussianPi (fun k : Fin #s ↦ c (e k).val)).congr
    (ae_of_all _ fun g ↦ ?_)
  simp only [linForm_apply]
  rw [← Finset.prod_attach s (fun u ↦ ∑ b : Fin r, c u b * (g b : ℂ))]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- **General Complex Wick / Isserlis Formula on Any Finset**: for any `[DecidableEq α]`,
`s : Finset α`, and `c : α → Fin r → ℂ`, the expectation of `∏ u ∈ s, ∑ b, c u b * g b` under
`stdRealGaussianPi r` equals the sum over `P.IsPairing` of `∏ B ∈ P.parts, pairBlockWeight`
(vanishing automatically when `Odd #s`). -/
theorem integral_prod_finset_linForm_stdRealGaussianPi {α : Type*} [DecidableEq α] {r : ℕ}
    (s : Finset α) (c : α → Fin r → ℂ) :
    ∫ g : Fin r → ℝ,
        (∏ u ∈ s, ∑ b : Fin r, c u b * (g b : ℂ)) ∂(stdRealGaussianPi r) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (pairCov c) B := by
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  let cFin : Fin #s → Fin r → ℂ := fun k ↦ c (e k).val
  have hlhs : ∫ g : Fin r → ℝ,
        (∏ u ∈ s, ∑ b : Fin r, c u b * (g b : ℂ)) ∂(stdRealGaussianPi r) =
      ∫ g : Fin r → ℝ, (∏ k : Fin #s, linForm cFin k g) ∂(stdRealGaussianPi r) :=
    integral_congr_ae (ae_of_all _ fun g ↦ by
      dsimp only [linForm_apply, cFin]
      rw [← Finset.prod_attach s (fun u ↦ ∑ b : Fin r, c u b * (g b : ℂ))]
      exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm)
  rw [hlhs]
  rcases Nat.even_or_odd #s with ⟨E, hE⟩ | ⟨E, hE⟩
  · let eEven : Fin (2 * E) ≃ Fin #s := finCongr (by omega)
    let cEven : Fin (2 * E) → Fin r → ℂ := fun k ↦ cFin (eEven k)
    have hprod : ∫ g : Fin r → ℝ, (∏ k : Fin #s, linForm cFin k g) ∂(stdRealGaussianPi r) =
        ∫ g : Fin r → ℝ, (∏ k : Fin (2 * E), linForm cEven k g) ∂(stdRealGaussianPi r) :=
      integral_congr_ae (ae_of_all _ fun g ↦ (Fintype.prod_equiv eEven _ _ fun _ ↦ rfl).symm)
    rw [hprod, integral_prod_linForm_stdRealGaussianPi_even cEven]
    simp_rw [← pairBlockWeight_pairCov_eq_blockPairCov]
    exact sum_isPairing_pairBlockWeight_equiv
      ((finsetUnivEquiv (Fin (2 * E))).trans (eEven.trans e))
      (pairCov_comm cEven) (pairCov_comm c) fun _ _ _ ↦ rfl
  · let eOdd : Fin (2 * E + 1) ≃ Fin #s := finCongr hE.symm
    let cOdd : Fin (2 * E + 1) → Fin r → ℂ := fun k ↦ cFin (eOdd k)
    have hprod : ∫ g : Fin r → ℝ, (∏ k : Fin #s, linForm cFin k g) ∂(stdRealGaussianPi r) =
        ∫ g : Fin r → ℝ, (∏ k : Fin (2 * E + 1), linForm cOdd k g) ∂(stdRealGaussianPi r) :=
      integral_congr_ae (ae_of_all _ fun g ↦ (Fintype.prod_equiv eOdd _ _ fun _ ↦ rfl).symm)
    rw [hprod, integral_prod_linForm_stdRealGaussianPi_of_odd cOdd,
      filter_eq_empty_iff.mpr fun _ _ ↦
        Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr ⟨E, hE⟩), sum_empty]

/-- The expectation of a binary product of complex linear functionals of `stdRealGaussianPi r`
equals their bilinear pair covariance `pairCov c i j`. -/
theorem integral_mul_linForm_stdRealGaussianPi {m r : ℕ}
    (c : Fin m → Fin r → ℂ) (i j : Fin m) :
    ∫ g : Fin r → ℝ, linForm c i g * linForm c j g ∂(stdRealGaussianPi r) =
      pairCov c i j := by
  let cBool : Bool → Fin r → ℂ := fun b ↦ if b then c j else c i
  have hlhs : (fun g : Fin r → ℝ ↦ linForm c i g * linForm c j g) =
      fun g ↦ ∏ b ∈ (Finset.univ : Finset Bool), ∑ a : Fin r, cBool b a * (g a : ℂ) := by
    ext g; simp [cBool, linForm_apply, mul_comm]
  have huniq :
      (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset Bool) ↦ Q.IsPairing) =
        {Finpartition.indiscrete (Finset.univ_nonempty (α := Bool)).ne_empty} := by
    ext Q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
    · ext B; rw [Finpartition.indiscrete_parts, mem_singleton]
      refine ⟨fun hB ↦ eq_of_subset_of_card_le (subset_univ B)
        (by rw [Finpartition.isPairing_iff.mp hQ B hB]; decide), fun hB ↦ ?_⟩
      subst hB; obtain ⟨C, hC, _⟩ := Q.exists_mem (mem_univ false)
      exact (eq_of_subset_of_card_le (subset_univ C)
        (by rw [Finpartition.isPairing_iff.mp hQ C hC]; decide)) ▸ hC
    · subst hQ; rw [Finpartition.isPairing_iff]
      intro B hB; rw [Finpartition.indiscrete_parts, mem_singleton] at hB; subst hB; decide
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  rw [hlhs, integral_prod_finset_linForm_stdRealGaussianPi, huniq, sum_singleton,
    Finpartition.indiscrete_parts, prod_singleton, huniv,
    pairBlockWeight_pair (by decide) (pairCov_comm cBool false true)]
  simp [cBool, pairCov_apply]

end PairBlockWeight

/-! ### 2. Arbitrary-Order Real & Complex Isserlis–Wick Formula for `multivariateGaussian 0 S` -/

section MultivariateGaussian

open scoped MatrixOrder

private lemma map_stdRealGaussianPi_eq_multivariateGaussian_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (e : ι ≃ Fin (Fintype.card ι)) :
    (stdRealGaussianPi (Fintype.card ι)).map
        (fun g : Fin (Fintype.card ι) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 (g ∘ e))) =
      multivariateGaussian 0 S := by
  have hpi : (stdRealGaussianPi (Fintype.card ι)).map
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
    rw [stdRealGaussianPi_def]
    exact Measure.pi_map_piCongrLeft e.symm (μ := fun _ : ι ↦ gaussianReal 0 1)
  have hfn : (fun g : Fin (Fintype.card ι) → ℝ ↦ g ∘ e) =
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) := by
    ext g i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcomp :
      (fun g : Fin (Fintype.card ι) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 (g ∘ e))) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ∘ (toLp 2) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) := by
    ext g; simp [Function.comp_def, ← hfn]
  rw [hcomp, ← Measure.map_map (by fun_prop) (Measurable.comp (by fun_prop) (by fun_prop)),
    ← Measure.map_map (by fun_prop) (by fun_prop), hpi, map_pi_eq_stdGaussian,
    ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]

/-- Any finite product of coordinate evaluations `x ↦ ∏ u ∈ s, x (idx u)` is integrable under
`multivariateGaussian 0 S` (without any positive-semidefiniteness hypothesis on `S`). -/
theorem integrable_prod_eval_multivariateGaussian_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (s : Finset α) (idx : α → ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ u ∈ s, x (idx u))
      (multivariateGaussian 0 S) := by
  simpa using IsGaussian.integrable_prod_clm (multivariateGaussian 0 S) s
    (fun u ↦ EuclideanSpace.proj (idx u)) (fun _ ↦ 0)

private lemma sum_mul_toEuclideanCLM_toLp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (e : ι ≃ Fin (Fintype.card ι)) (v : ι → ℂ)
    (g : Fin (Fintype.card ι) → ℝ) :
    ∑ i : ι, v i * ((Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 (g ∘ e)) i : ℝ) : ℂ) =
      ∑ a : Fin (Fintype.card ι), (∑ i : ι, v i * (R i (e.symm a) : ℂ)) * (g a : ℂ) := by
  have hcoord (i : ι) : Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 (g ∘ e)) i =
      ∑ j : ι, R i j * g (e j) := Matrix.toEuclideanCLM_apply_apply R (toLp 2 (g ∘ e)) i
  simp_rw [hcoord, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Fintype.sum_equiv e (fun j ↦ ∑ i, v i * ((R i j : ℂ) * (g (e j) : ℂ)))
    (fun a ↦ ∑ i, v i * (R i (e.symm a) : ℂ) * (g a : ℂ))
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]

/-- Any finite product of complex linear combinations `x ↦ ∏ u ∈ s, ∑ i, w u i * (x i : ℂ)`
is integrable under `multivariateGaussian 0 S`. -/
theorem integrable_prod_linear_multivariateGaussian_zero {ι α : Type*}
    [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (s : Finset α) (w : α → ι → ℂ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ u ∈ s, ∑ i : ι, w u i * (x i : ℂ))
      (multivariateGaussian 0 S) := by
  let e := Fintype.equivFin ι; let R : Matrix ι ι ℝ := CFC.sqrt S
  have hT_cont : Continuous (fun g : Fin (Fintype.card ι) → ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 (g ∘ e))) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (by fun_prop))
  rw [← map_stdRealGaussianPi_eq_multivariateGaussian_zero S e,
    integrable_map_measure (by fun_prop) hT_cont.measurable.aemeasurable]
  refine (integrable_prod_finset_linForm_stdRealGaussianPi s
    (fun u a ↦ ∑ i : ι, w u i * (R i (e.symm a) : ℂ))).congr (ae_of_all _ fun g ↦ ?_)
  exact Finset.prod_congr rfl fun u _ ↦ (sum_mul_toEuclideanCLM_toLp_eq R e (w u) g).symm

/-- **Complex Linear Isserlis–Wick Formula for Centered Multivariate Gaussians**: for any
positive-semidefinite `S : Matrix ι ι ℝ`, finite finset `s : Finset α`, and complex weights
`w : α → ι → ℂ`, the expectation of `∏ u ∈ s, ∑ i, w u i * (x i : ℂ)` under
`multivariateGaussian 0 S` equals the sum over all pair partitions `P` of `s` of the product of
bilinear covariances `∑ i, ∑ j, w u i * (S i j : ℂ) * w v j`. -/
theorem integral_prod_linear_multivariateGaussian_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (s : Finset α) (w : α → ι → ℂ) :
    ∫ x : EuclideanSpace ℝ ι,
        (∏ u ∈ s, ∑ i : ι, w u i * (x i : ℂ)) ∂(multivariateGaussian 0 S) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight
          (fun u v ↦ ∑ i : ι, ∑ j : ι, w u i * (S i j : ℂ) * w v j) B := by
  let e := Fintype.equivFin ι; let R : Matrix ι ι ℝ := CFC.sqrt S
  let T : (Fin (Fintype.card ι) → ℝ) → EuclideanSpace ℝ ι :=
    fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 (g ∘ e))
  have hT_cont : Continuous T := (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (by fun_prop))
  let c : α → Fin (Fintype.card ι) → ℂ :=
    fun u a ↦ ∑ i : ι, w u i * (R i (e.symm a) : ℂ)
  have hrew :
      (fun g : Fin (Fintype.card ι) → ℝ ↦ ∏ u ∈ s, ∑ i : ι, w u i * (T g i : ℂ)) =
        fun g ↦ ∏ u ∈ s, ∑ a : Fin (Fintype.card ι), c u a * (g a : ℂ) := by
    ext g; exact Finset.prod_congr rfl fun u _ ↦ sum_mul_toEuclideanCLM_toLp_eq R e (w u) g
  rw [← map_stdRealGaussianPi_eq_multivariateGaussian_zero S e,
    integral_map hT_cont.measurable.aemeasurable (by fun_prop), hrew,
    integral_prod_finset_linForm_stdRealGaussianPi]
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  refine Finset.sum_congr rfl fun P _ ↦ prod_pairBlockWeight_congr fun u _ v _ _ ↦ ?_
  rw [pairCov_apply]; dsimp only [c]
  rw [Fintype.sum_equiv e.symm _ (fun k : ι ↦ (∑ i : ι, w u i * (R i k : ℂ)) *
    ∑ j : ι, w v j * (R j k : ℂ)) fun _ ↦ rfl]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : ∑ k : ι, (R i k : ℂ) * (R j k : ℂ) = (S i j : ℂ) := by
    exact_mod_cast (calc ∑ k : ι, R i k * R j k
      _ = ∑ k : ι, R i k * R k j := Finset.sum_congr rfl fun k _ ↦ by rw [hR_symm.apply k j]
      _ = S i j := by rw [← Matrix.mul_apply, hR_sq])
  calc ∑ k : ι, w u i * (R i k : ℂ) * (w v j * (R j k : ℂ))
      = w u i * w v j * ∑ k : ι, (R i k : ℂ) * (R j k : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = w u i * (S i j : ℂ) * w v j := by rw [hentry]; ring

/-- **Real Coordinate Isserlis–Wick Formula for Centered Multivariate Gaussians**: for any
positive-semidefinite `S : Matrix ι ι ℝ`, finite finset `s : Finset α`, and coordinate map
`idx : α → ι` (allowing repeated indices), the expectation of `∏ u ∈ s, x (idx u)` under
`multivariateGaussian 0 S` equals the sum over all pair partitions `P` of `s` of the product of
pair covariances `S (idx u) (idx v)`. -/
theorem integral_prod_eval_multivariateGaussian_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (s : Finset α) (idx : α → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u ∈ s, x (idx u)) ∂(multivariateGaussian 0 S) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S (idx u) (idx v)) B := by
  apply Complex.ofReal_injective
  have hlhs : (fun x : EuclideanSpace ℝ ι ↦ ((∏ u ∈ s, x (idx u) : ℝ) : ℂ)) =
      fun x ↦ ∏ u ∈ s, ∑ i : ι, (if i = idx u then (1 : ℂ) else 0) * (x i : ℂ) := by
    ext x; simp [Complex.ofReal_prod]
  rw [← integral_complex_ofReal, hlhs, integral_prod_linear_multivariateGaussian_zero hS s
    (fun u i ↦ if i = idx u then (1 : ℂ) else 0)]
  push_cast
  refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
  rw [ofReal_pairBlockWeight]; exact pairBlockWeight_congr fun _ _ _ _ _ ↦ by simp

/-- Odd-order coordinate products under `multivariateGaussian 0 S` have expectation zero. -/
theorem integral_prod_eval_multivariateGaussian_zero_of_odd {ι α : Type*}
    [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {s : Finset α} (hs : Odd #s) (idx : α → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u ∈ s, x (idx u)) ∂(multivariateGaussian 0 S) = 0 := by
  classical
  rw [integral_prod_eval_multivariateGaussian_zero hS s idx,
    filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hs), sum_empty]

end MultivariateGaussian

/-! ### 3. Centered Jointly Gaussian Random Families & Banach-Space Duals -/

section CenteredGaussianFamily

/-- For a centered jointly Gaussian family `X : ι → Ω → ℝ` with law `multivariateGaussian 0 S`,
any finite coordinate product `ω ↦ ∏ u ∈ s, X (idx u) ω` is integrable. -/
theorem integrable_prod_of_hasLaw_multivariateGaussian_zero {Ω ι α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (s : Finset α) (idx : α → ι) :
    Integrable (fun ω ↦ ∏ u ∈ s, X (idx u) ω) P := by
  simpa [Function.comp_def] using
    hX.integrable_comp (integrable_prod_eval_multivariateGaussian_zero S s idx)

/-- Covariance identification for a centered Gaussian family `X : ι → Ω → ℝ` with law
`multivariateGaussian 0 S` (`S.PosSemidef`): `∫ ω, X i ω * X j ω ∂P = S i j`. -/
theorem integral_mul_of_hasLaw_multivariateGaussian_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j : ι) :
    ∫ ω, X i ω * X j ω ∂P = S i j := by
  have hcomp : ∫ ω, X i ω * X j ω ∂P =
      ∫ x : EuclideanSpace ℝ ι, x i * x j ∂(multivariateGaussian 0 S) := by
    simpa [Function.comp_def] using
      hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ x i * x j) (by fun_prop)
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i j
  rw [covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  simpa [hcomp] using hcov

/-- **Isserlis–Wick Theorem for Centered Jointly Gaussian Random Families**: if `X : ι → Ω → ℝ`
has joint law `multivariateGaussian 0 S` (`S.PosSemidef`) under `P`, then for every finite index
set `s : Finset α` and index map `idx : α → ι` (allowing repeated indices),
`∫ ω, (∏ u ∈ s, X (idx u) ω) ∂P` equals the pair-partition sum of pair covariances
`∫ ω, X (idx u) ω * X (idx v) ω ∂P`. -/
theorem integral_prod_of_hasLaw_multivariateGaussian_zero {Ω ι α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (s : Finset α) (idx : α → ι) :
    ∫ ω, (∏ u ∈ s, X (idx u) ω) ∂P =
      ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition s ↦ Q.IsPairing),
        ∏ B ∈ Q.parts,
          pairBlockWeight (fun u v ↦ ∫ ω, X (idx u) ω * X (idx v) ω ∂P) B := by
  have hcomp : ∫ ω, (∏ u ∈ s, X (idx u) ω) ∂P =
      ∫ x : EuclideanSpace ℝ ι, (∏ u ∈ s, x (idx u)) ∂(multivariateGaussian 0 S) := by
    simpa [Function.comp_def] using
      hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ ∏ u ∈ s, x (idx u)) (by fun_prop)
  rw [hcomp, integral_prod_eval_multivariateGaussian_zero hS s idx]
  simp_rw [integral_mul_of_hasLaw_multivariateGaussian_zero hX hS]

/-- Odd-order products of a centered Gaussian family `X : ι → Ω → ℝ` have expectation zero. -/
theorem integral_prod_of_hasLaw_multivariateGaussian_zero_of_odd {Ω ι α : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {s : Finset α} (hs : Odd #s) (idx : α → ι) :
    ∫ ω, (∏ u ∈ s, X (idx u) ω) ∂P = 0 := by
  classical
  rw [integral_prod_of_hasLaw_multivariateGaussian_zero hX hS s idx,
    filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hs), sum_empty]

/-- **Centered Isserlis–Wick Theorem**: on any real normed space `E` equipped with a Gaussian
Borel measure `μ`, for any finite index set `s : Finset α` and continuous linear functionals
`L : α → StrongDual ℝ E`, the centered product `∏ u ∈ s, (L u x - μ[L u])` has expectation equal
to the sum over all pair partitions `P` of `s` of the product of covariances `cov[L u, L v; μ]`. -/
theorem IsGaussian.integral_prod_sub_dual {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq α]
    (μ : Measure E) [IsGaussian μ] (s : Finset α) (L : α → StrongDual ℝ E) :
    ∫ x, (∏ u ∈ s, (L u x - μ[L u])) ∂μ =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ cov[L u, L v; μ]) B := by
  let Y : s → E → ℝ := fun w x ↦ L w.val x - μ[L w.val]
  let T : E →L[ℝ] EuclideanSpace ℝ s :=
    (EuclideanSpace.equiv s ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun u : s ↦ L u)
  let m : EuclideanSpace ℝ s := toLp 2 (fun u : s ↦ μ[L u.val])
  let Φ : E → EuclideanSpace ℝ s := fun x ↦ T x - m
  have hΦ_gauss : IsGaussian (μ.map Φ) := by
    change IsGaussian (μ.map ((fun y : EuclideanSpace ℝ s ↦ y - m) ∘ T))
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]; infer_instance
  have hmean_map : ∫ y, y ∂(μ.map Φ) = 0 := by
    ext u
    rw [eval_integral_piLp (fun v ↦ IsGaussian.integrable_dual (μ.map Φ)
      (EuclideanSpace.proj v)), integral_map (by fun_prop) (by fun_prop),
      show (fun x : E ↦ (T x - m) u) = fun x ↦ L u.val x - μ[L u.val] by
        ext x; simp [T, m, EuclideanSpace.equiv],
      integral_sub (IsGaussian.integrable_dual μ (L u.val)) (integrable_const _)]
    simp
  let S : Matrix s s ℝ := TauCeti.covMatrix (μ.map Φ)
  have hS_psd : S.PosSemidef := TauCeti.posSemidef_covMatrix (μ.map Φ) IsGaussian.memLp_two_id
  have hmap_eq : μ.map Φ = multivariateGaussian 0 S := by
    apply IsGaussian.ext (by simp [hmean_map])
    ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (μ.map Φ) IsGaussian.memLp_two_id x y,
      covarianceBilin_multivariateGaussian hS_psd x y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, S]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hLaw : HasLaw (fun x ↦ toLp 2 (fun w : s ↦ Y w x)) (multivariateGaussian 0 S) μ :=
    ⟨by fun_prop, by
      rw [show (fun x ↦ toLp 2 (fun w : s ↦ Y w x)) = Φ by
        ext x u; simp [Y, Φ, T, m, EuclideanSpace.equiv], hmap_eq]⟩
  have hlhs : ∫ x, (∏ u ∈ s, (L u x - μ[L u])) ∂μ =
      ∫ x, (∏ w ∈ (Finset.univ : Finset s), Y (id w) x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦
      (Finset.prod_attach s (fun u ↦ L u x - μ[L u])).symm)
  rw [hlhs, integral_prod_of_hasLaw_multivariateGaussian_zero hLaw hS_psd Finset.univ id]
  refine sum_isPairing_pairBlockWeight_equiv (finsetUnivEquiv s)
    (fun _ _ ↦ by simp only [id_eq, mul_comm])
    (fun u v ↦ covariance_comm (L u) (L v)) fun u v _ ↦ ?_
  simp only [id_eq, finsetUnivEquiv, Equiv.coe_fn_mk]; rw [covariance]

end CenteredGaussianFamily

/-! ### 4. Hermitian Complex Gaussian Mode Families and Wick's Theorem -/

section HermitianGaussianModes

/-- A family of complex random variables `η : G → Ω → ℂ` on an additive commutative group `G`
is a **Hermitian unit-covariance Gaussian mode family** under `P` if `P` is a probability
measure, each `η k` is `P`-a.e. measurable, `starRingEnd ℂ (η k ω) = η (-k) ω`, the bilinear
covariance `∫ ω, η a ω * η b ω ∂P` is `1` when `a + b = 0` and `0` otherwise, and every finite
subfamily is jointly Gaussian as a complex linear image of `stdRealGaussianPi r`. -/
class IsHermitianGaussianModes {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω]
    (η : G → Ω → ℂ) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Each mode `η k` is `P`-almost everywhere measurable. -/
  aemeasurable : ∀ k : G, AEMeasurable (η k) P
  /-- Pointwise Hermitian conjugate symmetry: `overline(η_k(ω)) = η_{-k}(ω)`. -/
  conj_eq_neg : ∀ k : G, ∀ ω : Ω, starRingEnd ℂ (η k ω) = η (-k) ω
  /-- Bilinear covariance `𝔼[η_a η_b] = δ_{a + b, 0}`. -/
  cov_eq : ∀ (a b : G) [Decidable (a + b = 0)],
    ∫ ω, η a ω * η b ω ∂P = if a + b = 0 then 1 else 0
  /-- Finite-dimensional joint Gaussianity: every finite tuple of modes is `P`-a.e. a complex
  linear functional of a standard real Gaussian vector `g` with law `stdRealGaussianPi r`. -/
  exists_linForm_stdRealGaussianPi : ∀ {m : ℕ} (k : Fin m → G),
    ∃ (r : ℕ) (g : Ω → Fin r → ℝ) (c : Fin m → Fin r → ℂ),
      HasLaw g (stdRealGaussianPi r) P ∧
        ∀ j : Fin m, η (k j) =ᵐ[P] fun ω ↦ linForm c j (g ω)

attribute [instance] IsHermitianGaussianModes.isProbabilityMeasure

/-- Unfolding equivalence for `IsHermitianGaussianModes`. -/
theorem isHermitianGaussianModes_iff {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω]
    (η : G → Ω → ℂ) (P : Measure Ω) :
    IsHermitianGaussianModes η P ↔
      IsProbabilityMeasure P ∧ (∀ k : G, AEMeasurable (η k) P) ∧
      (∀ k : G, ∀ ω : Ω, starRingEnd ℂ (η k ω) = η (-k) ω) ∧
      (∀ (a b : G) [Decidable (a + b = 0)],
        ∫ ω, η a ω * η b ω ∂P = if a + b = 0 then 1 else 0) ∧
      (∀ {m : ℕ} (k : Fin m → G),
        ∃ (r : ℕ) (g : Ω → Fin r → ℝ) (c : Fin m → Fin r → ℂ),
          HasLaw g (stdRealGaussianPi r) P ∧
            ∀ j : Fin m, η (k j) =ᵐ[P] fun ω ↦ linForm c j (g ω)) :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.aemeasurable, h.conj_eq_neg, fun a b _ ↦ h.cov_eq a b,
      h.exists_linForm_stdRealGaussianPi⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, fun a b _ ↦ h4 a b, h5⟩⟩

/-- Pointwise Hermitian symmetry `starRingEnd ℂ (η k ω) = η (-k) ω`. -/
theorem IsHermitianGaussianModes.conj_apply {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace Ω] {η : G → Ω → ℂ} (P : Measure Ω) [IsHermitianGaussianModes η P]
    (k : G) (ω : Ω) :
    starRingEnd ℂ (η k ω) = η (-k) ω := IsHermitianGaussianModes.conj_eq_neg (P := P) k ω

section ModeAPI

variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω]
  {η : G → Ω → ℂ} {P : Measure Ω} [IsHermitianGaussianModes η P]

/-- Bilinear covariance `∫ ω, η a ω * η b ω ∂P = δ_{a + b, 0}`. -/
@[simp] theorem IsHermitianGaussianModes.integral_mul_eq (a b : G) [Decidable (a + b = 0)] :
    ∫ ω, η a ω * η b ω ∂P = if a + b = 0 then 1 else 0 := IsHermitianGaussianModes.cov_eq a b

/-- Every finite product of Hermitian Gaussian modes `ω ↦ ∏ u ∈ s, η (freq u) ω` is integrable. -/
theorem IsHermitianGaussianModes.integrable_prod {α : Type*} (s : Finset α) (freq : α → G) :
    Integrable (fun ω ↦ ∏ u ∈ s, η (freq u) ω) P := by
  classical
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  obtain ⟨r, g, c, hg, hc⟩ := IsHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (η := η) (fun j : Fin #s ↦ freq (e j).val)
  have hcomp : Integrable (fun ω ↦ ∏ j : Fin #s, linForm c j (g ω)) P := by
    simpa [Function.comp_def] using
      hg.integrable_comp (integrable_prod_linForm_stdRealGaussianPi c)
  refine hcomp.congr ?_
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  rw [← Finset.prod_attach s (fun u ↦ η (freq u) ω)]
  exact Fintype.prod_equiv e _ _ fun j ↦ (hω j).symm

/-- Every mode `η k` is integrable under `P`. -/
theorem IsHermitianGaussianModes.integrable (k : G) : Integrable (η k) P := by
  simpa using IsHermitianGaussianModes.integrable_prod (η := η) (P := P) ({()} : Finset Unit)
    (fun _ ↦ k)

/-- Every mode `η k` is centered: `∫ ω, η k ω ∂P = 0`. -/
@[simp] theorem IsHermitianGaussianModes.integral_eq_zero (k : G) : ∫ ω, η k ω ∂P = 0 := by
  obtain ⟨r, g, c, hg, hc⟩ := IsHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (η := η) (fun _ : Fin 1 ↦ k)
  have hcont : Continuous (fun x : Fin r → ℝ ↦ linForm c 0 x) := by
    simp only [linForm_def]; fun_prop
  have hcomp : ∫ ω, linForm c 0 (g ω) ∂P =
      ∫ x : Fin r → ℝ, linForm c 0 x ∂(stdRealGaussianPi r) :=
    hg.integral_comp (f := fun x : Fin r → ℝ ↦ linForm c 0 x) hcont.aestronglyMeasurable
  rw [integral_congr_ae (hc 0), hcomp]
  simpa using integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0) c

/-- Sesquilinear covariance: `∫ ω, η a ω * starRingEnd ℂ (η b ω) ∂P = δ_{a, b}`. -/
@[simp] theorem IsHermitianGaussianModes.integral_mul_conj_eq [DecidableEq G] (a b : G) :
    ∫ ω, η a ω * starRingEnd ℂ (η b ω) ∂P = if a = b then 1 else 0 := by
  simp [IsHermitianGaussianModes.conj_apply P, add_neg_eq_zero]

/-- Bilinear covariance with negated second frequency: `∫ ω, η a ω * η (-b) ω ∂P = δ_{a, b}`. -/
theorem IsHermitianGaussianModes.integral_mul_neg_eq [DecidableEq G] (a b : G) :
    ∫ ω, η a ω * η (-b) ω ∂P = if a = b then 1 else 0 := by simp [add_neg_eq_zero]

/-- Unit second moment of each mode: `∫ ω, ‖η k ω‖ ^ 2 ∂P = 1`. -/
@[simp] theorem IsHermitianGaussianModes.integral_norm_sq_eq_one (k : G) :
    ∫ ω, ‖η k ω‖ ^ 2 ∂P = 1 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, show (fun ω ↦ ((‖η k ω‖ ^ 2 : ℝ) : ℂ)) =
      fun ω ↦ η k ω * starRingEnd ℂ (η k ω) by
    ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm],
    IsHermitianGaussianModes.integral_mul_conj_eq k k]
  simp

/-- **Wick's Theorem for Hermitian Complex Gaussian Modes (Pair-Weight Form)**: for any finite
index set `s : Finset α` and frequency assignment `freq : α → G`, `∫ ω, (∏ u ∈ s, η (freq u) ω) ∂P`
equals the pair-partition sum of zero-sum Kronecker weights `if freq u + freq v = 0 then 1 else 0`.
-/
theorem IsHermitianGaussianModes.integral_prod_eq_sum_isPairing {α : Type*}
    [DecidableEq α] [DecidableEq G] (s : Finset α) (freq : α → G) :
    ∫ ω, (∏ u ∈ s, η (freq u) ω) ∂P =
      ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition s ↦ Q.IsPairing),
        ∏ B ∈ Q.parts,
          pairBlockWeight (fun u v ↦ if freq u + freq v = 0 then (1 : ℂ) else 0) B := by
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  obtain ⟨r, g, c, hg, hc⟩ := IsHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (η := η) (fun j : Fin #s ↦ freq (e j).val)
  have hae : (fun ω ↦ ∏ u ∈ s, η (freq u) ω) =ᵐ[P]
      fun ω ↦ ∏ j ∈ (Finset.univ : Finset (Fin #s)),
        ∑ a : Fin r, c j a * (g ω a : ℂ) := by
    filter_upwards [ae_all_iff.mpr hc] with ω hω
    rw [← Finset.prod_attach s (fun u ↦ η (freq u) ω)]
    exact Fintype.prod_equiv e.symm _ _ fun u ↦ by simpa [linForm_apply] using hω (e.symm u)
  have hcont_prod : Continuous (fun x : Fin r → ℝ ↦
      ∏ j ∈ (Finset.univ : Finset (Fin #s)), ∑ a : Fin r, c j a * (x a : ℂ)) := by fun_prop
  have hcomp_prod :
      ∫ ω, (∏ j ∈ (Finset.univ : Finset (Fin #s)), ∑ a, c j a * (g ω a : ℂ)) ∂P =
        ∫ x, (∏ j ∈ (Finset.univ : Finset (Fin #s)),
          ∑ a, c j a * (x a : ℂ)) ∂(stdRealGaussianPi r) :=
    hg.integral_comp hcont_prod.aestronglyMeasurable
  rw [integral_congr_ae hae, hcomp_prod, integral_prod_finset_linForm_stdRealGaussianPi]
  have hcov (i j : Fin #s) :
      pairCov c i j = if freq (e i).val + freq (e j).val = 0 then (1 : ℂ) else 0 := by
    have hcont2 : Continuous (fun x : Fin r → ℝ ↦ linForm c i x * linForm c j x) := by
      simp only [linForm_def]; fun_prop
    have hae2 : (fun ω ↦ η (freq (e i).val) ω * η (freq (e j).val) ω) =ᵐ[P]
        fun ω ↦ linForm c i (g ω) * linForm c j (g ω) := by
      filter_upwards [hc i, hc j] with ω hi hj; rw [hi, hj]
    have hcomp2 : ∫ ω, linForm c i (g ω) * linForm c j (g ω) ∂P =
        ∫ x, linForm c i x * linForm c j x ∂(stdRealGaussianPi r) :=
      hg.integral_comp (f := fun x ↦ linForm c i x * linForm c j x) hcont2.aestronglyMeasurable
    have hpai := integral_congr_ae hae2
    rw [IsHermitianGaussianModes.integral_mul_eq (η := η) (P := P), hcomp2,
      integral_mul_linForm_stdRealGaussianPi] at hpai
    exact hpai.symm
  exact sum_isPairing_pairBlockWeight_equiv ((finsetUnivEquiv (Fin #s)).trans e) (pairCov_comm c)
    (fun u v ↦ by rw [add_comm (freq u) (freq v)]) fun u v _ ↦ hcov u.val v.val

/-- **Wick's Theorem for Hermitian Complex Gaussian Modes (Compatible-Pairing Count Form)**:
the expectation `∫ ω, (∏ u ∈ s, η (freq u) ω) ∂P` equals the natural-number count of
frequency-canceling pair partitions `Q` of `s` (those pairings in which every pair `{u, v} ∈ Q`
satisfies `freq u + freq v = 0`). -/
theorem IsHermitianGaussianModes.integral_prod_eq_card_compatible_isPairing {α : Type*}
    [DecidableEq α] [DecidableEq G] (s : Finset α) (freq : α → G) :
    ∫ ω, (∏ u ∈ s, η (freq u) ω) ∂P =
      ((Finset.univ.filter fun Q : Finpartition s ↦ Q.IsPairing ∧
        ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → freq u + freq v = 0).card : ℂ) := by
  rw [IsHermitianGaussianModes.integral_prod_eq_sum_isPairing s freq]
  let K : α → α → ℂ := fun u v ↦ if freq u + freq v = 0 then 1 else 0
  have hKsym (u v : α) : K u v = K v u := by simp only [K, add_comm (freq u) (freq v)]
  have hterm (Q : Finpartition s) (hQ : Q.IsPairing) :
      ∏ B ∈ Q.parts, pairBlockWeight K B = if ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B,
        u ≠ v → freq u + freq v = 0 then 1 else 0 := by
    split_ifs with hcomp
    · refine Finset.prod_eq_one fun B hB ↦ ?_
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
      rw [pairBlockWeight_pair huv (hKsym u v)]
      simp [K, hcomp {u, v} hB u (by simp) v (by simp) huv]
    · push Not at hcomp; obtain ⟨B, hB, u, hu, v, hv, huv, hsum⟩ := hcomp
      refine Finset.prod_eq_zero hB ?_
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
      rw [pairBlockWeight_pair hxy (hKsym x y)]
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · simp [K, hsum]
      · rw [add_comm] at hsum; simp [K, hsum]
      · exact (huv rfl).elim
  rw [Finset.sum_congr rfl fun Q hQ ↦ hterm Q (mem_filter.mp hQ).2,
    ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Odd-order products of Hermitian Gaussian modes vanish in expectation. -/
theorem IsHermitianGaussianModes.integral_prod_of_odd {α : Type*}
    {s : Finset α} (hs : Odd #s) (freq : α → G) :
    ∫ ω, (∏ u ∈ s, η (freq u) ω) ∂P = 0 := by
  classical
  rw [IsHermitianGaussianModes.integral_prod_eq_sum_isPairing s freq,
    filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hs), sum_empty]

end ModeAPI

/-! ### 5. Canonical Infinite-Product Realization & Non-Vacuity / Sharpness Witnesses -/

section RealizationAndWitnesses

/-- Canonical probability space `G → (Fin 2 → ℝ)` carrying independent standard `ℝ²` Gaussian
pairs at every mode of `G`. -/
noncomputable def hermitianGaussianSpaceMeasure (G : Type*) : Measure (G → Fin 2 → ℝ) :=
  Measure.infinitePi (fun _ : G ↦ stdRealGaussianPi 2)

theorem hermitianGaussianSpaceMeasure_def (G : Type*) :
    hermitianGaussianSpaceMeasure G = Measure.infinitePi (fun _ : G ↦ stdRealGaussianPi 2) := rfl

instance instIsProbabilityMeasureHermitianGaussianSpaceMeasure (G : Type*) :
    IsProbabilityMeasure (hermitianGaussianSpaceMeasure G) := by
  rw [hermitianGaussianSpaceMeasure_def]; infer_instance

private lemma hasLaw_flat_stdRealGaussianPi_of_finset {G : Type*}
    (S : Finset G) (eS : Fin #S ≃ S) :
    HasLaw (fun (ω : G → Fin 2 → ℝ) (p : Fin (#S * 2)) ↦
      ω (eS (finProdFinEquiv.symm p).1).val (finProdFinEquiv.symm p).2)
      (stdRealGaussianPi (#S * 2)) (hermitianGaussianSpaceMeasure G) := by
  have hg_meas : Measurable (fun (ω : G → Fin 2 → ℝ) (p : Fin (#S * 2)) ↦
      ω (eS (finProdFinEquiv.symm p).1).val (finProdFinEquiv.symm p).2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply (finProdFinEquiv.symm p).2).comp
      (measurable_pi_apply (eS (finProdFinEquiv.symm p).1).val)
  refine ⟨hg_meas.aemeasurable, ?_⟩
  let projFin : (S → Fin 2 → ℝ) → (Fin #S → Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin #S ↦ Fin 2 → ℝ) eS.symm
  let flat : (Fin #S → Fin 2 → ℝ) → (Fin (#S * 2) → ℝ) :=
    fun h p ↦ h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hproj_meas : Measurable projFin := MeasurableEquiv.measurable _
  have hflat_meas : Measurable flat := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply (finProdFinEquiv.symm p).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm p).1)
  rw [show (fun (ω : G → Fin 2 → ℝ) (p : Fin (#S * 2)) ↦
        ω (eS (finProdFinEquiv.symm p).1).val (finProdFinEquiv.symm p).2) =
      (flat ∘ projFin) ∘ S.restrict by
      ext ω p; simp [flat, projFin, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        Finset.restrict],
    hermitianGaussianSpaceMeasure_def,
    ← Measure.map_map (hflat_meas.comp hproj_meas) (measurable_restrict S),
    Measure.infinitePi_map_restrict, ← Measure.map_map hflat_meas hproj_meas,
    Measure.pi_map_piCongrLeft eS.symm (μ := fun _ : Fin #S ↦ stdRealGaussianPi 2),
    stdRealGaussianPi_def]
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hflat_meas (MeasurableSet.univ_pi ht)]
  have hpre : flat ⁻¹' Set.univ.pi t = Set.univ.pi (fun i : Fin #S ↦
      Set.univ.pi (fun b : Fin 2 ↦ t (finProdFinEquiv (i, b)))) := by
    ext h; simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
    refine ⟨fun hh i b ↦ by simpa using hh (finProdFinEquiv (i, b)), fun hh p ↦ ?_⟩
    have hp := hh (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hp
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type (fun p : Fin #S × Fin 2 ↦
    gaussianReal 0 1 (t (finProdFinEquiv p)))]
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ ↦ rfl

private noncomputable def hermitianRep {G : Type*} [Neg G] (lo : LinearOrder G) (k : G) : G :=
  if @LT.lt G lo.toLT (-k) k then -k else k

private lemma hermitianRep_neg {G : Type*} [AddCommGroup G] (lo : LinearOrder G) (k : G) :
    hermitianRep lo (-k) = hermitianRep lo k := by
  dsimp only [hermitianRep]; rw [neg_neg]
  by_cases hk : k = -k
  · rw [← hk]
  · rcases @lt_trichotomy G lo (-k) k with h1 | hEq | h2
    · simp [h1, @lt_asymm G lo.toPreorder (-k) k h1]
    · exact (hk hEq.symm).elim
    · simp [h2, @lt_asymm G lo.toPreorder k (-k) h2]

private lemma hermitianRep_eq_iff {G : Type*} [AddCommGroup G] (lo : LinearOrder G) (a b : G) :
    hermitianRep lo a = hermitianRep lo b ↔ a = b ∨ a = -b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ h2 ▸ hermitianRep_neg lo b)⟩
  dsimp only [hermitianRep] at h; split_ifs at h
  · exact Or.inl (neg_inj.mp h)
  · exact Or.inr (neg_eq_iff_eq_neg.mp h)
  · exact Or.inr h
  · exact Or.inl h

private noncomputable def hermitianCoeff {G : Type*} [AddCommGroup G] (lo : LinearOrder G)
    (k : G) : Fin 2 → ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  if k + k = 0 then ![1, 0]
  else if @LT.lt G lo.toLT (-k) k then ![s2, -Complex.I * s2] else ![s2, Complex.I * s2]

private lemma conj_hermitianCoeff {G : Type*} [AddCommGroup G] (lo : LinearOrder G)
    (k : G) (b : Fin 2) :
    starRingEnd ℂ (hermitianCoeff lo k b) = hermitianCoeff lo (-k) b := by
  dsimp only [hermitianCoeff]
  have hneg : (-k + -k = 0) ↔ (k + k = 0) := by rw [← neg_add, neg_eq_zero]
  simp only [hneg, neg_neg]
  by_cases hk2 : k + k = 0
  · simp only [hk2, ↓reduceIte]; fin_cases b <;> simp
  · simp only [hk2, ↓reduceIte]
    have hk_ne : k ≠ -k := fun h ↦ hk2 (by nth_rw 2 [h]; exact add_neg_cancel k)
    rcases @lt_trichotomy G lo (-k) k with h1 | hEq | h2
    · simp only [h1, @lt_asymm G lo.toPreorder (-k) k h1, ↓reduceIte]; fin_cases b <;> simp
    · exact (hk_ne hEq.symm).elim
    · simp only [h2, @lt_asymm G lo.toPreorder k (-k) h2, ↓reduceIte]; fin_cases b <;> simp

private lemma hermitianCoeff_cov {G : Type*} [AddCommGroup G] (lo : LinearOrder G)
    (a b : G) (hrep : hermitianRep lo a = hermitianRep lo b) :
    hermitianCoeff lo a 0 * hermitianCoeff lo b 0 +
      hermitianCoeff lo a 1 * hermitianCoeff lo b 1 = if a + b = 0 then 1 else 0 := by
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases (hermitianRep_eq_iff lo a b).mp hrep with rfl | rfl
  · by_cases ha2 : a + a = 0
    · simp [hermitianCoeff, ha2]
    · simp only [hermitianCoeff, ha2, ↓reduceIte]
      by_cases hlt : @LT.lt G lo.toLT (-a) a <;>
      · simp only [hlt, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        calc _ = (1 + Complex.I ^ 2) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
          _ = 0 := by rw [Complex.I_sq]; norm_num
  · simp only [neg_add_cancel b, ↓reduceIte, ← conj_hermitianCoeff lo b 0,
      ← conj_hermitianCoeff lo b 1]
    by_cases hb2 : b + b = 0
    · simp [hermitianCoeff, hb2]
    · simp only [hermitianCoeff, hb2, ↓reduceIte]
      have hs2c : starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
        simp
      by_cases hlt : @LT.lt G lo.toLT (-b) b <;>
      · simp only [hlt, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_neg, map_mul, Complex.conj_I, hs2c]
        calc _ = (1 - Complex.I ^ 2) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
          _ = 1 := by rw [Complex.I_sq, hs2]; norm_num

private noncomputable def canonicalHermitianMode {G : Type*} [AddCommGroup G]
    (lo : LinearOrder G) (k : G) (ω : G → Fin 2 → ℝ) : ℂ :=
  hermitianCoeff lo k 0 * (ω (hermitianRep lo k) 0 : ℂ) +
    hermitianCoeff lo k 1 * (ω (hermitianRep lo k) 1 : ℂ)

private lemma canonicalHermitianMode_hasLaw {G : Type*} [AddCommGroup G] (lo : LinearOrder G)
    {m : ℕ} (k : Fin m → G) :
    ∃ (r : ℕ) (g : (G → Fin 2 → ℝ) → Fin r → ℝ) (c : Fin m → Fin r → ℂ),
      HasLaw g (stdRealGaussianPi r) (hermitianGaussianSpaceMeasure G) ∧
      ∀ (j : Fin m) (ω : G → Fin 2 → ℝ), canonicalHermitianMode lo (k j) ω = linForm c j (g ω) := by
  classical
  let S : Finset G := Finset.univ.image fun j : Fin m ↦ hermitianRep lo (k j)
  let eS : Fin #S ≃ S := (Finset.equivFin S).symm
  let c : Fin m → Fin (#S * 2) → ℂ := fun j p ↦
    if (eS (finProdFinEquiv.symm p).1).val = hermitianRep lo (k j) then
      hermitianCoeff lo (k j) (finProdFinEquiv.symm p).2 else 0
  refine ⟨#S * 2, _, c, hasLaw_flat_stdRealGaussianPi_of_finset S eS, fun j ω ↦ ?_⟩
  rw [linForm_apply]; dsimp only [c, canonicalHermitianMode]
  let i₀ : Fin #S := eS.symm ⟨hermitianRep lo (k j), mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩
  have hi₀ : (eS i₀).val = hermitianRep lo (k j) := by simp [i₀]
  rw [← Fintype.sum_equiv finProdFinEquiv (fun ab : Fin #S × Fin 2 ↦
      (if (eS ab.1).val = hermitianRep lo (k j) then hermitianCoeff lo (k j) ab.2 else 0) *
        (ω (eS ab.1).val ab.2 : ℂ))
    _ (fun ab ↦ by simp), Fintype.sum_prod_type, Finset.sum_eq_single i₀, Fin.sum_univ_two]
  · simp [hi₀]
  · intro i _ hne; simp [show (eS i).val ≠ hermitianRep lo (k j) from fun hEq ↦
      hne (eS.injective (Subtype.ext (hEq.trans hi₀.symm)))]
  · exact fun h ↦ (h (mem_univ i₀)).elim

private lemma integral_mul_canonicalHermitianMode {G : Type*} [AddCommGroup G]
    (lo : LinearOrder G) (a b : G) :
    ∫ ω : G → Fin 2 → ℝ,
      canonicalHermitianMode lo a ω * canonicalHermitianMode lo b ω
      ∂hermitianGaussianSpaceMeasure G = if a + b = 0 then 1 else 0 := by
  by_cases hrep : hermitianRep lo a = hermitianRep lo b
  · have hmp :=
      measurePreserving_eval_infinitePi (fun _ : G ↦ stdRealGaussianPi 2) (hermitianRep lo a)
    let c2 : Fin 2 → Fin 2 → ℂ := ![hermitianCoeff lo a, hermitianCoeff lo b]
    have hF : Continuous (fun x : Fin 2 → ℝ ↦ linForm c2 0 x * linForm c2 1 x) := by
      simp only [linForm_def]; fun_prop
    have hrew : (fun ω : G → Fin 2 → ℝ ↦
        canonicalHermitianMode lo a ω * canonicalHermitianMode lo b ω) =
        (fun x : Fin 2 → ℝ ↦ linForm c2 0 x * linForm c2 1 x) ∘
          Function.eval (hermitianRep lo a) := by
      ext ω; simp [canonicalHermitianMode, c2, linForm_apply, Fin.sum_univ_two, hrep]
    rw [hermitianGaussianSpaceMeasure_def, hrew,
      hmp.hasLaw.integral_comp hF.aestronglyMeasurable, integral_mul_linForm_stdRealGaussianPi,
      pairCov_apply, Fin.sum_univ_two]
    simp only [c2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    convert hermitianCoeff_cov lo a b hrep
  · have hab_ne : a + b ≠ 0 := fun h0 ↦
      hrep ((hermitianRep_eq_iff lo a b).mpr (Or.inr (eq_neg_of_add_eq_zero_left h0)))
    simp only [hab_ne, ↓reduceIte, hermitianGaussianSpaceMeasure_def]
    have hmap2 := Measure.infinitePi_map_eval_prod (P := fun _ : G ↦ stdRealGaussianPi 2) hrep
    let fa : (Fin 2 → ℝ) → ℂ := linForm (fun _ : Fin 1 ↦ hermitianCoeff lo a) 0
    let fb : (Fin 2 → ℝ) → ℂ := linForm (fun _ : Fin 1 ↦ hermitianCoeff lo b) 0
    have hcont : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ fa p.1 * fb p.2) := by
      simp only [fa, fb, linForm_def]; fun_prop
    have hev_meas : Measurable (fun ω : G → Fin 2 → ℝ ↦
        (ω (hermitianRep lo a), ω (hermitianRep lo b))) :=
      (measurable_pi_apply (hermitianRep lo a)).prodMk (measurable_pi_apply (hermitianRep lo b))
    have hcomp : ∫ ω : G → Fin 2 → ℝ,
          canonicalHermitianMode lo a ω * canonicalHermitianMode lo b ω
          ∂Measure.infinitePi (fun _ : G ↦ stdRealGaussianPi 2) =
        ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), fa p.1 * fb p.2
          ∂((stdRealGaussianPi 2).prod (stdRealGaussianPi 2)) := by
      rw [← hmap2, integral_map hev_meas.aemeasurable hcont.aestronglyMeasurable]
      congr 1; ext ω; simp [canonicalHermitianMode, fa, fb, linForm_apply, Fin.sum_univ_two]
    have hfa0 : ∫ x : Fin 2 → ℝ, fa x ∂(stdRealGaussianPi 2) = 0 := by
      simpa [fa] using integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0)
        (fun _ : Fin 1 ↦ hermitianCoeff lo a)
    rw [hcomp, integral_prod_mul, hfa0, zero_mul]

/-- **Unconditional Existence of Hermitian Complex Gaussian Mode Families**: on **every** additive
commutative group `G`, there exists a measurable family `η : G → (G → Fin 2 → ℝ) → ℂ` on
`(G → Fin 2 → ℝ, hermitianGaussianSpaceMeasure G)` satisfying `IsHermitianGaussianModes`. -/
theorem exists_isHermitianGaussianModes (G : Type*) [AddCommGroup G] :
    ∃ η : G → (G → Fin 2 → ℝ) → ℂ,
      (∀ k, Measurable (η k)) ∧ IsHermitianGaussianModes η (hermitianGaussianSpaceMeasure G) := by
  classical
  let lo : LinearOrder G := linearOrderOfSTO WellOrderingRel
  let η : G → (G → Fin 2 → ℝ) → ℂ := canonicalHermitianMode lo
  have hmeas (k : G) : Measurable (η k) := by
    change Measurable fun ω : G → Fin 2 → ℝ ↦
      hermitianCoeff lo k 0 * (ω (hermitianRep lo k) 0 : ℂ) +
        hermitianCoeff lo k 1 * (ω (hermitianRep lo k) 1 : ℂ)
    have hm0 : Measurable fun ω : G → Fin 2 → ℝ ↦ ω (hermitianRep lo k) 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply (hermitianRep lo k))
    have hm1 : Measurable fun ω : G → Fin 2 → ℝ ↦ ω (hermitianRep lo k) 1 :=
      (measurable_pi_apply 1).comp (measurable_pi_apply (hermitianRep lo k))
    fun_prop
  have hconj (k : G) (ω : G → Fin 2 → ℝ) : starRingEnd ℂ (η k ω) = η (-k) ω := by
    dsimp only [η, canonicalHermitianMode]
    rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      conj_hermitianCoeff lo k 0, conj_hermitianCoeff lo k 1, hermitianRep_neg]
  refine ⟨η, hmeas, ⟨inferInstance, fun k ↦ (hmeas k).aemeasurable, hconj,
    fun a b _ ↦ by convert integral_mul_canonicalHermitianMode lo a b, fun k ↦
      let ⟨r, g, c, hg, hpt⟩ := canonicalHermitianMode_hasLaw lo k
      ⟨r, g, c, hg, fun j ↦ ae_of_all _ (hpt j)⟩⟩⟩

/-- Positive non-vacuity witness on `ℤ`: a Hermitian Gaussian mode family exists on `ℤ`. -/
theorem exists_isHermitianGaussianModes_int :
    ∃ η : ℤ → (ℤ → Fin 2 → ℝ) → ℂ,
      IsHermitianGaussianModes η (hermitianGaussianSpaceMeasure ℤ) :=
  let ⟨η, _, hη⟩ := exists_isHermitianGaussianModes ℤ; ⟨η, hη⟩

/-- Negative witness on `ℤ`: the deterministic unit family `η k ω = 1` satisfies Hermitian
conjugate symmetry and unit diagonal second moment, yet fails `IsHermitianGaussianModes`. -/
theorem not_isHermitianGaussianModes_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    ¬ IsHermitianGaussianModes (fun (_ : ℤ) (_ : Ω) ↦ (1 : ℂ)) P := fun h ↦ by
  have := h.isProbabilityMeasure
  have h1 := IsHermitianGaussianModes.integral_eq_zero
    (η := fun (_ : ℤ) (_ : Ω) ↦ (1 : ℂ)) (P := P) (0 : ℤ)
  simp at h1

/-- Hypothesis-sharpness witness for Isserlis' theorem: under
`TauCeti.Probability.rademacherMeasure` (centered, unit variance), the fourth moment is `1`,
strictly violating the Gaussian pair-partition value `3 * (𝔼[x²])² = 3`. -/
theorem integral_pow_four_rademacher_ne_isserlis_pairing :
    (∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.rademacherMeasure) ≠
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight
          (fun (_ _ : Fin 4) ↦ ∫ x : ℝ, x * x ∂TauCeti.Probability.rademacherMeasure) B := by
  rw [show (∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.rademacherMeasure) = 1 by
      rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num,
    show (∫ x : ℝ, x * x ∂TauCeti.Probability.rademacherMeasure) = 1 by
      rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num]
  have hterm : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ P.IsPairing),
      ∏ B ∈ P.parts, pairBlockWeight (fun (_ _ : Fin 4) ↦ (1 : ℝ)) B = 1 := fun P hP ↦
    Finset.prod_eq_one fun B hB ↦ by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp
        (Finpartition.isPairing_iff.mp (mem_filter.mp hP).2 B hB)
      exact pairBlockWeight_pair huv rfl
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one,
    Finpartition.card_filter_isPairing_fin_four]
  norm_num

end RealizationAndWitnesses

end HermitianGaussianModes

end ProbabilityTheory
