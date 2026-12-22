module

public import PaperLib.NumberTheory.Multiquadratic.IntegralBasis.Defs

import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
import PaperLib.NumberTheory.Multiquadratic.IntegralBasis.ExplicitBasis
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.NumberTheory.NumberField.IntegralSqrt

/-!
# Universal Index Formula, Biquadratic Dichotomy, and Shared-Ramification Witness

Building on the explicit $\mathbb{Z}$-basis and discriminant formula in
`PaperLib.NumberTheory.Multiquadratic.IntegralBasis.ExplicitBasis`, this module proves the
universal index formula $[\mathcal{O}_K : S(K)] = 2^{n 2^{n-1} + 1 - 2^n}$ for every multiquadratic
number field $K / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$), deduces that $S(K) \neq \mathcal{O}_K$
for all $n \ge 2$ and $[\mathcal{O}_K : S(K)] = 2$ for every biquadratic field, proves the
biquadratic dichotomy $[\mathcal{O}_K : R_{\mathrm{sub}}(K)] \in \{1, 2\}$ with
$R_{\mathrm{sub}}(K) = \mathcal{O}_K$ whenever two quadratic subfields have coprime discriminants,
and constructs the shared-ramification witness $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$ with
$[\mathcal{O}_K : R_{\mathrm{sub}}(K)] = 2$ and explicit integer
$\frac{\sqrt{2} + \sqrt{6}}{2} \in \mathcal{O}_K \setminus \mathbb{Z}[\sqrt{2}, \sqrt{3}]$.

## Main declarations

- `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSum`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSum_of_two_le`,
  `TauCeti.Multiquadratic.one_lt_cardQuot_subfieldIntegerSum_of_two_le`,
  `TauCeti.Multiquadratic.subfieldIntegerSum_ne_top_of_two_le`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSum_of_finrank_eq_two`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSum_of_finrank_eq_four`: universal index formula
  $[\mathcal{O}_K : S(K)] = 2^{n 2^{n-1} + 1 - 2^n}$ and low-degree specializations.
- `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSubring_dvd_two_of_finrank_eq_four`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSubring_mem_of_finrank_eq_four`,
  `TauCeti.Multiquadratic.subfieldIntegerSubring_eq_top_of_finrank_eq_four_of_isCoprime`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSubring_eq_one_of_finrank_eq_four_of_isCoprime`:
  biquadratic index divisibility and coprime-discriminant generation
  $R_{\mathrm{sub}}(K) = \mathcal{O}_K$.
- `TauCeti.Multiquadratic.BiquadraticSqrtTwoThree`,
  `TauCeti.Multiquadratic.exponent_aut_biquadraticSqrtTwoThree_dvd_two`,
  `TauCeti.Multiquadratic.subfieldIntegerSubring_toSubmodule_biquadraticSqrtTwoThree`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSubring_biquadraticSqrtTwoThree`,
  `TauCeti.Multiquadratic.subfieldIntegerSubring_biquadraticSqrtTwoThree_ne_top`,
  `TauCeti.Multiquadratic.halfSqrtTwoAddSqrtSix`,
  `TauCeti.Multiquadratic.halfSqrtTwoAddSqrtSix_def`,
  `TauCeti.Multiquadratic.coe_halfSqrtTwoAddSqrtSix`,
  `TauCeti.Multiquadratic.halfSqrtTwoAddSqrtSix_notMem_subfieldIntegerSubring`: shared-ramification
  witness $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ and explicit non-membership of
  $\frac{\sqrt{2} + \sqrt{6}}{2}$.
-/

public section

open IntermediateField Module NumberField Polynomial
open scoped Kronecker Matrix NumberField

namespace TauCeti.Multiquadratic

/-! ### 1. Universal index formula and biquadratic dichotomy
( (c)) -/

section TraceOrthogonalityHelpers

private lemma discr_not_one_of_finrank_eq_two {E : Type*} [Field E] [NumberField E]
    (hE : finrank ℚ E = 2) : NumberField.discr E ≠ 1 := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hE
  have hnsq := NumberField.not_isSquare_radicand hmin
  intro h1; rw [discr_eq_fundamentalDiscriminant hmin hgen hsf, fundamentalDiscriminant_def] at h1
  split_ifs at h1 with hm
  · subst h1; exact hnsq ⟨1, by norm_num⟩
  · omega

private lemma finrank_adjoin_eq_two_of_sq_rat {L : Type*} [Field L] [Algebra ℚ L] {γ : L} {r : ℚ}
    (hsq : γ ^ 2 = algebraMap ℚ L r) (hnotQ : γ ∉ (algebraMap ℚ L).range) :
    finrank ℚ (adjoin ℚ {γ}) = 2 :=
  TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsq fun ⟨q, hq⟩ ↦ hnotQ <|
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, hq, map_mul, ← sq])).elim
      (fun h ↦ ⟨q, h.symm⟩) (fun h ↦ ⟨-q, by rw [map_neg, ← h]⟩)

private lemma eq_of_quadratic_mem_of_sq_rat {L : Type*} [Field L] [NumberField L]
    {F₁ F₂ : IntermediateField ℚ L} (hF₁ : finrank ℚ F₁ = 2) (hF₂ : finrank ℚ F₂ = 2)
    {γ : L} {r : ℚ} (hsq : γ ^ 2 = algebraMap ℚ L r) (hnotQ : γ ∉ (algebraMap ℚ L).range)
    (h₁ : γ ∈ F₁) (h₂ : γ ∈ F₂) : F₁ = F₂ := by
  have hdeg := finrank_adjoin_eq_two_of_sq_rat hsq hnotQ
  exact (eq_of_le_of_finrank_le (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h₁))
    (by rw [hF₁, hdeg])).symm.trans
    (eq_of_le_of_finrank_le (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h₂))
      (by rw [hF₂, hdeg]))

private lemma sqrt_discr_notMem_rat {L : Type*} [Field L] [NumberField L]
    {F : IntermediateField ℚ L} (hF : finrank ℚ F = 2)
    {α : F} (hα : α ^ 2 = (NumberField.discr F : F)) :
    (α : L) ∉ (algebraMap ℚ L).range := fun ⟨r, hr⟩ ↦
  (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩).not_isSquare_rat
    (discr_not_one_of_finrank_eq_two hF)
    ⟨r, FaithfulSMul.algebraMap_injective ℚ L
      (by rw [map_mul, hr, ← sq]; simpa using congrArg F.val hα.symm)⟩

private lemma ne_of_mem_of_mul_sqrt_discr {L : Type*} [Field L] [NumberField L]
    {F₁ F₂ : IntermediateField ℚ L} (hF₁ : finrank ℚ F₁ = 2) (hF₂ : finrank ℚ F₂ = 2)
    {α₁ : F₁} {α₂ : F₂} (hα₁ : α₁ ^ 2 = (NumberField.discr F₁ : F₁))
    (hα₂ : α₂ ^ 2 = (NumberField.discr F₂ : F₂)) (hmem : (α₁ : L) * (α₂ : L) ∈ F₁) : F₁ = F₂ := by
  have hα₁_ne : (α₁ : L) ≠ 0 := fun h0 ↦ NumberField.discr_ne_zero F₁ <| by
    have hα0 : α₁ = 0 := Subtype.ext h0
    exact Int.cast_eq_zero.mp (by rw [← hα₁, hα0, zero_pow two_ne_zero])
  exact eq_of_quadratic_mem_of_sq_rat (r := (NumberField.discr F₂ : ℚ)) hF₁ hF₂
    (by simpa using congrArg F₂.val hα₂) (sqrt_discr_notMem_rat hF₂ hα₂)
    (by rw [← mul_div_cancel_left₀ (α₂ : L) hα₁_ne]; exact div_mem hmem α₁.property) α₂.property

private lemma mul_sqrt_discr_notMem_rat {L : Type*} [Field L] [NumberField L]
    {F₁ F₂ : IntermediateField ℚ L} (hF₁ : finrank ℚ F₁ = 2) (hF₂ : finrank ℚ F₂ = 2)
    (hne : F₁ ≠ F₂) {α₁ : F₁} {α₂ : F₂} (hα₁ : α₁ ^ 2 = (NumberField.discr F₁ : F₁))
    (hα₂ : α₂ ^ 2 = (NumberField.discr F₂ : F₂)) :
    (α₁ : L) * (α₂ : L) ∉ (algebraMap ℚ L).range := fun ⟨q, hq⟩ ↦
  hne <| ne_of_mem_of_mul_sqrt_discr hF₁ hF₂ hα₁ hα₂ (hq ▸ F₁.algebraMap_mem q)

private lemma discr_prod_eq_sq_mul_sq {K : Type*} [Field K] [NumberField K]
    {F₁ F₂ : IntermediateField ℚ K} (hdisj : F₁.LinearDisjoint F₂) (hsup : F₁ ⊔ F₂ = ⊤)
    (b₁ : Fin 2 → F₁) (b₂ : Fin 2 → F₂) :
    Algebra.discr ℚ (fun p : Fin 2 × Fin 2 ↦ (b₁ p.1 : K) * (b₂ p.2 : K)) =
      (Algebra.discr ℚ b₁) ^ 2 * (Algebra.discr ℚ b₂) ^ 2 := by
  have hmat : Algebra.traceMatrix ℚ (fun p : Fin 2 × Fin 2 ↦ (b₁ p.1 : K) * (b₂ p.2 : K)) =
      Algebra.traceMatrix ℚ b₁ ⊗ₖ Algebra.traceMatrix ℚ b₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.kroneckerMap_apply]
    rw [show (b₁ i₁ : K) * (b₂ i₂ : K) * ((b₁ j₁ : K) * (b₂ j₂ : K)) =
        ((b₁ i₁ * b₁ j₁ : F₁) : K) * ((b₂ i₂ * b₂ j₂ : F₂) : K) by push_cast; ring,
      ← Algebra.trace_trace (R := ℚ) (S := F₁) (T := K)]
    change (Algebra.trace ℚ F₁) ((Algebra.trace F₁ K)
      ((b₁ i₁ * b₁ j₁) • algebraMap F₂ K (b₂ i₂ * b₂ j₂))) = _
    rw [LinearMap.map_smul, hdisj.trace_algebraMap hsup, Algebra.smul_def, mul_comm,
      ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]; rfl
  rw [Algebra.discr_def, hmat, Matrix.det_kronecker, Fintype.card_fin, ← Algebra.discr_def,
    ← Algebra.discr_def]

private lemma discr_eq_of_sq_eq_of_isFundamentalDiscr {E : Type*} [Field E] [NumberField E]
    (hE : finrank ℚ E = 2) {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1)
    {β : E} (hβ : β ^ 2 = (D : E)) : NumberField.discr E = D := by
  have : Algebra.IsQuadraticExtension ℚ E := ⟨hE⟩
  have hnsq := hD.not_isSquare_rat hD1
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hm1, hsf⟩ | ⟨hm0, hsf, hm23⟩
  · obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_gen_of_sq_eq_intCast hβ fun ⟨q, hq⟩ ↦
      hnsq ⟨q, FaithfulSMul.algebraMap_injective ℚ E (by rw [map_mul, hq, ← sq, hβ, map_intCast])⟩
    rw [discr_eq_fundamentalDiscriminant hmin hgen hsf,
      fundamentalDiscriminant_of_mod_four_eq_one hm1]
  · set m : ℤ := D / 4
    have hDm : D = 4 * m := by omega
    have hβ2 : (β / 2) ^ 2 = (m : E) := by rw [div_pow, hβ, hDm]; push_cast; ring
    obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_gen_of_sq_eq_intCast hβ2 fun ⟨q, hq⟩ ↦
      hnsq ⟨2 * q, FaithfulSMul.algebraMap_injective ℚ E <| by
        rw [map_mul, ← sq, show algebraMap ℚ E (2 * q) = β by
          rw [map_mul, map_ofNat]; linear_combination 2 * hq, hβ, map_intCast]⟩
    rw [discr_eq_fundamentalDiscriminant hmin hgen hsf,
      fundamentalDiscriminant_of_mod_four_ne_one (by omega : m % 4 ≠ 1), ← hDm]

end TraceOrthogonalityHelpers

section UniversalIndexAndBiquadratic

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **Universal index formula for the subfield-integer sum lattice
( (c)).** For every multiquadratic number field $K /
\mathbb{Q}$ of degree $[K: \mathbb{Q}] = 2^n$ ($n \ge 1$), $[\mathcal{O}_K: S(K)] =
2^{n 2^{n-1} + 1 - 2^n}$. -/
theorem cardQuot_subfieldIntegerSum (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) :
    (subfieldIntegerSum K).cardQuot = 2 ^ (n * 2 ^ (n - 1) + 1 - 2 ^ n) := by
  classical
  let ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val :=
    fun F ↦ canonicalQuadraticGen ((mem_quadraticSubfields_iff F.val).mp F.property)
  have hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K},
      Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤ :=
    fun F ↦ span_canonicalQuadraticGen ((mem_quadraticSubfields_iff F.val).mp F.property)
  have hcard : Fintype.card (Option {F // F ∈ quadraticSubfields ℚ K}) = finrank ℤ (𝓞 K) := by
    rw [Fintype.card_option, Fintype.card_coe, card_quadraticSubfields hexp, RingOfIntegers.rank,
      hdeg]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega
  have hidx := Submodule.discr_eq_cardQuot_sq_mul_discr (subfieldIntegerSum K)
    (subfieldIntegerBasis hexp hdeg hn ω hω) hcard
  rw [discr_subfieldIntegerBasis hexp hdeg hn ω hω] at hidx
  have hsq_eq : ((subfieldIntegerSum K).cardQuot : ℚ) ^ 2 =
      ((2 ^ (n * 2 ^ (n - 1) + 1 - 2 ^ n) : ℕ) : ℚ) ^ 2 :=
    mul_right_cancel₀ (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
      (by rw [← hidx]; push_cast; rw [← pow_mul, mul_comm _ 2])
  exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast hsq_eq)

/-- Universal index formula for $n \ge 2$ written with exponent $(n - 2) 2^{n-1} + 1$. -/
theorem cardQuot_subfieldIntegerSum_of_two_le (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 2 ≤ n) :
    (subfieldIntegerSum K).cardQuot = 2 ^ ((n - 2) * 2 ^ (n - 1) + 1) := by
  rw [cardQuot_subfieldIntegerSum hexp hdeg (by omega),
    subfieldIntegerLatticeExponent_eq_of_two_le hn]

/-- For every multiquadratic field of degree $2^n$ with $n \ge 2$, $[\mathcal{O}_K : S(K)] > 1$. -/
theorem one_lt_cardQuot_subfieldIntegerSum_of_two_le (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 2 ≤ n) :
    1 < (subfieldIntegerSum K).cardQuot := by
  rw [cardQuot_subfieldIntegerSum_of_two_le hexp hdeg hn]; exact Nat.one_lt_two_pow (by omega)

/-- For every multiquadratic field of degree $2^n$ with $n \ge 2$, $S(K) \neq \mathcal{O}_K$. -/
theorem subfieldIntegerSum_ne_top_of_two_le (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 2 ≤ n) :
    subfieldIntegerSum K ≠ ⊤ := fun htop ↦
  (one_lt_cardQuot_subfieldIntegerSum_of_two_le hexp hdeg hn).ne'
    (Submodule.cardQuot_eq_one_iff.mpr htop)

/-- Specialization of `cardQuot_subfieldIntegerSum` to $[K : \mathbb{Q}] = 2$: index $1$. -/
theorem cardQuot_subfieldIntegerSum_of_finrank_eq_two (hdeg : finrank ℚ K = 2) :
    (subfieldIntegerSum K).cardQuot = 1 := by
  rw [subfieldIntegerSum_eq_top_of_finrank_eq_two hdeg, Submodule.cardQuot_top]

/-- **Biquadratic sum-lattice index ( (c)).** For every
biquadratic number field $K / \mathbb{Q}$, $[\mathcal{O}_K: S(K)] = 2$. -/
theorem cardQuot_subfieldIntegerSum_of_finrank_eq_four (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (hdeg : finrank ℚ K = 4) : (subfieldIntegerSum K).cardQuot = 2 := by
  simpa using cardQuot_subfieldIntegerSum_of_two_le hexp
    (show finrank ℚ K = 2 ^ 2 by rw [hdeg]; norm_num) (le_refl 2)

/-- **Biquadratic subring index divisibility ( (c)).** In
any biquadratic number field $K / \mathbb{Q}$, $[\mathcal{O}_K: R_{\mathrm{sub}}(K)] \mid 2$. -/
theorem cardQuot_subfieldIntegerSubring_dvd_two_of_finrank_eq_four
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) :
    (subfieldIntegerSubring K).toSubmodule.cardQuot ∣ 2 := by
  have hmul := Submodule.card_quotient_mul_card_quotient
    (subfieldIntegerSubring K).toSubmodule (subfieldIntegerSum K)
    subfieldIntegerSum_le_subfieldIntegerSubring
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply,
    cardQuot_subfieldIntegerSum_of_finrank_eq_four hexp hdeg] at hmul
  exact ⟨Nat.card ((subfieldIntegerSubring K).toSubmodule.map (subfieldIntegerSum K).mkQ),
    by linarith⟩

/-- In any biquadratic number field $K / \mathbb{Q}$, $[\mathcal{O}_K : R_{\mathrm{sub}}(K)] \in
\{1, 2\}$. -/
theorem cardQuot_subfieldIntegerSubring_mem_of_finrank_eq_four
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) :
    (subfieldIntegerSubring K).toSubmodule.cardQuot ∈ ({1, 2} : Finset ℕ) := by
  generalize hm : (subfieldIntegerSubring K).toSubmodule.cardQuot = m
  have hdvd : m ∣ 2 := hm ▸ cardQuot_subfieldIntegerSubring_dvd_two_of_finrank_eq_four hexp hdeg
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hm_le : m ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  interval_cases m <;> decide

omit [IsGalois ℚ K] in
private lemma sup_eq_top_and_linearDisjoint_of_finrank_eq_four (hdeg : finrank ℚ K = 4)
    {F₁ F₂ : IntermediateField ℚ K} (hF₁ : finrank ℚ F₁ = 2) (hF₂ : finrank ℚ F₂ = 2)
    (hne : F₁ ≠ F₂) : F₁ ⊔ F₂ = ⊤ ∧ F₁.LinearDisjoint F₂ := by
  have hne2 : finrank ℚ ↥(F₁ ⊔ F₂) ≠ 2 := fun h2 ↦ hne <| (eq_of_le_of_finrank_le
    ((eq_of_le_of_finrank_le le_sup_left (by rw [h2, hF₁])).symm ▸ le_sup_right)
    (by rw [hF₁, hF₂])).symm
  have h2_le : 2 ≤ finrank ℚ ↥(F₁ ⊔ F₂) := hF₁ ▸ LinearMap.finrank_le_finrank_of_injective
    (f := (inclusion le_sup_left).toLinearMap) (inclusion le_sup_left).injective
  have hdvd : finrank ℚ ↥(F₁ ⊔ F₂) ∣ 4 :=
    hdeg ▸ ⟨finrank ↥(F₁ ⊔ F₂) K, (finrank_mul_finrank ℚ ↥(F₁ ⊔ F₂) K).symm⟩
  have hle4 := Nat.le_of_dvd (by omega) hdvd
  have hsup_deg : finrank ℚ ↥(F₁ ⊔ F₂) = 4 := by
    rcases (by omega : finrank ℚ ↥(F₁ ⊔ F₂) = 3 ∨ finrank ℚ ↥(F₁ ⊔ F₂) = 4) with h3 | h4
    · rw [h3] at hdvd; omega
    · exact h4
  exact ⟨eq_of_le_of_finrank_le le_top (by rw [IntermediateField.finrank_top', hdeg, hsup_deg]),
    LinearDisjoint.of_finrank_sup (by rw [hsup_deg, hF₁, hF₂])⟩

private lemma discr_eq_sq_mul_sq_of_isCoprime (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (hdeg : finrank ℚ K = 4) {F₁ F₂ : IntermediateField ℚ K}
    (hF₁ : F₁ ∈ quadraticSubfields ℚ K) (hF₂ : F₂ ∈ quadraticSubfields ℚ K)
    (hne : F₁ ≠ F₂) (hcop : IsCoprime (NumberField.discr F₁) (NumberField.discr F₂)) :
    NumberField.discr K = (NumberField.discr F₁) ^ 2 * (NumberField.discr F₂) ^ 2 := by
  have hdeg₁ : finrank ℚ F₁ = 2 := (mem_quadraticSubfields_iff F₁).mp hF₁
  have hdeg₂ : finrank ℚ F₂ = 2 := (mem_quadraticSubfields_iff F₂).mp hF₂
  have : Algebra.IsQuadraticExtension ℚ F₁ := ⟨hdeg₁⟩
  have : Algebra.IsQuadraticExtension ℚ F₂ := ⟨hdeg₂⟩
  obtain ⟨α₁, hα₁⟩ := NumberField.QuadraticField.exists_sq_eq_discr F₁
  obtain ⟨α₂, hα₂⟩ := NumberField.QuadraticField.exists_sq_eq_discr F₂
  set D₁ := NumberField.discr F₁ with hD₁_def
  set D₂ := NumberField.discr F₂
  have hD₁_fund : Int.IsFundamentalDiscr D₁ :=
    NumberField.QuadraticField.isFundamentalDiscr_discr F₁
  have hD₁₂_fund : Int.IsFundamentalDiscr (D₁ * D₂) :=
    hD₁_fund.mul (NumberField.QuadraticField.isFundamentalDiscr_discr F₂) hcop
  have hD₁₂_ne1 : D₁ * D₂ ≠ 1 := fun h1 ↦ by
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one D₂ h1) with hd | hd
    · exact discr_not_one_of_finrank_eq_two hdeg₁ (hD₁_def.symm.trans hd)
    · have hm4 := hD₁_fund.emod_four_eq_zero_or_one; omega
  set β : K := (α₁ : K) * (α₂ : K)
  have hβ_sq : β ^ 2 = ((D₁ * D₂ : ℤ) : K) := by
    rw [mul_pow, show (α₁ : K) ^ 2 = _ by simpa using congrArg F₁.val hα₁,
      show (α₂ : K) ^ 2 = _ by simpa using congrArg F₂.val hα₂, Int.cast_mul]
  let F₃ : IntermediateField ℚ K := adjoin ℚ {β}
  have hdeg₃ : finrank ℚ F₃ = 2 := finrank_adjoin_eq_two_of_sq_rat
    (by rw [hβ_sq, map_intCast]) (mul_sqrt_discr_notMem_rat hdeg₁ hdeg₂ hne hα₁ hα₂)
  have hF₃ : F₃ ∈ quadraticSubfields ℚ K := (mem_quadraticSubfields_iff F₃).mpr hdeg₃
  have hdiscr₃ : NumberField.discr F₃ = D₁ * D₂ :=
    discr_eq_of_sq_eq_of_isFundamentalDiscr hdeg₃ hD₁₂_fund hD₁₂_ne1
      (β := (⟨β, subset_adjoin ℚ {β} (Set.mem_singleton β)⟩ : F₃))
      (Subtype.ext (by simpa using hβ_sq))
  have hne₁₃ : F₁ ≠ F₃ := fun heq ↦ hne <| ne_of_mem_of_mul_sqrt_discr hdeg₁ hdeg₂ hα₁ hα₂
    (SetLike.ext_iff.mp heq _ |>.mpr (subset_adjoin ℚ _ (Set.mem_singleton _)))
  have hne₂₃ : F₂ ≠ F₃ := fun heq ↦ hne.symm <| ne_of_mem_of_mul_sqrt_discr hdeg₂ hdeg₁ hα₂ hα₁ <|
    by rw [mul_comm]; exact (SetLike.ext_iff.mp heq _).mpr (subset_adjoin ℚ _ (Set.mem_singleton _))
  classical
  have hset : quadraticSubfields ℚ K = {F₁, F₂, F₃} :=
    (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hF₁, hF₂, hF₃])
      (by rw [card_quadraticSubfields hexp, hdeg,
            Finset.card_insert_of_notMem (by simp [hne, hne₁₃]),
            Finset.card_insert_of_notMem (by simp [hne₂₃]), Finset.card_singleton])).symm
  rw [discr_eq_prod_quadraticSubfields hexp, hset, Finset.prod_insert (by simp [hne, hne₁₃]),
    Finset.prod_insert (by simp [hne₂₃]), Finset.prod_singleton, hdiscr₃]; ring

/-- **Coprime-discriminant biquadratic ring-of-integers generation
( (c)).** If a biquadratic number field $K / \mathbb{Q}$
contains two distinct quadratic subfields $F_1, F_2 \in \mathcal{Q}(K)$ with coprime discriminants
$\gcd(\mathrm{discr}(F_1), \mathrm{discr}(F_2)) = 1$, then $R_{\mathrm{sub}}(K) = \mathcal{O}_K$. -/
theorem subfieldIntegerSubring_eq_top_of_finrank_eq_four_of_isCoprime
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4)
    {F₁ F₂ : IntermediateField ℚ K}
    (hF₁ : F₁ ∈ quadraticSubfields ℚ K) (hF₂ : F₂ ∈ quadraticSubfields ℚ K)
    (hne : F₁ ≠ F₂) (hcop : IsCoprime (NumberField.discr F₁) (NumberField.discr F₂)) :
    subfieldIntegerSubring K = ⊤ := by
  have hdeg₁ : finrank ℚ F₁ = 2 := (mem_quadraticSubfields_iff F₁).mp hF₁
  have hdeg₂ : finrank ℚ F₂ = 2 := (mem_quadraticSubfields_iff F₂).mp hF₂
  obtain ⟨hsup, hdisj⟩ := sup_eq_top_and_linearDisjoint_of_finrank_eq_four hdeg hdeg₁ hdeg₂ hne
  let c₁ : Basis (Fin 2) ℤ (𝓞 F₁) := (RingOfIntegers.basis F₁).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hdeg₁, Fintype.card_fin]))
  let c₂ : Basis (Fin 2) ℤ (𝓞 F₂) := (RingOfIntegers.basis F₂).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hdeg₂, Fintype.card_fin]))
  let v : Fin 2 × Fin 2 → 𝓞 K := fun p ↦
    RingOfIntegers.mapRingHom F₁.val.toRingHom (c₁ p.1) *
      RingOfIntegers.mapRingHom F₂.val.toRingHom (c₂ p.2)
  have hdiscr_v : Algebra.discr ℚ (fun p ↦ algebraMap (𝓞 K) K (v p)) =
      (NumberField.discr K : ℚ) := by
    have hv_coe : (fun p : Fin 2 × Fin 2 ↦ algebraMap (𝓞 K) K (v p)) =
        fun p ↦ (algebraMap (𝓞 F₁) F₁ (c₁ p.1) : K) *
          (algebraMap (𝓞 F₂) F₂ (c₂ p.2) : K) := by
      funext p; simp [v, ← RingOfIntegers.coe_eq_algebraMap]
    rw [hv_coe, discr_prod_eq_sq_mul_sq hdisj hsup (fun i ↦ algebraMap (𝓞 F₁) F₁ (c₁ i))
      (fun j ↦ algebraMap (𝓞 F₂) F₂ (c₂ j)),
      NumberField.discr_eq_of_integralBasis c₁, NumberField.discr_eq_of_integralBasis c₂,
      discr_eq_sq_mul_sq_of_isCoprime hexp hdeg hF₁ hF₂ hne hcop]; push_cast; ring
  have hliQ : LinearIndependent ℚ (fun p ↦ algebraMap (𝓞 K) K (v p)) := by
    by_contra hnot
    exact NumberField.discr_ne_zero K
      (Int.cast_eq_zero.mp (hdiscr_v ▸ Algebra.discr_zero_of_not_linearIndependent ℚ hnot))
  have hliZ : LinearIndependent ℤ v := LinearIndependent.of_comp
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap (hliQ.restrict_scalars' ℤ)
  set L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range v)
  have hidx := Submodule.discr_eq_cardQuot_sq_mul_discr L (Basis.span hliZ)
    (by rw [Fintype.card_prod, Fintype.card_fin, RingOfIntegers.rank, hdeg])
  rw [show (fun p ↦ algebraMap (𝓞 K) K (Basis.span hliZ p : 𝓞 K)) =
      fun p ↦ algebraMap (𝓞 K) K (v p) from funext fun p ↦ by rw [Basis.span_apply],
      hdiscr_v] at hidx
  have hsq1 : (L.cardQuot : ℚ) ^ 2 = ((1 : ℕ) : ℚ) ^ 2 :=
    mul_right_cancel₀ (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
      (by linear_combination -hidx)
  have hL_top : L = ⊤ := Submodule.cardQuot_eq_one_iff.mp
    (Nat.pow_left_injective two_ne_zero (by exact_mod_cast hsq1))
  have hL_le : L ≤ (subfieldIntegerSubring K).toSubmodule := Submodule.span_le.mpr <| by
    rintro _ ⟨p, rfl⟩
    exact (subfieldIntegerSubring K).mul_mem (mapRingHom_mem_subfieldIntegerSubring hF₁ (c₁ p.1))
      (mapRingHom_mem_subfieldIntegerSubring hF₂ (c₂ p.2))
  rw [hL_top, top_le_iff] at hL_le
  exact eq_top_iff.mpr fun x _ ↦ (show x ∈ (subfieldIntegerSubring K).toSubmodule by
    rw [hL_le]; trivial)

/-- Corollary of `subfieldIntegerSubring_eq_top_of_finrank_eq_four_of_isCoprime`: when two quadratic
subfields of a biquadratic field have coprime discriminants,
$[\mathcal{O}_K : R_{\mathrm{sub}}(K)] = 1$. -/
theorem cardQuot_subfieldIntegerSubring_eq_one_of_finrank_eq_four_of_isCoprime
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4)
    {F₁ F₂ : IntermediateField ℚ K}
    (hF₁ : F₁ ∈ quadraticSubfields ℚ K) (hF₂ : F₂ ∈ quadraticSubfields ℚ K)
    (hne : F₁ ≠ F₂) (hcop : IsCoprime (NumberField.discr F₁) (NumberField.discr F₂)) :
    (subfieldIntegerSubring K).toSubmodule.cardQuot = 1 := by
  rw [subfieldIntegerSubring_eq_top_of_finrank_eq_four_of_isCoprime hexp hdeg hF₁ hF₂ hne hcop,
    Algebra.top_toSubmodule, Submodule.cardQuot_top]

end UniversalIndexAndBiquadratic

/-! ### 2. Shared-ramification biquadratic witness $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$
( (c)) -/

section SharedRamificationWitness

/-- The real biquadratic number field $\mathbb{Q}(\sqrt{2}, \sqrt{3}) \subseteq \mathbb{R}$, whose
three quadratic subfields $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{3})$, and $\mathbb{Q}(\sqrt{6})$
share dyadic and $3$-adic ramification. -/
abbrev BiquadraticSqrtTwoThree : Type :=
  (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) : IntermediateField ℚ ℝ)

private lemma range_sqrt_two_three :
    (Set.range fun i : Fin 2 ↦ Real.sqrt ((![2, 3] : Fin 2 → ℕ) i)) =
      ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) := by
  ext x; simp [Fin.exists_fin_two, eq_comm]

/-- `BiquadraticSqrtTwoThree` is a number field. -/
noncomputable scoped instance instNumberFieldBiquadraticSqrtTwoThree :
    NumberField BiquadraticSqrtTwoThree where
  to_finiteDimensional := by
    have hfd := finiteDimensional_adjoin_range
      (fun i : Fin 2 ↦ sq_sqrt_natCast ((![2, 3] : Fin 2 → ℕ) i))
    rwa [range_sqrt_two_three] at hfd

/-- `BiquadraticSqrtTwoThree` is Galois over $\mathbb{Q}$. -/
scoped instance instIsGaloisBiquadraticSqrtTwoThree : IsGalois ℚ BiquadraticSqrtTwoThree := by
  have hgal := isGalois (fun i : Fin 2 ↦ sq_sqrt_natCast ((![2, 3] : Fin 2 → ℕ) i))
  rwa [range_sqrt_two_three] at hgal

/-- $\mathrm{Gal}(\mathbb{Q}(\sqrt{2}, \sqrt{3}) / \mathbb{Q})$ has exponent dividing $2$. -/
theorem exponent_aut_biquadraticSqrtTwoThree_dvd_two :
    Monoid.exponent (BiquadraticSqrtTwoThree ≃ₐ[ℚ] BiquadraticSqrtTwoThree) ∣ 2 := by
  let e := IntermediateField.equivOfEq (congrArg (adjoin ℚ) range_sqrt_two_three)
  rw [← Monoid.exponent_eq_of_mulEquiv (AlgEquiv.autCongr e)]
  exact aut_exponent_dvd_two (fun i : Fin 2 ↦ sq_sqrt_natCast ((![2, 3] : Fin 2 → ℕ) i))

private lemma not_isSquare_two_three_six :
    ¬ IsSquare ((2 : ℤ) : ℚ) ∧ ¬ IsSquare ((3 : ℤ) : ℚ) ∧ ¬ IsSquare ((6 : ℤ) : ℚ) := by
  have hindep := not_isSquare_prod_primes_of_injective (![2, 3] : Fin 2 → ℕ) (by decide) (by decide)
  refine ⟨by simpa using hindep {0} (by simp), by simpa using hindep {1} (by simp), ?_⟩
  have h := hindep {0, 1} (by simp)
  rw [Finset.prod_pair (by decide)] at h; norm_num at h ⊢; exact h

private lemma sqrt_two_three_six_mem :
    Real.sqrt 2 ∈ (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) : IntermediateField ℚ ℝ) ∧
    Real.sqrt 3 ∈ (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) : IntermediateField ℚ ℝ) ∧
    Real.sqrt 6 ∈ (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) : IntermediateField ℚ ℝ) := by
  have hs2 : Real.sqrt 2 ∈ adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) :=
    subset_adjoin ℚ _ (by simp)
  have hs3 : Real.sqrt 3 ∈ adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) :=
    subset_adjoin ℚ _ (by simp)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  exact ⟨hs2, hs3, hs6_eq ▸ mul_mem hs2 hs3⟩

private lemma integralSqrt_mem_subfieldIntegerSum_of_sq_int {K₀ : Type*} [Field K₀]
    [NumberField K₀] [IsGalois ℚ K₀] {m : ℤ} {rK : K₀}
    (hsq : rK ^ 2 = algebraMap ℤ K₀ m) (hnsq : ¬ IsSquare ((m : ℤ) : ℚ)) :
    NumberField.integralSqrt hsq ∈ subfieldIntegerSum K₀ := by
  let Fm : IntermediateField ℚ K₀ := adjoin ℚ {rK}
  have hFm : Fm ∈ quadraticSubfields ℚ K₀ := (mem_quadraticSubfields_iff Fm).mpr
    (finrank_adjoin_eq_two_of_sq_rat (by rw [hsq, map_intCast, eq_intCast]) fun ⟨q, hq⟩ ↦
      hnsq ⟨q, FaithfulSMul.algebraMap_injective ℚ K₀
        (by rw [map_mul, hq, ← sq, hsq, map_intCast, eq_intCast])⟩)
  have hrF_sq : (⟨rK, subset_adjoin ℚ {rK} (Set.mem_singleton rK)⟩ : Fm) ^ 2 =
      algebraMap ℤ Fm m := Subtype.ext hsq
  convert mapRingHom_mem_subfieldIntegerSum hFm (NumberField.integralSqrt hrF_sq) using 1
  exact RingOfIntegers.ext (by simp [RingOfIntegers.coe_eq_algebraMap])

private lemma mapRingHom_mem_of_adjoin_sq_int {K₀ : Type*} [Field K₀] [NumberField K₀]
    {A : Subalgebra ℤ (𝓞 K₀)} {F : IntermediateField ℚ K₀} (y : 𝓞 F)
    {m : ℤ} {rK : K₀} (hsq : rK ^ 2 = algebraMap ℤ K₀ m)
    (hsf : Squarefree m) (hm4 : m % 4 ≠ 1) (hnsq : ¬ IsSquare ((m : ℤ) : ℚ))
    (hFeq : F = adjoin ℚ {rK}) (hθA : NumberField.integralSqrt hsq ∈ A) :
    (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom.toRingHom y ∈ A := by
  let rF : F := ⟨rK, hFeq ▸ subset_adjoin ℚ {rK} (Set.mem_singleton rK)⟩
  have hrF_sq : rF ^ 2 = algebraMap ℤ F m := Subtype.ext hsq
  let θF : 𝓞 F := NumberField.integralSqrt hrF_sq
  have hgenF : Algebra.adjoin ℚ {(θF : F)} = ⊤ := by
    have hadj_top : adjoin ℚ {rF} = (⊤ : IntermediateField ℚ F) := eq_top_iff.mpr fun ⟨u, hu⟩ _ ↦ by
      obtain ⟨v, hv, hvu⟩ := (IntermediateField.mem_map _).mp
        (by rw [adjoin_map, Set.image_singleton]; exact hFeq ▸ hu : u ∈ (adjoin ℚ {rF}).map F.val)
      exact (Subtype.ext hvu : v = ⟨u, hu⟩) ▸ hv
    rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt hrF_sq,
      ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic rF), hadj_top]
    rfl
  have hadjZ := NumberField.adjoin_gen_eq_top_of_mod_four_ne_one
    (NumberField.minpoly_integralSqrt hrF_sq hnsq) hgenF hsf hm4
  have hmap_θF : (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom θF =
      NumberField.integralSqrt hsq := RingOfIntegers.ext <| by
    change F.val (θF : F) = _; simp [rF, θF, RingOfIntegers.coe_eq_algebraMap]
  have hmap_mem : (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom y ∈
      (Algebra.adjoin ℤ {θF}).map (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom :=
    Subalgebra.mem_map.mpr ⟨y, by rw [hadjZ]; trivial, rfl⟩
  rw [AlgHom.map_adjoin_singleton, hmap_θF] at hmap_mem
  exact (Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hθA)) hmap_mem

private lemma exists_coords_and_subring_eq_sum :
    (subfieldIntegerSubring BiquadraticSqrtTwoThree).toSubmodule =
      subfieldIntegerSum BiquadraticSqrtTwoThree ∧
    ∀ z ∈ subfieldIntegerSubring BiquadraticSqrtTwoThree,
      ∃ a b c d : ℤ, ((z : BiquadraticSqrtTwoThree) : ℝ) =
        (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6 := by
  set fieldF : IntermediateField ℚ ℝ := adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)
  obtain ⟨hs2_mem, hs3_mem, hs6_mem⟩ := sqrt_two_three_six_mem
  obtain ⟨hnsq2, hnsq3, hnsq6⟩ := not_isSquare_two_three_six
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  let r2K : BiquadraticSqrtTwoThree := ⟨Real.sqrt 2, hs2_mem⟩
  let r3K : BiquadraticSqrtTwoThree := ⟨Real.sqrt 3, hs3_mem⟩
  let r6K : BiquadraticSqrtTwoThree := ⟨Real.sqrt 6, hs6_mem⟩
  have hr2_sq : r2K ^ 2 = algebraMap ℤ _ 2 := Subtype.ext (Real.sq_sqrt (by norm_num))
  have hr3_sq : r3K ^ 2 = algebraMap ℤ _ 3 := Subtype.ext (Real.sq_sqrt (by norm_num))
  have hr6_sq : r6K ^ 2 = algebraMap ℤ _ 6 := Subtype.ext (Real.sq_sqrt (by norm_num))
  let θ2 := NumberField.integralSqrt hr2_sq
  let θ3 := NumberField.integralSqrt hr3_sq
  let θ6 := NumberField.integralSqrt hr6_sq
  have hθ23 : θ2 * θ3 = θ6 := RingOfIntegers.ext <| Subtype.ext <| by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, θ2, θ3, θ6,
      NumberField.algebraMap_integralSqrt]; exact hs6_eq.symm
  obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp
    (show 0 < (quadraticSubfields ℚ BiquadraticSqrtTwoThree).card by
      rw [card_quadraticSubfields exponent_aut_biquadraticSqrtTwoThree_dvd_two,
        finrank_adjoin_sqrt_two_three]; omega)
  let A : Subalgebra ℤ (𝓞 BiquadraticSqrtTwoThree) :=
    { carrier := {z | ∃ a b c d : ℤ, z = a • 1 + b • θ2 + c • θ3 + d • θ6}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
        have hs2 : θ2 ^ 2 = 2 := (NumberField.integralSqrt_sq hr2_sq).trans (by simp)
        have hs3 : θ3 ^ 2 = 3 := (NumberField.integralSqrt_sq hr3_sq).trans (by simp)
        refine ⟨a₁ * a₂ + 2 * b₁ * b₂ + 3 * c₁ * c₂ + 6 * d₁ * d₂,
          a₁ * b₂ + b₁ * a₂ + 3 * c₁ * d₂ + 3 * d₁ * c₂,
          a₁ * c₂ + c₁ * a₂ + 2 * b₁ * d₂ + 2 * d₁ * b₂,
          a₁ * d₂ + d₁ * a₂ + b₁ * c₂ + c₁ * b₂, ?_⟩
        rw [← hθ23]; push_cast [zsmul_eq_mul]
        linear_combination
          ((b₁ : 𝓞 BiquadraticSqrtTwoThree) * b₂ + 3 * d₁ * d₂ +
            ((b₁ : 𝓞 BiquadraticSqrtTwoThree) * d₂ + d₁ * b₂) * θ3) * hs2 +
          ((c₁ : 𝓞 BiquadraticSqrtTwoThree) * c₂ + 2 * d₁ * d₂ +
            ((c₁ : 𝓞 BiquadraticSqrtTwoThree) * d₂ + d₁ * c₂) * θ2 +
            (d₁ : 𝓞 BiquadraticSqrtTwoThree) * d₂ * (θ2 ^ 2 - 2)) * hs3
      add_mem' := fun ⟨a₁, b₁, c₁, d₁, h₁⟩ ⟨a₂, b₂, c₂, d₂, h₂⟩ ↦
        ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, by rw [h₁, h₂]; simp only [add_smul]; abel⟩
      algebraMap_mem' := fun r ↦ ⟨r, 0, 0, 0, by simp⟩ }
  have hA_le_sum : A.toSubmodule ≤ subfieldIntegerSum BiquadraticSqrtTwoThree := by
    rintro z ⟨a, b, c, d, rfl⟩
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (by simpa using mapRingHom_mem_subfieldIntegerSum hF₀ 1))
      (Submodule.smul_mem _ _ (integralSqrt_mem_subfieldIntegerSum_of_sq_int hr2_sq hnsq2)))
      (Submodule.smul_mem _ _ (integralSqrt_mem_subfieldIntegerSum_of_sq_int hr3_sq hnsq3)))
      (Submodule.smul_mem _ _ (integralSqrt_mem_subfieldIntegerSum_of_sq_int hr6_sq hnsq6))
  have hsub_le_A : subfieldIntegerSubring BiquadraticSqrtTwoThree ≤ A := by
    refine iSup₂_le fun F hF ↦ ?_; rintro _ ⟨y, rfl⟩
    set rootK : Fin 2 → BiquadraticSqrtTwoThree := ![r2K, r3K]
    have hrootK : ∀ i, rootK i ^ 2 = algebraMap ℚ BiquadraticSqrtTwoThree
        ((![2, 3] : Fin 2 → ℕ) i : ℚ) := fun i ↦ by
      fin_cases i <;> [exact Subtype.ext (sq_sqrt_natCast 2); exact Subtype.ext (sq_sqrt_natCast 3)]
    have htopK : adjoin ℚ (Set.range rootK) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨z, hz⟩ -
      have hz' : z ∈ (adjoin ℚ (Set.range rootK)).map fieldF.val := by
        rw [adjoin_map, show fieldF.val '' Set.range rootK = {Real.sqrt 2, Real.sqrt 3} by
          ext x; simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_two, rootK, r2K, r3K,
            Matrix.cons_val_zero, Matrix.cons_val_one, IntermediateField.coe_val,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩ <;> simp, fun h ↦ h.elim
            (fun hx ↦ ⟨r2K, Or.inl rfl, hx.symm⟩) (fun hx ↦ ⟨r3K, Or.inr rfl, hx.symm⟩)⟩]
        exact hz
      obtain ⟨v, hv_mem, hv_eq⟩ := (IntermediateField.mem_map _).mp hz'
      exact (Subtype.ext hv_eq : v = ⟨z, hz⟩) ▸ hv_mem
    obtain ⟨S, hS, hFS⟩ := exists_finset_of_finrank_two_of_adjoin_eq_top hrootK
      (not_isSquare_prod_primes_of_injective (![2, 3] : Fin 2 → ℕ) (by decide) (by decide))
      htopK F ((mem_quadraticSubfields_iff F).mp hF)
    have hsf6 : Squarefree (6 : ℤ) := (show (6 : ℤ) = 2 * 3 by norm_num) ▸ squarefree_mul_iff.mpr
      ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime,
        Int.prime_two.squarefree, Int.prime_three.squarefree⟩
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1],
        Finset.prod_pair (by decide), show rootK 0 * rootK 1 = r6K from Subtype.ext hs6_eq.symm]
        at hFS
      exact mapRingHom_mem_of_adjoin_sq_int y hr6_sq hsf6 (by omega) hnsq6 hFS
        ⟨0, 0, 0, 1, by simp [θ6]⟩
    · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton] at hFS
      exact mapRingHom_mem_of_adjoin_sq_int y hr2_sq Int.prime_two.squarefree (by omega) hnsq2 hFS
        ⟨0, 1, 0, 0, by simp [θ2]⟩
    · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton] at hFS
      exact mapRingHom_mem_of_adjoin_sq_int y hr3_sq Int.prime_three.squarefree (by omega) hnsq3 hFS
        ⟨0, 0, 1, 0, by simp [θ3]⟩
    · exfalso; obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction
  refine ⟨le_antisymm ((show (subfieldIntegerSubring BiquadraticSqrtTwoThree).toSubmodule ≤
      A.toSubmodule from fun x hx ↦ hsub_le_A hx).trans hA_le_sum)
    subfieldIntegerSum_le_subfieldIntegerSubring, fun z hz ↦ ?_⟩
  obtain ⟨a, b, c, d, rfl⟩ := hsub_le_A hz
  refine ⟨a, b, c, d, ?_⟩
  change fieldF.val (algebraMap _ BiquadraticSqrtTwoThree (a • 1 + b • θ2 + c • θ3 + d • θ6)) = _
  simp only [zsmul_eq_mul, mul_one, map_add, map_mul, map_intCast, θ2, θ3, θ6,
    NumberField.algebraMap_integralSqrt]
  rfl

/-- On $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$, `subfieldIntegerSubring` coincides with
`subfieldIntegerSum`. -/
theorem subfieldIntegerSubring_toSubmodule_biquadraticSqrtTwoThree :
    (subfieldIntegerSubring BiquadraticSqrtTwoThree).toSubmodule =
      subfieldIntegerSum BiquadraticSqrtTwoThree :=
  exists_coords_and_subring_eq_sum.1

/-- On $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$, $[\mathcal{O}_K : R_{\mathrm{sub}}(K)] = 2$. -/
theorem cardQuot_subfieldIntegerSubring_biquadraticSqrtTwoThree :
    (subfieldIntegerSubring BiquadraticSqrtTwoThree).toSubmodule.cardQuot = 2 := by
  rw [subfieldIntegerSubring_toSubmodule_biquadraticSqrtTwoThree]
  exact cardQuot_subfieldIntegerSum_of_finrank_eq_four
    exponent_aut_biquadraticSqrtTwoThree_dvd_two finrank_adjoin_sqrt_two_three

/-- On $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$, $R_{\mathrm{sub}}(K) \neq \mathcal{O}_K$. -/
theorem subfieldIntegerSubring_biquadraticSqrtTwoThree_ne_top :
    subfieldIntegerSubring BiquadraticSqrtTwoThree ≠ ⊤ := fun htop ↦ by
  have hq := cardQuot_subfieldIntegerSubring_biquadraticSqrtTwoThree
  rw [htop, Algebra.top_toSubmodule, Submodule.cardQuot_top] at hq; omega

/-- The algebraic integer $\frac{\sqrt{2} + \sqrt{6}}{2} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2},
\sqrt{3})}$ (root of $X^4 - 4 X^2 + 1 = 0$), witnessing $[\mathcal{O}_K : \mathbb{Z}[\sqrt{2},
\sqrt{3}]] = 2$. -/
@[expose] noncomputable def halfSqrtTwoAddSqrtSix : 𝓞 BiquadraticSqrtTwoThree :=
  let αK : BiquadraticSqrtTwoThree := ⟨(Real.sqrt 2 + Real.sqrt 6) / 2,
    div_mem (add_mem (subset_adjoin ℚ _ (by simp))
      ((show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num) ▸
        mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp)))) (ofNat_mem _ 2)⟩
  ⟨αK, ⟨X ^ 4 - C 4 * X ^ 2 + 1,
    by simpa using (by monicity! : ((X ^ 4 - C (4 : ℤ) * X ^ 2) + C 1 : ℤ[X]).Monic), by
      apply Subtype.ext
      rw [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
        eq_intCast, Int.cast_ofNat]
      change ((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 4 -
        4 * ((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 2 + 1 = (0 : ℝ)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 2 = 2 + Real.sqrt 3 := by
        rw [show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num]
        linear_combination (1 / 4 : ℝ) * (1 + Real.sqrt 3) ^ 2 * h2 + (1 / 2 : ℝ) * h3
      linear_combination (((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 2 - 2 + Real.sqrt 3) * hsq + h3⟩⟩

/-- Definitional characterization of `halfSqrtTwoAddSqrtSix` via its coercion to
`BiquadraticSqrtTwoThree`. -/
theorem halfSqrtTwoAddSqrtSix_def :
    (halfSqrtTwoAddSqrtSix : BiquadraticSqrtTwoThree) =
      ⟨(Real.sqrt 2 + Real.sqrt 6) / 2, halfSqrtTwoAddSqrtSix.val.property⟩ := rfl

/-- Coercion of `halfSqrtTwoAddSqrtSix` to $\mathbb{R}$ equals $\frac{\sqrt{2} + \sqrt{6}}{2}$. -/
@[simp]
theorem coe_halfSqrtTwoAddSqrtSix :
    ((halfSqrtTwoAddSqrtSix : BiquadraticSqrtTwoThree) : ℝ) =
      (Real.sqrt 2 + Real.sqrt 6) / 2 := rfl

/-- **Explicit non-membership witness ( (c)).** The
algebraic integer $\frac{\sqrt{2} + \sqrt{6}}{2} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2}, \sqrt{3})}$
does not belong to $R_{\mathrm{sub}}(\mathbb{Q}(\sqrt{2}, \sqrt{3})) =
\mathbb{Z}[\sqrt{2}, \sqrt{3}]$. -/
theorem halfSqrtTwoAddSqrtSix_notMem_subfieldIntegerSubring :
    halfSqrtTwoAddSqrtSix ∉ subfieldIntegerSubring BiquadraticSqrtTwoThree := by
  intro hmem
  obtain ⟨a, b, c, d, hcoords⟩ := exists_coords_and_subring_eq_sum.2 _ hmem
  rw [coe_halfSqrtTwoAddSqrtSix] at hcoords
  obtain ⟨hs2, hs3, hs6⟩ := sqrt_two_three_six_mem
  obtain ⟨hnsq2, hnsq3, hnsq6⟩ := not_isSquare_two_three_six
  let r2 : BiquadraticSqrtTwoThree := ⟨Real.sqrt 2, hs2⟩
  let r3 : BiquadraticSqrtTwoThree := ⟨Real.sqrt 3, hs3⟩
  let r6 : BiquadraticSqrtTwoThree := ⟨Real.sqrt 6, hs6⟩
  have hmulK : (1 : BiquadraticSqrtTwoThree) + r3 =
      algebraMap ℚ BiquadraticSqrtTwoThree (2 * b : ℚ) + (a : ℚ) • r2 + (2 * d : ℚ) • r3 +
      (c : ℚ) • r6 := by
    apply Subtype.ext
    simp only [Algebra.smul_def, eq_ratCast]
    push_cast
    change (1 : ℝ) + Real.sqrt 3 =
      2 * (b : ℝ) + (a : ℝ) * Real.sqrt 2 + 2 * (d : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 6
    have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmulR := congrArg (· * Real.sqrt 2) hcoords
    rw [hs6_eq] at hmulR ⊢
    linear_combination hmulR - ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.sqrt 3 - (b : ℝ) -
      (d : ℝ) * Real.sqrt 3) * h2
  have htr0 : ∀ (m : ℤ) (rK : BiquadraticSqrtTwoThree),
      rK ^ 2 = algebraMap ℚ BiquadraticSqrtTwoThree m → ¬ IsSquare ((m : ℤ) : ℚ) →
      Algebra.trace ℚ BiquadraticSqrtTwoThree rK = 0 := fun _ _ hsq hnsq ↦
    NumberField.trace_eq_zero_of_sq_ratCast hsq fun ⟨q, hq⟩ ↦ hnsq ⟨q,
      FaithfulSMul.algebraMap_injective ℚ BiquadraticSqrtTwoThree
        (by rw [map_mul, hq, ← sq, hsq, map_intCast])⟩
  have htr_eq := congrArg (Algebra.trace ℚ BiquadraticSqrtTwoThree) hmulK
  rw [map_add, map_add, map_add, map_add, ← map_one (algebraMap ℚ BiquadraticSqrtTwoThree),
    Algebra.trace_algebraMap, Algebra.trace_algebraMap, finrank_adjoin_sqrt_two_three,
    LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    htr0 2 r2 (Subtype.ext (sq_sqrt_natCast 2)) hnsq2,
    htr0 3 r3 (Subtype.ext (sq_sqrt_natCast 3)) hnsq3,
    htr0 6 r6 (Subtype.ext (sq_sqrt_natCast 6)) hnsq6] at htr_eq
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at htr_eq
  have : (1 : ℤ) = 2 * b := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (b : ℚ))
  omega

end SharedRamificationWitness

end TauCeti.Multiquadratic
