module

public import PaperLib.NumberTheory.Multiquadratic.IntegralBasis.Defs

import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant

/-!
# Explicit $\mathbb{Z}$-Bases and Trace-Pairing Discriminants of Subfield-Integer Lattices

For every quadratic number field $F / \mathbb{Q}$, this module constructs a canonical
half-discriminant integral generator $\omega_F = \frac{D_F + \sqrt{D_F}}{2} \in \mathcal{O}_F$
(`canonicalQuadraticGen`) and classifies all integral basis generators $\{1, \omega\}$ of
$\mathcal{O}_F$. For a multiquadratic number field $K / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$),
combining $\{1\}$ with any choice of quadratic basis generators $\{\omega_F\}_{F \in
\mathcal{Q}(K)}$ yields an explicit $\mathbb{Z}$-basis (`subfieldIntegerBasis`) of the
subfield-integer sum lattice $S(K) = \sum_{F \in \mathcal{Q}(K)} \mathcal{O}_F$ whose rational
trace-pairing discriminant equals $2^{2(n 2^{n-1} + 1 - 2^n)} \mathrm{discr}(K)$.

## Main declarations

- `TauCeti.Multiquadratic.subfieldIntegerLatticeExponent_eq_of_two_le`: algebraic rewrite
  $n 2^{n-1} + 1 - 2^n = (n - 2) 2^{n-1} + 1$ for $n \ge 2$.
- `TauCeti.Multiquadratic.exists_canonical_quadratic_basis`,
  `TauCeti.Multiquadratic.canonicalQuadraticGen`,
  `TauCeti.Multiquadratic.canonicalQuadraticGen_def`,
  `TauCeti.Multiquadratic.span_canonicalQuadraticGen`: canonical half-discriminant generators for
  arbitrary quadratic number fields and classification of integral basis generators.
- `TauCeti.Multiquadratic.subfieldIntegerBasisFamily`,
  `TauCeti.Multiquadratic.subfieldIntegerBasisFamily_def`,
  `TauCeti.Multiquadratic.subfieldIntegerBasisFamily_mem`,
  `TauCeti.Multiquadratic.span_subfieldIntegerBasisFamily`,
  `TauCeti.Multiquadratic.linearIndependent_subfieldIntegerBasisFamily`,
  `TauCeti.Multiquadratic.subfieldIntegerBasis`,
  `TauCeti.Multiquadratic.coe_subfieldIntegerBasis_apply`: explicit $\mathbb{Z}$-basis
  $\{1\} \cup \{\omega_F\}_{F \in \mathcal{Q}(K)}$ of $S(K)$.
- `TauCeti.Multiquadratic.discr_subfieldIntegerBasisFamily`,
  `TauCeti.Multiquadratic.discr_subfieldIntegerBasis`,
  `TauCeti.Multiquadratic.discr_subfieldIntegerBasis_eq_intCast`,
  `TauCeti.Multiquadratic.discr_subfieldIntegerBasis_of_two_le`: exact trace-pairing discriminant
  formulas for `subfieldIntegerBasis`.
-/

public section

open IntermediateField Module NumberField Polynomial
open scoped Matrix NumberField

namespace TauCeti.Multiquadratic

/-! ### Explicit $\mathbb{Z}$-basis $\{1\} \cup \{\omega_F\}$ and lattice discriminant
( (b)) -/

section ExplicitBasisAndDiscriminant

private lemma det_upper_triangular_option {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c ε : ι → ℚ) :
    (Matrix.of fun i j : Option ι ↦ match i, j with
      | none, none => (1 : ℚ) | none, some F => c F | some _, none => 0
      | some F, some F' => if F = F' then ε F else 0).det = ∏ F : ι, ε F := by
  have hM : (Matrix.of fun i j : Option ι ↦ match i, j with
      | none, none => (1 : ℚ) | none, some F => c F | some _, none => 0
      | some F, some F' => if F = F' then ε F else 0) =
      Matrix.reindex (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm
        (Matrix.fromBlocks (Matrix.diagonal ε) 0 (Matrix.of fun (_ : Unit) F ↦ c F)
          (1 : Matrix Unit Unit ℚ)) := by
    ext (_ | i) (_ | j) <;> simp [Equiv.optionEquivSumPUnit, Matrix.diagonal]
  rw [hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_diagonal]

/-- Algebraic simplification of the manifest natural exponent $n 2^{n-1} + 1 - 2^n$ into
$(n - 2) 2^{n-1} + 1$ for all $n \ge 2$. -/
theorem subfieldIntegerLatticeExponent_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    n * 2 ^ (n - 1) + 1 - 2 ^ n = (n - 2) * 2 ^ (n - 1) + 1 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  have hge : 2 * 2 ^ (n - 1) ≤ n * 2 ^ (n - 1) + 1 := by
    have := Nat.one_le_pow (n - 1) 2 (by omega); nlinarith
  rw [hpow]; zify [hn, hge]; ring

private lemma two_pow_lattice_exp_rat {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) ^ n * ((2 : ℚ) ^ n / 4) ^ (2 ^ n - 1) =
      (2 : ℚ) ^ (2 * (n * 2 ^ (n - 1) + 1 - 2 ^ n)) := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · norm_num
  · have h4 : (2 : ℚ) ^ n / 4 = (2 : ℚ) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]; norm_num
    rw [h4, ← pow_mul, ← pow_add, subfieldIntegerLatticeExponent_eq_of_two_le h2]; congr 1
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h1 : 1 ≤ 2 * 2 ^ (n - 1) := by have := Nat.one_le_pow (n - 1) 2 (by omega); omega
    have h2' : 2 ≤ n := h2
    rw [hpow]; zify [h2', h1]; ring

private lemma span_pair_one_eq_top_of_quad_gen {R : Type*} [CommRing R] {ω₀ ω_std : R} (k c d : ℤ)
    (hadj : Algebra.adjoin ℤ {ω_std} = ⊤) (hω_std : ω_std = ω₀ - k • (1 : R))
    (hsq : ω_std ^ 2 = c • ω_std + d • (1 : R)) :
    Submodule.span ℤ ({1, ω₀} : Set R) = ⊤ := by
  have h1 : (1 : R) ∈ Submodule.span ℤ ({1, ω₀} : Set R) := Submodule.subset_span (by simp)
  have hstd : ω_std ∈ Submodule.span ℤ ({1, ω₀} : Set R) :=
    hω_std ▸ sub_mem (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ h1)
  let S : Subalgebra ℤ R :=
    { carrier := {x | ∃ a b : ℤ, x = a • (1 : R) + b • ω_std}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * d, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * c, ?_⟩
        simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, mul_one] at hsq ⊢
        linear_combination (b₁ : R) * (b₂ : R) * hsq
      add_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
        ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; simp [add_smul]; abel⟩
      algebraMap_mem' := fun r ↦ ⟨r, 0, by simp⟩ }
  have hStop : (⊤ : Subalgebra ℤ R) ≤ S := hadj ▸ Algebra.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ⟨0, 1, by simp⟩)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, b, rfl⟩ := hStop (by trivial : z ∈ ⊤)
  exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hstd)

private lemma discr_not_one_of_finrank_eq_two {E : Type*} [Field E] [NumberField E]
    (hE : finrank ℚ E = 2) : NumberField.discr E ≠ 1 := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hE
  have hnsq := NumberField.not_isSquare_radicand hmin
  intro h1; rw [discr_eq_fundamentalDiscriminant hmin hgen hsf, fundamentalDiscriminant_def] at h1
  split_ifs at h1 with hm
  · subst h1; exact hnsq ⟨1, by norm_num⟩
  · omega

/-- **Canonical half-discriminant integer in any quadratic field.** Every quadratic number field
$F$ ($[F : \mathbb{Q}] = 2$) of fundamental discriminant $D_F = \mathrm{discr}(F)$ contains a
square root $\alpha \in F$ with $\alpha^2 = D_F$ and an algebraic integer $\omega_0 \in
\mathcal{O}_F$ coercing to $\frac{D_F + \alpha}{2}$ such that $\{1, \omega_0\}$ spans
$\mathcal{O}_F$ over $\mathbb{Z}$; moreover, any $\omega \in \mathcal{O}_F$ with
$\mathrm{span}_{\mathbb{Z}}\{1, \omega\} = \mathcal{O}_F$ satisfies $\omega = a + \varepsilon
\omega_0$ for some $a \in \mathbb{Z}$ and $\varepsilon \in \{1, -1\}$. -/
theorem exists_canonical_quadratic_basis {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) :
    ∃ (α : F) (ω₀ : 𝓞 F), α ^ 2 = (NumberField.discr F : F) ∧
      (ω₀ : F) = ((NumberField.discr F : F) + α) / 2 ∧
      Submodule.span ℤ ({1, ω₀} : Set (𝓞 F)) = ⊤ ∧
      ∀ ω : 𝓞 F, Submodule.span ℤ ({1, ω} : Set (𝓞 F)) = ⊤ →
        ∃ (a : ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
          (ω : F) = (a : F) + (ε : F) * (((NumberField.discr F : F) + α) / 2) := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hF
  have hD := discr_eq_fundamentalDiscriminant hmin hgen hsf
  have hθsq : (θ : F) ^ 2 = (d : F) := by rw [NumberField.coe_gen_sq hmin, eq_intCast]
  have hα_ω₀ : ∃ (α : F) (ω₀ : 𝓞 F), α ^ 2 = (NumberField.discr F : F) ∧
      (ω₀ : F) = ((NumberField.discr F : F) + α) / 2 ∧
      Submodule.span ℤ ({1, ω₀} : Set (𝓞 F)) = ⊤ := by
    by_cases hd4 : d % 4 = 1
    · have hD1 : NumberField.discr F = d :=
        hD.trans (fundamentalDiscriminant_of_mod_four_eq_one hd4)
      set k : ℤ := (d - 1) / 2
      set ω_std : 𝓞 F := NumberField.halfGen hmin hd4
      refine ⟨(θ : F), k • 1 + ω_std, by rw [hD1, hθsq], ?_, ?_⟩
      · have hkF : (2 : F) * (k : F) + 1 = (d : F) := by exact_mod_cast (by omega : 2 * k + 1 = d)
        rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_zsmul, map_one,
          ← RingOfIntegers.coe_eq_algebraMap, NumberField.coe_halfGen, hD1, zsmul_eq_mul, mul_one]
        linear_combination (1 / 2 : F) * hkF
      · refine span_pair_one_eq_top_of_quad_gen k 1 (-((1 - d) / 4))
          (NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4) (by abel) ?_
        have hm := minpoly.aeval ℤ ω_std
        rw [NumberField.minpoly_halfGen hmin hd4] at hm
        simp only [map_add, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
          one_smul, neg_smul] at hm ⊢
        linear_combination hm
    · have hD4 : NumberField.discr F = 4 * d :=
        hD.trans (fundamentalDiscriminant_of_mod_four_ne_one hd4)
      refine ⟨2 * (θ : F), (2 * d) • 1 + θ, by rw [hD4, mul_pow, hθsq]; push_cast; ring, ?_,
        span_pair_one_eq_top_of_quad_gen (2 * d) 0 d
          (NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4) (by abel)
          (by rw [NumberField.gen_sq hmin, Algebra.algebraMap_eq_smul_one, zero_smul, zero_add])⟩
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_zsmul, map_one,
        ← RingOfIntegers.coe_eq_algebraMap, hD4]
      push_cast [zsmul_eq_mul]; ring
  obtain ⟨α, ω₀, hαsq, hω₀_coe, hspan₀⟩ := hα_ω₀
  have hω₀_notMem : (ω₀ : F) ∉ (algebraMap ℚ F).range := fun ⟨q, hq⟩ ↦
    (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩).not_isSquare_rat
      (discr_not_one_of_finrank_eq_two hF)
      ⟨2 * q - NumberField.discr F, FaithfulSMul.algebraMap_injective ℚ F <| by
        have hαq : α = algebraMap ℚ F (2 * q - NumberField.discr F) := by
          rw [map_sub, map_mul, map_ofNat, map_intCast, hq, hω₀_coe]; ring
        rw [map_mul, ← sq, ← hαq, hαsq, map_intCast]⟩
  refine ⟨α, ω₀, hαsq, hω₀_coe, hspan₀, fun ω hspan ↦ ?_⟩
  obtain ⟨a, ε, hω_eq⟩ := Submodule.mem_span_pair.mp (hspan₀.symm ▸ Submodule.mem_top : ω ∈ _)
  obtain ⟨b, δ, hω₀_eq⟩ := Submodule.mem_span_pair.mp (hspan.symm ▸ Submodule.mem_top : ω₀ ∈ _)
  have hcomb : (b + δ * a : F) + (δ * ε - 1 : ℤ) * (ω₀ : F) = 0 := by
    have h0 : ((b + δ * a) : ℤ) • (1 : 𝓞 F) + ((δ * ε - 1) : ℤ) • ω₀ = 0 :=
      calc ((b + δ * a) : ℤ) • (1 : 𝓞 F) + ((δ * ε - 1) : ℤ) • ω₀
          = b • (1 : 𝓞 F) + δ • (a • (1 : 𝓞 F) + ε • ω₀) - ω₀ := by
              push_cast [zsmul_eq_mul]; ring
        _ = 0 := by rw [hω_eq, hω₀_eq, sub_self]
    simpa [zsmul_eq_mul, ← RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 F) F) h0
  have hε1 : δ * ε - 1 = 0 := by
    by_contra hne; refine hω₀_notMem ⟨-(b + δ * a : ℚ) / (δ * ε - 1 : ℚ), ?_⟩
    have hneF : ((δ * ε - 1 : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr hne
    rw [eq_ratCast]; push_cast; rw [div_eq_iff (by simpa using hneF)]
    push_cast at hcomb; linear_combination -hcomb
  refine ⟨a, ε, Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right δ (by omega)), ?_⟩
  simpa [zsmul_eq_mul, ← RingOfIntegers.coe_eq_algebraMap, hω₀_coe] using
    congrArg (algebraMap (𝓞 F) F) hω_eq.symm

/-- Selected canonical algebraic integer $\omega_F = \frac{D_F + \sqrt{D_F}}{2} \in \mathcal{O}_F$
such that $\{1, \omega_F\}$ spans $\mathcal{O}_F$ over $\mathbb{Z}$ for a quadratic field $F$. -/
@[expose] noncomputable def canonicalQuadraticGen {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) : 𝓞 F :=
  (exists_canonical_quadratic_basis hF).choose_spec.choose

/-- Definitional expansion of `canonicalQuadraticGen`. -/
theorem canonicalQuadraticGen_def {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    canonicalQuadraticGen hF = (exists_canonical_quadratic_basis hF).choose_spec.choose := rfl

/-- `{1, canonicalQuadraticGen hF}` spans $\mathcal{O}_F$ over $\mathbb{Z}$. -/
@[simp]
theorem span_canonicalQuadraticGen {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    Submodule.span ℤ ({1, canonicalQuadraticGen hF} : Set (𝓞 F)) = ⊤ :=
  (exists_canonical_quadratic_basis hF).choose_spec.choose_spec.2.2.1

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

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The $2^n$-element family $\{1\} \cup \{\omega_F\}_{F \in \mathcal{Q}(K)}$ in $\mathcal{O}_K$,
indexed by `Option {F // F ∈ quadraticSubfields ℚ K}`, mapping `none` to $1$ and `some F` to the
embedded generator $\omega_F \in \mathcal{O}_F \hookrightarrow \mathcal{O}_K$. -/
@[expose] noncomputable def subfieldIntegerBasisFamily
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val) :
    Option {F // F ∈ quadraticSubfields ℚ K} → 𝓞 K
  | none => 1
  | some F => RingOfIntegers.mapRingHom F.val.val.toRingHom (ω F)

/-- Definitional expansion of `subfieldIntegerBasisFamily`. -/
theorem subfieldIntegerBasisFamily_def (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (i : Option {F // F ∈ quadraticSubfields ℚ K}) :
    subfieldIntegerBasisFamily ω i =
      match i with | none => 1 | some F => RingOfIntegers.mapRingHom F.val.val.toRingHom (ω F) :=
  rfl

/-- Evaluation of `subfieldIntegerBasisFamily` at `none` yields `1`. -/
@[simp]
theorem subfieldIntegerBasisFamily_none (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val) :
    subfieldIntegerBasisFamily ω none = 1 := rfl

/-- Evaluation of `subfieldIntegerBasisFamily` at `some F` yields the embedded generator `ω F`. -/
@[simp]
theorem subfieldIntegerBasisFamily_some (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (F : {F // F ∈ quadraticSubfields ℚ K}) :
    subfieldIntegerBasisFamily ω (some F) =
        RingOfIntegers.mapRingHom F.val.val.toRingHom (ω F) := rfl

/-- Every vector of `subfieldIntegerBasisFamily ω` belongs to `subfieldIntegerSum K` whenever
`quadraticSubfields ℚ K` is nonempty (e.g. $n \ge 1$). -/
theorem subfieldIntegerBasisFamily_mem (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hne : (quadraticSubfields ℚ K).Nonempty) (i : Option {F // F ∈ quadraticSubfields ℚ K}) :
    subfieldIntegerBasisFamily ω i ∈ subfieldIntegerSum K := by
  cases i with
  | none =>
      obtain ⟨F₀, hF₀⟩ := hne
      simpa using mapRingHom_mem_subfieldIntegerSum hF₀ 1
  | some F => exact mapRingHom_mem_subfieldIntegerSum F.property (ω F)

/-- If $\{1, \omega_F\}$ spans $\mathcal{O}_F$ over $\mathbb{Z}$ for each $F \in \mathcal{Q}(K)$
and $\mathcal{Q}(K)$ is nonempty, then `subfieldIntegerBasisFamily ω` spans `subfieldIntegerSum K`
over $\mathbb{Z}$. -/
theorem span_subfieldIntegerBasisFamily (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤)
    (hne : (quadraticSubfields ℚ K).Nonempty) :
    Submodule.span ℤ (Set.range (subfieldIntegerBasisFamily ω)) = subfieldIntegerSum K := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact subfieldIntegerBasisFamily_mem ω hne i
  · refine iSup₂_le fun F hF ↦ ?_; rintro _ ⟨y, rfl⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hω ⟨F, hF⟩ ▸ Submodule.mem_top : y ∈ _)
    rw [show (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom.toLinearMap
        (a • 1 + b • ω ⟨F, hF⟩) = a • subfieldIntegerBasisFamily ω none +
          b • subfieldIntegerBasisFamily ω (some ⟨F, hF⟩) by simp [subfieldIntegerBasisFamily]]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨some ⟨F, hF⟩, rfl⟩))

/-- **Exact trace-pairing discriminant of `subfieldIntegerBasisFamily`
( (b)).** For any choice of generators $\omega_F \in
\mathcal{O}_F$ ($F \in \mathcal{Q}(K)$) such that $\{1, \omega_F\}$ spans $\mathcal{O}_F$ over
$\mathbb{Z}$, the rational trace-pairing discriminant of $\{1\} \cup \{\omega_F\}_{F \in
\mathcal{Q}(K)}$ in $K$ equals $2^{2(n 2^{n-1} + 1 - 2^n)} \mathrm{discr}(K)$. -/
theorem discr_subfieldIntegerBasisFamily (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤)
    [DecidableEq (Option {F // F ∈ quadraticSubfields ℚ K})] :
    Algebra.discr ℚ (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasisFamily ω i)) =
      (2 : ℚ) ^ (2 * (n * 2 ^ (n - 1) + 1 - 2 ^ n)) * (NumberField.discr K : ℚ) := by
  let ι := {F // F ∈ quadraticSubfields ℚ K}
  let _ : DecidableEq ι := Function.Injective.decidableEq (Option.some_injective ι)
  have hdegF : ∀ F : ι, finrank ℚ F.val = 2 :=
      fun F ↦ (mem_quadraticSubfields_iff F.val).mp F.property
  have hex : ∀ F : ι, ∃ (α : F.val) (c : ℚ) (ε : ℤ), α ^ 2 = (NumberField.discr F.val : F.val) ∧
      (ε = 1 ∨ ε = -1) ∧
      ((ω F : F.val) : K) =
          algebraMap ℚ K c + algebraMap ℚ K (ε : ℚ) * ((1 / 2 : ℚ) • (α : K)) := by
    intro F
    obtain ⟨α, _, hαsq, _, _, hrepr⟩ := exists_canonical_quadratic_basis (hdegF F)
    obtain ⟨a, ε, hε, hω_eq⟩ := hrepr (ω F) (hω F)
    refine ⟨α, (a : ℚ) + (ε : ℚ) * (NumberField.discr F.val : ℚ) / 2, ε, hαsq, hε, ?_⟩
    rw [show ((ω F : F.val) : K) = F.val.val (ω F : F.val) from rfl, hω_eq, Algebra.smul_def,
      eq_ratCast, eq_ratCast, eq_ratCast]
    simp only [map_add, map_mul, map_div₀, map_intCast, map_ofNat, IntermediateField.coe_val]
    push_cast; ring
  choose α c ε hαsq hε hω_repr using hex
  let B₀ : Option ι → K | none => 1 | some F => (1 / 2 : ℚ) • (α F : K)
  let P : Matrix (Option ι) (Option ι) ℚ := Matrix.of fun i j ↦
    match i, j with
    | none, none => 1 | none, some F => c F | some _, none => 0
    | some F, some F' => if F = F' then (ε F : ℚ) else 0
  have hB_eq : (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasisFamily ω i)) =
      Matrix.vecMul B₀ (P.map (algebraMap ℚ K)) := by
    funext j; cases j with
    | none => simp [B₀, P, Matrix.vecMul, dotProduct, Fintype.sum_option]
    | some F =>
        rw [subfieldIntegerBasisFamily_some, ← RingOfIntegers.coe_eq_algebraMap,
          RingOfIntegers.mapRingHom_apply]
        change ((ω F : F.val) : K) = ∑ i : Option ι, B₀ i * (P.map (algebraMap ℚ K)) i (some F)
        rw [Fintype.sum_option, Finset.sum_eq_single F (fun E _ hEF ↦ by simp [P, ite_eq_right hEF])
          (fun h ↦ absurd (Finset.mem_univ F) h)]
        simp only [B₀, P, Matrix.map_apply, Matrix.of_apply, ite_true, one_mul]
        rw [hω_repr F, mul_comm (B₀ (some F))]
  have hdetP_sq : P.det ^ 2 = 1 := by
    have hdet : P.det = ∏ F : ι, (ε F : ℚ) := by
      convert det_upper_triangular_option c (fun F ↦ (ε F : ℚ))
    rw [hdet, ← Finset.prod_pow]; refine Finset.prod_eq_one fun F _ ↦ ?_
    rcases hε F with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hB_eq, Algebra.discr_of_matrix_vecMul, hdetP_sq, one_mul, Algebra.discr_def]
  have htrace_B₀ : Algebra.traceMatrix ℚ B₀ = Matrix.diagonal (fun i : Option ι ↦
      Option.elim i ((2 : ℚ) ^ n) (fun F ↦ (2 : ℚ) ^ n / 4 * (NumberField.discr F.val : ℚ))) := by
    have htr0 : ∀ F : ι, Algebra.trace ℚ K (B₀ (some F)) = 0 := fun F ↦ by
      dsimp only [B₀]; rw [LinearMap.map_smul, NumberField.trace_eq_zero_of_sq_ratCast
        (r := (NumberField.discr F.val : ℚ)) (by simpa using congrArg F.val.val (hαsq F))
        (sqrt_discr_notMem_rat (hdegF F) (hαsq F)), smul_zero]
    ext (_ | F) (_ | F') <;> rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    · rw [Matrix.diagonal_apply_eq]; dsimp only [B₀, Option.elim]
      rw [mul_one, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, hdeg]; simp
    · rw [Matrix.diagonal_apply_ne _ (by simp)]; simpa [B₀] using htr0 F'
    · rw [Matrix.diagonal_apply_ne _ (by simp)]; simpa [B₀] using htr0 F
    · by_cases hFF' : F = F'
      · subst hFF'; rw [Matrix.diagonal_apply_eq]; dsimp only [B₀, Option.elim]
        rw [show ((1 / 2 : ℚ) • (α F : K)) * ((1 / 2 : ℚ) • (α F : K)) =
            algebraMap ℚ K ((NumberField.discr F.val : ℚ) / 4) by
          rw [Algebra.smul_def, mul_mul_mul_comm, ← sq, ← sq,
            show (α F : K) ^ 2 =
                _ by simpa using congrArg F.val.val (hαsq F), eq_ratCast, eq_ratCast]
          push_cast; ring, Algebra.trace_algebraMap, hdeg]
        push_cast [nsmul_eq_mul]; ring
      · rw [Matrix.diagonal_apply_ne _ ((Option.some_injective ι).ne_iff.mpr hFF')]; dsimp only [B₀]
        have hmul : ((1 / 2 : ℚ) • (α F : K)) * ((1 / 2 : ℚ) • (α F' : K)) =
            (1 / 4 : ℚ) • ((α F : K) * (α F' : K)) := by
          simp only [Algebra.smul_def, eq_ratCast]; push_cast; ring
        have hsq_prod : ((α F : K) * (α F' : K)) ^ 2 =
            algebraMap ℚ K ((NumberField.discr F.val * NumberField.discr F'.val : ℤ) : ℚ) := by
          rw [mul_pow, show (α F : K) ^ 2 = _ by simpa using congrArg F.val.val (hαsq F),
            show (α F' : K) ^ 2 = _ by simpa using congrArg F'.val.val (hαsq F'), eq_ratCast]
          push_cast; rfl
        rw [hmul, LinearMap.map_smul, NumberField.trace_eq_zero_of_sq_ratCast hsq_prod
          (mul_sqrt_discr_notMem_rat (hdegF F) (hdegF F') (Subtype.coe_ne_coe.mpr hFF')
            (hαsq F) (hαsq F')), smul_zero]
  rw [htrace_B₀, Matrix.det_diagonal, Fintype.prod_option]; dsimp only [Option.elim]
  have hprod : (∏ F : ι, ((2 : ℚ) ^ n / 4 * (NumberField.discr F.val : ℚ))) =
      ((2 : ℚ) ^ n / 4) ^ (2 ^ n - 1) * (NumberField.discr K : ℚ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      card_quadraticSubfields hexp, hdeg, discr_eq_prod_quadraticSubfields hexp, Int.cast_prod,
      ← Finset.prod_coe_sort (quadraticSubfields ℚ K)]
  rw [hprod, ← mul_assoc, two_pow_lattice_exp_rat hn]

/-- **$\mathbb{Z}$-linear independence of `subfieldIntegerBasisFamily`
( (b)).** -/
theorem linearIndependent_subfieldIntegerBasisFamily (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) =
        ⊤) :
    LinearIndependent ℤ (subfieldIntegerBasisFamily ω) := by
  classical
  have hdiscr_ne : Algebra.discr ℚ
      (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasisFamily ω i)) ≠ 0 := by
    rw [discr_subfieldIntegerBasisFamily hexp hdeg hn ω hω]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hliQ : LinearIndependent ℚ
      (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasisFamily ω i)) := by
    by_contra hnot; exact hdiscr_ne (Algebra.discr_zero_of_not_linearIndependent ℚ hnot)
  exact LinearIndependent.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
    (hliQ.restrict_scalars' ℤ)

/-- **Explicit $\mathbb{Z}$-basis $\{1\} \cup \{\omega_F\}_{F \in \mathcal{Q}(K)}$ of
`subfieldIntegerSum K` ( (b)).** -/
noncomputable def subfieldIntegerBasis (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) =
        ⊤) :
    Basis (Option {F // F ∈ quadraticSubfields ℚ K}) ℤ (subfieldIntegerSum K) :=
  (Basis.span (linearIndependent_subfieldIntegerBasisFamily hexp hdeg hn ω hω)).map
    (LinearEquiv.ofEq _ _
      (span_subfieldIntegerBasisFamily ω hω (Finset.card_pos.mp <| by
        have : 2 ≤ 2 ^ n := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
        rw [card_quadraticSubfields hexp, hdeg]; omega)))

/-- Coercing the $i$-th vector of `subfieldIntegerBasis` to $\mathcal{O}_K$ yields
`subfieldIntegerBasisFamily ω i`. -/
@[simp]
theorem coe_subfieldIntegerBasis_apply (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤)
    (i : Option {F // F ∈ quadraticSubfields ℚ K}) :
    (subfieldIntegerBasis hexp hdeg hn ω hω i : 𝓞 K) = subfieldIntegerBasisFamily ω i := by
  simp [subfieldIntegerBasis]

/-- **Trace-pairing discriminant of `subfieldIntegerBasis`
( (b)).** -/
theorem discr_subfieldIntegerBasis (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤)
    [DecidableEq (Option {F // F ∈ quadraticSubfields ℚ K})] :
    Algebra.discr ℚ (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasis hexp hdeg hn ω hω i : 𝓞 K)) =
      (2 : ℚ) ^ (2 * (n * 2 ^ (n - 1) + 1 - 2 ^ n)) * (NumberField.discr K : ℚ) := by
  simp_rw [coe_subfieldIntegerBasis_apply]
  exact discr_subfieldIntegerBasisFamily hexp hdeg hn ω hω

/-- Integer-cast formulation of `discr_subfieldIntegerBasis`. -/
theorem discr_subfieldIntegerBasis_eq_intCast (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤)
    [DecidableEq (Option {F // F ∈ quadraticSubfields ℚ K})] :
    Algebra.discr ℚ (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasis hexp hdeg hn ω hω i : 𝓞 K)) =
      ((2 ^ (2 * (n * 2 ^ (n - 1) + 1 - 2 ^ n)) * NumberField.discr K : ℤ) : ℚ) := by
  rw [discr_subfieldIntegerBasis hexp hdeg hn ω hω]; push_cast; rfl

/-- Specialization of `discr_subfieldIntegerBasis` to $n \ge 2$ with exponent
$(n - 2) 2^{n-1} + 1$. -/
theorem discr_subfieldIntegerBasis_of_two_le (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 2 ≤ n)
    (ω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, 𝓞 F.val)
    (hω : ∀ F : {F // F ∈ quadraticSubfields ℚ K}, Submodule.span ℤ ({1, ω F} : Set (𝓞 F.val)) = ⊤)
    [DecidableEq (Option {F // F ∈ quadraticSubfields ℚ K})] :
    Algebra.discr ℚ (fun i ↦ algebraMap (𝓞 K) K (subfieldIntegerBasis hexp hdeg
        (by omega) ω hω i : 𝓞 K)) =
      (2 : ℚ) ^ (2 * ((n - 2) * 2 ^ (n - 1) + 1)) * (NumberField.discr K : ℚ) := by
  rw [discr_subfieldIntegerBasis hexp hdeg (by omega) ω hω,
    subfieldIntegerLatticeExponent_eq_of_two_le hn]

end ExplicitBasisAndDiscriminant

end TauCeti.Multiquadratic
