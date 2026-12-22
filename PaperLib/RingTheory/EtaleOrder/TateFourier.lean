module

public import PaperLib.RingTheory.EtaleOrder.FiniteTateKernel
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Primitive Quotient Additive Characters and Discrete Tate Fourier Duality

For a nonarchimedean local field $F$ (and an extension $F / K$ with compatible valuations and
residue degree $f = [\kappa_F : \kappa_K]$) at congruence depth $D \ge 1$, this module establishes
Pontryagin existence and ideal-detection properties of primitive additive characters on
$\mathcal{O}_F / \mathfrak{m}_F^D$ together with the discrete Fourier duality identity for the
polynomial finite Tate kernel `EtaleOrder.finiteTateKernel`.

## Main declarations

- `IsNonarchimedeanLocalField.IsPrimitiveQuotientAddChar`,
  `IsNonarchimedeanLocalField.exists_isPrimitiveQuotientAddChar`,
  `IsNonarchimedeanLocalField.IsPrimitiveQuotientAddChar.ideal_le_pow_iff`: primitive additive
  characters on $\mathcal{O}_F / \mathfrak{m}_F^D$, existence via Pontryagin duality, and
  ideal-containment characterization.
- `EtaleOrder.sum_aeval_finiteTateKernel_mul_addChar`: finite Tate Fourier identity on
  $\mathcal{O}_F / \mathfrak{m}_F^D$.
- `IsNonarchimedeanLocalField.exists_isPrimitiveQuotientAddChar_padic_three_one`,
  `IsNonarchimedeanLocalField.not_isPrimitiveQuotientAddChar_zero`: concrete triadic and
  non-primitivity witnesses.

## Source correspondence

- `sec:tf-tate-fourier`: module overview of primitive additive characters and finite Fourier
  duality.
- `def:tf-primitive-add-char`: `IsNonarchimedeanLocalField.IsPrimitiveQuotientAddChar`,
  `IsNonarchimedeanLocalField.isPrimitiveQuotientAddChar_def`,
  `IsNonarchimedeanLocalField.isPrimitiveQuotientAddChar_iff`.
- `lem:tf-primitive-char-properties`:
  `IsNonarchimedeanLocalField.exists_isPrimitiveQuotientAddChar`,
  `IsNonarchimedeanLocalField.IsPrimitiveQuotientAddChar.ideal_le_pow_iff`,
  `IsNonarchimedeanLocalField.exists_isPrimitiveQuotientAddChar_padic_three_one`,
  `IsNonarchimedeanLocalField.not_isPrimitiveQuotientAddChar_zero`.
- `thm:tf-finite-tate-fourier`: `EtaleOrder.sum_aeval_finiteTateKernel_mul_addChar`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial
open scoped BigOperators

local instance instNeZeroMaximalIdealPowTF {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) : NeZero (𝓂[F] ^ D) :=
  ⟨pow_ne_zero D (IsDiscreteValuationRing.not_a_field 𝒪[F])⟩

namespace IsNonarchimedeanLocalField

section PrimitiveAddChar

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An additive character $\chi$ of $\mathcal{O}_F / \mathfrak{m}_F^D$ is primitive if it is
nontrivial on the socle ideal $\mathfrak{m}_F^{D - 1} / \mathfrak{m}_F^D$. -/
def IsPrimitiveQuotientAddChar (D : ℕ) (χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ) : Prop :=
  ∃ w ∈ (𝓂[F] ^ (D - 1)).map (Ideal.Quotient.mk (𝓂[F] ^ D)), χ w ≠ 1

variable {F}

/-- Explicit definition of `IsNonarchimedeanLocalField.IsPrimitiveQuotientAddChar`. -/
theorem isPrimitiveQuotientAddChar_def (D : ℕ) (χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ) :
    IsPrimitiveQuotientAddChar F D χ ↔
      ∃ w ∈ (𝓂[F] ^ (D - 1)).map (Ideal.Quotient.mk (𝓂[F] ^ D)), χ w ≠ 1 :=
  Iff.rfl

@[simp, grind =]
theorem isPrimitiveQuotientAddChar_iff (D : ℕ) (χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ) :
    IsPrimitiveQuotientAddChar F D χ ↔
      ∃ w ∈ (𝓂[F] ^ (D - 1)).map (Ideal.Quotient.mk (𝓂[F] ^ D)), χ w ≠ 1 :=
  Iff.rfl

/-- For $1 \le D$, there exists a primitive additive character of
$\mathcal{O}_F / \mathfrak{m}_F^D$. -/
theorem exists_isPrimitiveQuotientAddChar {D : ℕ} (hD : 1 ≤ D) :
    ∃ χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ, IsPrimitiveQuotientAddChar F D χ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let w : 𝒪[F] ⧸ 𝓂[F] ^ D := Ideal.Quotient.mk (𝓂[F] ^ D) (ϖ ^ (D - 1))
  have hϖ_mem : ϖ ∈ 𝓂[F] := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  have hw_mem : w ∈ (𝓂[F] ^ (D - 1)).map (Ideal.Quotient.mk (𝓂[F] ^ D)) :=
    Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hϖ_mem (D - 1))
  have hw_ne : w ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem,
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hϖ.addVal_pow]
    exact_mod_cast (show ¬ D ≤ D - 1 by omega)
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr hw_ne
  exact ⟨χ, w, hw_mem, hχ⟩

/-- For $1 \le D$ and a primitive additive character $\chi$ of $\mathcal{O}_F / \mathfrak{m}_F^D$,
an ideal $J \subseteq \mathcal{O}_F$ maps into $\ker \chi$ modulo $\mathfrak{m}_F^D$ if and only if
$J \le \mathfrak{m}_F^D$. -/
theorem IsPrimitiveQuotientAddChar.ideal_le_pow_iff {D : ℕ} (hD : 1 ≤ D)
    {χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ} (hχ : IsPrimitiveQuotientAddChar F D χ)
    (J : Ideal 𝒪[F]) :
    (∀ a ∈ J, χ (Ideal.Quotient.mk (𝓂[F] ^ D) a) = 1) ↔ J ≤ 𝓂[F] ^ D := by
  refine ⟨fun h ↦ ?_, fun hJ a ha ↦ ?_⟩
  · by_cases hJ0 : J = ⊥
    · simp [hJ0]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ0 hϖ
    rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] at hk
    by_contra hnotle
    have hklt : k < D := by
      by_contra hge
      exact hnotle (hk ▸ Ideal.pow_le_pow_right (by omega))
    have hleJ : 𝓂[F] ^ (D - 1) ≤ J := hk ▸ Ideal.pow_le_pow_right (by omega)
    obtain ⟨w, hw, hχw⟩ := hχ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (Nat.sub_le D 1))] at hw
    exact hχw (h b (hleJ hw))
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ha), χ.map_zero_eq_one]

/-- Character sum of $z \mapsto \chi(y z)$ over the ideal image
$\mathfrak{m}_F^m / \mathfrak{m}_F^D$ ($m \le D$) for a primitive additive character $\chi$. -/
private lemma sum_addChar_map_maximalIdeal_pow {D m : ℕ} (hD : 1 ≤ D) (hm : m ≤ D)
    {χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ} (hχ : IsPrimitiveQuotientAddChar F D χ)
    (y : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    ∑ z : ↥((𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D))), χ (y * z.val) =
      if D - quotientTruncVal F D y ≤ m then
        (Nat.card 𝓀[F] : ℂ) ^ (D - m)
      else 0 := by
  set M := (𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D))
  let ψ : AddChar ↥M ℂ :=
    { toFun := fun z ↦ χ (y * z.val)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun z₁ z₂ ↦ by
        rw [Submodule.coe_add, mul_add, χ.map_add_eq_mul] }
  have hsum : ∑ z : ↥M, χ (y * z.val) = if ψ = 0 then (Fintype.card ↥M : ℂ) else 0 :=
    AddChar.sum_eq_ite ψ
  have hcard : (Fintype.card ↥M : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ (D - m) := by
    rw [← Nat.card_eq_fintype_card, natCard_map_maximalIdeal_pow_quotient hm, Nat.cast_pow]
  rw [hsum, hcard]
  suffices htriv : ψ = 0 ↔ D - quotientTruncVal F D y ≤ m by
    by_cases hcond : D - quotientTruncVal F D y ≤ m <;> simp [htriv, hcond]
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hψ0 : ψ = 0 ↔ ∀ a ∈ Ideal.span {b} * 𝓂[F] ^ m,
      χ (Ideal.Quotient.mk (𝓂[F] ^ D) a) = 1 := by
    rw [DFunLike.ext_iff]
    constructor
    · intro h a ha
      refine Submodule.mul_induction_on ha (fun r hr c hc ↦ ?_) (fun u v hu hv ↦ ?_)
      · rw [Ideal.mem_span_singleton] at hr
        obtain ⟨d, rfl⟩ := hr
        have hcd : d * c ∈ 𝓂[F] ^ m := Ideal.mul_mem_left _ d hc
        have hz := h ⟨Ideal.Quotient.mk (𝓂[F] ^ D) (d * c), Ideal.mem_map_of_mem _ hcd⟩
        simpa [ψ, mul_assoc, mul_left_comm] using hz
      · rw [map_add, χ.map_add_eq_mul, hu, hv, mul_one]
    · intro h ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right hm)] at hz
      simpa [ψ, ← map_mul] using
        h (b * c) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) hz)
  rw [hψ0, hχ.ideal_le_pow_iff hD]
  by_cases hy0 : Ideal.Quotient.mk (𝓂[F] ^ D) b = 0
  · rw [hy0, quotientTruncVal_zero, Nat.sub_self]
    simp only [zero_le, iff_true]
    have hb : b ∈ 𝓂[F] ^ D := Ideal.Quotient.eq_zero_iff_mem.mp hy0
    exact (Ideal.mul_mono_left
      ((Ideal.span_singleton_le_iff_mem (𝓂[F] ^ D)).mpr hb)).trans Ideal.mul_le_left
  · set r := quotientTruncVal F D (Ideal.Quotient.mk (𝓂[F] ^ D) b)
    have hr_lt : r < D := quotientTruncVal_lt_iff_ne_zero.mpr hy0
    have hb_not_mem : b ∉ 𝓂[F] ^ D := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem]
    have hb_val_lt : IsDiscreteValuationRing.addVal 𝒪[F] b < (D : ℕ∞) := by
      by_contra hge
      exact hb_not_mem (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr
        (not_lt.mp hge))
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb_val_lt
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    have hϖ_mem : ϖ ∈ 𝓂[F] := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
    obtain ⟨k, u, hb_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    have hkr : k = r := by
      have hval : IsDiscreteValuationRing.addVal 𝒪[F] ((u : 𝒪[F]) * ϖ ^ k) = k :=
        IsDiscreteValuationRing.addVal_def' u hϖ k
      have htr : r = (IsDiscreteValuationRing.addVal 𝒪[F] b).toNat :=
        quotientTruncVal_mk_of_lt hb_val_lt
      rw [hb_eq, hval, ENat.toNat_natCast] at htr
      exact htr.symm
    have hspan : Ideal.span {b} = 𝓂[F] ^ r := by
      rw [hb_eq, hkr, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
        ← hϖ.maximalIdeal_eq]
    rw [hspan, ← pow_add]
    constructor
    · intro hle
      have hmem : ϖ ^ (r + m) ∈ 𝓂[F] ^ D :=
        hle (Ideal.pow_mem_pow hϖ_mem (r + m))
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
        hϖ.addVal_pow] at hmem
      have hle_nat : D ≤ r + m := by exact_mod_cast hmem
      omega
    · intro hle
      exact Ideal.pow_le_pow_right (by omega)

/-- Character sum of $z \mapsto \chi(y z)$ over the valuation shell
$\{z \mid \bar{v}_{F, D}(z) = m\}$ for $m < D - \bar{v}_{F, D}(y)$ and $y \ne 0$. -/
private lemma sum_addChar_quotientTruncVal_eq {D m : ℕ} (hD : 1 ≤ D)
    {χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ} (hχ : IsPrimitiveQuotientAddChar F D χ)
    {y : 𝒪[F] ⧸ 𝓂[F] ^ D} (hy0 : y ≠ 0) (hm_lt : m < D - quotientTruncVal F D y) :
    (∑ z ∈ Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m),
      χ (y * z)) =
    if m = D - quotientTruncVal F D y - 1 then
      -((Nat.card 𝓀[F] : ℂ) ^ quotientTruncVal F D y)
    else 0 := by
  classical
  set r := quotientTruncVal F D y
  have hr_lt : r < D := quotientTruncVal_lt_iff_ne_zero.mpr hy0
  set t := D - r
  have hmD : m + 1 ≤ D := by omega
  have hchar_f : ∀ k ≤ D,
      ∑ z ∈ Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ k ≤ quotientTruncVal F D z),
        χ (y * z) =
      if t ≤ k then (Nat.card 𝓀[F] : ℂ) ^ (D - k) else 0 := by
    intro k hk
    rw [← sum_addChar_map_maximalIdeal_pow hD hk hχ y]
    exact Finset.sum_subtype _
      (fun z ↦ by simp [mem_map_maximalIdeal_pow_iff_le_quotientTruncVal hk]) _
  set F₀ := Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ m ≤ quotientTruncVal F D z)
  set F₁ := Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ m + 1 ≤ quotientTruncVal F D z)
  set Feq := Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m)
  have hpart : F₀ = Feq ∪ F₁ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F₀, Feq, F₁]
    omega
  have hdisj_m : Disjoint Feq F₁ := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2
    omega
  have hsplit : ∑ z ∈ F₀, χ (y * z) = (∑ z ∈ Feq, χ (y * z)) + ∑ z ∈ F₁, χ (y * z) := by
    rw [hpart, Finset.sum_union hdisj_m]
  have h₀ : ∑ z ∈ F₀, χ (y * z) = 0 := by
    have hnot : ¬ t ≤ m := by omega
    simpa [hnot] using hchar_f m (by omega)
  rw [h₀, hchar_f (m + 1) hmD] at hsplit
  by_cases hmt : m = t - 1
  · have htm1 : t ≤ m + 1 := by omega
    simp only [hmt, ↓reduceIte]
    simp only [htm1, ↓reduceIte, show D - (m + 1) = r by omega] at hsplit
    linear_combination -hsplit
  · have htm1 : ¬ t ≤ m + 1 := by omega
    simp only [hmt, ↓reduceIte]
    simp only [htm1, ↓reduceIte, add_zero] at hsplit
    exact hsplit.symm

/-- When $D - \bar{v}_{F, D}(y) \le \bar{v}_{F, D}(z)$, a primitive character $\chi$ satisfies
$\chi(y z) = 1$. -/
private lemma addChar_mul_eq_one_of_sub_le {D : ℕ} (hD : 1 ≤ D)
    {χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ} (hχ : IsPrimitiveQuotientAddChar F D χ)
    {y z : 𝒪[F] ⧸ 𝓂[F] ^ D} (hz : D - quotientTruncVal F D y ≤ quotientTruncVal F D z) :
    χ (y * z) = 1 := by
  classical
  set t := D - quotientTruncVal F D y
  have ht_le : t ≤ D := Nat.sub_le D _
  let M_t := (𝓂[F] ^ t).map (Ideal.Quotient.mk (𝓂[F] ^ D))
  let ψ : AddChar ↥M_t ℂ :=
    { toFun := fun w ↦ χ (y * w.val)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun w₁ w₂ ↦ by rw [Submodule.coe_add, mul_add, χ.map_add_eq_mul] }
  have hQ0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have hψ0 : ψ = 0 := by
    by_contra hne
    have hzero : ∑ w : ↥M_t, ψ w = 0 := by rw [AddChar.sum_eq_ite]; simp [hne]
    have hnonzero : ∑ w : ↥M_t, ψ w = (Nat.card 𝓀[F] : ℂ) ^ (D - t) := by
      simpa [ψ, M_t, t] using sum_addChar_map_maximalIdeal_pow hD ht_le hχ y
    exact pow_ne_zero (D - t) hQ0 (hnonzero.symm.trans hzero)
  exact congr($hψ0 ⟨z, (mem_map_maximalIdeal_pow_iff_le_quotientTruncVal ht_le z).mpr hz⟩)

end PrimitiveAddChar

section CharBenchmarks

/-- Concrete primitive additive character witness on $\mathcal{O}_{\mathbb{Q}_3} /
\mathfrak{m}_{\mathbb{Q}_3}^1$. -/
theorem exists_isPrimitiveQuotientAddChar_padic_three_one :
    ∃ χ : AddChar (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]] ^ 1) ℂ, IsPrimitiveQuotientAddChar ℚ_[3] 1 χ :=
  exists_isPrimitiveQuotientAddChar (by decide : 1 ≤ 1)

/-- The trivial additive character $0$ is never primitive on $\mathcal{O}_F / \mathfrak{m}_F^D$. -/
theorem not_isPrimitiveQuotientAddChar_zero (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) :
    ¬ IsPrimitiveQuotientAddChar F D 0 := by
  rintro ⟨w, _, hw⟩
  exact hw (AddChar.zero_apply w)

end CharBenchmarks

end IsNonarchimedeanLocalField

namespace EtaleOrder

open IsNonarchimedeanLocalField

section FiniteTateFourier

variable {K F : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F]

/-- **Finite Tate Fourier Identity.** For $1 \le D$, any primitive additive character $\chi$ of
$\mathcal{O}_F / \mathfrak{m}_F^D$, any $y \in \mathcal{O}_F / \mathfrak{m}_F^D$, and any nonzero
$x \in \mathbb{C}^\times$,
$\sum_{z \in \mathcal{O}_F / \mathfrak{m}_F^D} K_{F/K, D}(z)(x) \chi(y z)
= (Q x^f)^D K_{F/K, D}(y)((q x)^{-1})$. -/
theorem sum_aeval_finiteTateKernel_mul_addChar {D : ℕ} (hD : 1 ≤ D)
    {χ : AddChar (𝒪[F] ⧸ 𝓂[F] ^ D) ℂ} (hχ : IsPrimitiveQuotientAddChar F D χ)
    (y : 𝒪[F] ⧸ 𝓂[F] ^ D) {x : ℂ} (hx : x ≠ 0) :
    ∑ z : 𝒪[F] ⧸ 𝓂[F] ^ D,
        Polynomial.aeval x (finiteTateKernel K F D z) * χ (y * z) =
      ((Nat.card 𝓀[F] : ℂ) * x ^ TauCeti.inertiaDegree K F) ^ D *
        Polynomial.aeval (((Nat.card 𝓀[K] : ℂ) * x)⁻¹) (finiteTateKernel K F D y) := by
  classical
  set f := TauCeti.inertiaDegree K F
  set q : ℂ := (Nat.card 𝓀[K] : ℂ)
  set Q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hQ0 : Q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have hQf : Q = q ^ f := by
    dsimp [Q, q, f]
    rw [TauCeti.natCard_residueField K F, Nat.cast_pow]
  have hsum_top : ∀ t ≤ D,
      ∑ z ∈ Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ t ≤ quotientTruncVal F D z),
        Polynomial.aeval x (finiteTateKernel K F D z) =
      (Q - 1) * Q ^ (D - 1) * x ^ (f * t) := by
    intro t ht
    have hsub : ∑ z ∈ Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ t ≤ quotientTruncVal F D z),
          Polynomial.aeval x (finiteTateKernel K F D z) =
        Polynomial.aeval x
          (∑ z : ↥((𝓂[F] ^ t).map (Ideal.Quotient.mk (𝓂[F] ^ D))),
            finiteTateKernel K F D z.val) := by
      rw [map_sum]
      refine Finset.sum_subtype _ (fun z ↦ ?_) _
      simp [mem_map_maximalIdeal_pow_iff_le_quotientTruncVal ht]
    rw [hsub, sum_finiteTateKernel_map_maximalIdeal_pow hD ht]
    simp [Q, f]
  by_cases hy0 : y = 0
  · subst hy0
    have hlhs : ∑ z : 𝒪[F] ⧸ 𝓂[F] ^ D,
          Polynomial.aeval x (finiteTateKernel K F D z) * χ (0 * z) =
        (Q - 1) * Q ^ (D - 1) := by
      have h1 : ∑ z : 𝒪[F] ⧸ 𝓂[F] ^ D,
            Polynomial.aeval x (finiteTateKernel K F D z) * χ (0 * z) =
          ∑ z ∈ Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ 0 ≤ quotientTruncVal F D z),
            Polynomial.aeval x (finiteTateKernel K F D z) := by
        simp
      rw [h1, hsum_top 0 (Nat.zero_le D), mul_zero, pow_zero, mul_one]
    have hrhs_eval : Polynomial.aeval ((q * x)⁻¹) (finiteTateKernel K F D 0) =
        ((Q - 1) * Q ^ (D - 1)) * ((q * x)⁻¹) ^ (f * D) := by
      rw [finiteTateKernel_zero, map_mul, aeval_C, eq_intCast, map_pow, aeval_X]
      push_cast
      rfl
    rw [hlhs, show ((Nat.card 𝓀[K] : ℂ) * x)⁻¹ = (q * x)⁻¹ from rfl, hrhs_eval]
    change (Q - 1) * Q ^ (D - 1) =
      (Q * x ^ f) ^ D * (((Q - 1) * Q ^ (D - 1)) * ((q * x)⁻¹) ^ (f * D))
    have hinv : ((q * x)⁻¹) ^ (f * D) = ((Q * x ^ f) ^ D)⁻¹ := by
      rw [hQf, inv_pow, mul_pow, pow_mul, pow_mul, ← mul_pow]
    have hQx_ne : (Q * x ^ f) ^ D ≠ 0 := pow_ne_zero D (mul_ne_zero hQ0 (pow_ne_zero f hx))
    rw [hinv, ← mul_assoc, mul_comm ((Q * x ^ f) ^ D), mul_assoc, mul_inv_cancel₀ hQx_ne, mul_one]
  · set r := quotientTruncVal F D y
    have hr_lt : r < D := quotientTruncVal_lt_iff_ne_zero.mpr hy0
    set t := D - r
    have ht_le : t ≤ D := Nat.sub_le D r
    have ht_pos : 1 ≤ t := by omega
    set S_low := Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z < t)
    set S_high := Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ t ≤ quotientTruncVal F D z)
    have huniv : (Finset.univ : Finset (𝒪[F] ⧸ 𝓂[F] ^ D)) = S_low ∪ S_high := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S_low, S_high]
      exact iff_of_true trivial (lt_or_ge (quotientTruncVal F D z) t)
    have hdisj : Disjoint S_low S_high := by
      rw [Finset.disjoint_filter]
      intro z _ h1 h2
      exact not_le_of_gt h1 h2
    have hhigh_sum : ∑ z ∈ S_high,
          Polynomial.aeval x (finiteTateKernel K F D z) * χ (y * z) =
        (Q - 1) * Q ^ (D - 1) * x ^ (f * t) := by
      rw [Finset.sum_congr rfl fun z hz ↦ by
        rw [addChar_mul_eq_one_of_sub_le hD hχ (Finset.mem_filter.mp hz).2, mul_one]]
      exact hsum_top t ht_le
    -- Fiber `S_low` by `quotientTruncVal F D z ∈ Finset.range t`.
    have hlow_sum : ∑ z ∈ S_low,
          Polynomial.aeval x (finiteTateKernel K F D z) * χ (y * z) =
        (1 - x ^ f) * Q ^ (t - 1) * x ^ (f * (t - 1)) * (-Q ^ r) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := quotientTruncVal F D) (t := Finset.range t)
        (fun z hz ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)]
      have hfiber_eq : ∀ m ∈ Finset.range t,
          (∑ z ∈ S_low.filter (fun z ↦ quotientTruncVal F D z = m),
            Polynomial.aeval x (finiteTateKernel K F D z) * χ (y * z)) =
          (1 - x ^ f) * Q ^ m * x ^ (f * m) *
            (if m = t - 1 then -Q ^ r else 0) := by
        intro m hm
        have hm_lt : m < t := Finset.mem_range.mp hm
        have hfilt : S_low.filter (fun z ↦ quotientTruncVal F D z = m) =
            Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_low]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm_lt, h⟩⟩
        rw [hfilt]
        have hconst : ∑ z ∈ Finset.univ.filter
              (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m),
              Polynomial.aeval x (finiteTateKernel K F D z) * χ (y * z) =
            ∑ z ∈ Finset.univ.filter (fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m),
              ((1 - x ^ f) * Q ^ m * x ^ (f * m)) * χ (y * z) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzm : quotientTruncVal F D z = m := (Finset.mem_filter.mp hz).2
          have hz0 : z ≠ 0 := quotientTruncVal_lt_iff_ne_zero.mp (hzm ▸ hm_lt.trans_le ht_le)
          rw [finiteTateKernel_of_ne_zero hz0, hzm]
          simp [Q, f]
        rw [hconst, ← Finset.mul_sum,
          IsNonarchimedeanLocalField.sum_addChar_quotientTruncVal_eq hD hχ hy0 hm_lt]
      rw [Finset.sum_congr rfl hfiber_eq]
      rw [Finset.sum_eq_single (t - 1)]
      · simp
      · intro m _ hne
        simp [hne]
      · intro hnotmem
        exact absurd (Finset.mem_range.mpr (by omega)) hnotmem
    have hrhs_y : Polynomial.aeval ((q * x)⁻¹) (finiteTateKernel K F D y) =
        (1 - ((q * x)⁻¹) ^ f) * Q ^ r * ((q * x)⁻¹) ^ (f * r) := by
      rw [finiteTateKernel_of_ne_zero hy0, map_mul, map_mul, map_sub, map_one, map_pow,
        aeval_C, eq_intCast, map_pow, aeval_X]
      push_cast
      rfl
    change ∑ z ∈ Finset.univ,
        Polynomial.aeval x (finiteTateKernel K F D z) * χ (y * z) =
      (Q * x ^ f) ^ D * Polynomial.aeval ((q * x)⁻¹) (finiteTateKernel K F D y)
    rw [huniv, Finset.sum_union hdisj, hlow_sum, hhigh_sum, hrhs_y]
    have hinv_f : ((q * x)⁻¹) ^ f = (Q * x ^ f)⁻¹ := by
      rw [hQf, inv_pow, mul_pow]
    have hinv_fr : ((q * x)⁻¹) ^ (f * r) = ((Q * x ^ f)⁻¹) ^ r := by
      rw [pow_mul, hinv_f]
    have hQx0 : Q * x ^ f ≠ 0 := mul_ne_zero hQ0 (pow_ne_zero f hx)
    have hsub_inv : (Q * x ^ f) * (1 - (Q * x ^ f)⁻¹) = Q * x ^ f - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hQx0]
    obtain ⟨k, hkD⟩ : ∃ k : ℕ, D = r + 1 + k := ⟨D - 1 - r, by omega⟩
    have htk : t = k + 1 := by omega
    rw [hinv_f, hinv_fr, htk, hkD, show r + 1 + k - 1 = r + k by omega, Nat.add_sub_cancel]
    calc (1 - x ^ f) * Q ^ k * x ^ (f * k) * -Q ^ r +
            (Q - 1) * Q ^ (r + k) * x ^ (f * (k + 1))
        = Q ^ (r + k) * x ^ (f * k) * (Q * x ^ f - 1) := by
          rw [pow_add Q r k, show f * (k + 1) = f * k + f by ring, pow_add x (f * k) f]
          ring
      _ = ((Q * x ^ f) ^ r * ((Q * x ^ f)⁻¹) ^ r) *
            (Q ^ (r + k) * x ^ (f * k) * ((Q * x ^ f) * (1 - (Q * x ^ f)⁻¹))) := by
          rw [hsub_inv, ← mul_pow, mul_inv_cancel₀ hQx0, one_pow, one_mul]
      _ = (Q * x ^ f) ^ (r + 1 + k) *
            ((1 - (Q * x ^ f)⁻¹) * Q ^ r * ((Q * x ^ f)⁻¹) ^ r) := by
          rw [pow_add Q r k, pow_add (Q * x ^ f) (r + 1) k, pow_succ (Q * x ^ f) r,
            mul_pow Q (x ^ f) k, ← pow_mul x f k]
          ring

end FiniteTateFourier

end EtaleOrder
