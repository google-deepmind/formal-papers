module

public import PaperLib.RingTheory.Groebner.Schreyer.Defs

/-!
# Module Division Algorithm and Buchberger's S-Vector Criterion

Remainders on division in free polynomial modules `ι →₀ MvPolynomial σ R`
(`MonomialOrder.IsModuleRemainder`), module Gröbner bases (`MonomialOrder.IsModuleGroebnerBasis`),
the module division algorithm (`MonomialOrder.exists_isModuleRemainder`), submodule membership and
generation, and Buchberger's S-vector criterion for modules
(`MonomialOrder.isModuleGroebnerBasis_span_iff_isModuleRemainder_sVector_zero`).

## Main declarations

- `MonomialOrder.IsModuleRemainder`, `MonomialOrder.isModuleRemainder_iff`,
  `MonomialOrder.isModuleRemainder_iff_withBotDegree_smul_le`,
  `MonomialOrder.isModuleRemainder_zero_left_iff`, `MonomialOrder.exists_isModuleRemainder`:
  module division remainders and the division algorithm.
- `MonomialOrder.IsModuleGroebnerBasis`, `MonomialOrder.isModuleGroebnerBasis_iff`,
  `MonomialOrder.IsModuleGroebnerBasis.exists_moduleDegree_dvd`,
  `MonomialOrder.isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd`,
  `MonomialOrder.IsModuleGroebnerBasis.sub_mem_iff`,
  `MonomialOrder.IsModuleGroebnerBasis.remainder_eq_zero_iff_mem`,
  `MonomialOrder.IsModuleGroebnerBasis.isModuleRemainder_zero_iff_mem`,
  `MonomialOrder.IsModuleGroebnerBasis.submodule_eq_span`: module Gröbner basis API and submodule
  generation.
- `MonomialOrder.IsModuleGroebnerBasis.isModuleRemainder_sVector_zero`,
  `MonomialOrder.isModuleGroebnerBasis_span_of_isModuleRemainder_sVector_zero`,
  `MonomialOrder.isModuleGroebnerBasis_span_iff_isModuleRemainder_sVector_zero`: module
  Buchberger's S-vector criterion.
-/

@[expose] public section

namespace MonomialOrder

open MvPolynomial Finsupp Submodule

local macro "Poly" s:term:arg r:term:arg : term => `(MvPolynomial $s $r)

section ModuleGroebnerSemiring
variable {σ ι R Λ : Type*} [CommSemiring R] [LinearOrder Λ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ)

/-- Remainder `r` of `f` on module division by `B` with respect to `μ`. -/
def IsModuleRemainder (f : ι →₀ MvPolynomial σ R) (B : Set (ι →₀ MvPolynomial σ R)) (r : ι →₀
    MvPolynomial σ R) : Prop := (∃ g : B →₀ MvPolynomial σ R, f = linearCombination (MvPolynomial σ
    R) (fun b : B ↦ (b : ι →₀ MvPolynomial σ R)) g + r ∧ ∀ (b : B) (γ : σ →₀ ℕ), γ ∈ (g b).support
    → ∀ hb : (b : ι →₀ MvPolynomial σ R) ≠ 0, (μ ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2)
    : WithBot Λ) ≤ moduleWithBotDegree μ f) ∧ ∀ p ∈ moduleSupport r, ∀ b ∈ B, ∀ hb : b ≠ 0, ¬
    ((moduleDegree μ hb).2 = p.2 ∧ (moduleDegree μ hb).1 ≤ p.1)

/-- Module Gröbner basis `G` of `M ≤ ι →₀ MvPolynomial σ R` with respect to `μ`. -/
def IsModuleGroebnerBasis (G : Set (ι →₀ MvPolynomial σ R)) (M : Submodule (MvPolynomial σ R) (ι →₀
    MvPolynomial σ R)) : Prop := G ⊆ M ∧ span (MvPolynomial σ R) (moduleLeadingTerm μ '' (M : Set
    (ι →₀ MvPolynomial σ R))) = span (MvPolynomial σ R) (moduleLeadingTerm μ '' G)

variable {μ} {f r : ι →₀ MvPolynomial σ R} {B G : Set (ι →₀ MvPolynomial σ R)} {M : Submodule
    (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)}

/-- Characterization of `MonomialOrder.IsModuleRemainder` by its quotient-representation and
irreducibility conditions. -/
@[grind =] lemma isModuleRemainder_iff : IsModuleRemainder μ f B r ↔ (∃ g : B →₀ MvPolynomial
    σ R, f = linearCombination (MvPolynomial σ R) (fun b : B ↦ (b : ι →₀ MvPolynomial σ R)) g + r ∧
    ∀ (b : B) (γ : σ →₀ ℕ), γ ∈ (g b).support → ∀ hb : (b : ι →₀ MvPolynomial σ R) ≠ 0, (μ
    ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2) : WithBot Λ) ≤ moduleWithBotDegree μ f) ∧ ∀
    p ∈ moduleSupport r, ∀ b ∈ B, ∀ hb : b ≠ 0, ¬ ((moduleDegree μ hb).2 = p.2 ∧ (moduleDegree μ
    hb).1 ≤ p.1) := Iff.rfl

/-- Characterization of `MonomialOrder.IsModuleGroebnerBasis` via containment and equality of
leading-term submodules. -/
@[grind =] lemma isModuleGroebnerBasis_iff : IsModuleGroebnerBasis μ G M ↔ G ⊆ M ∧ span
    (MvPolynomial σ R) (moduleLeadingTerm μ '' (M : Set (ι →₀ MvPolynomial σ R))) = span
    (MvPolynomial σ R) (moduleLeadingTerm μ '' G) := Iff.rfl

/-- A module Gröbner basis `G` of `M` is contained in `M`. -/
lemma IsModuleGroebnerBasis.subset (h : IsModuleGroebnerBasis μ G M) : G ⊆ M := h.1

/-- The leading terms of a module Gröbner basis `G` of `M` span the leading-term submodule of `M`.
-/
lemma IsModuleGroebnerBasis.span_leadingTerm_image (h : IsModuleGroebnerBasis μ G M) : span
    (MvPolynomial σ R) (moduleLeadingTerm μ '' (M : Set (ι →₀ MvPolynomial σ R))) = span
    (MvPolynomial σ R) (moduleLeadingTerm μ '' G) := h.2

/-- Equivalence of `IsModuleRemainder` with `deg (g b • b) ≤ deg f` for unit leading coeffs. -/
theorem isModuleRemainder_iff_withBotDegree_smul_le (hμ : IsModuleMonomialOrder μ) (hB : ∀ b ∈ B, b
    ≠ 0 → IsUnit (moduleLeadingCoeff μ b)) : IsModuleRemainder μ f B r ↔ (∃ g : B →₀ MvPolynomial σ
    R, f = linearCombination (MvPolynomial σ R) (fun b : B ↦ (b : ι →₀ MvPolynomial σ R)) g + r ∧ ∀
    b : B, moduleWithBotDegree μ (g b • (b : ι →₀ MvPolynomial σ R)) ≤ moduleWithBotDegree μ f) ∧ ∀
    p ∈ moduleSupport r, ∀ b ∈ B, ∀ hb : b ≠ 0, ¬ ((moduleDegree μ hb).2 = p.2 ∧ (moduleDegree μ
    hb).1 ≤ p.1) := by
  refine and_congr_left fun _ ↦ exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun b ↦
    ?_
  by_cases hb : (b : ι →₀ Poly σ R) = 0; · simp [hb]
  · rw [moduleWithBotDegree_smul_eq_sup hμ (g b) hb (hB b b.property hb), Finset.sup_le_iff]
    exact ⟨fun h γ hγ ↦ h γ hγ hb, fun h γ hγ _ ↦ h γ hγ⟩

/-- The only remainder of `0` on module division by `B` is `0`. -/
@[simp] theorem isModuleRemainder_zero_left_iff : IsModuleRemainder μ 0 B r ↔ r = 0 := by
  refine ⟨fun ⟨⟨g, hg, hdeg⟩, _⟩ ↦ ?_, fun hr ↦ ⟨⟨0, by simp [hr], by simp⟩, by simp [hr]⟩⟩
  have hgb (b : B) : g b • (b : ι →₀ Poly σ R) = 0 := by
    by_cases hb : (b : ι →₀ Poly σ R) = 0; · simp [hb]
    · have hg0 : g b = 0 := by
        rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]; intro γ hγ
        have hbot := hdeg b γ hγ hb; rw [moduleWithBotDegree_zero] at hbot
        exact WithBot.coe_ne_bot (eq_bot_iff.2 hbot)
      simp [hg0]
  rw [linearCombination_apply, Finsupp.sum, Finset.sum_eq_zero fun b _ ↦ hgb b, zero_add] at hg
  exact hg.symm

private lemma exists_deg_dvd_of_mem_span_lt {p : ι →₀ Poly σ R} (hp : p ∈ span (Poly σ R)
    (moduleLeadingTerm μ '' G)) {q : (σ →₀ ℕ) × ι} (hq : q ∈ moduleSupport p) : ∃ g ∈ G, ∃ hg : g ≠
    0, (moduleDegree μ hg).2 = q.2 ∧ (moduleDegree μ hg).1 ≤ q.1 := by
  classical
  induction hp using span_induction generalizing q with
  | mem x hx =>
    obtain ⟨g, hgG, rfl⟩ := hx; by_cases hg0 : g = 0
    · simp [hg0] at hq
    · rw [moduleSupport_moduleLeadingTerm hg0, Finset.mem_singleton] at hq
      exact ⟨g, hgG, hg0, hq ▸ rfl, hq ▸ le_rfl⟩
  | zero => simp at hq
  | add _ _ _ _ hx hy => exact (mem_moduleSupport_add hq).elim hx hy
  | smul a x _ hx =>
    rw [mem_moduleSupport_iff, moduleCoeff_def, smul_apply, smul_eq_mul, coeff_mul] at hq
    obtain ⟨de, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at hde
    have hx_mem : (de.2, q.2) ∈ moduleSupport x := mem_moduleSupport_iff.2 (right_ne_zero_of_mul
      hne)
    obtain ⟨g, hgG, hg0, hu, hα⟩ := hx hx_mem
    exact ⟨g, hgG, hg0, hu, hα.trans (hde ▸ le_add_left le_rfl)⟩

private lemma coeff_mem_span_lc {p : ι →₀ Poly σ R} (hp : p ∈ span (Poly σ R) (moduleLeadingTerm μ
    '' G)) (D : (σ →₀ ℕ) × ι) : moduleCoeff p D ∈ Ideal.span (moduleLeadingCoeff μ '' {g ∈ G | ∃ hg
    : g ≠ 0, (moduleDegree μ hg).2 = D.2 ∧ (moduleDegree μ hg).1 ≤ D.1}) := by
  classical
  induction hp using span_induction generalizing D with
  | mem x hx =>
    obtain ⟨g, hgG, rfl⟩ := hx; by_cases hg0 : g = 0
    · simp [hg0]
    · by_cases heq : moduleDegree μ hg0 = D
      · subst heq; rw [moduleLeadingTerm_of_ne_zero hg0, moduleCoeff_moduleMonomial_same]
        exact Ideal.subset_span ⟨g, ⟨hgG, hg0, rfl, le_rfl⟩, rfl⟩
      · rw [moduleLeadingTerm_of_ne_zero hg0, moduleCoeff_moduleMonomial_of_ne heq]
        exact zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [moduleCoeff_add] using add_mem (hx D) (hy D)
  | smul a x _ hx =>
    rw [moduleCoeff_def, smul_apply, smul_eq_mul, coeff_mul]
    refine Submodule.sum_mem _ fun de hde ↦ Ideal.mul_mem_left _ _ <| Ideal.span_mono
      (Set.image_mono ?_) (hx (de.2, D.2))
    rw [Finset.mem_antidiagonal] at hde
    exact fun g ⟨hgG, hg0, hu, hα⟩ ↦ ⟨hgG, hg0, hu, hα.trans (hde ▸ le_add_left le_rfl)⟩

/-- Every nonzero vector in `M` has its leading monomial divisible by that of some `g ∈ G`. -/
theorem IsModuleGroebnerBasis.exists_moduleDegree_dvd (h : IsModuleGroebnerBasis μ G M) {p : ι →₀
    MvPolynomial σ R} (hp : p ∈ M) (hp0 : p ≠ 0) : ∃ g ∈ G, ∃ hg : g ≠ 0, (moduleDegree μ hg).2 =
    (moduleDegree μ hp0).2 ∧ (moduleDegree μ hg).1 ≤ (moduleDegree μ hp0).1 := by
  have hmem : moduleLeadingTerm μ p ∈ span (Poly σ R) (moduleLeadingTerm μ '' G) :=
    h.span_leadingTerm_image ▸ subset_span ⟨p, hp, rfl⟩
  exact exists_deg_dvd_of_mem_span_lt hmem
    (by rw [moduleSupport_moduleLeadingTerm hp0]; exact Finset.mem_singleton_self _)

/-- Divisibility characterization of module Gröbner bases with unit leading coefficients. -/
theorem isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd (hG : ∀ g ∈ G, g ≠ 0 → IsUnit
    (moduleLeadingCoeff μ g)) : IsModuleGroebnerBasis μ G M ↔ G ⊆ M ∧ ∀ p ∈ M, ∀ hp : p ≠ 0, ∃ g ∈
    G, ∃ hg : g ≠ 0, (moduleDegree μ hg).2 = (moduleDegree μ hp).2 ∧ (moduleDegree μ hg).1 ≤
    (moduleDegree μ hp).1 := by
  refine ⟨fun h ↦ ⟨h.subset, fun p hp hp0 ↦ h.exists_moduleDegree_dvd hp hp0⟩, fun ⟨hGM, hdvd⟩ ↦
    ⟨hGM, le_antisymm ?_ (span_mono (Set.image_mono hGM))⟩⟩
  rw [span_le, Set.image_subset_iff]; rintro p hp; rcases eq_or_ne p 0 with rfl | hp0; · simp
  obtain ⟨g, hgG, hg0, hu, hα⟩ := hdvd p hp hp0; have hunit := hG g hgG hg0
  have hlt : moduleLeadingTerm μ p = monomial ((moduleDegree μ hp0).1 - (moduleDegree μ hg0).1)
    (moduleLeadingCoeff μ p * ((hunit.unit⁻¹ : Rˣ) : R)) • moduleLeadingTerm μ g := by
    rw [moduleLeadingTerm_of_ne_zero hp0, moduleLeadingTerm_of_ne_zero hg0,
      monomial_smul_moduleMonomial, add_tsub_cancel_of_le hα, hu, mul_assoc, IsUnit.val_inv_mul,
      mul_one]
  rw [Set.mem_preimage, SetLike.mem_coe, hlt]; exact smul_mem _ _ (subset_span ⟨g, hgG, rfl⟩)
end ModuleGroebnerSemiring

section ModuleGroebnerRing
variable {σ ι R Λ : Type*} [CommRing R] [LinearOrder Λ] {μ : ((σ →₀ ℕ) × ι) ≃ Λ} {f f₁ f₂ r r₁ r₂ :
    ι →₀ MvPolynomial σ R} {B G : Set (ι →₀ MvPolynomial σ R)} {M : Submodule (MvPolynomial σ R) (ι
    →₀ MvPolynomial σ R)}

private lemma smul_as_sum (q : Poly σ R) (b : ι →₀ Poly σ R) : q • b = ∑ γ ∈ q.support, monomial γ
    (q.coeff γ) • b := by conv_lhs => rw [q.as_sum]; rw [Finset.sum_smul]

private lemma monomial_smul_sub_eq_sVector {γ : σ →₀ ℕ} {b b₀ : ι →₀ Poly σ R} (hb : b ≠ 0) (hb₀ :
    b₀ ≠ 0) (hu : (moduleDegree μ hb).2 = (moduleDegree μ hb₀).2) (hb₀_le : (moduleDegree μ hb₀).1
    ≤ γ + (moduleDegree μ hb).1) (u₀ : Rˣ) (hu₀ : (u₀ : R) = moduleLeadingCoeff μ b₀) : monomial γ
    (1 : R) • b - moduleLeadingCoeff μ b • (monomial (γ + (moduleDegree μ hb).1 - (moduleDegree μ
    hb₀).1) ((u₀⁻¹ : Rˣ) : R) • b₀) = monomial (γ + (moduleDegree μ hb).1 - ((moduleDegree μ hb).1
    ⊔ (moduleDegree μ hb₀).1)) ((u₀⁻¹ : Rˣ) : R) • moduleSVector μ b b₀ := by
  have e₁ : γ + (moduleDegree μ hb).1 - ((moduleDegree μ hb).1 ⊔ (moduleDegree μ hb₀).1) +
    ((moduleDegree μ hb₀).1 - (moduleDegree μ hb).1) = γ := by
    ext x; have hx := hb₀_le x
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.sup_apply] at hx ⊢; omega
  have e₂ : γ + (moduleDegree μ hb).1 - ((moduleDegree μ hb).1 ⊔ (moduleDegree μ hb₀).1) +
    ((moduleDegree μ hb).1 - (moduleDegree μ hb₀).1) = γ + (moduleDegree μ hb).1 - (moduleDegree μ
    hb₀).1 := by
    ext x; have hx := hb₀_le x
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.sup_apply] at hx ⊢; omega
  have hc : ((u₀⁻¹ : Rˣ) : R) * moduleLeadingCoeff μ b₀ = 1 := by rw [← hu₀, Units.inv_mul]
  have hsmul : moduleLeadingCoeff μ b • (monomial (γ + (moduleDegree μ hb).1 - (moduleDegree μ
    hb₀).1) ((u₀⁻¹ : Rˣ) : R) • b₀) = monomial (γ + (moduleDegree μ hb).1 - (moduleDegree μ hb₀).1)
    (((u₀⁻¹ : Rˣ) : R) * moduleLeadingCoeff μ b) • b₀ := by
    rw [← smul_assoc, smul_monomial, smul_eq_mul, mul_comm]
  rw [moduleSVector_of_eq hb hb₀ hu, smul_sub, ← mul_smul, ← mul_smul, monomial_mul_monomial,
    monomial_mul_monomial, e₁, e₂, hc, hsmul]

/-- If `r` is a module remainder of `f` modulo `B`, then `f - r` lies in the submodule spanned by
`B`. -/
lemma IsModuleRemainder.sub_mem_span (h : IsModuleRemainder μ f B r) : f - r ∈ span (MvPolynomial σ
    R) B := by
  obtain ⟨g, hf, -⟩ := h.1; rw [hf, add_sub_cancel_right, linearCombination_apply]
  exact Submodule.sum_mem _ fun b _ ↦ smul_mem _ _ (subset_span b.property)

/-- **Module division algorithm** for divisors with unit leading coefficients. -/
theorem exists_isModuleRemainder [WellFoundedLT Λ] (hμ : IsModuleMonomialOrder μ) (hB : ∀ b ∈ B, b
    ≠ 0 → IsUnit (moduleLeadingCoeff μ b)) (f : ι →₀ MvPolynomial σ R) : ∃ r, IsModuleRemainder μ f
    B r := by
  classical
  induction hd : moduleWithBotDegree μ f using WellFoundedLT.induction generalizing f with
  | ind d ih =>
  subst hd
  rcases eq_or_ne f 0 with rfl | hf0; · exact ⟨0, isModuleRemainder_zero_left_iff.2 rfl⟩
  by_cases hred : ∃ b ∈ B, ∃ hb : b ≠ 0, (moduleDegree μ hb).2 = (moduleDegree μ hf0).2 ∧
    (moduleDegree μ hb).1 ≤ (moduleDegree μ hf0).1
  · obtain ⟨b, hbB, hb0, hu, hα⟩ := hred; let u_b := (hB b hbB hb0).unit
    let γ := (moduleDegree μ hf0).1 - (moduleDegree μ hb0).1
    let c : R := ((u_b⁻¹ : Rˣ) : R) * moduleLeadingCoeff μ f
    let q := monomial γ c • b
    have hp_eq : ((moduleDegree μ hb0).1 + γ, (moduleDegree μ hb0).2) = moduleDegree μ hf0 :=
      Prod.ext (add_tsub_cancel_of_le hα) hu
    have hq_deg : moduleWithBotDegree μ q ≤ moduleWithBotDegree μ f :=
      (moduleWithBotDegree_monomial_smul_le hμ γ c hb0).trans_eq
        (by rw [hp_eq, coe_apply_moduleDegree])
    have hq_coeff : moduleCoeff q (moduleDegree μ hf0) = moduleLeadingCoeff μ f := by
      rw [← hp_eq, moduleCoeff_monomial_smul_add, ← moduleLeadingCoeff_of_ne_zero hb0]
      change ((u_b⁻¹ : Rˣ) : R) * moduleLeadingCoeff μ f * moduleLeadingCoeff μ b = _
      rw [mul_right_comm, (hB b hbB hb0).val_inv_mul, one_mul]
    have hlt := moduleWithBotDegree_sub_lt hf0 hq_deg hq_coeff
    obtain ⟨r', ⟨g', hg', hdeg'⟩, hr'⟩ := ih _ hlt (f - q) rfl
    refine ⟨r', ⟨g' + single ⟨b, hbB⟩ (monomial γ c), ?_, ?_⟩, hr'⟩
    · rw [map_add, linearCombination_single, add_right_comm, ← hg', sub_add_cancel]
    · intro b₁ δ hδ hb₁
      rcases Finset.mem_union.1 (MvPolynomial.support_add hδ) with hδ' | hδ'
      · exact (hdeg' b₁ δ hδ' hb₁).trans hlt.le
      · rw [single_apply] at hδ'; split_ifs at hδ' with heq
        · subst heq; rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hδ'), hp_eq,
            coe_apply_moduleDegree]
        · simp at hδ'
  · push Not at hred
    have hlt := moduleWithBotDegree_sub_lt (μ := μ) hf0 (moduleWithBotDegree_moduleLeadingTerm (μ
      := μ) f).le
      (by rw [moduleLeadingTerm_of_ne_zero (μ := μ) hf0, moduleCoeff_moduleMonomial_same])
    obtain ⟨r', ⟨g', hg', hdeg'⟩, hr'⟩ := ih _ hlt (f - moduleLeadingTerm μ f) rfl
    refine ⟨r' + moduleLeadingTerm μ f, ⟨g', by rw [← add_assoc, ← hg', sub_add_cancel],
      fun b₁ δ hδ hb₁ ↦ (hdeg' b₁ δ hδ hb₁).trans hlt.le⟩, fun p hp b hbB hb0 ↦ ?_⟩
    rcases mem_moduleSupport_add hp with hp' | hp'
    · exact hr' p hp' b hbB hb0
    · rw [moduleSupport_moduleLeadingTerm hf0, Finset.mem_singleton] at hp'; subst hp'
      exact fun ⟨hu, hα⟩ ↦ hred b hbB hb0 hu hα

/-- Two vectors differ by an element of `M` iff their remainders modulo a Gröbner basis agree. -/
theorem IsModuleGroebnerBasis.sub_mem_iff (h : IsModuleGroebnerBasis μ G M) (h₁ : IsModuleRemainder
    μ f₁ G r₁) (h₂ : IsModuleRemainder μ f₂ G r₂) : f₁ - f₂ ∈ M ↔ r₁ = r₂ := by
  have hdiff : f₁ - f₂ - (r₁ - r₂) ∈ M := by
    have hspan := (span_le.2 h.subset) (sub_mem h₁.sub_mem_span h₂.sub_mem_span)
    rwa [sub_sub_sub_comm] at hspan
  rw [← sub_add_cancel (f₁ - f₂) (r₁ - r₂), M.add_mem_iff_right hdiff]
  refine ⟨fun hr ↦ by_contra fun hne ↦ ?_, fun hr ↦ by simp [hr]⟩
  have hne' : r₁ - r₂ ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨g, hgG, hg0, hu, hα⟩ := h.exists_moduleDegree_dvd hr hne'
  rcases mem_moduleSupport_sub (moduleDegree_mem_moduleSupport (μ := μ) hne') with hc | hc
  · exact h₁.2 _ hc g hgG hg0 ⟨hu, hα⟩
  · exact h₂.2 _ hc g hgG hg0 ⟨hu, hα⟩

/-- A remainder modulo a module Gröbner basis `G` of `M` vanishes if and only if `f ∈ M`. -/
theorem IsModuleGroebnerBasis.remainder_eq_zero_iff_mem (h : IsModuleGroebnerBasis μ G M) (hr :
    IsModuleRemainder μ f G r) : r = 0 ↔ f ∈ M := by
  simpa using (h.sub_mem_iff hr (isModuleRemainder_zero_left_iff.2 rfl)).symm

private def bddModSpan (μ : ((σ →₀ ℕ) × ι) ≃ Λ) (B : Set (ι →₀ Poly σ R))
    (d : WithBot Λ) : Submodule R (ι →₀ Poly σ R) where
  carrier := {p | ∃ g : B →₀ Poly σ R, p = linearCombination (Poly σ R) (fun b : B ↦ (b : ι →₀ Poly
    σ R)) g ∧ ∀ (b : B) (γ : σ →₀ ℕ), γ ∈ (g b).support → ∀ hb : (b : ι →₀ Poly σ R) ≠ 0, (μ
    ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2) : WithBot Λ) ≤ d}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    classical
    rintro _ _ ⟨g, rfl, hg⟩ ⟨g', rfl, hg'⟩
    exact ⟨g + g', by rw [map_add], fun b γ hγ hb ↦ (Finset.mem_union.1
      (MvPolynomial.support_add hγ)).elim (fun h ↦ hg b γ h hb) (fun h ↦ hg' b γ h hb)⟩
  smul_mem' := by
    classical
    rintro r _ ⟨g, rfl, hg⟩
    exact ⟨r • g, by rw [LinearMap.map_smul_of_tower], fun b γ hγ hb ↦
      hg b γ (MvPolynomial.support_smul hγ) hb⟩

private def lcoeffModule (D : (σ →₀ ℕ) × ι) : (ι →₀ Poly σ R) →ₗ[R] R where
  toFun p := moduleCoeff p D; map_add' f g := moduleCoeff_add f g D
  map_smul' r f := moduleCoeff_smul_ring r f D

private lemma span_lc_le_bddModSpan (D : (σ →₀ ℕ) × ι) : Ideal.span (moduleLeadingCoeff μ '' {g ∈ G
    | ∃ hg : g ≠ 0, (moduleDegree μ hg).2 = D.2 ∧ (moduleDegree μ hg).1 ≤ D.1}) ≤ (bddModSpan μ G
      (μ D : WithBot
    Λ)).map (lcoeffModule D) := by
  classical
  rw [Ideal.span_le]; rintro _ ⟨g, ⟨hgG, hg0, hu, hα⟩, rfl⟩
  let γ := D.1 - (moduleDegree μ hg0).1; refine ⟨monomial γ (1 : R) • g,
    ⟨single ⟨g, hgG⟩ (monomial γ (1 : R)), by simp, fun b δ hδ hb ↦ ?_⟩, ?_⟩
  · rw [single_apply] at hδ; split_ifs at hδ with heq
    · subst heq; have hδ_eq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hδ)
      rw [show ((moduleDegree μ hb).1 + δ, (moduleDegree μ hb).2) = D from Prod.ext (hδ_eq ▸
        add_tsub_cancel_of_le hα) hu]
    · simp at hδ
  · have hD : D = ((moduleDegree μ hg0).1 + γ, (moduleDegree μ hg0).2) := Prod.ext
      (add_tsub_cancel_of_le hα).symm hu.symm; change moduleCoeff (monomial γ (1 : R) • g) D =
      moduleLeadingCoeff μ g
    conv_lhs => rw [hD]
    rw [moduleCoeff_monomial_smul_add, one_mul, ← moduleLeadingCoeff_of_ne_zero hg0]

private lemma IsModuleGroebnerBasis.mem_bddModSpan [WellFoundedLT Λ] (hμ : IsModuleMonomialOrder μ)
    (h : IsModuleGroebnerBasis μ G M) (hf : f ∈ M) : f ∈ bddModSpan μ G (moduleWithBotDegree μ f)
    := by
  classical
  induction hd : moduleWithBotDegree μ f using WellFoundedLT.induction generalizing f with
  | ind d ih =>
  subst hd
  rcases eq_or_ne f 0 with rfl | hf0; · exact zero_mem _
  have hlt_mem : moduleLeadingTerm μ f ∈ span (Poly σ R) (moduleLeadingTerm μ '' G) :=
    h.span_leadingTerm_image ▸ subset_span
    ⟨f, hf, rfl⟩; have hc := coeff_mem_span_lc hlt_mem (moduleDegree μ hf0)
  rw [moduleLeadingTerm_of_ne_zero hf0, moduleCoeff_moduleMonomial_same] at hc
  obtain ⟨q, hq, hqf⟩ := span_lc_le_bddModSpan (moduleDegree μ hf0) hc
  rw [coe_apply_moduleDegree hf0] at hq
  have hq_deg : moduleWithBotDegree μ q ≤ moduleWithBotDegree μ f := by
    obtain ⟨g, rfl, hg⟩ := hq; rw [linearCombination_apply, Finsupp.sum]
    refine (moduleWithBotDegree_sum_le g.support _).trans (Finset.sup_le fun b _ ↦ ?_)
    by_cases hb : (b : ι →₀ Poly σ R) = 0; · simp [hb]
    rw [smul_as_sum (g b) (b : ι →₀ Poly σ R)]
    exact (moduleWithBotDegree_sum_le _ _).trans (Finset.sup_le fun γ hγ ↦
      (moduleWithBotDegree_monomial_smul_le hμ γ _ hb).trans (hg b γ hγ hb))
  have hdeg := moduleWithBotDegree_sub_lt hf0 hq_deg hqf
  have hqM : q ∈ M := by
    obtain ⟨g, rfl, -⟩ := hq
    exact (span_le.2 h.subset) ((mem_span_iff_linearCombination _ _ _).2 ⟨g, rfl⟩)
  obtain ⟨g₁, hg₁, hdeg₁⟩ := ih _ hdeg (sub_mem hf hqM) rfl
  have hsub_mem : f - q ∈ bddModSpan μ G (moduleWithBotDegree μ f) := ⟨g₁, hg₁, fun b γ hγ hb ↦
    (hdeg₁ b γ hγ
    hb).trans hdeg.le⟩; have hsum := add_mem hsub_mem hq; rwa [sub_add_cancel] at hsum

/-- `0` is a remainder of `f` modulo a module Gröbner basis `G` of `M` iff `f ∈ M`. -/
theorem IsModuleGroebnerBasis.isModuleRemainder_zero_iff_mem [WellFoundedLT Λ] (hμ :
    IsModuleMonomialOrder μ) (h : IsModuleGroebnerBasis μ G M) : IsModuleRemainder μ f G 0 ↔ f ∈ M
    := by
  refine ⟨fun hr ↦ (h.remainder_eq_zero_iff_mem hr).1 rfl, fun hf ↦ ?_⟩
  obtain ⟨g, hg, hdeg⟩ := h.mem_bddModSpan hμ hf; exact ⟨⟨g, by rwa [add_zero], hdeg⟩, by simp⟩

/-- Every module Gröbner basis of `M` under a well-founded module monomial order generates `M`. -/
theorem IsModuleGroebnerBasis.submodule_eq_span [WellFoundedLT Λ] (hμ : IsModuleMonomialOrder μ) (h
    : IsModuleGroebnerBasis μ G M) : M = span (MvPolynomial σ R) G :=
  le_antisymm (fun _ hf ↦ by simpa using ((h.isModuleRemainder_zero_iff_mem hμ).2 hf).sub_mem_span)
    (span_le.2 h.subset)

/-- Every module S-vector of members of a Gröbner basis has remainder `0`. -/
theorem IsModuleGroebnerBasis.isModuleRemainder_sVector_zero [WellFoundedLT Λ] (hμ :
    IsModuleMonomialOrder μ) (h : IsModuleGroebnerBasis μ G M) {g₁ g₂ : ι →₀ MvPolynomial σ R} (hg₁
    : g₁ ∈ G) (hg₂ : g₂ ∈ G) : IsModuleRemainder μ (moduleSVector μ g₁ g₂) G 0 :=
    (h.isModuleRemainder_zero_iff_mem hμ).2 (moduleSVector_mem_submodule (h.subset hg₁) (h.subset
    hg₂))

private noncomputable abbrev modDegSpan (μ : ((σ →₀ ℕ) × ι) ≃ Λ) (G : Set (ι →₀ MvPolynomial σ R))
    (s : Set Λ) : Submodule R (ι →₀ Poly σ R) := span R {p | ∃ b ∈ G, ∃ hb : b ≠ 0, ∃ γ : σ →₀ ℕ, μ
    ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2) ∈ s ∧ p = monomial γ (1 : R) • b}

private lemma monomial_one_smul_mem_modDegSpan {s : Set Λ} {b : ι →₀ Poly σ R} (hbG : b ∈ G) (hb0 :
    b ≠ 0) {γ : σ →₀ ℕ} (hγ : μ ((moduleDegree μ hb0).1 + γ, (moduleDegree μ hb0).2) ∈ s) :
    monomial γ (1 : R) • b ∈ modDegSpan μ G s := subset_span ⟨b, hbG, hb0, γ, hγ, rfl⟩

private lemma modDegSpan_mono {s t : Set Λ} (hst : s ⊆ t) : modDegSpan μ G s ≤ modDegSpan μ G t :=
    span_mono fun _ ⟨b, hbG, hb0, γ, hγ, hp⟩ ↦ ⟨b, hbG, hb0, γ, hst hγ, hp⟩

private lemma monomial_smul_mem_modDegSpan (hμ : IsModuleMonomialOrder μ) {d : Λ} {p : ι →₀ Poly σ
    R} (hp : p ∈ modDegSpan μ G (Set.Iic d)) (c : σ →₀ ℕ) (r : R) : monomial c r • p ∈ modDegSpan μ
    G (Set.Iic (μ ((μ.symm d).1 + c, (μ.symm d).2))) := by
  induction hp using span_induction with
  | mem x hx =>
    obtain ⟨b, hbG, hb0, γ, hγ, rfl⟩ := hx
    have hmul : monomial c r • (monomial γ (1 : R) • b) = r • (monomial (γ + c) (1 : R) • b) := by
      rw [← mul_smul, monomial_mul_monomial, mul_one, add_comm c γ, ← smul_assoc, smul_monomial,
        smul_eq_mul, mul_one]
    rw [hmul]; refine smul_mem _ r (monomial_one_smul_mem_modDegSpan hbG hb0 ?_)
    rw [Set.mem_Iic, ← add_assoc]
    exact hμ.add_le_add_right c ((Set.mem_Iic.1 hγ).trans_eq (μ.apply_symm_apply d).symm)
  | zero => simp
  | add _ _ _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r' _ _ hx => rw [smul_comm]; exact smul_mem _ r' hx

private lemma exists_mem_modDegSpan_of_mem_span (hμ : IsModuleMonomialOrder μ) [Nonempty Λ] {f : ι
    →₀ Poly σ R} (hf : f ∈ span (Poly σ R) G) : ∃ d : Λ, f ∈ modDegSpan μ G (Set.Iic d) := by
  classical
  induction hf using span_induction with
  | mem b hbG =>
    by_cases hb0 : b = 0
    · exact ⟨Classical.arbitrary Λ, hb0 ▸ zero_mem _⟩
    · exact ⟨μ (moduleDegree μ hb0), by
        simpa using monomial_one_smul_mem_modDegSpan (μ := μ)
          (s := Set.Iic (μ (moduleDegree μ hb0))) hbG hb0 (γ := 0) (by simp)⟩
  | zero => exact ⟨Classical.arbitrary Λ, zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨d₁, hx⟩ := hx; obtain ⟨d₂, hy⟩ := hy
    exact ⟨d₁ ⊔ d₂, add_mem (modDegSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (modDegSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul q x _ hx =>
    obtain ⟨d, hx⟩ := hx
    rcases q.support.eq_empty_or_nonempty with hemp | hne
    · exact ⟨d, by rw [MvPolynomial.support_eq_empty.1 hemp, zero_smul]; exact zero_mem _⟩
    · refine ⟨q.support.sup' hne fun c ↦ μ ((μ.symm d).1 + c, (μ.symm d).2), ?_⟩
      rw [smul_as_sum q x]
      exact Submodule.sum_mem _ fun c hc ↦ modDegSpan_mono (Set.Iic_subset_Iic.2 (Finset.le_sup'
        (fun c ↦ μ ((μ.symm d).1 + c, (μ.symm d).2)) hc)) (monomial_smul_mem_modDegSpan hμ hx c
        (q.coeff c))

private lemma eq_zero_or_exists_mem_modDegSpan_Iic {d : Λ} {f : ι →₀ Poly σ R} (hf : f ∈ modDegSpan
    μ G (Set.Iio d)) : f = 0 ∨ ∃ d' < d, f ∈ modDegSpan μ G (Set.Iic d') := by
  induction hf using span_induction with
  | mem _ hp =>
    obtain ⟨b, hbG, hb0, γ, hγ, rfl⟩ := hp
    exact .inr ⟨_, hγ, monomial_one_smul_mem_modDegSpan hbG hb0 le_rfl⟩
  | zero => exact .inl rfl
  | add _ _ _ _ hx hy =>
    rcases hx with rfl | ⟨d₁, hd₁, hx⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨d₂, hd₂, hy⟩
    · rw [add_zero]; exact .inr ⟨d₁, hd₁, hx⟩
    exact .inr ⟨d₁ ⊔ d₂, max_lt hd₁ hd₂, add_mem (modDegSpan_mono (Set.Iic_subset_Iic.2
      le_sup_left) hx) (modDegSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul r _ _ hx =>
    rcases hx with rfl | ⟨d', hd', hx⟩
    · exact .inl (smul_zero r)
    exact .inr ⟨d', hd', smul_mem _ r hx⟩

private lemma mem_modDegSpan_Iio_of_coeff_eq_zero (hμ : IsModuleMonomialOrder μ) (hG : ∀ g ∈ G, g ≠
    0 → IsUnit (moduleLeadingCoeff μ g)) (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, IsModuleRemainder μ
    (moduleSVector μ g₁ g₂) G 0) {D : (σ →₀ ℕ) × ι} {f : ι →₀ Poly σ R} (hf : f ∈ modDegSpan μ G
    (Set.Iic (μ D))) (hfD : moduleCoeff f D = 0) : f ∈ modDegSpan μ G (Set.Iio (μ D)) := by
  classical
  by_cases htop : ∃ b₀ ∈ G, ∃ hb₀ : b₀ ≠ 0, (moduleDegree μ hb₀).2 = D.2 ∧ (moduleDegree μ hb₀).1 ≤
    D.1
  swap
  · push Not at htop; refine span_le.2 ?_ hf
    rintro _ ⟨b, hbG, hb0, γ, hγd, rfl⟩
    refine monomial_one_smul_mem_modDegSpan hbG hb0 (lt_of_le_of_ne hγd fun heq ↦ ?_)
    have hinj := μ.injective heq
    exact htop b hbG hb0 (Prod.mk.inj hinj).2 ((Prod.mk.inj hinj).1 ▸ le_self_add)
  obtain ⟨b₀, hb₀G, hb₀0, hu₀_idx, hα₀⟩ := htop; obtain ⟨u₀, hu₀⟩ := hG b₀ hb₀G hb₀0
  set q₀ := monomial (D.1 - (moduleDegree μ hb₀0).1) ((u₀⁻¹ : Rˣ) : R) • b₀
  have hle : modDegSpan μ G (Set.Iic (μ D)) ≤ (modDegSpan μ G (Set.Iio (μ D))).comap (LinearMap.id
    - (lcoeffModule D).smulRight q₀) := by
    refine span_le.2 ?_
    rintro _ ⟨b, hbG, hb0, γ, hγd, rfl⟩
    change monomial γ (1 : R) • b - moduleCoeff (monomial γ (1 : R) • b) D • q₀ ∈ modDegSpan μ G
      (Set.Iio (μ D))
    rcases eq_or_ne ((moduleDegree μ hb0).1 + γ, (moduleDegree μ hb0).2) D with heq | hne
    · have hD1 : γ + (moduleDegree μ hb0).1 = D.1 := by rw [add_comm, (Prod.mk.inj heq).1]
      have hD2 : (moduleDegree μ hb0).2 = D.2 := (Prod.mk.inj heq).2
      have hcoeff : moduleCoeff (monomial γ (1 : R) • b) D = moduleLeadingCoeff μ b := by
        rw [← heq, moduleCoeff_monomial_smul_add, one_mul, moduleLeadingCoeff_of_ne_zero hb0]
      rw [hcoeff]
      change monomial γ (1 : R) • b - moduleLeadingCoeff μ b • (monomial (D.1 - (moduleDegree μ
        hb₀0).1) ((u₀⁻¹ : Rˣ) : R) • b₀) ∈ _
      rw [← hD1, monomial_smul_sub_eq_sVector hb0 hb₀0 (hD2.trans hu₀_idx.symm) (hD1.symm ▸ hα₀) u₀
        hu₀]; set L := (moduleDegree μ hb0).1 ⊔ (moduleDegree μ hb₀0).1
      rcases eq_or_ne (moduleSVector μ b b₀) 0 with hS0 | hS0; · simp [hS0]
      have hmemS : moduleSVector μ b b₀ ∈ modDegSpan μ G (Set.Iic (μ (moduleDegree μ hS0))) := by
        set dS := μ (moduleDegree μ hS0); obtain ⟨g, hfg, hdeg⟩ := (hS b hbG b₀ hb₀G).1
        rw [hfg, add_zero, linearCombination_apply, Finsupp.sum]
        refine Submodule.sum_mem _ fun b' _ ↦ ?_
        by_cases hb'0 : (b' : ι →₀ Poly σ R) = 0; · simp [hb'0]
        rw [smul_as_sum (g b') (b' : ι →₀ Poly σ R)]; refine Submodule.sum_mem _ fun δ hδ ↦ ?_
        have h1 : monomial δ ((g b').coeff δ) • (b' : ι →₀ Poly σ R) = (g b').coeff δ • (monomial δ
          (1 : R) • (b' : _)) := by rw [← smul_assoc, smul_monomial, smul_eq_mul, mul_one]
        rw [h1]; exact smul_mem _ _ (monomial_one_smul_mem_modDegSpan b'.property hb'0
          (WithBot.coe_le_coe.1 ((coe_apply_moduleDegree (μ := μ) hS0).symm ▸ hdeg b' δ hδ hb'0)))
      refine modDegSpan_mono (Set.Iic_subset_Iio.2 ?_) (monomial_smul_mem_modDegSpan hμ hmemS (γ +
        (moduleDegree μ hb0).1 - L) _)
      rw [μ.symm_apply_apply]
      have hlt_S : μ (moduleDegree μ hS0) < μ (L, (moduleDegree μ hb0).2) := WithBot.coe_lt_coe.1
        ((coe_apply_moduleDegree hS0).trans_lt (moduleWithBotDegree_moduleSVector_lt hμ hb0 hb₀0
        (hD2.trans hu₀_idx.symm)))
      have hD_eta : (L + (D.1 - L), (moduleDegree μ hb0).2) = D := Prod.ext (add_tsub_cancel_of_le
        (sup_le (hD1 ▸ le_add_left le_rfl) hα₀)) hD2
      simpa only [hD1, hD_eta] using hμ.lt_add (D.1 - L) hlt_S
    · have hlt : μ ((moduleDegree μ hb0).1 + γ, (moduleDegree μ hb0).2) < μ D := lt_of_le_of_ne hγd
        (μ.injective.ne hne)
      rw [moduleCoeff_eq_zero_of_lt ((moduleWithBotDegree_monomial_smul_le hμ γ (1 : R)
        hb0).trans_lt (WithBot.coe_lt_coe.2 hlt)), zero_smul, sub_zero]
      exact monomial_one_smul_mem_modDegSpan hbG hb0 hlt
  have hmem := hle hf; change f - moduleCoeff f D • q₀ ∈ modDegSpan μ G (Set.Iio (μ D)) at hmem
  simpa only [hfD, zero_smul, sub_zero] using hmem

/-- **Module Buchberger's Criterion** (sufficiency). -/
theorem isModuleGroebnerBasis_span_of_isModuleRemainder_sVector_zero [WellFoundedLT Λ] (hμ :
    IsModuleMonomialOrder μ) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (moduleLeadingCoeff μ g)) (hS : ∀ g₁ ∈
    G, ∀ g₂ ∈ G, IsModuleRemainder μ (moduleSVector μ g₁ g₂) G 0) : IsModuleGroebnerBasis μ G (span
    (MvPolynomial σ R) G) := by
  refine (isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd hG).2 ⟨subset_span, fun f hf hf0
    ↦ ?_⟩
  have hne_Λ : Nonempty Λ := ⟨μ (moduleDegree μ hf0)⟩
  obtain ⟨d, hfd⟩ := exists_mem_modDegSpan_of_mem_span hμ hf
  induction d using WellFoundedLT.induction generalizing f with
  | ind d ih =>
  have hex : ∃ b ∈ G, ∃ hb : b ≠ 0, ∃ γ : σ →₀ ℕ, μ ((moduleDegree μ hb).1 + γ, (moduleDegree μ
    hb).2) ≤ d ∧ μ (moduleDegree μ hf0) ≤ μ ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2)
    := by
    by_contra! H
    have hker : modDegSpan μ G (Set.Iic d) ≤ LinearMap.ker (lcoeffModule (R := R) (moduleDegree μ
      hf0)) := by
      refine span_le.2 ?_
      rintro _ ⟨b, hbG, hb0, γ, hγs, rfl⟩
      exact moduleCoeff_eq_zero_of_lt ((moduleWithBotDegree_monomial_smul_le hμ γ (1 : R)
        hb0).trans_lt (WithBot.coe_lt_coe.2 (H b hbG hb0 γ hγs)))
    exact mem_moduleSupport_iff.1 (moduleDegree_mem_moduleSupport hf0) (hker hfd)
  obtain ⟨b, hbG, hb0, γ, hγd, hfa⟩ := hex
  rcases eq_or_ne (μ (moduleDegree μ hf0)) d with hfd_eq | hfd_ne
  · have heq := μ.injective (le_antisymm (hfd_eq ▸ hγd) hfa)
    exact ⟨b, hbG, hb0, (Prod.mk.inj heq).2, (Prod.mk.inj heq).1 ▸ le_self_add⟩
  · have hlt : μ (moduleDegree μ hf0) < d := lt_of_le_of_ne (hfa.trans hγd) hfd_ne
    obtain ⟨D, rfl⟩ := μ.surjective d
    have hf0_D : moduleCoeff f D = 0 := moduleCoeff_eq_zero_of_lt ((coe_apply_moduleDegree (μ := μ)
      hf0).symm ▸ WithBot.coe_lt_coe.2 hlt); rcases eq_zero_or_exists_mem_modDegSpan_Iic
        (mem_modDegSpan_Iio_of_coeff_eq_zero hμ hG hS hfd hf0_D) with rfl | ⟨d', hd', hf'⟩
    · exact absurd rfl hf0
    · exact ih d' hd' f hf hf0 hf'

/-- **Module Buchberger's Criterion.** -/
theorem isModuleGroebnerBasis_span_iff_isModuleRemainder_sVector_zero [WellFoundedLT Λ] (hμ :
    IsModuleMonomialOrder μ) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (moduleLeadingCoeff μ g)) :
    IsModuleGroebnerBasis μ G (span (MvPolynomial σ R) G) ↔ ∀ g₁ ∈ G, ∀ g₂ ∈ G, IsModuleRemainder μ
    (moduleSVector μ g₁ g₂) G 0 := ⟨fun h _ hg₁ _ hg₂ ↦ h.isModuleRemainder_sVector_zero hμ hg₁
    hg₂, isModuleGroebnerBasis_span_of_isModuleRemainder_sVector_zero hμ hG⟩
end ModuleGroebnerRing

end MonomialOrder
