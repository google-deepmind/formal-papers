module

public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Completely Normal Elements, Coprime Composition, and Characteristic Prime Powers

An element $\alpha \in E$ of a finite extension of finite fields $E / F$ is *completely normal*
over $F$ if it generates a normal basis of $E / M$ simultaneously for every intermediate field
$M$ between $F$ and $E$. This module develops the foundational theory and proves the coprime-degree
composition law together with the characteristic-$p$ prime-power theorem:

1. **Definition and Galois/subfield equivalences (`FiniteField.IsCompletelyNormalElement`)**:
   equivalence with Galois-orbit linear independence over every intermediate field $M$
   (`FiniteField.isCompletelyNormalElement_iff_galois`) and with normality over every
   Frobenius-power intermediate field `IntermediateField.frobeniusPow F E d` ($d \mid [E : F]$),
   together with bundled Galois and Frobenius bases and tower stability.
2. **Coprime-degree composition (`FiniteField.IsCompletelyNormalElement.mul_of_coprime`)**:
   via the Chinese Remainder Theorem on Frobenius exponents and linear disjointness of coprime
   intermediate extensions, the product $\alpha_1 \alpha_2$ of completely normal elements in
   coprime-degree subfields is completely normal in the compositum.
3. **Characteristic-$p$ prime-power theorem**: when $[E : F] = p^a$ with $p = \mathrm{char}(F)$,
   the endomorphism identity $(\phi^{p^b} - 1)^{p^{a - b} - 1} = (\phi - 1)^{p^a - p^b}$ forces
   every normal element of $E / F$ to be completely normal.

## Main declarations

- `FiniteField.IsCompletelyNormalElement`, `FiniteField.isCompletelyNormalElement_def`,
  `FiniteField.isNormalElement_iff_galois`, `FiniteField.isCompletelyNormalElement_iff_galois`,
  `FiniteField.isCompletelyNormalElement_iff_frobeniusPow`,
  `FiniteField.IsCompletelyNormalElement.isNormalElement_intermediateField`,
  `FiniteField.IsCompletelyNormalElement.isNormalElement`,
  `FiniteField.IsCompletelyNormalElement.galoisBasis`,
  `FiniteField.IsCompletelyNormalElement.galoisBasis_def`,
  `FiniteField.IsCompletelyNormalElement.galoisBasis_apply`,
  `FiniteField.IsCompletelyNormalElement.frobeniusBasis`,
  `FiniteField.IsCompletelyNormalElement.frobeniusBasis_apply`,
  `FiniteField.IsCompletelyNormalElement.tower_top`.
- `FiniteField.IsCompletelyNormalElement.mul_of_coprime`.
- `FiniteField.frobeniusLinearMap_char_pow_sub_one_pow`,
  `FiniteField.isCompletelyNormalElement_of_isNormalElement_of_finrank_eq_char_pow`,
  `FiniteField.isCompletelyNormalElement_iff_isNormalElement_of_finrank_eq_char_pow`.

## References

* Patrik Lundström, *An infinite completely normal basis theorem*, arXiv:2610.22247 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace FiniteField

/-! ### 1. Completely Normal Elements and Galois Equivalences -/

section DefinitionAndEquiv

private lemma isNormalElement_iff_of_ringEquiv {K₁ K₂ E : Type*}
    [Field K₁] [Fintype K₁] [Field K₂] [Fintype K₂] [Field E] [Finite E]
    [Algebra K₁ E] [Algebra K₂ E] (e : K₁ ≃+* K₂)
    (he : ∀ c : K₁, algebraMap K₂ E (e c) = algebraMap K₁ E c) (α : E) :
    IsNormalElement K₁ α ↔ IsNormalElement K₂ α := by
  have hcard : Fintype.card K₁ = Fintype.card K₂ := Fintype.card_congr e.toEquiv
  have hfin : Module.finrank K₁ E = Module.finrank K₂ E := by
    have h1 := Module.natCard_eq_pow_finrank (K := K₁) (V := E)
    have h2 := Module.natCard_eq_pow_finrank (K := K₂) (V := E)
    rw [h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at h2
    exact Nat.pow_right_injective Fintype.one_lt_card h2
  have hsmul : ∀ (c : K₁) (x : E), (e c) • x = c • x := fun c x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, he c]
  rw [isNormalElement_def, isNormalElement_def, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    let g₁ : Fin (Module.finrank K₁ E) → K₁ := fun j ↦ e.symm (g (Fin.cast hfin j))
    have hg₁ : ∑ j : Fin (Module.finrank K₁ E),
        g₁ j • frobeniusOrbitTuple K₁ E (Module.finrank K₁ E) α j = 0 := by
      rw [← Equiv.sum_comp (finCongr hfin.symm)]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
      simp only [g₁, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, frobeniusOrbitTuple_apply,
        Fin.val_cast]
      rw [← hsmul (e.symm (g j)), e.apply_symm_apply, hcard]
    have h0 := h g₁ hg₁ (Fin.cast hfin.symm i)
    simpa [g₁] using congrArg e h0
  · intro h g hg i
    let g₂ : Fin (Module.finrank K₂ E) → K₂ := fun j ↦ e (g (Fin.cast hfin.symm j))
    have hg₂ : ∑ j : Fin (Module.finrank K₂ E),
        g₂ j • frobeniusOrbitTuple K₂ E (Module.finrank K₂ E) α j = 0 := by
      rw [← Equiv.sum_comp (finCongr hfin)]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
      simp only [g₂, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, frobeniusOrbitTuple_apply,
        Fin.val_cast]
      rw [hsmul, hcard]
    have h0 := h g₂ hg₂ (Fin.cast hfin i)
    simpa [g₂] using congrArg e.symm h0

private lemma isNormalElement_iff_of_fintype_congr {K E : Type*} [Field K]
    (inst₁ inst₂ : Fintype K) [Field E] [Algebra K E] (α : E) :
    @IsNormalElement K E _ inst₁ _ _ α ↔ @IsNormalElement K E _ inst₂ _ _ α := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- An element $\alpha \in E$ of a finite extension of finite fields $E / F$ is *completely normal*
over $F$ if it is normal over every intermediate field $M$ of $E / F$. -/
@[nolint unusedArguments]
def IsCompletelyNormalElement (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (α : E) : Prop :=
  ∀ M : IntermediateField F E, let _ := Fintype.ofFinite M; IsNormalElement M α

/-- Definitional unfolding of `FiniteField.IsCompletelyNormalElement`. -/
theorem isCompletelyNormalElement_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (α : E) :
    IsCompletelyNormalElement F α =
      ∀ M : IntermediateField F E, let _ := Fintype.ofFinite M; IsNormalElement M α := by
  rfl

section Equivalences

variable (K : Type*) {E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]

/-- Over a finite field $K$, an element $\alpha \in E$ is normal over $K$ if and only if its
Galois orbit $(\sigma(\alpha))_{\sigma \in \mathrm{Gal}(E / K)}$ is $K$-linearly independent. -/
theorem isNormalElement_iff_galois (α : E) :
    IsNormalElement K α ↔ LinearIndependent K (fun σ : Gal(E/K) ↦ σ α) := by
  let e : Fin (Module.finrank K E) ≃ Gal(E/K) :=
    Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E)
  have hcomp : (fun σ : Gal(E/K) ↦ σ α) ∘ e =
      frobeniusOrbitTuple K E (Module.finrank K E) α := by
    ext i
    simp [e, frobeniusOrbitTuple_apply, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [isNormalElement_def, ← hcomp]
  exact linearIndependent_equiv (R := K) (M := E) (f := fun σ : Gal(E/K) ↦ σ α) e

end Equivalences

section CompletelyNormalAPI

variable (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- An element $\alpha \in E$ is completely normal over $F$ if and only if its
$\mathrm{Gal}(E / M)$-orbit is $M$-linearly independent for every intermediate field
$M$ of $E / F$. -/
theorem isCompletelyNormalElement_iff_galois (α : E) :
    IsCompletelyNormalElement F α ↔
      ∀ M : IntermediateField F E, LinearIndependent M (fun σ : Gal(E/M) ↦ σ α) := by
  rw [isCompletelyNormalElement_def]
  refine forall_congr' fun M ↦ ?_
  let _ := Fintype.ofFinite M
  exact isNormalElement_iff_galois M α

/-- An element $\alpha \in E$ is completely normal over $F$ if and only if it is normal over every
Frobenius-power intermediate field `IntermediateField.frobeniusPow F E d` with `d ∣ [E : F]`. -/
theorem isCompletelyNormalElement_iff_frobeniusPow (α : E) :
    IsCompletelyNormalElement F α ↔
      ∀ d : ℕ, d ∣ Module.finrank F E →
        let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E d)
        IsNormalElement (IntermediateField.frobeniusPow F E d) α := by
  rw [isCompletelyNormalElement_def]
  refine ⟨fun h d _ ↦ h (IntermediateField.frobeniusPow F E d), fun h M ↦ ?_⟩
  have hdvd : Module.finrank F M ∣ Module.finrank F E :=
    ⟨Module.finrank M E, (Module.finrank_mul_finrank F M E).symm⟩
  have hM := h (Module.finrank F M) hdvd
  rw [IntermediateField.frobeniusPow_finrank M] at hM
  let _ := Fintype.ofFinite M
  exact (isNormalElement_iff_of_fintype_congr _ _ α).mp hM

/-- A completely normal element over $F$ is normal over every intermediate field $M$ of $E / F$. -/
theorem IsCompletelyNormalElement.isNormalElement_intermediateField {α : E}
    (hα : IsCompletelyNormalElement F α) (M : IntermediateField F E) :
    let _ := Fintype.ofFinite M; IsNormalElement M α :=
  hα M

/-- A completely normal element of $E / F$ is in particular normal over $F$. -/
theorem IsCompletelyNormalElement.isNormalElement {α : E}
    (hα : IsCompletelyNormalElement F α) : IsNormalElement F α := by
  have hbot := hα (⊥ : IntermediateField F E)
  let _ := Fintype.ofFinite (⊥ : IntermediateField F E)
  let e : (⊥ : IntermediateField F E) ≃+* F := (IntermediateField.botEquiv F E).toRingEquiv
  have he : ∀ c : (⊥ : IntermediateField F E),
      algebraMap F E (e c) = algebraMap (⊥ : IntermediateField F E) E c := fun c ↦ by
    change algebraMap F E (IntermediateField.botEquiv F E c) = (c : E)
    have hspec : algebraMap F (⊥ : IntermediateField F E) (IntermediateField.botEquiv F E c) = c :=
      (IntermediateField.botEquiv F E).symm_apply_apply c
    have hmap := congrArg (algebraMap (⊥ : IntermediateField F E) E) hspec
    rw [← IsScalarTower.algebraMap_apply F (⊥ : IntermediateField F E) E] at hmap
    exact hmap
  exact (isNormalElement_iff_of_ringEquiv e he α).mp hbot

/-- The Galois normal basis of $E / M$ attached to a completely normal element $\alpha \in E$. -/
noncomputable def IsCompletelyNormalElement.galoisBasis {α : E}
    (hα : IsCompletelyNormalElement F α) (M : IntermediateField F E) :
    Module.Basis Gal(E/M) M E :=
  let _ : FiniteDimensional M E := Module.Finite.of_finite
  basisOfLinearIndependentOfCardEqFinrank
    ((isCompletelyNormalElement_iff_galois F α).mp hα M)
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank M E))

/-- Definitional unfolding of `IsCompletelyNormalElement.galoisBasis`. -/
theorem IsCompletelyNormalElement.galoisBasis_def {α : E}
    (hα : IsCompletelyNormalElement F α) (M : IntermediateField F E) :
    hα.galoisBasis F M =
      let _ : FiniteDimensional M E := Module.Finite.of_finite
      basisOfLinearIndependentOfCardEqFinrank
        ((isCompletelyNormalElement_iff_galois F α).mp hα M)
        (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank M E)) := by
  rfl

/-- Evaluating `IsCompletelyNormalElement.galoisBasis` at $\sigma \in \mathrm{Gal}(E / M)$ gives
$\sigma(\alpha)$. -/
@[simp, grind =]
theorem IsCompletelyNormalElement.galoisBasis_apply {α : E}
    (hα : IsCompletelyNormalElement F α) (M : IntermediateField F E) (σ : Gal(E/M)) :
    hα.galoisBasis F M σ = σ α := by
  rw [galoisBasis_def]
  exact congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) σ

/-- The Frobenius normal basis of $E / M$ attached to a completely normal element $\alpha \in E$. -/
noncomputable def IsCompletelyNormalElement.frobeniusBasis {α : E}
    (hα : IsCompletelyNormalElement F α) (M : IntermediateField F E) :
    Module.Basis (Fin (Module.finrank M E)) M E :=
  let _ := Fintype.ofFinite M
  (hα.isNormalElement_intermediateField F M).basis M

/-- Evaluating `IsCompletelyNormalElement.frobeniusBasis` at $i$ gives $\alpha^{|M|^i}$. -/
@[simp, grind =]
theorem IsCompletelyNormalElement.frobeniusBasis_apply {α : E}
    (hα : IsCompletelyNormalElement F α) (M : IntermediateField F E)
    (i : Fin (Module.finrank M E)) :
    hα.frobeniusBasis F M i = α ^ Nat.card M ^ (i : ℕ) := by
  let _ := Fintype.ofFinite M
  rw [frobeniusBasis, IsNormalElement.basis_apply, Nat.card_eq_fintype_card]

/-- An element that is completely normal for $E / F$ remains completely normal for $E / K$ over
any intermediate field $K$ of $E / F$. -/
theorem IsCompletelyNormalElement.tower_top {α : E} (hα : IsCompletelyNormalElement F α)
    (K : IntermediateField F E) :
    let _ := Fintype.ofFinite K; IsCompletelyNormalElement K α := by
  intro _ M
  let _ := Fintype.ofFinite M
  let M' : IntermediateField F E := M.restrictScalars F
  let _ := Fintype.ofFinite M'
  let e : M' ≃+* M := RingEquiv.refl M
  have he : ∀ c : M', algebraMap M E (e c) = algebraMap M' E c := fun _ ↦ rfl
  exact (isNormalElement_iff_of_ringEquiv e he α).mp (hα M')

end CompletelyNormalAPI

end DefinitionAndEquiv

/-! ### 2. Coprime-Degree Product Composition -/

section CoprimeProduct

private lemma crt_fin_bijective {k₁ k₂ d₁ d₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hcop : Nat.Coprime k₁ k₂) (hd₁ : Nat.Coprime d₁ k₂) (hd₂ : Nat.Coprime d₂ k₁) :
    Function.Bijective (fun r : Fin (k₁ * k₂) ↦
      ((⟨(d₂ * r.val) % k₁, Nat.mod_lt _ hk₁⟩ : Fin k₁),
       (⟨(d₁ * r.val) % k₂, Nat.mod_lt _ hk₂⟩ : Fin k₂))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦ ?_, by simp⟩
  have h1 : (d₂ * r₁.val) % k₁ = (d₂ * r₂.val) % k₁ := congrArg (fun p ↦ p.1.val) h
  have h2 : (d₁ * r₁.val) % k₂ = (d₁ * r₂.val) % k₂ := congrArg (fun p ↦ p.2.val) h
  have hm₁ : r₁.val ≡ r₂.val [MOD k₁] := Nat.ModEq.cancel_left_of_coprime hd₂.symm h1
  have hm₂ : r₁.val ≡ r₂.val [MOD k₂] := Nat.ModEq.cancel_left_of_coprime hd₁.symm h2
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm₁, hm₂⟩
  change r₁.val % (k₁ * k₂) = r₂.val % (k₁ * k₂) at hm
  rw [Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hm
  exact Fin.ext hm

private lemma pow_q_mul_add_eq {E : Type*} [Field E] {α : E} {q m q₁ i : ℕ}
    (hα : α ^ q ^ m = α) :
    α ^ q ^ (m * q₁ + i) = α ^ q ^ i := by
  have hq₁ : α ^ q ^ (m * q₁) = α := by
    induction q₁ with
    | zero => simp
    | succ q₁ ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hα]
  rw [pow_add, pow_mul, hq₁]

/-- **Coprime-degree product lemma**: if $[E : F] = m_1 m_2$ with $\gcd(m_1, m_2) = 1$, and
$\alpha_1 \in E^{(q^{m_1})}$, $\alpha_2 \in E^{(q^{m_2})}$ are completely normal over $F$ in
those subfields, then $\alpha_1 \alpha_2$ is completely normal for $E / F$. -/
theorem IsCompletelyNormalElement.mul_of_coprime (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m₁ m₂ : ℕ}
    (hm : m₁ * m₂ = Module.finrank F E) (hcop : Nat.Coprime m₁ m₂) {α₁ α₂ : E}
    (hmem₁ : α₁ ∈ IntermediateField.frobeniusPow F E m₁)
    (hmem₂ : α₂ ∈ IntermediateField.frobeniusPow F E m₂)
    (h₁ : IsCompletelyNormalElement F (⟨α₁, hmem₁⟩ : IntermediateField.frobeniusPow F E m₁))
    (h₂ : IsCompletelyNormalElement F (⟨α₂, hmem₂⟩ : IntermediateField.frobeniusPow F E m₂)) :
    IsCompletelyNormalElement F (α₁ * α₂) := by
  classical
  intro M
  let _ := Fintype.ofFinite M
  set n := Module.finrank F E
  set q := Fintype.card F
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at hm
    exact (Module.finrank_pos (R := F) (M := E)).ne' hm.symm
  have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, mul_zero] at hm
    exact (Module.finrank_pos (R := F) (M := E)).ne' hm.symm
  set d := Module.finrank F M
  have hd_dvd : d ∣ m₁ * m₂ := hm ▸ ⟨Module.finrank M E, (Module.finrank_mul_finrank F M E).symm⟩
  set d₁ := Nat.gcd d m₁
  set d₂ := Nat.gcd d m₂
  have hd_eq : d₁ * d₂ = d := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd_dvd
  have hd₁_dvd : d₁ ∣ m₁ := Nat.gcd_dvd_right d m₁
  have hd₂_dvd : d₂ ∣ m₂ := Nat.gcd_dvd_right d m₂
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd hm₁_pos
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂_dvd hm₂_pos
  set k₁ := m₁ / d₁
  set k₂ := m₂ / d₂
  have hdk₁ : d₁ * k₁ = m₁ := Nat.mul_div_cancel' hd₁_dvd
  have hdk₂ : d₂ * k₂ = m₂ := Nat.mul_div_cancel' hd₂_dvd
  have hk₁_pos : 0 < k₁ := Nat.div_pos (Nat.le_of_dvd hm₁_pos hd₁_dvd) hd₁_pos
  have hk₂_pos : 0 < k₂ := Nat.div_pos (Nat.le_of_dvd hm₂_pos hd₂_dvd) hd₂_pos
  have hcop_k : Nat.Coprime k₁ k₂ := hcop.coprime_dvd_left ⟨d₁, by rw [mul_comm, hdk₁]⟩
    |>.coprime_dvd_right ⟨d₂, by rw [mul_comm, hdk₂]⟩
  have hcop_d₁k₂ : Nat.Coprime d₁ k₂ :=
    hcop.coprime_dvd_left hd₁_dvd |>.coprime_dvd_right ⟨d₂, by rw [mul_comm, hdk₂]⟩
  have hcop_d₂k₁ : Nat.Coprime d₂ k₁ :=
    (hcop.coprime_dvd_left ⟨d₁, by rw [mul_comm, hdk₁]⟩ |>.coprime_dvd_right hd₂_dvd).symm
  have hk_mul : k₁ * k₂ = Module.finrank M E := by
    have hmul : d * (k₁ * k₂) = d * Module.finrank M E := by
      calc d * (k₁ * k₂) = (d₁ * k₁) * (d₂ * k₂) := by rw [← hd_eq]; ring
        _ = m₁ * m₂ := by rw [hdk₁, hdk₂]
        _ = Module.finrank F E := hm
        _ = d * Module.finrank M E := (Module.finrank_mul_finrank F M E).symm
    exact mul_left_cancel₀ Module.finrank_pos.ne' hmul
  have hcard_M : Fintype.card M = q ^ d := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M),
      Nat.card_eq_fintype_card]
  have liftLI : ∀ {m a k d₀ : ℕ} (ha : a * k = m) (hm_dvd : m ∣ n)
      (hcop_kd₀ : Nat.Coprime k d₀) (ha_dvd : a ∣ d) (hd₀_eq : a * d₀ = d)
      {α : E} (hmem : α ∈ IntermediateField.frobeniusPow F E m)
      (_hα : IsCompletelyNormalElement F (⟨α, hmem⟩ : IntermediateField.frobeniusPow F E m)),
      LinearIndependent M (fun i : Fin k ↦
        (⟨α ^ q ^ (a * i.val), by
          have hm_dk : m ∣ d * k := by
            have := congrArg (· * k) hd₀_eq
            rw [← ha]
            exact ⟨d₀, by nlinarith⟩
          have hsub := IntermediateField.frobeniusPow_le_of_dvd (K := F) (L := E) hm_dk hmem
          rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] at hsub ⊢
          rw [hcard_M, ← pow_mul q d k, ← pow_mul α (q ^ (a * i.val)) (q ^ (d * k)),
            mul_comm (q ^ (a * i.val)) (q ^ (d * k)), pow_mul α (q ^ (d * k)) (q ^ (a * i.val)),
            hsub]⟩ : IntermediateField.frobeniusPow M E k)) := by
    intro m a k d₀ ha hm_dvd hcop_kd₀ ha_dvd hd₀_eq α hmem hα
    let E₀ := IntermediateField.frobeniusPow F E m
    let M₀ := IntermediateField.frobeniusPow F E a
    let _ := Fintype.ofFinite M₀
    have ha_dvd_m : a ∣ m := ⟨k, ha.symm⟩
    have ha_dvd_n : a ∣ n := ha_dvd_m.trans hm_dvd
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd Module.finrank_pos
    have hcard_M₀ : Fintype.card M₀ = q ^ a := by
      rw [← Nat.card_eq_fintype_card,
        IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := E) ha_dvd_n,
        Nat.card_eq_fintype_card]
    let N₀ : IntermediateField F E₀ := IntermediateField.frobeniusPow F E₀ a
    let _ := Fintype.ofFinite N₀
    have hfin_E₀ : Module.finrank F E₀ = m :=
      IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E) hm_dvd
    have hnorm := hα N₀
    have hfin_N₀ : Module.finrank F N₀ = a :=
      IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E₀) (hfin_E₀.symm ▸ ha_dvd_m)
    have hfin_N₀E₀ : Module.finrank N₀ E₀ = k := by
      have hmul := Module.finrank_mul_finrank F N₀ E₀
      rw [hfin_N₀, hfin_E₀, ← ha] at hmul
      exact mul_left_cancel₀ ha_pos.ne' hmul
    have hcard_N₀ : Fintype.card N₀ = q ^ a := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := N₀), hfin_N₀,
        Nat.card_eq_fintype_card]
    have hfin_M₀ : Module.finrank F M₀ = a :=
      IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E) ha_dvd_n
    have hm₀E : a * Module.finrank M₀ E = n := by
      have hmul := Module.finrank_mul_finrank F M₀ E
      rwa [hfin_M₀] at hmul
    have hd_dvd_n : d ∣ n := ⟨Module.finrank M E, (Module.finrank_mul_finrank F M E).symm⟩
    have hk_dvd : k ∣ Module.finrank M₀ E :=
      Nat.dvd_of_mul_dvd_mul_left ha_pos (ha.symm ▸ hm₀E.symm ▸ hm_dvd)
    have hd₀_dvd : d₀ ∣ Module.finrank M₀ E :=
      Nat.dvd_of_mul_dvd_mul_left ha_pos (hd₀_eq.symm ▸ hm₀E.symm ▸ hd_dvd_n)
    let A : IntermediateField M₀ E := IntermediateField.frobeniusPow M₀ E k
    let B : IntermediateField M₀ E := IntermediateField.frobeniusPow M₀ E d₀
    have hfin_A : Module.finrank M₀ A = k := IntermediateField.finrank_frobeniusPow_of_dvd hk_dvd
    have hfin_B : Module.finrank M₀ B = d₀ := IntermediateField.finrank_frobeniusPow_of_dvd hd₀_dvd
    have hdisj : A.LinearDisjoint B :=
      (IntermediateField.linearDisjoint_iff_coprime A B).mpr (hfin_A ▸ hfin_B ▸ hcop_kd₀)
    have hmem_A : ∀ i : Fin k, α ^ q ^ (a * i.val) ∈ A := fun i ↦ by
      rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, hcard_M₀, ← pow_mul q a k,
        ha, ← pow_mul, mul_comm, pow_mul]
      have hαm := hmem
      rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] at hαm
      rw [hαm]
    have hLI_A : LinearIndependent M₀ (fun i : Fin k ↦ (⟨α ^ q ^ (a * i.val), hmem_A i⟩ : A)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hM₀E₀ : M₀ ≤ E₀ := IntermediateField.frobeniusPow_le_of_dvd ha_dvd_m
      let g' : Fin (Module.finrank N₀ E₀) → N₀ := fun j ↦
        ⟨⟨(g (Fin.cast hfin_N₀E₀ j) : E), hM₀E₀ (g (Fin.cast hfin_N₀E₀ j)).property⟩, by
          rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]
          ext
          have hgi := (g (Fin.cast hfin_N₀E₀ j)).property
          rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] at hgi
          exact hgi⟩
      have hg' : ∑ j : Fin (Module.finrank N₀ E₀),
          g' j • frobeniusOrbitTuple N₀ E₀ (Module.finrank N₀ E₀) ⟨α, hmem⟩ j = 0 := by
        ext
        have hval : ∑ j : Fin k, (g j : E) * α ^ q ^ (a * j.val) = 0 := by
          have := congrArg A.val hg
          simpa [map_sum, Algebra.smul_def] using this
        have hval' : ((∑ j : Fin (Module.finrank N₀ E₀),
            g' j • frobeniusOrbitTuple N₀ E₀ (Module.finrank N₀ E₀) ⟨α, hmem⟩ j : E₀) : E) =
            ∑ j : Fin (Module.finrank N₀ E₀),
              ((g' j : E₀) : E) * α ^ (q ^ a) ^ (j : ℕ) := by
          simp [Algebra.smul_def, frobeniusOrbitTuple_apply, hcard_N₀]
        rw [hval', ZeroMemClass.coe_zero, ← hval, ← Equiv.sum_comp (finCongr hfin_N₀E₀.symm)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [g', finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast, pow_mul]
      have h0 := Fintype.linearIndependent_iff.mp (by simpa [isNormalElement_def] using hnorm)
        g' hg' (Fin.cast hfin_N₀E₀.symm i)
      exact Subtype.ext (congrArg (fun x : N₀ ↦ ((x : E₀) : E)) h0)
    have hLI_B := hdisj.linearIndependent_left hLI_A
    rw [Fintype.linearIndependent_iff] at hLI_B ⊢
    intro g hg i
    let gB : Fin k → B := fun j ↦
      ⟨(g j : E), by
        rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, hcard_M₀,
          ← pow_mul q a d₀, hd₀_eq]
        simpa [q, d, Nat.card_eq_fintype_card] using
          (IntermediateField.mem_iff_pow_natCard_pow_finrank M (g j : E)).mp (g j).property⟩
    have hgB : ∑ j : Fin k, gB j • (A.val ∘ fun t : Fin k ↦ ⟨α ^ q ^ (a * t.val), hmem_A t⟩) j =
        0 := by
      have hval := congrArg (IntermediateField.frobeniusPow M E k).val hg
      simpa [gB, map_sum, Algebra.smul_def] using hval
    exact Subtype.ext (by simpa [gB] using congrArg Subtype.val (hLI_B gB hgB i))
  have hLI₁ := liftLI hdk₁ (hm ▸ dvd_mul_right m₁ m₂) hcop_d₂k₁.symm
    (Nat.gcd_dvd_left d m₁) hd_eq hmem₁ h₁
  have hLI₂ := liftLI hdk₂ (hm ▸ dvd_mul_left m₂ m₁) hcop_d₁k₂.symm
    (Nat.gcd_dvd_left d m₂) (mul_comm d₂ d₁ ▸ hd_eq) hmem₂ h₂
  let K₁ : IntermediateField M E := IntermediateField.frobeniusPow M E k₁
  let K₂ : IntermediateField M E := IntermediateField.frobeniusPow M E k₂
  have hk₁_dvd : k₁ ∣ Module.finrank M E := ⟨k₂, hk_mul.symm⟩
  have hk₂_dvd : k₂ ∣ Module.finrank M E := ⟨k₁, by rw [mul_comm, hk_mul]⟩
  have hfin_K₁ : Module.finrank M K₁ = k₁ := IntermediateField.finrank_frobeniusPow_of_dvd hk₁_dvd
  have hfin_K₂ : Module.finrank M K₂ = k₂ := IntermediateField.finrank_frobeniusPow_of_dvd hk₂_dvd
  have hdisj_K : K₁.LinearDisjoint K₂ :=
    (IntermediateField.linearDisjoint_iff_coprime K₁ K₂).mpr (hfin_K₁ ▸ hfin_K₂ ▸ hcop_k)
  have hmul_LI := hdisj_K.linearIndependent_mul hLI₁ hLI₂
  let e₀ : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ :=
    Equiv.ofBijective _ (crt_fin_bijective hk₁_pos hk₂_pos hcop_k hcop_d₁k₂ hcop_d₂k₁)
  let e : Fin (Module.finrank M E) ≃ Fin k₁ × Fin k₂ := (finCongr hk_mul.symm).trans e₀
  have hmem₁_pow : α₁ ^ q ^ m₁ = α₁ := by
    simpa [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] using hmem₁
  have hmem₂_pow : α₂ ^ q ^ m₂ = α₂ := by
    simpa [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] using hmem₂
  have horb : (fun p : Fin k₁ × Fin k₂ ↦ α₁ ^ q ^ (d₁ * p.1.val) * α₂ ^ q ^ (d₂ * p.2.val)) ∘ e =
      frobeniusOrbitTuple M E (Module.finrank M E) (α₁ * α₂) := by
    ext r
    simp only [Function.comp_apply, frobeniusOrbitTuple_apply, hcard_M, mul_pow, ← pow_mul]
    have hq₁ := Nat.div_add_mod (d₂ * r.val) k₁
    have hq₂ := Nat.div_add_mod (d₁ * r.val) k₂
    have he₁ : d * r.val = m₁ * ((d₂ * r.val) / k₁) + d₁ * (e r).1.val := by
      change d * r.val = m₁ * ((d₂ * r.val) / k₁) + d₁ * ((d₂ * r.val) % k₁)
      calc d * r.val = (d₁ * d₂) * r.val := by rw [hd_eq]
        _ = d₁ * (d₂ * r.val) := by ring
        _ = d₁ * (k₁ * ((d₂ * r.val) / k₁) + (d₂ * r.val) % k₁) := by rw [hq₁]
        _ = m₁ * ((d₂ * r.val) / k₁) + d₁ * ((d₂ * r.val) % k₁) := by rw [← hdk₁]; ring
    have he₂ : d * r.val = m₂ * ((d₁ * r.val) / k₂) + d₂ * (e r).2.val := by
      change d * r.val = m₂ * ((d₁ * r.val) / k₂) + d₂ * ((d₁ * r.val) % k₂)
      calc d * r.val = (d₁ * d₂) * r.val := by rw [hd_eq]
        _ = d₂ * (d₁ * r.val) := by ring
        _ = d₂ * (k₂ * ((d₁ * r.val) / k₂) + (d₁ * r.val) % k₂) := by rw [hq₂]
        _ = m₂ * ((d₁ * r.val) / k₂) + d₂ * ((d₁ * r.val) % k₂) := by rw [← hdk₂]; ring
    nth_rw 1 [he₁]
    nth_rw 1 [he₂]
    rw [pow_q_mul_add_eq hmem₁_pow, pow_q_mul_add_eq hmem₂_pow]
  rw [isNormalElement_def, ← horb]
  exact (linearIndependent_equiv (R := M) (M := E) e).mpr hmul_LI

end CoprimeProduct

/-! ### 3. Characteristic-$p$ Prime-Power Theorem -/

section CharPrimePow

/-- In an extension $E / F$ of finite fields of characteristic $p = \mathrm{char}(F)$, the
$F$-linear Frobenius endomorphism $\phi$ satisfies $(\phi^{p^b} - 1)^{p^{a - b} - 1} =
(\phi - 1)^{p^a - p^b}$ for all $b \le a$. -/
theorem frobeniusLinearMap_char_pow_sub_one_pow (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] {p a b : ℕ} [Fact p.Prime] [CharP F p] (hba : b ≤ a) :
    (frobeniusLinearMap F E ^ p ^ b - 1) ^ (p ^ (a - b) - 1) =
      (frobeniusLinearMap F E - 1) ^ (p ^ a - p ^ b) := by
  have hinj : Function.Injective (algebraMap F (Module.End F E)) :=
    RingHom.injective (algebraMap F (Module.End F E))
  have _ : CharP (Module.End F E) p := charP_of_injective_algebraMap hinj p
  have hsub : (frobeniusLinearMap F E - 1) ^ p ^ b = frobeniusLinearMap F E ^ p ^ b - 1 := by
    rw [sub_pow_char_pow_of_commute p b (Commute.one_right _), one_pow]
  rw [← hsub, ← pow_mul]
  congr 1
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hba]

/-- If $[E : F] = p^a$ where $p = \mathrm{char}(F)$, every normal element of $E / F$ is completely
normal over $F$. -/
theorem isCompletelyNormalElement_of_isNormalElement_of_finrank_eq_char_pow (F : Type*)
    {E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {a : ℕ}
    (hfin : Module.finrank F E = ringChar F ^ a) {α : E} (hα : IsNormalElement F α) :
    IsCompletelyNormalElement F α := by
  classical
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  intro M
  let _ := Fintype.ofFinite M
  have hM_dvd : Module.finrank F M ∣ p ^ a :=
    hfin ▸ ⟨Module.finrank M E, (Module.finrank_mul_finrank F M E).symm⟩
  obtain ⟨b, hba, hMb⟩ := (Nat.dvd_prime_pow hp).mp hM_dvd
  have hME : Module.finrank M E = p ^ (a - b) := by
    have hmul := Module.finrank_mul_finrank F M E
    have hpow : p ^ b * p ^ (a - b) = p ^ a := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [hMb, hfin, ← hpow] at hmul
    exact mul_left_cancel₀ (pow_ne_zero b hp.ne_zero) hmul
  set φ := frobeniusLinearMap F E
  set φM := frobeniusLinearMap M E
  have hcard_M : Fintype.card M = Fintype.card F ^ p ^ b := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M), hMb,
      Nat.card_eq_fintype_card]
  have hφM_eq : ∀ x : E, φM x = (φ ^ p ^ b) x := fun x ↦ by
    rw [frobeniusLinearMap_apply, hcard_M, ← frobeniusLinearMap_pow_apply]
  have hpow_sub : ∀ (k : ℕ) (x : E), ((φM - 1) ^ k) x = ((φ ^ p ^ b - 1) ^ k) x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      change φM (((φ ^ p ^ b - 1) ^ k) x) - ((φ ^ p ^ b - 1) ^ k) x = _
      rw [hφM_eq]
      rfl
  have hne : ((φM - 1) ^ (p ^ (a - b) - 1)) α ≠ 0 := by
    rw [hpow_sub, frobeniusLinearMap_char_pow_sub_one_pow F E hba]
    intro h0
    have hcyc : φ.IsCyclicVector α := (isNormalElement_iff_isCyclicVector F).mp hα
    have hglob : aeval φ ((X - 1 : F[X]) ^ (p ^ a - p ^ b)) = 0 :=
      (hcyc.aeval_eq_zero_iff_krylovEval_eq_zero).mpr (by simpa using h0)
    have hdvd : minpoly F φ ∣ (X - 1 : F[X]) ^ (p ^ a - p ^ b) := minpoly.dvd F φ hglob
    rw [minpoly_frobeniusLinearMap, hfin] at hdvd
    have hmon_ne : ((X - 1 : F[X]) ^ (p ^ a - p ^ b)) ≠ 0 :=
      ((monic_X_sub_C (1 : F)).pow _).ne_zero
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hmon_ne
    have hdeg_rhs : ((X - 1 : F[X]) ^ (p ^ a - p ^ b)).natDegree ≤ p ^ a - p ^ b := by
      have h1 : (X - 1 : F[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : F)
      exact (natDegree_pow_le (p := (X - 1 : F[X])) (n := p ^ a - p ^ b)).trans
        (by rw [h1, mul_one])
    have hdeg_lhs : (X ^ p ^ a - 1 : F[X]).natDegree = p ^ a := by
      simpa using natDegree_X_pow_sub_C (n := p ^ a) (1 : F)
    have hpb_pos : 0 < p ^ b := pow_pos hp.pos b
    have hpb_le : p ^ b ≤ p ^ a := Nat.pow_le_pow_right hp.pos hba
    omega
  rw [isNormalElement_iff_isCyclicVector, Module.End.isCyclicVector_def]
  have _ : FiniteDimensional M E := Module.Finite.of_finite
  have _ : CharP M p := charP_of_injective_algebraMap (algebraMap F M).injective p
  have hmin : minpoly M φM = (X - 1 : M[X]) ^ p ^ (a - b) := by
    rw [minpoly_frobeniusLinearMap, hME, sub_pow_char_pow_of_commute p (a - b)
      (Commute.one_right _), one_pow]
  set I := φM.krylovAnnihilator α
  let g := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hg_dvd : g ∣ (X - 1 : M[X]) ^ p ^ (a - b) := by
    rw [← hmin]
    exact Ideal.mem_span_singleton.mp (hI ▸ φM.ker_aeval_le_krylovAnnihilator α
      (RingHom.mem_ker.mpr (minpoly.aeval M φM)))
  have hp_irred : Prime (X - 1 : M[X]) := by
    simpa using (irreducible_X_sub_C (1 : M)).prime
  obtain ⟨m, hm_le, hm_assoc⟩ := (dvd_prime_pow hp_irred (p ^ (a - b))).mp hg_dvd
  rcases hm_le.lt_or_eq with hm_lt | rfl
  · have hm_le' : m ≤ p ^ (a - b) - 1 := Nat.le_pred_of_lt hm_lt
    have hdvd_pred : g ∣ (X - 1 : M[X]) ^ (p ^ (a - b) - 1) :=
      hm_assoc.dvd.trans (pow_dvd_pow _ hm_le')
    have hmem : (X - 1 : M[X]) ^ (p ^ (a - b) - 1) ∈ I := by
      rw [hI, Ideal.mem_span_singleton]
      exact hdvd_pred
    rw [Module.End.mem_krylovAnnihilator_iff] at hmem
    exact False.elim (hne (by simpa using hmem))
  · have hI_min : I = Ideal.span {minpoly M φM} := by
      rw [hI, hmin]
      exact Ideal.span_singleton_eq_span_singleton.mpr hm_assoc
    have hfin_quot : Module.finrank M (M[X] ⧸ I) = Module.finrank M E := by
      rw [hI_min, finrank_quotient_span_eq_natDegree, minpoly_frobeniusLinearMap, hME]
      simpa using natDegree_X_pow_sub_C (n := p ^ (a - b)) (1 : M)
    have hfin_sub : Module.finrank M (φM.krylovSubmodule α) = Module.finrank M E :=
      (φM.krylovQuotientEquiv α).finrank_eq.symm.trans hfin_quot
    exact Submodule.eq_top_of_finrank_eq hfin_sub

/-- When $[E : F] = p^a$ with $p = \mathrm{char}(F)$, an element of $E$ is completely normal over
$F$ if and only if it is normal over $F$. -/
theorem isCompletelyNormalElement_iff_isNormalElement_of_finrank_eq_char_pow (F : Type*)
    {E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {a : ℕ}
    (hfin : Module.finrank F E = ringChar F ^ a) (α : E) :
    IsCompletelyNormalElement F α ↔ IsNormalElement F α :=
  ⟨fun h ↦ h.isNormalElement F,
   isCompletelyNormalElement_of_isNormalElement_of_finrank_eq_char_pow F hfin⟩

end CharPrimePow

end FiniteField
