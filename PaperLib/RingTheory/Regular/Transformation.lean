/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Multiplicative Slot Factorizations, Exponentiation, and Triangular Transformations

This module develops the unconditional transformation calculus of regular elements, weakly regular
sequences (`RingTheory.Sequence.IsWeaklyRegular`), and regular sequences
(`RingTheory.Sequence.IsRegular`) over an arbitrary commutative ring `R` and `R`-module `M`,
without Noetherian, local, or finiteness hypotheses:

1. **Multiplicative quotient short exact sequence and modulo reduction**:
   - `QuotSMulTop.mulInl` and `QuotSMulTop.mulProj`: canonical `R`-linear maps
     `M ⧸ a M →ₗ[R] M ⧸ (a * b) M` (`mk m ↦ mk (b • m)`) and `M ⧸ (a * b) M →ₗ[R] M ⧸ b M`
     (`mk x ↦ mk x`), satisfying `QuotSMulTop.mulProj_surjective`,
     `QuotSMulTop.exact_mulInl_mulProj`, and `QuotSMulTop.mulInl_injective_of_isSMulRegular`.
   - `QuotSMulTop.map_injective_of_exact_of_isSMulRegular`: short exact sequences
     `0 → A → B → C → 0` remain short exact modulo `c` whenever `c` is `C`-regular.
2. **Kaplansky's multiplicative-slot equivalence**:
   - `RingTheory.Sequence.isWeaklyRegular_append_mul_iff`,
     `RingTheory.Sequence.isWeaklyRegular_mul_cons_iff`, and
     `RingTheory.Sequence.isWeaklyRegular_append_mul_singleton_iff`:
     `u ++ (a * b) :: v` is weakly `M`-regular if and only if both `u ++ a :: v` and `u ++ b :: v`
     are weakly `M`-regular.
   - `RingTheory.Sequence.IsRegular.append_mul`, `RingTheory.Sequence.IsRegular.or_of_append_mul`,
     `RingTheory.Sequence.isRegular_append_mul_iff_of_top_ne_smul`,
     `RingTheory.Sequence.isRegular_append_mul_iff_of_mem_ideal`,
     `RingTheory.Sequence.isRegular_append_mul_iff_of_mem_jacobson_annihilator`, and
     `IsLocalRing.isRegular_append_mul_iff_of_mem_maximalIdeal`: sharp properness criteria and
     equivalences for `M`-regular sequences.
3. **Unconditional bidirectional power permanence**:
   - `RingTheory.Sequence.powList`: entrywise exponentiation `(r₁ ^ e₁, …, rₙ ^ eₙ)` of a list
     `rs : List R` along `e : Fin rs.length → ℕ`.
   - `Ideal.ofList_pow_le_ofList_powList`, `Ideal.smul_top_powList_eq_top_iff`,
     `RingTheory.Sequence.isWeaklyRegular_powList_iff`, and
     `RingTheory.Sequence.isRegular_powList_iff`: for positive exponents `∀ i, e i ≠ 0`, both
     module-expansion properness `(r ^ e) M = M ↔ (r) M = M` and (weak) `M`-regularity are
     unconditionally invariant.
   - `RingTheory.Sequence.isWeaklyRegular_map_pow_iff`,
     `RingTheory.Sequence.isRegular_map_pow_iff`, and
     `RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_powList_pow`: uniform-power
     equivalences for `rs.map (· ^ k)` (`k ≠ 0`) and regularity of `b ^ j` on `M ⧸ (r ^ e) M`
     when `rs ++ [b]` is weakly `M`-regular.
4. **Unit-diagonal lower-triangular shear invariance**:
   - `Ideal.ofList_take_eq_of_triangular` and `Ideal.ofList_eq_of_triangular`: equality of all
     prefix ideals `(s₁, …, sₖ) = (r₁, …, rₖ)` under `sᵢ - uᵢ rᵢ ∈ (r₁, …, rᵢ₋₁)` (`IsUnit uᵢ`).
   - `RingTheory.Sequence.isWeaklyRegular_iff_of_triangular`,
     `RingTheory.Sequence.isRegular_iff_of_triangular`,
     `RingTheory.Sequence.isWeaklyRegular_append_add_cons_iff`, and
     `RingTheory.Sequence.isRegular_append_add_cons_iff`: invariance under general unit-triangular
     shears and elementary prefix shears.
5. **Concrete `[Nontrivial]` transformation and separation witnesses**:
   - Over `ℤ`: `Int.isRegular_one_mul_two`, `Int.isWeaklyRegular_singleton_one`,
     `Int.not_isRegular_singleton_one`, and `Int.not_isWeaklyRegular_two_four`.
   - Over `MvPolynomial (Fin 2) ℤ`: `MvPolynomial.isRegular_X_zero_sq_X_one_cube_add_sq` for
     `[X 0 ^ 2, X 1 ^ 3 + X 0 ^ 2]`.

## Main declarations

* `QuotSMulTop.mulInl`, `QuotSMulTop.mulProj`, `QuotSMulTop.mulProj_surjective`,
  `QuotSMulTop.exact_mulInl_mulProj`, `QuotSMulTop.mulInl_injective_of_isSMulRegular`,
  `QuotSMulTop.map_injective_of_exact_of_isSMulRegular`.
* `RingTheory.Sequence.isWeaklyRegular_mul_cons_iff`,
  `RingTheory.Sequence.isWeaklyRegular_append_mul_iff`,
  `RingTheory.Sequence.isWeaklyRegular_append_mul_singleton_iff`,
  `RingTheory.Sequence.IsRegular.append_mul`,
  `RingTheory.Sequence.IsRegular.or_of_append_mul`,
  `RingTheory.Sequence.isRegular_append_mul_iff_of_top_ne_smul`,
  `RingTheory.Sequence.isRegular_append_mul_iff_of_mem_ideal`,
  `RingTheory.Sequence.isRegular_append_mul_iff_of_mem_jacobson_annihilator`,
  `IsLocalRing.isRegular_append_mul_iff_of_mem_maximalIdeal`.
* `RingTheory.Sequence.powList`, `Ideal.ofList_pow_le_ofList_powList`,
  `Ideal.smul_top_powList_eq_top_iff`,
  `RingTheory.Sequence.isWeaklyRegular_powList_iff`,
  `RingTheory.Sequence.isRegular_powList_iff`,
  `RingTheory.Sequence.isWeaklyRegular_map_pow_iff`,
  `RingTheory.Sequence.isRegular_map_pow_iff`,
  `RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_powList_pow`.
* `Ideal.ofList_take_eq_of_triangular`, `Ideal.ofList_eq_of_triangular`,
  `RingTheory.Sequence.isWeaklyRegular_iff_of_triangular`,
  `RingTheory.Sequence.isRegular_iff_of_triangular`,
  `RingTheory.Sequence.isWeaklyRegular_append_add_cons_iff`,
  `RingTheory.Sequence.isRegular_append_add_cons_iff`.
* `Int.isRegular_one_mul_two`, `Int.isWeaklyRegular_singleton_one`,
  `Int.not_isRegular_singleton_one`, `Int.not_isWeaklyRegular_two_four`,
  `MvPolynomial.isRegular_X_zero_sq_X_one_cube_add_sq`.

## References

* Gerhard Pfister, Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional
  Rings*, arXiv:1612.01827 (2016) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w z

open scoped Pointwise

/-! ### Multiplicative quotient short exact sequence and modulo reduction -/

namespace QuotSMulTop

section MulQuotient

variable {R : Type u} [CommRing R]

/-- The `R`-linear map `M ⧸ a M →ₗ[R] M ⧸ (a * b) M` induced by scalar multiplication by `b`,
sending the residue class of `m` to the residue class of `b • m`. -/
def mulInl (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    QuotSMulTop a M →ₗ[R] QuotSMulTop (a * b) M :=
  Submodule.mapQ (a • ⊤) ((a * b) • ⊤) (LinearMap.lsmul R M b) (by
    rintro _ ⟨m, -, rfl⟩
    change b • (a • m) ∈ (a * b) • (⊤ : Submodule R M)
    rw [smul_smul, mul_comm b a]
    exact Submodule.smul_mem_pointwise_smul m (a * b) ⊤ trivial)

theorem mulInl_def (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    mulInl M a b = Submodule.mapQ (a • ⊤) ((a * b) • ⊤) (LinearMap.lsmul R M b) (by
      rintro _ ⟨m, -, rfl⟩
      change b • (a • m) ∈ (a * b) • (⊤ : Submodule R M)
      rw [smul_smul, mul_comm b a]
      exact Submodule.smul_mem_pointwise_smul m (a * b) ⊤ trivial) :=
  rfl

@[simp, grind =]
theorem mulInl_mk (M : Type v) [AddCommGroup M] [Module R M] (a b : R) (m : M) :
    mulInl M a b (Submodule.Quotient.mk m) = Submodule.Quotient.mk (b • m) :=
  rfl

/-- The canonical surjective `R`-linear projection `M ⧸ (a * b) M →ₗ[R] M ⧸ b M` sending the
residue class of `m` to the residue class of `m`. -/
def mulProj (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    QuotSMulTop (a * b) M →ₗ[R] QuotSMulTop b M :=
  Submodule.factor (by
    rintro _ ⟨m, -, rfl⟩
    change (a * b) • m ∈ b • (⊤ : Submodule R M)
    rw [mul_comm a b, mul_smul]
    exact Submodule.smul_mem_pointwise_smul (a • m) b ⊤ trivial)

theorem mulProj_def (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    mulProj M a b = Submodule.factor (by
      rintro _ ⟨m, -, rfl⟩
      change (a * b) • m ∈ b • (⊤ : Submodule R M)
      rw [mul_comm a b, mul_smul]
      exact Submodule.smul_mem_pointwise_smul (a • m) b ⊤ trivial) :=
  rfl

@[simp, grind =]
theorem mulProj_mk (M : Type v) [AddCommGroup M] [Module R M] (a b : R) (m : M) :
    mulProj M a b (Submodule.Quotient.mk m) = Submodule.Quotient.mk m :=
  rfl

/-- The quotient projection `QuotSMulTop.mulProj M a b : M ⧸ (a * b) M →ₗ[R] M ⧸ b M` is
surjective for all `a b : R`. -/
theorem mulProj_surjective (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    Function.Surjective (mulProj M a b) := fun q ↦ by
  induction q using Submodule.Quotient.induction_on with | H m =>
  exact ⟨Submodule.Quotient.mk m, rfl⟩

/-- The pair `(QuotSMulTop.mulInl M a b, QuotSMulTop.mulProj M a b)` is exact at
`M ⧸ (a * b) M`: an element of `M ⧸ (a * b) M` maps to zero in `M ⧸ b M` if and only if it lies
in the image of `M ⧸ a M` under scalar multiplication by `b`. -/
theorem exact_mulInl_mulProj (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    Function.Exact (mulInl M a b) (mulProj M a b) := by
  intro q
  induction q using Submodule.Quotient.induction_on with | H x =>
  rw [mulProj_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x b ⊤).mp hx
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  · rintro ⟨q', hq'⟩
    induction q' using Submodule.Quotient.induction_on with | H m =>
    rw [mulInl_mk, Submodule.Quotient.eq] at hq'
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists (b • m - x) (a * b) ⊤).mp hq'
    have hx : x = b • (m - a • y) := by
      rw [smul_sub, ← mul_smul, mul_comm b a, hy, sub_sub_cancel]
    rw [hx]
    exact Submodule.smul_mem_pointwise_smul (m - a • y) b ⊤ trivial

/-- When `b : R` is `M`-regular, `QuotSMulTop.mulInl M a b : M ⧸ a M →ₗ[R] M ⧸ (a * b) M` is
injective, completing the short exact sequence
`0 → M ⧸ a M → M ⧸ (a * b) M → M ⧸ b M → 0`. -/
theorem mulInl_injective_of_isSMulRegular {M : Type v} [AddCommGroup M] [Module R M]
    (a : R) {b : R} (hb : IsSMulRegular M b) :
    Function.Injective (mulInl M a b) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | H m =>
  rw [LinearMap.mem_ker, mulInl_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists (b • m) (a * b) ⊤).mp hq
  have hm : m = a • y := hb (by
    change b • m = b • (a • y)
    rw [← mul_smul, mul_comm b a, hy])
  rw [Submodule.Quotient.mk_eq_zero, hm]
  exact Submodule.smul_mem_pointwise_smul y a ⊤ trivial

/-- If `0 → A → B → C` is left exact (`Function.Injective f` and `Function.Exact f g`) and `c : R`
is `C`-regular, then the reduced map `QuotSMulTop.map c f : A ⧸ c A →ₗ[R] B ⧸ c B` is injective.
Combined with `QuotSMulTop.map_exact` and `QuotSMulTop.map_surjective`, any short exact sequence
of `R`-modules with `c` regular on the right-hand term remains short exact modulo `c`. -/
theorem map_injective_of_exact_of_isSMulRegular
    {A : Type v} {B : Type w} {C : Type z}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {c : R}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hc : IsSMulRegular C c) :
    Function.Injective (QuotSMulTop.map c f) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | H a =>
  rw [LinearMap.mem_ker, map_apply_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists (f a) c ⊤).mp hq
  have hgb : g b = 0 := hc.right_eq_zero_of_smul (by
    rw [← g.map_smul, hb, hfg.apply_apply_eq_zero])
  obtain ⟨a', rfl⟩ := (hfg b).mp hgb
  have ha : a = c • a' := hf (by rw [f.map_smul, hb])
  rw [Submodule.Quotient.mk_eq_zero, ha]
  exact Submodule.smul_mem_pointwise_smul a' c ⊤ trivial

end MulQuotient

end QuotSMulTop

/-! ### Kaplansky's multiplicative-slot equivalence -/

section KaplanskyMulSlot

variable {R : Type u} [CommRing R]

private lemma isWeaklyRegular_iff_of_shortExact_pair
    {N₁ : Type v} {N₁₂ : Type w} {N₂ : Type z}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₁₂] [Module R N₁₂]
    [AddCommGroup N₂] [Module R N₂]
    (v : List R)
    {i₁ : N₁ →ₗ[R] N₁₂} {p₁ : N₁₂ →ₗ[R] N₂}
    {i₂ : N₂ →ₗ[R] N₁₂} {p₂ : N₁₂ →ₗ[R] N₁}
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁) (he₁ : Function.Exact i₁ p₁)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂) (he₂ : Function.Exact i₂ p₂) :
    RingTheory.Sequence.IsWeaklyRegular N₁₂ v ↔
      RingTheory.Sequence.IsWeaklyRegular N₁ v ∧ RingTheory.Sequence.IsWeaklyRegular N₂ v := by
  induction v generalizing N₁ N₁₂ N₂ with
  | nil => simp
  | cons c w ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_cons_iff]
    have hc_iff : IsSMulRegular N₁₂ c ↔ IsSMulRegular N₁ c ∧ IsSMulRegular N₂ c :=
      ⟨fun hc ↦ ⟨hc.of_injective i₁ hi₁, hc.of_injective i₂ hi₂⟩,
        fun ⟨hc₁, hc₂⟩ ↦ isSMulRegular_of_range_eq_ker hi₁ he₁.linearMap_ker_eq.symm hc₁ hc₂⟩
    constructor
    · rintro ⟨hc, hw⟩
      obtain ⟨hc₁, hc₂⟩ := hc_iff.mp hc
      have hsub := (ih (QuotSMulTop.map_injective_of_exact_of_isSMulRegular hi₁ he₁ hc₂)
        (QuotSMulTop.map_surjective c hp₁) (QuotSMulTop.map_exact c he₁ hp₁)
        (QuotSMulTop.map_injective_of_exact_of_isSMulRegular hi₂ he₂ hc₁)
        (QuotSMulTop.map_surjective c hp₂) (QuotSMulTop.map_exact c he₂ hp₂)).mp hw
      exact ⟨⟨hc₁, hsub.1⟩, ⟨hc₂, hsub.2⟩⟩
    · rintro ⟨⟨hc₁, hw₁⟩, ⟨hc₂, hw₂⟩⟩
      have hc := hc_iff.mpr ⟨hc₁, hc₂⟩
      have hsub := (ih (QuotSMulTop.map_injective_of_exact_of_isSMulRegular hi₁ he₁ hc₂)
        (QuotSMulTop.map_surjective c hp₁) (QuotSMulTop.map_exact c he₁ hp₁)
        (QuotSMulTop.map_injective_of_exact_of_isSMulRegular hi₂ he₂ hc₁)
        (QuotSMulTop.map_surjective c hp₂) (QuotSMulTop.map_exact c he₂ hp₂)).mpr ⟨hw₁, hw₂⟩
      exact ⟨hc, hsub⟩

private lemma exact_comp_mulComm (M : Type v) [AddCommGroup M] [Module R M] (a b : R) :
    let e : QuotSMulTop (b * a) M ≃ₗ[R] QuotSMulTop (a * b) M :=
      Submodule.quotEquivOfEq _ _ (by rw [mul_comm])
    Function.Exact (e.toLinearMap ∘ₗ QuotSMulTop.mulInl M b a)
      (QuotSMulTop.mulProj M b a ∘ₗ e.symm.toLinearMap) := by
  intro e q
  rw [LinearMap.coe_comp, Function.comp_apply, Set.mem_range]
  constructor
  · intro hq
    obtain ⟨q', hq'⟩ := (QuotSMulTop.exact_mulInl_mulProj M b a (e.symm q)).mp hq
    refine ⟨q', ?_⟩
    rw [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, hq',
      e.apply_symm_apply]
  · rintro ⟨q', rfl⟩
    rw [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,
      e.symm_apply_apply]
    exact (QuotSMulTop.exact_mulInl_mulProj M b a _).mpr ⟨q', rfl⟩

private lemma ofList_append_mul_le_left (u v : List R) (a b : R) :
    Ideal.ofList (u ++ (a * b) :: v) ≤ Ideal.ofList (u ++ a :: v) := by
  rw [Ideal.ofList_append, Ideal.ofList_append, Ideal.ofList_cons, Ideal.ofList_cons]
  refine sup_le_sup_left (sup_le_sup_right ?_ _) _
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩

private lemma ofList_mul_ofList_le_append_mul (u v : List R) (a b : R) :
    Ideal.ofList (u ++ a :: v) * Ideal.ofList (u ++ b :: v) ≤
      Ideal.ofList (u ++ (a * b) :: v) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  have hmem_uv : ∀ z ∈ Ideal.ofList u ⊔ Ideal.ofList v,
      z ∈ Ideal.ofList (u ++ (a * b) :: v) := by
    intro z hz
    rw [Ideal.ofList_append, Ideal.ofList_cons]
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact add_mem (Ideal.mem_sup_left hz₁) (Ideal.mem_sup_right (Ideal.mem_sup_right hz₂))
  have hx' : x ∈ (Ideal.ofList u ⊔ Ideal.ofList v) ⊔ Ideal.span {a} := by
    rw [Ideal.ofList_append, Ideal.ofList_cons] at hx
    simpa [sup_assoc, sup_comm, sup_left_comm] using hx
  have hy' : y ∈ (Ideal.ofList u ⊔ Ideal.ofList v) ⊔ Ideal.span {b} := by
    rw [Ideal.ofList_append, Ideal.ofList_cons] at hy
    simpa [sup_assoc, sup_comm, sup_left_comm] using hy
  rcases Submodule.mem_sup.mp hx' with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases Submodule.mem_sup.mp hy' with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  obtain ⟨ca, rfl⟩ := Ideal.mem_span_singleton.mp hx₂
  obtain ⟨cb, rfl⟩ := Ideal.mem_span_singleton.mp hy₂
  have h1 : x₁ * (y₁ + b * cb) ∈ Ideal.ofList (u ++ (a * b) :: v) :=
    Ideal.mul_mem_right _ _ (hmem_uv x₁ hx₁)
  have h2 : (a * ca) * y₁ ∈ Ideal.ofList (u ++ (a * b) :: v) :=
    Ideal.mul_mem_left _ _ (hmem_uv y₁ hy₁)
  have h3 : (a * ca) * (b * cb) ∈ Ideal.ofList (u ++ (a * b) :: v) := by
    have hab : a * b ∈ Ideal.ofList (u ++ (a * b) :: v) := by
      rw [Ideal.ofList_append, Ideal.ofList_cons]
      exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (a * b)))
    have heq : (a * ca) * (b * cb) = (ca * cb) * (a * b) := by ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ hab
  have hexp : (x₁ + a * ca) * (y₁ + b * cb) =
      x₁ * (y₁ + b * cb) + (a * ca) * y₁ + (a * ca) * (b * cb) := by ring
  rw [hexp]
  exact add_mem (add_mem h1 h2) h3

namespace RingTheory.Sequence

/-- Initial-slot form of Kaplansky's multiplicative-slot equivalence: `(a * b) :: v` is weakly
`M`-regular if and only if both `a :: v` and `b :: v` are weakly `M`-regular. -/
theorem isWeaklyRegular_mul_cons_iff (M : Type v) [AddCommGroup M] [Module R M]
    (a b : R) (v : List R) :
    IsWeaklyRegular M ((a * b) :: v) ↔
      IsWeaklyRegular M (a :: v) ∧ IsWeaklyRegular M (b :: v) := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff]
  let e : QuotSMulTop (b * a) M ≃ₗ[R] QuotSMulTop (a * b) M :=
    Submodule.quotEquivOfEq _ _ (by rw [mul_comm])
  have hp₂ : Function.Surjective (QuotSMulTop.mulProj M b a ∘ₗ e.symm.toLinearMap) :=
    (QuotSMulTop.mulProj_surjective M b a).comp e.symm.surjective
  have he₂ : Function.Exact (e.toLinearMap ∘ₗ QuotSMulTop.mulInl M b a)
      (QuotSMulTop.mulProj M b a ∘ₗ e.symm.toLinearMap) :=
    exact_comp_mulComm M a b
  constructor
  · rintro ⟨hab, hv⟩
    obtain ⟨ha, hb⟩ := IsSMulRegular.mul_iff.mp hab
    have hi₂ : Function.Injective (e.toLinearMap ∘ₗ QuotSMulTop.mulInl M b a) :=
      e.injective.comp (QuotSMulTop.mulInl_injective_of_isSMulRegular b ha)
    have hv_pair := (isWeaklyRegular_iff_of_shortExact_pair v
      (QuotSMulTop.mulInl_injective_of_isSMulRegular a hb)
      (QuotSMulTop.mulProj_surjective M a b)
      (QuotSMulTop.exact_mulInl_mulProj M a b)
      hi₂ hp₂ he₂).mp hv
    exact ⟨⟨ha, hv_pair.1⟩, ⟨hb, hv_pair.2⟩⟩
  · rintro ⟨⟨ha, hva⟩, ⟨hb, hvb⟩⟩
    have hi₂ : Function.Injective (e.toLinearMap ∘ₗ QuotSMulTop.mulInl M b a) :=
      e.injective.comp (QuotSMulTop.mulInl_injective_of_isSMulRegular b ha)
    have hv := (isWeaklyRegular_iff_of_shortExact_pair v
      (QuotSMulTop.mulInl_injective_of_isSMulRegular a hb)
      (QuotSMulTop.mulProj_surjective M a b)
      (QuotSMulTop.exact_mulInl_mulProj M a b)
      hi₂ hp₂ he₂).mpr ⟨hva, hvb⟩
    exact ⟨IsSMulRegular.mul_iff.mpr ⟨ha, hb⟩, hv⟩

/-- **Kaplansky's multiplicative-slot equivalence** for weakly regular sequences: over any
commutative ring `R` and `R`-module `M`, `u ++ (a * b) :: v` is weakly `M`-regular if and only if
both `u ++ a :: v` and `u ++ b :: v` are weakly `M`-regular. -/
theorem isWeaklyRegular_append_mul_iff (M : Type v) [AddCommGroup M] [Module R M]
    (u v : List R) (a b : R) :
    IsWeaklyRegular M (u ++ (a * b) :: v) ↔
      IsWeaklyRegular M (u ++ a :: v) ∧ IsWeaklyRegular M (u ++ b :: v) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_append_iff, isWeaklyRegular_append_iff,
    isWeaklyRegular_mul_cons_iff]
  tauto

/-- Trailing-slot specialization of `RingTheory.Sequence.isWeaklyRegular_append_mul_iff`:
`u ++ [a * b]` is weakly `M`-regular if and only if both `u ++ [a]` and `u ++ [b]` are weakly
`M`-regular. -/
theorem isWeaklyRegular_append_mul_singleton_iff (M : Type v) [AddCommGroup M] [Module R M]
    (u : List R) (a b : R) :
    IsWeaklyRegular M (u ++ [a * b]) ↔
      IsWeaklyRegular M (u ++ [a]) ∧ IsWeaklyRegular M (u ++ [b]) :=
  isWeaklyRegular_append_mul_iff M u [] a b

/-- If both `u ++ a :: v` and `u ++ b :: v` are `M`-regular, then `u ++ (a * b) :: v` is
`M`-regular. -/
theorem IsRegular.append_mul {M : Type v} [AddCommGroup M] [Module R M]
    {u v : List R} {a b : R}
    (ha : IsRegular M (u ++ a :: v)) (hb : IsRegular M (u ++ b :: v)) :
    IsRegular M (u ++ (a * b) :: v) := by
  refine ⟨(isWeaklyRegular_append_mul_iff M u v a b).mpr
    ⟨ha.toIsWeaklyRegular, hb.toIsWeaklyRegular⟩, fun htop ↦ ha.top_ne_smul ?_⟩
  exact le_antisymm (htop.trans_le (Submodule.smul_mono_left (ofList_append_mul_le_left u v a b)))
    le_top

/-- If `u ++ (a * b) :: v` is `M`-regular, then at least one of the factor sequences
`u ++ a :: v` or `u ++ b :: v` is `M`-regular (and both are weakly `M`-regular). -/
theorem IsRegular.or_of_append_mul {M : Type v} [AddCommGroup M] [Module R M]
    {u v : List R} {a b : R}
    (hab : IsRegular M (u ++ (a * b) :: v)) :
    IsRegular M (u ++ a :: v) ∨ IsRegular M (u ++ b :: v) := by
  obtain ⟨hwa, hwb⟩ := (isWeaklyRegular_append_mul_iff M u v a b).mp hab.toIsWeaklyRegular
  by_contra! hnot
  have htop_a : (⊤ : Submodule R M) = Ideal.ofList (u ++ a :: v) • ⊤ := by
    by_contra hne
    exact hnot.1 ⟨hwa, hne⟩
  have htop_b : (⊤ : Submodule R M) = Ideal.ofList (u ++ b :: v) • ⊤ := by
    by_contra hne
    exact hnot.2 ⟨hwb, hne⟩
  have hprod : (⊤ : Submodule R M) =
      (Ideal.ofList (u ++ a :: v) * Ideal.ofList (u ++ b :: v)) • ⊤ := by
    rw [mul_smul, ← htop_b, ← htop_a]
  exact hab.top_ne_smul (le_antisymm
    (hprod.trans_le (Submodule.smul_mono_left (ofList_mul_ofList_le_append_mul u v a b))) le_top)

/-- Sharp properness criterion for `RingTheory.Sequence.IsRegular` in Kaplansky's multiplicative
slot theorem: provided both `(u, a, v) M ≠ M` and `(u, b, v) M ≠ M`, the sequence
`u ++ (a * b) :: v` is `M`-regular if and only if both `u ++ a :: v` and `u ++ b :: v` are
`M`-regular. -/
theorem isRegular_append_mul_iff_of_top_ne_smul {M : Type v} [AddCommGroup M] [Module R M]
    {u v : List R} {a b : R}
    (ha_ne : (⊤ : Submodule R M) ≠ Ideal.ofList (u ++ a :: v) • ⊤)
    (hb_ne : (⊤ : Submodule R M) ≠ Ideal.ofList (u ++ b :: v) • ⊤) :
    IsRegular M (u ++ (a * b) :: v) ↔
      IsRegular M (u ++ a :: v) ∧ IsRegular M (u ++ b :: v) := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ ha.append_mul hb⟩
  obtain ⟨hwa, hwb⟩ := (isWeaklyRegular_append_mul_iff M u v a b).mp hab.toIsWeaklyRegular
  exact ⟨⟨hwa, ha_ne⟩, ⟨hwb, hb_ne⟩⟩

/-- Ideal-containment form of Kaplansky's multiplicative-slot equivalence for `IsRegular`: if all
entries of `u`, `v`, and `a, b` belong to an ideal `I` with `I • ⊤ ≠ ⊤` in `M`, then
`u ++ (a * b) :: v` is `M`-regular if and only if both `u ++ a :: v` and `u ++ b :: v` are
`M`-regular. -/
theorem isRegular_append_mul_iff_of_mem_ideal {M : Type v} [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : (⊤ : Submodule R M) ≠ I • ⊤)
    {u v : List R} {a b : R}
    (hu : ∀ r ∈ u, r ∈ I) (hv : ∀ r ∈ v, r ∈ I) (ha : a ∈ I) (hb : b ∈ I) :
    IsRegular M (u ++ (a * b) :: v) ↔
      IsRegular M (u ++ a :: v) ∧ IsRegular M (u ++ b :: v) := by
  have hle : ∀ {x : R}, x ∈ I → Ideal.ofList (u ++ x :: v) ≤ I := fun hx ↦ by
    rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hr
    rcases hr with hru | rfl | hrv
    · exact hu r hru
    · exact hx
    · exact hv r hrv
  exact isRegular_append_mul_iff_of_top_ne_smul
    (fun htop ↦ hI (le_antisymm (htop.trans_le (Submodule.smul_mono_left (hle ha))) le_top))
    (fun htop ↦ hI (le_antisymm (htop.trans_le (Submodule.smul_mono_left (hle hb))) le_top))

/-- Jacobson-radical form of Kaplansky's multiplicative-slot equivalence for `IsRegular` on a
nontrivial finitely generated `R`-module `M`. -/
theorem isRegular_append_mul_iff_of_mem_jacobson_annihilator
    {M : Type v} [AddCommGroup M] [Module R M] [Nontrivial M] [Module.Finite R M]
    {u v : List R} {a b : R}
    (hu : ∀ r ∈ u, r ∈ (Module.annihilator R M).jacobson)
    (hv : ∀ r ∈ v, r ∈ (Module.annihilator R M).jacobson)
    (ha : a ∈ (Module.annihilator R M).jacobson)
    (hb : b ∈ (Module.annihilator R M).jacobson) :
    IsRegular M (u ++ (a * b) :: v) ↔
      IsRegular M (u ++ a :: v) ∧ IsRegular M (u ++ b :: v) :=
  isRegular_append_mul_iff_of_mem_ideal
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator le_rfl) hu hv ha hb

end RingTheory.Sequence

/-- Maximal-ideal form of Kaplansky's multiplicative-slot equivalence for `IsRegular` on a
nontrivial finitely generated module over a commutative local ring. -/
theorem IsLocalRing.isRegular_append_mul_iff_of_mem_maximalIdeal
    {M : Type v} [IsLocalRing R] [AddCommGroup M] [Module R M] [Nontrivial M] [Module.Finite R M]
    {u v : List R} {a b : R}
    (hu : ∀ r ∈ u, r ∈ IsLocalRing.maximalIdeal R)
    (hv : ∀ r ∈ v, r ∈ IsLocalRing.maximalIdeal R)
    (ha : a ∈ IsLocalRing.maximalIdeal R)
    (hb : b ∈ IsLocalRing.maximalIdeal R) :
    RingTheory.Sequence.IsRegular M (u ++ (a * b) :: v) ↔
      RingTheory.Sequence.IsRegular M (u ++ a :: v) ∧
        RingTheory.Sequence.IsRegular M (u ++ b :: v) :=
  RingTheory.Sequence.isRegular_append_mul_iff_of_mem_jacobson_annihilator
    (fun r hr ↦ IsLocalRing.maximalIdeal_le_jacobson _ (hu r hr))
    (fun r hr ↦ IsLocalRing.maximalIdeal_le_jacobson _ (hv r hr))
    (IsLocalRing.maximalIdeal_le_jacobson _ ha)
    (IsLocalRing.maximalIdeal_le_jacobson _ hb)

end KaplanskyMulSlot

/-! ### Unconditional bidirectional power permanence -/

section PowerPermanence

variable {R : Type u} [CommRing R]

namespace RingTheory.Sequence

/-- Entrywise exponentiation `(rs[0] ^ e 0, …, rs[n - 1] ^ e (n - 1))` of a finite list
`rs : List R` along an exponent tuple `e : Fin rs.length → ℕ`. -/
def powList (rs : List R) (e : Fin rs.length → ℕ) : List R :=
  List.ofFn (fun i : Fin rs.length ↦ rs[i] ^ e i)

theorem powList_def (rs : List R) (e : Fin rs.length → ℕ) :
    powList rs e = List.ofFn (fun i : Fin rs.length ↦ rs[i] ^ e i) :=
  rfl

@[simp, grind =]
theorem length_powList (rs : List R) (e : Fin rs.length → ℕ) :
    (powList rs e).length = rs.length :=
  List.length_ofFn

@[simp, grind =]
theorem getElem_powList (rs : List R) (e : Fin rs.length → ℕ) (i : ℕ)
    (hi : i < (powList rs e).length) :
    (powList rs e)[i] = rs[i]'(length_powList rs e ▸ hi) ^ e ⟨i, length_powList rs e ▸ hi⟩ :=
  List.getElem_ofFn _

@[simp, grind =]
theorem powList_nil (e : Fin ([] : List R).length → ℕ) :
    powList ([] : List R) e = [] :=
  rfl

@[simp, grind =]
theorem powList_cons (r : R) (rs : List R) (e : Fin (r :: rs).length → ℕ) :
    powList (r :: rs) e = r ^ e 0 :: powList rs (fun i ↦ e i.succ) :=
  List.ofFn_succ

end RingTheory.Sequence

private lemma sup_pow_add_sub_one_le (I J : Ideal R) (n m : ℕ) :
    (I ⊔ J) ^ (n + m - 1) ≤ I ^ n ⊔ J ^ m := by
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  refine Finset.sup_le fun i hi ↦ ?_
  by_cases hni : n ≤ i
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right hni).trans le_sup_left))
  · refine Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
    have hi_lt : i < n + m - 1 + 1 := Finset.mem_range.mp hi
    omega

private lemma ofList_powList_le_ofList (rs : List R) {e : Fin rs.length → ℕ}
    (he : ∀ i, e i ≠ 0) :
    Ideal.ofList (RingTheory.Sequence.powList rs e) ≤ Ideal.ofList rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [RingTheory.Sequence.powList_cons, Ideal.ofList_cons, Ideal.ofList_cons]
    refine sup_le_sup ?_ (ih (fun i ↦ he i.succ))
    rw [← Ideal.span_singleton_pow]
    exact Ideal.pow_le_self (he 0)

/-- Pigeonhole ideal-power bound: for any finite sequence `rs : List R` and positive exponents
`∀ i, e i ≠ 0`, `(Ideal.ofList rs) ^ (1 + ∑ i, (e i - 1)) ≤ Ideal.ofList (powList rs e)`. -/
theorem Ideal.ofList_pow_le_ofList_powList (rs : List R) {e : Fin rs.length → ℕ}
    (he : ∀ i, e i ≠ 0) :
    Ideal.ofList rs ^ (1 + ∑ i : Fin rs.length, (e i - 1)) ≤
      Ideal.ofList (RingTheory.Sequence.powList rs e) := by
  induction rs with
  | nil =>
    simp [Ideal.ofList_nil]
  | cons r rs ih =>
    have hsum : (∑ i : Fin (r :: rs).length, (e i - 1)) =
        (e 0 - 1) + ∑ i : Fin rs.length, (e i.succ - 1) :=
      Fin.sum_univ_succ (fun i : Fin (rs.length + 1) ↦ e i - 1)
    rw [hsum, Ideal.ofList_cons, RingTheory.Sequence.powList_cons, Ideal.ofList_cons]
    set S := 1 + ∑ i : Fin rs.length, (e i.succ - 1)
    have he0 : 1 ≤ e 0 := Nat.one_le_iff_ne_zero.mpr (he 0)
    have hexp : 1 + ((e 0 - 1) + ∑ i : Fin rs.length, (e i.succ - 1)) = e 0 + S - 1 := by
      dsimp only [S]
      omega
    rw [hexp]
    refine (sup_pow_add_sub_one_le _ _ (e 0) S).trans (sup_le_sup ?_ ?_)
    · rw [Ideal.span_singleton_pow]
    · exact ih (fun i ↦ he i.succ)

private lemma ideal_pow_smul_top_eq_top {M : Type v} [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : I • (⊤ : Submodule R M) = ⊤) :
    ∀ n : ℕ, (I ^ n) • (⊤ : Submodule R M) = ⊤
  | 0 => by rw [pow_zero, one_smul]
  | n + 1 => by rw [pow_succ, mul_smul, hI, ideal_pow_smul_top_eq_top hI n]

/-- Module-expansion properness is unconditionally preserved under positive entrywise powers:
for any `R`-module `M` and `∀ i, e i ≠ 0`,
`(Ideal.ofList (powList rs e) • ⊤ : Submodule R M) = ⊤ ↔`
`(Ideal.ofList rs • ⊤ : Submodule R M) = ⊤`. -/
theorem Ideal.smul_top_powList_eq_top_iff (M : Type v) [AddCommGroup M] [Module R M]
    (rs : List R) {e : Fin rs.length → ℕ} (he : ∀ i, e i ≠ 0) :
    (Ideal.ofList (RingTheory.Sequence.powList rs e) • ⊤ : Submodule R M) = ⊤ ↔
      (Ideal.ofList rs • ⊤ : Submodule R M) = ⊤ := by
  constructor
  · intro hpow
    exact top_le_iff.mp
      (hpow.symm.trans_le (Submodule.smul_mono_left (ofList_powList_le_ofList rs he)))
  · intro hrs
    have hpow := ideal_pow_smul_top_eq_top hrs (1 + ∑ i : Fin rs.length, (e i - 1))
    exact top_le_iff.mp
      (hpow.symm.trans_le (Submodule.smul_mono_left (Ideal.ofList_pow_le_ofList_powList rs he)))

namespace RingTheory.Sequence

private lemma isWeaklyRegular_append_pow_iff (M : Type v) [AddCommGroup M] [Module R M]
    (u v : List R) (a : R) {m : ℕ} (hm : m ≠ 0) :
    IsWeaklyRegular M (u ++ (a ^ m) :: v) ↔ IsWeaklyRegular M (u ++ a :: v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', isWeaklyRegular_append_mul_iff, ih (Nat.succ_ne_zero k), and_self]

/-- **Unconditional bidirectional power permanence** for weakly regular sequences: for any
commutative ring `R`, `R`-module `M`, list `rs : List R`, and positive exponents `∀ i, e i ≠ 0`,
`powList rs e` is weakly `M`-regular if and only if `rs` is weakly `M`-regular. -/
theorem isWeaklyRegular_powList_iff (M : Type v) [AddCommGroup M] [Module R M]
    (rs : List R) {e : Fin rs.length → ℕ} (he : ∀ i, e i ≠ 0) :
    IsWeaklyRegular M (powList rs e) ↔ IsWeaklyRegular M rs := by
  induction rs generalizing M with
  | nil => simp
  | cons r rs ih =>
    rw [powList_cons]
    have hhead := isWeaklyRegular_append_pow_iff M [] (powList rs (fun i ↦ e i.succ)) r (he 0)
    simp only [List.nil_append] at hhead
    rw [hhead, isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff,
      ih (QuotSMulTop r M) (fun i ↦ he i.succ)]

/-- **Unconditional bidirectional power permanence** for `M`-regular sequences: for any commutative
ring `R`, `R`-module `M`, list `rs : List R`, and positive exponents `∀ i, e i ≠ 0`,
`powList rs e` is `M`-regular if and only if `rs` is `M`-regular. -/
theorem isRegular_powList_iff (M : Type v) [AddCommGroup M] [Module R M]
    (rs : List R) {e : Fin rs.length → ℕ} (he : ∀ i, e i ≠ 0) :
    IsRegular M (powList rs e) ↔ IsRegular M rs := by
  rw [isRegular_iff, isRegular_iff, isWeaklyRegular_powList_iff M rs he,
    ne_eq, ne_eq, eq_comm (a := (⊤ : Submodule R M)),
    eq_comm (a := (⊤ : Submodule R M)), Ideal.smul_top_powList_eq_top_iff M rs he]

private lemma powList_const (rs : List R) (k : ℕ) :
    powList rs (fun _ ↦ k) = rs.map (· ^ k) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp

/-- Uniform-exponent specialization of `RingTheory.Sequence.isWeaklyRegular_powList_iff`: for
`k ≠ 0`, `rs.map (· ^ k)` is weakly `M`-regular if and only if `rs` is weakly `M`-regular. -/
theorem isWeaklyRegular_map_pow_iff (M : Type v) [AddCommGroup M] [Module R M]
    (rs : List R) {k : ℕ} (hk : k ≠ 0) :
    IsWeaklyRegular M (rs.map (· ^ k)) ↔ IsWeaklyRegular M rs := by
  rw [← powList_const rs k]
  exact isWeaklyRegular_powList_iff M rs (fun _ ↦ hk)

/-- Uniform-exponent specialization of `RingTheory.Sequence.isRegular_powList_iff`: for `k ≠ 0`,
`rs.map (· ^ k)` is `M`-regular if and only if `rs` is `M`-regular. -/
theorem isRegular_map_pow_iff (M : Type v) [AddCommGroup M] [Module R M]
    (rs : List R) {k : ℕ} (hk : k ≠ 0) :
    IsRegular M (rs.map (· ^ k)) ↔ IsRegular M rs := by
  rw [← powList_const rs k]
  exact isRegular_powList_iff M rs (fun _ ↦ hk)

/-- If `rs ++ [b]` is weakly `M`-regular and `∀ i, e i ≠ 0`, then for every `j : ℕ`, `b ^ j` is
regular on `M ⧸ (Ideal.ofList (powList rs e) • ⊤)`. -/
theorem IsWeaklyRegular.isSMulRegular_quotient_powList_pow
    {M : Type v} [AddCommGroup M] [Module R M]
    {rs : List R} {b : R} (h : IsWeaklyRegular M (rs ++ [b]))
    {e : Fin rs.length → ℕ} (he : ∀ i, e i ≠ 0) (j : ℕ) :
    IsSMulRegular (M ⧸ (Ideal.ofList (powList rs e) • ⊤ : Submodule R M)) (b ^ j) := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [pow_zero]
    exact IsSMulRegular.one _
  · let e' : Fin (rs ++ [b]).length → ℕ := fun i ↦
      if hi : (i : ℕ) < rs.length then e ⟨i, hi⟩ else j
    have he' : ∀ i, e' i ≠ 0 := fun i ↦ by
      dsimp only [e']
      split_ifs with hi
      · exact he ⟨i, hi⟩
      · exact hj
    have hpow_eq : powList (rs ++ [b]) e' = powList rs e ++ [b ^ j] := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        rw [getElem_powList]
        by_cases hk : k < rs.length
        · have hk_pow : k < (powList rs e).length := by simpa using hk
          rw [List.getElem_append_left hk_pow, getElem_powList]
          simp [e', hk, List.getElem_append_left hk]
        · have hk_eq : k = rs.length := by
            simp only [length_powList, List.length_append, List.length_singleton] at hk₁
            omega
          subst hk_eq
          simp [e']
    have hreg := (isWeaklyRegular_powList_iff M (rs ++ [b]) he').mpr h
    rw [hpow_eq, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hreg
    exact hreg.2

end RingTheory.Sequence

end PowerPermanence

/-! ### Unit-diagonal lower-triangular shear invariance -/

section TriangularShear

variable {R : Type u} [CommRing R]

/-- Under a unit-diagonal lower-triangular relation `ss[i] - uᵢ * rs[i] ∈ Ideal.ofList (rs.take i)`
with `IsUnit uᵢ`, all prefix ideals `Ideal.ofList (ss.take k)` and `Ideal.ofList (rs.take k)`
(`k ≤ rs.length`) coincide. -/
theorem Ideal.ofList_take_eq_of_triangular {rs ss : List R} (h_len : ss.length = rs.length)
    (h_tri : ∀ (i : ℕ) (hi : i < rs.length),
      ∃ u : R, IsUnit u ∧ ss[i]'(h_len ▸ hi) - u * rs[i] ∈ Ideal.ofList (rs.take i))
    {k : ℕ} (hk : k ≤ rs.length) :
    Ideal.ofList (ss.take k) = Ideal.ofList (rs.take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < rs.length := Nat.lt_of_succ_le hk
    have hk_lt_s : k < ss.length := h_len ▸ hk_lt
    have ihk := ih (Nat.le_of_lt hk_lt)
    rw [List.take_add_one, List.take_add_one,
      List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hk_lt_s,
      Option.toList_some, Option.toList_some,
      Ideal.ofList_append, Ideal.ofList_append,
      Ideal.ofList_singleton, Ideal.ofList_singleton, ihk]
    obtain ⟨u, hu, hmem⟩ := h_tri k hk_lt
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : u * rs[k] ∈ Ideal.ofList (rs.take k) ⊔ Ideal.span {rs[k]} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩)
      have h2 : ss[k] - u * rs[k] ∈ Ideal.ofList (rs.take k) ⊔ Ideal.span {rs[k]} :=
        Ideal.mem_sup_left hmem
      simpa using add_mem h2 h1
    · rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨u₀, rfl⟩ := hu
      have h1 : ss[k] ∈ Ideal.ofList (rs.take k) ⊔ Ideal.span {ss[k]} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have h2 : ss[k] - (u₀ : R) * rs[k] ∈ Ideal.ofList (rs.take k) ⊔ Ideal.span {ss[k]} :=
        Ideal.mem_sup_left hmem
      have h3 : (u₀ : R) * rs[k] ∈ Ideal.ofList (rs.take k) ⊔ Ideal.span {ss[k]} := by
        simpa using sub_mem h1 h2
      have h4 := Ideal.mul_mem_left _ (↑u₀⁻¹ : R) h3
      simpa [← mul_assoc] using h4

/-- Under a unit-diagonal lower-triangular relation between equal-length lists `rs` and `ss`, the
generated ideals `Ideal.ofList ss` and `Ideal.ofList rs` coincide. -/
theorem Ideal.ofList_eq_of_triangular {rs ss : List R} (h_len : ss.length = rs.length)
    (h_tri : ∀ (i : ℕ) (hi : i < rs.length),
      ∃ u : R, IsUnit u ∧ ss[i]'(h_len ▸ hi) - u * rs[i] ∈ Ideal.ofList (rs.take i)) :
    Ideal.ofList ss = Ideal.ofList rs := by
  have h := Ideal.ofList_take_eq_of_triangular h_len h_tri le_rfl
  rwa [List.take_of_length_le h_len.le, List.take_length] at h

namespace RingTheory.Sequence

/-- **Unit-diagonal lower-triangular shear invariance** for weakly regular sequences: if `ss` and
`rs` have the same length and `ss[i] - uᵢ * rs[i] ∈ Ideal.ofList (rs.take i)` for units `uᵢ`, then
`ss` is weakly `M`-regular if and only if `rs` is weakly `M`-regular. -/
theorem isWeaklyRegular_iff_of_triangular (M : Type v) [AddCommGroup M] [Module R M]
    {rs ss : List R} (h_len : ss.length = rs.length)
    (h_tri : ∀ (i : ℕ) (hi : i < rs.length),
      ∃ u : R, IsUnit u ∧ ss[i]'(h_len ▸ hi) - u * rs[i] ∈ Ideal.ofList (rs.take i)) :
    IsWeaklyRegular M ss ↔ IsWeaklyRegular M rs := by
  rw [isWeaklyRegular_iff, isWeaklyRegular_iff]
  constructor
  · intro hs i hi
    have his : i < ss.length := h_len ▸ hi
    have htake : Ideal.ofList (ss.take i) = Ideal.ofList (rs.take i) :=
      Ideal.ofList_take_eq_of_triangular h_len h_tri (Nat.le_of_lt hi)
    have hsi : IsSMulRegular (M ⧸ (Ideal.ofList (rs.take i) • ⊤ : Submodule R M)) ss[i] := by
      have h0 := hs i his
      rwa [htake] at h0
    obtain ⟨u, _, hmem⟩ := h_tri i hi
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hsi ⊢
    intro x hx
    apply hsi x
    have hsub : (ss[i] - u * rs[i]) • x ∈ Ideal.ofList (rs.take i) • (⊤ : Submodule R M) :=
      Submodule.smul_mem_smul hmem Submodule.mem_top
    have hur : (u * rs[i]) • x ∈ Ideal.ofList (rs.take i) • (⊤ : Submodule R M) := by
      rw [mul_smul]
      exact Submodule.smul_mem _ u hx
    simpa [sub_smul] using add_mem hsub hur
  · intro hr i his
    have hi : i < rs.length := h_len ▸ his
    have htake : Ideal.ofList (ss.take i) = Ideal.ofList (rs.take i) :=
      Ideal.ofList_take_eq_of_triangular h_len h_tri (Nat.le_of_lt hi)
    rw [htake]
    have hri := hr i hi
    obtain ⟨_, ⟨u₀, rfl⟩, hmem⟩ := h_tri i hi
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hri ⊢
    intro x hx
    apply hri x
    have hsub : (ss[i] - (u₀ : R) * rs[i]) • x ∈ Ideal.ofList (rs.take i) • (⊤ : Submodule R M) :=
      Submodule.smul_mem_smul hmem Submodule.mem_top
    have hur : ((u₀ : R) * rs[i]) • x ∈ Ideal.ofList (rs.take i) • (⊤ : Submodule R M) := by
      simpa [sub_smul] using sub_mem hx hsub
    have hinv := Submodule.smul_mem _ (↑u₀⁻¹ : R) hur
    simpa [smul_smul, ← mul_assoc] using hinv

/-- **Unit-diagonal lower-triangular shear invariance** for `M`-regular sequences: if `ss` and `rs`
have the same length and `ss[i] - uᵢ * rs[i] ∈ Ideal.ofList (rs.take i)` for units `uᵢ`, then `ss`
is `M`-regular if and only if `rs` is `M`-regular. -/
theorem isRegular_iff_of_triangular (M : Type v) [AddCommGroup M] [Module R M]
    {rs ss : List R} (h_len : ss.length = rs.length)
    (h_tri : ∀ (i : ℕ) (hi : i < rs.length),
      ∃ u : R, IsUnit u ∧ ss[i]'(h_len ▸ hi) - u * rs[i] ∈ Ideal.ofList (rs.take i)) :
    IsRegular M ss ↔ IsRegular M rs := by
  rw [isRegular_iff, isRegular_iff, isWeaklyRegular_iff_of_triangular M h_len h_tri,
    Ideal.ofList_eq_of_triangular h_len h_tri]

private lemma exists_unit_shear_single_slot (u v : List R) (a : R) {z : R}
    (hz : z ∈ Ideal.ofList u) :
    ∀ (i : ℕ) (hi : i < (u ++ a :: v).length),
      ∃ w : R, IsUnit w ∧
        (u ++ (a + z) :: v)[i]'(by simpa using hi) - w * (u ++ a :: v)[i] ∈
          Ideal.ofList ((u ++ a :: v).take i) := by
  intro i hi
  refine ⟨1, isUnit_one, ?_⟩
  rw [one_mul]
  rcases lt_trichotomy i u.length with hlt | rfl | hgt
  · simp [List.getElem_append_left hlt]
  · simp [hz]
  · obtain ⟨k, rfl⟩ : ∃ k, i = u.length + 1 + k := ⟨i - (u.length + 1), by omega⟩
    have h1 : u.length ≤ u.length + 1 + k := by omega
    have hsub : u.length + 1 + k - u.length = k + 1 := by omega
    simp [List.getElem_append_right h1, hsub]

/-- Elementary single-slot prefix shear for weakly regular sequences: adding an element
`z ∈ Ideal.ofList u` to the slot immediately after `u` preserves weak `M`-regularity. -/
theorem isWeaklyRegular_append_add_cons_iff (M : Type v) [AddCommGroup M] [Module R M]
    (u v : List R) (a : R) {z : R} (hz : z ∈ Ideal.ofList u) :
    IsWeaklyRegular M (u ++ (a + z) :: v) ↔ IsWeaklyRegular M (u ++ a :: v) :=
  isWeaklyRegular_iff_of_triangular M (by simp) (exists_unit_shear_single_slot u v a hz)

/-- Elementary single-slot prefix shear for `M`-regular sequences: adding an element
`z ∈ Ideal.ofList u` to the slot immediately after `u` preserves `M`-regularity. -/
theorem isRegular_append_add_cons_iff (M : Type v) [AddCommGroup M] [Module R M]
    (u v : List R) (a : R) {z : R} (hz : z ∈ Ideal.ofList u) :
    IsRegular M (u ++ (a + z) :: v) ↔ IsRegular M (u ++ a :: v) :=
  isRegular_iff_of_triangular M (by simp) (exists_unit_shear_single_slot u v a hz)

end RingTheory.Sequence

end TriangularShear

/-! ### Concrete `[Nontrivial]` transformation and properness separation witnesses -/

section Witnesses

/-- Over `ℤ`, the product singleton sequence `[(1 : ℤ) * 2]` is `ℤ`-regular. -/
theorem Int.isRegular_one_mul_two : RingTheory.Sequence.IsRegular ℤ [(1 : ℤ) * 2] := by
  rw [one_mul, RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨IsSMulRegular.of_ne_zero (by decide), fun h ↦ ?_⟩
  have hmem : (1 : ℤ) ∈ Ideal.ofList [(2 : ℤ)] • (⊤ : Submodule ℤ ℤ) := by
    rw [← h]
    trivial
  rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨z, -, hz⟩ := hmem
  change 2 * z = 1 at hz
  omega

/-- Over `ℤ`, the unit factor sequence `[(1 : ℤ)]` is weakly `ℤ`-regular. -/
theorem Int.isWeaklyRegular_singleton_one : RingTheory.Sequence.IsWeaklyRegular ℤ [(1 : ℤ)] :=
  (RingTheory.Sequence.isWeaklyRegular_singleton_iff ℤ (1 : ℤ)).mpr (IsSMulRegular.one ℤ)

/-- Over `ℤ`, the unit factor sequence `[(1 : ℤ)]` is not `ℤ`-regular because `1 • ℤ = ℤ`,
witnessing that `IsRegular.or_of_append_mul` cannot unconditionally conclude `M`-regularity of both
factors when a unit factor occurs. -/
theorem Int.not_isRegular_singleton_one : ¬ RingTheory.Sequence.IsRegular ℤ [(1 : ℤ)] := by
  rw [RingTheory.Sequence.isRegular_iff]
  rintro ⟨_, hne⟩
  exact hne (by rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul, one_smul])

/-- Over `ℤ`, the sequence `[(2 : ℤ), 4]` is not weakly `ℤ`-regular because `4` annihilates the
nonzero residue class of `1` in `ℤ ⧸ 2ℤ`. -/
theorem Int.not_isWeaklyRegular_two_four :
    ¬ RingTheory.Sequence.IsWeaklyRegular ℤ [(2 : ℤ), 4] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  rintro ⟨_, h4⟩
  have hzero : (4 : ℤ) • (Submodule.Quotient.mk (1 : ℤ) : QuotSMulTop (2 : ℤ) ℤ) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨2, trivial, by decide⟩
  have hmk1 := h4.right_eq_zero_of_smul hzero
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hmk1
  obtain ⟨z, -, hz⟩ := hmk1
  change 2 * z = 1 at hz
  omega

/-- Over the bivariate polynomial ring `MvPolynomial (Fin 2) ℤ`, the power-sheared sequence
`[X 0 ^ 2, X 1 ^ 3 + X 0 ^ 2]` is regular on `MvPolynomial (Fin 2) ℤ`. -/
theorem MvPolynomial.isRegular_X_zero_sq_X_one_cube_add_sq :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℤ)
      [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 2,
        MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 2] := by
  let x₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have hcoord : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℤ) [x₀, x₁] := by
    simpa [x₀, x₁] using
      MvPolynomial.isRegular_map_X (R := ℤ) ([0, 1] : List (Fin 2)) (by decide)
  let e : Fin ([x₀, x₁] : List (MvPolynomial (Fin 2) ℤ)).length → ℕ := ![2, 3]
  have he : ∀ i, e i ≠ 0 := by
    intro i
    fin_cases i <;> decide
  have hpow := (RingTheory.Sequence.isRegular_powList_iff (MvPolynomial (Fin 2) ℤ)
    [x₀, x₁] he).mpr hcoord
  have hpow_eq : RingTheory.Sequence.powList ([x₀, x₁] : List (MvPolynomial (Fin 2) ℤ)) e =
      [x₀ ^ 2, x₁ ^ 3] := by
    simp [RingTheory.Sequence.powList, e]
  rw [hpow_eq] at hpow
  have hmem : x₀ ^ 2 ∈ Ideal.ofList [x₀ ^ 2] := by
    rw [Ideal.ofList_singleton]
    exact Ideal.mem_span_singleton_self _
  exact (RingTheory.Sequence.isRegular_append_add_cons_iff (MvPolynomial (Fin 2) ℤ)
    [x₀ ^ 2] [] (x₁ ^ 3) hmem).mpr hpow

end Witnesses
