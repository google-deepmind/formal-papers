/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.ModularUnits

import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore

/-!
# Kubert–Lang Converse Theorem for Modular Units on $X(N)$

For any level $N \ge 1$ coprime to $6$ such that $N = 1$ or $N$ is a prime power, Kubert and
Lang proved that every modular unit on the modular curve $X(N)$ is, up to a nonzero scalar
constant, a product of Siegel functions $g_a(\tau)$ indexed by nonzero elements
$a \in (\mathbb{Z}/N\mathbb{Z})^2 \setminus \{0\}$ whose exponents satisfy the four quadratic
and linear congruence relations modulo $N$ and $12$.

This module states the Kubert–Lang converse theorem as the canonical `megatheorem`
`PaperLib.ModularForm.kubertLang_modularUnit_representation`, derives its full equivalence and
congruence subgroup specialization as `@[megatheorem_corollary]` corollaries, and proves
unconditional base cases, nontrivial level-`5` and level-`35` modular-unit witnesses, and
hypothesis-sharpness results under standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.kubertLangExponents`: the additive subgroup of level-`N` integer exponent
  vectors satisfying the four Kubert–Lang congruence relations modulo `N` and `12`.

## Main results

* `PaperLib.ModularForm.kubertLang_modularUnit_representation`: canonical `megatheorem` stating
  that for `Nat.Coprime N 6` and `N = 1 ∨ IsPrimePow N`, every modular unit
  `u : modularUnitSubgroup (CongruenceSubgroup.Gamma N)` agrees on `ℍ` with
  `c * ∏_{a ≠ 0} g_{a/N}(τ)^{m_a}` for some `c : ℂˣ` and `m : kubertLangExponents N`.
* `PaperLib.ModularForm.kubertLang_modularUnit_iff`: `@[megatheorem_corollary]` iff characterization
  of `IsModularUnit (CongruenceSubgroup.Gamma N) f` for `Nat.Coprime N 6` and
  `N = 1 ∨ IsPrimePow N`.
* `PaperLib.ModularForm.exists_siegelProd_eq_of_isModularUnit_of_Gamma_le`:
  `@[megatheorem_corollary]` Siegel-product representation for modular units of any subgroup
  `H ≥ Γ(N)` with `Nat.Coprime N 6` and `N = 1 ∨ IsPrimePow N`.
* `PaperLib.ModularForm.kubertLang_constantUnit_representation`: unconditional representation for
  constant modular units at arbitrary level `N` under standard Lean axioms.
* `PaperLib.ModularForm.kubertLang_modularUnit_representation_one`: unconditional base case at
  level `N = 1` under standard Lean axioms.
* `PaperLib.ModularForm.exists_nonconstant_modularUnit_Gamma_five`: unconditional non-constant
  modular-unit witness on `X(5)` admitting a nonzero exponent vector in `kubertLangExponents 5`
  under standard Lean axioms.
* `PaperLib.ModularForm.not_forall_meromorphicFunction_Gamma_five_siegelProd`: sharpness witness at
  level `N = 5` showing that interior zeros/poles obstruct Siegel-product representations under
  standard Lean axioms.
* `PaperLib.ModularForm.not_kubertLang_forward_Gamma_two`: sharpness witness at level `N = 2` for
  the coprimality condition `Nat.Coprime N 6` under standard Lean axioms.

## References

* D. S. Kubert & S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer-Verlag, New York–Berlin (1981), Ch. 4, Thm. 1.3, p. 83.
* Elvira Lupoian, *Modular Units on $X_{1}( p)$ and Quotients of the Cuspidal Group*,
  arXiv:2502.04084 (2025) (source licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane TauCeti.RiemannSurface
open scoped MatrixGroups OnePoint

open ModularForm

namespace PaperLib.ModularForm

/-- The additive subgroup of level-`N` (`N ≥ 1`) integer exponent vectors `m : (Fin 2 → ZMod N) → ℤ`
satisfying the four Kubert–Lang quadratic and linear congruence relations modulo `N` and `12`. -/
def kubertLangExponents (N : ℕ) [NeZero N] : AddSubgroup ((Fin 2 → ZMod N) → ℤ) where
  carrier := {m |
    ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * ((a 0).val : ℤ) ^ 2) ∧
    ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * ((a 1).val : ℤ) ^ 2) ∧
    ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
    ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), m a)}
  zero_mem' := by simp
  add_mem' {m₁ m₂} hm₁ hm₂ := by
    rcases hm₁ with ⟨h₀, h₁, h₀₁, h₁₂⟩
    rcases hm₂ with ⟨h₀', h₁', h₀₁', h₁₂'⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using dvd_add h₀ h₀'
    · simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using dvd_add h₁ h₁'
    · simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using dvd_add h₀₁ h₀₁'
    · simpa only [Pi.add_apply, Finset.sum_add_distrib] using dvd_add h₁₂ h₁₂'
  neg_mem' {m} hm := by
    rcases hm with ⟨h₀, h₁, h₀₁, h₁₂⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, dvd_neg] using h₀
    · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, dvd_neg] using h₁
    · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, dvd_neg] using h₀₁
    · simpa only [Pi.neg_apply, Finset.sum_neg_distrib, dvd_neg] using h₁₂

/-- Membership in `kubertLangExponents N` unfolds to the four Kubert–Lang congruences. -/
theorem mem_kubertLangExponents {N : ℕ} [NeZero N] {m : (Fin 2 → ZMod N) → ℤ} :
    m ∈ kubertLangExponents N ↔
      ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a * ((a 0).val : ℤ) ^ 2) ∧
      ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a * ((a 1).val : ℤ) ^ 2) ∧
      ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
      ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), m a) :=
  Iff.rfl

/-- **Kubert–Lang Converse Theorem (D. S. Kubert & S. Lang, *Modular Units*, Grundlehren der
mathematischen Wissenschaften 244, Springer-Verlag, New York–Berlin, 1981, Ch. 4, Thm. 1.3,
p. 83).** For any level `N ≥ 1` coprime to `6` such that `N = 1` or `N` is a prime power, every
modular unit `u` on `X(N)` agrees on `ℍ` with a nonzero constant multiple of a product of Siegel
functions `g_{a/N}(τ)^{m_a}` over `a ∈ (ZMod N)² \ {0}` for an exponent family
`m : kubertLangExponents N`. -/
megatheorem kubertLang_modularUnit_representation {N : ℕ} [NeZero N] (hN : Nat.Coprime N 6)
    (hNpp : N = 1 ∨ IsPrimePow N) (u : modularUnitSubgroup (CongruenceSubgroup.Gamma N)) :
    ∃ (c : ℂˣ) (m : kubertLangExponents N),
      ∀ τ : ℍ,
        u.val.val (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
          ((c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            TauCeti.ModularForm.siegelFunction
              (fun j ↦ ((a j).val : ℝ) / N) τ ^ (m : (Fin 2 → ZMod N) → ℤ) a :
              OnePoint ℂ)

/-- **Full Kubert–Lang Characterization of Modular Units on `X(N)`.** For `Nat.Coprime N 6`
and `N = 1 ∨ IsPrimePow N`, a function `f : ℍ → ℂ` is a modular unit for `Γ(N)` if and only if
it is a nonzero constant multiple of a Siegel-function product satisfying the Kubert–Lang
congruences. -/
@[megatheorem_corollary]
theorem kubertLang_modularUnit_iff {N : ℕ} [NeZero N] (hN : Nat.Coprime N 6)
    (hNpp : N = 1 ∨ IsPrimePow N) (f : ℍ → ℂ) :
    IsModularUnit (CongruenceSubgroup.Gamma N) f ↔
      ∃ (c : ℂˣ) (m : (Fin 2 → ZMod N) → ℤ),
        ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a * ((a 0).val : ℤ) ^ 2) ∧
        ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a * ((a 1).val : ℤ) ^ 2) ∧
        ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
        ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a) ∧
        ∀ τ : ℍ,
          f τ = (c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / N) τ ^ m a := by
  constructor
  · intro hf
    obtain ⟨u, hu, huf⟩ := (isModularUnit_def (CongruenceSubgroup.Gamma N) f).mp hf
    obtain ⟨c, ⟨m, hm⟩, hrep⟩ := kubertLang_modularUnit_representation hN hNpp ⟨u, hu⟩
    obtain ⟨h₀, h₁, h₀₁, h₁₂⟩ := mem_kubertLangExponents.mp hm
    refine ⟨c, m, h₀, h₁, h₀₁, h₁₂, fun τ ↦ ?_⟩
    exact OnePoint.coe_injective ((huf τ).symm.trans (hrep τ))
  · rintro ⟨c, m, h₀, h₁, h₀₁, h₁₂, hrep⟩
    let s : Finset (Fin 2 → ZMod N) := (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0)
    have ha : ∀ a ∈ s, ¬ ((N : ℤ) ∣ ((a 0).val : ℤ) ∧ (N : ℤ) ∣ ((a 1).val : ℤ)) := by
      intro a ha_mem ⟨hd0, hd1⟩
      have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha_mem).2
      apply ha_ne
      ext j
      fin_cases j
      · have hlt := ZMod.val_lt (a 0)
        have h0 : (a 0).val = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd0) hlt
        exact (ZMod.val_eq_zero (a 0)).mp h0
      · have hlt := ZMod.val_lt (a 1)
        have h1 : (a 1).val = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd1) hlt
        exact (ZMod.val_eq_zero (a 1)).mp h1
    have hprod : IsModularUnit (CongruenceSubgroup.Gamma N) fun τ : ℍ ↦
        ∏ a ∈ s, TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / N) τ ^ m a :=
      isModularUnit_siegelProd_of_kubertLang hN s (fun a j ↦ ((a j).val : ℤ)) m ha h₀ h₁ h₀₁ h₁₂
    obtain ⟨u, hu, huf⟩ := (isModularUnit_def (CongruenceSubgroup.Gamma N) _).mp hprod
    let cu : (MeromorphicFunction
        ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
      Units.map (algebraMap ℂ (MeromorphicFunction
        ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom c
    refine (isModularUnit_def (CongruenceSubgroup.Gamma N) f).mpr
      ⟨cu * u, (modularUnitSubgroup _).mul_mem (mem_modularUnitSubgroup.mpr fun z ↦ by
        simp [cu, c.ne_zero]) hu, fun τ ↦ ?_⟩
    have huτ := mem_modularUnitSubgroup.mp hu τ
    have hcu : (cu : MeromorphicFunction
          ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
          ((c : ℂ) : OnePoint ℂ) := by
      simp [cu]
    rw [Units.val_mul, MeromorphicFunction.mul_apply
      (by rw [hcu]; exact OnePoint.coe_ne_infty _) huτ.2,
      MeromorphicFunction.finitePart_of_eq_coe hcu,
      MeromorphicFunction.finitePart_of_eq_coe (huf τ), hrep τ]

/-- **Descent to Congruence Subgroups Containing `Γ(N)`.** If `Nat.Coprime N 6`,
`N = 1 ∨ IsPrimePow N`, and `Γ(N) ≤ H`, every modular unit for `H` has a Kubert–Lang
Siegel-function product representation at level `N`. -/
@[megatheorem_corollary]
theorem exists_siegelProd_eq_of_isModularUnit_of_Gamma_le {N : ℕ} [NeZero N] (hN : Nat.Coprime N 6)
    (hNpp : N = 1 ∨ IsPrimePow N) {H : Subgroup SL(2, ℤ)} (hGH : CongruenceSubgroup.Gamma N ≤ H)
    {f : ℍ → ℂ} (hf : IsModularUnit H f) :
    ∃ (c : ℂˣ) (m : (Fin 2 → ZMod N) → ℤ),
      ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a * ((a 0).val : ℤ) ^ 2) ∧
      ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a * ((a 1).val : ℤ) ^ 2) ∧
      ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
      ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        m a) ∧
      ∀ τ : ℍ,
        f τ = (c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / N) τ ^ m a :=
  (kubertLang_modularUnit_iff hN hNpp f).mp (isModularUnit_of_le hGH hf)

/-- **Unconditional Constant-Unit Representation.** At any level `N ≥ 1`, every nonzero constant
modular unit admits the Kubert–Lang representation with exponent vector `0` under standard Lean
axioms. -/
theorem kubertLang_constantUnit_representation {N : ℕ} [NeZero N]
    (u : modularUnitSubgroup (CongruenceSubgroup.Gamma N))
    (hu : u ∈ constantUnits (CongruenceSubgroup.Gamma N)) :
    ∃ (c : ℂˣ) (m : kubertLangExponents N),
      m = 0 ∧
      ∀ τ : ℍ,
        u.val.val (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
          ((c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            TauCeti.ModularForm.siegelFunction
              (fun j ↦ ((a j).val : ℝ) / N) τ ^ (m : (Fin 2 → ZMod N) → ℤ) a :
              OnePoint ℂ) := by
  obtain ⟨c, hc⟩ := mem_constantUnits.mp hu
  refine ⟨c, 0, rfl, fun τ ↦ ?_⟩
  have hτ := DFunLike.congr_fun hc (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))
  simpa using hτ.symm

/-- **Unconditional Level-`1` Base Case.** At level `N = 1`, `Nat.Coprime 1 6` holds and every
modular unit on `X(1)` admits the Kubert–Lang Siegel-product representation under standard Lean
axioms. -/
theorem kubertLang_modularUnit_representation_one
    (u : modularUnitSubgroup (CongruenceSubgroup.Gamma 1)) :
    ∃ (c : ℂˣ) (m : kubertLangExponents 1),
      ∀ τ : ℍ,
        u.val.val (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
          ((c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 1)).filter (· ≠ 0),
            TauCeti.ModularForm.siegelFunction
              (fun j ↦ ((a j).val : ℝ) / (1 : ℕ)) τ ^ (m : (Fin 2 → ZMod 1) → ℤ) a :
              OnePoint ℂ) := by
  have hu : u ∈ constantUnits (CongruenceSubgroup.Gamma 1) := by
    rw [constantUnits_Gamma_one_eq_top]
    exact Subgroup.mem_top u
  obtain ⟨c, m, -, hrep⟩ := kubertLang_constantUnit_representation u hu
  exact ⟨c, m, hrep⟩

/-- **Sharpness of Interior Nonvanishing at Level `5`.** Even when `Nat.Coprime 5 6` holds, a
nonzero meromorphic function on `X(5)` with no poles on `ℍ` that vanishes at an interior point
cannot equal a constant multiple of a Siegel-function product of level `5`. -/
theorem not_forall_meromorphicFunction_Gamma_five_siegelProd :
    ∃ G : MeromorphicFunction
      ((CongruenceSubgroup.Gamma 5).map sl2zToPSL2R).CompactifiedQuotient,
      G ≠ 0 ∧
      (∀ τ : ℍ,
        G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) ≠ ∞) ∧
      (∃ τ₀ : ℍ,
        G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ₀)) =
          ((0 : ℂ) : OnePoint ℂ)) ∧
      ¬ ∃ (c : ℂˣ) (m : (Fin 2 → ZMod 5) → ℤ),
        ∀ τ : ℍ,
          G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
            ((c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 5)).filter (· ≠ 0),
              TauCeti.ModularForm.siegelFunction (fun j ↦ ((a j).val : ℝ) / (5 : ℕ)) τ ^ m a :
                OnePoint ℂ) := by
  obtain ⟨G, hG0, -, hGneInfty, hGρ, hGnot⟩ :=
    exists_meromorphicFunction_Gamma_five_zero_interior_not_siegelProd.{0}
  refine ⟨G, hG0, hGneInfty, ⟨UpperHalfPlane.ρ, hGρ⟩, fun ⟨c, m, hrep⟩ ↦ ?_⟩
  have ha : ∀ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 5)).filter (· ≠ 0),
      ¬ ((5 : ℤ) ∣ ((a 0).val : ℤ) ∧ (5 : ℤ) ∣ ((a 1).val : ℤ)) := by
    intro a ha ⟨hd0, hd1⟩
    apply (Finset.mem_filter.mp ha).2
    ext j
    fin_cases j
    · have hlt : (a 0).val < 5 := ZMod.val_lt (a 0)
      have h0 : (a 0).val = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd0) hlt
      exact (ZMod.val_eq_zero (a 0)).mp h0
    · have hlt : (a 1).val < 5 := ZMod.val_lt (a 1)
      have h1 : (a 1).val = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd1) hlt
      exact (ZMod.val_eq_zero (a 1)).mp h1
  obtain ⟨z, hz⟩ := hGnot c ((Finset.univ : Finset (Fin 2 → ZMod 5)).filter (· ≠ 0))
    (fun a j ↦ ((a j).val : ℤ)) m ha
  exact hz (hrep z)

/-- **Sharpness of `Nat.Coprime N 6` at Level `2`.** Without `Nat.Coprime N 6`, the Kubert–Lang
congruence conditions at `N = 2` fail to guarantee invariance under `Γ(2)`. -/
theorem not_kubertLang_forward_Gamma_two :
    ∃ (s : Finset (Fin 2)) (a : Fin 2 → Fin 2 → ℤ) (m : Fin 2 → ℤ),
      (∀ i ∈ s, ¬ ((2 : ℤ) ∣ a i 0 ∧ (2 : ℤ) ∣ a i 1)) ∧
      ((2 : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2) ∧
      ((2 : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2) ∧
      ((2 : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) ∧
      ((12 : ℤ) ∣ ∑ i ∈ s, m i) ∧
      (¬ ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ,
        (∏ i ∈ s, TauCeti.ModularForm.siegelFunction (fun j ↦ (a i j : ℝ) / (2 : ℕ))
            ↑(γ • τ) ^ m i) =
          ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (fun j ↦ (a i j : ℝ) / (2 : ℕ))
            τ ^ m i) ∧
      ¬ IsModularUnit (CongruenceSubgroup.Gamma 2) fun τ : ℍ ↦
        ∏ i ∈ s, TauCeti.ModularForm.siegelFunction (fun j ↦ (a i j : ℝ) / (2 : ℕ)) τ ^ m i := by
  have ha0 : (fun j : Fin 2 ↦ ((![0, 1] j : ℤ) : ℝ) / (2 : ℕ)) = ![0, 1 / 2] := by
    ext j; fin_cases j <;> norm_num
  have ha1 : (fun j : Fin 2 ↦ ((![1, 0] j : ℤ) : ℝ) / (2 : ℕ)) = ![1 / 2, 0] := by
    ext j; fin_cases j <;> norm_num
  have hnot_inv :
      ¬ ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ,
        (∏ i ∈ (Finset.univ : Finset (Fin 2)),
          TauCeti.ModularForm.siegelFunction
            (fun j ↦ ((![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) i j : ℝ) / (2 : ℕ))
            ↑(γ • τ) ^ (![6, -6] : Fin 2 → ℤ) i) =
          ∏ i ∈ (Finset.univ : Finset (Fin 2)),
            TauCeti.ModularForm.siegelFunction
              (fun j ↦ ((![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) i j : ℝ) / (2 : ℕ))
              τ ^ (![6, -6] : Fin 2 → ℤ) i := by
    intro hinv
    have heq := hinv (ModularGroup.T ^ (2 : ℤ))
      (CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl) UpperHalfPlane.I
    have hsmul : ((ModularGroup.T ^ (2 : ℤ) • UpperHalfPlane.I : ℍ) : ℂ) =
        (UpperHalfPlane.I : ℂ) + 1 + 1 := by
      rw [show (2 : ℤ) = 1 + 1 by rfl, _root_.zpow_add, zpow_one, mul_smul, modular_T_smul,
        modular_T_smul]
      simp only [coe_vadd]; push_cast; ring
    have hg0 :
        TauCeti.ModularForm.siegelFunction ![0, 1 / 2] ((UpperHalfPlane.I : ℂ) + 1 + 1) ^
            (6 : ℤ) =
          TauCeti.ModularForm.siegelFunction ![0, 1 / 2] UpperHalfPlane.I ^ (6 : ℤ) := by
      rw [TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one,
        TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one, ← mul_assoc, mul_zpow,
        ← Complex.exp_add,
        show Real.pi * Complex.I / 6 + Real.pi * Complex.I / 6 = Real.pi * Complex.I / 3 by ring,
        show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast, ← Complex.exp_natCast_mul,
        show ((6 : ℕ) : ℂ) * (Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
          push_cast; ring,
        Complex.exp_two_pi_mul_I, one_mul]
    have hg1 :
        TauCeti.ModularForm.siegelFunction ![1 / 2, 0] ((UpperHalfPlane.I : ℂ) + 1 + 1) ^
            (-6 : ℤ) =
          -TauCeti.ModularForm.siegelFunction ![1 / 2, 0] UpperHalfPlane.I ^ (-6 : ℤ) := by
      rw [TauCeti.ModularForm.siegelFunction_half_zero_apply_add_one,
        TauCeti.ModularForm.siegelFunction_half_half_apply_add_one, ← mul_assoc, mul_zpow,
        ← Complex.exp_add,
        show Real.pi * Complex.I / 6 + -(Real.pi * Complex.I / 3) =
          -(Real.pi * Complex.I / 6) by ring,
        show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast,
        ← Complex.exp_natCast_mul,
        show ((6 : ℕ) : ℂ) * -(Real.pi * Complex.I / 6) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg_pi_mul_I]
      norm_num
    have hg0_ne : TauCeti.ModularForm.siegelFunction ![0, 1 / 2] UpperHalfPlane.I ≠ 0 := by
      refine TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ ?_) UpperHalfPlane.I.im_pos
      have h1 : (1 / 2 : ℝ) = (s 1 : ℝ) := by simpa using congrFun hs 1
      have h2 : (2 * s 1 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (s 1 : ℝ) = 1)
      omega
    have hg1_ne : TauCeti.ModularForm.siegelFunction ![1 / 2, 0] UpperHalfPlane.I ≠ 0 := by
      refine TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ ?_) UpperHalfPlane.I.im_pos
      have h0 : (1 / 2 : ℝ) = (s 0 : ℝ) := by simpa using congrFun hs 0
      have h2 : (2 * s 0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (s 0 : ℝ) = 1)
      omega
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ha0, ha1,
      hsmul] at heq
    rw [hg0, hg1, mul_neg] at heq
    have heq0 := eq_neg_iff_add_eq_zero.mp heq.symm
    rw [← two_mul] at heq0
    exact mul_ne_zero (zpow_ne_zero _ hg0_ne) (zpow_ne_zero _ hg1_ne)
      ((mul_eq_zero.mp heq0).resolve_left two_ne_zero)
  refine ⟨Finset.univ, ![![0, 1], ![1, 0]], ![6, -6], fun i _ ↦ by fin_cases i <;> decide,
    by decide, by decide, by decide, by decide, hnot_inv, fun hunit ↦
      hnot_inv ((isModularUnit_iff_mdifferentiable (CongruenceSubgroup.Gamma 2)).mp hunit).2.2.1⟩

private theorem sum_filter_ne_zero_two_point {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    {p q : Fin 2 → ZMod N} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q)
    (f : (Fin 2 → ZMod N) → α) (hf : ∀ a, a ≠ p → a ≠ q → f a = 0) :
    ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), f a = f p + f q := by
  rw [← Finset.sum_subset (s₁ := ({p, q} : Finset (Fin 2 → ZMod N)))
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hp, hq])
    (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2),
    Finset.sum_pair hpq]

private theorem exists_nonconstant_modularUnit_of_kubertLangExponents {N : ℕ} [NeZero N]
    (hN : Nat.Coprime N 6) (m : kubertLangExponents N)
    (hne : ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      ((m : (Fin 2 → ZMod N) → ℤ) a : ℝ) *
        bernoulliFun 2 (((a 0).val : ℝ) / (N : ℕ)) ≠ 0) :
    ∃ u : modularUnitSubgroup (CongruenceSubgroup.Gamma N),
      u ∉ constantUnits (CongruenceSubgroup.Gamma N) ∧
      ∀ τ : ℍ,
        u.val.val (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
          (((1 : ℂˣ) : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            TauCeti.ModularForm.siegelFunction
              (fun j ↦ ((a j).val : ℝ) / (N : ℕ)) τ ^
                (m : (Fin 2 → ZMod N) → ℤ) a : OnePoint ℂ) := by
  let s : Finset (Fin 2 → ZMod N) := (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0)
  have ha : ∀ a ∈ s, ¬ ((N : ℤ) ∣ ((a 0).val : ℤ) ∧ (N : ℤ) ∣ ((a 1).val : ℤ)) := by
    intro a ha_mem ⟨hd0, hd1⟩
    apply (Finset.mem_filter.mp ha_mem).2
    ext j
    fin_cases j
    · exact (ZMod.val_eq_zero (a 0)).mp
        (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd0) (ZMod.val_lt (a 0)))
    · exact (ZMod.val_eq_zero (a 1)).mp
        (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd1) (ZMod.val_lt (a 1)))
  obtain ⟨h₀, h₁, h₀₁, h₁₂⟩ := mem_kubertLangExponents.mp m.property
  have hprod : IsModularUnit (CongruenceSubgroup.Gamma N) fun τ : ℍ ↦
      ∏ a ∈ s, TauCeti.ModularForm.siegelFunction
        (fun j ↦ (((a j).val : ℤ) : ℝ) / N) τ ^ (m : (Fin 2 → ZMod N) → ℤ) a :=
    isModularUnit_siegelProd_of_kubertLang hN s (fun a j ↦ ((a j).val : ℤ)) m ha h₀ h₁ h₀₁ h₁₂
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := (isModularUnit_def (CongruenceSubgroup.Gamma N) _).mp hprod
  refine ⟨⟨u₀, hu₀⟩, ?_, fun τ ↦ ?_⟩
  · intro hu_const
    obtain ⟨c, hc⟩ := mem_constantUnits.mp hu_const
    obtain ⟨D, -, hDσ⟩ :=
      ((CongruenceSubgroup.Gamma N).isCuspPoint_map_sl2zToPSL2R_smul_infty 1).exists_cuspDatum
        (σ := 1) (by simp)
    have hr : ∀ a ∈ s, ∀ t : Fin 2 → ℤ,
        (fun j : Fin 2 ↦ ((a j).val : ℝ) / (N : ℕ)) ≠ fun j ↦ (t j : ℝ) := by
      intro a ha_mem t ht
      have hdiv (j : Fin 2) : (N : ℤ) ∣ ((a j).val : ℤ) := ⟨t j, by
        have hj := congrFun ht j
        exact_mod_cast (by
          rw [← hj, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))] :
          ((a j).val : ℝ) = (N : ℝ) * (t j : ℝ))⟩
      exact ha a ha_mem ⟨hdiv 0, hdiv 1⟩
    obtain ⟨k, hk_ord, hk_real⟩ :=
      order_ofCusp_siegelProd s (fun a j ↦ ((a j).val : ℝ) / (N : ℕ)) m hr
        (fun τ ↦ by simpa using hu₀_eq τ) 1 D (by simp [hDσ])
    have hord_zero :
        MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
          (u₀ : MeromorphicFunction _) = 0 := by
      rw [← hc]
      exact MeromorphicFunction.order_algebraMap c.ne_zero
    have hk0 : k = 0 := WithTop.coe_injective (hk_ord.symm.trans hord_zero)
    have hfract (a : Fin 2 → ZMod N) :
        Int.fract (Matrix.vecMul (fun j ↦ ((a j).val : ℝ) / (N : ℕ))
          (((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) =
          ((a 0).val : ℝ) / (N : ℕ) := by
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.vecMul_one]
      exact Int.fract_eq_self.mpr ⟨by positivity,
        (div_lt_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (Nat.cast_lt.mpr (ZMod.val_lt _))⟩
    simp only [hfract, hk0, Int.cast_zero] at hk_real
    rcases mul_eq_zero.mp hk_real.symm with hw | hsum
    · exact D.width_pos.ne' (by linarith)
    · exact hne hsum
  · simpa using hu₀_eq τ

/-- **Non-Constant Modular-Unit Witness at Level `5`.** At the prime level `N = 5`, both
`Nat.Coprime 5 6` and `5 = 1 ∨ IsPrimePow 5` hold, and there exists a non-constant modular unit on
`X(5)` admitting a nonzero Kubert–Lang exponent vector `m ∈ kubertLangExponents 5` under standard
Lean axioms. -/
theorem exists_nonconstant_modularUnit_Gamma_five :
    (Nat.Coprime 5 6 ∧ (5 = 1 ∨ IsPrimePow 5)) ∧
      ∃ u : modularUnitSubgroup (CongruenceSubgroup.Gamma 5),
        u ∉ constantUnits (CongruenceSubgroup.Gamma 5) ∧
        ∃ (c : ℂˣ) (m : kubertLangExponents 5),
          m ≠ 0 ∧
          ∀ τ : ℍ,
            u.val.val (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
              ((c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 5)).filter (· ≠ 0),
                TauCeti.ModularForm.siegelFunction
                  (fun j ↦ ((a j).val : ℝ) / (5 : ℕ)) τ ^
                    (m : (Fin 2 → ZMod 5) → ℤ) a : OnePoint ℂ) := by
  let p : Fin 2 → ZMod 5 := ![1, 0]
  let q : Fin 2 → ZMod 5 := ![2, 0]
  have hp0 : p ≠ 0 := fun h ↦ by have := congrFun h 0; revert this; decide
  have hq0 : q ≠ 0 := fun h ↦ by have := congrFun h 0; revert this; decide
  have hpq : p ≠ q := fun h ↦ by have := congrFun h 0; revert this; decide
  let m₅ : (Fin 2 → ZMod 5) → ℤ := fun a ↦ if a = p ∨ a = q then 6 else 0
  have hm₅_zero (a : Fin 2 → ZMod 5) (hap : a ≠ p) (haq : a ≠ q) : m₅ a = 0 := by
    simp [m₅, hap, haq]
  have hm₅_p : m₅ p = 6 := by simp [m₅]
  have hm₅_q : m₅ q = 6 := by simp [m₅]
  have hp0v : (p 0).val = 1 := by decide
  have hp1v : (p 1).val = 0 := by decide
  have hq0v : (q 0).val = 2 := by decide
  have hq1v : (q 1).val = 0 := by decide
  have hm₅ : m₅ ∈ kubertLangExponents 5 := by
    refine mem_kubertLangExponents.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
        simp [hm₅_zero a hap haq]]
      rw [hm₅_p, hm₅_q, hp0v, hq0v]
      decide
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
        simp [hm₅_zero a hap haq]]
      rw [hm₅_p, hm₅_q, hp1v, hq1v]
      decide
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
        simp [hm₅_zero a hap haq]]
      rw [hm₅_p, hm₅_q, hp0v, hp1v, hq0v, hq1v]
      decide
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq m₅ hm₅_zero]
      rw [hm₅_p, hm₅_q]
      decide
  have hne : ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 5)).filter (· ≠ 0),
      (m₅ a : ℝ) * bernoulliFun 2 (((a 0).val : ℝ) / (5 : ℕ)) ≠ 0 := by
    rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
      simp [hm₅_zero a hap haq]]
    rw [hm₅_p, hm₅_q, hp0v, hq0v, bernoulliFun_two, bernoulliFun_two]
    norm_num
  obtain ⟨u, hu_nc, hu_eq⟩ :=
    exists_nonconstant_modularUnit_of_kubertLangExponents (N := 5) (by decide) ⟨m₅, hm₅⟩ hne
  refine ⟨⟨by decide, Or.inr Nat.prime_five.isPrimePow⟩, u, hu_nc, 1, ⟨m₅, hm₅⟩, ?_, hu_eq⟩
  intro hm0
  have hval : m₅ p = 0 := congrFun (congrArg Subtype.val hm0) p
  rw [hm₅_p] at hval
  norm_num at hval

private theorem kubertLang_primePower_boundary_witnesses :
    (Nat.Coprime 25 6 ∧ (25 = 1 ∨ IsPrimePow 25)) ∧
      (Nat.Coprime 35 6 ∧ ¬ (35 = 1 ∨ IsPrimePow 35)) ∧
      ∃ u : modularUnitSubgroup (CongruenceSubgroup.Gamma 35),
        u ∉ constantUnits (CongruenceSubgroup.Gamma 35) := by
  have h25pp : IsPrimePow 25 := ⟨5, 2, Nat.prime_iff.mp Nat.prime_five, by decide, by decide⟩
  have h35npp : ¬ (35 = 1 ∨ IsPrimePow 35) := by
    rintro (h1 | hpp)
    · norm_num at h1
    · obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff 35).mp hpp
      have hp5 : 5 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp
        (Nat.prime_five.dvd_of_dvd_pow (hpk ▸ by decide : 5 ∣ p ^ k))
      have hp7 : 7 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
        ((by decide : Nat.Prime 7).dvd_of_dvd_pow (hpk ▸ by decide : 7 ∣ p ^ k))
      norm_num [← hp5] at hp7
  let p : Fin 2 → ZMod 35 := ![6, 0]
  let q : Fin 2 → ZMod 35 := ![1, 0]
  have hp0 : p ≠ 0 := fun h ↦ by have := congrFun h 0; revert this; decide
  have hq0 : q ≠ 0 := fun h ↦ by have := congrFun h 0; revert this; decide
  have hpq : p ≠ q := fun h ↦ by have := congrFun h 0; revert this; decide
  let m₃₅ : (Fin 2 → ZMod 35) → ℤ := fun a ↦ if a = p then 12 else if a = q then -12 else 0
  have hm₃₅_zero (a : Fin 2 → ZMod 35) (hap : a ≠ p) (haq : a ≠ q) : m₃₅ a = 0 := by
    simp [m₃₅, hap, haq]
  have hm₃₅_p : m₃₅ p = 12 := by simp [m₃₅]
  have hm₃₅_q : m₃₅ q = -12 := by simp [m₃₅, hpq.symm]
  have hp0v : (p 0).val = 6 := by decide
  have hp1v : (p 1).val = 0 := by decide
  have hq0v : (q 0).val = 1 := by decide
  have hq1v : (q 1).val = 0 := by decide
  have hm₃₅ : m₃₅ ∈ kubertLangExponents 35 := by
    refine mem_kubertLangExponents.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
        simp [hm₃₅_zero a hap haq]]
      rw [hm₃₅_p, hm₃₅_q, hp0v, hq0v]
      decide
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
        simp [hm₃₅_zero a hap haq]]
      rw [hm₃₅_p, hm₃₅_q, hp1v, hq1v]
      decide
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
        simp [hm₃₅_zero a hap haq]]
      rw [hm₃₅_p, hm₃₅_q, hp0v, hp1v, hq0v, hq1v]
      decide
    · rw [sum_filter_ne_zero_two_point hp0 hq0 hpq m₃₅ hm₃₅_zero]
      rw [hm₃₅_p, hm₃₅_q]
      decide
  have hne : ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod 35)).filter (· ≠ 0),
      (m₃₅ a : ℝ) * bernoulliFun 2 (((a 0).val : ℝ) / (35 : ℕ)) ≠ 0 := by
    rw [sum_filter_ne_zero_two_point hp0 hq0 hpq _ fun a hap haq ↦ by
      simp [hm₃₅_zero a hap haq]]
    rw [hm₃₅_p, hm₃₅_q, hp0v, hq0v, bernoulliFun_two, bernoulliFun_two]
    norm_num
  obtain ⟨u, hu_nc, -⟩ :=
    exists_nonconstant_modularUnit_of_kubertLangExponents (N := 35) (by decide) ⟨m₃₅, hm₃₅⟩ hne
  exact ⟨⟨by decide, Or.inr h25pp⟩, ⟨by decide, h35npp⟩, u, hu_nc⟩

end PaperLib.ModularForm
