/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ZetaValue.QuadraticFundamentalDomain

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.NumberTheory.ZetaValue.ShintaniConeCycle
import PaperLib.NumberTheory.ZetaValue.ShintaniConeSeries
import PaperLib.NumberTheory.ZetaValue.ShintaniConeZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

/-!
# Shintani Analytic Continuation and Cocycle Evaluation of Partial Dedekind Zeta Values

This module evaluates the partial Dedekind zeta value $\zeta_K(-1, A)$ of an ideal class
$A \in \mathrm{Cl}(\mathcal{O}_K)$ of a real quadratic field $K$ in terms of the weight-$4$
Eisenstein $1$-cocycle `PaperLib.NumberTheory.weightFourCocycle` evaluated on the fundamental-unit
multiplication matrix `PaperLib.NumberTheory.unitBasisGL` and the ideal-basis quadratic form
`PaperLib.NumberTheory.idealBasisForm`.

Using the unimodular cone cycle constructed in
`PaperLib.NumberTheory.ZetaValue.ShintaniConeCycle`, we match the Dirichlet series of
`NumberField.partialDedekindZetaC K A s` with a finite sum of shifted Shintani cone zeta functions
on $\mathrm{Re}(s) > 1$, analytically continue to $s = -1$ via
`PaperLib.NumberTheory.eq_sum_shintaniConeZeta_neg_one`, and telescope the resulting finite cone
sum through `PaperLib.NumberTheory.weightFourCocycle_listProdMatE_closed`.

## Main results

- `PaperLib.NumberTheory.partialDedekindZetaC_neg_one_eq_cocycle`: evaluation of
  `NumberField.partialDedekindZetaC K A (-1)` via `PaperLib.NumberTheory.weightFourCocycle` for any
  fundamental unit $\varepsilon$ with $|\iota(\varepsilon)| > 1$.

## References

- H. Lang, *Über eine Gattung elementar-arithmetischer Klasseninvarianten reell-quadratischer
  Zahlkörper*, Journal für die reine und angewandte Mathematik **233** (1968), 123–175,
  DOI: `10.1515/crll.1968.233.123`.
- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI: `10.15083/00039702`, zbMATH: `0349.12007`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI: `10.5169/seals-48175`,
  zbMATH: `0334.12021`.
- R. Sczech, *Eisenstein cocycles for $\mathrm{GL}_2(\mathbb{Q})$ and values of $L$-functions in
  real quadratic fields*, Commentarii Mathematici Helvetici **67** (1992), no. 3, 363–382,
  DOI: `10.1007/bf02566508`.
-/

public section

open NumberField
open scoped nonZeroDivisors NumberField Topology

namespace PaperLib.NumberTheory

attribute [local instance] Classical.propDecidable

section AnalyticContinuationAndMain

variable {K : Type*} [Field K] [NumberField K]

private lemma absNorm_pos (𝔞 : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.property))

private lemma quadBasis_cone_eval (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {𝔞 : (Ideal (𝓞 K))⁰} (σ₂ : ℤˣ)
    (v : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (hv : IsQuadBasis hK ι σ₂ v) (p q : ℕ) :
    let Q := idealBasisForm K 𝔞 v
    let A : ℝ := ((σ₂ : ℤ) : ℝ) * (Q.a : ℝ)
    let α : ℝ := ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    let β : ℝ := conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    let pt : 𝓞 K := ((p + 1 : ℕ) : ℤ) • ((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      (q : ℤ) • ((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)
    0 < A ∧ 0 < α ∧ 0 < β ∧
      ((Algebra.norm ℤ pt).natAbs : ℝ) / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) =
        A * ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast absNorm_pos 𝔞
  have hσ0 : ((σ₂ : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or σ₂ with h | h <;> simp [h]
  have hA_eq : ((σ₂ : ℤ) : ℝ) * ((idealBasisForm K 𝔞 v).a : ℝ) =
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
    rw [idealBasisForm_a, Rat.cast_div, Rat.cast_natCast, ← emb_mul_conjEmb_ratCast hK ι]
    ring
  have hA_pos : 0 < ((σ₂ : ℤ) : ℝ) * ((idealBasisForm K 𝔞 v).a : ℝ) := by
    rw [hA_eq]
    exact div_pos (mul_pos hv.zero_inQuad.emb_pos hv.zero_inQuad.conjEmb_mul_pos) hN_pos
  have hα_pos : 0 < ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) :=
    div_pos hv.one_inQuad.emb_pos hv.zero_inQuad.emb_pos
  have hβ_pos : 0 < conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    have h := div_pos hv.one_inQuad.conjEmb_mul_pos hv.zero_inQuad.conjEmb_mul_pos
    simpa [mul_div_mul_left _ _ hσ0] using h
  refine ⟨hA_pos, hα_pos, hβ_pos, ?_⟩
  set pt : 𝓞 K := ((p + 1 : ℕ) : ℤ) • ((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
    (q : ℤ) • ((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)
  have hpt1 : ι (pt : K) = ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
      (((p + 1 : ℕ) : ℝ) + (q : ℝ) * (ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
        ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))) := by
    simp only [pt, map_add, zsmul_eq_mul, map_mul, Int.cast_natCast, map_natCast]
    field_simp [hv.zero_inQuad.emb_pos.ne']
  have hpt2 : ((σ₂ : ℤ) : ℝ) * conjEmb hK ι (pt : K) =
      (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) *
      (((p + 1 : ℕ) : ℝ) + (q : ℝ) * (conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
        conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))) := by
    have hv0_2_ne : conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) ≠ 0 := fun h0 ↦ by
      have := hv.zero_inQuad.conjEmb_mul_pos; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    simp only [pt, map_add, zsmul_eq_mul, map_mul, Int.cast_natCast, map_natCast]
    field_simp [hv0_2_ne]
  have hnorm_prod : ((σ₂ : ℤ) : ℝ) * (Algebra.norm ℤ pt : ℝ) =
      ι (pt : K) * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (pt : K)) := by
    have hmul := emb_mul_conjEmb_ratCast hK ι (pt : K)
    rw [← Algebra.coe_norm_int, Rat.cast_intCast] at hmul
    linear_combination -((σ₂ : ℤ) : ℝ) * hmul
  have hnorm_pos : 0 < ((σ₂ : ℤ) : ℝ) * (Algebra.norm ℤ pt : ℝ) := by
    rw [hnorm_prod, hpt1, hpt2]
    have h1 := hv.zero_inQuad.emb_pos
    have h2 := hv.zero_inQuad.conjEmb_mul_pos
    positivity
  have habs : ((Algebra.norm ℤ pt).natAbs : ℝ) = ((σ₂ : ℤ) : ℝ) * (Algebra.norm ℤ pt : ℝ) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    rcases Int.units_eq_one_or σ₂ with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hnorm_pos ⊢
      exact abs_of_pos hnorm_pos
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at hnorm_pos ⊢
      exact abs_of_neg (by linarith)
  rw [habs, hnorm_prod, hpt1, hpt2, hA_eq]
  field_simp [hN_pos.ne']

private lemma shintaniConeZeta_neg_one_quadBasis (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {𝔞 : (Ideal (𝓞 K))⁰} (σ₂ : ℤˣ)
    (v : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (hv : IsQuadBasis hK ι σ₂ v) :
    let Qpos : BinaryQuadForm ℚ := ((σ₂ : ℤ) : ℚ) • idealBasisForm K 𝔞 v
    let α : ℝ := ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    let β : ℝ := conjEmb hK ι (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
    (Qpos.a : ℂ) * shintaniConeZeta α β (-1) = (Qpos.shintaniNegOne : ℂ) := by
  dsimp only
  obtain ⟨hA_pos, hα_pos, hβ_pos, _⟩ := quadBasis_cone_eval hK ι σ₂ v hv 0 0
  set r₀ : K := (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set r₁ : K := (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set α : ℝ := ι r₁ / ι r₀
  set β : ℝ := conjEmb hK ι r₁ / conjEmb hK ι r₀
  set Q := idealBasisForm K 𝔞 v
  set Qpos : BinaryQuadForm ℚ := ((σ₂ : ℤ) : ℚ) • Q
  have hN_ne : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos 𝔞).ne'
  have hσ_ne : ((σ₂ : ℤ) : ℝ) ≠ 0 := by rcases Int.units_eq_one_or σ₂ with h | h <;> simp [h]
  have h1_ne : ι r₀ ≠ 0 := hv.zero_inQuad.emb_pos.ne'
  have h2_ne : conjEmb hK ι r₀ ≠ 0 := fun h0 ↦ by
    have := hv.zero_inQuad.conjEmb_mul_pos; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hA_neQ : Qpos.a ≠ 0 := by
    intro h0
    have hR : (Qpos.a : ℝ) = 0 := by exact_mod_cast h0
    simp only [Qpos, BinaryQuadForm.smul_a, Rat.cast_mul, Rat.cast_intCast] at hR
    linarith
  have hC_pos : 0 < (Qpos.c : ℝ) := by
    have hC_eq : (Qpos.c : ℝ) = ι r₁ * (((σ₂ : ℤ) : ℝ) * conjEmb hK ι r₁) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
      simp only [Qpos, Q, BinaryQuadForm.smul_c, idealBasisForm_c, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_div, Rat.cast_natCast]
      rw [show (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₁ from rfl,
        ← emb_mul_conjEmb_ratCast hK ι r₁]
      ring
    rw [hC_eq]
    exact div_pos (mul_pos hv.one_inQuad.emb_pos hv.one_inQuad.conjEmb_mul_pos)
      (by exact_mod_cast absNorm_pos 𝔞)
  have hC_neQ : Qpos.c ≠ 0 := by
    intro h0
    have hR : (Qpos.c : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hsum : α + β = (Qpos.b : ℝ) / (Qpos.a : ℝ) := by
    have htr : (Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁) : ℝ) =
        ι r₀ * conjEmb hK ι r₁ + conjEmb hK ι r₀ * ι r₁ := by
      rw [← emb_add_conjEmb_ratCast hK ι, conjEmb_apply hK ι, quadraticTraceConj_mul hK,
        quadraticTraceConj_involutive hK, map_mul, map_mul]
      simp only [← conjEmb_apply hK ι]
    have hnr0 : (Algebra.norm ℚ r₀ : ℝ) = ι r₀ * conjEmb hK ι r₀ :=
      (emb_mul_conjEmb_ratCast hK ι r₀).symm
    simp only [α, β, Qpos, Q, BinaryQuadForm.smul_a, BinaryQuadForm.smul_b, idealBasisForm_a,
      idealBasisForm_b, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast]
    rw [show (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₀ from rfl,
      show (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₁ from rfl, htr, hnr0]
    field_simp [h1_ne, h2_ne, hN_ne, hσ_ne]
    ring
  have hprod : α * β = (Qpos.c : ℝ) / (Qpos.a : ℝ) := by
    have hnr0 : (Algebra.norm ℚ r₀ : ℝ) = ι r₀ * conjEmb hK ι r₀ :=
      (emb_mul_conjEmb_ratCast hK ι r₀).symm
    have hnr1 : (Algebra.norm ℚ r₁ : ℝ) = ι r₁ * conjEmb hK ι r₁ :=
      (emb_mul_conjEmb_ratCast hK ι r₁).symm
    simp only [α, β, Qpos, Q, BinaryQuadForm.smul_a, BinaryQuadForm.smul_c, idealBasisForm_a,
      idealBasisForm_c, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast]
    rw [show (((v 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₀ from rfl,
      show (((v 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) = r₁ from rfl, hnr0, hnr1]
    field_simp [h1_ne, h2_ne, hN_ne, hσ_ne]
  have h := shintaniConeZeta_neg_one_of_sum_mul hα_pos hβ_pos hA_neQ hC_neQ hsum hprod
  rw [h, shintaniNegOne_def, ← BinaryQuadForm.shintaniNegOne_def]

private lemma partialDedekindZetaC_neg_one_of_cone_partition
    (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    {ι_idx : Type*} [Fintype ι_idx]
    (σ : ι_idx → ℤˣ)
    (v : ι_idx → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    (hv : ∀ i : ι_idx, IsQuadBasis hK ι (σ i) (v i))
    (hbij : ∀ n : ℕ, 0 < n →
      Nonempty ({I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
        {x : ι_idx × (ℕ × ℕ) //
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
            n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))})) :
    TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) =
      ((∑ i : ι_idx, (((σ i : ℤ) : ℚ) • idealBasisForm K 𝔞 (v i)).shintaniNegOne : ℚ) : ℂ) := by
  let Qpos : ι_idx → BinaryQuadForm ℚ := fun i ↦ ((σ i : ℤ) : ℚ) • idealBasisForm K 𝔞 (v i)
  let aR : ι_idx → ℝ := fun i ↦ ((Qpos i).a : ℝ)
  let α : ι_idx → ℝ := fun i ↦
    ι (((v i 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      ι (((v i 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let β : ι_idx → ℝ := fun i ↦
    conjEmb hK ι (((v i 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) /
      conjEmb hK ι (((v i 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  have hpos : ∀ i : ι_idx, 0 < aR i ∧ 0 < α i ∧ 0 < β i := fun i ↦ by
    obtain ⟨hA, hα, hβ, _⟩ := quadBasis_cone_eval hK ι (σ i) (v i) (hv i) 0 0
    exact ⟨by simpa [aR, Qpos] using hA, hα, hβ⟩
  have heq_gt_one : ∀ σr : ℝ, 1 < σr →
      TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
          (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (σr : ℂ) =
        ∑ i ∈ Finset.univ, ((aR i : ℝ) : ℂ) ^ (-(σr : ℂ)) * shintaniConeZeta (α i) (β i) σr := by
    intro σr hσr
    let coeff : ℕ → ℕ := fun n ↦
      ((Ideal.absNormFiber (𝓞 K) n).filter (fun I ↦ ClassGroup.mk0 I = A)).card
    have hcoeff_eq : ∀ n : ℕ,
        TauCeti.normCoeff K
            (TauCeti.LFunctions.rayClassCoeff (TauCeti.GlobalNumberFields.Modulus.one K)
              (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A)) n = (coeff n : ℂ) := by
      intro n
      rw [TauCeti.normCoeff_eq_sum_absNormFiber]
      simp_rw [rayClassCoeff_one_apply]
      rw [Finset.sum_boole]
    have hlhs_series :
        TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
            (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (σr : ℂ) =
        ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (coeff n : ℝ) * (n : ℝ) ^ (-σr) : ℝ) : ℂ) := by
      rw [TauCeti.LFunctions.partialZeta_eq_LSeries_of_modulus_one _ (by simpa using hσr),
        LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, hcoeff_eq, Complex.ofReal_mul]
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
          div_eq_mul_inv]
        norm_cast
    let term : ι_idx → ℕ → ℕ → ℝ := fun i p q ↦
      ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α i) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β i)) ^ (-σr)
    have hrhs_series :
        ∑ i ∈ Finset.univ, ((aR i : ℝ) : ℂ) ^ (-(σr : ℂ)) * shintaniConeZeta (α i) (β i) σr =
        ((∑ i : ι_idx, aR i ^ (-σr) * ∑' p : ℕ, ∑' q : ℕ, term i p q : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hA, hα, hβ⟩ := hpos i
      rw [shintaniConeZeta_eq_tsum_of_real_gt_one hα hβ hσr, Complex.ofReal_mul,
        Complex.ofReal_cpow hA.le, Complex.ofReal_neg]
    rw [hlhs_series, hrhs_series]
    congr 1
    let lhsTerm : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (coeff n : ℝ) * (n : ℝ) ^ (-σr)
    have hlhs_nn : ∀ n, 0 ≤ lhsTerm n := fun n ↦ by
      dsimp only [lhsTerm]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hlhs_sum : Summable lhsTerm := by
      have hdom : Summable fun n : ℕ ↦
          if n = 0 then (0 : ℝ) else (TauCeti.dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-σr) := by
        have hsumC : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) (σr : ℂ) :=
          (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by simpa using hσr)
        refine hsumC.norm.congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte, Complex.norm_natCast, Complex.ofReal_re,
            Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      refine Summable.of_nonneg_of_le hlhs_nn (fun n ↦ ?_) hdom
      dsimp only [lhsTerm]
      split_ifs with hn
      · exact le_rfl
      · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hle : coeff n ≤ TauCeti.dedekindZetaCoeff K n := by
          dsimp only [coeff]
          rw [← TauCeti.card_absNormFiber_eq_dedekindZetaCoeff K hn]
          exact Finset.card_filter_le _ _
        exact_mod_cast hle
    let g : (ι_idx × (ℕ × ℕ)) → ℕ := fun x ↦
      (Algebra.norm ℤ
        (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
          (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs /
      Ideal.absNorm (𝔞 : Ideal (𝓞 K))
    have hdiv_exact : ∀ x : ι_idx × (ℕ × ℕ),
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) ∣
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs := by
      intro x
      let pt : (𝔞 : Ideal (𝓞 K)) :=
        ((x.2.1 + 1 : ℕ) : ℤ) • v x.1 0 + (x.2.2 : ℤ) • v x.1 1
      have hle : Ideal.span {(pt : 𝓞 K)} ≤ (𝔞 : Ideal (𝓞 K)) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr pt.property
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
      have habs : Ideal.absNorm (𝔞 : Ideal (𝓞 K)) * Ideal.absNorm J =
          (Algebra.norm ℤ (pt : 𝓞 K)).natAbs := by
        rw [← map_mul, ← hJ, Ideal.absNorm_span_singleton]
      exact ⟨Ideal.absNorm J, by simpa [pt] using habs.symm⟩
    have hg_cast : ∀ x : ι_idx × (ℕ × ℕ),
        (g x : ℝ) = ((Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs : ℝ) /
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
      intro x
      have hmul : g x * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) =
          (Algebra.norm ℤ
            (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
              (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs :=
        Nat.div_mul_cancel (hdiv_exact x)
      have hNpos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
        exact_mod_cast absNorm_pos 𝔞
      have hmulR := congrArg (fun m : ℕ ↦ (m : ℝ)) hmul
      rw [Nat.cast_mul] at hmulR
      field_simp [hNpos.ne']; linarith
    have hg_pos : ∀ x : ι_idx × (ℕ × ℕ), 0 < g x := by
      intro x
      obtain ⟨hA, hα, hβ, hev⟩ := quadBasis_cone_eval hK ι (σ x.1) (v x.1) (hv x.1) x.2.1 x.2.2
      have hposR : 0 < ((g x : ℕ) : ℝ) := by rw [hg_cast x, hev]; positivity
      exact_mod_cast hposR
    have hg_rpow : ∀ x : ι_idx × (ℕ × ℕ),
        (g x : ℝ) ^ (-σr) = aR x.1 ^ (-σr) * term x.1 x.2.1 x.2.2 := by
      intro x
      obtain ⟨hA, hα, hβ, hev⟩ := quadBasis_cone_eval hK ι (σ x.1) (v x.1) (hv x.1) x.2.1 x.2.2
      rw [hg_cast x, hev, Real.mul_rpow hA.le (by positivity)]
      simp only [aR, Qpos, term, α, β, BinaryQuadForm.smul_a, Rat.cast_mul, Rat.cast_intCast]
    have henn_eq :
        (∑' n : ℕ, ENNReal.ofReal (lhsTerm n)) =
          ∑ i ∈ Finset.univ, ENNReal.ofReal (aR i ^ (-σr)) *
            ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) := by
      have hfib :=
        tsum_fiberwise (fun x : ι_idx × (ℕ × ℕ) ↦ ENNReal.ofReal ((g x : ℝ) ^ (-σr))) g
      have hlhs_fib :
          ∑' n : ℕ, ∑' x : {x : ι_idx × (ℕ × ℕ) // g x =
            n}, ENNReal.ofReal ((g x.val : ℝ) ^ (-σr)) =
          ∑' n : ℕ, ENNReal.ofReal (lhsTerm n) := by
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n = 0
        · subst hn
          let _ : IsEmpty {x : ι_idx × (ℕ × ℕ) // g x = 0} :=
            ⟨fun x ↦ (hg_pos x.val).ne' x.property⟩
          simp [lhsTerm]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          obtain ⟨e₁⟩ := hbij n hn_pos
          let F_n := (Ideal.absNormFiber (𝓞 K) n).filter (fun I ↦ ClassGroup.mk0 I = A)
          let e₀ : ↑F_n ≃ {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
            { toFun := fun I ↦ ⟨I.val, (Finset.mem_filter.mp I.property).2,
                Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp I.property).1⟩
              invFun := fun I ↦ ⟨I.val, Finset.mem_filter.mpr
                ⟨Ideal.mem_absNormFiber.mpr I.property.2, I.property.1⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let e₂ : {x : ι_idx × (ℕ × ℕ) //
              (Algebra.norm ℤ
                (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                  (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
                n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ≃
              {x : ι_idx × (ℕ × ℕ) // g x = n} :=
            { toFun := fun x ↦ ⟨x.val, by
                dsimp only [g]; rw [x.property, Nat.mul_div_cancel _ (absNorm_pos 𝔞)]⟩
              invFun := fun ⟨y, hy⟩ ↦ ⟨y, by
                rw [← hy]; exact (Nat.div_mul_cancel (hdiv_exact y)).symm⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let e := (e₀.trans e₁).trans e₂
          have hconst :
              ∑' x : {x : ι_idx × (ℕ × ℕ) // g x = n}, ENNReal.ofReal ((g x.val : ℝ) ^ (-σr)) =
              ∑' _ : ↑F_n, ENNReal.ofReal ((n : ℝ) ^ (-σr)) := by
            rw [← e.tsum_eq]; exact tsum_congr fun y ↦ by rw [(e y).property]
          rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul]
          simp only [lhsTerm, hn, ↓reduceIte, coeff, F_n]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hrhs_fib :
          ∑' x : ι_idx × (ℕ × ℕ), ENNReal.ofReal ((g x : ℝ) ^ (-σr)) =
          ∑ i ∈ Finset.univ, ENNReal.ofReal (aR i ^ (-σr)) *
            ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) := by
        rw [tsum_prod', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun q ↦ ?_
        rw [hg_rpow (i, (p, q)), ENNReal.ofReal_mul (Real.rpow_nonneg (hpos i).1.le _)]
      exact hlhs_fib.symm.trans (hfib.trans hrhs_fib)
    exact tsum_eq_sum_double_tsum_of_ennreal Finset.univ hlhs_nn hlhs_sum
      (fun i _ ↦ Real.rpow_pos_of_pos (hpos i).1 _)
      (fun i _ p q ↦ by obtain ⟨_, hα, hβ⟩ := hpos i; exact Real.rpow_nonneg (by positivity) _)
      henn_eq
  have hζ_an : AnalyticOnNhd ℂ
      (TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A))
      {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)} :=
    fun _ hs ↦ TauCeti.LFunctions.analyticAt_partialZeta_of_modulus_one _ hs.2.1
  have heq_neg1 := eq_sum_shintaniConeZeta_neg_one Finset.univ
    (fun i _ ↦ (hpos i).1) (fun i _ ↦ (hpos i).2.1) (fun i _ ↦ (hpos i).2.2)
    hζ_an.differentiableOn heq_gt_one
  rw [heq_neg1, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have haC : ((aR i : ℝ) : ℂ) = ((Qpos i).a : ℂ) := by simp [aR]
  rw [haC]
  exact shintaniConeZeta_neg_one_quadBasis hK ι (σ i) (v i) (hv i)

private lemma sum_shintaniNegOne_cycle (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)))
    (σ₂ : ℤˣ) {P₀ : GL (Fin 2) ℤ} {ns : List ℤ} (hns_pos : 0 < ns.length)
    (hquad : ∀ k : ℕ, k < ns.length →
      IsQuadBasis hK ι σ₂ (basisTransform (basisTransform b P₀) (listProdMatE (ns.take k))⁻¹))
    (hclose : unitBasisGL (basisTransform b P₀) (posFundUnit ε) = listProdMatE ns) :
    let w := basisTransform b P₀
    let bAt : Fin ns.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w (listProdMatE (ns.take i.val))⁻¹
    let sgnδ : ℚ := if 0 < ι (quadraticBasisDelta K b) then 1 else -1
    (∑ i : Fin ns.length, (((σ₂ : ℤ) : ℚ) • idealBasisForm K 𝔞 (bAt i)).shintaniNegOne) =
      -(1 / 120 : ℚ) * sgnδ *
        weightFourCocycle (unitBasisGL b (posFundUnit ε)) (idealBasisForm K 𝔞 b) := by
  dsimp only
  let w := basisTransform b P₀
  let bAt : ℕ → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun k ↦
    basisTransform w (listProdMatE (ns.take k))⁻¹
  let Q₀ : BinaryQuadForm ℚ := ((σ₂ : ℤ) : ℚ) • idealBasisForm K 𝔞 w
  have hQ₀_fix : listProdMatE ns • Q₀ = Q₀ := by
    rw [← hclose]
    have heig := quadFormAct_unitBasisGL hK 𝔞 w (posFundUnit ε)
    rw [norm_posFundUnit, Int.cast_one, one_smul] at heig
    dsimp only [Q₀]
    rw [smul_comm, heig]
  have hdrop_eq : ∀ k : ℕ, k ≤ ns.length →
      ((σ₂ : ℤ) : ℚ) • idealBasisForm K 𝔞 (bAt k) = listProdMatE (ns.drop k) • Q₀ := by
    intro k hk
    have hsplit : listProdMatE ns = listProdMatE (ns.take k) * listProdMatE (ns.drop k) := by
      have : ns = ns.take k ++ ns.drop k := (List.take_append_drop k ns).symm
      conv_lhs => rw [this]
      exact listProdMatE_append (ns.take k) (ns.drop k)
    have hinv_drop : (listProdMatE (ns.take k))⁻¹ * listProdMatE ns = listProdMatE (ns.drop k) := by
      rw [hsplit, ← mul_assoc, inv_mul_cancel, one_mul]
    dsimp only [bAt, Q₀]
    rw [idealBasisForm_basisTransform hK 𝔞 w, ← smul_comm]
    calc (listProdMatE (ns.take k))⁻¹ • (((σ₂ : ℤ) : ℚ) • idealBasisForm K 𝔞 w)
        = (listProdMatE (ns.take k))⁻¹ • (listProdMatE ns • Q₀) := by rw [hQ₀_fix]
      _ = listProdMatE (ns.drop k) • Q₀ := by rw [← mul_smul, hinv_drop]
  have hAC : ∀ k < ns.length,
      let Qk := listProdMatE (ns.drop k) • Q₀
      Qk.a ≠ 0 ∧ Qk.c ≠ 0 := by
    intro k hk
    rw [← hdrop_eq k hk.le]
    have hA_pos := (quadBasis_cone_eval hK ι σ₂ (bAt k) (hquad k hk) 0 0).1
    have hC_pos : 0 < ((σ₂ : ℤ) : ℝ) * ((idealBasisForm K 𝔞 (bAt k)).c : ℝ) := by
      have hv := hquad k hk
      have hC_eq : ((σ₂ : ℤ) : ℝ) * ((idealBasisForm K 𝔞 (bAt k)).c : ℝ) =
          ι (((bAt k 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
            (((σ₂ : ℤ) : ℝ) * conjEmb hK ι (((bAt k 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) := by
        rw [idealBasisForm_c, Rat.cast_div, Rat.cast_natCast, ← emb_mul_conjEmb_ratCast hK ι]
        ring
      rw [hC_eq]
      exact div_pos (mul_pos hv.one_inQuad.emb_pos hv.one_inQuad.conjEmb_mul_pos)
        (by exact_mod_cast absNorm_pos 𝔞)
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hR : ((σ₂ : ℤ) : ℝ) * ((idealBasisForm K 𝔞 (bAt k)).a : ℝ) = 0 := by
        simpa only [BinaryQuadForm.smul_a, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using
          congrArg (Rat.cast : ℚ → ℝ) h0
      linarith
    · have hR : ((σ₂ : ℤ) : ℝ) * ((idealBasisForm K 𝔞 (bAt k)).c : ℝ) = 0 := by
        simpa only [BinaryQuadForm.smul_c, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using
          congrArg (Rat.cast : ℚ → ℝ) h0
      linarith
  have htel := weightFourCocycle_listProdMatE_closed ns Q₀ hQ₀_fix hAC
  have hsum_eq :
      (∑ i : Fin ns.length, (((σ₂ : ℤ) : ℚ) • idealBasisForm K 𝔞 (bAt i.val)).shintaniNegOne) =
      ((List.finRange ns.length).map fun i ↦
          (listProdMatE (ns.drop (i.val + 1)) • Q₀).shintaniNegOne).sum := by
    rw [← Fin.sum_univ_def]
    let e : Fin ns.length ≃ Fin ns.length :=
      { toFun := fun i ↦ if h : i.val + 1 < ns.length then ⟨i.val + 1, h⟩ else ⟨0, hns_pos⟩
        invFun := fun i ↦ if h : i.val = 0 then ⟨ns.length - 1, Nat.sub_lt hns_pos Nat.one_pos⟩
          else ⟨i.val - 1, by omega⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          apply Fin.ext; dsimp only
          by_cases h : i + 1 < ns.length
          · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
          · simp only [h, ↓reduceDIte]; omega
        right_inv := fun ⟨i, hi⟩ ↦ by
          apply Fin.ext; dsimp only
          by_cases h : i = 0
          · simp only [h, ↓reduceDIte]
            have hnot : ¬ (ns.length - 1 + 1 < ns.length) := by omega
            simp [hnot]
          · simp only [h, ↓reduceDIte]
            have hlt : i - 1 + 1 < ns.length := by omega
            simp [hlt]; omega }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    by_cases hlt : i.val + 1 < ns.length
    · simp only [hlt, ↓reduceDIte]
      rw [hdrop_eq (i.val + 1) hlt.le]
    · simp only [hlt, ↓reduceDIte]
      have hge : ns.length ≤ i.val + 1 := by omega
      have hnil : ns.drop (i.val + 1) = [] := List.drop_eq_nil_of_le hge
      rw [hnil, listProdMatE_nil, one_smul, hdrop_eq 0 (Nat.zero_le _), List.drop_zero, hQ₀_fix]
  have hcoc : weightFourCocycle (listProdMatE ns) Q₀ =
      (if 0 < ι (quadraticBasisDelta K b) then (1 : ℚ) else -1) *
        weightFourCocycle (unitBasisGL b (posFundUnit ε)) (idealBasisForm K 𝔞 b) := by
    have hM_conj : listProdMatE ns = P₀ * unitBasisGL b (posFundUnit ε) * P₀⁻¹ := by
      rw [← hclose, unitBasisGL_basisTransform]
    have hQ₀_act : Q₀ = ((σ₂ : ℤ) : ℚ) • (P₀ • idealBasisForm K 𝔞 b) := by
      dsimp only [Q₀, w]
      rw [idealBasisForm_basisTransform hK 𝔞 b P₀]
    have heig : unitBasisGL b (posFundUnit ε) • idealBasisForm K 𝔞 b =
        (((unitBasisGL b (posFundUnit ε)).det : ℤ) : ℚ) • idealBasisForm K 𝔞 b := by
      rw [det_unitBasisGL]
      exact quadFormAct_unitBasisGL hK 𝔞 b (posFundUnit ε)
    rw [hM_conj, hQ₀_act, weightFourCocycle_smul, weightFourCocycle_conj_of_eigen _ P₀ heig]
    have hP₀_sgn : ((σ₂ : ℤ) : ℚ) * ((P₀.det : ℤ) : ℚ) =
        if 0 < ι (quadraticBasisDelta K b) then 1 else -1 := by
      have hδw := (hquad 0 hns_pos).delta_pos
      simp only [List.take_zero, listProdMatE_nil, inv_one, basisTransform_one] at hδw
      rw [quadraticBasisDelta_basisTransform hK, map_mul, map_intCast] at hδw
      rcases Int.units_eq_one_or σ₂ with rfl | rfl <;>
        rcases Int.units_eq_one_or P₀.det with hdet | hdet <;>
        split_ifs with hpos <;>
        simp only [hdet, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at hδw ⊢ <;>
        first
        | (norm_num; done)
        | (exfalso; nlinarith)
    rw [← mul_assoc, hP₀_sgn]
  rw [hsum_eq]
  linarith [htel, hcoc]

private theorem partialDedekindZetaC_neg_one_eq_cocycle_of_gt_one
    (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K))
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    let sgnδ : ℚ := if 0 < ι (quadraticBasisDelta K b) then 1 else -1
    TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) =
      ((-(1 / (60 * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ))) * sgnδ *
        weightFourCocycle (unitBasisGL b ε) (idealBasisForm K 𝔞 b) : ℚ) : ℂ) := by
  dsimp only
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with hNε | hNε
  · obtain ⟨P₁, ns₁, hns₁_pos, hquad₁, hclose₁⟩ := exists_quadConeCycle hK ι hε_pos 𝔞 b 1
    obtain ⟨P₂, ns₂, hns₂_pos, hquad₂, hclose₂⟩ := exists_quadConeCycle hK ι hε_pos 𝔞 b (-1)
    let w₁ := basisTransform b P₁
    let w₂ := basisTransform b P₂
    let bAt₁ : Fin ns₁.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w₁ (listProdMatE (ns₁.take i.val))⁻¹
    let bAt₂ : Fin ns₂.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w₂ (listProdMatE (ns₂.take i.val))⁻¹
    let idx := Fin ns₁.length ⊕ Fin ns₂.length
    let σ : idx → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    let v : idx → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := Sum.elim bAt₁ bAt₂
    have hv : ∀ i : idx, IsQuadBasis hK ι (σ i) (v i) := fun i ↦ by
      cases i with
      | inl i => exact hquad₁ i.val i.isLt
      | inr i => exact hquad₂ i.val i.isLt
    have hw₁_quad : inQuad hK ι 1 (((w₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      have h0 := hquad₁ 0 hns₁_pos
      simp only [List.take_zero, listProdMatE_nil, inv_one, basisTransform_one] at h0
      exact h0.zero_inQuad
    have hw₂_quad : inQuad hK ι (-1) (((w₂ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      have h0 := hquad₂ 0 hns₂_pos
      simp only [List.take_zero, listProdMatE_nil, inv_one, basisTransform_one] at h0
      exact h0.zero_inQuad
    have hpart := partialDedekindZetaC_neg_one_of_cone_partition hK ι A 𝔞 σ v hv (fun n _ ↦ by
      let eI := idealFiberEquivPosNorm hK ι hε hε_pos hNε h𝔞 hw₁_quad hw₂_quad n
      let e₁ := quadFDEquivCones hK ι b hns₁_pos hquad₁ hclose₁
      let e₂ := quadFDEquivCones hK ι b hns₂_pos hquad₂ hclose₂
      refine ⟨eI.trans ?_⟩
      let eS₁ :
          {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 (w₁ 0) //
            (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ≃
          {x : Fin ns₁.length × (ℕ × ℕ) //
            (Algebra.norm ℤ
              (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₁ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                (x.2.2 : ℤ) • ((bAt₁ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
        Equiv.subtypeEquiv e₁.symm fun x ↦ by
          have h := quadFDEquivCones_apply hK ι b hns₁_pos hquad₁ hclose₁ (e₁.symm x)
          rw [e₁.apply_symm_apply] at h
          rw [h]
      let eS₂ :
          {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) (w₂ 0) //
            (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ≃
          {x : Fin ns₂.length × (ℕ × ℕ) //
            (Algebra.norm ℤ
              (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₂ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                (x.2.2 : ℤ) • ((bAt₂ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
        Equiv.subtypeEquiv e₂.symm fun x ↦ by
          have h := quadFDEquivCones_apply hK ι b hns₂_pos hquad₂ hclose₂ (e₂.symm x)
          rw [e₂.apply_symm_apply] at h
          rw [h]
      let eSum :
          ({x : Fin ns₁.length × (ℕ × ℕ) //
              (Algebra.norm ℤ
                (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₁ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                  (x.2.2 : ℤ) • ((bAt₁ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
                n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ⊕
            {x : Fin ns₂.length × (ℕ × ℕ) //
              (Algebra.norm ℤ
                (((x.2.1 + 1 : ℕ) : ℤ) • ((bAt₂ x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                  (x.2.2 : ℤ) • ((bAt₂ x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
                n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) ≃
          {x : idx × (ℕ × ℕ) //
            (Algebra.norm ℤ
              (((x.2.1 + 1 : ℕ) : ℤ) • ((v x.1 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
                (x.2.2 : ℤ) • ((v x.1 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K))).natAbs =
              n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
        { toFun := Sum.elim (fun x ↦ ⟨(Sum.inl x.val.1, x.val.2), x.property⟩)
            (fun x ↦ ⟨(Sum.inr x.val.1, x.val.2), x.property⟩)
          invFun := fun ⟨⟨s, pq⟩, hx⟩ ↦ match s, hx with
            | Sum.inl i, hx => Sum.inl ⟨(i, pq), hx⟩
            | Sum.inr i, hx => Sum.inr ⟨(i, pq), hx⟩
          left_inv := fun s ↦ by cases s <;> rfl
          right_inv := fun ⟨⟨s, pq⟩, hx⟩ ↦ by cases s <;> rfl }
      exact (Equiv.sumCongr eS₁ eS₂).trans eSum)
    rw [hpart, Fintype.sum_sum_type]
    have hsum₁ := sum_shintaniNegOne_cycle hK ι 𝔞 b 1 hns₁_pos hquad₁ hclose₁
    have hsum₂ := sum_shintaniNegOne_cycle hK ι 𝔞 b (-1) hns₂_pos hquad₂ hclose₂
    have hpos_eq : posFundUnit ε = ε := posFundUnit_of_norm_eq_one hNε
    simp only [σ, v, Sum.elim_inl, Sum.elim_inr, hpos_eq] at hsum₁ hsum₂ ⊢
    rw [hsum₁, hsum₂, hNε]
    congr 1; split_ifs <;> ring
  · obtain ⟨P₁, ns₁, hns₁_pos, hquad₁, hclose₁⟩ := exists_quadConeCycle hK ι hε_pos 𝔞 b 1
    let w₁ := basisTransform b P₁
    let bAt₁ : Fin ns₁.length → Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := fun i ↦
      basisTransform w₁ (listProdMatE (ns₁.take i.val))⁻¹
    have hw₁_quad : inQuad hK ι 1 (((w₁ 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
      have h0 := hquad₁ 0 hns₁_pos
      simp only [List.take_zero, listProdMatE_nil, inv_one, basisTransform_one] at h0
      exact h0.zero_inQuad
    have hpart := partialDedekindZetaC_neg_one_of_cone_partition hK ι A 𝔞
      (fun _ : Fin ns₁.length ↦ (1 : ℤˣ)) bAt₁ (fun i ↦ hquad₁ i.val i.isLt) (fun n _ ↦ by
        let eI := idealFiberEquivNegNorm hK ι hε hε_pos hNε h𝔞 hw₁_quad n
        let e₁ := quadFDEquivCones hK ι b hns₁_pos hquad₁ hclose₁
        exact ⟨eI.trans (Equiv.subtypeEquiv e₁.symm fun x ↦ by
          have h := quadFDEquivCones_apply hK ι b hns₁_pos hquad₁ hclose₁ (e₁.symm x)
          rw [e₁.apply_symm_apply] at h
          rw [h])⟩)
    rw [hpart]
    have hsum₁ := sum_shintaniNegOne_cycle hK ι 𝔞 b 1 hns₁_pos hquad₁ hclose₁
    have hpos_eq : posFundUnit ε = ε * ε := posFundUnit_of_norm_eq_neg_one hNε
    rw [hpos_eq, unitBasisGL_mul] at hsum₁
    have hdetM : (unitBasisGL b ε).det = -1 := by
      apply Units.ext
      rw [det_unitBasisGL, hNε]; rfl
    have heig := quadFormAct_unitBasisGL hK 𝔞 b ε
    rw [hNε] at heig
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul] at heig
    rw [weightFourCocycle_sq_of_det_neg_one hdetM heig] at hsum₁
    rw [hsum₁, hNε]
    congr 1; split_ifs <;> ring

/-- **Partial Dedekind zeta evaluation via the weight-$4$ Eisenstein $1$-cocycle**: for every real
quadratic field $K$, real embedding $\iota : K \hookrightarrow \mathbb{R}$, fundamental unit
$\varepsilon$ with $|\iota(\varepsilon)| > 1$, ideal class $A \in \mathrm{Cl}(\mathcal{O}_K)$,
nonzero integral ideal $\mathfrak{a} \in A^{-1}$, and ordered $\mathbb{Z}$-basis $b$ of
$\mathfrak{a}$,
$$\zeta_K(-1, A) = -\frac{\mathrm{sign}(\iota(\delta(b)))}{60\,N(\varepsilon)}
  \,\psi_{\mathrm{GL}_2}\bigl(M_\varepsilon(b),\, Q_b\bigr).$$ -/
theorem partialDedekindZetaC_neg_one_eq_cocycle
    (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_gt : 1 < |ι ((ε : 𝓞 K) : K)|)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    let sgnδ : ℚ := if 0 < ι (quadraticBasisDelta K b) then 1 else -1
    TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) =
      ((-(1 / (60 * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ))) * sgnδ *
        weightFourCocycle (unitBasisGL b ε) (idealBasisForm K 𝔞 b) : ℚ) : ℂ) := by
  by_cases hpos : 0 ≤ ι ((ε : 𝓞 K) : K)
  · exact partialDedekindZetaC_neg_one_eq_cocycle_of_gt_one K hK ι ε hε
      (by rwa [abs_of_nonneg hpos] at hε_gt) A 𝔞 h𝔞 b
  · have hneg_pos : 1 < ι (((-ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      have hlt : ι ((ε : 𝓞 K) : K) < 0 := lt_of_not_ge hpos
      rw [abs_of_neg hlt] at hε_gt
      simpa using hε_gt
    have hε_neg : Subgroup.closure {-ε} ⊔ NumberField.Units.torsion K = ⊤ := by
      have hneg1_mem : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K :=
        (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩)
      rw [eq_top_iff, ← hε]
      refine sup_le ?_ le_sup_right
      rw [Subgroup.closure_le, Set.singleton_subset_iff]
      have hmem : (-ε) * (-1) ∈ Subgroup.closure {-ε} ⊔ NumberField.Units.torsion K :=
        Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
          (Subgroup.mem_sup_right hneg1_mem)
      simpa using hmem
    have hmain := partialDedekindZetaC_neg_one_eq_cocycle_of_gt_one K hK ι (-ε) hε_neg hneg_pos
      A 𝔞 h𝔞 b
    have hnorm_neg : Algebra.norm ℤ (((-ε : (𝓞 K)ˣ) : 𝓞 K)) = Algebra.norm ℤ (ε : 𝓞 K) := by
      have h1 := emb_mul_conjEmb_ratCast hK ι ((((-ε : (𝓞 K)ˣ) : 𝓞 K) : K))
      have h2 := emb_mul_conjEmb_ratCast hK ι ((ε : 𝓞 K) : K)
      rw [← Algebra.coe_norm_int, Rat.cast_intCast] at h1 h2
      have heq : (Algebra.norm ℤ (((-ε : (𝓞 K)ˣ) : 𝓞 K)) : ℝ) =
          (Algebra.norm ℤ (ε : 𝓞 K) : ℝ) := by
        rw [← h1, ← h2]
        simp
      exact_mod_cast heq
    simpa only [hnorm_neg, unitBasisGL_neg, weightFourCocycle_neg_mat] using hmain

end AnalyticContinuationAndMain

end PaperLib.NumberTheory
