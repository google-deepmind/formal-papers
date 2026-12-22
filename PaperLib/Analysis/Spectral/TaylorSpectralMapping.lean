/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.Spectral.JointSpectralRadius
public import PaperLib.Analysis.Spectral.TaylorSpectrum
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Analysis.Spectral.TaylorProjection
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Taylor Spectral Mapping Theorem and Joint Spectral Radius Formula

Polynomial spectral mapping, the Chō–Żelazko / Müller–Sołtysiak joint spectral radius formula,
Ceauşescu–Vasilescu's tensor-product spectrum theorem for operator pairs, single-operator base
cases, and commutativity-sharpness counterexamples on complex Hilbert spaces, all proved under
standard Lean axioms:

* `ContinuousLinearMap.tuplePolyEval` and its algebraic API (`tuplePolyEval_def`,
  `tuplePolyEval_zero`, `tuplePolyEval_C`, `tuplePolyEval_X`, `tuplePolyEval_add`,
  `tuplePolyEval_smul`, `tuplePolyEval_one`, `tuplePolyEval_sum`, `tuplePolyEval_linear`,
  `tuplePolyEval_mul`, `commute_tuplePolyEval`, `tuplePolyEval_fin_one_eq_aeval`).
* `ContinuousLinearMap.taylorSpectralMapping_mvPolynomial`: Taylor's multivariable polynomial
  spectral mapping theorem, proved via `PaperLib.Analysis.Spectral.TaylorProjection`, together
  with its consequences `spectrum_eq_proj_taylorSpectrum`,
  `eq_zero_of_taylorSpectrum_subset_zero_of_isStarNormal`,
  `jointSpectralRadius_eq_jointApproxSpectralRadius` (Chō–Żelazko 1992, Theorem 1),
  `tendsto_opNorm_cpSum_pow` (the Chō–Żelazko / Müller–Sołtysiak joint spectral radius formula),
  `tendsto_opNorm_cpSum_pow_sq`, and `jointSpectralRadius_le_sqrt_norm_cpSum_one`.
* Additional structural and sharpness theorems:
  `ContinuousLinearMap.taylorSpectrum_hilbertTensor_pair` (Ceauşescu–Vasilescu for pairs),
  `ContinuousLinearMap.taylorSpectralMapping_mvPolynomial_fin_one`,
  `ContinuousLinearMap.tendsto_opNorm_cpSum_pow_fin_one`, and the non-commuting `shift2Op`
  counterexamples `not_commute_shift2Op_pair`, `taylorSpectrum_shift2Op_pair`,
  `shift2Op_pair_violates_taylorSpectralMapping`, and
  `tendsto_opNorm_cpSum_pow_shift2Op_pair`.

## References

* J. L. Taylor, *The analytic-functional calculus for several commuting operators*, Acta Math.
  **125** (1970), 1–38. DOI: `10.1007/BF02838333`.
* M. Chō and W. Żelazko, *On geometric spectral radius of commuting $n$-tuples of operators*,
  Hokkaido Math. J. **21** (1992), 251–258. DOI: `10.14492/hokmj/1381413669`.
* V. Müller and A. Sołtysiak, *Spectral radius formula for commuting Hilbert space operators*,
  Studia Math. **103** (1992), 329–333. DOI: `10.4064/sm-103-3-329-333`.
* Z. Ceauşescu and F.-H. Vasilescu, *Tensor products and the joint spectrum in Hilbert spaces*,
  Proc. Amer. Math. Soc. **72** (1978), 505–508. DOI: `10.1090/S0002-9939-1978-0509243-8`.
* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Submodule Topology PaperLib PaperLib.ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

section TuplePolyEval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma list_prod_eq_one_of_mem {M : Type*} [Monoid M] {l : List M}
    (hl : ∀ x ∈ l, x = 1) : l.prod = 1 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.prod_cons, hl a (by simp), one_mul, ih fun x hx ↦ hl x (by simp [hx])]

private lemma list_map_prod_single {M : Type*} [Monoid M] {ι : Type*}
    (l : List ι) (hl : l.Nodup) (j : ι) (hj : j ∈ l) (f : ι → M) :
    (l.map fun k ↦ f k ^ (Finsupp.single j 1 k)).prod = f j := by
  classical
  induction l with
  | nil => simp at hj
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hj with hja | hmem
    · subst hja
      have h1 : (as.map fun k ↦ f k ^ (Finsupp.single j 1 k)).prod = 1 :=
        list_prod_eq_one_of_mem fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          have hne : k ≠ j := fun hkj ↦ hl.1 (hkj ▸ hk)
          simp [Finsupp.single_eq_of_ne hne]
      rw [h1, Finsupp.single_eq_same, pow_one, mul_one]
    · have hne : a ≠ j := fun haj ↦ hl.1 (haj ▸ hmem)
      rw [Finsupp.single_eq_of_ne hne, pow_zero, one_mul]
      exact ih hl.2 hmem

private lemma list_map_prod_mul_of_commute {M : Type*} [Monoid M] {ι : Type*}
    (l : List ι) (f g : ι → M) (hfg : ∀ i k, Commute (f i) (g k)) :
    (l.map f).prod * (l.map g).prod = (l.map fun i ↦ f i * g i).prod := by
  have hcomm_prod : ∀ (m : List ι) (y : M), (∀ i, Commute (f i) y) →
      Commute (m.map f).prod y := fun m y hy ↦ by
    induction m with
    | nil => simp [Commute.one_left]
    | cons a as ih =>
      rw [List.map_cons, List.prod_cons]
      exact (hy a).mul_left ih
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    have hc : (as.map f).prod * g a = g a * (as.map f).prod :=
      (hcomm_prod as (g a) fun i ↦ hfg i a).eq
    calc (f a * (as.map f).prod) * (g a * (as.map g).prod)
        = f a * ((as.map f).prod * g a) * (as.map g).prod := by simp only [mul_assoc]
      _ = f a * (g a * (as.map f).prod) * (as.map g).prod := by rw [hc]
      _ = (f a * g a) * ((as.map f).prod * (as.map g).prod) := by simp only [mul_assoc]
      _ = (f a * g a) * (as.map fun i ↦ f i * g i).prod := by rw [ih]

/-- Ordered monomial evaluation of a multivariable complex polynomial `p : MvPolynomial (Fin d) ℂ`
at an operator tuple `T : Fin d → H →L[ℂ] H`. -/
noncomputable def tuplePolyEval {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (p : MvPolynomial (Fin d) ℂ) : H →L[ℂ] H :=
  p.coeff.sum fun α c ↦ c • ((List.finRange d).map fun j ↦ T j ^ α j).prod

/-- Definition unfolding for `tuplePolyEval`. -/
theorem tuplePolyEval_def {d : ℕ} (T : Fin d → H →L[ℂ] H) (p : MvPolynomial (Fin d) ℂ) :
    tuplePolyEval T p =
      p.coeff.sum fun α c ↦ c • ((List.finRange d).map fun j ↦ T j ^ α j).prod := by rfl

private lemma tuplePolyEval_monomial {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (α : Fin d →₀ ℕ) (c : ℂ) :
    tuplePolyEval T (MvPolynomial.monomial α c) =
      c • ((List.finRange d).map fun j ↦ T j ^ α j).prod := by
  rw [tuplePolyEval_def]
  have hcoeff : (MvPolynomial.monomial α c : MvPolynomial (Fin d) ℂ).coeff =
      Finsupp.single α c := by
    ext β; classical simp [MvPolynomial.coeff_monomial, Finsupp.single_apply]
  rw [hcoeff]
  exact Finsupp.sum_single_index (zero_smul _ _)

@[simp]
theorem tuplePolyEval_zero {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    tuplePolyEval T 0 = 0 := by
  rw [tuplePolyEval_def]
  have hcoeff : (0 : MvPolynomial (Fin d) ℂ).coeff = 0 := by ext α; simp
  rw [hcoeff, Finsupp.sum_zero_index]

@[simp]
theorem tuplePolyEval_C {d : ℕ} (T : Fin d → H →L[ℂ] H) (c : ℂ) :
    tuplePolyEval T (MvPolynomial.C c) = c • 1 := by
  rw [MvPolynomial.C_apply, tuplePolyEval_monomial]
  have h1 : ((List.finRange d).map fun j ↦ T j ^ (0 : Fin d →₀ ℕ) j).prod = 1 :=
    list_prod_eq_one_of_mem fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp
  rw [h1]

@[simp]
theorem tuplePolyEval_one {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    tuplePolyEval T 1 = 1 := by
  simpa using tuplePolyEval_C T 1

@[simp]
theorem tuplePolyEval_X {d : ℕ} (T : Fin d → H →L[ℂ] H) (j : Fin d) :
    tuplePolyEval T (MvPolynomial.X j) = T j := by
  rw [show (MvPolynomial.X j : MvPolynomial (Fin d) ℂ) =
      MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
    tuplePolyEval_monomial, one_smul]
  exact list_map_prod_single (List.finRange d) (List.nodup_finRange d) j
    (List.mem_finRange j) T

@[simp]
theorem tuplePolyEval_add {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (p q : MvPolynomial (Fin d) ℂ) :
    tuplePolyEval T (p + q) = tuplePolyEval T p + tuplePolyEval T q := by
  simp only [tuplePolyEval_def]
  have hcoeff : (p + q).coeff = p.coeff + q.coeff := by ext α; simp
  rw [hcoeff]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) fun _ a b ↦ add_smul a b _

@[simp]
theorem tuplePolyEval_smul {d : ℕ} (T : Fin d → H →L[ℂ] H) (a : ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    tuplePolyEval T (a • p) = a • tuplePolyEval T p := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [MvPolynomial.smul_monomial, smul_eq_mul, tuplePolyEval_monomial,
      tuplePolyEval_monomial, mul_smul]
  | add p q hp hq =>
    rw [smul_add, tuplePolyEval_add, tuplePolyEval_add, smul_add, hp, hq]

@[simp]
theorem tuplePolyEval_sum {d : ℕ} {ι : Type*} (T : Fin d → H →L[ℂ] H)
    (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) :
    tuplePolyEval T (∑ i ∈ s, f i) = ∑ i ∈ s, tuplePolyEval T (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tuplePolyEval_add, ih]

theorem tuplePolyEval_linear {d : ℕ} (T : Fin d → H →L[ℂ] H) (c : Fin d → ℂ) :
    tuplePolyEval T (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) = ∑ j, c j • T j := by
  rw [tuplePolyEval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.C_mul', tuplePolyEval_smul, tuplePolyEval_X]

theorem tuplePolyEval_mul {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (p q : MvPolynomial (Fin d) ℂ) :
    tuplePolyEval T (p * q) = tuplePolyEval T p * tuplePolyEval T q := by
  have hmono : ∀ (α β : Fin d →₀ ℕ) (a b : ℂ),
      tuplePolyEval T (MvPolynomial.monomial α a * MvPolynomial.monomial β b) =
        tuplePolyEval T (MvPolynomial.monomial α a) *
          tuplePolyEval T (MvPolynomial.monomial β b) := by
    intro α β a b
    rw [MvPolynomial.monomial_mul_monomial, tuplePolyEval_monomial, tuplePolyEval_monomial,
      tuplePolyEval_monomial, smul_mul_smul_comm]
    congr 1
    have hcomm : ∀ i k : Fin d, Commute (T i ^ α i) (T k ^ β k) :=
      fun i k ↦ ((hT i k).pow_left (α i)).pow_right (β k)
    have hprod := list_map_prod_mul_of_commute (List.finRange d)
      (fun j ↦ T j ^ α j) (fun j ↦ T j ^ β j) hcomm
    rw [hprod]
    refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
    rw [FunLike.coe_add, Pi.add_apply, pow_add]
  have hleft : ∀ (α : Fin d →₀ ℕ) (a : ℂ) (r : MvPolynomial (Fin d) ℂ),
      tuplePolyEval T (MvPolynomial.monomial α a * r) =
        tuplePolyEval T (MvPolynomial.monomial α a) * tuplePolyEval T r := by
    intro α a r
    induction r using MvPolynomial.induction_on' with
    | monomial β b => exact hmono α β a b
    | add r₁ r₂ hr₁ hr₂ =>
      rw [mul_add, tuplePolyEval_add, tuplePolyEval_add, mul_add, hr₁, hr₂]
  induction p using MvPolynomial.induction_on' with
  | monomial α a => exact hleft α a q
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, tuplePolyEval_add, tuplePolyEval_add, add_mul, hp₁, hp₂]

theorem commute_tuplePolyEval {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (p q : MvPolynomial (Fin d) ℂ) :
    Commute (tuplePolyEval T p) (tuplePolyEval T q) := by
  rw [Commute, SemiconjBy, ← tuplePolyEval_mul hT, mul_comm p q, tuplePolyEval_mul hT]

theorem tuplePolyEval_fin_one_eq_aeval (T : Fin 1 → H →L[ℂ] H)
    (p : MvPolynomial (Fin 1) ℂ) :
    tuplePolyEval T p =
      Polynomial.aeval (T 0) (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [tuplePolyEval_monomial, MvPolynomial.uniqueAlgEquiv_monomial,
      Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Fin.default_eq_zero, show List.finRange 1 = [0] from rfl, List.map_singleton,
      List.prod_singleton]
  | add p q hp hq =>
    rw [tuplePolyEval_add, map_add, map_add, hp, hq]

end TuplePolyEval

section SpectralMappingAndJSR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma mvPolynomial_sub_eval_eq_sum {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (μ : Fin d → ℂ) :
    ∃ q : Fin d → MvPolynomial (Fin d) ℂ,
      p - MvPolynomial.C (MvPolynomial.eval μ p) =
        ∑ j : Fin d, q j * (MvPolynomial.X j - MvPolynomial.C (μ j)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    simp
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨q₁, hq₁⟩ := hp₁
    obtain ⟨q₂, hq₂⟩ := hp₂
    refine ⟨q₁ + q₂, ?_⟩
    rw [map_add, map_add, add_sub_add_comm, hq₁, hq₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [add_mul]
  | mul_X p j hp =>
    obtain ⟨q, hq⟩ := hp
    refine ⟨fun k ↦ q k * MvPolynomial.X j + if k = j then MvPolynomial.C (MvPolynomial.eval μ p)
        else 0, ?_⟩
    have h1 : p * MvPolynomial.X j -
          MvPolynomial.C (MvPolynomial.eval μ (p * MvPolynomial.X j)) =
        (p - MvPolynomial.C (MvPolynomial.eval μ p)) * MvPolynomial.X j +
          MvPolynomial.C (MvPolynomial.eval μ p) * (MvPolynomial.X j - MvPolynomial.C (μ j)) := by
      rw [map_mul, MvPolynomial.eval_X, map_mul]
      ring
    rw [h1, hq, Finset.sum_mul]
    calc (∑ k : Fin d, q k * (MvPolynomial.X k - MvPolynomial.C (μ k)) * MvPolynomial.X j) +
            MvPolynomial.C (MvPolynomial.eval μ p) * (MvPolynomial.X j - MvPolynomial.C (μ j))
        = (∑ k : Fin d, q k * MvPolynomial.X j * (MvPolynomial.X k - MvPolynomial.C (μ k))) +
            ∑ k : Fin d,
              (if k = j then MvPolynomial.C (MvPolynomial.eval μ p) else 0) *
                (MvPolynomial.X k - MvPolynomial.C (μ k)) := by
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by ring
          · rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ∑ k : Fin d,
            (q k * MvPolynomial.X j + if k = j then MvPolynomial.C (MvPolynomial.eval μ p) else 0) *
              (MvPolynomial.X k - MvPolynomial.C (μ k)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma taylorSpectrum_snoc_tuplePolyEval [CompleteSpace H] {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k))
    (p : MvPolynomial (Fin d) ℂ) :
    taylorSpectrum (Fin.snoc T (tuplePolyEval T p)) =
      (fun μ : Fin d → ℂ ↦ Fin.snoc μ (MvPolynomial.eval μ p)) '' taylorSpectrum T := by
  ext ν
  let μ : Fin d → ℂ := Fin.init ν
  let z : ℂ := ν (Fin.last d)
  have hν : ν = Fin.snoc μ z := (Fin.snoc_init_self ν).symm
  have hshift : (fun j : Fin (d + 1) ↦ Fin.snoc T (tuplePolyEval T p) j - ν j • 1) =
      Fin.snoc (fun j : Fin d ↦ T j - μ j • 1) (tuplePolyEval T p - z • 1) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [z]
    · simp [μ, Fin.init]
  obtain ⟨q, hq⟩ := mvPolynomial_sub_eval_eq_sum p μ
  let A : Fin d → H →L[ℂ] H := fun j ↦ T j - μ j • 1
  let Q : Fin d → H →L[ℂ] H := fun j ↦ tuplePolyEval T (q j)
  have hsub : ∀ p₁ p₂ : MvPolynomial (Fin d) ℂ,
      tuplePolyEval T (p₁ - p₂) = tuplePolyEval T p₁ - tuplePolyEval T p₂ := fun p₁ p₂ ↦ by
    rw [sub_eq_add_neg, tuplePolyEval_add, show -p₂ = (-1 : ℂ) • p₂ by simp, tuplePolyEval_smul,
      neg_one_smul, ← sub_eq_add_neg]
  have hrem : tuplePolyEval T p - z • (1 : H →L[ℂ] H) =
      (MvPolynomial.eval μ p - z) • (1 : H →L[ℂ] H) + ∑ j : Fin d, Q j * A j := by
    have heval := congrArg (tuplePolyEval T) hq
    rw [hsub, tuplePolyEval_C, tuplePolyEval_sum] at heval
    have hsum : (∑ j : Fin d, tuplePolyEval T (q j * (MvPolynomial.X j - MvPolynomial.C (μ j)))) =
        ∑ j : Fin d, Q j * A j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tuplePolyEval_mul hT, hsub, tuplePolyEval_X, tuplePolyEval_C]
    rw [hsum] at heval
    rw [← heval, sub_smul]
    abel
  have hAQ : ∀ j k : Fin d, Commute (A j) (Q k) := fun j k ↦ by
    have h1 : Commute (T j) (Q k) := by
      simpa only [tuplePolyEval_X] using commute_tuplePolyEval hT (MvPolynomial.X j) (q k)
    exact h1.sub_left ((Commute.one_left (Q k)).smul_left (μ j))
  have hmem_iff : ν ∈ taylorSpectrum (Fin.snoc T (tuplePolyEval T p)) ↔
      ¬ Exact (koszulDiff (Fin.snoc A ((MvPolynomial.eval μ p - z) • (1 : H →L[ℂ] H))))
              (koszulDiff (Fin.snoc A ((MvPolynomial.eval μ p - z) • (1 : H →L[ℂ] H)))) := by
    rw [mem_taylorSpectrum_iff, hshift, hrem, koszulDiff_exact_snoc_add_sum_mul hAQ]
  rw [hmem_iff]
  constructor
  · intro hnot
    have hz : z = MvPolynomial.eval μ p := by
      by_contra hne
      have hne' : MvPolynomial.eval μ p - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hunit : IsUnit ((MvPolynomial.eval μ p - z) • (1 : H →L[ℂ] H)) :=
        ⟨⟨(MvPolynomial.eval μ p - z) • 1, (MvPolynomial.eval μ p - z)⁻¹ • 1,
          by
            rw [mul_smul_comm, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hne', one_smul],
          by
            rw [mul_smul_comm, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hne', one_smul]⟩,
          rfl⟩
      let B' : Fin (d + 1) → H →L[ℂ] H :=
        Fin.snoc A ((MvPolynomial.eval μ p - z) • (1 : H →L[ℂ] H))
      have hcomm : ∀ j k : Fin (d + 1), Commute (B' j) (B' k) := by
        intro j k
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> refine Fin.lastCases ?_ (fun l ↦ ?_) k
        · exact Commute.refl _
        · simpa [B'] using (Commute.one_left (A l)).smul_left (MvPolynomial.eval μ p - z)
        · simpa [B'] using (Commute.one_right (A i)).smul_right (MvPolynomial.eval μ p - z)
        · simpa [B', A] using ((hT i l).sub_right ((Commute.one_right _).smul_right _)).sub_left
            (((Commute.one_left _).smul_left _).sub_right
              (((Commute.one_right _).smul_left _).smul_right _))
      exact hnot (koszulDiff_exact_of_isUnit_coord hcomm (j₀ := Fin.last d)
        (by simpa [B'] using hunit))
    rw [hz, sub_self, zero_smul, koszulDiff_exact_snoc_zero_iff] at hnot
    exact ⟨μ, mem_taylorSpectrum_iff.mpr hnot, by rw [hν, hz]⟩
  · rintro ⟨μ', hμ', hsnoc⟩
    have hμ_eq : μ' = μ := by
      have := congrArg Fin.init hsnoc
      simpa [μ] using this
    have hz_eq : MvPolynomial.eval μ' p = z := by
      have := congrFun hsnoc (Fin.last d)
      simpa [z] using this
    subst hμ_eq
    rw [← hz_eq, sub_self, zero_smul, koszulDiff_exact_snoc_zero_iff]
    exact mem_taylorSpectrum_iff.mp hμ'

/-- **Taylor's Polynomial Spectral Mapping Theorem** (J. L. Taylor, *Acta Math.* **125**
(1970), 1–38, Theorem 4.8): for a commuting $d$-tuple $T$ on a complex Hilbert space $H$ and any
$p \in \mathbb{C}[X_1, \dots, X_d]$, $\sigma(p(T)) = p(\sigma(T))$. -/
theorem taylorSpectralMapping_mvPolynomial [CompleteSpace H] {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k))
    (p : MvPolynomial (Fin d) ℂ) :
    spectrum ℂ (tuplePolyEval T p) =
      (fun μ : Fin d → ℂ ↦ MvPolynomial.eval μ p) '' taylorSpectrum T := by
  have hcomm : ∀ j : Fin d, Commute (T j) (tuplePolyEval T p) := fun j ↦ by
    simpa only [tuplePolyEval_X] using commute_tuplePolyEval hT (MvPolynomial.X j) p
  rw [← spectrum_eq_last_proj_taylorSpectrum hT hcomm, taylorSpectrum_snoc_tuplePolyEval hT p,
    Set.image_image]
  simp only [Fin.snoc_last]

/-- Coordinate projection of the Taylor joint spectrum coincides with the single-operator
spectrum: $\pi_j(\sigma(T)) = \sigma(T_j)$ (J. L. Taylor, 1970, Lemma 3.1). -/
theorem spectrum_eq_proj_taylorSpectrum [CompleteSpace H] {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (j : Fin d) :
    (fun μ : Fin d → ℂ ↦ μ j) '' taylorSpectrum T = spectrum ℂ (T j) := by
  have h := taylorSpectralMapping_mvPolynomial hT (MvPolynomial.X j)
  simpa only [tuplePolyEval_X, MvPolynomial.eval_X] using h.symm

/-- A commuting tuple of normal operators whose Taylor joint spectrum is contained in $\{0\}$
must vanish identically. -/
theorem eq_zero_of_taylorSpectrum_subset_zero_of_isStarNormal [CompleteSpace H] {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k))
    (hN : ∀ j, IsStarNormal (T j)) (hsub : taylorSpectrum T ⊆ {0}) :
    T = 0 := by
  funext j
  have : IsStarNormal (T j) := hN j
  have hspec : spectrum ℂ (T j) ⊆ {0} := by
    rw [← spectrum_eq_proj_taylorSpectrum hT j]
    rintro z ⟨μ, hμ, rfl⟩
    have hμ0 : μ = 0 := hsub hμ
    simp [hμ0]
  have hsr : spectralRadius ℂ (T j) = 0 := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) bot_le
    have hz0 : z = 0 := hspec hz
    simp [hz0]
  have hnn : (‖T j‖₊ : ℝ≥0∞) = 0 := by
    rw [← IsStarNormal.spectralRadius_eq_nnNorm (T j), hsr]
  exact nnNorm_eq_zero.mp (ENNReal.coe_injective hnn)

private lemma norm_le_opNorm_of_mem_spectrum [CompleteSpace H] {A : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ spectrum ℂ A) : ‖z‖ ≤ ‖A‖ := by
  by_contra! hlt
  have hz_pos : 0 < ‖z‖ := (norm_nonneg A).trans_lt hlt
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hlt1 : ‖z⁻¹ • A‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖z‖⁻¹ * ‖A‖ < ‖z‖⁻¹ * ‖z‖ := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hz_pos)
      _ = 1 := inv_mul_cancel₀ hz_pos.ne'
  have hu : IsUnit (1 - z⁻¹ • A) := isUnit_one_sub_of_norm_lt_one hlt1
  have hza : IsUnit (z • (1 : H →L[ℂ] H)) :=
    ⟨⟨z • 1, z⁻¹ • 1,
      by rw [mul_smul_comm, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hz0, one_smul],
      by rw [mul_smul_comm, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hz0, one_smul]⟩,
      rfl⟩
  have heq : algebraMap ℂ (H →L[ℂ] H) z - A = (z • (1 : H →L[ℂ] H)) * (1 - z⁻¹ • A) := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_one, mul_smul_comm, smul_mul_assoc, one_mul,
      smul_smul, inv_mul_cancel₀ hz0, one_smul]
  exact spectrum.mem_iff.mp hz (heq ▸ hza.mul hu)

private lemma cho_zelazko_lower_bound [CompleteSpace H] {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {k : ℕ} (hk : 1 ≤ k) :
    jointSpectralRadius T ≤
      ‖(fun X : H →L[ℂ] H ↦ ∑ j : Fin d, (T j).adjoint * X * T j)^[k] 1‖ ^
        (1 / (2 * (k : ℝ))) := by
  let φ : (H →L[ℂ] H) → H →L[ℂ] H := fun X ↦ ∑ j : Fin d, (T j).adjoint * X * T j
  have hφ_inner : ∀ (X : H →L[ℂ] H) (ξ η : H),
      ⟪φ X ξ, η⟫_ℂ = ∑ j : Fin d, ⟪X (T j ξ), T j η⟫_ℂ := fun X ξ η ↦ by
    simp only [φ, sum_apply, mul_apply_eq_comp, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ adjoint_inner_left _ _ _
  change jointSpectralRadius T ≤ ‖φ^[k] 1‖ ^ (1 / (2 * (k : ℝ)))
  rw [jointSpectralRadius_def]
  refine Real.sSup_le ?_ (Real.rpow_nonneg (norm_nonneg (φ^[k] 1)) _)
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  by_cases hμ0 : ‖WithLp.toLp 2 μ‖ = 0
  · rw [hμ0]; exact Real.rpow_nonneg (norm_nonneg _) _
  · have hμ_pos : 0 < ‖WithLp.toLp 2 μ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hμ0)
    let p₁ : MvPolynomial (Fin d) ℂ :=
      ∑ j : Fin d, MvPolynomial.C (starRingEnd ℂ (μ j)) * MvPolynomial.X j
    let L : H →L[ℂ] H := tuplePolyEval T p₁
    have hL_eq : L = ∑ j : Fin d, starRingEnd ℂ (μ j) • T j := tuplePolyEval_linear T _
    have hpow_eval : ∀ n : ℕ, tuplePolyEval T (p₁ ^ n) = L ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, tuplePolyEval_mul hT, ih]
    have hquad : ∀ (n : ℕ) (ξ : H),
        ‖(L ^ n) ξ‖ ^ 2 ≤ (‖WithLp.toLp 2 μ‖ ^ 2) ^ n * (⟪φ^[n] 1 ξ, ξ⟫_ℂ).re := by
      intro n
      induction n with
      | zero =>
        intro ξ
        rw [pow_zero, pow_zero, one_mul, Function.iterate_zero_apply,
          show (1 : H →L[ℂ] H) ξ = ξ from rfl, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
      | succ n ih =>
        intro ξ
        have happ : (L ^ (n + 1)) ξ = ∑ j : Fin d, starRingEnd ℂ (μ j) • (L ^ n) (T j ξ) := by
          rw [pow_succ, mul_apply_eq_comp, hL_eq, sum_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_apply, map_smul]
        calc ‖(L ^ (n + 1)) ξ‖ ^ 2
            ≤ (∑ j : Fin d, ‖starRingEnd ℂ (μ j) • (L ^ n) (T j ξ)‖) ^ 2 := by
              rw [happ]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ = (∑ j : Fin d, ‖μ j‖ * ‖(L ^ n) (T j ξ)‖) ^ 2 := by simp [norm_smul]
          _ ≤ (∑ j : Fin d, ‖μ j‖ ^ 2) * ∑ j : Fin d, ‖(L ^ n) (T j ξ)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ ≤ ‖WithLp.toLp 2 μ‖ ^ 2 *
                ∑ j : Fin d, (‖WithLp.toLp 2 μ‖ ^ 2) ^ n *
                  (⟪φ^[n] 1 (T j ξ), T j ξ⟫_ℂ).re := by
              rw [← PiLp.norm_sq_eq_of_L2]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ih (T j ξ))
                (sq_nonneg _)
          _ = (‖WithLp.toLp 2 μ‖ ^ 2) ^ (n + 1) * (⟪φ^[n + 1] 1 ξ, ξ⟫_ℂ).re := by
              rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ', Function.iterate_succ_apply',
                hφ_inner, Complex.re_sum]
    have hop : ‖L ^ k‖ ≤ ‖WithLp.toLp 2 μ‖ ^ k * √‖φ^[k] 1‖ := by
      refine opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
      have hre : (⟪φ^[k] 1 ξ, ξ⟫_ℂ).re ≤ ‖φ^[k] 1‖ * ‖ξ‖ ^ 2 :=
        (Complex.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
          simpa only [sq, mul_assoc] using
            mul_le_mul_of_nonneg_right ((φ^[k] 1).le_opNorm ξ) (norm_nonneg ξ)
      have hsq : ‖(L ^ k) ξ‖ ^ 2 ≤ (‖WithLp.toLp 2 μ‖ ^ k * √‖φ^[k] 1‖ * ‖ξ‖) ^ 2 := by
        calc ‖(L ^ k) ξ‖ ^ 2 ≤ (‖WithLp.toLp 2 μ‖ ^ 2) ^ k * (‖φ^[k] 1‖ * ‖ξ‖ ^ 2) :=
              (hquad k ξ).trans (mul_le_mul_of_nonneg_left hre (by positivity))
          _ = (‖WithLp.toLp 2 μ‖ ^ k) ^ 2 * (√‖φ^[k] 1‖) ^ 2 * ‖ξ‖ ^ 2 := by
              rw [← pow_mul, mul_comm 2 k, pow_mul, Real.sq_sqrt (norm_nonneg _)]; ring
          _ = (‖WithLp.toLp 2 μ‖ ^ k * √‖φ^[k] 1‖ * ‖ξ‖) ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hmem : MvPolynomial.eval μ (p₁ ^ k) ∈ spectrum ℂ (L ^ k) := by
      rw [← hpow_eval k, taylorSpectralMapping_mvPolynomial hT]
      exact ⟨μ, hμ, rfl⟩
    have heval : MvPolynomial.eval μ (p₁ ^ k) = (((‖WithLp.toLp 2 μ‖ ^ 2) ^ k : ℝ) : ℂ) := by
      rw [map_pow, Complex.ofReal_pow]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, RCLike.conj_mul]
      push_cast; rfl
    rw [heval] at hmem
    have hspec_le : (‖WithLp.toLp 2 μ‖ ^ 2) ^ k ≤ ‖L ^ k‖ := by
      have hp0 : 0 ≤ (‖WithLp.toLp 2 μ‖ ^ 2) ^ k := by positivity
      simpa [Complex.norm_real, Real.norm_of_nonneg hp0] using norm_le_opNorm_of_mem_spectrum hmem
    have hle_norm : ‖WithLp.toLp 2 μ‖ ^ (2 * k) ≤ ‖φ^[k] 1‖ := by
      have h1 : ‖WithLp.toLp 2 μ‖ ^ (2 * k) ≤ ‖WithLp.toLp 2 μ‖ ^ k * √‖φ^[k] 1‖ := by
        rw [pow_mul]; exact hspec_le.trans hop
      have h2 : ‖WithLp.toLp 2 μ‖ ^ k ≤ √‖φ^[k] 1‖ := by
        have hposk : 0 < ‖WithLp.toLp 2 μ‖ ^ k := pow_pos hμ_pos k
        exact le_of_mul_le_mul_left (by rwa [two_mul, pow_add] at h1) hposk
      calc ‖WithLp.toLp 2 μ‖ ^ (2 * k) = (‖WithLp.toLp 2 μ‖ ^ k) ^ 2 := by
            rw [mul_comm 2 k, pow_mul]
        _ ≤ (√‖φ^[k] 1‖) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = ‖φ^[k] 1‖ := Real.sq_sqrt (norm_nonneg _)
    have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    calc ‖WithLp.toLp 2 μ‖
        = (‖WithLp.toLp 2 μ‖ ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) := by
          rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_mul hμ_pos.le,
            mul_one_div_cancel hk_ne, Real.rpow_one]
      _ ≤ ‖φ^[k] 1‖ ^ (1 / (2 * (k : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hle_norm (by positivity)

/-- **Chō–Żelazko Theorem** (M. Chō and W. Żelazko, *Hokkaido Math. J.* **21** (1992), 251–258,
Theorem 1): for every commuting $d$-tuple $T$ on a complex Hilbert space $H$, the Euclidean Taylor
joint spectral radius coincides with the Euclidean joint approximate spectral radius:
$r(T) = r_{ap}(T)$. -/
theorem jointSpectralRadius_eq_jointApproxSpectralRadius [CompleteSpace H] {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k)) :
    jointSpectralRadius T = jointApproxSpectralRadius T :=
  le_antisymm
    (ge_of_tendsto (tendsto_opNorm_cpSum_pow_jointApprox hT)
      ((eventually_ge_atTop 1).mono fun _ hk ↦ cho_zelazko_lower_bound hT hk))
    (jointApproxSpectralRadius_le_jointSpectralRadius hT)

/-- **Joint Spectral Radius Formula** (M. Chō and W. Żelazko, *Hokkaido Math. J.* **21** (1992),
251–258, Theorem 1; V. Müller and A. Sołtysiak, *Studia Math.* **103** (1992), 329–333,
Theorem 1): for every commuting $d$-tuple $T$ on a complex Hilbert space $H$, the Euclidean joint
spectral radius equals $\lim_{k \to \infty} \|\Phi_T^k(I)\|^{1/(2k)}$, where
$\Phi_T(X) = \sum_{j=1}^d T_j^* X T_j$. -/
theorem tendsto_opNorm_cpSum_pow [CompleteSpace H] {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Tendsto (fun k : ℕ ↦
      ‖(fun X : H →L[ℂ] H ↦ ∑ j : Fin d, (T j).adjoint * X * T j)^[k] 1‖ ^
        (1 / (2 * (k : ℝ)))) atTop (𝓝 (jointSpectralRadius T)) := by
  rw [jointSpectralRadius_eq_jointApproxSpectralRadius hT]
  exact tendsto_opNorm_cpSum_pow_jointApprox hT

private lemma norm_cpSum_le [CompleteSpace H] {d : ℕ} (T : Fin d → H →L[ℂ] H) (X : H →L[ℂ] H) :
    ‖∑ j : Fin d, (T j).adjoint * X * T j‖ ≤ ‖∑ j : Fin d, (T j).adjoint * T j‖ * ‖X‖ := by
  set φ : (H →L[ℂ] H) → H →L[ℂ] H := fun Y ↦ ∑ j : Fin d, (T j).adjoint * Y * T j
  have hφ1 : φ 1 = ∑ j : Fin d, (T j).adjoint * T j := by simp [φ]
  have hsum_sq : ∀ ξ : H, ∑ j : Fin d, ‖T j ξ‖ ^ 2 ≤ ‖φ 1‖ * ‖ξ‖ ^ 2 := fun ξ ↦ by
    have hinner : ⟪φ 1 ξ, ξ⟫_ℂ = ∑ j : Fin d, (‖T j ξ‖ ^ 2 : ℂ) := by
      simp only [φ, mul_one, sum_apply, mul_apply_eq_comp, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K]
      rfl
    have hre : ∑ j : Fin d, ‖T j ξ‖ ^ 2 = (⟪φ 1 ξ, ξ⟫_ℂ).re := by
      rw [hinner, Complex.re_sum]
      simp [← Complex.ofReal_pow]
    rw [hre]
    calc (⟪φ 1 ξ, ξ⟫_ℂ).re ≤ ‖⟪φ 1 ξ, ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖φ 1 ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ (‖φ 1‖ * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right ((φ 1).le_opNorm ξ) (norm_nonneg _)
      _ = ‖φ 1‖ * ‖ξ‖ ^ 2 := by ring
  have hsqrt_le : ∀ ξ : H, √(∑ j : Fin d, ‖T j ξ‖ ^ 2) ≤ √‖φ 1‖ * ‖ξ‖ := fun ξ ↦ by
    calc √(∑ j : Fin d, ‖T j ξ‖ ^ 2) ≤ √(‖φ 1‖ * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (hsum_sq ξ)
      _ = √‖φ 1‖ * √(‖ξ‖ ^ 2) := Real.sqrt_mul (norm_nonneg _) _
      _ = √‖φ 1‖ * ‖ξ‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  have hbilin : ∀ ξ η : H, ‖⟪φ X ξ, η⟫_ℂ‖ ≤ ‖φ 1‖ * ‖X‖ * ‖ξ‖ * ‖η‖ := fun ξ η ↦ by
    have hinner : ⟪φ X ξ, η⟫_ℂ = ∑ j : Fin d, ⟪X (T j ξ), T j η⟫_ℂ := by
      simp only [φ, sum_apply, mul_apply_eq_comp, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ adjoint_inner_left _ _ _
    rw [hinner]
    calc ‖∑ j : Fin d, ⟪X (T j ξ), T j η⟫_ℂ‖
        ≤ ∑ j : Fin d, ‖⟪X (T j ξ), T j η⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖X (T j ξ)‖ * ‖T j η‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_inner_le_norm _ _
      _ ≤ ∑ j : Fin d, (‖X‖ * ‖T j ξ‖) * ‖T j η‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (X.le_opNorm _) (norm_nonneg _)
      _ = ‖X‖ * ∑ j : Fin d, ‖T j ξ‖ * ‖T j η‖ := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ ≤ ‖X‖ * (√(∑ j : Fin d, ‖T j ξ‖ ^ 2) * √(∑ j : Fin d, ‖T j η‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _) (norm_nonneg _)
      _ ≤ ‖X‖ * ((√‖φ 1‖ * ‖ξ‖) * (√‖φ 1‖ * ‖η‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hsqrt_le ξ) (hsqrt_le η) (Real.sqrt_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
            (norm_nonneg _)
      _ = (√‖φ 1‖ * √‖φ 1‖) * ‖X‖ * ‖ξ‖ * ‖η‖ := by ring
      _ = ‖φ 1‖ * ‖X‖ * ‖ξ‖ * ‖η‖ := by rw [Real.mul_self_sqrt (norm_nonneg _)]
  rw [← hφ1]
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun ξ ↦ ?_
  by_cases hξ0 : φ X ξ = 0
  · change ‖φ X ξ‖ ≤ _; rw [hξ0, norm_zero]; positivity
  · have hpos : 0 < ‖φ X ξ‖ := norm_pos_iff.mpr hξ0
    have hsq := hbilin ξ (φ X ξ)
    rw [inner_self_eq_norm_sq_to_K] at hsq
    have hsq' : ‖φ X ξ‖ ^ 2 ≤ ‖φ 1‖ * ‖X‖ * ‖ξ‖ * ‖φ X ξ‖ := by
      simpa [sq] using hsq
    rw [sq] at hsq'
    exact le_of_mul_le_mul_right hsq' hpos

/-- Squared form of the Chō–Żelazko / Müller–Sołtysiak joint spectral radius formula:
$\lim_{k \to \infty} \|\Phi_T^k(I)\|^{1/k} = r(T)^2$. -/
theorem tendsto_opNorm_cpSum_pow_sq [CompleteSpace H] {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Tendsto (fun k : ℕ ↦
      ‖(fun X : H →L[ℂ] H ↦ ∑ j : Fin d, (T j).adjoint * X * T j)^[k] 1‖ ^
        (1 / (k : ℝ))) atTop (𝓝 (jointSpectralRadius T ^ 2)) := by
  have hsq := (tendsto_opNorm_cpSum_pow hT).pow 2
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  field_simp [hk0]

/-- Operator-norm upper bound for the Euclidean joint spectral radius:
$r(T) \le \bigl\|\sum_{j=1}^d T_j^* T_j\bigr\|^{1/2}$. -/
theorem jointSpectralRadius_le_sqrt_norm_cpSum_one [CompleteSpace H] {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k)) :
    jointSpectralRadius T ≤ √‖∑ j : Fin d, (T j).adjoint * T j‖ := by
  let φ : (H →L[ℂ] H) → H →L[ℂ] H := fun X ↦ ∑ j : Fin d, (T j).adjoint * X * T j
  have hpow : ∀ k : ℕ, ‖φ^[k] 1‖ ≤ ‖∑ j : Fin d, (T j).adjoint * T j‖ ^ k := by
    intro k
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero]
      exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc ‖φ (φ^[k] 1)‖ ≤ ‖∑ j : Fin d, (T j).adjoint * T j‖ * ‖φ^[k] 1‖ := norm_cpSum_le T _
        _ ≤ ‖∑ j : Fin d, (T j).adjoint * T j‖ * ‖∑ j : Fin d, (T j).adjoint * T j‖ ^ k :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = ‖∑ j : Fin d, (T j).adjoint * T j‖ ^ (k + 1) := by rw [pow_succ']
  refine le_of_tendsto (tendsto_opNorm_cpSum_pow hT) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ‖φ^[k] 1‖ ^ (1 / (2 * (k : ℝ)))
      ≤ (‖∑ j : Fin d, (T j).adjoint * T j‖ ^ k) ^ (1 / (2 * (k : ℝ))) :=
        Real.rpow_le_rpow (norm_nonneg _) (hpow k) hk_pos.le
    _ = ‖∑ j : Fin d, (T j).adjoint * T j‖ ^ ((k : ℝ) * (1 / (2 * (k : ℝ)))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    _ = ‖∑ j : Fin d, (T j).adjoint * T j‖ ^ (1 / 2 : ℝ) := by
        congr 1; field_simp [hk_ne]
    _ = √‖∑ j : Fin d, (T j).adjoint * T j‖ := (Real.sqrt_eq_rpow _).symm

end SpectralMappingAndJSR

section UnmarkedStandardTheorems

private noncomputable def piLpSingleCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [DecidableEq ι] (i : ι) :
    H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) i

@[simp]
private lemma piLpSingleCLM_ofLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [DecidableEq ι]
    (i j : ι) (x : H) :
    (piLpSingleCLM i x).ofLp j = if j = i then x else 0 := by
  simp [piLpSingleCLM]

private lemma norm_piLpSingleCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : H) :
    ‖piLpSingleCLM i x‖ = ‖x‖ := by
  have hsq : ‖piLpSingleCLM i x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma tendsto_finset_sum_zero {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℕ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma not_isUnit_exists_approx_ker_or_adjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : E →L[ℂ] E} (hX : ¬ IsUnit X) :
    (∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n ↦ X (u n)) atTop (𝓝 0)) ∨
    (∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n ↦ X.adjoint (u n)) atTop (𝓝 0)) := by
  by_cases happrox :
      ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n ↦ X (u n)) atTop (𝓝 0)
  · exact Or.inl happrox
  · right
    have hbb : ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖X x‖ := by
      by_contra hno
      push Not at hno
      choose x hx using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
      have hx_pos : ∀ n : ℕ, 0 < ‖x n‖ := fun n ↦ by
        by_contra hle
        have hx0 : ‖x n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
        have hlt := hx n
        rw [hx0, mul_zero] at hlt
        exact not_lt_of_ge (norm_nonneg _) hlt
      let u : ℕ → E := fun n ↦ ((‖x n‖ : ℂ)⁻¹) • x n
      refine happrox ⟨u, fun n ↦ ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (hx_pos n).ne']
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        have h1 : ‖X (u n)‖ = ‖X (x n)‖ / ‖x n‖ := by
          simp only [u, map_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div]
        rw [h1, div_le_iff₀ (hx_pos n)]
        exact (hx n).le
    obtain ⟨c, hcpos, hcle⟩ := hbb
    have hinj : Function.Injective X := (injective_iff_map_eq_zero X).mpr fun x hx ↦ by
      have h0 : c * ‖x‖ ≤ 0 := by simpa [hx] using hcle x
      have hx_le : ‖x‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using h0) hcpos
      exact norm_eq_zero.mp (le_antisymm hx_le (norm_nonneg _))
    have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hcpos.le⟩ X :=
      AddMonoidHomClass.antilipschitz_of_bound X fun x ↦ by
        have h1 : c⁻¹ * (c * ‖x‖) ≤ c⁻¹ * ‖X x‖ :=
          mul_le_mul_of_nonneg_left (hcle x) (inv_nonneg.mpr hcpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] at h1
        exact h1
    have hclosed : IsClosed (LinearMap.range X.toLinearMap : Set E) := by
      change IsClosed (Set.range X)
      exact (ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective X hinj).mpr
        ⟨⟨c⁻¹, inv_nonneg.mpr hcpos.le⟩, hanti⟩
    have hne_top : LinearMap.range X.toLinearMap ≠ ⊤ := by
      intro htop
      have hsurj : Function.Surjective X := fun y ↦ by
        have hy : y ∈ LinearMap.range X.toLinearMap := htop ▸ Submodule.mem_top
        exact hy
      exact hX (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩)
    have : (LinearMap.range X.toLinearMap).HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr hclosed
    have hne_bot : (LinearMap.range X.toLinearMap)ᗮ ≠ ⊥ := by
      rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
      exact hne_top
    obtain ⟨y, hy_mem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hadj_y : X.adjoint y = 0 := ext_inner_left ℂ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact hy_mem (X x) ⟨x, rfl⟩
    let u : ℕ → E := fun _ ↦ ((‖y‖ : ℂ)⁻¹) • y
    refine ⟨u, fun _ ↦ ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    · have hz : (fun n : ℕ ↦ X.adjoint (u n)) = 0 := by
        ext n
        simp [u, map_smul, hadj_y]
      rw [hz]
      exact tendsto_const_nhds

private lemma not_isUnit_vasilescuOp_of_piLpSingleCLM_tendsto {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T' : Fin d → E →L[ℂ] E) (S : Finset (Fin d)) (w : ℕ → E)
    (hw_norm : ∀ n, ‖w n‖ = 1)
    (hT_tend : ∀ j ∉ S, Tendsto (fun n ↦ T' j (w n)) atTop (𝓝 0))
    (hAdj_tend : ∀ j ∈ S, Tendsto (fun n ↦ (T' j).adjoint (w n)) atTop (𝓝 0)) :
    ¬ IsUnit (vasilescuOp T') := by
  rintro ⟨u, hu⟩
  let R : KoszulSpace d E →L[ℂ] KoszulSpace d E := ↑u⁻¹
  have hRu : R * vasilescuOp T' = 1 := by rw [← hu]; exact Units.inv_mul u
  let ψ : ℕ → KoszulSpace d E := fun n ↦ piLpSingleCLM S (w n)
  have hψ_norm : ∀ n, ‖ψ n‖ = 1 := fun n ↦ by
    rw [norm_piLpSingleCLM, hw_norm n]
  have hcoord : ∀ U : Finset (Fin d),
      Tendsto (fun n ↦ (vasilescuOp T' (ψ n)).ofLp U) atTop (𝓝 0) := by
    intro U
    have hdiff : Tendsto (fun n ↦ koszulDiff T' (ψ n) U) atTop (𝓝 0) := by
      simp_rw [koszulDiff_apply]
      refine tendsto_finset_sum_zero U fun j hjU ↦ ?_
      by_cases hUS : U.erase j = S
      · have hjS : j ∉ S := hUS ▸ Finset.notMem_erase j U
        have hsub : (fun n ↦ (koszulSign j (U.erase j) : ℂ) • T' j ((ψ n) (U.erase j))) =
            fun n ↦ (koszulSign j S : ℂ) • T' j (w n) := by
          ext n; simp [ψ, hUS]
        rw [hsub]
        exact by
          simpa using (tendsto_const_nhds (x := (koszulSign j S : ℂ))).smul (hT_tend j hjS)
      · have h0 : (fun n ↦ (koszulSign j (U.erase j) : ℂ) • T' j ((ψ n) (U.erase j))) = 0 := by
          ext n; simp [ψ, hUS]
        rw [h0]
        exact tendsto_const_nhds
    have hadj : Tendsto (fun n ↦ (koszulDiff T').adjoint (ψ n) U) atTop (𝓝 0) := by
      simp_rw [adjoint_koszulDiff_apply]
      refine tendsto_finset_sum_zero Uᶜ fun j hjUc ↦ ?_
      by_cases hUS : insert j U = S
      · have hjS : j ∈ S := hUS ▸ Finset.mem_insert_self j U
        have hsub : (fun n ↦ (koszulSign j U : ℂ) • (T' j).adjoint ((ψ n) (insert j U))) =
            fun n ↦ (koszulSign j U : ℂ) • (T' j).adjoint (w n) := by
          ext n; simp [ψ, hUS]
        rw [hsub]
        exact by
          simpa using (tendsto_const_nhds (x := (koszulSign j U : ℂ))).smul (hAdj_tend j hjS)
      · have h0 :
            (fun n ↦ (koszulSign j U : ℂ) • (T' j).adjoint ((ψ n) (insert j U))) = 0 := by
          ext n; simp [ψ, hUS]
        rw [h0]
        exact tendsto_const_nhds
    simpa [vasilescuOp_apply] using hdiff.add hadj
  have hnorm_sq : Tendsto (fun n ↦ ‖vasilescuOp T' (ψ n)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    have ht := tendsto_finset_sum_zero Finset.univ fun U _ ↦ by
      simpa using ((hcoord U).norm.pow 2)
    simpa using ht
  have hbound : ∀ n, 1 ≤ ‖R‖ ^ 2 * ‖vasilescuOp T' (ψ n)‖ ^ 2 := fun n ↦ by
    have h1 : ψ n = R (vasilescuOp T' (ψ n)) := by
      simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hRu (ψ n)).symm
    calc (1 : ℝ) = ‖ψ n‖ ^ 2 := by rw [hψ_norm n, one_pow]
      _ = ‖R (vasilescuOp T' (ψ n))‖ ^ 2 := by rw [← h1]
      _ ≤ (‖R‖ * ‖vasilescuOp T' (ψ n)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
      _ = ‖R‖ ^ 2 * ‖vasilescuOp T' (ψ n)‖ ^ 2 := mul_pow _ _ _
  have hlim : Tendsto (fun n ↦ ‖R‖ ^ 2 * ‖vasilescuOp T' (ψ n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using hnorm_sq.const_mul (‖R‖ ^ 2)
  linarith [ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)]

/-- **Ceauşescu–Vasilescu Theorem for Operator Pairs** (Z. Ceauşescu and F.-H. Vasilescu,
*Proc. Amer. Math. Soc.* **72** (1978), 505–508, Theorem 2.2): for arbitrary bounded linear
operators $A \in \mathcal{B}(H_1)$ and $B \in \mathcal{B}(H_2)$ on complex Hilbert spaces,
$\sigma(A \mathbin{\widehat{\otimes}} I, I \mathbin{\widehat{\otimes}} B) =
\sigma(A) \times \sigma(B)$. Proved under standard Lean axioms. -/
theorem taylorSpectrum_hilbertTensor_pair
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    taylorSpectrum ![HilbertTensor.mapL A (1 : H₂ →L[ℂ] H₂),
        HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) B] =
      {μ : Fin 2 → ℂ | μ 0 ∈ spectrum ℂ A ∧ μ 1 ∈ spectrum ℂ B} := by
  let T : Fin 2 → HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
    ![HilbertTensor.mapL A (1 : H₂ →L[ℂ] H₂), HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) B]
  have hT_comm : ∀ j k : Fin 2, Commute (T j) (T k) := fun j k ↦ by
    fin_cases j <;> fin_cases k
    · exact Commute.refl _
    · change HilbertTensor.mapL A 1 * HilbertTensor.mapL 1 B =
        HilbertTensor.mapL 1 B * HilbertTensor.mapL A 1
      rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul, mul_one, one_mul]
    · change HilbertTensor.mapL 1 B * HilbertTensor.mapL A 1 =
        HilbertTensor.mapL A 1 * HilbertTensor.mapL 1 B
      rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul, mul_one, one_mul]
    · exact Commute.refl _
  have hsub_left : ∀ (S : H₁ →L[ℂ] H₁) (z : ℂ),
      HilbertTensor.mapL S (1 : H₂ →L[ℂ] H₂) - z • 1 =
        HilbertTensor.mapL (S - z • 1) (1 : H₂ →L[ℂ] H₂) := fun S z ↦ by
    refine HilbertTensor.hom_ext fun x y ↦ ?_
    simp [sub_eq_add_neg, HilbertTensor.add_tmul]
  have hsub_right : ∀ (S : H₂ →L[ℂ] H₂) (z : ℂ),
      HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) S - z • 1 =
        HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) (S - z • 1) := fun S z ↦ by
    refine HilbertTensor.hom_ext fun x y ↦ ?_
    simp [sub_eq_add_neg, HilbertTensor.tmul_add]
  ext μ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hμ
    by_contra hnot
    rw [not_and_or] at hnot
    have hT'_comm : ∀ j k : Fin 2, Commute (T j - μ j • 1) (T k - μ k • 1) := fun j k ↦
      ((hT_comm j k).sub_right ((Commute.one_right _).smul_right _)).sub_left
        (((Commute.one_left _).smul_left _).sub_right
          (((Commute.one_right _).smul_left _).smul_right _))
    rcases hnot with hA | hB
    · have huA : IsUnit (A - μ 0 • (1 : H₁ →L[ℂ] H₁)) := by
        rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hA
        simpa [sub_eq_add_neg, add_comm] using hA.neg
      have h0 : T 0 - μ 0 • 1 =
          HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ (A - μ 0 • (1 : H₁ →L[ℂ] H₁)) := by
        rw [HilbertTensor.includeLeftStarAlgHom_apply]
        exact hsub_left A (μ 0)
      have hu0 : IsUnit (T 0 - μ 0 • 1) := by
        rw [h0]
        exact huA.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)
      exact (mem_taylorSpectrum_iff).mp hμ
        (koszulDiff_exact_of_isUnit_coord hT'_comm (j₀ := 0) hu0)
    · have huB : IsUnit (B - μ 1 • (1 : H₂ →L[ℂ] H₂)) := by
        rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hB
        simpa [sub_eq_add_neg, add_comm] using hB.neg
      have h1 : T 1 - μ 1 • 1 =
          HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ (B - μ 1 • (1 : H₂ →L[ℂ] H₂)) := by
        rw [HilbertTensor.includeRightStarAlgHom_apply]
        exact hsub_right B (μ 1)
      have hu1 : IsUnit (T 1 - μ 1 • 1) := by
        rw [h1]
        exact huB.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)
      exact (mem_taylorSpectrum_iff).mp hμ
        (koszulDiff_exact_of_isUnit_coord hT'_comm (j₀ := 1) hu1)
  · rintro ⟨hA, hB⟩
    rw [mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hT_comm]
    let A' : H₁ →L[ℂ] H₁ := A - μ 0 • 1
    let B' : H₂ →L[ℂ] H₂ := B - μ 1 • 1
    let T' : Fin 2 → HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
      fun j ↦ T j - μ j • 1
    have hT'0 : T' 0 = HilbertTensor.mapL A' (1 : H₂ →L[ℂ] H₂) := hsub_left A (μ 0)
    have hT'1 : T' 1 = HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) B' := hsub_right B (μ 1)
    have hA'_not : ¬ IsUnit A' := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hA
      intro h; apply hA
      simpa [A', sub_eq_add_neg, add_comm] using h.neg
    have hB'_not : ¬ IsUnit B' := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hB
      intro h; apply hB
      simpa [B', sub_eq_add_neg, add_comm] using h.neg
    have hT0_tend : ∀ {u : ℕ → H₁} {v : ℕ → H₂}, (∀ n, ‖v n‖ = 1) →
        Tendsto (fun n ↦ A' (u n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ T' 0 (HilbertTensor.tmul ℂ (u n) (v n))) atTop (𝓝 0) := by
      intro u v hv hu
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun n ↦ ‖T' 0 (HilbertTensor.tmul ℂ (u n) (v n))‖) =
          fun n ↦ ‖A' (u n)‖ := by
        ext n
        rw [hT'0, HilbertTensor.mapL_tmul, HilbertTensor.norm_tmul,
          show (1 : H₂ →L[ℂ] H₂) (v n) = v n from rfl, hv n, mul_one]
      rw [heq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hu
    have hT0adj_tend : ∀ {u : ℕ → H₁} {v : ℕ → H₂}, (∀ n, ‖v n‖ = 1) →
        Tendsto (fun n ↦ A'.adjoint (u n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ (T' 0).adjoint (HilbertTensor.tmul ℂ (u n) (v n))) atTop (𝓝 0) := by
      intro u v hv hu
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun n ↦ ‖(T' 0).adjoint (HilbertTensor.tmul ℂ (u n) (v n))‖) =
          fun n ↦ ‖A'.adjoint (u n)‖ := by
        ext n
        rw [hT'0, show (1 : H₂ →L[ℂ] H₂) = .id ℂ H₂ from rfl,
          HilbertTensor.adjoint_mapL_id_right, HilbertTensor.mapL_tmul,
          HilbertTensor.norm_tmul, ContinuousLinearMap.id_apply, hv n, mul_one]
      rw [heq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hu
    have hT1_tend : ∀ {u : ℕ → H₁} {v : ℕ → H₂}, (∀ n, ‖u n‖ = 1) →
        Tendsto (fun n ↦ B' (v n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ T' 1 (HilbertTensor.tmul ℂ (u n) (v n))) atTop (𝓝 0) := by
      intro u v hu hv
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun n ↦ ‖T' 1 (HilbertTensor.tmul ℂ (u n) (v n))‖) =
          fun n ↦ ‖B' (v n)‖ := by
        ext n
        rw [hT'1, HilbertTensor.mapL_tmul, HilbertTensor.norm_tmul,
          show (1 : H₁ →L[ℂ] H₁) (u n) = u n from rfl, hu n, one_mul]
      rw [heq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hv
    have hT1adj_tend : ∀ {u : ℕ → H₁} {v : ℕ → H₂}, (∀ n, ‖u n‖ = 1) →
        Tendsto (fun n ↦ B'.adjoint (v n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ (T' 1).adjoint (HilbertTensor.tmul ℂ (u n) (v n))) atTop (𝓝 0) := by
      intro u v hu hv
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun n ↦ ‖(T' 1).adjoint (HilbertTensor.tmul ℂ (u n) (v n))‖) =
          fun n ↦ ‖B'.adjoint (v n)‖ := by
        ext n
        rw [hT'1, show (1 : H₁ →L[ℂ] H₁) = .id ℂ H₁ from rfl,
          HilbertTensor.adjoint_mapL_id_left, HilbertTensor.mapL_tmul,
          HilbertTensor.norm_tmul, ContinuousLinearMap.id_apply, hu n, one_mul]
      rw [heq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hv
    rcases not_isUnit_exists_approx_ker_or_adjoint hA'_not with
      ⟨u, hunorm, hutend⟩ | ⟨u, hunorm, hutend⟩ <;>
    rcases not_isUnit_exists_approx_ker_or_adjoint hB'_not with
      ⟨v, hvnorm, hvtend⟩ | ⟨v, hvnorm, hvtend⟩
    · refine not_isUnit_vasilescuOp_of_piLpSingleCLM_tendsto T' ∅
        (fun n ↦ HilbertTensor.tmul ℂ (u n) (v n))
        (fun n ↦ by simp [hunorm n, hvnorm n])
        (fun j _ ↦ by fin_cases j <;> [exact hT0_tend hvnorm hutend; exact hT1_tend hunorm hvtend])
        (fun j hj ↦ by simp at hj)
    · refine not_isUnit_vasilescuOp_of_piLpSingleCLM_tendsto T' {1}
        (fun n ↦ HilbertTensor.tmul ℂ (u n) (v n))
        (fun n ↦ by simp [hunorm n, hvnorm n])
        (fun j hj ↦ by
          fin_cases j
          · exact hT0_tend hvnorm hutend
          · simp at hj)
        (fun j hj ↦ by
          fin_cases j
          · simp at hj
          · exact hT1adj_tend hunorm hvtend)
    · refine not_isUnit_vasilescuOp_of_piLpSingleCLM_tendsto T' {0}
        (fun n ↦ HilbertTensor.tmul ℂ (u n) (v n))
        (fun n ↦ by simp [hunorm n, hvnorm n])
        (fun j hj ↦ by
          fin_cases j
          · simp at hj
          · exact hT1_tend hunorm hvtend)
        (fun j hj ↦ by
          fin_cases j
          · exact hT0adj_tend hvnorm hutend
          · simp at hj)
    · refine not_isUnit_vasilescuOp_of_piLpSingleCLM_tendsto T' {0, 1}
        (fun n ↦ HilbertTensor.tmul ℂ (u n) (v n))
        (fun n ↦ by simp [hunorm n, hvnorm n])
        (fun j hj ↦ by fin_cases j <;> simp at hj)
        (fun j _ ↦ by
          fin_cases j <;> [exact hT0adj_tend hvnorm hutend; exact hT1adj_tend hunorm hvtend])

section BaseCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Single-operator base case ($d = 1$) of Taylor's polynomial spectral mapping theorem, proved
directly under standard Lean axioms from `spectrum.map_polynomial_aeval` and
`taylorSpectrum_fin_one`. -/
theorem taylorSpectralMapping_mvPolynomial_fin_one (T : Fin 1 → H →L[ℂ] H)
    (p : MvPolynomial (Fin 1) ℂ) :
    spectrum ℂ (tuplePolyEval T p) =
      (fun μ : Fin 1 → ℂ ↦ MvPolynomial.eval μ p) '' taylorSpectrum T := by
  by_cases hnt : Nontrivial H
  · have : Nontrivial (H →L[ℂ] H) :=
      ⟨⟨1, 0, fun h ↦ by
        obtain ⟨x, hx⟩ := exists_ne (0 : H)
        exact hx (by simpa using DFunLike.congr_fun h x)⟩⟩
    let q : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) p
    have heval_eq : ∀ μ : Fin 1 → ℂ, Polynomial.eval (μ 0) q = MvPolynomial.eval μ p :=
      fun μ ↦ by
        have h2 := MvPolynomial.eval₂_uniqueAlgEquiv (R := ℂ) (S := ℂ) (σ := Fin 1)
          (f := p) (φ := RingHom.id ℂ) (a := μ)
        rw [MvPolynomial.eval₂_id, Fin.default_eq_zero] at h2
        exact h2
    rw [tuplePolyEval_fin_one_eq_aeval T p, spectrum.map_polynomial_aeval (T 0) q,
      taylorSpectrum_fin_one]
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hzw⟩ ↦ ⟨fun _ ↦ w, hw, ?_⟩, fun ⟨μ, hμ, hzμ⟩ ↦ ⟨μ 0, hμ, ?_⟩⟩
    · simpa [← heval_eq (fun _ ↦ w)] using hzw
    · simpa [heval_eq μ] using hzμ
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hts : taylorSpectrum T = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false, mem_taylorSpectrum_iff, not_not]
      intro ψ
      refine ⟨fun _ ↦ ⟨0, ?_⟩, fun _ ↦ ?_⟩ <;> (ext U; exact Subsingleton.elim _ _)
    rw [spectrum.of_subsingleton, hts, Set.image_empty]

/-- Single-operator base case ($d = 1$) of the joint spectral radius formula, proved directly
under standard Lean axioms from Gelfand's spectral radius formula. -/
theorem tendsto_opNorm_cpSum_pow_fin_one (T : Fin 1 → H →L[ℂ] H) :
    Tendsto (fun k : ℕ ↦
      ‖(fun X : H →L[ℂ] H ↦ ∑ j : Fin 1, (T j).adjoint * X * T j)^[k] 1‖ ^
        (1 / (2 * (k : ℝ)))) atTop (𝓝 (jointSpectralRadius T)) := by
  let φ : (H →L[ℂ] H) → H →L[ℂ] H := fun X ↦ ∑ j : Fin 1, (T j).adjoint * X * T j
  change Tendsto (fun k : ℕ ↦ ‖φ^[k] 1‖ ^ (1 / (2 * (k : ℝ)))) atTop
    (𝓝 (jointSpectralRadius T))
  by_cases hnt : Nontrivial H
  · have hpow : ∀ k : ℕ, φ^[k] 1 = (T 0).adjoint ^ k * (T 0) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [φ, Fin.sum_univ_one, Fin.isValue]
        rw [pow_succ', pow_succ]
        simp only [mul_assoc]
    have hnorm : ∀ k : ℕ, ‖φ^[k] 1‖ = ‖T 0 ^ k‖ ^ 2 := fun k ↦ by
      rw [hpow k, ← ContinuousLinearMap.star_eq_adjoint, ← star_pow,
        CStarRing.norm_star_mul_self, sq]
    have htop : spectralRadius ℂ (T 0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_eNorm ℂ (T 0))
    have hgelf : Tendsto (fun k : ℕ ↦ ‖T 0 ^ k‖ ^ (1 / (k : ℝ))) atTop
        (𝓝 (spectralRadius ℂ (T 0)).toReal) := by
      have ht := (ENNReal.continuousAt_toReal htop).tendsto.comp
        (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (T 0))
      refine ht.congr fun k ↦ ?_
      simp [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [jointSpectralRadius_fin_one T]
    refine hgelf.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hnorm k, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp [hk_ne]
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hj : jointSpectralRadius T = 0 := by
      have hts : taylorSpectrum T = ∅ := by
        ext μ
        simp only [Set.mem_empty_iff_false, iff_false, mem_taylorSpectrum_iff, not_not]
        intro ψ
        refine ⟨fun _ ↦ ⟨0, ?_⟩, fun _ ↦ ?_⟩ <;> (ext U; exact Subsingleton.elim _ _)
      rw [jointSpectralRadius_def, hts, Set.image_empty, Real.sSup_empty]
    rw [hj]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hzero : φ^[k] 1 = 0 := Subsingleton.elim _ _
    have hpos : (1 / (2 * (k : ℝ))) ≠ 0 := by positivity
    rw [hzero, norm_zero, Real.zero_rpow hpos]

end BaseCases

section SharpnessWitnesses

private noncomputable def shiftE0 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)

private lemma shift2Op_adjoint_apply (x : WithLp 2 (ℂ × ℂ)) :
    shift2Op.adjoint x = WithLp.toLp 2 (0, (WithLp.ofLp x).1) := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp [shift2Op_apply]

private lemma shift2Op_mul_adjoint_add :
    shift2Op.adjoint * shift2Op + shift2Op * shift2Op.adjoint = 1 := by
  ext x
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [mul_apply_eq_comp, shift2Op_apply, shift2Op_adjoint_apply]
  · simp [mul_apply_eq_comp, shift2Op_apply, shift2Op_adjoint_apply]

/-- The 2D nilpotent shift `shift2Op` does not commute with its Hilbert adjoint
`shift2Op.adjoint`. -/
theorem not_commute_shift2Op_pair : ¬ Commute shift2Op shift2Op.adjoint := by
  intro hcomm
  have h1 := DFunLike.congr_fun hcomm.eq shiftE0
  have hl : (shift2Op * shift2Op.adjoint) shiftE0 = shiftE0 := by
    simp [mul_apply_eq_comp, shift2Op_adjoint_apply, shift2Op_apply, shiftE0]
  have hr : (shift2Op.adjoint * shift2Op) shiftE0 = 0 := by
    simp [mul_apply_eq_comp, shift2Op_adjoint_apply, shift2Op_apply, shiftE0]
  rw [hl, hr] at h1
  have hc := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp z).1) h1
  simp [shiftE0] at hc

/-- The non-commuting pair `(shift2Op, shift2Op.adjoint)` has Taylor joint spectrum equal to all
of $\mathbb{C}^2$ because its shifted Koszul differentials fail $\delta^2 = 0$ at every point. -/
theorem taylorSpectrum_shift2Op_pair :
    taylorSpectrum ![shift2Op, shift2Op.adjoint] = Set.univ := by
  ext μ
  simp only [Set.mem_univ, iff_true, mem_taylorSpectrum_iff]
  intro hex
  let B : Fin 2 → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    fun j ↦ ![shift2Op, shift2Op.adjoint] j - μ j • 1
  let δ := koszulDiff B
  let φ : KoszulSpace 2 (WithLp 2 (ℂ × ℂ)) := piLpSingleCLM (∅ : Finset (Fin 2)) shiftE0
  have hsq : δ (δ φ) = 0 := (hex (δ φ)).mpr ⟨φ, rfl⟩
  have h0 : δ φ ({0} : Finset (Fin 2)) = B 0 shiftE0 := by
    rw [koszulDiff_apply, Finset.sum_singleton, Finset.erase_singleton, koszulSign_empty]
    simp [φ]
  have h1 : δ φ ({1} : Finset (Fin 2)) = B 1 shiftE0 := by
    rw [koszulDiff_apply, Finset.sum_singleton, Finset.erase_singleton, koszulSign_empty]
    simp [φ]
  have h01 : δ (δ φ) ({0, 1} : Finset (Fin 2)) =
      B 0 (δ φ ({1} : Finset (Fin 2))) - B 1 (δ φ ({0} : Finset (Fin 2))) := by
    rw [koszulDiff_apply, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    have he0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
    have hs0 : koszulSign (0 : Fin 2) {1} = 1 := by simp [koszulSign_def]
    have hs1 : koszulSign (1 : Fin 2) {0} = -1 := by
      have hcard : (({0} : Finset (Fin 2)).filter (· < (1 : Fin 2))).card = 1 := by decide
      rw [koszulSign_def, hcard, pow_one]
    rw [he0, he1, hs0, hs1]
    simp [sub_eq_add_neg]
  have hcomm_diff : B 0 (B 1 shiftE0) - B 1 (B 0 shiftE0) = shiftE0 := by
    have h_step : B 0 (B 1 shiftE0) - B 1 (B 0 shiftE0) =
        shift2Op (shift2Op.adjoint shiftE0) - shift2Op.adjoint (shift2Op shiftE0) := by
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, sub_apply, smul_apply,
        one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul,
        mul_comm (μ 0) (μ 1)]
      abel
    rw [h_step]
    exact WithLp.ofLp_injective 2 (by simp [shift2Op_apply, shift2Op_adjoint_apply, shiftE0])
  have hval := congrArg (fun ψ : KoszulSpace 2 (WithLp 2 (ℂ × ℂ)) ↦ ψ ({0, 1} : Finset (Fin 2)))
    hsq
  change δ (δ φ) ({0, 1} : Finset (Fin 2)) = 0 at hval
  rw [h01, h0, h1, hcomm_diff] at hval
  have hc := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp z).1) hval
  simp [shiftE0] at hc

/-- Taylor's polynomial spectral mapping theorem fails for the non-commuting pair
`(shift2Op, shift2Op.adjoint)` at $p(X_0, X_1) = X_0$. -/
theorem shift2Op_pair_violates_taylorSpectralMapping :
    spectrum ℂ (tuplePolyEval ![shift2Op, shift2Op.adjoint] (MvPolynomial.X 0)) ≠
      (fun μ : Fin 2 → ℂ ↦ MvPolynomial.eval μ (MvPolynomial.X 0)) ''
        taylorSpectrum ![shift2Op, shift2Op.adjoint] := by
  intro heq
  have h1_not : (1 : ℂ) ∉
      spectrum ℂ (tuplePolyEval ![shift2Op, shift2Op.adjoint] (MvPolynomial.X 0)) := by
    rw [tuplePolyEval_X, Matrix.cons_val_zero, spectrum.notMem_iff,
      Algebra.algebraMap_eq_smul_one, one_smul]
    refine ⟨⟨1 - shift2Op, 1 + shift2Op, ?_, ?_⟩, rfl⟩
    · calc (1 - shift2Op) * (1 + shift2Op) = 1 - shift2Op ^ 2 := by noncomm_ring
        _ = 1 := by rw [shift2Op_sq, sub_zero]
    · calc (1 + shift2Op) * (1 - shift2Op) = 1 - shift2Op ^ 2 := by noncomm_ring
        _ = 1 := by rw [shift2Op_sq, sub_zero]
  have h1_mem : (1 : ℂ) ∈
      (fun μ : Fin 2 → ℂ ↦ MvPolynomial.eval μ (MvPolynomial.X 0)) ''
        taylorSpectrum ![shift2Op, shift2Op.adjoint] := by
    rw [taylorSpectrum_shift2Op_pair]
    exact ⟨fun _ ↦ 1, Set.mem_univ _, by simp⟩
  rw [← heq] at h1_mem
  exact h1_not h1_mem

/-- The Chō–Żelazko / Müller–Sołtysiak joint spectral radius formula fails for the non-commuting
pair `(shift2Op, shift2Op.adjoint)`: the $\Phi^k(I)$ norm $1/(2k)$-roots equal $1$ for all
$k \ge 1$ and converge to $1$, whereas the unbounded Taylor spectrum gives
`jointSpectralRadius ![shift2Op, shift2Op.adjoint] = 0 ≠ 1`. -/
theorem tendsto_opNorm_cpSum_pow_shift2Op_pair :
    ¬ Tendsto (fun k : ℕ ↦
      ‖(fun X : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
        ∑ j : Fin 2, (![shift2Op, shift2Op.adjoint] j).adjoint * X *
          ![shift2Op, shift2Op.adjoint] j)^[k] 1‖ ^
        (1 / (2 * (k : ℝ))))
      atTop (𝓝 (jointSpectralRadius ![shift2Op, shift2Op.adjoint])) := by
  intro htend
  let T := ![shift2Op, shift2Op.adjoint]
  let φ : (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) →
      WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    fun X ↦ ∑ j : Fin 2, (T j).adjoint * X * T j
  have hφ1 : φ 1 = 1 := by
    simp only [φ, T, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      ContinuousLinearMap.adjoint_adjoint, shift2Op_mul_adjoint_add]
  have hiter : ∀ k : ℕ, φ^[k] 1 = 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hφ1]
  have hnt : Nontrivial (WithLp 2 (ℂ × ℂ)) := ⟨⟨shiftE0, 0, fun h ↦ by
    have := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp z).1) h
    simp [shiftE0] at this⟩⟩
  have hnorm1 : ‖(1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))‖ = 1 :=
    ContinuousLinearMap.norm_id
  have ht1 : Tendsto (fun k : ℕ ↦ ‖φ^[k] 1‖ ^ (1 / (2 * (k : ℝ)))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hiter k, hnorm1, Real.one_rpow]
  have hnotbdd : ¬ BddAbove
      ((fun μ : Fin 2 → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' taylorSpectrum T) := by
    rw [taylorSpectrum_shift2Op_pair]
    rintro ⟨r, hr⟩
    let μ : Fin 2 → ℂ := ![((max r 0 + 1 : ℝ) : ℂ), 0]
    have hmem : ‖WithLp.toLp 2 μ‖ ∈
        (fun μ : Fin 2 → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' Set.univ := ⟨μ, Set.mem_univ _, rfl⟩
    have hle := hr hmem
    have hnorm_μ : ‖WithLp.toLp 2 μ‖ = max r 0 + 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      have hnonneg : 0 ≤ max r 0 + 1 := by linarith [le_max_right r 0]
      have h0 : ‖μ 0‖ = max r 0 + 1 := by
        change ‖((max r 0 + 1 : ℝ) : ℂ)‖ = max r 0 + 1
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      have h1 : ‖μ 1‖ = 0 := by simp [μ]
      rw [h0, h1, sq, zero_pow two_ne_zero, add_zero, ← sq, Real.sqrt_sq hnonneg]
    linarith [le_max_left r 0]
  have hj0 : jointSpectralRadius T = 0 := by
    rw [jointSpectralRadius_def]
    exact Real.sSup_of_not_bddAbove hnotbdd
  have huniq : (1 : ℝ) = jointSpectralRadius T := tendsto_nhds_unique ht1 htend
  rw [hj0] at huniq
  norm_num at huniq

end SharpnessWitnesses

end UnmarkedStandardTheorems

end ContinuousLinearMap
