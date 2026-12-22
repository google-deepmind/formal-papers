module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multivariable Polynomial Itô Formula for Multi-Brownian Itô Processes

This module establishes the product rule and general multivariable polynomial Itô formula for
localized multi-Brownian Itô processes (`ProbabilityTheory.IsMultiLocalItoProcess`) on
`MultiWienerSpace κ`:

1. `ProbabilityTheory.IsMultiLocalItoProcess.mul`: Itô product rule for two scalar
   `IsMultiLocalItoProcess` coordinate processes.
2. `ProbabilityTheory.IsMultiLocalItoProcess.comp_mvPolynomial`: general multivariable polynomial
   Itô formula for any `P : MvPolynomial (Fin d) ℝ` via structural induction.
3. `ProbabilityTheory.IsMultiLocalItoProcess.ae_eq_of_mvPolynomial_approx`: uniform-limit stability
   on compact cubes `[-L, L]^d` for bounded Itô processes with `BrownianIntegrable` diffusions.

## Main declarations

* `ProbabilityTheory.IsMultiLocalItoProcess.mul`,
  `ProbabilityTheory.IsMultiLocalItoProcess.comp_mvPolynomial`,
  `ProbabilityTheory.IsMultiLocalItoProcess.ae_eq_of_mvPolynomial_approx`.

## References

* Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei Lin, *FESSNC: Fast Exponentially Stable and Safe
  Neural Controller*, arXiv:2405.11406 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Product rule and multivariable polynomial Itô formula -/

section ProductAndPolynomial

variable {κ : Type*} [Fintype κ]

private lemma deriv_sq_eq :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  exact ⟨hd1, by rw [hd1]; ext x; simp⟩

private lemma isMultiLocalItoProcess_sq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  obtain ⟨hd1, hd2⟩ := deriv_sq_eq
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

/-- **Itô product rule** for two localized multi-Brownian Itô processes on `MultiWienerSpace κ`. -/
theorem IsMultiLocalItoProcess.mul
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b e : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c e) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω + ∑ k : κ, b k t ω * e k t ω)
      (fun k t ω ↦ X t ω * e k t ω + Y t ω * b k t ω) := by
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, b k t ω * e k t ω) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, b k t ω * e k t ω) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ b k t ω * e k t ω) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable
  have hpol := (((isMultiLocalItoProcess_sq (hX.add hY)).sub
    (isMultiLocalItoProcess_sq hX)).sub (isMultiLocalItoProcess_sq hY)).smul (1 / 2)
  refine hpol.congr_ae (hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X)
    (((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hY.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift)).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.mul
      (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable).add
      (hY.isStronglyPredictable_X.mul
        (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable))
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]
      have hsq : (1 / 2 : ℝ) *
          (∑ k : κ, (b k t ω + e k t ω) ^ 2 - ∑ k : κ, b k t ω ^ 2 - ∑ k : κ, e k t ω ^ 2) =
          ∑ k : κ, b k t ω * e k t ω := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination hsq)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply]; ring)

private lemma isStronglyPredictable_mvPolynomial_eval {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    (hX_pred : ∀ i : Fin d, IsStronglyPredictable ℱ (X i))
    (P : MvPolynomial (Fin d) ℝ) :
    IsStronglyPredictable ℱ
      (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    change StronglyMeasurable[ℱ.predictable]
      (Function.uncurry fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) (MvPolynomial.C r))
    simp only [MvPolynomial.eval_C]
    exact stronglyMeasurable_const
  | add P Q ihP ihQ =>
    have hsum : Function.uncurry (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) (P + Q)) =
        (Function.uncurry fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) P) +
        (Function.uncurry fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) Q) := by
      ext ⟨t, ω⟩; simp
    change StronglyMeasurable[ℱ.predictable] _
    rw [hsum]
    exact ihP.add ihQ
  | mul_X P i ihP =>
    have hmul :
        Function.uncurry (fun t ω ↦ MvPolynomial.eval (fun m ↦ X m t ω) (P * MvPolynomial.X i)) =
        (Function.uncurry fun t ω ↦ MvPolynomial.eval (fun m ↦ X m t ω) P) *
        Function.uncurry (X i) := by
      ext ⟨t, ω⟩; simp
    change StronglyMeasurable[ℱ.predictable] _
    rw [hmul]
    exact ihP.mul (hX_pred i)

private lemma eval_pderiv_X {d : ℕ} (v : Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.X j)) =
      if j = i then (1 : ℝ) else 0 := by
  rw [MvPolynomial.pderiv_X]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma eval_pderiv_pderiv_X {d : ℕ} (v : Fin d → ℝ) (i j l : Fin d) :
    MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.X l))) = 0 := by
  rw [MvPolynomial.pderiv_X]
  by_cases hlj : l = j
  · subst hlj; simp
  · simp [hlj]

/-- **Multivariable polynomial Itô formula** for a finite tuple of localized multi-Brownian Itô
processes on `MultiWienerSpace κ`. -/
theorem IsMultiLocalItoProcess.comp_mvPolynomial {d : ℕ}
    {X : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {X₀ : Fin d → MultiWienerSpace κ → ℝ}
    {a : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (X i) (X₀ i) (a i) (b i))
    (P : MvPolynomial (Fin d) ℝ) :
    IsMultiLocalItoProcess
      (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) P)
      (fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) P)
      (fun t ω ↦
        (∑ i : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * a i t ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) *
            ∑ k : κ, b i k t ω * b j k t ω)
      (fun k t ω ↦
        ∑ i : Fin d,
          MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * b i k t ω) := by
  classical
  have predE : ∀ Q : MvPolynomial (Fin d) ℝ,
      IsStronglyPredictable (multiWienerFiltration κ)
        (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) Q) :=
    isStronglyPredictable_mvPolynomial_eval (fun i ↦ (hX i).isStronglyPredictable_X)
  let mkDrift : MvPolynomial (Fin d) ℝ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun Q t ω ↦
    (∑ i : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * a i t ω) +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) *
        ∑ k : κ, b i k t ω * b j k t ω
  let mkDiff : MvPolynomial (Fin d) ℝ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun Q k t ω ↦
    ∑ i : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * b i k t ω
  have hpred_drift : ∀ Q, IsStronglyPredictable (multiWienerFiltration κ) (mkDrift Q) := by
    intro Q
    have h1 : IsStronglyPredictable (multiWienerFiltration κ) (fun t ω ↦
        ∑ i : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * a i t ω) := by
      change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ i : Fin d,
          MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * a i t ω) =
          ∑ i : Fin d, Function.uncurry (fun t ω ↦
            MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * a i t ω) by
        ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        (predE _).mul (hX i).isStronglyPredictable_drift
    have h2 : IsStronglyPredictable (multiWienerFiltration κ) (fun t ω ↦
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) *
            ∑ k : κ, b i k t ω * b j k t ω) := by
      change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
      refine StronglyMeasurable.const_mul ?_ (1 / 2 : ℝ)
      have heq2 : (fun p : ℝ≥0 × MultiWienerSpace κ ↦ ∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.eval (fun m ↦ X m p.1 p.2)
            (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) *
            ∑ k : κ, b i k p.1 p.2 * b j k p.1 p.2) =
          ∑ i : Fin d, ∑ j : Fin d, Function.uncurry (fun t ω ↦
            MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) *
              ∑ k : κ, b i k t ω * b j k t ω) := by ext ⟨t, ω⟩; simp
      rw [heq2]
      refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ (predE _).mul ?_
      change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, b i k t ω * b j k t ω) =
          ∑ k : κ, Function.uncurry (fun t ω ↦ b i k t ω * b j k t ω) by ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        ((hX i).locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
          ((hX j).locallyBrownianIntegrable_diff k).isStronglyPredictable
    exact h1.add h2
  have hpred_diff : ∀ Q k, IsStronglyPredictable (multiWienerFiltration κ) (mkDiff Q k) := by
    intro Q k
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ i : Fin d,
        MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * b i k t ω) =
        ∑ i : Fin d, Function.uncurry (fun t ω ↦
          MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i Q) * b i k t ω) by
      ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      (predE _).mul ((hX i).locallyBrownianIntegrable_diff k).isStronglyPredictable
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine (IsMultiLocalItoProcess.const (κ := κ) (stronglyMeasurable_const (b := r))).congr_ae
      (predE (MvPolynomial.C r)) (hpred_drift (MvPolynomial.C r)) (hpred_diff (MvPolynomial.C r))
      (.of_forall fun _ _ ↦ by simp)
      (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  | add P Q ihP ihQ =>
    refine (ihP.add ihQ).congr_ae
      (predE (P + Q)) (hpred_drift (P + Q)) (hpred_diff (P + Q))
      (.of_forall fun _ _ ↦ by simp)
      (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
        ring)
      (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        simp only [map_add, add_mul, Finset.sum_add_distrib])
  | mul_X P l ihP =>
    refine (ihP.mul (hX l)).congr_ae (predE (P * MvPolynomial.X l))
      (hpred_drift (P * MvPolynomial.X l)) (hpred_diff (P * MvPolynomial.X l))
      (.of_forall fun _ _ ↦ by simp) (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        simp only [MvPolynomial.pderiv_mul, eval_pderiv_X, eval_pderiv_pderiv_X, map_add, map_mul,
          MvPolynomial.eval_X, mul_zero]
        have h1 : (∑ i : Fin d, (MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) *
            X l t ω + MvPolynomial.eval (fun m ↦ X m t ω) P * (if l = i then (1 : ℝ) else 0)) *
            a i t ω) = MvPolynomial.eval (fun m ↦ X m t ω) P * a l t ω +
            X l t ω * ∑ i : Fin d,
              MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * a i t ω := by
          simp only [add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [add_comm, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        set B : Fin d → Fin d → ℝ := fun i j ↦ ∑ k : κ, b i k t ω * b j k t ω
        have hBsym : ∀ i j, B j i = B i j := fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hsum_A : ∑ i : Fin d, ∑ j : Fin d,
            (MvPolynomial.eval (fun m ↦ X m t ω)
              (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * X l t ω) * B i j =
            X l t ω * ∑ i : Fin d, ∑ j : Fin d,
              MvPolynomial.eval (fun m ↦ X m t ω)
                (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * B i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum_C1 : ∑ i : Fin d, ∑ j : Fin d,
            (MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv j P) *
              (if l = i then (1 : ℝ) else 0)) * B i j =
            ∑ j : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv j P) * B j l := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, hBsym l j]
        have hsum_C2 : ∑ i : Fin d, ∑ j : Fin d,
            (MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) *
              (if l = j then (1 : ℝ) else 0)) * B i j =
            ∑ i : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * B i l := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have hswap : ∑ k : κ, (∑ i : Fin d,
            MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * b i k t ω) *
            b l k t ω =
            ∑ i : Fin d, MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * B i l := by
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [B, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have h2 : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            ((MvPolynomial.eval (fun m ↦ X m t ω)
                (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * X l t ω +
              MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv j P) *
                (if l = i then (1 : ℝ) else 0)) +
             (MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) *
                (if l = j then (1 : ℝ) else 0) + (0 : ℝ))) * B i j =
            X l t ω * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              MvPolynomial.eval (fun m ↦ X m t ω)
                (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * B i j) +
            ∑ k : κ, (∑ i : Fin d,
              MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv i P) * b i k t ω) *
              b l k t ω := by
          simp only [add_zero, add_mul, Finset.sum_add_distrib, hsum_A, hsum_C1, hsum_C2, hswap]
          ring
        rw [h1, h2]; ring)
      (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        simp only [MvPolynomial.pderiv_mul, eval_pderiv_X, map_add, map_mul,
          MvPolynomial.eval_X, add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hcomm : ∑ x : Fin d,
            (MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv x P) * X l t ω) *
              b x k t ω =
            X l t ω * ∑ x : Fin d,
              MvPolynomial.eval (fun m ↦ X m t ω) (MvPolynomial.pderiv x P) * b x k t ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hcomm, add_comm])

private lemma continuous_mvPolynomial_eval {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add P R ihP ihR => simp only [map_add]; exact ihP.add ihR
  | mul_X P i ihP => simp only [map_mul, MvPolynomial.eval_X]; exact ihP.mul (continuous_apply i)

private lemma isStronglyPredictable_mul_poly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f g : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyPredictable ℱ f) (hg : IsStronglyPredictable ℱ g) :
    IsStronglyPredictable ℱ (fun t ω ↦ f t ω * g t ω) := by
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun t ω ↦ f t ω * g t ω) =
      Function.uncurry f * Function.uncurry g by ext ⟨t, ω⟩; rfl]
  exact hf.mul hg

private lemma brownianIntegrable_mul_of_bdd_poly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g β : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_pred : IsStronglyPredictable ℱ g) (hg_bdd : ∀ s ω, |g s ω| ≤ C)
    (hβ : BrownianIntegrable ℱ P β) :
    BrownianIntegrable ℱ P (fun s ω ↦ g s ω * β s ω) := by
  have hp := isStronglyPredictable_mul_poly hg_pred hβ.isStronglyPredictable
  refine ⟨hp, fun T ↦ ((hβ.memLp T).const_mul C).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  dsimp [Function.uncurry]; rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hg_bdd p.1 p.2) (abs_nonneg _)

private lemma brownianIntegrable_sum_poly {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι)
    (f : ι → ℝ≥0 → Ω → ℝ) (hf : ∀ i ∈ s, BrownianIntegrable ℱ P (f i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩
  | insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, f i t ω) =
        (f a) + (fun t ω ↦ ∑ i ∈ s, f i t ω) := by ext t ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_joint_subseq_tendsto_ae_poly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Finite ι] {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : ∀ i : ι, TendstoInMeasure P (f i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ι, ∀ᵐ ω ∂P, Tendsto (fun n ↦ f i (φ n) ω) atTop (𝓝 (g i ω)) := by
  classical
  cases nonempty_fintype ι
  have hex : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∀ᵐ ω ∂P, Tendsto (fun n ↦ f i (φ n) ω) atTop (𝓝 (g i ω)) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hi ↦ absurd hi (by simp)⟩
    | insert j s' _ ih =>
      obtain ⟨φ', hφ', hs'⟩ := ih
      obtain ⟨ψ, hψ, hj_ae⟩ := ((hf j).comp hφ'.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨φ' ∘ ψ, hφ'.comp hψ, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hj_ae
      · exact (hs' i his).mono fun _ hω ↦ hω.comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, hall⟩ := hex Finset.univ
  exact ⟨φ, hφ, fun i ↦ hall i (Finset.mem_univ i)⟩

private lemma compactSpace_box_poly {d : ℕ} (L : ℝ) :
    CompactSpace {x : Fin d → ℝ // ∀ l, |x l| ≤ L} := by
  have heq : {x : Fin d → ℝ | ∀ l, |x l| ≤ L} = Set.univ.pi fun _ : Fin d ↦ Set.Icc (-L) L := by
    ext x; simp [abs_le, Pi.le_def, forall_and]
  exact isCompact_iff_compactSpace.mp (heq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma isStronglyPredictable_comp_pi_poly {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z : Fin d → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ l, IsStronglyPredictable ℱ (Z l)) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun s ω ↦ g (fun l ↦ Z l s ω)) :=
  hg.comp_stronglyMeasurable
    (@Measurable.of_eval _ _ _ ℱ.predictable _ _ fun l ↦ (hZ l).measurable).stronglyMeasurable

private lemma exists_bdd_of_continuous_box_poly {d : ℕ} {Ω : Type*} {Z : Fin d → ℝ≥0 → Ω → ℝ}
    {L : ℝ} (hZ_bdd : ∀ l s ω, |Z l s ω| ≤ L) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ω, |g (fun l ↦ Z l s ω)| ≤ C := by
  have : CompactSpace {x : Fin d → ℝ // ∀ l, |x l| ≤ L} := compactSpace_box_poly L
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hg.comp continuous_subtypeVal :
      Continuous fun x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L} ↦ g x.val).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun s ω ↦ ?_⟩
  have hle := hC (⟨fun l ↦ Z l s ω, fun l ↦ hZ_bdd l s ω⟩ :
    {x : Fin d → ℝ // ∀ l, |x l| ≤ L}) (mem_univ _)
  rw [Real.norm_eq_abs] at hle
  exact hle.trans (le_max_right 0 C)

private lemma tendstoInMeasure_itoIntegral_pderiv_poly {d : ℕ}
    {Z : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ} {β : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hZ_pred : ∀ i : Fin d, IsStronglyPredictable (multiWienerFiltration κ) (Z i))
    (hβ_bi : ∀ i k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (β i k))
    {L : ℝ} (hZ_bdd : ∀ i s ω, |Z i s ω| ≤ L)
    {f₁ : Fin d → (Fin d → ℝ) → ℝ} (hf₁ : ∀ i, Continuous (f₁ i))
    {Pn : ℕ → MvPolynomial (Fin d) ℝ}
    (herr1 : ∀ i : Fin d, Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
      |f₁ i x.val - MvPolynomial.eval x.val (MvPolynomial.pderiv i (Pn n))|) atTop (𝓝 0))
    (t : ℝ≥0) (k : κ) :
    TendstoInMeasure (multiWienerMeasure κ)
      (fun n ω ↦ (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral
        (fun s ω' ↦ ∑ i : Fin d,
          MvPolynomial.eval (fun l ↦ Z l s ω') (MvPolynomial.pderiv i (Pn n)) * β i k s ω') t ω)
      atTop ((isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral
        (fun s ω' ↦ ∑ i : Fin d, f₁ i (fun l ↦ Z l s ω') * β i k s ω') t) := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  have : CompactSpace {x : Fin d → ℝ // ∀ l, |x l| ≤ L} := compactSpace_box_poly L
  have hbi_cont {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (i : Fin d) :
      BrownianIntegrable ℱ P (fun s ω ↦ g (fun l ↦ Z l s ω) * β i k s ω) := by
    obtain ⟨C, hC0, hC⟩ := exists_bdd_of_continuous_box_poly hZ_bdd hg
    exact brownianIntegrable_mul_of_bdd_poly hC0
      (isStronglyPredictable_comp_pi_poly hZ_pred hg) hC (hβ_bi i k)
  have hHn_term_bi (n : ℕ) (i : Fin d) :=
    hbi_cont (continuous_mvPolynomial_eval (MvPolynomial.pderiv i (Pn n))) i
  have hHlim_term_bi (i : Fin d) := hbi_cont (hf₁ i) i
  have hHn_bi (n : ℕ) := brownianIntegrable_sum_poly Finset.univ _ fun i _ ↦ hHn_term_bi n i
  have hHlim_bi := brownianIntegrable_sum_poly Finset.univ _ fun i _ ↦ hHlim_term_bi i
  have he1_le (i : Fin d) (n : ℕ) {x : Fin d → ℝ} (hx : ∀ l, |x l| ≤ L) :
      |f₁ i x - MvPolynomial.eval x (MvPolynomial.pderiv i (Pn n))| ≤
        ⨆ y : {y : Fin d → ℝ // ∀ l, |y l| ≤ L},
          |f₁ i y.val - MvPolynomial.eval y.val (MvPolynomial.pderiv i (Pn n))| :=
    le_ciSup ((isCompact_range ((continuous_abs.comp <|
      (hf₁ i).sub (continuous_mvPolynomial_eval _)).comp continuous_subtypeVal)).bddAbove) ⟨x, hx⟩
  have hmem (n : ℕ) (i : Fin d) : MemLp (Function.uncurry (fun s ω ↦
      (MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) -
        f₁ i (fun l ↦ Z l s ω)) * β i k s ω)) 2 ((timeMeasure t).prod P) := by
    rw [show (fun s ω ↦
        (MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) -
          f₁ i (fun l ↦ Z l s ω)) * β i k s ω) =
        (fun s ω ↦ MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) * β i k s ω) -
          fun s ω ↦ f₁ i (fun l ↦ Z l s ω) * β i k s ω by ext s ω; exact sub_mul _ _ _]
    exact ((hHn_term_bi n i).sub (hHlim_term_bi i)).memLp_timeMeasure t
  have hterm_l2 (i : Fin d) : Tendsto (fun n ↦ eLpNorm
      (Function.uncurry (fun s ω ↦
        (MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) -
          f₁ i (fun l ↦ Z l s ω)) * β i k s ω))
      2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun n ↦ hmem n i) ?_
    have hβ_int := ((hβ_bi i k).memLp_timeMeasure t).integrable_sq
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by rw [← zero_mul (∫ p, (β i k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)),
            ← zero_pow two_ne_zero]
          exact ((herr1 i).pow 2).mul_const _)
    rw [← integral_const_mul]
    refine integral_mono (hmem n i).integrable_sq (hβ_int.const_mul _) fun ⟨s, ω⟩ ↦ ?_
    dsimp only [Function.uncurry]; rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle := he1_le i n (fun l ↦ hZ_bdd l s ω); rw [abs_sub_comm] at hle
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsum_l2 : Tendsto (fun n ↦ eLpNorm
      (Function.uncurry (
        (fun s ω' ↦ ∑ i : Fin d,
          MvPolynomial.eval (fun l ↦ Z l s ω') (MvPolynomial.pderiv i (Pn n)) * β i k s ω') -
        fun s ω' ↦ ∑ i : Fin d, f₁ i (fun l ↦ Z l s ω') * β i k s ω'))
      2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by rw [show (0 : ℝ≥0∞) = ∑ _ : Fin d, 0 by simp]
          exact tendsto_finsetSum Finset.univ fun i _ ↦ hterm_l2 i)
      (fun _ ↦ bot_le) fun n ↦ ?_
    rw [show Function.uncurry (
        (fun s ω' ↦ ∑ i : Fin d,
          MvPolynomial.eval (fun l ↦ Z l s ω') (MvPolynomial.pderiv i (Pn n)) * β i k s ω') -
        fun s ω' ↦ ∑ i : Fin d, f₁ i (fun l ↦ Z l s ω') * β i k s ω') =
        ∑ i : Fin d, Function.uncurry (fun s ω ↦
          (MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) -
            f₁ i (fun l ↦ Z l s ω)) * β i k s ω) by
      ext ⟨s, ω⟩; simp [Finset.sum_sub_distrib, sub_mul]]
    exact eLpNorm_sum_le one_le_two
  refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (hsum_l2.congr fun n ↦ ?_)
  rw [← hW.eLpNorm_itoIntegral_eq hcW ((hHn_bi n).sub hHlim_bi) t]
  exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hcW (hHn_bi n) hHlim_bi).mono fun ω hω ↦ hω t)

/-- **Uniform-limit stability of the multivariable polynomial Itô formula** on compact cubes
`[-L, L]^d` for bounded localized multi-Brownian Itô processes with `BrownianIntegrable`
diffusions. -/
theorem IsMultiLocalItoProcess.ae_eq_of_mvPolynomial_approx {d : ℕ}
    {Z : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ} {Z₀ : Fin d → MultiWienerSpace κ → ℝ}
    {α : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ} {β : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hZ : ∀ i : Fin d, IsMultiLocalItoProcess (Z i) (Z₀ i) (α i) (β i))
    (hβ_bi : ∀ i k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (β i k))
    {L : ℝ} (hZ_bdd : ∀ i s ω, |Z i s ω| ≤ L) (hZ₀_bdd : ∀ i ω, |Z₀ i ω| ≤ L)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {f₁ : Fin d → (Fin d → ℝ) → ℝ} (hf₁ : ∀ i, Continuous (f₁ i))
    {f₂ : Fin d → Fin d → (Fin d → ℝ) → ℝ} (hf₂ : ∀ i j, Continuous (f₂ i j))
    {Pn : ℕ → MvPolynomial (Fin d) ℝ}
    (herr0 : Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
      |f x.val - MvPolynomial.eval x.val (Pn n)|) atTop (𝓝 0))
    (herr1 : ∀ i : Fin d, Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
      |f₁ i x.val - MvPolynomial.eval x.val (MvPolynomial.pderiv i (Pn n))|) atTop (𝓝 0))
    (herr2 : ∀ i j : Fin d, Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
      |f₂ i j x.val -
          MvPolynomial.eval x.val (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n)))|)
      atTop (𝓝 0))
    (t : ℝ≥0) :
    (fun ω ↦ f (fun i ↦ Z i t ω)) =ᵐ[multiWienerMeasure κ] fun ω ↦
      f (fun i ↦ Z₀ i ω) +
      (∫ s in Ioc 0 t,
        ((∑ i : Fin d, f₁ i (fun l ↦ Z l s ω) * α i s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          f₂ i j (fun l ↦ Z l s ω) * ∑ k : κ, β i k s ω * β j k s ω) ∂nnvolume) +
      ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral
        (fun s ω' ↦ ∑ i : Fin d, f₁ i (fun l ↦ Z l s ω') * β i k s ω') t ω := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  have : CompactSpace {x : Fin d → ℝ // ∀ l, |x l| ≤ L} := compactSpace_box_poly L
  have hZ_pred (l : Fin d) := (hZ l).isStronglyPredictable_X
  have hbdd_range {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
      BddAbove (range fun x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L} ↦ g x.val) :=
    (isCompact_range (hg.comp continuous_subtypeVal)).bddAbove
  let e0 (n : ℕ) : ℝ := ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
    |f x.val - MvPolynomial.eval x.val (Pn n)|
  let e1 (i : Fin d) (n : ℕ) : ℝ := ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
    |f₁ i x.val - MvPolynomial.eval x.val (MvPolynomial.pderiv i (Pn n))|
  let e2 (i j : Fin d) (n : ℕ) : ℝ := ⨆ x : {x : Fin d → ℝ // ∀ l, |x l| ≤ L},
    |f₂ i j x.val - MvPolynomial.eval x.val (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n)))|
  have he0_le (n : ℕ) {x : Fin d → ℝ} (hx : ∀ l, |x l| ≤ L) :
      |f x - MvPolynomial.eval x (Pn n)| ≤ e0 n :=
    le_ciSup (hbdd_range <| continuous_abs.comp <| hf.sub (continuous_mvPolynomial_eval _)) ⟨x, hx⟩
  have he1_le (i : Fin d) (n : ℕ) {x : Fin d → ℝ} (hx : ∀ l, |x l| ≤ L) :
      |f₁ i x - MvPolynomial.eval x (MvPolynomial.pderiv i (Pn n))| ≤ e1 i n :=
    le_ciSup (hbdd_range <| continuous_abs.comp <| (hf₁ i).sub (continuous_mvPolynomial_eval _))
      ⟨x, hx⟩
  have he2_le (i j : Fin d) (n : ℕ) {x : Fin d → ℝ} (hx : ∀ l, |x l| ≤ L) :
      |f₂ i j x - MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n)))| ≤
        e2 i j n :=
    le_ciSup (hbdd_range <| continuous_abs.comp <| (hf₂ i j).sub (continuous_mvPolynomial_eval _))
      ⟨x, hx⟩
  have hHn_bi (n : ℕ) (k : κ) : BrownianIntegrable ℱ P
      (fun s ω ↦ ∑ i : Fin d,
        MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) * β i k s ω) :=
    brownianIntegrable_sum_poly Finset.univ _ fun i _ ↦ by
      obtain ⟨C, hC0, hC⟩ := exists_bdd_of_continuous_box_poly hZ_bdd
        (continuous_mvPolynomial_eval (MvPolynomial.pderiv i (Pn n)))
      exact brownianIntegrable_mul_of_bdd_poly hC0
        (isStronglyPredictable_comp_pi_poly hZ_pred (continuous_mvPolynomial_eval _)) hC
        (hβ_bi i k)
  have hito_Pn (n : ℕ) :
      (fun ω ↦ MvPolynomial.eval (fun i ↦ Z i t ω) (Pn n)) =ᵐ[P] fun ω ↦
        MvPolynomial.eval (fun i ↦ Z₀ i ω) (Pn n) +
        (∫ s in Ioc 0 t,
          ((∑ i : Fin d, MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn n)) *
              α i s ω) +
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            MvPolynomial.eval (fun l ↦ Z l s ω)
                (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n))) *
              ∑ k : κ, β i k s ω * β j k s ω) ∂nnvolume) +
        ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral
          (fun s ω' ↦ ∑ i : Fin d,
            MvPolynomial.eval (fun l ↦ Z l s ω') (MvPolynomial.pderiv i (Pn n)) * β i k s ω')
          t ω := by
    have hp := IsMultiLocalItoProcess.comp_mvPolynomial hZ (Pn n)
    filter_upwards [hp.eq_indist, multiWienerLocalItoIntegral_eq_multiItoIntegral (hHn_bi n)]
      with ω h1 h2
    exact (h1 t).trans (by rw [h2 t, multiItoIntegral_apply])
  obtain ⟨φ, hφ, hI_ae⟩ := exists_joint_subseq_tendsto_ae_poly fun k ↦
    tendstoInMeasure_itoIntegral_pderiv_poly hZ_pred hβ_bi hZ_bdd hf₁ herr1 t k
  have hβ_mul_int (i j : Fin d) (k : κ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ β i k s ω * β j k s ω) (Ioc 0 t) nnvolume :=
    ((hβ_bi i k).locallyBrownianIntegrable.ae_integrableOn_mul
      (hβ_bi j k).locallyBrownianIntegrable).mono fun ω hω ↦ hω t
  filter_upwards [ae_all_iff.mpr fun i ↦ (hZ i).ae_integrableOn_drift,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hβ_mul_int i j),
    ae_all_iff.mpr hI_ae, ae_all_iff.mpr hito_Pn] with ω hαω hβω hIω hitoω
  have hLHS : Tendsto (fun m ↦ MvPolynomial.eval (fun i ↦ Z i t ω) (Pn (φ m))) atTop
      (𝓝 (f (fun i ↦ Z i t ω))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (herr0.comp hφ.tendsto_atTop)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact he0_le (φ m) fun l ↦ hZ_bdd l t ω
  have hZ0_lim : Tendsto (fun m ↦ MvPolynomial.eval (fun i ↦ Z₀ i ω) (Pn (φ m))) atTop
      (𝓝 (f (fun i ↦ Z₀ i ω))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (herr0.comp hφ.tendsto_atTop)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact he0_le (φ m) fun l ↦ hZ₀_bdd l ω
  have hdr_int {g1 : Fin d → (Fin d → ℝ) → ℝ} {g2 : Fin d → Fin d → (Fin d → ℝ) → ℝ}
      (hg1 : ∀ i, Continuous (g1 i)) (hg2 : ∀ i j, Continuous (g2 i j)) :
      IntegrableOn (fun s ↦
        (∑ i : Fin d, g1 i (fun l ↦ Z l s ω) * α i s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          g2 i j (fun l ↦ Z l s ω) * ∑ k : κ, β i k s ω * β j k s ω) (Ioc 0 t) nnvolume := by
    have h1 (i : Fin d) : IntegrableOn (fun s ↦ g1 i (fun l ↦ Z l s ω) * α i s ω)
        (Ioc 0 t) nnvolume := by
      obtain ⟨C, _, hC⟩ := exists_bdd_of_continuous_box_poly hZ_bdd (hg1 i)
      exact ((hαω i t).norm.const_mul C).mono'
        ((((isStronglyPredictable_mul_poly (isStronglyPredictable_comp_pi_poly hZ_pred (hg1 i))
          (hZ i).isStronglyPredictable_drift).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hC s ω) (abs_nonneg _))
    have h2 (i j : Fin d) : IntegrableOn
        (fun s ↦ g2 i j (fun l ↦ Z l s ω) * ∑ k : κ, β i k s ω * β j k s ω)
        (Ioc 0 t) nnvolume := by
      obtain ⟨C, _, hC⟩ := exists_bdd_of_continuous_box_poly hZ_bdd (hg2 i j)
      have hs : IntegrableOn (fun s ↦ ∑ k : κ, β i k s ω * β j k s ω) (Ioc 0 t) nnvolume :=
        integrable_finsetSum Finset.univ fun k _ ↦ hβω i j k
      have hβ_pred : IsStronglyPredictable ℱ (fun s ω' ↦ ∑ k : κ, β i k s ω' * β j k s ω') := by
        change StronglyMeasurable[ℱ.predictable] _
        rw [show Function.uncurry (fun s ω' ↦ ∑ k : κ, β i k s ω' * β j k s ω') =
            ∑ k : κ, Function.uncurry (fun s ω' ↦ β i k s ω' * β j k s ω') by ext ⟨s, ω'⟩; simp]
        exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
          isStronglyPredictable_mul_poly (hβ_bi i k).isStronglyPredictable
            (hβ_bi j k).isStronglyPredictable
      exact (hs.norm.const_mul C).mono'
        ((((isStronglyPredictable_mul_poly (isStronglyPredictable_comp_pi_poly hZ_pred (hg2 i j))
          hβ_pred).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hC s ω) (abs_nonneg _))
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h1 i).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ h2 i j).const_mul (1 / 2))
  have hdr_Pn_int (n : ℕ) :=
    hdr_int (fun i ↦ continuous_mvPolynomial_eval (MvPolynomial.pderiv i (Pn n)))
      (fun i j ↦ continuous_mvPolynomial_eval
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n))))
  have hdr_F_int := hdr_int hf₁ hf₂
  have hInt_lim : Tendsto (fun m ↦ ∫ s in Ioc 0 t,
      ((∑ i : Fin d, MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn (φ m))) *
          α i s ω) +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.eval (fun l ↦ Z l s ω)
            (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn (φ m)))) *
          ∑ k : κ, β i k s ω * β j k s ω) ∂nnvolume) atTop
      (𝓝 (∫ s in Ioc 0 t,
        ((∑ i : Fin d, f₁ i (fun l ↦ Z l s ω) * α i s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          f₂ i j (fun l ↦ Z l s ω) * ∑ k : κ, β i k s ω * β j k s ω) ∂nnvolume)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let B1 (i : Fin d) : ℝ := ∫ s in Ioc 0 t, |α i s ω| ∂nnvolume
    let B2 (i j : Fin d) : ℝ := ∫ s in Ioc 0 t, |∑ k : κ, β i k s ω * β j k s ω| ∂nnvolume
    have hmaj_lim : Tendsto (fun m ↦ (∑ i : Fin d, e1 i (φ m) * B1 i) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, e2 i j (φ m) * B2 i j) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun m ↦ ∑ i : Fin d, e1 i (φ m) * B1 i) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _ : Fin d, 0 by simp]
        exact tendsto_finsetSum Finset.univ fun i _ ↦ by
          rw [← zero_mul (B1 i)]; exact ((herr1 i).comp hφ.tendsto_atTop).mul_const (B1 i)
      have ht2 : Tendsto (fun m ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, e2 i j (φ m) * B2 i j)
          atTop (𝓝 0) := by
        rw [show (0 : ℝ) = (1 / 2 : ℝ) * ∑ _ : Fin d, ∑ _ : Fin d, 0 by simp]
        exact (tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦ by
            rw [← zero_mul (B2 i j)]
            exact ((herr2 i j).comp hφ.tendsto_atTop).mul_const (B2 i j)).const_mul (1 / 2 : ℝ)
      rw [← add_zero (0 : ℝ)]; exact ht1.add ht2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj_lim
    rw [← integral_sub (hdr_Pn_int (φ m)) hdr_F_int]
    have hi1 (i : Fin d) : IntegrableOn (fun s ↦ e1 i (φ m) * |α i s ω|) (Ioc 0 t) nnvolume :=
      ((hαω i t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul _
    have hi2 (i j : Fin d) : IntegrableOn
        (fun s ↦ e2 i j (φ m) * |∑ k : κ, β i k s ω * β j k s ω|) (Ioc 0 t) nnvolume :=
      (((integrable_finsetSum Finset.univ fun k _ ↦ hβω i j k).norm).congr
        (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul _
    have hrhs_int := (integrable_finsetSum Finset.univ fun i _ ↦ hi1 i).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j).const_mul (1 / 2))
    have hpt (s : ℝ≥0) : ‖((∑ i : Fin d,
          MvPolynomial.eval (fun l ↦ Z l s ω) (MvPolynomial.pderiv i (Pn (φ m))) * α i s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.eval (fun l ↦ Z l s ω)
              (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn (φ m)))) *
            ∑ k : κ, β i k s ω * β j k s ω) -
        ((∑ i : Fin d, f₁ i (fun l ↦ Z l s ω) * α i s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          f₂ i j (fun l ↦ Z l s ω) * ∑ k : κ, β i k s ω * β j k s ω)‖ ≤
        (∑ i : Fin d, e1 i (φ m) * |α i s ω|) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          e2 i j (φ m) * |∑ k : κ, β i k s ω * β j k s ω| := by
      rw [Real.norm_eq_abs, show ∀ a1 a2 b1 b2 : ℝ, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2)
        by intros; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (he1_le i (φ m) fun l ↦ hZ_bdd l s ω) (abs_nonneg _)
      · rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (he2_le i j (φ m) fun l ↦ hZ_bdd l s ω) (abs_nonneg _)
    have hrhs_eq : (∫ s in Ioc 0 t, ((∑ i : Fin d, e1 i (φ m) * |α i s ω|) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          e2 i j (φ m) * |∑ k : κ, β i k s ω * β j k s ω|) ∂nnvolume) =
        (∑ i : Fin d, e1 i (φ m) * B1 i) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, e2 i j (φ m) * B2 i j := by
      rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hi1 i)
        ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j).const_mul (1 / 2)),
        integral_finsetSum Finset.univ fun i _ ↦ hi1 i, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j]
      simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hi2 _ j, integral_const_mul]; rfl
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono ((hdr_Pn_int (φ m)).sub hdr_F_int).norm hrhs_int hpt).trans_eq hrhs_eq)
  exact tendsto_nhds_unique hLHS
    (((hZ0_lim.add hInt_lim).add (tendsto_finsetSum Finset.univ fun k _ ↦ hIω k)).congr fun m ↦
      (hitoω (φ m)).symm)

end ProductAndPolynomial

end ProbabilityTheory

end
end
