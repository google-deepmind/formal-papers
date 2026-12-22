module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

import Mathlib.Algebra.BigOperators.Fin

/-!
# Symmetric Ternary Krichevsky–Trofimov Sequential Prediction

This module develops paper-independent sequential prediction and redundancy theory for the
symmetric ternary Dirichlet-multinomial model with Dirichlet prior
$\mathrm{Dir}(1/3, 1/3, 1/3)$ on the $2$-simplex:

1. **Sequential predictive probabilities**: for action counts $(r, g, u) \in \mathbb{N}^3$, we
   define `ProbabilityTheory.ternaryKTResetProb`, `ProbabilityTheory.ternaryKTGrowProb`, and
   `ProbabilityTheory.ternaryKTMaintainProb`, prove positivity and unit-sum normalization, and
   assemble `ProbabilityTheory.ternaryKTPredictiveVec` and
   `ProbabilityTheory.ternaryKTPredictiveDist : PMF (Fin 3)`.
2. **Dirichlet marginal weights and exact simplex integral**: we define the closed-form Gamma
   ratio `ProbabilityTheory.ternaryDirichletWeight` and the $2$-simplex integral
   `ProbabilityTheory.ternaryDirichletIntegral` against `TauCeti.Probability.dirichletMeasure`,
   prove their exact equality, establish one-step multiplicative updates, and prove unit-sum
   normalization over all length-$n$ ternary sequences `Fin n → Fin 3`.
3. **Non-asymptotic redundancy upper bounds**: we establish the explicit code-length bounds
   `ProbabilityTheory.ternaryDirichletNegLogWeight_le_two_mul_log` and
   `ProbabilityTheory.ternaryDirichletNegLogWeight_le` with explicit linear constant
   `ProbabilityTheory.ternaryDirichletCodeConst = 10`.

All results in this module rely strictly on standard Lean axioms.

## References

* Manan Mittal, Kanad Sarkar, Ryan M. Corey, John R. Buck, Andrew C. Singer, *Universal
  Short-Time Fourier Transform: Data-Adaptive Window-Length Selection for Time-Frequency
  Analysis*, arXiv:2610.37795 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

public section

namespace ProbabilityTheory

open scoped BigOperators

/-- Krichevsky–Trofimov predictive probability for the first ternary action (reset) after
observing counts `(r, g, u)` under the symmetric `Dir(1/3, 1/3, 1/3)` prior. -/
@[expose]
def ternaryKTResetProb (r g u : ℕ) : ℝ :=
  ((r : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1)

/-- Unapplied definitional equality for `ternaryKTResetProb`. -/
theorem ternaryKTResetProb_def :
    ternaryKTResetProb =
      fun r g u : ℕ ↦ ((r : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) := rfl

/-- Applied definitional equality for `ternaryKTResetProb`. -/
@[simp, grind =]
theorem ternaryKTResetProb_apply (r g u : ℕ) :
    ternaryKTResetProb r g u = ((r : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) := rfl

/-- Krichevsky–Trofimov predictive probability for the second ternary action (grow) after
observing counts `(r, g, u)` under the symmetric `Dir(1/3, 1/3, 1/3)` prior. -/
@[expose]
def ternaryKTGrowProb (r g u : ℕ) : ℝ :=
  ((g : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1)

/-- Unapplied definitional equality for `ternaryKTGrowProb`. -/
theorem ternaryKTGrowProb_def :
    ternaryKTGrowProb =
      fun r g u : ℕ ↦ ((g : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) := rfl

/-- Applied definitional equality for `ternaryKTGrowProb`. -/
@[simp, grind =]
theorem ternaryKTGrowProb_apply (r g u : ℕ) :
    ternaryKTGrowProb r g u = ((g : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) := rfl

/-- Krichevsky–Trofimov predictive probability for the third ternary action (maintain) after
observing counts `(r, g, u)` under the symmetric `Dir(1/3, 1/3, 1/3)` prior. -/
@[expose]
def ternaryKTMaintainProb (r g u : ℕ) : ℝ :=
  ((u : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1)

/-- Unapplied definitional equality for `ternaryKTMaintainProb`. -/
theorem ternaryKTMaintainProb_def :
    ternaryKTMaintainProb =
      fun r g u : ℕ ↦ ((u : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) := rfl

/-- Applied definitional equality for `ternaryKTMaintainProb`. -/
@[simp, grind =]
theorem ternaryKTMaintainProb_apply (r g u : ℕ) :
    ternaryKTMaintainProb r g u = ((u : ℝ) + 1 / 3) / ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) := rfl

/-- Strict positivity of `ternaryKTResetProb`. -/
theorem ternaryKTResetProb_pos (r g u : ℕ) : 0 < ternaryKTResetProb r g u := by
  rw [ternaryKTResetProb_apply]; positivity

/-- Strict positivity of `ternaryKTGrowProb`. -/
theorem ternaryKTGrowProb_pos (r g u : ℕ) : 0 < ternaryKTGrowProb r g u := by
  rw [ternaryKTGrowProb_apply]; positivity

/-- Strict positivity of `ternaryKTMaintainProb`. -/
theorem ternaryKTMaintainProb_pos (r g u : ℕ) : 0 < ternaryKTMaintainProb r g u := by
  rw [ternaryKTMaintainProb_apply]; positivity

/-- The three ternary Krichevsky–Trofimov predictive probabilities sum to `1`. -/
theorem ternaryKTResetProb_add_ternaryKTGrowProb_add_ternaryKTMaintainProb (r g u : ℕ) :
    ternaryKTResetProb r g u + ternaryKTGrowProb r g u + ternaryKTMaintainProb r g u = 1 := by
  rw [ternaryKTResetProb_apply, ternaryKTGrowProb_apply, ternaryKTMaintainProb_apply]
  have hden : (r : ℝ) + (g : ℝ) + (u : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Canonical `Fin 3 → ℝ` predictive probability vector for the symmetric ternary
Krichevsky–Trofimov predictor at counts `(r, g, u)`. -/
@[expose]
def ternaryKTPredictiveVec (r g u : ℕ) (x : Fin 3) : ℝ :=
  ![ternaryKTResetProb r g u, ternaryKTGrowProb r g u, ternaryKTMaintainProb r g u] x

/-- Unapplied definitional equality for `ternaryKTPredictiveVec`. -/
theorem ternaryKTPredictiveVec_def :
    ternaryKTPredictiveVec =
      fun r g u x ↦
        ![ternaryKTResetProb r g u, ternaryKTGrowProb r g u, ternaryKTMaintainProb r g u] x := rfl

/-- Applied definitional equality for `ternaryKTPredictiveVec`. -/
@[simp, grind =]
theorem ternaryKTPredictiveVec_apply (r g u : ℕ) (x : Fin 3) :
    ternaryKTPredictiveVec r g u x =
      ![ternaryKTResetProb r g u, ternaryKTGrowProb r g u, ternaryKTMaintainProb r g u] x := rfl

/-- Evaluation of `ternaryKTPredictiveVec` at `0`. -/
@[simp]
theorem ternaryKTPredictiveVec_zero (r g u : ℕ) :
    ternaryKTPredictiveVec r g u 0 = ternaryKTResetProb r g u := rfl

/-- Evaluation of `ternaryKTPredictiveVec` at `1`. -/
@[simp]
theorem ternaryKTPredictiveVec_one (r g u : ℕ) :
    ternaryKTPredictiveVec r g u 1 = ternaryKTGrowProb r g u := rfl

/-- Evaluation of `ternaryKTPredictiveVec` at `2`. -/
theorem ternaryKTPredictiveVec_two (r g u : ℕ) :
    ternaryKTPredictiveVec r g u 2 = ternaryKTMaintainProb r g u := rfl

/-- Strict positivity of every coordinate of `ternaryKTPredictiveVec`. -/
theorem ternaryKTPredictiveVec_pos (r g u : ℕ) (x : Fin 3) :
    0 < ternaryKTPredictiveVec r g u x := by
  fin_cases x
  · exact ternaryKTResetProb_pos r g u
  · exact ternaryKTGrowProb_pos r g u
  · exact ternaryKTMaintainProb_pos r g u

/-- `ternaryKTPredictiveVec r g u` is a valid probability distribution on `Fin 3`. -/
theorem isProbDist_ternaryKTPredictiveVec (r g u : ℕ) :
    IsProbDist (ternaryKTPredictiveVec r g u) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ (ternaryKTPredictiveVec_pos r g u x).le, ?_⟩
  rw [Fin.sum_univ_three]
  exact ternaryKTResetProb_add_ternaryKTGrowProb_add_ternaryKTMaintainProb r g u

/-- Canonical `PMF (Fin 3)` predictive distribution for the symmetric ternary
Krichevsky–Trofimov predictor at counts `(r, g, u)`. -/
@[expose]
def ternaryKTPredictiveDist (r g u : ℕ) : PMF (Fin 3) :=
  (isProbDist_ternaryKTPredictiveVec r g u).toPMF

/-- Unapplied definitional equality for `ternaryKTPredictiveDist`. -/
theorem ternaryKTPredictiveDist_def :
    ternaryKTPredictiveDist = fun r g u ↦ (isProbDist_ternaryKTPredictiveVec r g u).toPMF := rfl

/-- Applied definitional equality for `ternaryKTPredictiveDist`. -/
@[simp, grind =]
theorem ternaryKTPredictiveDist_apply (r g u : ℕ) (x : Fin 3) :
    ternaryKTPredictiveDist r g u x = ENNReal.ofReal (ternaryKTPredictiveVec r g u x) := rfl

/-- Closed-form symmetric ternary Dirichlet-multinomial marginal probability weight
`Γ(r + 1/3) Γ(g + 1/3) Γ(u + 1/3) / (Γ(1/3)^3 Γ(r + g + u + 1))`. -/
@[expose]
def ternaryDirichletWeight (r g u : ℕ) : ℝ :=
  Real.Gamma ((r : ℝ) + 1 / 3) * Real.Gamma ((g : ℝ) + 1 / 3) * Real.Gamma ((u : ℝ) + 1 / 3) /
    (Real.Gamma (1 / 3) ^ 3 * Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1))

/-- Unapplied definitional equality for `ternaryDirichletWeight`. -/
theorem ternaryDirichletWeight_def :
    ternaryDirichletWeight =
      fun r g u : ℕ ↦
        Real.Gamma ((r : ℝ) + 1 / 3) * Real.Gamma ((g : ℝ) + 1 / 3) *
            Real.Gamma ((u : ℝ) + 1 / 3) /
          (Real.Gamma (1 / 3) ^ 3 * Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1)) := rfl

/-- Applied definitional equality for `ternaryDirichletWeight`. -/
@[simp, grind =]
theorem ternaryDirichletWeight_apply (r g u : ℕ) :
    ternaryDirichletWeight r g u =
      Real.Gamma ((r : ℝ) + 1 / 3) * Real.Gamma ((g : ℝ) + 1 / 3) * Real.Gamma ((u : ℝ) + 1 / 3) /
        (Real.Gamma (1 / 3) ^ 3 * Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1)) := rfl

/-- Strict positivity of `ternaryDirichletWeight`. -/
theorem ternaryDirichletWeight_pos (r g u : ℕ) : 0 < ternaryDirichletWeight r g u := by
  rw [ternaryDirichletWeight_apply]
  have h1 : 0 < Real.Gamma ((r : ℝ) + 1 / 3) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((g : ℝ) + 1 / 3) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma ((u : ℝ) + 1 / 3) := Real.Gamma_pos_of_pos (by positivity)
  have h0 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Normalization of `ternaryDirichletWeight` at the empty history `(0, 0, 0)`. -/
theorem ternaryDirichletWeight_zero : ternaryDirichletWeight 0 0 0 = 1 := by
  rw [ternaryDirichletWeight_apply]
  have h0 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [Real.Gamma_one]
  field_simp [h0]

private lemma ternaryDirichletWeight_succ_denom (r g u : ℕ) :
    Real.Gamma (1 / 3) ≠ 0 ∧
      Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) ≠ 0 ∧
      (r : ℝ) + (g : ℝ) + (u : ℝ) + 1 ≠ 0 :=
  ⟨(Real.Gamma_pos_of_pos (by positivity)).ne',
    (Real.Gamma_pos_of_pos (by positivity)).ne', by positivity⟩

/-- Multiplicative update of `ternaryDirichletWeight` upon observing the first action
(`r ↦ r + 1`). -/
theorem ternaryDirichletWeight_succ_reset (r g u : ℕ) :
    ternaryDirichletWeight (r + 1) g u =
      ternaryKTResetProb r g u * ternaryDirichletWeight r g u := by
  rw [ternaryDirichletWeight_apply, ternaryKTResetProb_apply, ternaryDirichletWeight_apply]
  have hr : ((r + 1 : ℕ) : ℝ) + 1 / 3 = ((r : ℝ) + 1 / 3) + 1 := by push_cast; ring
  have htot :
      ((r + 1 : ℕ) : ℝ) + (g : ℝ) + (u : ℝ) + 1 = ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [hr, htot, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  obtain ⟨h0, hG, hden⟩ := ternaryDirichletWeight_succ_denom r g u
  field_simp [h0, hG, hden]

/-- Multiplicative update of `ternaryDirichletWeight` upon observing the second action
(`g ↦ g + 1`). -/
theorem ternaryDirichletWeight_succ_grow (r g u : ℕ) :
    ternaryDirichletWeight r (g + 1) u =
      ternaryKTGrowProb r g u * ternaryDirichletWeight r g u := by
  rw [ternaryDirichletWeight_apply, ternaryKTGrowProb_apply, ternaryDirichletWeight_apply]
  have hg : ((g + 1 : ℕ) : ℝ) + 1 / 3 = ((g : ℝ) + 1 / 3) + 1 := by push_cast; ring
  have htot :
      (r : ℝ) + ((g + 1 : ℕ) : ℝ) + (u : ℝ) + 1 = ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [hg, htot, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  obtain ⟨h0, hG, hden⟩ := ternaryDirichletWeight_succ_denom r g u
  field_simp [h0, hG, hden]

/-- Multiplicative update of `ternaryDirichletWeight` upon observing the third action
(`u ↦ u + 1`). -/
theorem ternaryDirichletWeight_succ_maintain (r g u : ℕ) :
    ternaryDirichletWeight r g (u + 1) =
      ternaryKTMaintainProb r g u * ternaryDirichletWeight r g u := by
  rw [ternaryDirichletWeight_apply, ternaryKTMaintainProb_apply, ternaryDirichletWeight_apply]
  have hu : ((u + 1 : ℕ) : ℝ) + 1 / 3 = ((u : ℝ) + 1 / 3) + 1 := by push_cast; ring
  have htot :
      (r : ℝ) + (g : ℝ) + ((u + 1 : ℕ) : ℝ) + 1 = ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [hu, htot, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  obtain ⟨h0, hG, hden⟩ := ternaryDirichletWeight_succ_denom r g u
  field_simp [h0, hG, hden]

/-- Marginal likelihood integral of `x 0 ^ r * x 1 ^ g * x 2 ^ u` over the $2$-simplex with
respect to `TauCeti.Probability.dirichletMeasure (fun _ ↦ 1 / 3)`. -/
@[expose]
def ternaryDirichletIntegral (r g u : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), x 0 ^ r * x 1 ^ g * x 2 ^ u ∂
    TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ))

/-- Unapplied definitional equality for `ternaryDirichletIntegral`. -/
theorem ternaryDirichletIntegral_def :
    ternaryDirichletIntegral =
      fun r g u : ℕ ↦
        ∫ x : EuclideanSpace ℝ (Fin 3), x 0 ^ r * x 1 ^ g * x 2 ^ u ∂
          TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := rfl

/-- Applied definitional equality for `ternaryDirichletIntegral`. -/
@[simp, grind =]
theorem ternaryDirichletIntegral_apply (r g u : ℕ) :
    ternaryDirichletIntegral r g u =
      ∫ x : EuclideanSpace ℝ (Fin 3), x 0 ^ r * x 1 ^ g * x 2 ^ u ∂
        TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := rfl

/-- Exact evaluation of `ternaryDirichletIntegral r g u` as `ternaryDirichletWeight r g u`. -/
theorem ternaryDirichletIntegral_eq_ternaryDirichletWeight (r g u : ℕ) :
    ternaryDirichletIntegral r g u = ternaryDirichletWeight r g u := by
  let k : Fin 3 → ℕ := ![r, g, u]
  have hprod :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ r * x 1 ^ g * x 2 ^ u) =
        fun x : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, x i ^ k i := by
    ext x; rw [Fin.prod_univ_three]; rfl
  rw [ternaryDirichletIntegral_apply, hprod,
    TauCeti.Probability.integral_prod_pow_dirichletMeasure (fun _ ↦ by positivity) k,
    ternaryDirichletWeight_apply]
  have hsum_a : ∑ _ : Fin 3, (1 / 3 : ℝ) = 1 := by rw [Fin.sum_univ_three]; norm_num
  have hsum_k : ∑ i : Fin 3, (k i : ℝ) = (r : ℝ) + (g : ℝ) + (u : ℝ) := by
    rw [Fin.sum_univ_three]; rfl
  rw [hsum_a, hsum_k, Real.Gamma_one, Fin.prod_univ_three]
  have hk0 : k 0 = r := rfl
  have hk1 : k 1 = g := rfl
  have hk2 : k 2 = u := rfl
  rw [hk0, hk1, hk2]
  have h0 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG : Real.Gamma ((r : ℝ) + (g : ℝ) + (u : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcomm : 1 + ((r : ℝ) + (g : ℝ) + (u : ℝ)) = (r : ℝ) + (g : ℝ) + (u : ℝ) + 1 := by ring
  rw [hcomm]
  simp only [add_comm (1 / 3 : ℝ)]
  field_simp [h0, hG]

/-- Number of occurrences of symbol `x : Fin 3` in a finite ternary sequence `a : Fin n → Fin 3`. -/
@[expose]
def seqCountFin3 {n : ℕ} (a : Fin n → Fin 3) (x : Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ a i = x).card

/-- Unapplied definitional equality for `seqCountFin3`. -/
theorem seqCountFin3_def :
    @seqCountFin3 = fun n (a : Fin n →
      Fin 3) x ↦ (Finset.univ.filter fun i : Fin n ↦ a i = x).card :=
  rfl

/-- Applied definitional equality for `seqCountFin3`. -/
@[simp, grind =]
theorem seqCountFin3_apply {n : ℕ} (a : Fin n → Fin 3) (x : Fin 3) :
    seqCountFin3 a x = (Finset.univ.filter fun i : Fin n ↦ a i = x).card := rfl

/-- The symbol counts of any sequence `a : Fin n → Fin 3` partition `n`. -/
theorem sum_seqCountFin3_eq {n : ℕ} (a : Fin n → Fin 3) :
    seqCountFin3 a 0 + seqCountFin3 a 1 + seqCountFin3 a 2 = n := by
  have hsum :
      seqCountFin3 a 0 + seqCountFin3 a 1 + seqCountFin3 a 2 = ∑ x : Fin 3, seqCountFin3 a x := by
    rw [Fin.sum_univ_three]
  rw [hsum]
  simp only [seqCountFin3_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma seqCountFin3_cons {n : ℕ} (c : Fin 3) (b : Fin n → Fin 3) (x : Fin 3) :
    seqCountFin3 (Fin.cons c b) x = seqCountFin3 b x + if c = x then 1 else 0 := by
  simp only [seqCountFin3_apply, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  ring

private lemma sum_fin3_weight_cons {n : ℕ} (b : Fin n → Fin 3) :
    ∑ c : Fin 3,
      ternaryDirichletWeight
        (seqCountFin3 (Fin.cons c b) 0)
        (seqCountFin3 (Fin.cons c b) 1)
        (seqCountFin3 (Fin.cons c b) 2) =
      ternaryDirichletWeight (seqCountFin3 b 0) (seqCountFin3 b 1) (seqCountFin3 b 2) := by
  rw [Fin.sum_univ_three]
  simp only [seqCountFin3_cons, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero]
  have h02 : ((0 : Fin 3) = (2 : Fin 3)) = False := by decide
  have h12 : ((1 : Fin 3) = (2 : Fin 3)) = False := by decide
  have h20 : ((2 : Fin 3) = (0 : Fin 3)) = False := by decide
  have h21 : ((2 : Fin 3) = (1 : Fin 3)) = False := by decide
  simp only [h02, h12, h20, h21, ↓reduceIte, add_zero]
  rw [ternaryDirichletWeight_succ_reset, ternaryDirichletWeight_succ_grow,
    ternaryDirichletWeight_succ_maintain]
  have hprob := ternaryKTResetProb_add_ternaryKTGrowProb_add_ternaryKTMaintainProb
    (seqCountFin3 b 0) (seqCountFin3 b 1) (seqCountFin3 b 2)
  linear_combination
    ternaryDirichletWeight (seqCountFin3 b 0) (seqCountFin3 b 1) (seqCountFin3 b 2) * hprob

/-- The symmetric ternary Dirichlet-multinomial weights sum to `1` over all sequences of length
`n`. -/
theorem sum_ternaryDirichletWeight_seq_eq_one (n : ℕ) :
    ∑ a : Fin n → Fin 3,
      ternaryDirichletWeight (seqCountFin3 a 0) (seqCountFin3 a 1) (seqCountFin3 a 2) = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [seqCountFin3_apply, Finset.filter_eq_empty_iff.mpr (fun i ↦ Fin.elim0 i),
      Finset.card_empty, ternaryDirichletWeight_zero]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 3)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Fin.consEquiv_apply, sum_fin3_weight_cons]
    exact ih

/-- Explicit linear redundancy constant (`10`) in the non-asymptotic ternary
Krichevsky–Trofimov code-length upper bound. -/
@[expose]
def ternaryDirichletCodeConst : ℝ := 10

/-- Definitional equality for `ternaryDirichletCodeConst`. -/
theorem ternaryDirichletCodeConst_def : ternaryDirichletCodeConst = 10 := rfl

private lemma gamma_natCast_add_one_third (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 3) =
      Real.Gamma (1 / 3) * ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, add_right_comm,
      Real.Gamma_add_one (by positivity), ih]
    ring

private lemma ternaryDirichletWeight_eq_prod (r g u : ℕ) :
    ternaryDirichletWeight r g u =
      ((∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
        (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3)) *
        (∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3))) /
        ((r + g + u).factorial : ℝ) := by
  rw [ternaryDirichletWeight_apply, gamma_natCast_add_one_third r,
    gamma_natCast_add_one_third g, gamma_natCast_add_one_third u]
  have htot : (r : ℝ) + (g : ℝ) + (u : ℝ) + 1 = (((r + g + u : ℕ) : ℝ)) + 1 := by push_cast; ring
  rw [htot, Real.Gamma_nat_eq_factorial]
  have h0 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : (((r + g + u).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h0, hfac]

private lemma ternaryDirichletWeight_zero_zero (u : ℕ) :
    ternaryDirichletWeight 0 0 u =
      (∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3)) / (u.factorial : ℝ) := by
  rw [ternaryDirichletWeight_eq_prod]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul, zero_add]

private lemma inv_sq_le_ternaryDirichletWeight_zero_zero (u : ℕ) :
    (1 : ℝ) / (((u + 1 : ℕ) : ℝ) ^ 2) ≤ ternaryDirichletWeight 0 0 u := by
  induction u with
  | zero =>
    rw [ternaryDirichletWeight_zero]
    norm_num
  | succ u ih =>
    rw [ternaryDirichletWeight_succ_maintain, ternaryKTMaintainProb_apply]
    simp only [CharP.cast_eq_zero, zero_add]
    have hstep :
        (1 : ℝ) / (((u + 2 : ℕ) : ℝ) ^ 2) ≤
          ((u : ℝ) + 1 / 3) / ((u : ℝ) + 1) * ((1 : ℝ) / (((u + 1 : ℕ) : ℝ) ^ 2)) := by
      have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
      have hu2 : (0 : ℝ) < (u : ℝ) + 2 := by positivity
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hw_pos := ternaryDirichletWeight_pos 0 0 u
    calc
      (1 : ℝ) / (((u + 1 + 1 : ℕ) : ℝ) ^ 2)
          ≤ ((u : ℝ) + 1 / 3) / ((u : ℝ) + 1) * ((1 : ℝ) / (((u + 1 : ℕ) : ℝ) ^ 2)) := hstep
      _ ≤ ((u : ℝ) + 1 / 3) / ((u : ℝ) + 1) * ternaryDirichletWeight 0 0 u := by gcongr

/-- Quadratic-log code-length upper bound `-log w(0, 0, M - 1) ≤ 2 log M` for a stationary
sequence with `r = g = 0` and `u = M - 1`. -/
theorem ternaryDirichletNegLogWeight_le_two_mul_log {M : ℕ} (hM : 0 < M) :
    -Real.log (ternaryDirichletWeight 0 0 (M - 1)) ≤ 2 * Real.log (M : ℝ) := by
  have hbound : (1 : ℝ) / (M : ℝ) ^ 2 ≤ ternaryDirichletWeight 0 0 (M - 1) := by
    have h := inv_sq_le_ternaryDirichletWeight_zero_zero (M - 1)
    rwa [Nat.sub_add_cancel hM] at h
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma factorial_div_three_pow_le_prod_add_one_third (n : ℕ) :
    (n.factorial : ℝ) / (3 : ℝ) ^ n ≤ ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Finset.prod_range_succ]
    have hfac_div :
        (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) / ((3 : ℝ) ^ n * 3) =
          ((n.factorial : ℝ) / (3 : ℝ) ^ n) * (((n + 1 : ℕ) : ℝ) / 3) := by ring
    rw [hfac_div]
    have hterm : ((n + 1 : ℕ) : ℝ) / 3 ≤ (n : ℝ) + 1 / 3 := by push_cast; linarith
    exact mul_le_mul ih hterm (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma pow_le_factorial_mul_exp (s : ℕ) :
    (s : ℝ) ^ s ≤ (s.factorial : ℝ) * Real.exp (s : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 1)
  have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
  have hle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
  rw [div_le_iff₀ (by positivity), mul_comm] at hle
  exact hle

private lemma choose_le_exp_two_mul_mul_pow {M k s : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) (hsk : s ≤ k) :
    (Nat.choose (M - 1) s : ℝ) ≤ Real.exp (2 * (k : ℝ)) * ((M : ℝ) / ((k : ℝ) + 1)) ^ k := by
  have hch_mono : (Nat.choose (M - 1) s : ℝ) ≤ (Nat.choose M s : ℝ) := by
    exact_mod_cast Nat.choose_le_choose s (Nat.sub_le M 1)
  have hratio_ge_one : (1 : ℝ) ≤ (M : ℝ) / ((k : ℝ) + 1) := by
    rw [one_le_div (by positivity)]; exact_mod_cast hkM
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Nat.choose_zero_right, Nat.cast_one]
    have hexp : (1 : ℝ) ≤ Real.exp (2 * (k : ℝ)) := Real.one_le_exp (by positivity)
    have hpow : (1 : ℝ) ≤ ((M : ℝ) / ((k : ℝ) + 1)) ^ k := one_le_pow₀ hratio_ge_one
    nlinarith
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
    have hdesc : (Nat.choose M s : ℝ) * (s.factorial : ℝ) ≤ (M : ℝ) ^ s := by
      have hnat : Nat.choose M s * s.factorial ≤ M ^ s := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow M s
      exact_mod_cast hnat
    have hstep_exp :
        (((k : ℝ) + 1) / (s : ℝ)) ^ s ≤ Real.exp ((k : ℝ) + 1 - (s : ℝ)) := by
      have h1 := Real.add_one_le_exp (((k : ℝ) + 1 - (s : ℝ)) / (s : ℝ))
      have harg : ((k : ℝ) + 1 - (s : ℝ)) / (s : ℝ) + 1 = ((k : ℝ) + 1) / (s : ℝ) := by
        have hsne : (s : ℝ) ≠ 0 := by positivity
        field_simp [hsne]; ring
      rw [harg] at h1
      calc
        (((k : ℝ) + 1) / (s : ℝ)) ^ s
            ≤ (Real.exp (((k : ℝ) + 1 - (s : ℝ)) / (s : ℝ))) ^ s :=
          pow_le_pow_left₀ (by positivity) h1 s
        _ = Real.exp ((s : ℝ) * (((k : ℝ) + 1 - (s : ℝ)) / (s : ℝ))) := by
            rw [← Real.exp_natCast_mul]
        _ = Real.exp ((k : ℝ) + 1 - (s : ℝ)) := by
          have hsne : (s : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel₀ _ hsne]
    have hks : ((k : ℝ) + 1) ^ s ≤ (s.factorial : ℝ) * Real.exp ((k : ℝ) + 1) := by
      have hid : ((k : ℝ) + 1) ^ s = (s : ℝ) ^ s * (((k : ℝ) + 1) / (s : ℝ)) ^ s := by
        have hsne : (s : ℝ) ≠ 0 := by positivity
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero s hsne)]
      rw [hid]
      calc
        (s : ℝ) ^ s * (((k : ℝ) + 1) / (s : ℝ)) ^ s
            ≤ ((s.factorial : ℝ) * Real.exp (s : ℝ)) * Real.exp ((k : ℝ) + 1 - (s : ℝ)) :=
          mul_le_mul (pow_le_factorial_mul_exp s) hstep_exp (by positivity) (by positivity)
        _ = (s.factorial : ℝ) * (Real.exp (s : ℝ) * Real.exp ((k : ℝ) + 1 - (s : ℝ))) := by ring
        _ = (s.factorial : ℝ) * Real.exp ((k : ℝ) + 1) := by rw [← Real.exp_add]; ring_nf
    have hch_s :
        (Nat.choose M s : ℝ) ≤ Real.exp ((k : ℝ) + 1) * ((M : ℝ) / ((k : ℝ) + 1)) ^ s := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc
        (Nat.choose M s : ℝ) * ((k : ℝ) + 1) ^ s
            ≤ (Nat.choose M s : ℝ) * ((s.factorial : ℝ) * Real.exp ((k : ℝ) + 1)) := by gcongr
        _ = ((Nat.choose M s : ℝ) * (s.factorial : ℝ)) * Real.exp ((k : ℝ) + 1) := by ring
        _ ≤ (M : ℝ) ^ s * Real.exp ((k : ℝ) + 1) := by gcongr
        _ = Real.exp ((k : ℝ) + 1) * (M : ℝ) ^ s := by ring
    have hexp_k : Real.exp ((k : ℝ) + 1) ≤ Real.exp (2 * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hpow_k : ((M : ℝ) / ((k : ℝ) + 1)) ^ s ≤ ((M : ℝ) / ((k : ℝ) + 1)) ^ k :=
      pow_le_pow_right₀ hratio_ge_one hsk
    calc
      (Nat.choose (M - 1) s : ℝ) ≤ (Nat.choose M s : ℝ) := hch_mono
      _ ≤ Real.exp ((k : ℝ) + 1) * ((M : ℝ) / ((k : ℝ) + 1)) ^ s := hch_s
      _ ≤ Real.exp (2 * (k : ℝ)) * ((M : ℝ) / ((k : ℝ) + 1)) ^ k :=
        mul_le_mul hexp_k hpow_k (by positivity) (by positivity)

private lemma weight_zero_zero_le_six_pow_mul_choose_mul_weight
    {M r g u : ℕ} (hrgu : r + g + u = M - 1) :
    ternaryDirichletWeight 0 0 u ≤
      (6 : ℝ) ^ (r + g) * (Nat.choose (M - 1) (r + g) : ℝ) * ternaryDirichletWeight r g u := by
  let s := r + g
  have hprod_rg :
      ((r.factorial * g.factorial : ℕ) : ℝ) / (3 : ℝ) ^ s ≤
        (∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
          (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3)) := by
    rw [Nat.cast_mul, pow_add, ← div_mul_div_comm]
    exact mul_le_mul (factorial_div_three_pow_le_prod_add_one_third r)
      (factorial_div_three_pow_le_prod_add_one_third g) (by positivity) (by positivity)
  have hchoose_s : (s.factorial : ℝ) ≤ (2 : ℝ) ^ s * ((r.factorial * g.factorial : ℕ) : ℝ) := by
    have h1 : Nat.choose s r * (r.factorial * g.factorial) = s.factorial := by
      dsimp only [s]
      rw [Nat.choose_symm_add]
      simpa [mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial r g
    have h2 : s.factorial ≤ 2 ^ s * (r.factorial * g.factorial) := by
      rw [← h1]; exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow s r)
    exact_mod_cast h2
  have hfac_tot :
      (((r + g + u).factorial : ℕ) : ℝ) =
        (u.factorial : ℝ) * (s.factorial : ℝ) * (Nat.choose (M - 1) s : ℝ) := by
    have h1 : Nat.choose (u + s) s * u.factorial * s.factorial = (u + s).factorial :=
      Nat.add_choose_mul_factorial_mul_factorial u s
    have h2 : u + s = M - 1 := by omega
    have h3 : r + g + u = u + s := by omega
    rw [h3, ← h1, h2]; push_cast; ring
  have h1 :
      (s.factorial : ℝ) ≤
        (6 : ℝ) ^ s *
          ((∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
            (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3))) := by
    have hsix : (6 : ℝ) ^ s = (2 : ℝ) ^ s * (3 : ℝ) ^ s := by
      rw [← mul_pow]; norm_num
    rw [hsix, mul_assoc]
    calc
      (s.factorial : ℝ) ≤ (2 : ℝ) ^ s * ((r.factorial * g.factorial : ℕ) : ℝ) := hchoose_s
      _ = (2 : ℝ) ^ s * ((3 : ℝ) ^ s * (((r.factorial * g.factorial : ℕ) : ℝ) / (3 : ℝ) ^ s)) := by
        have h3ne : (3 : ℝ) ^ s ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ h3ne]
      _ ≤ (2 : ℝ) ^ s * ((3 : ℝ) ^ s *
            ((∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
              (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3)))) := by gcongr
  rw [ternaryDirichletWeight_zero_zero, ternaryDirichletWeight_eq_prod, hfac_tot]
  have hu_nonneg : 0 ≤ ∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hufac : (0 : ℝ) < (u.factorial : ℝ) := by positivity
  have hsfac : (0 : ℝ) < (s.factorial : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose (M - 1) s : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ M - 1)
  have hmul := mul_le_mul_of_nonneg_right h1 hu_nonneg
  rw [div_le_iff₀ hufac]
  have hrhs :
      (6 : ℝ) ^ s * (Nat.choose (M - 1) s : ℝ) *
          (((∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
              (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3)) *
              (∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3))) /
            ((u.factorial : ℝ) * (s.factorial : ℝ) * (Nat.choose (M - 1) s : ℝ))) *
          (u.factorial : ℝ) =
        ((6 : ℝ) ^ s *
          ((∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
            (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3))) *
          (∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3))) / (s.factorial : ℝ) := by
    field_simp [hufac.ne', hsfac.ne', hch_pos.ne']
    simp only [mul_comm _ (3 : ℝ)]
  change (∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3)) ≤
    (6 : ℝ) ^ s * (Nat.choose (M - 1) s : ℝ) *
      (((∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 3)) *
          (∏ i ∈ Finset.range g, ((i : ℝ) + 1 / 3)) *
          (∏ i ∈ Finset.range u, ((i : ℝ) + 1 / 3))) /
        ((u.factorial : ℝ) * (s.factorial : ℝ) * (Nat.choose (M - 1) s : ℝ))) *
      (u.factorial : ℝ)
  rw [hrhs, le_div_iff₀ hsfac, mul_comm]
  exact hmul

/-- Non-asymptotic ternary Krichevsky–Trofimov code-length upper bound: for any sequence of
length `M - 1 = r + g + u` with at most `k < M` non-maintain actions (`r + g ≤ k`),
`-log w(r, g, u) ≤ 2 (k + 1) log (M / (k + 1)) + 10 k`. -/
theorem ternaryDirichletNegLogWeight_le {M k r g u : ℕ}
    (hM : 0 < M) (hk : k < M) (hrg : r + g ≤ k) (hrgu : r + g + u = M - 1) :
    -Real.log (ternaryDirichletWeight r g u) ≤
      2 * ((k : ℝ) + 1) * Real.log ((M : ℝ) / ((k : ℝ) + 1)) +
        ternaryDirichletCodeConst * (k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hr0 : r = 0 := by omega
    have hg0 : g = 0 := by omega
    have hu : u = M - 1 := by omega
    subst hr0 hg0 hu
    simpa [ternaryDirichletCodeConst_def] using ternaryDirichletNegLogWeight_le_two_mul_log hM
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have huM : u + 1 ≤ M := by omega
    have hw_pos := ternaryDirichletWeight_pos r g u
    have hratio_ge_one : (1 : ℝ) ≤ (M : ℝ) / ((k : ℝ) + 1) := by
      rw [one_le_div (by positivity)]; exact_mod_cast hk
    have hM_sq : (M : ℝ) ^ 2 ≤ Real.exp (2 * (k : ℝ)) * ((M : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
      have hk_exp : (k : ℝ) + 1 ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      have hk_sq : ((k : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (k : ℝ)) := by
        calc
          ((k : ℝ) + 1) ^ 2 ≤ (Real.exp (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hk_exp 2
          _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
      have hM_id : (M : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 * ((M : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
        have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hkne)]
      rw [hM_id]; gcongr
    have hsix : (6 : ℝ) ^ (r + g) ≤ Real.exp (4 * (k : ℝ)) := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h6 : (6 : ℝ) ≤ Real.exp 4 := by
        calc
          (6 : ℝ) ≤ (3 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
          _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      calc
        (6 : ℝ) ^ (r + g) ≤ (6 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hrg
        _ ≤ (Real.exp 4) ^ k := pow_le_pow_left₀ (by positivity) h6 k
        _ = Real.exp (4 * (k : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hch := choose_le_exp_two_mul_mul_pow hk1 hk hrg
    have hw00 : (1 : ℝ) ≤ (M : ℝ) ^ 2 * ternaryDirichletWeight 0 0 u := by
      have h1 := inv_sq_le_ternaryDirichletWeight_zero_zero u
      rw [div_le_iff₀ (by positivity), mul_comm] at h1
      have huM_sq : (((u + 1 : ℕ) : ℝ) ^ 2) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left huM 2
      exact h1.trans (mul_le_mul_of_nonneg_right huM_sq (ternaryDirichletWeight_pos 0 0 u).le)
    have hw_rel := weight_zero_zero_le_six_pow_mul_choose_mul_weight hrgu
    have hexp8 :
        Real.exp (2 * (k : ℝ)) * (Real.exp (4 * (k : ℝ)) * Real.exp (2 * (k : ℝ))) =
          Real.exp (8 * (k : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hexp10 : Real.exp (8 * (k : ℝ)) ≤ Real.exp (ternaryDirichletCodeConst * (k : ℝ)) := by
      rw [ternaryDirichletCodeConst_def]
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hpow_tot :
        ((M : ℝ) / ((k : ℝ) + 1)) ^ 2 * ((M : ℝ) / ((k : ℝ) + 1)) ^ k ≤
          ((M : ℝ) / ((k : ℝ) + 1)) ^ (2 * (k + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hratio_ge_one (by omega)
    have hprod_bound :
        (1 : ℝ) ≤
          Real.exp (ternaryDirichletCodeConst * (k : ℝ)) *
            ((M : ℝ) / ((k : ℝ) + 1)) ^ (2 * (k + 1)) *
            ternaryDirichletWeight r g u := by
      calc
        (1 : ℝ) ≤ (M : ℝ) ^ 2 * ternaryDirichletWeight 0 0 u := hw00
        _ ≤ (M : ℝ) ^ 2 *
              ((6 : ℝ) ^ (r + g) * (Nat.choose (M - 1) (r + g) : ℝ) *
                ternaryDirichletWeight r g u) := by gcongr
        _ ≤ (Real.exp (2 * (k : ℝ)) * ((M : ℝ) / ((k : ℝ) + 1)) ^ 2) *
              (Real.exp (4 * (k : ℝ)) *
                (Real.exp (2 * (k : ℝ)) * ((M : ℝ) / ((k : ℝ) + 1)) ^ k) *
                ternaryDirichletWeight r g u) := by gcongr
        _ = (Real.exp (2 * (k : ℝ)) * (Real.exp (4 * (k : ℝ)) * Real.exp (2 * (k : ℝ)))) *
              (((M : ℝ) / ((k : ℝ) + 1)) ^ 2 * ((M : ℝ) / ((k : ℝ) + 1)) ^ k) *
              ternaryDirichletWeight r g u := by ring
        _ ≤ Real.exp (ternaryDirichletCodeConst * (k : ℝ)) *
              ((M : ℝ) / ((k : ℝ) + 1)) ^ (2 * (k + 1)) *
              ternaryDirichletWeight r g u := by rw [hexp8]; gcongr
    have hlog := Real.log_nonneg hprod_bound
    have hratio_pos : (0 : ℝ) < (M : ℝ) / ((k : ℝ) + 1) := by positivity
    rw [Real.log_mul (by positivity) hw_pos.ne',
      Real.log_mul (by positivity) (pow_ne_zero _ hratio_pos.ne'),
      Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith

end ProbabilityTheory
