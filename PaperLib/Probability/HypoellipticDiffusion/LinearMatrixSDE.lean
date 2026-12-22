module

public import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# General Left-Multiplied Linear Matrix SDE Solver via Neumann–Picard Series

This module constructs the unique continuous, strongly predictable, locally $L^2$-bounded solution
`linearMatrixSDE D N` of the left-multiplied linear matrix SDE
$$dY_t = D Y_t\,dt + \sum_{k \in \kappa} N_k Y_t\,dW^{(k)}_t, \qquad Y_0 = I$$
on `MultiWienerSpace κ` via the Neumann–Picard series, together with its $L^2$ moment bounds and
increment $L^2$ modulus.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section NeumannPicardSolver

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- One Neumann–Picard step mapping a matrix process `Z` to
$t \mapsto \int_0^t D Z_s\,ds + \sum_k \int_0^t N_k Z_s\,dW^{(k)}_s$. -/
def matrixSDEStep (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (Z : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (i j : ι) : ℝ :=
  (∫ s in Set.Ioc 0 t, (D * Z s ω) i j ∂nnvolume) +
    multiItoIntegral (fun k s ω ↦ (N k * Z s ω) i j) t ω

/-- $n$-th Neumann–Picard term for
$dY_t = D Y_t\,dt + \sum_k N_k Y_t\,dW^{(k)}_t$, $Y_0 = I$. -/
def neumannTerm (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) :
    ℕ → ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ
  | 0, _, _ => (1 : Matrix ι ι ℝ)
  | n + 1, t, ω => matrixSDEStep D N (neumannTerm D N n) t ω

/-- $m$-th partial sum of the Neumann–Picard series. -/
def neumannPartialSum (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (m : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  ∑ n ∈ Finset.range m, neumannTerm D N n t ω

/-- Canonical strongly predictable solution of the left-multiplied linear matrix SDE
$dY_t = D Y_t\,dt + \sum_k N_k Y_t\,dW^{(k)}_t$, $Y_0 = I$. -/
def linearMatrixSDE (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ limUnder atTop fun m ↦ neumannPartialSum D N m t ω i j

/-- Coupling constant $K(D, N, T) = 2 T \|D\|_F^2 + 2 |\kappa| \sum_k \|N_k\|_F^2$ governing the
Neumann–Picard contraction factor on `[0, T]`. -/
def neumannCoupling (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) : ℝ :=
  2 * (T : ℝ) * frobNormSq D + 2 * (Fintype.card κ : ℝ) * ∑ k : κ, frobNormSq (N k)

@[simp]
lemma neumannTerm_zero (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace κ) : neumannTerm D N 0 t ω = 1 := rfl

@[simp]
lemma neumannPartialSum_zero (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace κ) : neumannPartialSum D N 0 t ω = 0 := by
  simp [neumannPartialSum]

omit [DecidableEq ι] in
private lemma neumannCoupling_nonneg (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) : 0 ≤ neumannCoupling D N T := by
  unfold neumannCoupling
  have hD := frobNormSq_nonneg D
  have hN : 0 ≤ ∑ k : κ, frobNormSq (N k) :=
    Finset.sum_nonneg fun k _ ↦ frobNormSq_nonneg (N k)
  positivity

omit [DecidableEq ι] in
private lemma integral_sq_entry_le_frobNormSq {Z : MultiWienerSpace κ → Matrix ι ι ℝ}
    (hZ : ∀ i j, MemLp (fun ω ↦ Z ω i j) 2 (multiWienerMeasure κ)) (i j : ι) :
    ∫ ω, (Z ω i j) ^ 2 ∂(multiWienerMeasure κ) ≤
      ∫ ω, frobNormSq (Z ω) ∂(multiWienerMeasure κ) :=
  integral_mono_ae (hZ i j).integrable_sq
    (by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hZ a b).integrable_sq)
    (.of_forall fun ω ↦ sq_entry_le_frobNormSq (Z ω) i j)

omit [DecidableEq ι] in
private lemma integral_frobNormSq_eq_sum {Z : MultiWienerSpace κ → Matrix ι ι ℝ}
    (hZ : ∀ i j, MemLp (fun ω ↦ Z ω i j) 2 (multiWienerMeasure κ)) :
    ∫ ω, frobNormSq (Z ω) ∂(multiWienerMeasure κ) =
      ∑ i : ι, ∑ j : ι, ∫ ω, (Z ω i j) ^ 2 ∂(multiWienerMeasure κ) := by
  simp_rw [frobNormSq_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hZ i j).integrable_sq]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun j _ ↦ (hZ i j).integrable_sq

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih, pow_succ]

private lemma tendsto_finset_sum_zero {α : Type*} {s : Finset α} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ a ∈ s, f a m) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    simpa only [add_zero] using (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Core regularity and factorial $L^2$ estimate for every Neumann–Picard term
`neumannTerm D N n`. -/
private lemma neumannTerm_props (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (n : ℕ) :
    (∀ i j, IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ neumannTerm D N n t ω i j)) ∧
    (∀ i j, ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t ↦ neumannTerm D N n t ω i j)) ∧
    (∀ T : ℝ≥0, ∀ t ≤ T,
      (∀ i j, MemLp (fun ω ↦ neumannTerm D N n t ω i j) 2 (multiWienerMeasure κ)) ∧
      ∫ ω, frobNormSq (neumannTerm D N n t ω) ∂(multiWienerMeasure κ) ≤
        (Fintype.card ι : ℝ) *
          (neumannCoupling D N T * (t : ℝ)) ^ n / (n.factorial : ℝ)) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  induction n with
  | zero =>
    refine ⟨fun i j ↦ StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
      fun _ _ ↦ .of_forall fun _ ↦ continuous_const, fun T t _ ↦ ?_⟩
    refine ⟨fun i j ↦ memLp_const _, ?_⟩
    simp only [neumannTerm, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      frobNormSq_one, integral_const, probReal_univ, one_smul, le_rfl]
  | succ m ih =>
    obtain ⟨hpred_m, _, hL2_m⟩ := ih
    have hL2_unif : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ i j,
        MemLp (fun ω ↦ neumannTerm D N m t ω i j) 2 P ∧
          ∫ ω, (neumannTerm D N m t ω i j) ^ 2 ∂P ≤ C := fun T ↦ by
      refine ⟨(Fintype.card ι : ℝ) *
          (neumannCoupling D N T * (T : ℝ)) ^ m / (m.factorial : ℝ),
        fun t ht i j ↦ ?_⟩
      obtain ⟨hmem, hfrob⟩ := hL2_m T t ht
      refine ⟨hmem i j, ?_⟩
      have hmono : (neumannCoupling D N T * (t : ℝ)) ^ m ≤
          (neumannCoupling D N T * (T : ℝ)) ^ m :=
        pow_le_pow_left₀ (mul_nonneg (neumannCoupling_nonneg D N T) t.coe_nonneg)
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
            (neumannCoupling_nonneg D N T)) m
      exact (integral_sq_entry_le_frobNormSq hmem i j).trans (hfrob.trans (by gcongr))
    have hbi_D (i j : ι) : BrownianIntegrable ℱ P
        (fun s ω ↦ (D * neumannTerm D N m s ω) i j) :=
      brownianIntegrable_mul_matrix hpred_m hL2_unif D i j
    have hbi_N (k : κ) (i j : ι) : BrownianIntegrable ℱ P
        (fun s ω ↦ (N k * neumannTerm D N m s ω) i j) :=
      brownianIntegrable_mul_matrix hpred_m hL2_unif (N k) i j
    refine ⟨fun i j ↦ (isStronglyPredictable_integral_Ioc
        (hbi_D i j).isStronglyPredictable).add
        (isStronglyPredictable_multiItoIntegral fun k ↦ hbi_N k i j),
      fun i j ↦ by
        filter_upwards [ae_integrableOn_and_continuous_integral_Ioc (hbi_D i j),
          ae_continuous_multiItoIntegral fun k ↦ hbi_N k i j] with ω h1 h2
        exact h1.2.add h2,
      fun T t ht ↦ ?_⟩
    have hmem_step (i j : ι) : MemLp (fun ω ↦ neumannTerm D N (m + 1) t ω i j) 2 P :=
      (memLp_and_integral_sq_integral_Ioc_le (hbi_D i j) t).1.add
        (memLp_and_integral_sq_multiItoIntegral_le (fun k ↦ hbi_N k i j) t).1
    refine ⟨hmem_step, ?_⟩
    have hint_frob_m : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        frobNormSq (neumannTerm D N m p.1 p.2)) ((timeMeasure t).prod P) := by
      have hbi_entry (i j : ι) : BrownianIntegrable ℱ P
          (fun s ω ↦ neumannTerm D N m s ω i j) :=
        brownianIntegrable_of_uniform_L2_bound (hpred_m i j) fun T' ↦ by
          obtain ⟨C, hC⟩ := hL2_unif T'; exact ⟨C, fun s hs ↦ hC s hs i j⟩
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hbi_entry i j).memLp_timeMeasure t).integrable_sq
    have hmul_int (A : Matrix ι ι ℝ) :
        ∑ i : ι, ∑ j : ι, ∫ p, ((A * neumannTerm D N m p.1 p.2) i j) ^ 2
            ∂((timeMeasure t).prod P) ≤
          frobNormSq A * ∫ p, frobNormSq (neumannTerm D N m p.1 p.2)
            ∂((timeMeasure t).prod P) := by
      have hbi_A (i j : ι) := brownianIntegrable_mul_matrix hpred_m hL2_unif A i j
      have hint_A (i j : ι) : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          ((A * neumannTerm D N m p.1 p.2) i j) ^ 2) ((timeMeasure t).prod P) :=
        ((hbi_A i j).memLp_timeMeasure t).integrable_sq
      have hsum_eq :
          ∑ i : ι, ∑ j : ι, ∫ p, ((A * neumannTerm D N m p.1 p.2) i j) ^ 2
              ∂((timeMeasure t).prod P) =
            ∫ p, frobNormSq (A * neumannTerm D N m p.1 p.2) ∂((timeMeasure t).prod P) := by
        simp_rw [frobNormSq_apply]
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_A i j]
        refine Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦ hint_A i j).symm
      rw [hsum_eq, ← integral_const_mul]
      refine integral_mono_ae (by
          simp_rw [frobNormSq_apply]
          exact integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_A i j)
        (hint_frob_m.const_mul (frobNormSq A))
        (.of_forall fun p ↦ frobNormSq_mul_le A (neumannTerm D N m p.1 p.2))
    have hentry_le (i j : ι) :
        ∫ ω, (neumannTerm D N (m + 1) t ω i j) ^ 2 ∂P ≤
          2 * (t : ℝ) * ∫ p, ((D * neumannTerm D N m p.1 p.2) i j) ^ 2
              ∂((timeMeasure t).prod P) +
          2 * (Fintype.card κ : ℝ) * ∑ k : κ,
            ∫ p, ((N k * neumannTerm D N m p.1 p.2) i j) ^ 2 ∂((timeMeasure t).prod P) := by
      have h1 := memLp_and_integral_sq_integral_Ioc_le (hbi_D i j) t
      have h2 := memLp_and_integral_sq_multiItoIntegral_le (fun k ↦ hbi_N k i j) t
      let f1 (ω : MultiWienerSpace κ) :=
        ∫ s in Set.Ioc 0 t, (D * neumannTerm D N m s ω) i j ∂nnvolume
      let f2 := multiItoIntegral (fun k s ω ↦ (N k * neumannTerm D N m s ω) i j) t
      calc ∫ ω, (neumannTerm D N (m + 1) t ω i j) ^ 2 ∂P
          ≤ ∫ ω, (2 * (f1 ω) ^ 2 + 2 * (f2 ω) ^ 2) ∂P :=
            integral_mono_ae (hmem_step i j).integrable_sq
              ((h1.1.integrable_sq.const_mul 2).add (h2.1.integrable_sq.const_mul 2))
              (.of_forall fun ω ↦ by
                change (f1 ω + f2 ω) ^ 2 ≤ _
                nlinarith [sq_nonneg (f1 ω - f2 ω)])
        _ = 2 * ∫ ω, (f1 ω) ^ 2 ∂P + 2 * ∫ ω, (f2 ω) ^ 2 ∂P := by
            rw [integral_add (h1.1.integrable_sq.const_mul 2)
              (h2.1.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ 2 * ((t : ℝ) * ∫ p, ((D * neumannTerm D N m p.1 p.2) i j) ^ 2
                ∂((timeMeasure t).prod P)) +
            2 * ((Fintype.card κ : ℝ) * ∑ k : κ,
                ∫ p, ((N k * neumannTerm D N m p.1 p.2) i j) ^ 2
                  ∂((timeMeasure t).prod P)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2 zero_le_two)
              (mul_le_mul_of_nonneg_left h2.2 zero_le_two)
        _ = _ := by ring
    have hstep_frob :
        ∫ ω, frobNormSq (neumannTerm D N (m + 1) t ω) ∂P ≤
          neumannCoupling D N T *
            ∫ p, frobNormSq (neumannTerm D N m p.1 p.2) ∂((timeMeasure t).prod P) := by
      rw [integral_frobNormSq_eq_sum hmem_step]
      calc ∑ i : ι, ∑ j : ι, ∫ ω, (neumannTerm D N (m + 1) t ω i j) ^ 2 ∂P
          ≤ ∑ i : ι, ∑ j : ι,
              (2 * (t : ℝ) * ∫ p, ((D * neumannTerm D N m p.1 p.2) i j) ^ 2
                  ∂((timeMeasure t).prod P) +
               2 * (Fintype.card κ : ℝ) * ∑ k : κ,
                  ∫ p, ((N k * neumannTerm D N m p.1 p.2) i j) ^ 2
                    ∂((timeMeasure t).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_le i j
        _ = 2 * (t : ℝ) * (∑ i : ι, ∑ j : ι,
                ∫ p, ((D * neumannTerm D N m p.1 p.2) i j) ^ 2
                  ∂((timeMeasure t).prod P)) +
            2 * (Fintype.card κ : ℝ) * ∑ k : κ, (∑ i : ι, ∑ j : ι,
                ∫ p, ((N k * neumannTerm D N m p.1 p.2) i j) ^ 2
                  ∂((timeMeasure t).prod P)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            conv_lhs => enter [2, i]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ ≤ 2 * (T : ℝ) * (frobNormSq D *
                ∫ p, frobNormSq (neumannTerm D N m p.1 p.2) ∂((timeMeasure t).prod P)) +
            2 * (Fintype.card κ : ℝ) * ∑ k : κ, (frobNormSq (N k) *
                ∫ p, frobNormSq (neumannTerm D N m p.1 p.2) ∂((timeMeasure t).prod P)) := by
            refine add_le_add ?_ ?_
            · have hnn : 0 ≤ ∑ i : ι, ∑ j : ι,
                  ∫ p, ((D * neumannTerm D N m p.1 p.2) i j) ^ 2
                    ∂((timeMeasure t).prod P) :=
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  integral_nonneg fun _ ↦ sq_nonneg _
              exact (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) zero_le_two) hnn).trans
                (mul_le_mul_of_nonneg_left (hmul_int D) (by positivity))
            · exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ ↦ hmul_int (N k)) (by positivity)
        _ = neumannCoupling D N T *
              ∫ p, frobNormSq (neumannTerm D N m p.1 p.2) ∂((timeMeasure t).prod P) := by
            rw [← Finset.sum_mul]; unfold neumannCoupling; ring
    have hprod_bound :
        ∫ p, frobNormSq (neumannTerm D N m p.1 p.2) ∂((timeMeasure t).prod P) ≤
          (Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ m *
            ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (m.factorial : ℝ) := by
      rw [integral_prod _ hint_frob_m]
      have hdom : Integrable (fun s : ℝ≥0 ↦
          (Fintype.card ι : ℝ) * (neumannCoupling D N T * (s : ℝ)) ^ m /
            (m.factorial : ℝ)) (timeMeasure t) := by
        have hcont : Continuous (fun s : ℝ≥0 ↦
            (Fintype.card ι : ℝ) * (neumannCoupling D N T * (s : ℝ)) ^ m /
              (m.factorial : ℝ)) := by fun_prop
        rw [timeMeasure_eq_nnvolume_restrict]
        exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      calc ∫ s, (∫ ω, frobNormSq (neumannTerm D N m s ω) ∂P) ∂(timeMeasure t)
          ≤ ∫ s, ((Fintype.card ι : ℝ) * (neumannCoupling D N T * (s : ℝ)) ^ m /
              (m.factorial : ℝ)) ∂(timeMeasure t) := by
            refine integral_mono_ae hint_frob_m.integral_prod_left hdom ?_
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (hL2_m T s (hs.2.trans ht)).2
        _ = ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ m / (m.factorial : ℝ)) *
              ∫ s in Set.Ioc 0 t, (s : ℝ) ^ m ∂nnvolume := by
            rw [← integral_const_mul]
            simp only [timeMeasure_eq_nnvolume_restrict]
            refine integral_congr_ae (.of_forall fun s ↦ ?_)
            dsimp only; rw [mul_pow]; ring
        _ = (Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ m *
              ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (m.factorial : ℝ) := by
            rw [setIntegral_Ioc_coe_pow_nnvolume t m]; ring
    calc ∫ ω, frobNormSq (neumannTerm D N (m + 1) t ω) ∂P
        ≤ neumannCoupling D N T *
            ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ m *
              ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) / (m.factorial : ℝ)) :=
          hstep_frob.trans
            (mul_le_mul_of_nonneg_left hprod_bound (neumannCoupling_nonneg D N T))
      _ = (Fintype.card ι : ℝ) * (neumannCoupling D N T * (t : ℝ)) ^ (m + 1) /
            (((m + 1).factorial : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp; ring

/-- Strong predictability of every Neumann–Picard term. -/
lemma isStronglyPredictable_neumannTerm (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (n : ℕ) (i j : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ neumannTerm D N n t ω i j) :=
  (neumannTerm_props D N n).1 i j

/-- Almost-sure path continuity of every Neumann–Picard term. -/
lemma ae_continuous_neumannTerm (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (n : ℕ) (i j : ι) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ neumannTerm D N n t ω i j) :=
  (neumannTerm_props D N n).2.1 i j

/-- Factorial $L^2$ Frobenius bound for every Neumann–Picard term on `[0, T]`. -/
lemma neumannTerm_frobNormSq_le (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (n : ℕ) {T t : ℝ≥0} (ht : t ≤ T) :
    (∀ i j, MemLp (fun ω ↦ neumannTerm D N n t ω i j) 2 (multiWienerMeasure κ)) ∧
    ∫ ω, frobNormSq (neumannTerm D N n t ω) ∂(multiWienerMeasure κ) ≤
      (Fintype.card ι : ℝ) *
        (neumannCoupling D N T * (t : ℝ)) ^ n / (n.factorial : ℝ) :=
  (neumannTerm_props D N n).2.2 T t ht

private lemma isStronglyPredictable_neumannPartialSum (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (m : ℕ) (i j : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ neumannPartialSum D N m t ω i j) := by
  have hrew : Function.uncurry (fun t ω ↦ neumannPartialSum D N m t ω i j) =
      ∑ n ∈ Finset.range m, Function.uncurry (fun t ω ↦ neumannTerm D N n t ω i j) := by
    ext ⟨t, ω⟩; simp [neumannPartialSum, Matrix.sum_apply]
  change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
  rw [hrew]
  exact Finset.stronglyMeasurable_sum (Finset.range m) fun n _ ↦
    isStronglyPredictable_neumannTerm D N n i j

private lemma memLp_neumannPartialSum (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (m : ℕ) (t : ℝ≥0) (i j : ι) :
    MemLp (fun ω ↦ neumannPartialSum D N m t ω i j) 2 (multiWienerMeasure κ) := by
  have hrew : (fun ω ↦ neumannPartialSum D N m t ω i j) =
      fun ω ↦ ∑ n ∈ Finset.range m, neumannTerm D N n t ω i j := by
    ext ω; simp [neumannPartialSum, Matrix.sum_apply]
  rw [hrew]
  exact memLp_finsetSum _ fun n _ ↦ (neumannTerm_frobNormSq_le D N n le_rfl).1 i j

private lemma brownianIntegrable_mul_neumannTerm (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (n : ℕ) (A : Matrix ι ι ℝ) (i j : ι) :
    BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun t ω ↦ (A * neumannTerm D N n t ω) i j) := by
  refine brownianIntegrable_mul_matrix
    (isStronglyPredictable_neumannTerm D N n) (fun T ↦ ?_) A i j
  refine ⟨(Fintype.card ι : ℝ) *
      (neumannCoupling D N T * (T : ℝ)) ^ n / (n.factorial : ℝ),
    fun t ht i' j' ↦ ?_⟩
  obtain ⟨hmem, hfrob⟩ := neumannTerm_frobNormSq_le D N n ht
  refine ⟨hmem i' j', ?_⟩
  have hmono : (neumannCoupling D N T * (t : ℝ)) ^ n ≤
      (neumannCoupling D N T * (T : ℝ)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg (neumannCoupling_nonneg D N T) t.coe_nonneg)
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
        (neumannCoupling_nonneg D N T)) n
  exact (integral_sq_entry_le_frobNormSq hmem i' j').trans (hfrob.trans (by gcongr))

/-- Pathwise dominating random variable on `[0, T]` for `|neumannTerm D N (n + 1) t ω i j|`,
combining the total-variation drift bound and the Doob running maxima of the coordinate Itô
integrals. -/
private def neumannSupBound (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n : ℕ) (i j : ι) (ω : MultiWienerSpace κ) : ℝ :=
  (∫ s in Set.Ioc 0 T, |(D * neumannTerm D N n s ω) i j| ∂nnvolume) +
    ∑ k : κ, sSup ((fun u ↦
      |(isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun s ω' ↦ (N k * neumannTerm D N n s ω') i j) u ω|) '' Set.Icc 0 T)

private lemma neumannSupBound_nonneg (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n : ℕ) (i j : ι) (ω : MultiWienerSpace κ) :
    0 ≤ neumannSupBound D N T n i j ω := by
  refine add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ Real.sSup_nonneg ?_)
  rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _

/-- Almost surely, `neumannSupBound` dominates `|neumannTerm (n + 1) t ω i j|` uniformly over
`t ∈ Set.Icc 0 T`. -/
private lemma ae_abs_neumannTerm_le_neumannSupBound (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) (n : ℕ) (i j : ι) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t ∈ Set.Icc 0 T,
      |neumannTerm D N (n + 1) t ω i j| ≤ neumannSupBound D N T n i j ω := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hbi_D := brownianIntegrable_mul_neumannTerm D N n D i j
  have hbi_N (k : κ) := brownianIntegrable_mul_neumannTerm D N n (N k) i j
  have hcont_N (k : κ) := (hW k).ae_continuous_itoIntegral (hc k) (hbi_N k)
  filter_upwards [ae_integrableOn_and_continuous_integral_Ioc hbi_D,
    ae_all_iff.mpr hcont_N] with ω hint hcont
  intro t ht
  change |(∫ s in Set.Ioc 0 t, (D * neumannTerm D N n s ω) i j ∂nnvolume) +
      multiItoIntegral (fun k s ω ↦ (N k * neumannTerm D N n s ω) i j) t ω| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc |∫ s in Set.Ioc 0 t, (D * neumannTerm D N n s ω) i j ∂nnvolume|
        ≤ ∫ s in Set.Ioc 0 t, |(D * neumannTerm D N n s ω) i j| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s ↦ (D * neumannTerm D N n s ω) i j)
      _ ≤ ∫ s in Set.Ioc 0 T, |(D * neumannTerm D N n s ω) i j| ∂nnvolume :=
          setIntegral_mono_set (hint.1 T).abs (.of_forall fun _ ↦ abs_nonneg _)
            (.of_forall (Set.Ioc_subset_Ioc_right ht.2))
  · rw [multiItoIntegral_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hbdd : BddAbove ((fun u ↦
        |(hW k).itoIntegral (fun s ω' ↦ (N k * neumannTerm D N n s ω') i j) u ω|) ''
        Set.Icc 0 T) :=
      (isCompact_Icc.image (hcont k).abs).bddAbove
    exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Uniform $L^1$ summability of `neumannSupBound` over `n : ℕ` on every compact horizon
`[0, T]`. -/
private lemma summable_lintegral_neumannSupBound (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) (i j : ι) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Summable (fun n : ℕ ↦ neumannSupBound D N T n i j ω) := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  let Csup : ℝ := 2 * (T : ℝ) * frobNormSq D +
    8 * (Fintype.card κ : ℝ) * ∑ k : κ, frobNormSq (N k)
  have hCsup_nn : 0 ≤ Csup := by
    have hD := frobNormSq_nonneg D
    have hN : 0 ≤ ∑ k : κ, frobNormSq (N k) :=
      Finset.sum_nonneg fun k _ ↦ frobNormSq_nonneg (N k)
    positivity
  have hL2_bound (n : ℕ) :
      MemLp (neumannSupBound D N T n i j) 2 P ∧
      ∫ ω, (neumannSupBound D N T n i j ω) ^ 2 ∂P ≤
        Csup * ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
          (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    have hbi_D := brownianIntegrable_mul_neumannTerm D N n D i j
    have hbi_N (k : κ) := brownianIntegrable_mul_neumannTerm D N n (N k) i j
    obtain ⟨hD_lp, hD_le⟩ := memLp_and_integral_sq_setIntegral_abs_le hbi_D T
    have hN_lp (k : κ) := (hW k).memLp_sSup_abs_itoIntegral (hc k) (hbi_N k) T
    have hN_le (k : κ) := (hW k).integral_sq_sSup_abs_itoIntegral_le (hc k) (hbi_N k) T
    have hsum_lp : MemLp (neumannSupBound D N T n i j) 2 P :=
      hD_lp.add (memLp_finsetSum Finset.univ fun k _ ↦ hN_lp k)
    refine ⟨hsum_lp, ?_⟩
    have hprod_le (A : Matrix ι ι ℝ) :
        ∫ p, ((A * neumannTerm D N n p.1 p.2) i j) ^ 2 ∂((timeMeasure T).prod P) ≤
          frobNormSq A * ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
            (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      have hbi_A := brownianIntegrable_mul_neumannTerm D N n A i j
      have hbi_entry (a b : ι) : BrownianIntegrable (multiWienerFiltration κ) P
          (fun s ω ↦ neumannTerm D N n s ω a b) := by
        simpa using brownianIntegrable_mul_neumannTerm D N n (1 : Matrix ι ι ℝ) a b
      have hint_frob : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          frobNormSq (neumannTerm D N n p.1 p.2)) ((timeMeasure T).prod P) := by
        simp_rw [frobNormSq_apply]
        exact integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦
            ((hbi_entry a b).memLp_timeMeasure T).integrable_sq
      have hpw (p : ℝ≥0 × MultiWienerSpace κ) :
          ((A * neumannTerm D N n p.1 p.2) i j) ^ 2 ≤
            frobNormSq A * frobNormSq (neumannTerm D N n p.1 p.2) :=
        (sq_entry_le_frobNormSq _ i j).trans (frobNormSq_mul_le A _)
      have hdom : Integrable (fun s : ℝ≥0 ↦
          (Fintype.card ι : ℝ) * (neumannCoupling D N T * (s : ℝ)) ^ n /
            (n.factorial : ℝ)) (timeMeasure T) := by
        have hcont : Continuous (fun s : ℝ≥0 ↦
            (Fintype.card ι : ℝ) * (neumannCoupling D N T * (s : ℝ)) ^ n /
              (n.factorial : ℝ)) := by fun_prop
        rw [timeMeasure_eq_nnvolume_restrict]
        exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      calc ∫ p, ((A * neumannTerm D N n p.1 p.2) i j) ^ 2 ∂((timeMeasure T).prod P)
          ≤ ∫ p, frobNormSq A * frobNormSq (neumannTerm D N n p.1 p.2)
              ∂((timeMeasure T).prod P) :=
            integral_mono_ae ((hbi_A.memLp_timeMeasure T).integrable_sq)
              (hint_frob.const_mul (frobNormSq A)) (.of_forall hpw)
        _ = frobNormSq A *
              ∫ s, (∫ ω, frobNormSq (neumannTerm D N n s ω) ∂P) ∂(timeMeasure T) := by
            rw [integral_const_mul, integral_prod _ hint_frob]
        _ ≤ frobNormSq A * ∫ s, ((Fintype.card ι : ℝ) *
              (neumannCoupling D N T * (s : ℝ)) ^ n / (n.factorial : ℝ))
              ∂(timeMeasure T) := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono_ae hint_frob.integral_prod_left hdom ?_) (frobNormSq_nonneg A)
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (neumannTerm_frobNormSq_le D N n hs.2).2
        _ = frobNormSq A * ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
              (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            congr 1
            have hrew : ∫ s, ((Fintype.card ι : ℝ) *
                (neumannCoupling D N T * (s : ℝ)) ^ n / (n.factorial : ℝ))
                ∂(timeMeasure T) =
              ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n / (n.factorial : ℝ)) *
                ∫ s in Set.Ioc 0 T, (s : ℝ) ^ n ∂nnvolume := by
              rw [← integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
              refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only; rw [mul_pow]; ring
            rw [hrew, setIntegral_Ioc_coe_pow_nnvolume T n, Nat.factorial_succ,
              Nat.cast_mul]
            have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
            field_simp
    let gD (ω : MultiWienerSpace κ) : ℝ :=
      ∫ s in Set.Ioc 0 T, |(D * neumannTerm D N n s ω) i j| ∂nnvolume
    let gN (k : κ) (ω : MultiWienerSpace κ) : ℝ :=
      sSup ((fun u ↦ |(hW k).itoIntegral
        (fun s ω' ↦ (N k * neumannTerm D N n s ω') i j) u ω|) '' Set.Icc 0 T)
    have hpw (ω : MultiWienerSpace κ) :
        (neumannSupBound D N T n i j ω) ^ 2 ≤
          2 * (gD ω) ^ 2 + 2 * (Fintype.card κ : ℝ) * ∑ k : κ, (gN k ω) ^ 2 := by
      have h1 : (gD ω + ∑ k : κ, gN k ω) ^ 2 ≤
          2 * (gD ω) ^ 2 + 2 * (∑ k : κ, gN k ω) ^ 2 := by
        nlinarith [sq_nonneg (gD ω - ∑ k : κ, gN k ω)]
      have h2 := sq_finset_sum_le_card_mul_sum_sq Finset.univ (fun k : κ ↦ gN k ω)
      simp only [Finset.card_univ] at h2
      exact h1.trans (add_le_add_right
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 zero_le_two) _)
    calc ∫ ω, (neumannSupBound D N T n i j ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (gD ω) ^ 2 +
            2 * (Fintype.card κ : ℝ) * ∑ k : κ, (gN k ω) ^ 2) ∂P :=
          integral_mono_ae hsum_lp.integrable_sq
            ((hD_lp.integrable_sq.const_mul 2).add
              ((integrable_finsetSum Finset.univ fun k _ ↦
                (hN_lp k).integrable_sq).const_mul _))
            (.of_forall hpw)
      _ = 2 * ∫ ω, (gD ω) ^ 2 ∂P +
          2 * (Fintype.card κ : ℝ) * ∑ k : κ, ∫ ω, (gN k ω) ^ 2 ∂P := by
          rw [integral_add (hD_lp.integrable_sq.const_mul 2)
              ((integrable_finsetSum Finset.univ fun k _ ↦
                (hN_lp k).integrable_sq).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦ (hN_lp k).integrable_sq]
      _ ≤ 2 * ((T : ℝ) * ∫ p, ((D * neumannTerm D N n p.1 p.2) i j) ^ 2
              ∂((timeMeasure T).prod P)) +
          2 * (Fintype.card κ : ℝ) * ∑ k : κ, (4 *
              ∫ p, ((N k * neumannTerm D N n p.1 p.2) i j) ^ 2
                ∂((timeMeasure T).prod P)) :=
          add_le_add (mul_le_mul_of_nonneg_left hD_le zero_le_two)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hN_le k)
              (by positivity))
      _ ≤ 2 * ((T : ℝ) * (frobNormSq D * ((Fintype.card ι : ℝ) *
              (neumannCoupling D N T) ^ n * (T : ℝ) ^ (n + 1) /
                ((n + 1).factorial : ℝ)))) +
          2 * (Fintype.card κ : ℝ) * ∑ k : κ, (4 * (frobNormSq (N k) *
              ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
                (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hprod_le D) T.coe_nonneg) zero_le_two)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hprod_le (N k)) (by norm_num)) (by positivity))
      _ = Csup * ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
            (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          simp only [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Csup]; ring
  have hL1_le (n : ℕ) :
      ∫ ω, neumannSupBound D N T n i j ω ∂P ≤
        Real.sqrt (Csup * (Fintype.card ι : ℝ) * (T : ℝ)) *
          ((Real.sqrt (neumannCoupling D N T * (T : ℝ))) ^ n /
            Real.sqrt ((n.factorial : ℝ))) := by
    have hlp := (hL2_bound n).1
    have hcs : ∫ ω, |neumannSupBound D N T n i j ω| ∂P ≤
        Real.sqrt (∫ ω, (neumannSupBound D N T n i j ω) ^ 2 ∂P) := by
      have h1 := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (μ := P)
        (f := neumannSupBound D N T n i j)
      have h1eq : ∫ ω, |neumannSupBound D N T n i j ω| ∂P =
          (eLpNorm (neumannSupBound D N T n i j) 1 P).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hlp.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm hlp.aestronglyMeasurable]
        simp only [Real.norm_eq_abs]
      rw [h1eq, ← eLpNorm_two_toReal_eq_sqrt hlp]
      exact ENNReal.toReal_mono hlp.eLpNorm_ne_top (by simpa using h1)
    have habs_eq : ∫ ω, neumannSupBound D N T n i j ω ∂P =
        ∫ ω, |neumannSupBound D N T n i j ω| ∂P :=
      integral_congr_ae (.of_forall fun ω ↦
        (abs_of_nonneg (neumannSupBound_nonneg D N T n i j ω)).symm)
    rw [habs_eq]
    have hfac_le : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hbound' : Csup * ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
        (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤
        (Csup * (Fintype.card ι : ℝ) * (T : ℝ)) *
          ((neumannCoupling D N T * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
      have hnum : 0 ≤ Csup * (Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
          (T : ℝ) ^ (n + 1) := by
        have := neumannCoupling_nonneg D N T; positivity
      calc Csup * ((Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
              (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
          = (Csup * (Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
              (T : ℝ) ^ (n + 1)) / ((n + 1).factorial : ℝ) := by ring
        _ ≤ (Csup * (Fintype.card ι : ℝ) * (neumannCoupling D N T) ^ n *
              (T : ℝ) ^ (n + 1)) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_left hnum (by positivity) hfac_le
        _ = (Csup * (Fintype.card ι : ℝ) * (T : ℝ)) *
              ((neumannCoupling D N T * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
            rw [mul_pow, pow_succ]; ring
    refine hcs.trans ((Real.sqrt_le_sqrt ((hL2_bound n).2.trans hbound')).trans_eq ?_)
    have hK := neumannCoupling_nonneg D N T
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      sqrt_pow_eq (by positivity)]
  have hsum_scalar : Summable (fun n : ℕ ↦
      Real.sqrt (Csup * (Fintype.card ι : ℝ) * (T : ℝ)) *
        ((Real.sqrt (neumannCoupling D N T * (T : ℝ))) ^ n /
          Real.sqrt ((n.factorial : ℝ)))) :=
    (summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _
  have hsum_int : Summable (fun n : ℕ ↦ ∫ ω, neumannSupBound D N T n i j ω ∂P) :=
    Summable.of_nonneg_of_le
      (fun n ↦ integral_nonneg fun ω ↦ neumannSupBound_nonneg D N T n i j ω)
      hL1_le hsum_scalar
  have hlt_top : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (neumannSupBound D N T n i j ω) ∂P < ∞ := by
    rw [lintegral_tsum fun n ↦
      (hL2_bound n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have heq : (fun n ↦ ∫⁻ ω, ENNReal.ofReal (neumannSupBound D N T n i j ω) ∂P) =
        fun n ↦ ENNReal.ofReal (∫ ω, neumannSupBound D N T n i j ω ∂P) := funext fun n ↦
      (ofReal_integral_eq_lintegral_ofReal ((hL2_bound n).1.integrable one_le_two)
        (.of_forall fun ω ↦ neumannSupBound_nonneg D N T n i j ω)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg fun ω ↦ neumannSupBound_nonneg D N T n i j ω) hsum_int]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦
      (hL2_bound n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlt_top.ne] with ω hω
  refine summable_of_sum_le (fun n ↦ neumannSupBound_nonneg D N T n i j ω)
    (c := (∑' n : ℕ, ENNReal.ofReal (neumannSupBound D N T n i j ω)).toReal) fun s ↦ ?_
  have hs_nn : 0 ≤ ∑ n ∈ s, neumannSupBound D N T n i j ω :=
    Finset.sum_nonneg fun n _ ↦ neumannSupBound_nonneg D N T n i j ω
  rw [← ENNReal.toReal_ofReal hs_nn,
    ENNReal.ofReal_sum_of_nonneg fun n _ ↦ neumannSupBound_nonneg D N T n i j ω]
  exact ENNReal.toReal_mono hω.ne (sum_le_tsum s)

/-- Almost sure uniform convergence of `neumannPartialSum D N m` on every compact horizon `[0, T]`
to `linearMatrixSDE D N`. -/
theorem ae_tendstoUniformlyOn_neumannPartialSum (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) (i j : ι) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      TendstoUniformlyOn (fun m t ↦ neumannPartialSum D N m t ω i j)
        (fun t ↦ linearMatrixSDE D N t ω i j) atTop (Set.Icc 0 T) := by
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_abs_neumannTerm_le_neumannSupBound D N T n i j,
    summable_lintegral_neumannSupBound D N T i j] with ω hle hsum
  have hsum_shifted : Summable (fun n : ℕ ↦
      if n = 0 then |(1 : Matrix ι ι ℝ) i j| else neumannSupBound D N T (n - 1) i j ω) := by
    rw [← summable_nat_add_iff 1]
    simpa using hsum
  have hpw_le : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      ‖neumannTerm D N n t ω i j‖ ≤
        if n = 0 then |(1 : Matrix ι ι ℝ) i j|
        else neumannSupBound D N T (n - 1) i j ω := by
    intro n t ht
    cases n with
    | zero => simp [neumannTerm, Real.norm_eq_abs]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Real.norm_eq_abs]
      exact hle m t ht
  have htu := tendstoUniformlyOn_tsum_nat hsum_shifted hpw_le
  have hrew : (fun m t ↦ ∑ n ∈ Finset.range m, neumannTerm D N n t ω i j) =
      fun m t ↦ neumannPartialSum D N m t ω i j := by
    ext m t; simp [neumannPartialSum, Matrix.sum_apply]
  rw [hrew] at htu
  have hlim_eq : ∀ t ∈ Set.Icc 0 T,
      (∑' n : ℕ, neumannTerm D N n t ω i j) = linearMatrixSDE D N t ω i j := fun t ht ↦ by
    have hpt := htu.tendsto_at ht
    exact hpt.limUnder_eq.symm
  exact htu.congr_right hlim_eq

/-- Every entry of `linearMatrixSDE D N` is strongly predictable with respect to
`multiWienerFiltration κ`. -/
theorem isStronglyPredictable_linearMatrixSDE (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (i j : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ linearMatrixSDE D N t ω i j) := by
  let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace κ) :=
    (multiWienerFiltration κ).predictable
  exact StronglyMeasurable.limUnder fun m ↦
    isStronglyPredictable_neumannPartialSum D N m i j

/-- Almost every sample path of `linearMatrixSDE D N` is continuous on `ℝ≥0`. -/
theorem ae_continuous_linearMatrixSDE (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (i j : ι) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ linearMatrixSDE D N t ω i j) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ae_continuous_neumannTerm D N n i j,
    ae_all_iff.mpr fun k : ℕ ↦
      ae_tendstoUniformlyOn_neumannPartialSum D N (k : ℝ≥0) i j]
    with ω hcont hunif
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨k, hk⟩ := exists_nat_gt t₀
  have hcont_on :
      ContinuousOn (fun t ↦ linearMatrixSDE D N t ω i j) (Set.Icc 0 (k : ℝ≥0)) :=
    (hunif k).continuousOn (.of_forall fun m ↦ by
      have hrew : (fun t ↦ neumannPartialSum D N m t ω i j) =
          fun t ↦ ∑ n ∈ Finset.range m, neumannTerm D N n t ω i j :=
        funext fun t ↦ by simp [neumannPartialSum, Matrix.sum_apply]
      rw [hrew]
      have hcm : Continuous (fun t ↦ ∑ n ∈ Finset.range m, neumannTerm D N n t ω i j) := by
        fun_prop
      exact hcm.continuousOn)
  have hIcc : Set.Icc (0 : ℝ≥0) (k : ℝ≥0) = Set.Iic (k : ℝ≥0) := by
    ext s; simp
  rw [hIcc] at hcont_on
  exact hcont_on.continuousAt (Iic_mem_nhds hk)

/-- Uniform $L^2$ convergence of `neumannPartialSum D N m t` to `linearMatrixSDE D N t` and
uniform $L^2$ bound on `[0, T]`. -/
theorem linearMatrixSDE_L2_and_tendsto (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, (∀ t ≤ T, ∀ i j,
      MemLp (fun ω ↦ linearMatrixSDE D N t ω i j) 2 (multiWienerMeasure κ) ∧
        ∫ ω, (linearMatrixSDE D N t ω i j) ^ 2 ∂(multiWienerMeasure κ) ≤ C) ∧
    (∀ t ≤ T, ∀ i j, Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ neumannPartialSum D N m t ω i j - linearMatrixSDE D N t ω i j) 2
        (multiWienerMeasure κ)) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        neumannPartialSum D N m p.1 p.2 i j - linearMatrixSDE D N p.1 p.2 i j) 2
        ((timeMeasure T).prod (multiWienerMeasure κ))) atTop (𝓝 0)) := by
  let P := multiWienerMeasure κ
  set r : ℝ := Real.sqrt (neumannCoupling D N T * (T : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  let f : ℕ → ℝ := fun n ↦
    Real.sqrt (Fintype.card ι : ℝ) * (r ^ n / Real.sqrt (n.factorial : ℝ))
  have hsum_f : Summable f := (summable_pow_div_sqrt_factorial hr_nn).mul_left _
  let S : ℝ := ∑' n : ℕ, f n
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  have hterm_eLp (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) (i j : ι) :
      eLpNorm (fun ω ↦ neumannTerm D N n t ω i j) 2 P ≤ ENNReal.ofReal (f n) := by
    obtain ⟨hmem, hfrob⟩ := neumannTerm_frobNormSq_le D N n ht
    have hsingle : ∫ ω, (neumannTerm D N n t ω i j) ^ 2 ∂P ≤
        (Fintype.card ι : ℝ) *
          (neumannCoupling D N T * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
      have hmono : (neumannCoupling D N T * (t : ℝ)) ^ n ≤
          (neumannCoupling D N T * (T : ℝ)) ^ n :=
        pow_le_pow_left₀ (mul_nonneg (neumannCoupling_nonneg D N T) t.coe_nonneg)
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
            (neumannCoupling_nonneg D N T)) n
      exact (integral_sq_entry_le_frobNormSq hmem i j).trans (hfrob.trans (by gcongr))
    rw [← ENNReal.ofReal_toReal (hmem i j).eLpNorm_ne_top,
      eLpNorm_two_toReal_eq_sqrt (hmem i j)]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hsingle).trans_eq ?_)
    have hK := neumannCoupling_nonneg D N T
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      sqrt_pow_eq (by positivity)]
    simp only [f, r]; ring
  have htail_eLp (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) (i j : ι) :
      eLpNorm (fun ω ↦ neumannPartialSum D N m t ω i j - linearMatrixSDE D N t ω i j) 2 P ≤
        ENNReal.ofReal (∑' n : ℕ, f (n + m)) := by
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun M ↦
        neumannPartialSum D N m t ω i j - neumannPartialSum D N (m + M) t ω i j)
        atTop (𝓝 (neumannPartialSum D N m t ω i j - linearMatrixSDE D N t ω i j)) := by
      filter_upwards [ae_tendstoUniformlyOn_neumannPartialSum D N T i j] with ω hω
      have hadd : Tendsto (fun M ↦ m + M) atTop atTop := by
        simpa only [add_comm] using tendsto_add_atTop_nat m
      exact tendsto_const_nhds.sub ((hω.tendsto_at ⟨zero_le, ht⟩).comp hadd)
    have hdiff_le (M : ℕ) :
        eLpNorm (fun ω ↦ neumannPartialSum D N m t ω i j -
          neumannPartialSum D N (m + M) t ω i j) 2 P ≤
        ENNReal.ofReal (∑' n : ℕ, f (n + m)) := by
      have hrew : (fun ω ↦ neumannPartialSum D N m t ω i j -
          neumannPartialSum D N (m + M) t ω i j) =
          -(∑ n ∈ Finset.range M, fun ω ↦ neumannTerm D N (m + n) t ω i j) := by
        ext ω
        simp only [neumannPartialSum, Pi.neg_apply, Finset.sum_apply, Matrix.sum_apply,
          Finset.sum_range_add, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hrew, eLpNorm_neg]
      have htri := eLpNorm_sum_le (s := Finset.range M) (p := 2) (μ := P)
        (f := fun n ω ↦ neumannTerm D N (m + n) t ω i j) one_le_two
      refine htri.trans ((Finset.sum_le_sum fun n _ ↦ hterm_eLp (m + n) ht i j).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [add_comm m]
      exact Summable.sum_le_tsum (Finset.range M) (fun n _ ↦ by positivity)
        ((summable_nat_add_iff m).mpr hsum_f)
    have hmeas_M (M : ℕ) : AEStronglyMeasurable
        (fun ω ↦ neumannPartialSum D N m t ω i j -
          neumannPartialSum D N (m + M) t ω i j) P :=
      ((memLp_neumannPartialSum D N m t i j).sub
        (memLp_neumannPartialSum D N (m + M) t i j)).aestronglyMeasurable
    have hmeas_lim : AEStronglyMeasurable
        (fun ω ↦ neumannPartialSum D N m t ω i j - linearMatrixSDE D N t ω i j) P :=
      (memLp_neumannPartialSum D N m t i j).aestronglyMeasurable.sub
        (((isStronglyPredictable_linearMatrixSDE D N i j).stronglyAdapted t).mono
          ((multiWienerFiltration κ).le t)).aestronglyMeasurable
    exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas_M _ hmeas_lim hae_lim).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall hdiff_le)))
  have htail_zero : Tendsto (fun m ↦ ∑' n : ℕ, f (n + m)) atTop (𝓝 0) := by
    have hrew (m : ℕ) :
        (∑' n : ℕ, f (n + m)) = (∑' n : ℕ, f n) - ∑ n ∈ Finset.range m, f n := by
      linarith [Summable.sum_add_tsum_nat_add m hsum_f]
    simp_rw [hrew]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hsum_f.hasSum.tendsto_sum_nat
  have htail_enn :
      Tendsto (fun m ↦ ENNReal.ofReal (∑' n : ℕ, f (n + m))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htail_zero
  have hmem_sde (t : ℝ≥0) (ht : t ≤ T) (i j : ι) :
      MemLp (fun ω ↦ linearMatrixSDE D N t ω i j) 2 P ∧
        ∫ ω, (linearMatrixSDE D N t ω i j) ^ 2 ∂P ≤ S ^ 2 := by
    have h0 := htail_eLp 0 ht i j
    simp only [neumannPartialSum, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply,
      zero_sub, add_zero] at h0
    have hneg : (fun ω ↦ -linearMatrixSDE D N t ω i j) =
        -(fun ω ↦ linearMatrixSDE D N t ω i j) := rfl
    have heLp_le : eLpNorm (fun ω ↦ linearMatrixSDE D N t ω i j) 2 P ≤ ENNReal.ofReal S := by
      rw [hneg, eLpNorm_neg] at h0; exact h0
    have hmem : MemLp (fun ω ↦ linearMatrixSDE D N t ω i j) 2 P :=
      memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (heLp_le.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hmem, ?_⟩
    have hsqrt_le : Real.sqrt (∫ ω, (linearMatrixSDE D N t ω i j) ^ 2 ∂P) ≤ S := by
      rw [← eLpNorm_two_toReal_eq_sqrt hmem, ← ENNReal.toReal_ofReal hS_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  refine ⟨S ^ 2, hmem_sde, fun t ht i j ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_enn
      (fun _ ↦ zero_le) fun m ↦ htail_eLp m ht i j, fun i j ↦ ?_⟩
  have hprod_le (m : ℕ) :
      eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        neumannPartialSum D N m p.1 p.2 i j - linearMatrixSDE D N p.1 p.2 i j) 2
          ((timeMeasure T).prod P) ≤
      ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m)) := by
    have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        neumannPartialSum D N m p.1 p.2 i j - linearMatrixSDE D N p.1 p.2 i j)
        ((timeMeasure T).prod P) :=
      ((StronglyMeasurable.sub (isStronglyPredictable_neumannPartialSum D N m i j)
        (isStronglyPredictable_linearMatrixSDE D N i j)).mono
        (multiWienerFiltration κ).predictable_le_prod).aestronglyMeasurable
    have hpow2 : (eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        neumannPartialSum D N m p.1 p.2 i j - linearMatrixSDE D N p.1 p.2 i j) 2
          ((timeMeasure T).prod P)) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num)
          ENNReal.ofNat_ne_top hsm,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one,
        lintegral_prod _ (hsm.eNorm.pow_const (2 : ℝ))]
      have hinner : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ ω, ‖neumannPartialSum D N m t ω i j -
              linearMatrixSDE D N t ω i j‖ₑ ^ (2 : ℝ) ∂P ≤
            (ENNReal.ofReal (∑' n : ℕ, f (n + m))) ^ (2 : ℝ) := fun t ht ↦ by
        have hsm_t : AEStronglyMeasurable
            (fun ω ↦ neumannPartialSum D N m t ω i j -
              linearMatrixSDE D N t ω i j) P :=
          ((memLp_neumannPartialSum D N m t i j).sub
            (hmem_sde t ht.2 i j).1).aestronglyMeasurable
        have hle2 := ENNReal.rpow_le_rpow (htail_eLp m ht.2 i j) (by norm_num : (0 : ℝ) ≤ 2)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num)
            ENNReal.ofNat_ne_top hsm_t,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
          ENNReal.rpow_one] at hle2
        exact hle2
      calc ∫⁻ t, ∫⁻ ω, ‖neumannPartialSum D N m t ω i j -
              linearMatrixSDE D N t ω i j‖ₑ ^ (2 : ℝ) ∂P ∂(timeMeasure T)
          ≤ ∫⁻ _t, (ENNReal.ofReal (∑' n : ℕ, f (n + m))) ^ (2 : ℝ) ∂(timeMeasure T) := by
            refine lintegral_mono_ae ?_
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hinner t ht
        _ = (ENNReal.ofReal (∑' n : ℕ, f (n + m))) ^ (2 : ℝ) * (timeMeasure T) Set.univ := by
            rw [lintegral_const]
        _ = (ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) ^ (2 : ℝ) := by
            have ht_nn : 0 ≤ ∑' n : ℕ, f (n + m) := tsum_nonneg fun n ↦ by positivity
            rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ, nnvolume_Ioc,
              tsub_zero, ← ENNReal.ofReal_coe_nnreal,
              ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow ht_nn,
              ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
              mul_pow, Real.sq_sqrt T.coe_nonneg, mul_comm (T : ℝ)]
    have hinv := ENNReal.rpow_le_rpow hpow2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] using hinv
  have hprod_tendsto : Tendsto
      (fun m ↦ ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa only [mul_zero] using htail_zero.const_mul (Real.sqrt (T : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_tendsto
    (fun _ ↦ zero_le) hprod_le

/-- Every left-multiplied process `A * linearMatrixSDE D N` is `BrownianIntegrable`. -/
theorem brownianIntegrable_mul_linearMatrixSDE (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ) (i j : ι) :
    BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun t ω ↦ (A * linearMatrixSDE D N t ω) i j) :=
  brownianIntegrable_mul_matrix (isStronglyPredictable_linearMatrixSDE D N)
    (fun T ↦ let ⟨C, hC, _, _⟩ := linearMatrixSDE_L2_and_tendsto D N T; ⟨C, hC⟩) A i j

/-- Exact SDE integral equation satisfied by `linearMatrixSDE D N` at every time `t : ℝ≥0`. -/
theorem linearMatrixSDE_ae_eq (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (t : ℝ≥0) (i j : ι) :
    (fun ω ↦ linearMatrixSDE D N t ω i j) =ᵐ[multiWienerMeasure κ] fun ω ↦
      (1 : Matrix ι ι ℝ) i j +
        (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume) +
        multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨_, hL2_sde, htend_pt, htend_prod⟩ := linearMatrixSDE_L2_and_tendsto D N t
  have hbi_D := brownianIntegrable_mul_linearMatrixSDE D N D i j
  have hbi_N (k : κ) := brownianIntegrable_mul_linearMatrixSDE D N (N k) i j
  have hbi_A_ps (m : ℕ) (A : Matrix ι ι ℝ) :
      BrownianIntegrable ℱ P (fun s ω ↦ (A * neumannPartialSum D N m s ω) i j) := by
    induction m with
    | zero =>
      have hrew : (fun s ω ↦ (A * neumannPartialSum D N 0 s ω) i j) = fun _ _ ↦ (0 : ℝ) := by
        ext s ω; simp [neumannPartialSum]
      rw [hrew]
      exact brownianIntegrable_of_bound
        (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
          (fun _ ↦ continuous_const)) (K := 0) (fun _ _ ↦ by simp)
    | succ m' ihm =>
      have hrew : (fun s ω ↦ (A * neumannPartialSum D N (m' + 1) s ω) i j) =
          (fun s ω ↦ (A * neumannPartialSum D N m' s ω) i j) +
          (fun s ω ↦ (A * neumannTerm D N m' s ω) i j) := by
        ext s ω; simp [neumannPartialSum, Finset.sum_range_succ, mul_add]
      rw [hrew]
      exact ihm.add (brownianIntegrable_mul_neumannTerm D N m' A i j)
  have hstep_ps (m : ℕ) :
      (fun ω ↦ neumannPartialSum D N (m + 1) t ω i j) =ᵐ[P] fun ω ↦
        (1 : Matrix ι ι ℝ) i j +
          (∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N m s ω) i j ∂nnvolume) +
          multiItoIntegral (fun k s ω ↦ (N k * neumannPartialSum D N m s ω) i j) t ω := by
    induction m with
    | zero =>
      have hzero_ito (k : κ) := ((hW k).itoIntegral_zero_indist (hc k)).ae_eq_eval t
      filter_upwards [ae_all_iff.mpr hzero_ito] with ω hω
      have hmi :
          multiItoIntegral (fun k s ω ↦ (N k * neumannPartialSum D N 0 s ω) i j) t ω = 0 := by
        simp only [multiItoIntegral_apply, neumannPartialSum, Finset.range_zero,
          Finset.sum_empty, mul_zero, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ hω k
      rw [hmi]
      simp [neumannPartialSum, neumannTerm]
    | succ m' ihm =>
      have hterm_eq : (fun ω ↦ neumannTerm D N (m' + 1) t ω i j) =ᵐ[P] fun ω ↦
          (∫ s in Set.Ioc 0 t, (D * neumannTerm D N m' s ω) i j ∂nnvolume) +
          multiItoIntegral (fun k s ω ↦ (N k * neumannTerm D N m' s ω) i j) t ω :=
        .of_forall fun _ ↦ rfl
      have hito_add (k : κ) :
          (hW k).itoIntegral
            (fun s ω ↦ (N k * neumannPartialSum D N (m' + 1) s ω) i j) t =ᵐ[P]
          fun ω ↦ (hW k).itoIntegral
              (fun s ω ↦ (N k * neumannPartialSum D N m' s ω) i j) t ω +
            (hW k).itoIntegral
              (fun s ω ↦ (N k * neumannTerm D N m' s ω) i j) t ω := by
        have hrew : (fun s ω ↦ (N k * neumannPartialSum D N (m' + 1) s ω) i j) =
            (fun s ω ↦ (N k * neumannPartialSum D N m' s ω) i j) +
            (fun s ω ↦ (N k * neumannTerm D N m' s ω) i j) := by
          ext s ω; simp [neumannPartialSum, Finset.sum_range_succ, mul_add]
        rw [hrew]
        exact ((hW k).itoIntegral_add_indist (hc k) (hbi_A_ps m' (N k))
          (brownianIntegrable_mul_neumannTerm D N m' (N k) i j)).ae_eq_eval t
      filter_upwards [ihm, hterm_eq, ae_all_iff.mpr hito_add,
        ae_integrableOn_and_continuous_integral_Ioc (hbi_A_ps m' D),
        ae_integrableOn_and_continuous_integral_Ioc
          (brownianIntegrable_mul_neumannTerm D N m' D i j)] with ω h1 h2 h3 h4 h5
      have hps_succ : neumannPartialSum D N (m' + 2) t ω i j =
          neumannPartialSum D N (m' + 1) t ω i j + neumannTerm D N (m' + 1) t ω i j := by
        simp [neumannPartialSum, Finset.sum_range_succ]
      have hD_add :
          ∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N (m' + 1) s ω) i j ∂nnvolume =
          (∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N m' s ω) i j ∂nnvolume) +
          (∫ s in Set.Ioc 0 t, (D * neumannTerm D N m' s ω) i j ∂nnvolume) := by
        rw [← integral_add (h4.1 t) (h5.1 t)]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp [neumannPartialSum, Finset.sum_range_succ, mul_add]
      have hN_add : multiItoIntegral (fun k s ω ↦
            (N k * neumannPartialSum D N (m' + 1) s ω) i j) t ω =
          multiItoIntegral (fun k s ω ↦ (N k * neumannPartialSum D N m' s ω) i j) t ω +
          multiItoIntegral (fun k s ω ↦ (N k * neumannTerm D N m' s ω) i j) t ω := by
        simp only [multiItoIntegral_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ h3 k
      rw [hps_succ, h1, h2, hD_add, hN_add]; ring
  have hmul_prod_tendsto (A : Matrix ι ι ℝ) :
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        (A * neumannPartialSum D N m p.1 p.2) i j -
          (A * linearMatrixSDE D N p.1 p.2) i j) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun m ↦ ∑ r : ι, ENNReal.ofReal |A i r| *
        eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          neumannPartialSum D N m p.1 p.2 r j - linearMatrixSDE D N p.1 p.2 r j) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      have hterm (r : ι) : Tendsto (fun m ↦ ENNReal.ofReal |A i r| *
          eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
            neumannPartialSum D N m p.1 p.2 r j - linearMatrixSDE D N p.1 p.2 r j) 2
            ((timeMeasure t).prod P)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (htend_prod r j)
          (Or.inr ENNReal.ofReal_ne_top)
      exact tendsto_finset_sum_zero fun r _ ↦ hterm r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hrew : (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        (A * neumannPartialSum D N m p.1 p.2) i j -
          (A * linearMatrixSDE D N p.1 p.2) i j) =
        ∑ r : ι, (A i r) • fun p ↦
          neumannPartialSum D N m p.1 p.2 r j - linearMatrixSDE D N p.1 p.2 r j := by
      ext ⟨s, ω⟩
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, mul_sub]
    rw [hrew]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have hlim1 : Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ neumannPartialSum D N (m + 1) t ω i j - linearMatrixSDE D N t ω i j) 2 P)
      atTop (𝓝 0) :=
    (htend_pt t le_rfl i j).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ neumannPartialSum D N (m + 1) t ω i j -
        ((1 : Matrix ι ι ℝ) i j +
          (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume) +
          multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω)) 2 P)
      atTop (𝓝 0) := by
    have hdrift_lim : Tendsto (fun m ↦ eLpNorm
        (fun ω ↦ (∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N m s ω) i j ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume)) 2 P)
        atTop (𝓝 0) := by
      have hsc : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt (t : ℝ)) *
          eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
            (D * neumannPartialSum D N m p.1 p.2) i j -
              (D * linearMatrixSDE D N p.1 p.2) i j) 2
              ((timeMeasure t).prod P)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hmul_prod_tendsto D)
          (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsc
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hdiff_bi : BrownianIntegrable ℱ P (fun s ω ↦
          (D * neumannPartialSum D N m s ω) i j - (D * linearMatrixSDE D N s ω) i j) :=
        (hbi_A_ps m D).sub hbi_D
      obtain ⟨hdiff_lp, hdiff_le⟩ := memLp_and_integral_sq_integral_Ioc_le hdiff_bi t
      have hdiff_tm : MemLp (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          (D * neumannPartialSum D N m p.1 p.2) i j -
            (D * linearMatrixSDE D N p.1 p.2) i j) 2 ((timeMeasure t).prod P) :=
        hdiff_bi.memLp_timeMeasure t
      have hae : (fun ω ↦
          (∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N m s ω) i j ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume)) =ᵐ[P]
          fun ω ↦ ∫ s in Set.Ioc 0 t,
            ((D * neumannPartialSum D N m s ω) i j -
              (D * linearMatrixSDE D N s ω) i j) ∂nnvolume := by
        filter_upwards [ae_integrableOn_and_continuous_integral_Ioc (hbi_A_ps m D),
          ae_integrableOn_and_continuous_integral_Ioc hbi_D] with ω h1 h2
        rw [← integral_sub (h1.1 t) (h2.1 t)]
      rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top,
        eLpNorm_two_toReal_eq_sqrt hdiff_lp,
        ← ENNReal.ofReal_toReal hdiff_tm.eLpNorm_ne_top,
        eLpNorm_two_toReal_eq_sqrt hdiff_tm,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul t.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdiff_le)
    have hito_lim (k : κ) : Tendsto (fun m ↦ eLpNorm
        (fun ω ↦
          (hW k).itoIntegral (fun s ω ↦ (N k * neumannPartialSum D N m s ω) i j) t ω -
          (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω) 2 P)
        atTop (𝓝 0) := by
      refine (hmul_prod_tendsto (N k)).congr fun m ↦ ?_
      have hdiff_bi := (hbi_A_ps m (N k)).sub (hbi_N k)
      have hiso := ((hW k).eLpNorm_itoIntegral_eq (hc k) hdiff_bi t).symm
      exact hiso.trans (eLpNorm_congr_ae (((hW k).itoIntegral_sub_indist (hc k)
        (hbi_A_ps m (N k)) (hbi_N k)).ae_eq_eval t))
    have hsum_lim : Tendsto (fun m ↦
        eLpNorm (fun ω ↦
          (∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N m s ω) i j ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume)) 2 P +
        ∑ k : κ, eLpNorm (fun ω ↦
          (hW k).itoIntegral (fun s ω ↦ (N k * neumannPartialSum D N m s ω) i j) t ω -
          (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω) 2 P)
        atTop (𝓝 0) := by
      simpa only [add_zero] using
        hdrift_lim.add (tendsto_finset_sum_zero fun k _ ↦ hito_lim k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hae : (fun ω ↦ neumannPartialSum D N (m + 1) t ω i j -
        ((1 : Matrix ι ι ℝ) i j +
          (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume) +
          multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω)) =ᵐ[P]
        (fun ω ↦ (∫ s in Set.Ioc 0 t, (D * neumannPartialSum D N m s ω) i j ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume)) +
        ∑ k : κ, fun ω ↦
          (hW k).itoIntegral (fun s ω ↦ (N k * neumannPartialSum D N m s ω) i j) t ω -
          (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω := by
      filter_upwards [hstep_ps m] with ω hω
      simp only [hω, multiItoIntegral_apply, Pi.add_apply, Finset.sum_apply,
        Finset.sum_sub_distrib]
      ring
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_right (eLpNorm_sum_le one_le_two) _)
  have hrhs_lp : MemLp (fun ω ↦ (1 : Matrix ι ι ℝ) i j +
      (∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) i j ∂nnvolume) +
      multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) i j) t ω) 2 P :=
    ((memLp_const _).add (memLp_and_integral_sq_integral_Ioc_le hbi_D t).1).add
      (memLp_and_integral_sq_multiItoIntegral_le hbi_N t).1
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ memLp_neumannPartialSum D N (m + 1) t i j)
    (hL2_sde t le_rfl i j).1 hrhs_lp hlim1 hlim2

/-- $L^2$ increment modulus of `linearMatrixSDE D N` on any compact horizon `[0, T]`:
$\mathbb{E}[\|Y_v - Y_u\|_F^2] \le C(T)(v - u)$ for all $0 \le u \le v \le T$. -/
theorem linearMatrixSDE_increment_L2_le (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      ∫ ω, frobNormSq (linearMatrixSDE D N v ω - linearMatrixSDE D N u ω)
        ∂(multiWienerMeasure κ) ≤ C * ((v : ℝ) - (u : ℝ)) := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨M, hM, _, _⟩ := linearMatrixSDE_L2_and_tendsto D N T
  let M0 : ℝ := max 0 M
  have hM0_nn : 0 ≤ M0 := le_max_left _ _
  have hfrob_le (s : ℝ≥0) (hs : s ≤ T) :
      ∫ ω, frobNormSq (linearMatrixSDE D N s ω) ∂P ≤
        ((Fintype.card ι : ℝ) ^ 2) * M0 := by
    rw [integral_frobNormSq_eq_sum fun i j ↦ (hM s hs i j).1]
    calc ∑ i : ι, ∑ j : ι, ∫ ω, (linearMatrixSDE D N s ω i j) ^ 2 ∂P
        ≤ ∑ _i : ι, ∑ _j : ι, M0 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (hM s hs i j).2.trans (le_max_right _ _)
      _ = ((Fintype.card ι : ℝ) ^ 2) * M0 := by simp [sq]; ring
  let C : ℝ := (2 * (T : ℝ) * frobNormSq D +
      2 * (Fintype.card κ : ℝ) * ∑ k : κ, frobNormSq (N k)) *
      (((Fintype.card ι : ℝ) ^ 2) * M0)
  have hC_nn : 0 ≤ C := by
    have hD := frobNormSq_nonneg D
    have hN : 0 ≤ ∑ k : κ, frobNormSq (N k) :=
      Finset.sum_nonneg fun k _ ↦ frobNormSq_nonneg (N k)
    positivity
  refine ⟨C, hC_nn, fun {u v} huv hvT ↦ ?_⟩
  have hbi_D (i j : ι) := brownianIntegrable_mul_linearMatrixSDE D N D i j
  have hbi_N (k : κ) (i j : ι) := brownianIntegrable_mul_linearMatrixSDE D N (N k) i j
  have hmem_diff (i j : ι) :
      MemLp (fun ω ↦ linearMatrixSDE D N v ω i j - linearMatrixSDE D N u ω i j) 2 P :=
    (hM v hvT i j).1.sub (hM u (huv.trans hvT) i j).1
  have hIoc_sub {f : ℝ≥0 → ℝ} (hf : IntegrableOn f (Set.Ioc 0 v) nnvolume) :
      (∫ s in Set.Ioc 0 v, f s ∂nnvolume) - (∫ s in Set.Ioc 0 u, f s ∂nnvolume) =
        ∫ s in Set.Ioc u v, f s ∂nnvolume := by
    have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.mono_set (Set.Ioc_subset_Ioc_right huv))
      (hf.mono_set (Set.Ioc_subset_Ioc_left zero_le))
    rw [Set.Ioc_union_Ioc_eq_Ioc zero_le huv] at hun
    linarith
  have hprod_Ioc (A : Matrix ι ι ℝ) :
      ∑ i : ι, ∑ j : ι, (∫ p, ((A * linearMatrixSDE D N p.1 p.2) i j) ^ 2
          ∂((timeMeasure v).prod P) -
        ∫ p, ((A * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) ≤
      frobNormSq A * (((Fintype.card ι : ℝ) ^ 2) * M0) * ((v : ℝ) - (u : ℝ)) := by
    have hbi_A (i j : ι) := brownianIntegrable_mul_linearMatrixSDE D N A i j
    have hsq_Av (i j : ι) : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        ((A * linearMatrixSDE D N p.1 p.2) i j) ^ 2) ((timeMeasure v).prod P) :=
      ((hbi_A i j).memLp_timeMeasure v).integrable_sq
    have hsq_Au (i j : ι) : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        ((A * linearMatrixSDE D N p.1 p.2) i j) ^ 2) ((timeMeasure u).prod P) :=
      ((hbi_A i j).memLp_timeMeasure u).integrable_sq
    have hIv (i j : ι) : IntegrableOn
        (fun s ↦ ∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P) (Set.Ioc 0 v) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact (hsq_Av i j).integral_prod_left
    have hsub_eq (i j : ι) :
        (∫ p, ((A * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
        (∫ p, ((A * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) =
        ∫ s in Set.Ioc u v, (∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P) ∂nnvolume := by
      rw [integral_prod _ (hsq_Av i j), integral_prod _ (hsq_Au i j)]
      simpa only [timeMeasure_eq_nnvolume_restrict] using hIoc_sub (hIv i j)
    simp_rw [hsub_eq]
    have hIoc_int (i j : ι) : IntegrableOn
        (fun s ↦ ∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P) (Set.Ioc u v) nnvolume :=
      (hIv i j).mono_set (Set.Ioc_subset_Ioc_left zero_le)
    have hsum_eq :
        ∑ i : ι, ∑ j : ι,
          (∫ s in Set.Ioc u v, ∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P ∂nnvolume) =
        ∫ s in Set.Ioc u v, (∑ i : ι, ∑ j : ι,
          ∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P) ∂nnvolume := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hIoc_int i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hIoc_int i j).symm
    rw [hsum_eq]
    have hinner_le : ∀ s ∈ Set.Ioc u v,
        ∑ i : ι, ∑ j : ι, ∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P ≤
          frobNormSq A * (((Fintype.card ι : ℝ) ^ 2) * M0) := fun s hs ↦ by
      have hmem_s (i j : ι) : MemLp (fun ω ↦ (A * linearMatrixSDE D N s ω) i j) 2 P := by
        have : (fun ω ↦ (A * linearMatrixSDE D N s ω) i j) =
            fun ω ↦ ∑ r : ι, A i r * linearMatrixSDE D N s ω r j := by
          ext ω; simp [Matrix.mul_apply]
        rw [this]
        exact memLp_finsetSum Finset.univ fun r _ ↦
          (hM s (hs.2.trans hvT) r j).1.const_mul (A i r)
      rw [← integral_frobNormSq_eq_sum hmem_s]
      have hint_s : Integrable (fun ω ↦ frobNormSq (linearMatrixSDE D N s ω)) P := by
        simp_rw [frobNormSq_apply]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (hM s (hs.2.trans hvT) i j).1.integrable_sq
      have hmono : ∫ ω, frobNormSq (A * linearMatrixSDE D N s ω) ∂P ≤
          frobNormSq A * ∫ ω, frobNormSq (linearMatrixSDE D N s ω) ∂P := by
        rw [← integral_const_mul]
        refine integral_mono_ae
          (by
            simp_rw [frobNormSq_apply]
            exact integrable_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ (hmem_s i j).integrable_sq)
          (hint_s.const_mul (frobNormSq A))
          (.of_forall fun ω ↦ frobNormSq_mul_le A _)
      exact hmono.trans (mul_le_mul_of_nonneg_left (hfrob_le s (hs.2.trans hvT))
        (frobNormSq_nonneg A))
    have hvol_uv : nnvolume.real (Set.Ioc u v) = (v : ℝ) - (u : ℝ) := by
      rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv]
    calc ∫ s in Set.Ioc u v, (∑ i : ι, ∑ j : ι,
            ∫ ω, ((A * linearMatrixSDE D N s ω) i j) ^ 2 ∂P) ∂nnvolume
        ≤ ∫ _s in Set.Ioc u v,
            (frobNormSq A * (((Fintype.card ι : ℝ) ^ 2) * M0)) ∂nnvolume :=
          setIntegral_mono_on (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hIoc_int i j)
            (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc hinner_le
      _ = frobNormSq A * (((Fintype.card ι : ℝ) ^ 2) * M0) * ((v : ℝ) - (u : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, hvol_uv]; ring
  have hentry_diff (i j : ι) :
      ∫ ω, (linearMatrixSDE D N v ω i j - linearMatrixSDE D N u ω i j) ^ 2 ∂P ≤
        2 * (T : ℝ) * ((∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2
            ∂((timeMeasure v).prod P)) -
          ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) +
        2 * (Fintype.card κ : ℝ) * ∑ k : κ,
          ((∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
            ∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2
              ∂((timeMeasure u).prod P)) := by
    let ΔD (ω : MultiWienerSpace κ) : ℝ :=
      ∫ s in Set.Ioc u v, (D * linearMatrixSDE D N s ω) i j ∂nnvolume
    let ΔM (ω : MultiWienerSpace κ) : ℝ :=
      multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
      multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω
    have hae_split :
        (fun ω ↦ linearMatrixSDE D N v ω i j - linearMatrixSDE D N u ω i j) =ᵐ[P]
          fun ω ↦ ΔD ω + ΔM ω := by
      filter_upwards [linearMatrixSDE_ae_eq D N v i j, linearMatrixSDE_ae_eq D N u i j,
        ae_integrableOn_and_continuous_integral_Ioc (hbi_D i j)] with ω hv hu hint
      have hsub := hIoc_sub (hint.1 v)
      dsimp only [ΔD, ΔM]; rw [hv, hu]; linarith
    have hΔM_lp : MemLp ΔM 2 P :=
      (memLp_and_integral_sq_multiItoIntegral_le (fun k ↦ hbi_N k i j) v).1.sub
        (memLp_and_integral_sq_multiItoIntegral_le (fun k ↦ hbi_N k i j) u).1
    have hΔD_lp : MemLp ΔD 2 P := by
      have h1 := (memLp_and_integral_sq_integral_Ioc_le (hbi_D i j) v).1.sub
        (memLp_and_integral_sq_integral_Ioc_le (hbi_D i j) u).1
      refine h1.ae_eq ?_
      filter_upwards [ae_integrableOn_and_continuous_integral_Ioc (hbi_D i j)] with ω hint
      exact hIoc_sub (hint.1 v)
    have hΔD_sq : ∫ ω, (ΔD ω) ^ 2 ∂P ≤
        (T : ℝ) * ((∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2
            ∂((timeMeasure v).prod P)) -
          ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) := by
      have hsq_v : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2) ((timeMeasure v).prod P) :=
        ((hbi_D i j).memLp_timeMeasure v).integrable_sq
      have hsq_u : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2) ((timeMeasure u).prod P) :=
        ((hbi_D i j).memLp_timeMeasure u).integrable_sq
      have hind_sq (ω : MultiWienerSpace κ) :
          (fun s ↦ ((Set.Ioc u v).indicator
            (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s) ^ 2) =
          (Set.Ioc u v).indicator (fun r ↦ ((D * linearMatrixSDE D N r ω) i j) ^ 2) := by
        ext s; by_cases hs : s ∈ Set.Ioc u v <;> simp [hs]
      have hD_ind : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          ((Set.Ioc u v).indicator (fun s ↦ (D * linearMatrixSDE D N s p.2) i j) p.1) ^ 2)
          ((timeMeasure v).prod P) := by
        refine hsq_v.mono'
          ((((hbi_D i j).memLp_timeMeasure v).aestronglyMeasurable.indicator
            (measurableSet_Ioc.preimage measurable_fst)).pow 2)
          (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hp : p.1 ∈ Set.Ioc u v
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp, sq_nonneg]
      have hae_cs : ∀ᵐ ω ∂P, (ΔD ω) ^ 2 ≤
          (v : ℝ) * ∫ s in Set.Ioc u v, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂nnvolume := by
        filter_upwards [hsq_v.prod_left_ae,
          (((hbi_D i j).memLp_timeMeasure v).integrable one_le_two).prod_left_ae]
          with ω hsq hm
        have hmem_ind : MemLp (fun s ↦ (Set.Ioc u v).indicator
            (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s) 2 (timeMeasure v) :=
          (memLp_two_iff_integrable_sq
            (hm.aestronglyMeasurable.indicator measurableSet_Ioc)).mpr
            (hsq.mono' ((hm.aestronglyMeasurable.indicator measurableSet_Ioc).pow 2)
              (.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                by_cases hs : s ∈ Set.Ioc u v
                · simp [Set.indicator_of_mem hs]
                · simp [Set.indicator_of_notMem hs, sq_nonneg]))
        have hcs := sq_setIntegral_Ioc_abs_le hmem_ind
        have hl : |ΔD ω| ≤ ∫ s in Set.Ioc 0 v,
            |(Set.Ioc u v).indicator (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s|
              ∂nnvolume := by
          have hrew_I : ΔD ω = ∫ s in Set.Ioc 0 v,
              (Set.Ioc u v).indicator (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s
                ∂nnvolume := by
            rw [setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
          rw [hrew_I]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s ↦ (Set.Ioc u v).indicator (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s)
        have hr : ∫ s in Set.Ioc 0 v,
            ((Set.Ioc u v).indicator (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s) ^ 2
              ∂nnvolume =
            ∫ s in Set.Ioc u v, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂nnvolume := by
          rw [hind_sq ω, setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
        rw [← sq_abs (ΔD ω)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans (hr ▸ hcs)
      have hint_rhs : Integrable (fun ω ↦
          ∫ s in Set.Ioc u v, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂nnvolume) P :=
        hD_ind.integral_prod_right.congr (.of_forall fun ω ↦ by
          simp only [timeMeasure_eq_nnvolume_restrict, hind_sq ω,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)])
      have hsub_prod :
          ∫ ω, (∫ s in Set.Ioc u v, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂nnvolume) ∂P =
          (∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
          ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P) := by
        have h2 : ∫ ω, (∫ s in Set.Ioc u v,
              ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂nnvolume) ∂P =
            ∫ p, ((Set.Ioc u v).indicator
              (fun s ↦ (D * linearMatrixSDE D N s p.2) i j) p.1) ^ 2
              ∂((timeMeasure v).prod P) := by
          rw [integral_prod_symm _ hD_ind]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [timeMeasure_eq_nnvolume_restrict, hind_sq ω,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
        rw [h2, integral_prod _ hD_ind, integral_prod _ hsq_v, integral_prod _ hsq_u]
        have hIv : IntegrableOn
            (fun s ↦ ∫ ω, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂P)
            (Set.Ioc 0 v) nnvolume := by
          rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
          exact hsq_v.integral_prod_left
        have hlhs : ∫ s, (∫ ω, ((Set.Ioc u v).indicator
            (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s) ^ 2 ∂P) ∂(timeMeasure v) =
            ∫ s in Set.Ioc u v, (∫ ω, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂P)
              ∂nnvolume := by
          have hrew_s : (fun s ↦ ∫ ω, ((Set.Ioc u v).indicator
              (fun r ↦ (D * linearMatrixSDE D N r ω) i j) s) ^ 2 ∂P) =
              (Set.Ioc u v).indicator
                (fun s ↦ ∫ ω, ((D * linearMatrixSDE D N s ω) i j) ^ 2 ∂P) := by
            ext s; by_cases hs : s ∈ Set.Ioc u v <;> simp [hs]
          simp only [timeMeasure_eq_nnvolume_restrict, hrew_s,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
        rw [hlhs]
        simpa only [timeMeasure_eq_nnvolume_restrict] using (hIoc_sub hIv).symm
      calc ∫ ω, (ΔD ω) ^ 2 ∂P
          ≤ ∫ ω, (v : ℝ) * (∫ s in Set.Ioc u v, ((D * linearMatrixSDE D N s ω) i j) ^ 2
              ∂nnvolume) ∂P :=
            integral_mono_ae hΔD_lp.integrable_sq (hint_rhs.const_mul (v : ℝ)) hae_cs
        _ = (v : ℝ) * ((∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2
              ∂((timeMeasure v).prod P)) -
            ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) := by
            rw [integral_const_mul, hsub_prod]
        _ ≤ (T : ℝ) * ((∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2
              ∂((timeMeasure v).prod P)) -
            ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) := by
            refine mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hvT) ?_
            rw [← hsub_prod]
            exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hΔM_sq : ∫ ω, (ΔM ω) ^ 2 ∂P ≤
        (Fintype.card κ : ℝ) * ∑ k : κ,
          ((∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
            ∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2
              ∂((timeMeasure u).prod P)) := by
      have hlp_k (k : κ) : MemLp (fun ω ↦
          (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
          (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω) 2 P :=
        ((hW k).memLp_itoIntegral (hc k) (hbi_N k i j) v).sub
          ((hW k).memLp_itoIntegral (hc k) (hbi_N k i j) u)
      have hpw (ω : MultiWienerSpace κ) : (ΔM ω) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ k : κ,
          ((hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
           (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω) ^ 2 := by
        have hrew : ΔM ω = ∑ k : κ,
            ((hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
             (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω) := by
          simp only [ΔM, multiItoIntegral_apply, Finset.sum_sub_distrib]
        rw [hrew]
        simpa only [Finset.card_univ] using sq_finset_sum_le_card_mul_sum_sq Finset.univ
          (fun k : κ ↦
            (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
            (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω)
      calc ∫ ω, (ΔM ω) ^ 2 ∂P
          ≤ ∫ ω, (Fintype.card κ : ℝ) * ∑ k : κ,
              ((hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
               (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω) ^ 2
                ∂P :=
            integral_mono_ae hΔM_lp.integrable_sq
              ((integrable_finsetSum Finset.univ fun k _ ↦
                (hlp_k k).integrable_sq).const_mul _)
              (.of_forall hpw)
        _ = (Fintype.card κ : ℝ) * ∑ k : κ, ∫ ω,
              ((hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) v ω -
               (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) i j) u ω) ^ 2
                ∂P := by
            rw [integral_const_mul,
              integral_finsetSum Finset.univ fun k _ ↦ (hlp_k k).integrable_sq]
        _ = _ := by
            congr 1; exact Finset.sum_congr rfl fun k _ ↦
              (hW k).integral_sq_itoIntegral_sub (hc k) (hbi_N k i j) huv
    calc ∫ ω, (linearMatrixSDE D N v ω i j - linearMatrixSDE D N u ω i j) ^ 2 ∂P
        = ∫ ω, (ΔD ω + ΔM ω) ^ 2 ∂P :=
          integral_congr_ae (hae_split.mono fun _ h ↦ by simp [h])
      _ ≤ ∫ ω, (2 * (ΔD ω) ^ 2 + 2 * (ΔM ω) ^ 2) ∂P :=
          integral_mono_ae (hΔD_lp.add hΔM_lp).integrable_sq
            ((hΔD_lp.integrable_sq.const_mul 2).add (hΔM_lp.integrable_sq.const_mul 2))
            (.of_forall fun ω ↦ by nlinarith [sq_nonneg (ΔD ω - ΔM ω)])
      _ = 2 * (∫ ω, (ΔD ω) ^ 2 ∂P) + 2 * (∫ ω, (ΔM ω) ^ 2 ∂P) := by
          rw [integral_add (hΔD_lp.integrable_sq.const_mul 2)
              (hΔM_lp.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          have := add_le_add (mul_le_mul_of_nonneg_left hΔD_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hΔM_sq zero_le_two)
          linarith
  have hsum_lhs :
      ∫ ω, frobNormSq (linearMatrixSDE D N v ω - linearMatrixSDE D N u ω) ∂P =
        ∑ i : ι, ∑ j : ι,
          ∫ ω, (linearMatrixSDE D N v ω i j - linearMatrixSDE D N u ω i j) ^ 2 ∂P := by
    simpa only [Matrix.sub_apply] using
      integral_frobNormSq_eq_sum (Z := fun ω ↦ linearMatrixSDE D N v ω - linearMatrixSDE D N u ω)
        hmem_diff
  rw [hsum_lhs]
  calc ∑ i : ι, ∑ j : ι,
          ∫ ω, (linearMatrixSDE D N v ω i j - linearMatrixSDE D N u ω i j) ^ 2 ∂P
      ≤ ∑ i : ι, ∑ j : ι,
          (2 * (T : ℝ) * ((∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2
              ∂((timeMeasure v).prod P)) -
            ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P)) +
          2 * (Fintype.card κ : ℝ) * ∑ k : κ,
            ((∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
              ∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2
                ∂((timeMeasure u).prod P))) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_diff i j
    _ = 2 * (T : ℝ) * (∑ i : ι, ∑ j : ι,
            ((∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
              ∫ p, ((D * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure u).prod P))) +
        2 * (Fintype.card κ : ℝ) * ∑ k : κ, (∑ i : ι, ∑ j : ι,
            ((∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2 ∂((timeMeasure v).prod P)) -
              ∫ p, ((N k * linearMatrixSDE D N p.1 p.2) i j) ^ 2
                ∂((timeMeasure u).prod P))) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ 2 * (T : ℝ) * (frobNormSq D * (((Fintype.card ι : ℝ) ^ 2) * M0) *
            ((v : ℝ) - (u : ℝ))) +
        2 * (Fintype.card κ : ℝ) * ∑ k : κ,
          (frobNormSq (N k) * (((Fintype.card ι : ℝ) ^ 2) * M0) * ((v : ℝ) - (u : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left (hprod_Ioc D) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hprod_Ioc (N k))
            (by positivity))
    _ = C * ((v : ℝ) - (u : ℝ)) := by
        simp only [← mul_assoc, ← Finset.sum_mul, C]; ring

end NeumannPicardSolver

end ProbabilityTheory
