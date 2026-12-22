module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sherrington–Kirkpatrick Model and Discrete Parisi Variational Functional

Finite-volume Sherrington–Kirkpatrick (SK) spin glass on `Fin N → Bool`, discrete Parisi
variational functional `ProbabilityTheory.parisiDiscreteFunctional` and infimum
`ProbabilityTheory.parisiInf`, and base cases under standard Lean axioms and sharpness
counterexamples.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-volume Sherrington–Kirkpatrick model -/

section SKModel

/-- The i.i.d. standard Gaussian disorder law on coupling arrays `Fin N × Fin N → ℝ`. -/
noncomputable def skCouplingMeasure (N : ℕ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1

/-- Definitional expansion of `skCouplingMeasure`. -/
lemma skCouplingMeasure_def (N : ℕ) :
    skCouplingMeasure N = Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1 := rfl

/-- `skCouplingMeasure N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureSkCouplingMeasure (N : ℕ) :
    IsProbabilityMeasure (skCouplingMeasure N) := by rw [skCouplingMeasure_def]; infer_instance

/-- The finite-volume Sherrington–Kirkpatrick Hamiltonian
$H_N(g, \sigma) = (2N)^{-1/2} \sum_{i, j} g_{ij} \sigma_i \sigma_j$ on `Fin N → Bool`. -/
noncomputable def skHamiltonian {N : ℕ} (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  (Real.sqrt (2 * (N : ℝ)))⁻¹ *
    ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)

/-- Definitional expansion of `skHamiltonian`. -/
lemma skHamiltonian_def {N : ℕ} (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) :
    skHamiltonian g σ = (Real.sqrt (2 * (N : ℝ)))⁻¹ *
      ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2) := rfl

/-- Under zero coupling disorder `g = 0`, the SK Hamiltonian vanishes identically. -/
@[simp, grind =] lemma skHamiltonian_zero_coupling {N : ℕ} (σ : Fin N → Bool) :
    skHamiltonian (0 : Fin N × Fin N → ℝ) σ = 0 := by simp [skHamiltonian_def]

/-- At system size `N = 0`, the SK Hamiltonian vanishes identically. -/
@[simp, grind =] lemma skHamiltonian_zero_size (g : Fin 0 × Fin 0 → ℝ) (σ : Fin 0 → Bool) :
    skHamiltonian g σ = 0 := by simp [skHamiltonian_def]

/-- The finite-volume Sherrington–Kirkpatrick partition function
$Z_N(\beta, h; g) = \sum_{\sigma} \exp(\beta H_N(g, \sigma) + h \sum_i \sigma_i)$. -/
noncomputable def skPartition (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i))

/-- Definitional expansion of `skPartition`. -/
lemma skPartition_def (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) :
    skPartition N β h g = ∑ σ : Fin N → Bool,
      Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) := rfl

/-- Strict positivity of the Sherrington–Kirkpatrick partition function. -/
theorem skPartition_pos (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) : 0 < skPartition N β h g :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- At system size `N = 0`, the SK partition function equals `1`. -/
@[simp, grind =] lemma skPartition_zero_size (β h : ℝ) (g : Fin 0 × Fin 0 → ℝ) :
    skPartition 0 β h g = 1 := by simp [skPartition_def]

private lemma sum_exp_field_eq_two_cosh_pow (N : ℕ) (h : ℝ) :
    (∑ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, isingSpin (σ i))) =
      (2 * Real.cosh h) ^ N := by
  have h1 : ∀ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, isingSpin (σ i)) =
      ∏ i : Fin N, Real.exp (h * isingSpin (σ i)) := fun _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
  have h2 : ∑ b : Bool, Real.exp (h * isingSpin b) = 2 * Real.cosh h := by
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one, Real.cosh_eq]
    ring
  simp_rw [h1, ← Fintype.prod_sum fun (_ : Fin N) (b : Bool) ↦ Real.exp (h * isingSpin b), h2]; simp

/-- At infinite temperature ($\beta = 0$), the SK partition function equals $(2\cosh h)^N$. -/
@[simp, grind =] theorem skPartition_zero_temp (N : ℕ) (h : ℝ) (g : Fin N × Fin N → ℝ) :
    skPartition N 0 h g = (2 * Real.cosh h) ^ N := by
  simp only [skPartition_def, zero_mul, zero_add]; exact sum_exp_field_eq_two_cosh_pow N h

/-- The finite-volume SK quenched free energy per spin
$F_N(\beta, h) = N^{-1} \int \log Z_N(\beta, h; g)\,\mathrm{d}\gamma^{\otimes N^2}(g)$. -/
noncomputable def skQuenchedFreeEnergy (N : ℕ) (β h : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N

/-- Definitional expansion of `skQuenchedFreeEnergy`. -/
lemma skQuenchedFreeEnergy_def (N : ℕ) (β h : ℝ) :
    skQuenchedFreeEnergy N β h =
      (N : ℝ)⁻¹ * ∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N := rfl

/-- At system size `N = 0`, the totalized SK quenched free energy vanishes. -/
@[simp, grind =] lemma skQuenchedFreeEnergy_zero_size (β h : ℝ) :
    skQuenchedFreeEnergy 0 β h = 0 := by simp [skQuenchedFreeEnergy_def]

private lemma memLp_eval_two_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) 2 (skCouplingMeasure N) := by
  rw [skCouplingMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p)

/-- Integrability of `g ↦ Real.log (skPartition N β h g)` under `skCouplingMeasure N`, guarding
the Bochner integral in `skQuenchedFreeEnergy`. -/
theorem integrable_log_skPartition (N : ℕ) (β h : ℝ) :
    Integrable (fun g ↦ Real.log (skPartition N β h g)) (skCouplingMeasure N) := by
  let C (g : Fin N × Fin N → ℝ) : ℝ :=
    |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p : Fin N × Fin N, |g p|) + |h| * (N : ℝ)
  have hcont : Continuous (fun g ↦ Real.log (skPartition N β h g)) :=
    Continuous.log (by change Continuous fun g ↦ skPartition N β h g
                       simp_rw [skPartition_def, skHamiltonian_def]; fun_prop)
      (fun g ↦ (skPartition_pos N β h g).ne')
  have hdom : Integrable (fun g ↦ (N : ℝ) * Real.log 2 + C g) (skCouplingMeasure N) :=
    (integrable_const _).add (((integrable_finsetSum _ fun p _ ↦ by
      simpa [Real.norm_eq_abs] using
        ((memLp_eval_two_skCoupling N p).integrable one_le_two).norm).const_mul _).const_mul _
      |>.add (integrable_const _))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  have hterm (σ : Fin N → Bool) :
      |β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)| ≤ C g := by
    have hH : |skHamiltonian g σ| ≤ (Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p| := by
      rw [skHamiltonian_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
        simp [abs_mul, abs_isingSpin])
    have hmag : |∑ i : Fin N, isingSpin (σ i)| ≤ (N : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; dsimp only [C]; gcongr
  rw [Real.norm_eq_abs]; refine abs_le.mpr ⟨?_, ?_⟩
  · have hlo : Real.exp (-C g) ≤ skPartition N β h g := by
      rw [skPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum (f := fun σ : Fin N → Bool ↦
          Real.exp (β * skHamiltonian g σ + h * ∑ i, isingSpin (σ i)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _))
    have h1 := Real.log_le_log (Real.exp_pos (-C g)) hlo; rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup : skPartition N β h g ≤ (2 : ℝ) ^ N * Real.exp (C g) := by
      rw [skPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (skPartition_pos N β h g) hup).trans_eq (by
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

private lemma integral_eval_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    (∫ g, g p ∂skCouplingMeasure N) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
  rw [skCouplingMeasure_def]; simpa [hmp.map_eq, integral_id_gaussianReal] using
    (integral_map (μ := Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
      hmp.measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm

/-- The Sherrington–Kirkpatrick Hamiltonian $H_N(g, \sigma)$ is centered under the i.i.d.
standard Gaussian coupling law for every $N \in \mathbb{N}$ and
$\sigma : \mathrm{Fin}\,N \to \mathrm{Bool}$. -/
theorem integral_skHamiltonian (N : ℕ) (σ : Fin N → Bool) :
    (∫ g, skHamiltonian g σ ∂skCouplingMeasure N) = 0 := by
  simp_rw [skHamiltonian_def]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
    (((memLp_eval_two_skCoupling N p).integrable one_le_two).mul_const _).mul_const _]
  simp [integral_mul_const, integral_eval_skCoupling]

/-- **Exact finite-volume Sherrington–Kirkpatrick covariance identity**: for every nonzero volume
`N ≠ 0` and spin configurations `σ, τ : Fin N → Bool`, the disorder covariance of
`skHamiltonian g σ` and `skHamiltonian g τ` equals $\frac{N}{2} R_N(\sigma, \tau)^2$ in terms of
`ProbabilityTheory.siteOverlap`. -/
theorem covariance_skHamiltonian {N : ℕ} (hN : N ≠ 0) (σ τ : Fin N → Bool) :
    cov[fun g ↦ skHamiltonian g σ, fun g ↦ skHamiltonian g τ; skCouplingMeasure N] =
      (N : ℝ) / 2 * (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hμ : skCouplingMeasure N = Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1 := rfl
  have hindep : iIndepFun (fun p (g : Fin N × Fin N → ℝ) ↦ g p) (skCouplingMeasure N) :=
    hμ ▸ iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcov_coord (p q : Fin N × Fin N) :
      cov[fun g ↦ g p, fun g ↦ g q; skCouplingMeasure N] = if p = q then 1 else 0 := by
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, covariance_self
        (memLp_eval_two_skCoupling N p).aestronglyMeasurable.aemeasurable]
      have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
      have hvar : Var[id; Measure.map (Function.eval p) (skCouplingMeasure N)] =
          Var[fun g ↦ g p; skCouplingMeasure N] :=
        variance_map (μ := skCouplingMeasure N) aemeasurable_id hmp.measurable.aemeasurable
      rw [← hvar, hμ, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hpq, ↓reduceIte]
      exact (hindep.indepFun hpq).covariance_eq_zero
        (memLp_eval_two_skCoupling N p) (memLp_eval_two_skCoupling N q)
  have hmem (s : Fin N → Bool) (p : Fin N × Fin N) :
      MemLp (fun g : Fin N × Fin N → ℝ ↦ g p * isingSpin (s p.1) * isingSpin (s p.2))
        2 (skCouplingMeasure N) := by
    simpa only [mul_assoc] using
      (memLp_eval_two_skCoupling N p).mul_const (isingSpin (s p.1) * isingSpin (s p.2))
  calc cov[fun g ↦ skHamiltonian g σ, fun g ↦ skHamiltonian g τ; skCouplingMeasure N]
      = (Real.sqrt (2 * (N : ℝ)))⁻¹ * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
          ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
            cov[fun g ↦ g p * isingSpin (σ p.1) * isingSpin (σ p.2),
                fun g ↦ g q * isingSpin (τ q.1) * isingSpin (τ q.2); skCouplingMeasure N]) := by
          simp_rw [skHamiltonian_def]
          rw [covariance_const_mul_left, covariance_const_mul_right,
            covariance_fun_sum_left (fun p ↦ hmem σ p) (memLp_finsetSum _ fun q _ ↦ hmem τ q)]
          congr 2; exact Finset.sum_congr rfl fun p _ ↦
            covariance_fun_sum_right (fun q ↦ hmem τ q) (hmem σ p)
    _ = (2 * (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N,
          (isingSpin (σ p.1) * isingSpin (τ p.1)) * (isingSpin (σ p.2) * isingSpin (τ p.2)) := by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity)]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [covariance_mul_const_left, covariance_mul_const_right, hcov_coord p]
          rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp.symm]) (by simp)]
          simp only [↓reduceIte]; ring
    _ = (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ 2 := by
          rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    _ = (N : ℝ) / 2 * (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ^ 2 := by
          rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin]
          simp only [Function.comp_apply]; field_simp [hNpos.ne']

end SKModel

/-! ### Discrete Parisi variational functional and replica-symmetric recovery -/

section ParisiFunctional

/-- Single-step Parisi nonlinear Gaussian propagation operator at inverse temperature `β`,
exponent `m`, and overlap increment `Δq`: linear Gaussian expectation when `m = 0`, and
`ProbabilityTheory.parisiLogMoment` when `m ≠ 0`. -/
noncomputable def parisiStep (β m Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if m = 0 then ∫ z, ϕ (x + β * √Δq * z) ∂gaussianReal 0 1
  else parisiLogMoment (gaussianReal 0 1) m (fun z ↦ ϕ (x + β * √Δq * z))

/-- Definitional expansion of `parisiStep`. -/
lemma parisiStep_def (β m Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    parisiStep β m Δq ϕ x = if m = 0 then ∫ z, ϕ (x + β * √Δq * z) ∂gaussianReal 0 1
      else parisiLogMoment (gaussianReal 0 1) m (fun z ↦ ϕ (x + β * √Δq * z)) := rfl

/-- At Parisi weight `m = 0`, `parisiStep` reduces to linear Gaussian expectation. -/
@[simp, grind =] lemma parisiStep_zero (β Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    parisiStep β 0 Δq ϕ x = ∫ z, ϕ (x + β * √Δq * z) ∂gaussianReal 0 1 := by simp [parisiStep_def]

/-- Evaluation of `parisiStep` for nonzero Parisi weight `m ≠ 0`. -/
lemma parisiStep_of_ne_zero (β : ℝ) {m : ℝ} (hm : m ≠ 0) (Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    parisiStep β m Δq ϕ x = parisiLogMoment (gaussianReal 0 1) m (fun z ↦ ϕ (x + β * √Δq * z)) :=
  by simp [parisiStep_def, hm]

/-- At infinite temperature `β = 0`, `parisiStep` acts as the identity on `ϕ`. -/
@[simp, grind =] lemma parisiStep_zero_temp (m Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    parisiStep 0 m Δq ϕ x = ϕ x := by
  by_cases hm : m = 0 <;> simp [parisiStep_def, hm, parisiLogMoment_const]

/-- At zero overlap increment `Δq = 0`, `parisiStep` acts as the identity on `ϕ`. -/
@[simp, grind =] lemma parisiStep_zero_increment (β m : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    parisiStep β m 0 ϕ x = ϕ x := by
  by_cases hm : m = 0 <;> simp [parisiStep_def, hm, parisiLogMoment_const]

/-- The `k`-step discrete Parisi backward cascade starting from $x \mapsto \log\cosh x$. -/
noncomputable def parisiCascade (β : ℝ) : (k : ℕ) → (Fin k → ℝ) → (Fin (k + 1) → ℝ) → ℝ → ℝ
  | 0, _, _, x => Real.log (Real.cosh x)
  | k + 1, m, q, x => parisiStep β (m 0) (q 1 - q 0)
      (parisiCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ)) x

/-- Base case `k = 0` of `parisiCascade`, returning `Real.log (Real.cosh x)`. -/
@[simp, grind =] lemma parisiCascade_zero (β : ℝ) (m : Fin 0 → ℝ) (q : Fin 1 → ℝ) (x : ℝ) :
    parisiCascade β 0 m q x = Real.log (Real.cosh x) := rfl

/-- Recursive step of `parisiCascade` at length `k + 1`. -/
@[simp, grind =] lemma parisiCascade_succ (β : ℝ) (k : ℕ) (m : Fin (k + 1) → ℝ)
    (q : Fin (k + 2) → ℝ) (x : ℝ) :
    parisiCascade β (k + 1) m q x = parisiStep β (m 0) (q 1 - q 0)
      (parisiCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ)) x := rfl

/-- At infinite temperature `β = 0`, `parisiCascade` collapses to `Real.log (Real.cosh x)` for
every step count `k`. -/
@[simp, grind =] theorem parisiCascade_zero_temp (k : ℕ) (m : Fin k → ℝ)
    (q : Fin (k + 1) → ℝ) (x : ℝ) : parisiCascade 0 k m q x = Real.log (Real.cosh x) := by
  induction k generalizing x with
  | zero => rfl | succ k ih => rw [parisiCascade_succ, parisiStep_zero_temp, ih]

/-- The `k`-step discrete Parisi variational functional
$\mathcal{P}_k(\beta, h; m, q) = \log 2 + \Phi_0(h) -
\frac{\beta^2}{4}\sum_{i=0}^{k-1} m_i (q_{i+1}^2 - q_i^2)$. -/
noncomputable def parisiDiscreteFunctional (β h : ℝ) (k : ℕ) (m : Fin k → ℝ)
    (q : Fin (k + 1) → ℝ) : ℝ :=
  Real.log 2 + parisiCascade β k m q h -
    (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2)

/-- Definitional expansion of `parisiDiscreteFunctional`. -/
lemma parisiDiscreteFunctional_def (β h : ℝ) (k : ℕ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) :
    parisiDiscreteFunctional β h k m q = Real.log 2 + parisiCascade β k m q h -
      (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) := rfl

/-- At infinite temperature `β = 0`, `parisiDiscreteFunctional` evaluates to
`Real.log (2 * Real.cosh h)` independently of `(k, m, q)`. -/
@[simp, grind =] theorem parisiDiscreteFunctional_zero_temp (h : ℝ) (k : ℕ) (m : Fin k → ℝ)
    (q : Fin (k + 1) → ℝ) : parisiDiscreteFunctional 0 h k m q = Real.log (2 * Real.cosh h) := by
  rw [parisiDiscreteFunctional_def, parisiCascade_zero_temp, zero_pow two_ne_zero, zero_div,
    zero_mul, sub_zero, ← Real.log_mul two_ne_zero (Real.cosh_pos h).ne']

/-- Admissibility predicate for discrete Parisi step parameters `(m, q)`: monotone weights
`m : Fin k → [0, 1]` and monotone overlap grid `q : Fin (k + 1) → [0, 1]` with `q 0 = 0` and
`q (Fin.last k) = 1`. -/
def IsParisiStepParam {k : ℕ} (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) : Prop :=
  Monotone m ∧ (∀ i, m i ∈ Set.Icc 0 1) ∧ Monotone q ∧ q 0 = 0 ∧ q (Fin.last k) = 1

/-- Definitional equality for `IsParisiStepParam`. -/
lemma isParisiStepParam_def {k : ℕ} (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) :
    IsParisiStepParam m q =
      (Monotone m ∧ (∀ i, m i ∈ Set.Icc 0 1) ∧ Monotone q ∧ q 0 = 0 ∧ q (Fin.last k) = 1) := rfl

/-- Characterization of `IsParisiStepParam` by monotonicity, `[0, 1]` weight bounds, and overlap
endpoint conditions. -/
@[simp, grind =] lemma isParisiStepParam_iff {k : ℕ} (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) :
    IsParisiStepParam m q ↔
      Monotone m ∧ (∀ i, m i ∈ Set.Icc 0 1) ∧ Monotone q ∧ q 0 = 0 ∧ q (Fin.last k) = 1 := Iff.rfl

/-- Set of all values attained by `parisiDiscreteFunctional β h` on admissible step parameters. -/
def parisiFunctionalValueSet (β h : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (k : ℕ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ),
    IsParisiStepParam m q ∧ parisiDiscreteFunctional β h k m q = v}

/-- Definitional expansion of `parisiFunctionalValueSet`. -/
lemma parisiFunctionalValueSet_def (β h : ℝ) :
    parisiFunctionalValueSet β h = {v : ℝ | ∃ (k : ℕ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ),
      IsParisiStepParam m q ∧ parisiDiscreteFunctional β h k m q = v} := rfl

/-- Membership characterization for `parisiFunctionalValueSet β h`. -/
@[simp, grind =] lemma mem_parisiFunctionalValueSet_iff (β h v : ℝ) :
    v ∈ parisiFunctionalValueSet β h ↔ ∃ (k : ℕ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ),
      IsParisiStepParam m q ∧ parisiDiscreteFunctional β h k m q = v := Iff.rfl

/-- The Parisi variational infimum $\mathcal{P}(\beta, h) = \inf \mathcal{P}_k(\beta, h; m, q)$
over all admissible discrete step parameters `(m, q)`. -/
noncomputable def parisiInf (β h : ℝ) : ℝ := sInf (parisiFunctionalValueSet β h)

/-- Definitional expansion of `parisiInf`. -/
lemma parisiInf_def (β h : ℝ) : parisiInf β h = sInf (parisiFunctionalValueSet β h) := rfl

/-- Admissibility of the replica-symmetric 2-step parameters `m = ![0, 1]` and `q = ![0, q₀, 1]`
for any overlap `q₀ ∈ Set.Icc 0 1`. -/
theorem isParisiStepParam_rs {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Icc 0 1) :
    IsParisiStepParam (![0, 1] : Fin 2 → ℝ) (![0, q₀, 1] : Fin 3 → ℝ) :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> simp,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [hq₀.1, hq₀.2], rfl, rfl⟩

/-- Positive `[Nontrivial]` witness for `IsParisiStepParam` on `Fin 2 → ℝ` and `Fin 3 → ℝ`. -/
theorem exists_isParisiStepParam : ∃ (m : Fin 2 → ℝ) (q : Fin 3 → ℝ), IsParisiStepParam m q :=
  ⟨![0, 1], ![0, 0, 1], isParisiStepParam_rs ⟨le_rfl, zero_le_one⟩⟩

/-- Negative `[Nontrivial]` witness for `IsParisiStepParam` on `Fin 2 → ℝ` and `Fin 3 → ℝ`. -/
theorem exists_not_isParisiStepParam :
    ∃ (m : Fin 2 → ℝ) (q : Fin 3 → ℝ), ¬ IsParisiStepParam m q :=
  ⟨![1, 0], ![0, 0, 1], fun h ↦ by
    have hle : (![1, 0] : Fin 2 → ℝ) 0 ≤ (![1, 0] : Fin 2 → ℝ) 1 := h.1 (by decide)
    norm_num at hle⟩

private lemma abs_log_cosh_sub_le (x y : ℝ) :
    |Real.log (Real.cosh x) - Real.log (Real.cosh y)| ≤ |x - y| := by
  have hle (a b : ℝ) : Real.log (Real.cosh a) - Real.log (Real.cosh b) ≤ |a - b| := by
    have hcosh : Real.cosh a ≤ Real.exp |a - b| * Real.cosh b := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 := Real.exp_le_exp.mpr (show a ≤ |a - b| + b by linarith [le_abs_self (a - b)])
      have h2 := Real.exp_le_exp.mpr (show -a ≤ |a - b| + -b by linarith [neg_le_abs (a - b)])
      rw [Real.exp_add] at h1 h2; linarith
    have hlog := Real.log_le_log (Real.cosh_pos a) hcosh
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.cosh_pos b).ne', Real.log_exp] at hlog; linarith
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa [abs_sub_comm] using hle y x⟩

private lemma continuous_of_lipschitz_one {ϕ : ℝ → ℝ}
    (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) : Continuous ϕ :=
  continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun s hs ↦ (hlip s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩

private lemma abs_apply_le_of_lipschitz_one {ϕ : ℝ → ℝ}
    (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) (x a z : ℝ) : |ϕ (x + a * z)| ≤ |ϕ x| + |a| * |z| := by
  have h1 := hlip (x + a * z) x; rw [add_sub_cancel_left, abs_mul] at h1
  linarith [abs_sub_abs_le_abs_sub (ϕ (x + a * z)) (ϕ x)]

private lemma integrable_of_lipschitz_one {ϕ : ℝ → ℝ}
    (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) (x a : ℝ) :
    Integrable (fun z ↦ ϕ (x + a * z)) (gaussianReal 0 1) :=
  ((integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
    |>.mono' ((continuous_of_lipschitz_one hlip).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_of_lipschitz_one hlip x a z)

private lemma integrable_exp_mul_of_lipschitz_one {ϕ : ℝ → ℝ}
    (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) (m x a : ℝ) :
    Integrable (fun z ↦ Real.exp (m * ϕ (x + a * z))) (gaussianReal 0 1) := by
  refine (((integrable_exp_mul_gaussianReal |m * a|).add
      (integrable_exp_mul_gaussianReal (-|m * a|))).const_mul (Real.exp (|m| * |ϕ x|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_of_lipschitz_one hlip).comp (by fun_prop)))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_le : m * ϕ (x + a * z) ≤ |m| * |ϕ x| + |m * a| * |z| := by
    refine (le_abs_self _).trans ?_; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_apply_le_of_lipschitz_one hlip x a z) (abs_nonneg m)
      ).trans_eq (by rw [mul_add, ← mul_assoc, ← abs_mul m a])
  have habs_exp : Real.exp (|m * a| * |z|) ≤ Real.exp (|m * a| * z) + Real.exp (-|m * a| * z) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-|m * a| * z)]
    · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|m * a| * z)]
  exact ((Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_add _ _)).trans
    (mul_le_mul_of_nonneg_left habs_exp (Real.exp_pos _).le)

/-- Nonnegativity and `1`-Lipschitz stability of `parisiCascade`: whenever `∀ i, m i ∈ Set.Icc 0 1`,
`parisiCascade β k m q` is nonnegative everywhere and `1`-Lipschitz in `x`. -/
theorem parisiCascade_nonneg_and_lipschitz (β : ℝ) {k : ℕ} {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hm : ∀ i, m i ∈ Set.Icc 0 1) :
    (∀ x, 0 ≤ parisiCascade β k m q x) ∧
      (∀ x y, |parisiCascade β k m q x - parisiCascade β k m q y| ≤ |x - y|) := by
  induction k with
  | zero => exact ⟨fun x ↦ Real.log_nonneg (Real.one_le_cosh x), abs_log_cosh_sub_le⟩
  | succ k ih =>
    obtain ⟨hnn, hlip⟩ := ih (m := fun i ↦ m i.succ) (q := fun i ↦ q i.succ) (fun i ↦ hm i.succ)
    set ϕ := parisiCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ)
    set a := β * √(q 1 - q 0)
    have hstep_nn (x : ℝ) : 0 ≤ parisiStep β (m 0) (q 1 - q 0) ϕ x := by
      by_cases hm0 : m 0 = 0
      · rw [hm0, parisiStep_zero]; exact integral_nonneg fun z ↦ hnn _
      · rw [parisiStep_of_ne_zero β hm0]
        exact (parisiLogMoment_const hm0 0).symm.trans_le (parisiLogMoment_mono_ae
          (lt_of_le_of_ne (hm 0).1 (Ne.symm hm0)) (ae_of_all _ fun z ↦ hnn _)
          (by simp) (integrable_exp_mul_of_lipschitz_one hlip (m 0) x a))
    have hstep_sub (x y : ℝ) :
        parisiStep β (m 0) (q 1 - q 0) ϕ x - parisiStep β (m 0) (q 1 - q 0) ϕ y ≤ |x - y| := by
      have hpt (z : ℝ) : ϕ (x + a * z) ≤ ϕ (y + a * z) + |x - y| := by
        have h1 := hlip (x + a * z) (y + a * z)
        rw [add_sub_add_right_eq_sub] at h1; linarith [le_abs_self (ϕ (x + a * z) - ϕ (y + a * z))]
      by_cases hm0 : m 0 = 0
      · rw [hm0, parisiStep_zero, parisiStep_zero]
        have hmono : ∫ z, ϕ (x + a * z) ∂gaussianReal 0 1 ≤
            ∫ z, (ϕ (y + a * z) + |x - y|) ∂gaussianReal 0 1 :=
          integral_mono (integrable_of_lipschitz_one hlip x a)
            ((integrable_of_lipschitz_one hlip y a).add (integrable_const _)) hpt
        rw [integral_add (integrable_of_lipschitz_one hlip y a) (integrable_const _),
          integral_const, probReal_univ, one_smul] at hmono; linarith
      · rw [parisiStep_of_ne_zero β hm0, parisiStep_of_ne_zero β hm0]
        have hintY := integrable_exp_mul_of_lipschitz_one hlip (m 0) y a
        have hintYc : Integrable (fun z ↦ Real.exp (m 0 * (ϕ (y + a * z) + |x - y|)))
            (gaussianReal 0 1) := by
          simpa only [mul_add, Real.exp_add] using hintY.mul_const (Real.exp (m 0 * |x - y|))
        have hmono := parisiLogMoment_mono_ae (lt_of_le_of_ne (hm 0).1 (Ne.symm hm0))
          (ae_of_all _ hpt) (integrable_exp_mul_of_lipschitz_one hlip (m 0) x a) hintYc
        rw [parisiLogMoment_add_const hm0 hintY |x - y|] at hmono; linarith
    exact ⟨hstep_nn, fun x y ↦ abs_sub_le_iff.mpr
      ⟨hstep_sub x y, by simpa [abs_sub_comm] using hstep_sub y x⟩⟩

private lemma sum_fin_succ_sub_castSucc {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
                 rw [ih (fun j ↦ f j.castSucc)]; simp [Fin.last]

/-- Nonemptiness of `parisiFunctionalValueSet β h`, guarding `sInf` in `parisiInf`. -/
theorem nonempty_parisiFunctionalValueSet (β h : ℝ) : (parisiFunctionalValueSet β h).Nonempty :=
  ⟨parisiDiscreteFunctional β h 2 ![0, 1] ![0, 0, 1],
    ⟨2, ![0, 1], ![0, 0, 1], isParisiStepParam_rs ⟨le_rfl, zero_le_one⟩, rfl⟩⟩

/-- Explicit uniform lower bound $\log 2 - \beta^2 / 4 \le \mathcal{P}_k(\beta, h; m, q)$ for
every admissible discrete Parisi trial `(m, q)`. -/
theorem log_two_sub_le_parisiDiscreteFunctional (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hmq : IsParisiStepParam m q) :
    Real.log 2 - β ^ 2 / 4 ≤ parisiDiscreteFunctional β h k m q := by
  obtain ⟨_, hm, hq, hq0, hq1⟩ := hmq
  have hcas : 0 ≤ parisiCascade β k m q h := (parisiCascade_nonneg_and_lipschitz β hm).1 h
  have hsum_le : ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) ≤ 1 := by
    calc ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2)
        ≤ ∑ i : Fin k, (q i.succ ^ 2 - q i.castSucc ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : 0 ≤ q i.castSucc := hq0 ▸ hq (Fin.zero_le _)
          have h2 : q i.castSucc ≤ q i.succ := hq (Fin.castSucc_le_succ i)
          have : 0 ≤ q i.succ ^ 2 - q i.castSucc ^ 2 := by nlinarith
          nlinarith [(hm i).2]
      _ = q (Fin.last k) ^ 2 - q 0 ^ 2 := sum_fin_succ_sub_castSucc (fun j ↦ q j ^ 2)
      _ = 1 := by rw [hq0, hq1]; norm_num
  rw [parisiDiscreteFunctional_def]; nlinarith [show 0 ≤ β ^ 2 / 4 by positivity]

/-- Lower boundedness of `parisiFunctionalValueSet β h`, guarding `sInf` in `parisiInf`. -/
theorem bddBelow_parisiFunctionalValueSet (β h : ℝ) : BddBelow (parisiFunctionalValueSet β h) :=
  ⟨Real.log 2 - β ^ 2 / 4, fun _ ⟨_, _, _, hmq, hv⟩ ↦
    hv ▸ log_two_sub_le_parisiDiscreteFunctional β h hmq⟩

/-- Explicit lower bound on the Parisi infimum: $\log 2 - \beta^2 / 4 \le \mathcal{P}(\beta, h)$. -/
theorem log_two_sub_le_parisiInf (β h : ℝ) : Real.log 2 - β ^ 2 / 4 ≤ parisiInf β h :=
  le_csInf (nonempty_parisiFunctionalValueSet β h) fun _ ⟨_, _, _, hmq, hv⟩ ↦
    hv ▸ log_two_sub_le_parisiDiscreteFunctional β h hmq

/-- Variational upper bound: `parisiInf β h` does not exceed any admissible discrete Parisi trial
value. -/
theorem parisiInf_le_parisiDiscreteFunctional (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hmq : IsParisiStepParam m q) :
    parisiInf β h ≤ parisiDiscreteFunctional β h k m q :=
  csInf_le (bddBelow_parisiFunctionalValueSet β h) ⟨k, m, q, hmq, rfl⟩

private lemma parisiStep_one_log_cosh (β : ℝ) {Δq : ℝ} (hΔq : 0 ≤ Δq) (x : ℝ) :
    parisiStep β 1 Δq (fun y ↦ Real.log (Real.cosh y)) x =
      Real.log (Real.cosh x) + β ^ 2 * Δq / 2 := by
  rw [parisiStep_of_ne_zero β one_ne_zero, parisiLogMoment_def, inv_one, one_mul]
  set a := β * √Δq
  have hcosh : (fun z ↦ Real.exp (1 * Real.log (Real.cosh (x + a * z)))) =
      fun z ↦ (Real.exp x / 2) * Real.exp (a * z) + (Real.exp (-x) / 2) * Real.exp ((-a) * z) :=
    funext fun z ↦ by
      rw [one_mul, Real.exp_log (Real.cosh_pos _), Real.cosh_eq, Real.exp_add, neg_add,
        Real.exp_add, neg_mul]; ring
  have hmgf (t : ℝ) : (∫ z, Real.exp (t * z) ∂gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  rw [hcosh, integral_add ((integrable_exp_mul_gaussianReal a).const_mul _)
    ((integrable_exp_mul_gaussianReal (-a)).const_mul _), integral_const_mul, integral_const_mul,
    hmgf a, hmgf (-a), neg_sq, show Real.exp x / 2 * Real.exp (a ^ 2 / 2) +
      Real.exp (-x) / 2 * Real.exp (a ^ 2 / 2) = Real.cosh x * Real.exp (a ^ 2 / 2) by
      rw [Real.cosh_eq]; ring, Real.log_mul (Real.cosh_pos x).ne' (Real.exp_ne_zero _),
    Real.log_exp, mul_pow, Real.sq_sqrt hΔq]

/-- **Exact replica-symmetric recovery**: evaluating the 2-step discrete Parisi functional at
`m = ![0, 1]` and `q = ![0, q₀, 1]` for `q₀ ∈ Set.Icc 0 1` reproduces
`ProbabilityTheory.skReplicaSymmetricPressure β h q₀`. -/
theorem parisiDiscreteFunctional_rs (β h : ℝ) {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Icc 0 1) :
    parisiDiscreteFunctional β h 2 ![0, 1] ![0, q₀, 1] = skReplicaSymmetricPressure β h q₀ := by
  have hstep1 (x : ℝ) : parisiCascade β 1 (fun i ↦ (![0, 1] : Fin 2 → ℝ) i.succ)
      (fun i ↦ (![0, q₀, 1] : Fin 3 → ℝ) i.succ) x =
      Real.log (Real.cosh x) + β ^ 2 * (1 - q₀) / 2 :=
    parisiStep_one_log_cosh β (sub_nonneg.mpr hq₀.2) x
  have hcas : parisiCascade β 2 ![0, 1] ![0, q₀, 1] h =
      (∫ z, Real.log (Real.cosh (β * √q₀ * z + h)) ∂gaussianReal 0 1) + β ^ 2 * (1 - q₀) / 2 := by
    rw [parisiCascade_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, parisiStep_zero, hstep1]
    have hcomm : (fun z ↦ Real.log (Real.cosh (h + β * √q₀ * z))) =
        fun z ↦ Real.log (Real.cosh (β * √q₀ * z + h)) := funext fun z ↦ by rw [add_comm]
    rw [integral_add (hcomm ▸ integrable_log_cosh_gaussianReal β h q₀) (integrable_const _),
      hcomm, integral_const, probReal_univ, one_smul]
  rw [parisiDiscreteFunctional_def, hcas, skReplicaSymmetricPressure_def, Fin.sum_univ_two]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two, Fin.castSucc_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; ring

/-- The Parisi infimum is bounded above by `skReplicaSymmetricPressure β h q₀` for every
`q₀ ∈ Set.Icc 0 1`. -/
theorem parisiInf_le_skReplicaSymmetricPressure (β h : ℝ) {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Icc 0 1) :
    parisiInf β h ≤ skReplicaSymmetricPressure β h q₀ :=
  parisiDiscreteFunctional_rs β h hq₀ ▸
    parisiInf_le_parisiDiscreteFunctional β h (isParisiStepParam_rs hq₀)

/-- The Parisi infimum is bounded above by the annealed SK pressure
$\log(2\cosh h) + \beta^2 / 4$. -/
theorem parisiInf_le_annealed (β h : ℝ) :
    parisiInf β h ≤ Real.log (2 * Real.cosh h) + β ^ 2 / 4 := by
  simpa only [skReplicaSymmetricPressure_zero_overlap] using
    parisiInf_le_skReplicaSymmetricPressure β h (q₀ := 0) ⟨le_rfl, zero_le_one⟩

end ParisiFunctional

/-! ### Base cases (under standard Lean axioms) and annealed upper bound -/

section BaseCases

/-- **Base case 1 (infinite temperature, finite volume)**: for every `0 < N` and `h : ℝ`,
`skQuenchedFreeEnergy N 0 h = Real.log (2 * Real.cosh h)`. -/
theorem skQuenchedFreeEnergy_zero_temp {N : ℕ} (hN : 0 < N) (h : ℝ) :
    skQuenchedFreeEnergy N 0 h = Real.log (2 * Real.cosh h) := by
  rw [skQuenchedFreeEnergy_def]; simp_rw [skPartition_zero_temp]
  rw [integral_const, probReal_univ, one_smul, Real.log_pow,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- **Base case 1 (infinite temperature, Parisi infimum)**: at $\beta = 0$, the Parisi infimum
equals $\log(2\cosh h)$ for every external field `h : ℝ`. -/
@[simp, grind =] theorem parisiInf_zero_temp (h : ℝ) :
    parisiInf 0 h = Real.log (2 * Real.cosh h) := by
  rw [parisiInf_def, show parisiFunctionalValueSet 0 h = {Real.log (2 * Real.cosh h)} by
    ext v; simp only [mem_parisiFunctionalValueSet_iff, parisiDiscreteFunctional_zero_temp,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, hv⟩ ↦ hv.symm, fun hv ↦
      ⟨2, ![0, 1], ![0, 0, 1], isParisiStepParam_rs ⟨le_rfl, zero_le_one⟩, hv.symm⟩⟩,
    csInf_singleton]

/-- **Base case 1 (Parisi formula at $\beta = 0$)**: the quenched SK free energy converges in Lean
with standard axioms to `parisiInf 0 h` at infinite temperature for every `h : ℝ`. -/
theorem tendsto_skQuenchedFreeEnergy_zero_temp (h : ℝ) :
    Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N 0 h) atTop (𝓝 (parisiInf 0 h)) := by
  rw [parisiInf_zero_temp]
  exact tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with N hN
                                      exact (skQuenchedFreeEnergy_zero_temp hN h).symm)

/-- **Base case 2 (unit volume `N = 1`)**: for arbitrary `β, h : ℝ`,
`skQuenchedFreeEnergy 1 β h = Real.log (2 * Real.cosh h)`. -/
theorem skQuenchedFreeEnergy_one (β h : ℝ) :
    skQuenchedFreeEnergy 1 β h = Real.log (2 * Real.cosh h) := by
  have hH (g : Fin 1 × Fin 1 → ℝ) (σ : Fin 1 → Bool) :
      skHamiltonian g σ = (Real.sqrt 2)⁻¹ * g (0, 0) := by
    rw [skHamiltonian_def, Fintype.sum_prod_type]; simp [mul_assoc, ← sq, isingSpin_sq]
  have hlog (g : Fin 1 × Fin 1 → ℝ) : Real.log (skPartition 1 β h g) =
      β * (Real.sqrt 2)⁻¹ * g (0, 0) + Real.log (2 * Real.cosh h) := by
    rw [show skPartition 1 β h g = Real.exp (β * (Real.sqrt 2)⁻¹ * g (0, 0)) * (2 * Real.cosh h)
      by rw [skPartition_def]; simp_rw [hH, Real.exp_add, ← Finset.mul_sum, mul_assoc]
         congr 1; simpa [pow_one] using sum_exp_field_eq_two_cosh_pow 1 h,
      Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  rw [skQuenchedFreeEnergy_def, Nat.cast_one, inv_one, one_mul]; simp_rw [hlog]
  rw [integral_add (((memLp_eval_two_skCoupling 1 (0, 0)).integrable one_le_two).const_mul _)
    (integrable_const _), integral_const_mul, integral_eval_skCoupling 1 (0, 0), mul_zero,
    zero_add, integral_const, probReal_univ, one_smul]

/-- **Base case 3 (exact finite-volume annealed Jensen upper bound)**: for every `0 < N` and
arbitrary `β, h : ℝ`, `skQuenchedFreeEnergy N β h ≤ Real.log (2 * Real.cosh h) + β ^ 2 / 4`. -/
theorem skQuenchedFreeEnergy_le_annealed {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    skQuenchedFreeEnergy N β h ≤ Real.log (2 * Real.cosh h) + β ^ 2 / 4 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c (σ : Fin N → Bool) (p : Fin N × Fin N) : ℝ :=
    β * (Real.sqrt (2 * (N : ℝ)))⁻¹ * isingSpin (σ p.1) * isingSpin (σ p.2)
  have hterm_eq (σ : Fin N → Bool) (g : Fin N × Fin N → ℝ) :
      Real.exp (β * skHamiltonian g σ) = ∏ p : Fin N × Fin N, Real.exp (c σ p * g p) := by
    rw [skHamiltonian_def, ← mul_assoc, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ ↦ by dsimp only [c]; congr 1; ring
  have hterm_int (σ : Fin N → Bool) :
      Integrable (fun g ↦ Real.exp (β * skHamiltonian g σ)) (skCouplingMeasure N) := by
    simp_rw [hterm_eq σ, skCouplingMeasure_def]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _
  have hterm_val (σ : Fin N → Bool) :
      (∫ g, Real.exp (β * skHamiltonian g σ) ∂skCouplingMeasure N) =
        Real.exp ((N : ℝ) * β ^ 2 / 4) := by
    simp_rw [hterm_eq σ, skCouplingMeasure_def]
    rw [integral_fintype_prod_eq_prod (f := fun p x ↦ Real.exp (c σ p * x))]
    have hfac (p : Fin N × Fin N) :
        (∫ x, Real.exp (c σ p * x) ∂gaussianReal 0 1) = Real.exp (β ^ 2 / (4 * (N : ℝ))) := by
      rw [show (∫ x, Real.exp (c σ p * x) ∂gaussianReal 0 1) = Real.exp (c σ p ^ 2 / 2) by
        simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c σ p)]
      congr 1; dsimp only [c]
      rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), isingSpin_sq,
        isingSpin_sq]; field_simp [hNpos.ne']; ring
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Real.exp_natCast_mul]; congr 1; push_cast; field_simp [hNpos.ne']
  have hsplit : skPartition N β h = fun g ↦ ∑ σ : Fin N → Bool,
      Real.exp (h * ∑ i : Fin N, isingSpin (σ i)) * Real.exp (β * skHamiltonian g σ) :=
    funext fun g ↦ by
      rw [skPartition_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm, Real.exp_add]
  have hpart_val : (∫ g, skPartition N β h g ∂skCouplingMeasure N) =
      (2 * Real.cosh h) ^ N * Real.exp ((N : ℝ) * β ^ 2 / 4) := by
    rw [hsplit, integral_finsetSum _ fun σ _ ↦ (hterm_int σ).const_mul _]
    simp_rw [integral_const_mul, hterm_val, ← Finset.sum_mul, sum_exp_field_eq_two_cosh_pow]
  have hjensen : Real.exp (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N) ≤
      ∫ g, skPartition N β h g ∂skCouplingMeasure N := by
    have hpart_int : Integrable (skPartition N β h) (skCouplingMeasure N) :=
      hsplit ▸ integrable_finsetSum _ fun σ _ ↦ (hterm_int σ).const_mul _
    simpa only [Function.comp_def, Real.exp_log (skPartition_pos N β h _)] using
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) (integrable_log_skPartition N β h)
        (by simpa only [Function.comp_def, Real.exp_log (skPartition_pos N β h _)] using hpart_int)
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, hpart_val, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp] at hlog
  rw [skQuenchedFreeEnergy_def]
  exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le)).trans_eq (by
    field_simp [hNpos.ne'])

end BaseCases

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Uniform low-temperature lower bound on the zero-field replica-symmetric pressure**: for
every `0 < β` and `q ∈ Set.Icc 0 1`,
$\beta \sqrt{2 / \pi} - 2 / \pi \le \mathcal{P}_{\mathrm{RS}}(\beta, 0, q)$. -/
theorem skReplicaSymmetricPressure_zero_field_ge {β : ℝ} (hβ : 0 < β) {q : ℝ}
    (hq : q ∈ Set.Icc 0 1) :
    β * Real.sqrt (2 / Real.pi) - 2 / Real.pi ≤ skReplicaSymmetricPressure β 0 q := by
  have hpt (z : ℝ) : |β * √q * z| ≤ Real.log 2 + Real.log (Real.cosh (β * √q * z)) := by
    rw [← Real.log_mul two_ne_zero (Real.cosh_pos _).ne']
    refine (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ?_)
    rw [Real.cosh_eq]; rcases le_or_gt 0 (β * √q * z) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(β * √q * z))]
    · rw [abs_of_neg h]; linarith [Real.exp_pos (β * √q * z)]
  have habs_eq : (fun z : ℝ ↦ |β * √q * z|) = fun z ↦ (β * √q) * |z| :=
    funext fun z ↦ by rw [abs_mul, abs_of_nonneg (mul_nonneg hβ.le (Real.sqrt_nonneg q))]
  have hmono : ∫ z, |β * √q * z| ∂gaussianReal 0 1 ≤
      ∫ z, (Real.log 2 + Real.log (Real.cosh (β * √q * z))) ∂gaussianReal 0 1 :=
    integral_mono (habs_eq ▸ (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
      ((integrable_const _).add (by simpa using integrable_log_cosh_gaussianReal β 0 q)) hpt
  rw [integral_add (integrable_const _) (by simpa using integrable_log_cosh_gaussianReal β 0 q),
    integral_const, probReal_univ, one_smul, habs_eq, integral_const_mul,
    TauCeti.Probability.integral_abs_gaussianReal 1, NNReal.coe_one, mul_one] at hmono
  rw [skReplicaSymmetricPressure_def]; simp only [add_zero]
  have hq_le : q ≤ √q := (Real.mul_self_sqrt hq.1).symm.trans_le
    (by nlinarith [Real.sqrt_nonneg q, Real.sqrt_le_one.mpr hq.2])
  have hq_sq : (1 - √q) ^ 2 ≤ (1 - q) ^ 2 := by
    nlinarith [Real.sqrt_nonneg q, Real.sqrt_le_one.mpr hq.2]
  nlinarith [sq_nonneg (β / 2 * (1 - √q) - Real.sqrt (2 / Real.pi)),
    Real.sq_sqrt (show 0 ≤ 2 / Real.pi by positivity), show 0 ≤ β ^ 2 / 4 by positivity]

private lemma integral_exp_mul_abs_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    (∫ z, Real.exp (c * |z|) ∂gaussianReal 0 1) = Real.exp (c ^ 2 / 2) *
      (1 + Real.sqrt (2 / Real.pi) * ∫ u in (0 : ℝ)..c, Real.exp (-(u ^ 2 / 2))) := by
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, integral_const_mul]
  have hfold : (∫ z : ℝ, Real.exp (-(z ^ 2 / 2)) * Real.exp (c * |z|)) =
      2 * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-(z ^ 2 / 2) + c * z) := by
    rw [show (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)) * Real.exp (c * |z|)) =
        fun z ↦ (fun y ↦ Real.exp (-(y ^ 2 / 2) + c * y)) |z| by ext z; simp [Real.exp_add]]
    exact integral_comp_abs (f := fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2) + c * y))
  have hshift : (∫ z in Set.Ioi (0 : ℝ), Real.exp (-(z ^ 2 / 2) + c * z)) =
      Real.exp (c ^ 2 / 2) * ∫ u in Set.Ioi (-c), Real.exp (-(u ^ 2 / 2)) := by
    simp_rw [show ∀ z : ℝ, Real.exp (-(z ^ 2 / 2) + c * z) =
        Real.exp (c ^ 2 / 2) * Real.exp (-((z - c) ^ 2 / 2)) by
      intro z; rw [← Real.exp_add]; congr 1; ring, integral_const_mul]; congr 1
    rw [← show (fun z : ℝ ↦ z - c) ⁻¹' Set.Ioi (-c) = Set.Ioi 0 by ext z; simp [sub_eq_add_neg]]
    exact (measurePreserving_sub_right volume c).setIntegral_preimage_emb
      (MeasurableEquiv.subRight c).measurableEmbedding (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) _
  have hint_gauss : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) := by
    simpa [neg_div, div_eq_inv_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)
  have hunion : Set.Ioi (-c) = Set.Ioc (-c) 0 ∪ Set.Ioi 0 := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hu ↦ (le_or_gt u 0).imp (⟨hu, ·⟩) id, fun h ↦ h.elim (·.1) fun hu ↦ by linarith⟩
  have hpos_half : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2 / 2))) =
      Real.sqrt (2 * Real.pi) / 2 := by
    have hfull : (∫ u : ℝ, Real.exp (-(u ^ 2 / 2))) = Real.sqrt (2 * Real.pi) := by
      rw [show (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) = fun u ↦ Real.exp (-2⁻¹ * u ^ 2) by
        ext u; congr 1; ring, integral_gaussian (2⁻¹ : ℝ)]; congr 1; field_simp
    have hcomp := integral_comp_abs (f := fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
    simp_rw [sq_abs] at hcomp; linarith
  have hneg_seg : (∫ u in Set.Ioc (-c) 0, Real.exp (-(u ^ 2 / 2))) =
      ∫ u in (0 : ℝ)..c, Real.exp (-(u ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hc)]
    have h := intervalIntegral.integral_comp_neg (a := -c) (b := 0)
      (f := fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
    simp_rw [neg_sq] at h; simpa only [neg_zero, neg_neg] using h
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
    have hprod : Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi) = 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 by field_simp [Real.pi_pos.ne'],
        Real.sqrt_sq two_pos.le]
    field_simp [hsqrt.ne']; linarith
  rw [hfold, hshift, hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint_gauss.integrableOn hint_gauss.integrableOn, hpos_half, hneg_seg, ← hconst]
  field_simp [hsqrt.ne']; ring

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv (x : ℝ) : HasDerivAt g (-1 + x + Real.exp (-x)) x :=
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_neg x).exp).congr_deriv (by ring)
  have hle : g 0 ≤ g t := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by rw [(hderiv x).deriv]; linarith [Real.add_one_le_exp (-x)]) (by simp) ht ht
  norm_num [g] at hle; linarith

private lemma log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hderiv {t : ℝ} (ht : 0 ≤ t) : HasDerivAt f (t ^ 3 / (1 + t)) t := by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log h1t
    exact ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).sub hl).congr_deriv (by field_simp [h1t]; ring)
  have hle : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
                   rw [(hderiv ht0).deriv]; positivity) (by simp) hx hx
  norm_num [f] at hle; linarith

private lemma integral_exp_neg_sq_div_two_half_le :
    (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-(u ^ 2 / 2))) ≤ 1843 / 3840 := by
  have hcp : Continuous fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 8 := by fun_prop
  have hmono : (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-(u ^ 2 / 2))) ≤
      ∫ u in (0 : ℝ)..(1 / 2), (1 - u ^ 2 / 2 + u ^ 4 / 8) :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))).intervalIntegrable _ _)
      (hcp.intervalIntegrable _ _) fun u _ ↦ by
        linarith [exp_neg_le_quad (t := u ^ 2 / 2) (by positivity),
          show (u ^ 2 / 2) ^ 2 / 2 = u ^ 4 / 8 by ring]
  have hderiv (u : ℝ) :
      HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40) (1 - u ^ 2 / 2 + u ^ 4 / 8) u :=
    (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 40)).congr_deriv (by ring)
  have hpoly := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1 / 2)
    (fun u _ ↦ hderiv u) (hcp.intervalIntegrable _ _)
  linarith [show (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 + (1 / 2) ^ 5 / 40 -
    (0 - 0 ^ 3 / 6 + 0 ^ 5 / 40) = 1843 / 3840 by norm_num]

private lemma parisiDiscreteFunctional_one_step_low_temp_lt :
    parisiDiscreteFunctional 100 0 1 ![1 / 200] ![0, 1] < 78.9 := by
  rw [show parisiDiscreteFunctional 100 0 1 ![1 / 200] ![0, 1] = Real.log 2 + 200 *
      Real.log (∫ z, Real.exp ((1 / 200) * Real.log (Real.cosh (100 * z))) ∂gaussianReal 0 1) -
      25 / 2 by
    rw [parisiDiscreteFunctional_def, parisiCascade_succ, parisiStep_of_ne_zero 100 (by norm_num),
      parisiLogMoment_def]
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, parisiCascade_zero, sub_zero, Real.sqrt_one,
      mul_one, zero_add]; norm_num]
  have hint_lhs : Integrable (fun z ↦ Real.exp ((1 / 200) * Real.log (Real.cosh (100 * z))))
      (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_of_lipschitz_one abs_log_cosh_sub_le (1 / 200) 0 100
  have hint_rhs : Integrable (fun z ↦ Real.exp ((1 / 2) * |z|)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_of_lipschitz_one (ϕ := fun t : ℝ ↦ |t|)
      abs_abs_sub_abs_le_abs_sub (1 / 2) 0 1
  have hpt (z : ℝ) :
      Real.exp ((1 / 200) * Real.log (Real.cosh (100 * z))) ≤ Real.exp ((1 / 2) * |z|) := by
    refine Real.exp_le_exp.mpr ?_
    have hcosh : Real.cosh (100 * z) ≤ Real.exp (100 * |z|) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show 100 * z ≤ 100 * |z| by nlinarith [le_abs_self z]),
        Real.exp_le_exp.mpr (show -(100 * z) ≤ 100 * |z| by nlinarith [neg_le_abs z])]
    have hlog := Real.log_le_log (Real.cosh_pos _) hcosh; rw [Real.log_exp] at hlog; linarith
  set I : ℝ := ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-(u ^ 2 / 2))
  set X : ℝ := Real.sqrt (2 / Real.pi) * I
  have hint_le : (∫ z, Real.exp ((1 / 200) * Real.log (Real.cosh (100 * z))) ∂gaussianReal 0 1) ≤
      Real.exp (1 / 8) * (1 + X) := by
    have h := integral_mono hint_lhs hint_rhs hpt
    rw [integral_exp_mul_abs_gaussianReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    rwa [show ((1 / 2 : ℝ) ^ 2 / 2) = 1 / 8 by norm_num] at h
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hX_nn : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) hI_nn
  have hsqrt_lt : Real.sqrt (2 / Real.pi) < 7981 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d2]
  have hX_le : X ≤ 3831 / 10000 := by
    linarith [mul_le_mul hsqrt_lt.le integral_exp_neg_sq_div_two_half_le hI_nn (by norm_num)]
  have hlog_X : Real.log (1 + X) ≤ 3285 / 10000 := by
    linarith [log_one_add_le_cubic hX_nn, show X - X ^ 2 / 2 + X ^ 3 / 3 ≤ 3285 / 10000 by
      nlinarith [sq_nonneg X]]
  have hlog_int : Real.log (∫ z, Real.exp ((1 / 200) * Real.log (Real.cosh (100 * z)))
      ∂gaussianReal 0 1) ≤ 1 / 8 + Real.log (1 + X) := by
    have h := Real.log_le_log (mgf_pos hint_lhs) hint_le
    rwa [Real.log_mul (Real.exp_ne_zero _) (by linarith), Real.log_exp] at h
  linarith [Real.log_two_lt_d9]

private lemma rs_low_temp_gt {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    78.96 < skReplicaSymmetricPressure 100 0 q := by
  have hsqrt_gt : 796 / 1000 < Real.sqrt (2 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_d2]
  have hdiv_lt : 2 / Real.pi < 637 / 1000 := by
    rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d2]
  linarith [skReplicaSymmetricPressure_zero_field_ge (by norm_num : (0 : ℝ) < 100) hq]

private lemma isParisiStepParam_one_step_low_temp :
    IsParisiStepParam (![1 / 200] : Fin 1 → ℝ) (![0, 1] : Fin 2 → ℝ) :=
  ⟨fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
   fun i ↦ by fin_cases i; norm_num,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl⟩

/-- **Sharpness counterexample 1 (1-RSB beats every RS trial at low temperature)**: at
$\beta = 100, h = 0$, the admissible 1-step Parisi trial `m = ![1 / 200]`, `q = ![0, 1]` is
strictly smaller than `skReplicaSymmetricPressure 100 0 q` for every `q ∈ Set.Icc 0 1`. -/
theorem parisiDiscreteFunctional_one_step_lt_rs_low_temp :
    ∀ q ∈ Set.Icc 0 1,
      parisiDiscreteFunctional 100 0 1 ![1 / 200] ![0, 1] <
        skReplicaSymmetricPressure 100 0 q := fun _ hq ↦ by
  linarith [parisiDiscreteFunctional_one_step_low_temp_lt, rs_low_temp_gt hq]

/-- **Sharpness counterexample 1 (strict replica symmetry breaking for `parisiInf`)**: at
$\beta = 100, h = 0$, `parisiInf 100 0` is strictly smaller than
`skReplicaSymmetricPressure 100 0 q` for every `q ∈ Set.Icc 0 1`. -/
theorem parisiInf_lt_skReplicaSymmetricPressure_low_temp :
    ∀ q ∈ Set.Icc 0 1, parisiInf 100 0 < skReplicaSymmetricPressure 100 0 q := fun q hq ↦
  lt_of_le_of_lt (parisiInf_le_parisiDiscreteFunctional 100 0 isParisiStepParam_one_step_low_temp)
    (parisiDiscreteFunctional_one_step_lt_rs_low_temp q hq)

/-- **Sharpness counterexample 1 (strict separation from the RS infimum)**: at $\beta = 100, h = 0$,
`parisiInf 100 0` is strictly below `sInf (skReplicaSymmetricPressure 100 0 '' Set.Icc 0 1)`. -/
theorem parisiInf_lt_sInf_skReplicaSymmetricPressure_low_temp :
    parisiInf 100 0 < sInf (skReplicaSymmetricPressure 100 0 '' Set.Icc 0 1) := by
  have hupper := lt_of_le_of_lt (parisiInf_le_parisiDiscreteFunctional 100 0
    isParisiStepParam_one_step_low_temp) parisiDiscreteFunctional_one_step_low_temp_lt
  have hlower : 78.96 ≤ sInf (skReplicaSymmetricPressure 100 0 '' Set.Icc 0 1) :=
    le_csInf ⟨skReplicaSymmetricPressure 100 0 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      fun _ ⟨_, hq, hv⟩ ↦ hv ▸ (rs_low_temp_gt hq).le
  linarith

/-- **Sharpness counterexample 2 (upper endpoint admissibility sharpness)**: for every `β ≠ 0`
and `h : ℝ`, dropping `q (Fin.last k) = 1` from `IsParisiStepParam` yields a monotone 1-step
parameter pair `(m, q)` with `m i ∈ [0, 1]` and `q 0 = 0` whose Parisi functional value lies
strictly below `parisiInf β h`. -/
theorem exists_nonAdmissible_parisiDiscreteFunctional_lt_parisiInf (β h : ℝ) (hβ : β ≠ 0) :
    ∃ (m : Fin 1 → ℝ) (q : Fin 2 → ℝ),
      Monotone m ∧ (∀ i, m i ∈ Set.Icc 0 1) ∧ Monotone q ∧ q 0 = 0 ∧
        ¬ IsParisiStepParam m q ∧ parisiDiscreteFunctional β h 1 m q < parisiInf β h := by
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hlc : 0 ≤ Real.log (Real.cosh h) := Real.log_nonneg (Real.one_le_cosh h)
  set R : ℝ := 3 + 4 * Real.log (Real.cosh h) / β ^ 2
  have hR3 : 3 ≤ R := by linarith [show 0 ≤ 4 * Real.log (Real.cosh h) / β ^ 2 by positivity]
  refine ⟨![1], ![0, R], fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    fun i ↦ by fin_cases i; exact ⟨zero_le_one, le_rfl⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; linarith,
    rfl, fun hadm ↦ by have hR1 : R = 1 := hadm.2.2.2.2; linarith, ?_⟩
  have hval : parisiDiscreteFunctional β h 1 ![1] ![0, R] =
      Real.log 2 + Real.log (Real.cosh h) + β ^ 2 * R / 2 - β ^ 2 / 4 * R ^ 2 := by
    rw [parisiDiscreteFunctional_def, parisiCascade_succ]
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, zero_pow two_ne_zero, one_mul]
    change Real.log 2 + parisiStep β 1 R (fun y ↦ Real.log (Real.cosh y)) h - β ^ 2 / 4 * R ^ 2 = _
    rw [parisiStep_one_log_cosh β (by linarith)]; ring
  refine lt_of_lt_of_le (by
    rw [hval]
    have hmul := mul_le_mul_of_nonneg_left (show R - 1 ≤ R ^ 2 - 2 * R - 1 by nlinarith)
      (show 0 ≤ β ^ 2 / 4 by positivity)
    have heval : β ^ 2 / 4 * (R - 1) = β ^ 2 / 2 + Real.log (Real.cosh h) := by
      dsimp only [R]; field_simp [hβ2.ne']; ring
    nlinarith) (log_two_sub_le_parisiInf β h)

end SharpnessCounterexamples

end ProbabilityTheory
