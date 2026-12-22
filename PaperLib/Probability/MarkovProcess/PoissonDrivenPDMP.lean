module

public import PaperLib.Probability.MarkovProcess.PiecewiseDeterministic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Rate Poisson-Driven Piecewise-Deterministic Markov Processes

This module constructs canonical constant-rate homogeneous Poisson-driven Piecewise-Deterministic
Markov Processes (PDMPs) on a measurable state space $(E, \mathcal{F}_E)$ with mark space
$(M, \mathcal{F}_M)$, deterministic forward flow $\Phi \colon \mathbb{R} \to E \to E$, and
post-jump update map $\psi \colon E \to M \to E$. Starting from an initial distribution $\rho_0$
on $E$, for $\mu > 0$ the inter-jump waiting times are i.i.d. $\mathrm{Exp}(\mu)$ paired with
independent marks from a probability measure $\nu$ on $M$; for $\mu \le 0$, the canonical product
measure uses the deterministic unit waiting-time fallback $\delta_1$ so that it remains a
probability measure for every $\mu \in \mathbb{R}$.

## Main declarations

- `ProbabilityTheory.PoissonPDMPSample`, `ProbabilityTheory.poissonPDMPMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_poissonPDMPMeasure`,
  `ProbabilityTheory.measurePreserving_fst_poissonPDMPMeasure`: sample space and product measure.
- `ProbabilityTheory.poissonPDMPJumpTime`,
  `ProbabilityTheory.ae_strictMono_and_tendsto_poissonPDMPJumpTime`,
  `ProbabilityTheory.ae_poissonPDMPJumpTime_succ_ne`,
  `ProbabilityTheory.ae_poissonPDMPJumpTime_ne`: cumulative jump times, non-explosion, and
  fixed-time avoidance.
- `ProbabilityTheory.poissonPDMPCount`, `ProbabilityTheory.poissonPDMPCount_eq_pdmpIntervalIndex`,
  `ProbabilityTheory.measurable_poissonPDMPCount`,
  `ProbabilityTheory.measurable_poissonPDMPCount_uncurry`,
  `ProbabilityTheory.integral_poissonPDMPCount`, `ProbabilityTheory.lintegral_poissonPDMPCount`:
  jump count $N_t$, joint measurability, and expected jump count $\mu t$.
- `ProbabilityTheory.poissonPDMPPostJump`, `ProbabilityTheory.poissonPDMPTrajectory`,
  `ProbabilityTheory.measurable_poissonPDMPTrajectory`,
  `ProbabilityTheory.measurable_poissonPDMPTrajectory_uncurry`,
  `ProbabilityTheory.ae_poissonPDMPPostJump_mem`,
  `ProbabilityTheory.ae_poissonPDMPTrajectory_mem`: post-jump skeleton $Y_k$, continuous-time
  trajectory $X_t$, joint measurability, and almost-sure forward invariance.
- `ProbabilityTheory.poissonPDMPTrajectory_pathwise_decomp`: pathwise FTC decomposition of
  $f(X_t) - f(X_0)$ into drift integral plus finite jump sum.
- `ProbabilityTheory.poissonPDMPPrefix`, `ProbabilityTheory.poissonPDMPPrefixJumpTime`,
  `ProbabilityTheory.poissonPDMPPrefixPostJump`, `ProbabilityTheory.map_poissonPDMPPrefix_step`,
  `ProbabilityTheory.integral_poissonPDMPPrefix_step`: finite-prefix independence splitting.

## References

* Renato Vizuete, Paolo Frasca, Elena Panteley, *SIS epidemics on open networks: A
  replacement-based approximation*, arXiv:2403.16727 (2024) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

public section

namespace ProbabilityTheory

universe u v

section PathwiseDefs

variable {E : Type u} {M : Type v}

/-- Canonical sample space $E \times (\mathbb{N} \to \mathbb{R}_{\ge 0} \times M)$ for a
constant-rate Poisson-driven PDMP storing initial state and waiting-time/mark pairs. -/
abbrev PoissonPDMPSample (E : Type u) (M : Type v) : Type (max u v) := E × (ℕ → ℝ≥0 × M)

/-- Cumulative jump time $T_k(\omega) = \sum_{j=0}^{k-1} \tau_j(\omega)$. -/
def poissonPDMPJumpTime (ω : PoissonPDMPSample E M) (k : ℕ) : ℝ :=
  (TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0 × M) ↦ (w n).1) k ω.2 : ℝ)

/-- Definitional expansion of `poissonPDMPJumpTime`. -/
theorem poissonPDMPJumpTime_def (ω : PoissonPDMPSample E M) (k : ℕ) :
    poissonPDMPJumpTime ω k =
      (TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0 × M) ↦ (w n).1) k ω.2 : ℝ) := by
  unfold poissonPDMPJumpTime; rfl

@[simp]
theorem poissonPDMPJumpTime_zero (ω : PoissonPDMPSample E M) : poissonPDMPJumpTime ω 0 = 0 := by
  simp [poissonPDMPJumpTime_def, TauCeti.Probability.arrival_zero]

/-- One-step recursion $T_{k+1}(\omega) = T_k(\omega) + \tau_k(\omega)$. -/
theorem poissonPDMPJumpTime_succ (ω : PoissonPDMPSample E M) (k : ℕ) :
    poissonPDMPJumpTime ω (k + 1) = poissonPDMPJumpTime ω k + ((ω.2 k).1 : ℝ) := by
  simp [poissonPDMPJumpTime_def, TauCeti.Probability.arrival_succ, NNReal.coe_add]

/-- Non-negativity $0 \le T_k(\omega)$ of every cumulative jump time. -/
theorem poissonPDMPJumpTime_nonneg (ω : PoissonPDMPSample E M) (k : ℕ) :
    0 ≤ poissonPDMPJumpTime ω k := by rw [poissonPDMPJumpTime_def]; exact NNReal.coe_nonneg _

/-- Monotonicity of the cumulative jump-time sequence $k \mapsto T_k(\omega)$. -/
theorem monotone_poissonPDMPJumpTime (ω : PoissonPDMPSample E M) :
    Monotone (poissonPDMPJumpTime ω) := fun _ _ hab ↦ by
  rw [poissonPDMPJumpTime_def, poissonPDMPJumpTime_def]
  exact NNReal.coe_le_coe.mpr
    (TauCeti.Probability.monotone_arrival (T := fun n (w : ℕ → ℝ≥0 × M) ↦ (w n).1) ω.2 hab)

/-- Number of jumps $N_t(\omega)$ occurring in $[0, t]$ (and $0$ for $t < 0$). -/
noncomputable def poissonPDMPCount (ω : PoissonPDMPSample E M) (t : ℝ) : ℕ :=
  if 0 ≤ t then
    TauCeti.Probability.renewalCountNat (fun n (w : ℕ → ℝ≥0 × M) ↦ (w n).1) t.toNNReal ω.2
  else 0

/-- Definitional expansion of `poissonPDMPCount`. -/
theorem poissonPDMPCount_def (ω : PoissonPDMPSample E M) (t : ℝ) :
    poissonPDMPCount ω t =
      if 0 ≤ t then
        TauCeti.Probability.renewalCountNat (fun n (w : ℕ → ℝ≥0 × M) ↦ (w n).1) t.toNNReal ω.2
      else 0 := by unfold poissonPDMPCount; rfl

private lemma tendsto_arrival_of_tendsto_jumpTime {ω : PoissonPDMPSample E M}
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) :
    Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (w : ℕ → ℝ≥0 × M) ↦ (w k).1) n ω.2)
      atTop atTop := NNReal.tendsto_coe_atTop.mp htend

/-- On any non-exploding sample path, `poissonPDMPCount ω t` brackets $t \ge 0$ inside
$[T_{N_t(\omega)}(\omega), T_{N_t(\omega)+1}(\omega))$. -/
theorem poissonPDMPCount_spec {ω : PoissonPDMPSample E M}
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    poissonPDMPJumpTime ω (poissonPDMPCount ω t) ≤ t ∧
      t < poissonPDMPJumpTime ω (poissonPDMPCount ω t + 1) := by
  have harr := tendsto_arrival_of_tendsto_jumpTime htend
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  rw [poissonPDMPCount_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
  exact ⟨(NNReal.coe_le_coe.mpr (TauCeti.Probability.arrival_renewalCountNat_le harr _)).trans_eq
      hcoe,
    hcoe.symm.trans_lt (NNReal.coe_lt_coe.mpr
      (TauCeti.Probability.lt_arrival_renewalCountNat_succ harr _))⟩

/-- Whenever $T_k(\omega) \le t < T_{k+1}(\omega)$ on a non-exploding path, $N_t(\omega) = k$. -/
theorem poissonPDMPCount_eq_of_mem_Ico {ω : PoissonPDMPSample E M}
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) {k : ℕ} {t : ℝ}
    (ht1 : poissonPDMPJumpTime ω k ≤ t) (ht2 : t < poissonPDMPJumpTime ω (k + 1)) :
    poissonPDMPCount ω t = k := by
  have ht : 0 ≤ t := (poissonPDMPJumpTime_nonneg ω k).trans ht1
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  rw [poissonPDMPCount_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim),
    TauCeti.Probability.renewalCountNat_eq_iff (tendsto_arrival_of_tendsto_jumpTime htend)]
  exact ⟨NNReal.coe_le_coe.mp (by rw [hcoe]; exact ht1),
    NNReal.coe_lt_coe.mp (by rw [hcoe]; exact ht2)⟩

/-- Identification of `poissonPDMPCount ω t` with `pdmpIntervalIndex (poissonPDMPJumpTime ω) t`. -/
theorem poissonPDMPCount_eq_pdmpIntervalIndex {ω : PoissonPDMPSample E M}
    (hmono : StrictMono (poissonPDMPJumpTime ω))
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    poissonPDMPCount ω t = pdmpIntervalIndex (poissonPDMPJumpTime ω) t := by
  have hspec := poissonPDMPCount_spec htend ht
  exact (pdmpIntervalIndex_eq_of_mem_Ico (poissonPDMPJumpTime_zero ω) hmono htend
    hspec.1 hspec.2).symm

/-- At $t = 0$, on a strictly increasing non-exploding sample path, `poissonPDMPCount ω 0 = 0`. -/
theorem poissonPDMPCount_zero {ω : PoissonPDMPSample E M}
    (hmono : StrictMono (poissonPDMPJumpTime ω))
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) : poissonPDMPCount ω 0 = 0 :=
  poissonPDMPCount_eq_of_mem_Ico htend (by simp) (by simpa using hmono Nat.zero_lt_one)

/-- Equivalence $k < N_t(\omega) \iff T_{k+1}(\omega) \le t$ on a strictly increasing
non-exploding sample path for $t \ge 0$. -/
theorem lt_poissonPDMPCount_iff {ω : PoissonPDMPSample E M}
    (hmono : StrictMono (poissonPDMPJumpTime ω))
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    k < poissonPDMPCount ω t ↔ poissonPDMPJumpTime ω (k + 1) ≤ t := by
  have hspec := poissonPDMPCount_spec htend ht
  refine ⟨fun hk ↦ (hmono.monotone (Nat.succ_le_of_lt hk)).trans hspec.1, fun hle ↦ ?_⟩
  by_contra hnot
  have := hmono.monotone (Nat.succ_le_succ (Nat.le_of_not_lt hnot))
  linarith [hspec.2]

/-- Post-jump skeleton $Y_0 = x_0$, $Y_{k+1} = \psi(\Phi(\tau_k, Y_k), m_k)$. -/
def poissonPDMPPostJump (Φ : ℝ → E → E) (ψ : E → M → E) (ω : PoissonPDMPSample E M) : ℕ → E
  | 0 => ω.1
  | k + 1 => ψ (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) (ω.2 k).2

@[simp]
theorem poissonPDMPPostJump_zero (Φ : ℝ → E → E) (ψ : E → M → E) (ω : PoissonPDMPSample E M) :
    poissonPDMPPostJump Φ ψ ω 0 = ω.1 := by rw [poissonPDMPPostJump]

@[simp]
theorem poissonPDMPPostJump_succ (Φ : ℝ → E → E) (ψ : E → M → E) (ω : PoissonPDMPSample E M)
    (k : ℕ) :
    poissonPDMPPostJump Φ ψ ω (k + 1) =
      ψ (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) (ω.2 k).2 := by
  rw [poissonPDMPPostJump]

/-- Deterministic forward invariance of the post-jump skeleton $Y_k(\omega)$ on $S \subseteq E$. -/
theorem poissonPDMPPostJump_mem {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E}
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S) (hψ : ∀ x ∈ S, ∀ m : M, ψ x m ∈ S)
    {ω : PoissonPDMPSample E M} (hx₀ : ω.1 ∈ S) (k : ℕ) :
    poissonPDMPPostJump Φ ψ ω k ∈ S := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => rw [poissonPDMPPostJump_succ]; exact hψ _ (hΦ _ ih _ (NNReal.coe_nonneg _)) _

/-- Continuous-time trajectory $X_t(\omega) = \Phi(t - T_{N_t(\omega)}(\omega),
Y_{N_t(\omega)}(\omega))$ of the constant-rate Poisson-driven PDMP. -/
noncomputable def poissonPDMPTrajectory (Φ : ℝ → E → E) (ψ : E → M → E)
    (t : ℝ) (ω : PoissonPDMPSample E M) : E :=
  let k := poissonPDMPCount ω t
  Φ (t - poissonPDMPJumpTime ω k) (poissonPDMPPostJump Φ ψ ω k)

/-- Definitional expansion of `poissonPDMPTrajectory`. -/
theorem poissonPDMPTrajectory_def (Φ : ℝ → E → E) (ψ : E → M → E)
    (t : ℝ) (ω : PoissonPDMPSample E M) :
    poissonPDMPTrajectory Φ ψ t ω =
      Φ (t - poissonPDMPJumpTime ω (poissonPDMPCount ω t))
        (poissonPDMPPostJump Φ ψ ω (poissonPDMPCount ω t)) := by unfold poissonPDMPTrajectory; rfl

/-- Evaluation of `poissonPDMPTrajectory` at $t = 0$ when $\Phi(0, x_0) = x_0$. -/
theorem poissonPDMPTrajectory_zero {Φ : ℝ → E → E} {ψ : E → M → E}
    {ω : PoissonPDMPSample E M} (hmono : StrictMono (poissonPDMPJumpTime ω))
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop) (hΦ0 : Φ 0 ω.1 = ω.1) :
    poissonPDMPTrajectory Φ ψ 0 ω = ω.1 := by
  rw [poissonPDMPTrajectory_def, poissonPDMPCount_zero hmono htend, poissonPDMPJumpTime_zero,
    sub_zero, poissonPDMPPostJump_zero, hΦ0]

/-- On the inter-jump interval $[T_k(\omega), T_{k+1}(\omega))$, the trajectory evolves along the
deterministic flow $\Phi(\cdot - T_k(\omega), Y_k(\omega))$. -/
theorem poissonPDMPTrajectory_of_mem_Ico (Φ : ℝ → E → E) (ψ : E → M → E)
    {ω : PoissonPDMPSample E M} (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop)
    {k : ℕ} {t : ℝ}
    (ht1 : poissonPDMPJumpTime ω k ≤ t) (ht2 : t < poissonPDMPJumpTime ω (k + 1)) :
    poissonPDMPTrajectory Φ ψ t ω =
      Φ (t - poissonPDMPJumpTime ω k) (poissonPDMPPostJump Φ ψ ω k) := by
  rw [poissonPDMPTrajectory_def, poissonPDMPCount_eq_of_mem_Ico htend ht1 ht2]

private lemma intervalIntegral_flow_eq_sub {Φ : ℝ → E → E} {S : Set E} {f Df : E → ℝ}
    {x : E} (hx : x ∈ S) {τ : ℝ} (hτ : 0 ≤ τ)
    (hΦ0 : ∀ y ∈ S, Φ 0 y = y)
    (hderiv : ∀ y ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ f (Φ u y)) (Df (Φ s y)) (Ici 0) s)
    (hint : ∀ y ∈ S, ∀ s : ℝ, 0 ≤ s →
      IntervalIntegrable (fun u ↦ Df (Φ u y)) volume 0 s) :
    ∫ u in (0 : ℝ)..τ, Df (Φ u x) = f (Φ τ x) - f x := by
  have hcont : ContinuousOn (fun u ↦ f (Φ u x)) (Icc 0 τ) := fun u hu ↦
    ((hderiv x hx u hu.1).continuousWithinAt).mono fun _ hv ↦ hv.1
  have hderiv_Ioo : ∀ u ∈ Ioo (0 : ℝ) τ, HasDerivAt (fun v ↦ f (Φ v x)) (Df (Φ u x)) u :=
    fun u hu ↦ (hderiv x hx u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hcont hderiv_Ioo
    (hint x hx τ hτ)
  rwa [hΦ0 x hx] at hftc

private lemma intervalIntegral_trajectory_on_step {Φ : ℝ → E → E} {ψ : E → M → E}
    {S : Set E} {f Df : E → ℝ} {ω : PoissonPDMPSample E M}
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop)
    (hΦ0 : ∀ x ∈ S, Φ 0 x = x)
    (hY : ∀ k : ℕ, poissonPDMPPostJump Φ ψ ω k ∈ S)
    (hderiv : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ f (Φ u x)) (Df (Φ s x)) (Ici 0) s)
    (hint : ∀ x ∈ S, ∀ τ : ℝ, 0 ≤ τ →
      IntervalIntegrable (fun u ↦ Df (Φ u x)) volume 0 τ)
    (k : ℕ) :
    IntervalIntegrable (fun s ↦ Df (poissonPDMPTrajectory Φ ψ s ω)) volume
      (poissonPDMPJumpTime ω k) (poissonPDMPJumpTime ω (k + 1)) ∧
    ∫ s in poissonPDMPJumpTime ω k..poissonPDMPJumpTime ω (k + 1),
      Df (poissonPDMPTrajectory Φ ψ s ω) =
      f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)) -
        f (poissonPDMPPostJump Φ ψ ω k) := by
  let a := poissonPDMPJumpTime ω k
  let b := poissonPDMPJumpTime ω (k + 1)
  let τ : ℝ := ((ω.2 k).1 : ℝ)
  have hτ : 0 ≤ τ := NNReal.coe_nonneg _
  have hab : b = a + τ := poissonPDMPJumpTime_succ ω k
  have ha_le_b : a ≤ b := by linarith
  have hshift_int : IntervalIntegrable
      (fun s ↦ Df (Φ (s - a) (poissonPDMPPostJump Φ ψ ω k))) volume a b := by
    have h0 := (hint _ (hY k) τ hτ).comp_sub_right a
    simpa [hab, zero_add, add_comm] using h0
  have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc a b →
      Df (poissonPDMPTrajectory Φ ψ s ω) =
        Df (Φ (s - a) (poissonPDMPPostJump Φ ψ ω k)) := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hne] with s hs_ne hs_mem
    rw [uIoc_of_le ha_le_b] at hs_mem
    rw [poissonPDMPTrajectory_of_mem_Ico Φ ψ htend hs_mem.1.le (lt_of_le_of_ne hs_mem.2 hs_ne)]
  refine ⟨hshift_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
    filter_upwards [hae_eq] with s hs hs_mem; exact (hs hs_mem).symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae_eq,
    intervalIntegral.integral_comp_sub_right
      (fun u ↦ Df (Φ u (poissonPDMPPostJump Φ ψ ω k))) a,
    sub_self, show b - a = τ by linarith]
  exact intervalIntegral_flow_eq_sub (hY k) hτ hΦ0 hderiv hint

/-- **Pathwise Fundamental-Theorem-of-Calculus Decomposition**: along any strictly increasing,
non-exploding sample path whose post-jump states stay in $S$, for any $t \ge 0$ and any observable
$f$ with directional derivative $Df$ along $\Phi$,
$$f(X_t(\omega)) - f(X_0(\omega)) = \int_0^t Df(X_s(\omega))\,ds + \sum_{k=0}^{N_t(\omega)-1}
\bigl(f(Y_{k+1}(\omega)) - f(\Phi(\tau_k(\omega), Y_k(\omega)))\bigr).$$ -/
theorem poissonPDMPTrajectory_pathwise_decomp {Φ : ℝ → E → E} {ψ : E → M → E}
    {S : Set E} {f Df : E → ℝ} {ω : PoissonPDMPSample E M}
    (hmono : StrictMono (poissonPDMPJumpTime ω))
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop)
    (hΦ0 : ∀ x ∈ S, Φ 0 x = x)
    (hY : ∀ k : ℕ, poissonPDMPPostJump Φ ψ ω k ∈ S)
    (hderiv : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ f (Φ u x)) (Df (Φ s x)) (Ici 0) s)
    (hint : ∀ x ∈ S, ∀ τ : ℝ, 0 ≤ τ →
      IntervalIntegrable (fun u ↦ Df (Φ u x)) volume 0 τ)
    {t : ℝ} (ht : 0 ≤ t) :
    f (poissonPDMPTrajectory Φ ψ t ω) - f (poissonPDMPTrajectory Φ ψ 0 ω) =
      (∫ s in (0 : ℝ)..t, Df (poissonPDMPTrajectory Φ ψ s ω)) +
        ∑ k ∈ Finset.range (poissonPDMPCount ω t),
          (f (poissonPDMPPostJump Φ ψ ω (k + 1)) -
            f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k))) := by
  have hprefix : ∀ n : ℕ,
      IntervalIntegrable (fun s ↦ Df (poissonPDMPTrajectory Φ ψ s ω)) volume
        0 (poissonPDMPJumpTime ω n) ∧
      (∫ s in (0 : ℝ)..poissonPDMPJumpTime ω n, Df (poissonPDMPTrajectory Φ ψ s ω)) +
        ∑ k ∈ Finset.range n,
          (f (poissonPDMPPostJump Φ ψ ω (k + 1)) -
            f (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k))) =
        f (poissonPDMPPostJump Φ ψ ω n) - f ω.1 := by
    intro n
    induction n with
    | zero => simp [poissonPDMPJumpTime_zero, poissonPDMPPostJump_zero]
    | succ n ih =>
      have hstep := intervalIntegral_trajectory_on_step htend hΦ0 hY hderiv hint n
      refine ⟨ih.1.trans hstep.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep.1,
        Finset.sum_range_succ, hstep.2]
      linarith [ih.2]
  set N := poissonPDMPCount ω t
  have hspec := poissonPDMPCount_spec htend ht
  have hpreN := hprefix N
  have hrem_len : 0 ≤ t - poissonPDMPJumpTime ω N := sub_nonneg.mpr hspec.1
  have hrem_shift : IntervalIntegrable
      (fun s ↦ Df (Φ (s - poissonPDMPJumpTime ω N) (poissonPDMPPostJump Φ ψ ω N)))
      volume (poissonPDMPJumpTime ω N) t := by
    have h0 := (hint _ (hY N) (t - poissonPDMPJumpTime ω N) hrem_len).comp_sub_right
      (poissonPDMPJumpTime ω N)
    simpa [zero_add, sub_add_cancel] using h0
  have hrem_eq : ∀ s ∈ uIoc (poissonPDMPJumpTime ω N) t,
      Df (poissonPDMPTrajectory Φ ψ s ω) =
        Df (Φ (s - poissonPDMPJumpTime ω N) (poissonPDMPPostJump Φ ψ ω N)) := by
    intro s hs
    rw [uIoc_of_le hspec.1] at hs
    rw [poissonPDMPTrajectory_of_mem_Ico Φ ψ htend hs.1.le (hs.2.trans_lt hspec.2)]
  have hrem_int : IntervalIntegrable (fun s ↦ Df (poissonPDMPTrajectory Φ ψ s ω)) volume
      (poissonPDMPJumpTime ω N) t :=
    hrem_shift.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_of_all _ fun s hs ↦ (hrem_eq s hs).symm))
  have hrem_val : ∫ s in poissonPDMPJumpTime ω N..t, Df (poissonPDMPTrajectory Φ ψ s ω) =
      f (poissonPDMPTrajectory Φ ψ t ω) - f (poissonPDMPPostJump Φ ψ ω N) := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hrem_eq),
      intervalIntegral.integral_comp_sub_right
        (fun u ↦ Df (Φ u (poissonPDMPPostJump Φ ψ ω N))) (poissonPDMPJumpTime ω N),
      sub_self, intervalIntegral_flow_eq_sub (hY N) hrem_len hΦ0 hderiv hint,
      poissonPDMPTrajectory_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals hpreN.1 hrem_int,
    poissonPDMPTrajectory_zero hmono htend (hΦ0 _ (hY 0)), hrem_val]
  linarith [hpreN.2]

end PathwiseDefs

section MeasureAndMeasurability

variable {E : Type u} {M : Type v} [MeasurableSpace E] [MeasurableSpace M]

/-- Pushing forward `TauCeti.Probability.nnrealExpMeasure r` along `NNReal.toReal` recovers
`expMeasure r` for every `r > 0`. -/
theorem map_nnrealExpMeasure_coe {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  exact (Measure.map_congr <| (TauCeti.Probability.ae_pos_expMeasure r).mono fun x hx ↦
    Real.coe_toNNReal x hx.le).trans Measure.map_id

/-- Canonical product probability measure on `PoissonPDMPSample E M` with initial law $\rho_0$,
waiting-time law $\mathrm{Exp}(\mu)$ on $\mathbb{R}_{\ge 0}$ (falling back to $\delta_1$ when
$\mu \le 0$), and mark law $\nu$. -/
noncomputable def poissonPDMPMeasure (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M) :
    Measure (PoissonPDMPSample E M) :=
  let wait : Measure ℝ≥0 :=
    if 0 < μ then TauCeti.Probability.nnrealExpMeasure μ else Measure.dirac 1
  ρ₀.prod (Measure.infinitePi fun _ : ℕ ↦ wait.prod ν)

/-- Definitional expansion of `poissonPDMPMeasure`. -/
theorem poissonPDMPMeasure_def (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M) :
    poissonPDMPMeasure ρ₀ μ ν =
      ρ₀.prod (Measure.infinitePi fun _ : ℕ ↦
        (if 0 < μ then TauCeti.Probability.nnrealExpMeasure μ else Measure.dirac 1).prod ν) := by
  unfold poissonPDMPMeasure; rfl

private lemma isProbabilityMeasure_wait (μ : ℝ) :
    IsProbabilityMeasure
      (if 0 < μ then TauCeti.Probability.nnrealExpMeasure μ else Measure.dirac (1 : ℝ≥0)) := by
  split_ifs with hpos
  · exact TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hpos
  · infer_instance

/-- For probability measures $\rho_0$ and $\nu$ and any $\mu \in \mathbb{R}$,
`poissonPDMPMeasure ρ₀ μ ν` is a probability measure. -/
instance isProbabilityMeasure_poissonPDMPMeasure (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (poissonPDMPMeasure ρ₀ μ ν) := by
  rw [poissonPDMPMeasure_def]; have := isProbabilityMeasure_wait μ; infer_instance

/-- Projecting `poissonPDMPMeasure ρ₀ μ ν` to the initial-state coordinate preserves measure. -/
theorem measurePreserving_fst_poissonPDMPMeasure (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.fst : PoissonPDMPSample E M → E) (poissonPDMPMeasure ρ₀ μ ν) ρ₀ := by
  rw [poissonPDMPMeasure_def]; have := isProbabilityMeasure_wait μ; exact measurePreserving_fst

private lemma poissonPDMPMeasure_of_pos (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M) :
    poissonPDMPMeasure ρ₀ μ ν =
      ρ₀.prod (Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.nnrealExpMeasure μ).prod ν) := by
  simp [poissonPDMPMeasure_def, hμ]

/-- Measurability of the $k$-th jump time $\omega \mapsto T_k(\omega)$. -/
theorem measurable_poissonPDMPJumpTime (k : ℕ) :
    Measurable (fun ω : PoissonPDMPSample E M ↦ poissonPDMPJumpTime ω k) :=
  measurable_coe_nnreal_real.comp
    ((TauCeti.Probability.measurable_arrival
      (fun n ↦ measurable_fst.comp (measurable_pi_apply n)) k).comp measurable_snd)

private lemma iIndepFun_waitSeq {μ : ℝ} (hμ : 0 < μ) (ν : Measure M) [IsProbabilityMeasure ν] :
    iIndepFun (fun n (w : ℕ → ℝ≥0 × M) ↦ (w n).1)
      (Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.nnrealExpMeasure μ).prod ν) := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  exact iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ (TauCeti.Probability.nnrealExpMeasure μ).prod ν)
    (X := fun _ (z : ℝ≥0 × M) ↦ z.1) (fun _ ↦ measurable_fst)

private lemma hasLaw_waitSeq_exp {μ : ℝ} (hμ : 0 < μ) (ν : Measure M) [IsProbabilityMeasure ν]
    (n : ℕ) :
    HasLaw (fun w : ℕ → ℝ≥0 × M ↦ ((w n).1 : ℝ)) (expMeasure (μ.toNNReal : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.nnrealExpMeasure μ).prod ν) := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  let wait := TauCeti.Probability.nnrealExpMeasure μ
  have hcoe : HasLaw (NNReal.toReal : ℝ≥0 → ℝ) (expMeasure (μ.toNNReal : ℝ)) wait :=
    ⟨measurable_coe_nnreal_real.aemeasurable, by
      rw [Real.coe_toNNReal μ hμ.le]; exact map_nnrealExpMeasure_coe hμ⟩
  exact hcoe.fun_comp ((measurePreserving_fst (μ := wait) (ν := ν)).hasLaw.fun_comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ wait.prod ν) n).hasLaw)

/-- **Almost-sure non-explosion**: under `poissonPDMPMeasure ρ₀ μ ν`, almost surely the jump times
$k \mapsto T_k(\omega)$ are strictly increasing and diverge to $+\infty$ (for $\mu \le 0$, this
holds under the deterministic unit waiting-time fallback $\delta_1$). -/
theorem ae_strictMono_and_tendsto_poissonPDMPJumpTime (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν,
      StrictMono (poissonPDMPJumpTime ω) ∧ Tendsto (poissonPDMPJumpTime ω) atTop atTop := by
  by_cases hpos : 0 < μ
  · have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hpos
    rw [poissonPDMPMeasure_of_pos ρ₀ hpos ν]
    have hae_pos : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ ↦
          (TauCeti.Probability.nnrealExpMeasure μ).prod ν),
        ∀ n : ℕ, 0 < ((w n).1 : ℝ) :=
      ae_all_iff.mpr fun n ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_waitSeq_exp hpos ν n)
    have hae_div := TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      (iIndepFun_waitSeq hpos ν) (hasLaw_waitSeq_exp hpos ν)
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (hae_pos.and hae_div)] with
      ω ⟨hpos_ω, hdiv_ω⟩
    refine ⟨strictMono_nat_of_lt_succ fun k ↦ ?_, NNReal.tendsto_coe_atTop.mpr hdiv_ω⟩
    rw [poissonPDMPJumpTime_succ]; linarith [hpos_ω k]
  · let Pseq := Measure.infinitePi fun _ : ℕ ↦ (Measure.dirac (1 : ℝ≥0)).prod ν
    rw [show poissonPDMPMeasure ρ₀ μ ν = ρ₀.prod Pseq by simp [poissonPDMPMeasure_def, hpos, Pseq]]
    have hae_one : ∀ᵐ w ∂Pseq, ∀ n : ℕ, (w n).1 = 1 := by
      rw [ae_all_iff]; intro n
      have hlaw := ((measurePreserving_fst (μ := Measure.dirac (1 : ℝ≥0)) (ν := ν)).hasLaw).fun_comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (Measure.dirac (1 : ℝ≥0)).prod ν) n).hasLaw
      have hm : Measurable (fun w : ℕ → ℝ≥0 × M ↦ (w n).1) :=
        measurable_fst.comp (measurable_pi_apply n)
      refine mem_ae_iff.mpr ?_
      change Pseq ((fun w : ℕ → ℝ≥0 × M ↦ (w n).1) ⁻¹' {(1 : ℝ≥0)}ᶜ) = 0
      rw [← Measure.map_apply hm (measurableSet_singleton (1 : ℝ≥0)).compl, hlaw.map_eq]; simp
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hae_one] with ω hω
    have heq : poissonPDMPJumpTime ω = fun k : ℕ ↦ (k : ℝ) := by
      funext k; induction k with
      | zero => rw [poissonPDMPJumpTime_zero, Nat.cast_zero]
      | succ k ih => rw [poissonPDMPJumpTime_succ, ih, hω k]; push_cast; ring
    rw [heq]; exact ⟨fun _ _ hab ↦ Nat.cast_lt.mpr hab, tendsto_natCast_atTop_atTop⟩

/-- Joint measurability of `(t, ω) ↦ poissonPDMPCount ω t` on $\mathbb{R} \times \Omega$. -/
theorem measurable_poissonPDMPCount_uncurry :
    Measurable (fun p : ℝ × PoissonPDMPSample E M ↦ poissonPDMPCount p.2 p.1) := by
  have hmeas_tend : MeasurableSet
      {ω : PoissonPDMPSample E M | Tendsto (poissonPDMPJumpTime ω) atTop atTop} := by
    have heq : {ω : PoissonPDMPSample E M | Tendsto (poissonPDMPJumpTime ω) atTop atTop} =
        ⋂ m : ℕ, ⋃ n : ℕ, {ω : PoissonPDMPSample E M | (m : ℝ) ≤ poissonPDMPJumpTime ω n} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine ⟨fun htend m ↦ ?_, fun h ↦ tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
      · rcases tendsto_atTop_atTop.mp htend (m : ℝ) with ⟨n, hn⟩; exact ⟨n, hn n le_rfl⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge b; obtain ⟨n, hn⟩ := h m
        exact ⟨n, fun k hk ↦ hm.trans (hn.trans (monotone_poissonPDMPJumpTime ω hk))⟩
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const (measurable_poissonPDMPJumpTime n)
  refine measurable_to_countable' fun k ↦ ?_
  let A : Set (ℝ × PoissonPDMPSample E M) :=
    {p | 0 ≤ p.1} ∩ (Prod.snd ⁻¹' {ω | Tendsto (poissonPDMPJumpTime ω) atTop atTop})
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_fst).inter (hmeas_tend.preimage measurable_snd)
  have hpre : (fun p : ℝ × PoissonPDMPSample E M ↦ poissonPDMPCount p.2 p.1) ⁻¹' {k} =
      (A ∩ {p | poissonPDMPJumpTime p.2 k ≤ p.1 ∧ p.1 < poissonPDMPJumpTime p.2 (k + 1)}) ∪
        (Aᶜ ∩ (if k = 0 then univ else ∅)) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff, A]
    by_cases ht : 0 ≤ t
    · by_cases htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop
      · simp only [ht, htend, and_self, true_and, not_true_eq_false, false_and, or_false]
        rw [poissonPDMPCount_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim),
          TauCeti.Probability.renewalCountNat_eq_iff (tendsto_arrival_of_tendsto_jumpTime htend)]
        have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(NNReal.coe_le_coe.mpr h1).trans_eq hcoe,
            hcoe.symm.trans_lt (NNReal.coe_lt_coe.mpr h2)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_le_coe.mp (by rw [hcoe]; exact h1),
            NNReal.coe_lt_coe.mp (by rw [hcoe]; exact h2)⟩⟩
      · have hzero : poissonPDMPCount ω t = 0 := by
          rw [poissonPDMPCount_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
          exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _
            (fun h ↦ htend (NNReal.tendsto_coe_atTop.mpr h)) _
        rw [hzero]; by_cases hk : k = 0 <;> simp [htend, hk, eq_comm]
    · have hzero : poissonPDMPCount ω t = 0 := by
        rw [poissonPDMPCount_def, ite_eq_right_iff.mpr (fun h ↦ (ht h).elim)]
      rw [hzero]; by_cases hk : k = 0 <;> simp [ht, hk, eq_comm]
  rw [hpre]
  refine (hA.inter ((measurableSet_le ((measurable_poissonPDMPJumpTime k).comp measurable_snd)
      measurable_fst).inter
    (measurableSet_lt measurable_fst
      ((measurable_poissonPDMPJumpTime (k + 1)).comp measurable_snd)))).union (hA.compl.inter ?_)
  split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]

/-- Measurability of $\omega \mapsto N_t(\omega)$ for every fixed $t \in \mathbb{R}$. -/
theorem measurable_poissonPDMPCount (t : ℝ) :
    Measurable (fun ω : PoissonPDMPSample E M ↦ poissonPDMPCount ω t) :=
  measurable_poissonPDMPCount_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Expected number of Poisson jumps up to time $t \ge 0$ equals $\mu t$. -/
theorem integral_poissonPDMPCount (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (poissonPDMPCount ω t : ℝ) ∂poissonPDMPMeasure ρ₀ μ ν = μ * t := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  let Pseq := Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.nnrealExpMeasure μ).prod ν
  let Tseq : ℕ → (ℕ → ℝ≥0 × M) → ℝ≥0 := fun n w ↦ (w n).1
  have hT_meas : ∀ n, Measurable (Tseq n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  let g : (ℕ → ℝ≥0 × M) → ℝ := fun w ↦
    (TauCeti.Probability.renewalCountNat Tseq t.toNNReal w : ℝ)
  have hg_meas : Measurable g :=
    measurable_from_top.comp (TauCeti.Probability.measurable_renewalCountNat hT_meas t.toNNReal)
  rw [poissonPDMPMeasure_of_pos ρ₀ hμ ν]
  have hfun : ∫ ω, (poissonPDMPCount ω t : ℝ) ∂(ρ₀.prod Pseq) = ∫ ω, g ω.2 ∂(ρ₀.prod Pseq) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp [poissonPDMPCount_def, ht, g, Tseq])
  rw [hfun, ← integral_map measurable_snd.aemeasurable hg_meas.aestronglyMeasurable,
    (measurePreserving_snd (μ := ρ₀) (ν := Pseq)).map_eq]
  have hint := TauCeti.Probability.integral_renewalCountNat_of_expMeasure
    (r := μ.toNNReal) (iIndepFun_waitSeq hμ ν) (hasLaw_waitSeq_exp hμ ν) t.toNNReal
  simpa [g, Pseq, Real.coe_toNNReal μ hμ.le, Real.coe_toNNReal t ht] using hint

/-- Extended non-negative expectation $\int^- N_t\,d\mathbb{P} = \mathrm{ENNReal.ofReal}(\mu t)$. -/
theorem lintegral_poissonPDMPCount (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, (poissonPDMPCount ω t : ℝ≥0∞) ∂poissonPDMPMeasure ρ₀ μ ν = ENNReal.ofReal (μ * t) := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  let Pseq := Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.nnrealExpMeasure μ).prod ν
  let Tseq : ℕ → (ℕ → ℝ≥0 × M) → ℝ≥0 := fun n w ↦ (w n).1
  have hT_meas : ∀ n, Measurable (Tseq n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have hcongr : ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν,
      (poissonPDMPCount ω t : ℝ≥0∞) = TauCeti.Probability.renewalCount Tseq t.toNNReal ω.2 := by
    filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν] with ω ⟨_, htend⟩
    rw [poissonPDMPCount_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
    exact TauCeti.Probability.natCast_renewalCountNat (tendsto_arrival_of_tendsto_jumpTime htend) _
  rw [lintegral_congr_ae hcongr, poissonPDMPMeasure_of_pos ρ₀ hμ ν,
    ← lintegral_map (TauCeti.Probability.measurable_renewalCount hT_meas t.toNNReal) measurable_snd,
    (measurePreserving_snd (μ := ρ₀) (ν := Pseq)).map_eq,
    TauCeti.Probability.lintegral_renewalCount_of_expMeasure (r := μ.toNNReal)
      (iIndepFun_waitSeq hμ ν) (hasLaw_waitSeq_exp hμ ν) t.toNNReal,
    ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
    Real.coe_toNNReal μ hμ.le, Real.coe_toNNReal t ht]

/-- Measurability of the $k$-th post-jump state $\omega \mapsto Y_k(\omega)$. -/
theorem measurable_poissonPDMPPostJump {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ : Measurable (Function.uncurry Φ)) (hψ : Measurable (Function.uncurry ψ)) (k : ℕ) :
    Measurable (fun ω : PoissonPDMPSample E M ↦ poissonPDMPPostJump Φ ψ ω k) := by
  induction k with
  | zero => simpa only [poissonPDMPPostJump_zero] using measurable_fst
  | succ k ih =>
    have hwait : Measurable (fun ω : PoissonPDMPSample E M ↦ ((ω.2 k).1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_fst.comp ((measurable_pi_apply k).comp
        measurable_snd))
    have hmark : Measurable (fun ω : PoissonPDMPSample E M ↦ (ω.2 k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
    rw [show (fun ω : PoissonPDMPSample E M ↦ poissonPDMPPostJump Φ ψ ω (k + 1)) =
        Function.uncurry ψ ∘ fun ω ↦
          (Function.uncurry Φ ((ω.2 k).1, poissonPDMPPostJump Φ ψ ω k), (ω.2 k).2) from
      funext fun ω ↦ poissonPDMPPostJump_succ Φ ψ ω k]
    exact hψ.comp ((hΦ.comp (hwait.prodMk ih)).prodMk hmark)

/-- Joint measurability of `(t, ω) ↦ poissonPDMPTrajectory Φ ψ t ω`. -/
theorem measurable_poissonPDMPTrajectory_uncurry {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ : Measurable (Function.uncurry Φ)) (hψ : Measurable (Function.uncurry ψ)) :
    Measurable (fun p : ℝ × PoissonPDMPSample E M ↦ poissonPDMPTrajectory Φ ψ p.1 p.2) := by
  have hcount := measurable_poissonPDMPCount_uncurry (E := E) (M := M)
  have hT_eval : Measurable (fun p : ℝ × PoissonPDMPSample E M ↦
      poissonPDMPJumpTime p.2 (poissonPDMPCount p.2 p.1)) :=
    (measurable_from_prod_countable_right
      (f := fun q : ℕ × (ℝ × PoissonPDMPSample E M) ↦ poissonPDMPJumpTime q.2.2 q.1)
      fun k ↦ (measurable_poissonPDMPJumpTime k).comp measurable_snd).comp
        (hcount.prodMk measurable_id)
  have hY_eval : Measurable (fun p : ℝ × PoissonPDMPSample E M ↦
      poissonPDMPPostJump Φ ψ p.2 (poissonPDMPCount p.2 p.1)) :=
    (measurable_from_prod_countable_right
      (f := fun q : ℕ × (ℝ × PoissonPDMPSample E M) ↦ poissonPDMPPostJump Φ ψ q.2.2 q.1)
      fun k ↦ (measurable_poissonPDMPPostJump hΦ hψ k).comp measurable_snd).comp
        (hcount.prodMk measurable_id)
  rw [show (fun p : ℝ × PoissonPDMPSample E M ↦ poissonPDMPTrajectory Φ ψ p.1 p.2) =
      Function.uncurry Φ ∘ fun p ↦
        (p.1 - poissonPDMPJumpTime p.2 (poissonPDMPCount p.2 p.1),
          poissonPDMPPostJump Φ ψ p.2 (poissonPDMPCount p.2 p.1)) from
    funext fun p ↦ poissonPDMPTrajectory_def Φ ψ p.1 p.2]
  exact hΦ.comp ((measurable_fst.sub hT_eval).prodMk hY_eval)

/-- Measurability of $\omega \mapsto X_t(\omega)$ for every fixed $t \in \mathbb{R}$. -/
theorem measurable_poissonPDMPTrajectory {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ : Measurable (Function.uncurry Φ)) (hψ : Measurable (Function.uncurry ψ)) (t : ℝ) :
    Measurable (fun ω : PoissonPDMPSample E M ↦ poissonPDMPTrajectory Φ ψ t ω) :=
  (measurable_poissonPDMPTrajectory_uncurry hΦ hψ).comp (measurable_const.prodMk measurable_id)

end MeasureAndMeasurability

section IndependenceSplitting

variable {E : Type u} {M : Type v}

/-- Finite prefix projection $\omega \mapsto (x_0, (\tau_j, m_j)_{j < k})$ retaining the initial
state and the first $k$ waiting-time/mark pairs. -/
def poissonPDMPPrefix (k : ℕ) (ω : PoissonPDMPSample E M) : E × (Fin k → ℝ≥0 × M) :=
  (ω.1, fun j : Fin k ↦ ω.2 j.val)

/-- Definitional expansion of `poissonPDMPPrefix`. -/
theorem poissonPDMPPrefix_def (k : ℕ) (ω : PoissonPDMPSample E M) :
    poissonPDMPPrefix k ω = (ω.1, fun j : Fin k ↦ ω.2 j.val) := by unfold poissonPDMPPrefix; rfl

/-- Cumulative jump time $T_k$ reconstructed from the finite prefix `(x₀, (τ_j, m_j)_{j < k})`. -/
def poissonPDMPPrefixJumpTime (k : ℕ) (p : E × (Fin k → ℝ≥0 × M)) : ℝ :=
  ∑ j : Fin k, ((p.2 j).1 : ℝ)

/-- Definitional expansion of `poissonPDMPPrefixJumpTime`. -/
theorem poissonPDMPPrefixJumpTime_def (k : ℕ) (p : E × (Fin k → ℝ≥0 × M)) :
    poissonPDMPPrefixJumpTime k p = ∑ j : Fin k, ((p.2 j).1 : ℝ) := by
  unfold poissonPDMPPrefixJumpTime; rfl

/-- Non-negativity of `poissonPDMPPrefixJumpTime`. -/
theorem poissonPDMPPrefixJumpTime_nonneg (k : ℕ) (p : E × (Fin k → ℝ≥0 × M)) :
    0 ≤ poissonPDMPPrefixJumpTime k p := by
  rw [poissonPDMPPrefixJumpTime_def]; exact Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Compatibility of `poissonPDMPPrefixJumpTime` with `poissonPDMPJumpTime`. -/
theorem poissonPDMPPrefixJumpTime_poissonPDMPPrefix (k : ℕ) (ω : PoissonPDMPSample E M) :
    poissonPDMPPrefixJumpTime k (poissonPDMPPrefix k ω) = poissonPDMPJumpTime ω k := by
  rw [poissonPDMPJumpTime_def, TauCeti.Probability.arrival_def, NNReal.coe_sum,
    poissonPDMPPrefixJumpTime_def, poissonPDMPPrefix_def, ← Fin.sum_univ_eq_sum_range]

/-- Post-jump state $Y_k$ reconstructed recursively from the finite prefix. -/
def poissonPDMPPrefixPostJump (Φ : ℝ → E → E) (ψ : E → M → E) :
    (k : ℕ) → E × (Fin k → ℝ≥0 × M) → E
  | 0, p => p.1
  | k + 1, p =>
      ψ (Φ ((p.2 (Fin.last k)).1 : ℝ)
        (poissonPDMPPrefixPostJump Φ ψ k (p.1, fun j : Fin k ↦ p.2 j.castSucc)))
        (p.2 (Fin.last k)).2

@[simp]
theorem poissonPDMPPrefixPostJump_zero (Φ : ℝ → E → E) (ψ : E → M → E)
    (p : E × (Fin 0 → ℝ≥0 × M)) : poissonPDMPPrefixPostJump Φ ψ 0 p = p.1 := by
  rw [poissonPDMPPrefixPostJump]

@[simp]
theorem poissonPDMPPrefixPostJump_succ (Φ : ℝ → E → E) (ψ : E → M → E) (k : ℕ)
    (p : E × (Fin (k + 1) → ℝ≥0 × M)) :
    poissonPDMPPrefixPostJump Φ ψ (k + 1) p =
      ψ (Φ ((p.2 (Fin.last k)).1 : ℝ)
        (poissonPDMPPrefixPostJump Φ ψ k (p.1, fun j : Fin k ↦ p.2 j.castSucc)))
        (p.2 (Fin.last k)).2 := by rw [poissonPDMPPrefixPostJump]

/-- Compatibility of `poissonPDMPPrefixPostJump` with `poissonPDMPPostJump`. -/
theorem poissonPDMPPrefixPostJump_poissonPDMPPrefix (Φ : ℝ → E → E) (ψ : E → M → E) (k : ℕ)
    (ω : PoissonPDMPSample E M) :
    poissonPDMPPrefixPostJump Φ ψ k (poissonPDMPPrefix k ω) = poissonPDMPPostJump Φ ψ ω k := by
  induction k with
  | zero => simp [poissonPDMPPrefix_def]
  | succ k ih =>
    simp only [poissonPDMPPrefix_def, poissonPDMPPrefixPostJump_succ, poissonPDMPPostJump_succ,
      Fin.val_last]
    exact congrArg (fun x ↦ ψ (Φ ((ω.2 k).1 : ℝ) x) (ω.2 k).2) ih

variable [MeasurableSpace E] [MeasurableSpace M]

/-- Measurability of the finite prefix projection `poissonPDMPPrefix k`. -/
theorem measurable_poissonPDMPPrefix (k : ℕ) :
    Measurable (poissonPDMPPrefix (E := E) (M := M) k) := by
  rw [show poissonPDMPPrefix (E := E) (M := M) k = fun ω ↦ (ω.1, fun j : Fin k ↦ ω.2 j.val) from
    funext fun ω ↦ poissonPDMPPrefix_def k ω]
  exact measurable_fst.prodMk (Measurable.of_eval fun j ↦
    (measurable_pi_apply j.val).comp measurable_snd)

/-- Measurability of `poissonPDMPPrefixJumpTime k`. -/
theorem measurable_poissonPDMPPrefixJumpTime (k : ℕ) :
    Measurable (poissonPDMPPrefixJumpTime (E := E) (M := M) k) := by
  rw [show poissonPDMPPrefixJumpTime (E := E) (M := M) k =
      fun p ↦ ∑ j : Fin k, ((p.2 j).1 : ℝ) from
    funext fun p ↦ poissonPDMPPrefixJumpTime_def k p]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_coe_nnreal_real.comp (measurable_fst.comp ((measurable_pi_apply j).comp
      measurable_snd))

/-- Measurability of `poissonPDMPPrefixPostJump Φ ψ k`. -/
theorem measurable_poissonPDMPPrefixPostJump {Φ : ℝ → E → E} {ψ : E → M → E}
    (hΦ : Measurable (Function.uncurry Φ)) (hψ : Measurable (Function.uncurry ψ)) (k : ℕ) :
    Measurable (poissonPDMPPrefixPostJump Φ ψ k) := by
  induction k with
  | zero =>
    rw [show poissonPDMPPrefixPostJump Φ ψ 0 = Prod.fst from
      funext fun p ↦ poissonPDMPPrefixPostJump_zero Φ ψ p]
    exact measurable_fst
  | succ k ih =>
    have hproj : Measurable (fun p : E × (Fin (k + 1) → ℝ≥0 × M) ↦
        (p.1, fun j : Fin k ↦ p.2 j.castSucc)) :=
      measurable_fst.prodMk (Measurable.of_eval fun j ↦
        (measurable_pi_apply j.castSucc).comp measurable_snd)
    have hwait : Measurable (fun p : E × (Fin (k + 1) → ℝ≥0 × M) ↦
        ((p.2 (Fin.last k)).1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp
        measurable_snd))
    have hmark : Measurable (fun p : E × (Fin (k + 1) → ℝ≥0 × M) ↦ (p.2 (Fin.last k)).2) :=
      measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
    rw [show poissonPDMPPrefixPostJump Φ ψ (k + 1) = Function.uncurry ψ ∘ fun p ↦
        (Function.uncurry Φ (((p.2 (Fin.last k)).1 : ℝ),
          poissonPDMPPrefixPostJump Φ ψ k (p.1, fun j : Fin k ↦ p.2 j.castSucc)),
          (p.2 (Fin.last k)).2) from funext fun p ↦ poissonPDMPPrefixPostJump_succ Φ ψ k p]
    exact hψ.comp ((hΦ.comp (hwait.prodMk (ih.comp hproj))).prodMk hmark)

/-- **Finite-prefix independence splitting**: the joint law of the prefix up to step $k$ and the
$k$-th waiting-time/mark pair $(\tau_k, m_k)$ factors as a product measure. -/
theorem map_poissonPDMPPrefix_step (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (poissonPDMPMeasure ρ₀ μ ν).map (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) =
      ((poissonPDMPMeasure ρ₀ μ ν).map (poissonPDMPPrefix k)).prod
        ((if 0 < μ then TauCeti.Probability.nnrealExpMeasure μ else Measure.dirac 1).prod ν) := by
  let wait : Measure ℝ≥0 :=
    if 0 < μ then TauCeti.Probability.nnrealExpMeasure μ else Measure.dirac 1
  have := isProbabilityMeasure_wait μ
  let η : Measure (ℝ≥0 × M) := wait.prod ν
  let Pseq : Measure (ℕ → ℝ≥0 × M) := Measure.infinitePi fun _ : ℕ ↦ η
  rw [poissonPDMPMeasure_def]
  change (ρ₀.prod Pseq).map (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) =
    ((ρ₀.prod Pseq).map (poissonPDMPPrefix k)).prod η
  have hindep_fin := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ η) (X := fun _ z ↦ z)
    (fun _ ↦ measurable_id)).indepFun_finset (Finset.range k) {k}
    (by simp [Finset.disjoint_singleton_right]) (fun n ↦ measurable_pi_apply n)
  have hindep_seq : IndepFun (fun w : ℕ → ℝ≥0 × M ↦ fun j : Fin k ↦ w j.val)
      (fun w : ℕ → ℝ≥0 × M ↦ w k) Pseq :=
    hindep_fin.comp
      (Measurable.of_eval fun j : Fin k ↦
        measurable_pi_apply (⟨j.val, Finset.mem_range.mpr j.isLt⟩ : ↥(Finset.range k)))
      (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ↥({k} : Finset ℕ)))
  have hm_pre : Measurable (fun w : ℕ → ℝ≥0 × M ↦ fun j : Fin k ↦ w j.val) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have hm_k : Measurable (fun w : ℕ → ℝ≥0 × M ↦ w k) := measurable_pi_apply k
  have hmap_seq : Pseq.map (fun w ↦ ((fun j : Fin k ↦ w j.val), w k)) =
      (Pseq.map (fun w (j : Fin k) ↦ w j.val)).prod η := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm_pre.aemeasurable hm_k.aemeasurable).mp hindep_seq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ η) k).map_eq]
  have hmap_pre : (ρ₀.prod Pseq).map (poissonPDMPPrefix k) =
      ρ₀.prod (Pseq.map (fun w (j : Fin k) ↦ w j.val)) := by
    rw [show poissonPDMPPrefix (E := E) (M := M) k = Prod.map id (fun w (j : Fin k) ↦ w j.val) from
      funext fun ω ↦ poissonPDMPPrefix_def k ω,
      ← Measure.map_prod_map _ _ measurable_id hm_pre, Measure.map_id]
  rw [hmap_pre,
    show (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPPrefix k ω, ω.2 k)) =
      (MeasurableEquiv.prodAssoc).symm ∘
        Prod.map id (fun w : ℕ → ℝ≥0 × M ↦ ((fun j : Fin k ↦ w j.val), w k)) from
      funext fun ω ↦ by rw [poissonPDMPPrefix_def]; rfl,
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap (hm_pre.prodMk hm_k)),
    ← Measure.map_prod_map _ _ measurable_id (hm_pre.prodMk hm_k), Measure.map_id, hmap_seq]
  exact (measurePreserving_prodAssoc ρ₀ (Pseq.map fun w (j : Fin k) ↦ w j.val) η).symm.map_eq

/-- Iterated expectation over step $k$ conditioning on the finite prefix up to step $k$ when
$\mu > 0$. -/
theorem integral_poissonPDMPPrefix_step (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] (k : ℕ)
    {G : (E × (Fin k → ℝ≥0 × M)) → ℝ≥0 × M → ℝ}
    (hG_meas : Measurable (Function.uncurry G))
    {C : ℝ} (hG_bound : ∀ p z, ‖G p z‖ ≤ C) :
    ∫ ω, G (poissonPDMPPrefix k ω) (ω.2 k) ∂poissonPDMPMeasure ρ₀ μ ν =
      ∫ p, (∫ τ, (∫ m, G p (τ, m) ∂ν) ∂TauCeti.Probability.nnrealExpMeasure μ)
        ∂((poissonPDMPMeasure ρ₀ μ ν).map (poissonPDMPPrefix k)) := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  let P := poissonPDMPMeasure ρ₀ μ ν
  let wait := TauCeti.Probability.nnrealExpMeasure μ
  have hmap : P.map (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) =
      (P.map (poissonPDMPPrefix k)).prod (wait.prod ν) := by
    have h := map_poissonPDMPPrefix_step ρ₀ μ ν k
    rwa [ite_eq_left_iff.mpr (fun hn ↦ (hn hμ).elim)] at h
  have hm_pair : Measurable (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPPrefix k ω, ω.2 k)) :=
    (measurable_poissonPDMPPrefix k).prodMk ((measurable_pi_apply k).comp measurable_snd)
  have h1 : ∫ ω, G (poissonPDMPPrefix k ω) (ω.2 k) ∂P =
      ∫ q, Function.uncurry G q ∂((P.map (poissonPDMPPrefix k)).prod (wait.prod ν)) := by
    rw [← hmap, integral_map hm_pair.aemeasurable hG_meas.aestronglyMeasurable]; rfl
  rw [h1, integral_prod _ (Integrable.of_bound hG_meas.aestronglyMeasurable C
    (ae_of_all _ fun ⟨p, z⟩ ↦ hG_bound p z))]
  refine integral_congr_ae (ae_of_all _ fun p ↦ integral_prod _ (Integrable.of_bound
    (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
    (ae_of_all _ fun z ↦ hG_bound p z)))

/-- Almost surely for $\mu > 0$, no positive-index jump time $T_{k+1}(\omega)$ hits any fixed
time $t \in \mathbb{R}$ (including $t = 0$). -/
theorem ae_poissonPDMPJumpTime_succ_ne (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ν] (t : ℝ) :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν, ∀ k : ℕ, poissonPDMPJumpTime ω (k + 1) ≠ t := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  rw [ae_all_iff]; intro k
  let P := poissonPDMPMeasure ρ₀ μ ν
  let wait := TauCeti.Probability.nnrealExpMeasure μ
  have hmap : P.map (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) =
      (P.map (poissonPDMPPrefix k)).prod (wait.prod ν) := by
    have h := map_poissonPDMPPrefix_step ρ₀ μ ν k
    rwa [ite_eq_left_iff.mpr (fun hn ↦ (hn hμ).elim)] at h
  have hm_pair : Measurable (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPPrefix k ω, ω.2 k)) :=
    (measurable_poissonPDMPPrefix k).prodMk ((measurable_pi_apply k).comp measurable_snd)
  let B : Set ((E × (Fin k → ℝ≥0 × M)) × (ℝ≥0 × M)) :=
    {q | poissonPDMPPrefixJumpTime k q.1 + (q.2.1 : ℝ) = t}
  have hB : MeasurableSet B := measurableSet_eq_fun
    (((measurable_poissonPDMPPrefixJumpTime k).comp measurable_fst).add
      (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd))) measurable_const
  refine mem_ae_iff.mpr ?_
  have hset : {ω : PoissonPDMPSample E M | poissonPDMPJumpTime ω (k + 1) ≠ t}ᶜ =
      (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) ⁻¹' B := by
    ext ω; simp [B, poissonPDMPJumpTime_succ, poissonPDMPPrefixJumpTime_poissonPDMPPrefix]
  rw [hset, ← Measure.map_apply hm_pair hB, hmap, Measure.prod_apply hB]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hB)).mpr (ae_of_all _ fun p ↦ ?_)
  have hslice : Prod.mk p ⁻¹' B =
      (Prod.fst : ℝ≥0 × M → ℝ≥0) ⁻¹'
        (NNReal.toReal ⁻¹' {t - poissonPDMPPrefixJumpTime k p}) := by
    ext ⟨τ, m⟩; simp only [mem_preimage, mem_singleton_iff, B, mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change (wait.prod ν) (Prod.mk p ⁻¹' B) = 0
  rw [hslice, ← Measure.map_apply measurable_fst
      ((measurableSet_singleton _).preimage measurable_coe_nnreal_real),
    Measure.map_fst_prod, measure_univ, one_smul,
    ← Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton _),
    map_nnrealExpMeasure_coe hμ, measure_singleton]

/-- Almost surely for $\mu > 0$ and any $t > 0$, no jump time $T_k(\omega)$ equals $t$. -/
theorem ae_poissonPDMPJumpTime_ne (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν, ∀ k : ℕ, poissonPDMPJumpTime ω k ≠ t := by
  filter_upwards [ae_poissonPDMPJumpTime_succ_ne ρ₀ hμ ν t] with ω hω k
  cases k with
  | zero => rw [poissonPDMPJumpTime_zero]; exact ne_of_lt ht
  | succ k => exact hω k

/-- Almost-sure forward invariance of the post-jump skeleton $Y_k(\omega)$ on a measurable set
$S \subseteq E$. -/
theorem ae_poissonPDMPPostJump_mem (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E}
    (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S)
    (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S) :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν, ∀ k : ℕ, poissonPDMPPostJump Φ ψ ω k ∈ S := by
  rw [ae_all_iff]; intro k
  induction k with
  | zero =>
    filter_upwards [(measurePreserving_fst_poissonPDMPMeasure ρ₀ μ ν).quasiMeasurePreserving.ae
      hρ₀] with ω hω; simpa using hω
  | succ k ih =>
    let wait : Measure ℝ≥0 :=
      if 0 < μ then TauCeti.Probability.nnrealExpMeasure μ else Measure.dirac 1
    have := isProbabilityMeasure_wait μ
    let P := poissonPDMPMeasure ρ₀ μ ν
    have hmap : P.map (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) =
        (P.map (poissonPDMPPrefix k)).prod (wait.prod ν) := map_poissonPDMPPrefix_step ρ₀ μ ν k
    have hm_pair : Measurable (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPPrefix k ω, ω.2 k)) :=
      (measurable_poissonPDMPPrefix k).prodMk ((measurable_pi_apply k).comp measurable_snd)
    let B : Set ((E × (Fin k → ℝ≥0 × M)) × (ℝ≥0 × M)) :=
      {q | ψ (Φ (q.2.1 : ℝ) (poissonPDMPPrefixPostJump Φ ψ k q.1)) q.2.2 ∉ S}
    have hB : MeasurableSet B := (hS.preimage (hψ_meas.comp
      ((hΦ_meas.comp ((measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_poissonPDMPPrefixPostJump hΦ_meas hψ_meas k).comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_snd)))).compl
    have hae_pref : ∀ᵐ p ∂(P.map (poissonPDMPPrefix k)),
        poissonPDMPPrefixPostJump Φ ψ k p ∈ S := by
      rw [ae_map_iff (measurable_poissonPDMPPrefix k).aemeasurable
        (hS.preimage (measurable_poissonPDMPPrefixPostJump hΦ_meas hψ_meas k))]
      filter_upwards [ih] with ω hω
      simpa [poissonPDMPPrefixPostJump_poissonPDMPPrefix] using hω
    refine mem_ae_iff.mpr ?_
    have hset : {ω : PoissonPDMPSample E M | poissonPDMPPostJump Φ ψ ω (k + 1) ∈ S}ᶜ =
        (fun ω ↦ (poissonPDMPPrefix k ω, ω.2 k)) ⁻¹' B := by
      ext ω; simp [B, poissonPDMPPostJump_succ, poissonPDMPPrefixPostJump_poissonPDMPPrefix]
    rw [hset, ← Measure.map_apply hm_pair hB, hmap, Measure.prod_apply hB]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hB)).mpr ?_
    filter_upwards [hae_pref] with p hp
    have hBp : MeasurableSet (Prod.mk p ⁻¹' B) := hB.preimage measurable_prodMk_left
    rw [Measure.prod_apply hBp]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBp)).mpr
      (ae_of_all _ fun τ ↦ mem_ae_iff.mp (hψ _ (hΦ _ hp _ (NNReal.coe_nonneg τ))))

/-- Almost-sure forward invariance of the continuous-time trajectory $X_t(\omega) \in S$ for all
$t \ge 0$ simultaneously. -/
theorem ae_poissonPDMPTrajectory_mem (ρ₀ : Measure E) (μ : ℝ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν]
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E}
    (hS : MeasurableSet S)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hψ_meas : Measurable (Function.uncurry ψ))
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ S)
    (hΦ : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s → Φ s x ∈ S)
    (hψ : ∀ x ∈ S, ∀ᵐ m ∂ν, ψ x m ∈ S) :
    ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ ν, ∀ t : ℝ, 0 ≤ t → poissonPDMPTrajectory Φ ψ t ω ∈ S := by
  filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ ν,
    ae_poissonPDMPPostJump_mem ρ₀ μ ν hS hΦ_meas hψ_meas hρ₀ hΦ hψ] with ω ⟨_, htend⟩ hY t ht
  rw [poissonPDMPTrajectory_def]
  exact hΦ _ (hY _) _ (sub_nonneg.mpr (poissonPDMPCount_spec htend ht).1)

end IndependenceSplitting

end ProbabilityTheory

end
