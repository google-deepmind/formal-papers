module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonautonomous Difference Equations and Uniform Global Exponential Stability

This module develops foundational theory for discrete-time nonautonomous dynamical systems
$x_{k+1} = f_k(x_k)$ on arbitrary types and seminormed / normed additive commutative groups:

1. **Nonautonomous orbits and trajectory characterization**: `Dynamics.nonautonomousOrbit` defined
   recursively from an initial time $k_0 \in \mathbb{N}$ and state $x_0$, together with
   `Dynamics.nonautonomousOrbit_def`, `Dynamics.nonautonomousOrbit_zero`,
   `Dynamics.nonautonomousOrbit_succ`, `Dynamics.nonautonomousOrbit_add`,
   `Dynamics.isNonautonomousTrajectory_iff_eq_nonautonomousOrbit`, and
   `Dynamics.nonautonomousOrbit_congr`.
2. **Uniform global exponential stability (UGES)**: zero-start stability
   `Dynamics.IsDiscreteNonautonomousUGES` and uniform-in-initial-time stability
   `Dynamics.IsDiscreteNonautonomousUGESUniform`, with `_def`/`_iff` characterizations and the
   implication `Dynamics.IsDiscreteNonautonomousUGESUniform.isDiscreteNonautonomousUGES`.
3. **Exponential decay implies $\ell^p$ membership and norm convergence**:
   `Dynamics.memℓp_of_exp_decay` and `Dynamics.tendsto_norm_of_exp_decay`.
4. **Quadratic nonautonomous Lyapunov criterion**: given time-varying lower/upper quadratic
   bounds $\alpha \|x\|^2 \le V_k(x) \le \beta \|x\|^2$ ($\alpha, \beta > 0$) and one-step
   descent $V_{k+1}(f_k(x)) - V_k(x) \le -\gamma \|x\|^2$ ($\gamma > 0$), prove
   `Dynamics.isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov`,
   `Dynamics.isDiscreteNonautonomousUGES_of_quadraticLyapunov`,
   `Dynamics.memℓp_nonautonomousOrbit_of_quadraticLyapunov`, and
   `Dynamics.tendsto_norm_nonautonomousOrbit_of_quadraticLyapunov`.
5. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**: a genuinely time-varying planar
   contraction $f_k(x) = (\frac{1}{2} + \frac{1}{4(k+2)}) x$ with time-varying quadratic
   Lyapunov function $V_k(x) = (1 + (k + 1)^{-1}) \|x\|^2$ witnessing non-vacuity of the
   criterion, and a $\gamma = 0$ non-convergent witness proving sharpness of strict descent
   $0 < \gamma$.

## Main declarations

- `Dynamics.nonautonomousOrbit`, `Dynamics.nonautonomousOrbit_def`,
  `Dynamics.nonautonomousOrbit_zero`, `Dynamics.nonautonomousOrbit_succ`,
  `Dynamics.nonautonomousOrbit_add`,
  `Dynamics.isNonautonomousTrajectory_iff_eq_nonautonomousOrbit`,
  `Dynamics.nonautonomousOrbit_congr`.
- `Dynamics.IsDiscreteNonautonomousUGES`, `Dynamics.isDiscreteNonautonomousUGES_def`,
  `Dynamics.isDiscreteNonautonomousUGES_iff`, `Dynamics.IsDiscreteNonautonomousUGESUniform`,
  `Dynamics.isDiscreteNonautonomousUGESUniform_def`,
  `Dynamics.isDiscreteNonautonomousUGESUniform_iff`,
  `Dynamics.IsDiscreteNonautonomousUGESUniform.isDiscreteNonautonomousUGES`.
- `Dynamics.memℓp_of_exp_decay`, `Dynamics.tendsto_norm_of_exp_decay`.
- `Dynamics.isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov`,
  `Dynamics.isDiscreteNonautonomousUGES_of_quadraticLyapunov`,
  `Dynamics.memℓp_nonautonomousOrbit_of_quadraticLyapunov`,
  `Dynamics.tendsto_norm_nonautonomousOrbit_of_quadraticLyapunov`.
- `Dynamics.exists_isDiscreteNonautonomousUGESUniform_euclideanFinTwo`,
  `Dynamics.exists_not_tendsto_quadraticLyapunov_gamma_zero_euclideanFinTwo`.

## References

* Yingnan Cui, Anuradha M. Annaswamy, *Discrete-Time High Order Tuner With A Time-Varying
  Learning Rate*, arXiv:2303.10250 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology ENNReal

namespace Dynamics

/-! ### 1. Nonautonomous orbits and trajectory API -/

section Orbits

variable {E : Type*}

/-- Forward orbit of the discrete-time nonautonomous system $x_{k+1} = f_k(x_k)$ starting at
initial time `k₀` with initial state `x₀`, evaluated `n` steps later. -/
def nonautonomousOrbit (f : ℕ → E → E) (k₀ : ℕ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => f (k₀ + n) (nonautonomousOrbit f k₀ x₀ n)

/-- Definitional characterization of `Dynamics.nonautonomousOrbit` at `n + 1`. -/
theorem nonautonomousOrbit_def (f : ℕ → E → E) (k₀ : ℕ) (x₀ : E) :
    (nonautonomousOrbit f k₀ x₀ 0 = x₀) ∧
      ∀ n : ℕ, nonautonomousOrbit f k₀ x₀ (n + 1) =
        f (k₀ + n) (nonautonomousOrbit f k₀ x₀ n) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem nonautonomousOrbit_zero (f : ℕ → E → E) (k₀ : ℕ) (x₀ : E) :
    nonautonomousOrbit f k₀ x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem nonautonomousOrbit_succ (f : ℕ → E → E) (k₀ : ℕ) (x₀ : E) (n : ℕ) :
    nonautonomousOrbit f k₀ x₀ (n + 1) = f (k₀ + n) (nonautonomousOrbit f k₀ x₀ n) :=
  rfl

/-- Cocycle / semigroup shift property for `Dynamics.nonautonomousOrbit`. -/
@[simp, grind =]
theorem nonautonomousOrbit_add (f : ℕ → E → E) (k₀ : ℕ) (x₀ : E) (m n : ℕ) :
    nonautonomousOrbit f k₀ x₀ (m + n) =
      nonautonomousOrbit f (k₀ + m) (nonautonomousOrbit f k₀ x₀ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, nonautonomousOrbit_succ, nonautonomousOrbit_succ, ih, Nat.add_assoc]

/-- Any sequence `x : ℕ → E` satisfies the one-step nonautonomous recurrence starting at `k₀` if and
only if it agrees with `nonautonomousOrbit f k₀ (x 0)`. -/
@[simp]
theorem isNonautonomousTrajectory_iff_eq_nonautonomousOrbit
    (f : ℕ → E → E) (k₀ : ℕ) (x : ℕ → E) :
    (∀ n : ℕ, x (n + 1) = f (k₀ + n) (x n)) ↔ x = nonautonomousOrbit f k₀ (x 0) := by
  constructor
  · intro hrec
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [nonautonomousOrbit_succ, ← ih, hrec n]
  · intro hx n
    conv_lhs => rw [hx]
    rw [nonautonomousOrbit_succ, ← hx]

/-- Congruence of `Dynamics.nonautonomousOrbit` under time-wise agreement of step maps on times
`≥ k₀`. -/
theorem nonautonomousOrbit_congr {f g : ℕ → E → E} {k₀ : ℕ} {x₀ : E}
    (hfg : ∀ k ≥ k₀, ∀ x : E, f k x = g k x) (n : ℕ) :
    nonautonomousOrbit f k₀ x₀ n = nonautonomousOrbit g k₀ x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nonautonomousOrbit_succ, nonautonomousOrbit_succ, ih]
    exact hfg (k₀ + n) (Nat.le_add_right k₀ n) _

end Orbits

/-! ### 2. Uniform global exponential stability definitions and basic API -/

section UGESDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A discrete-time nonautonomous system $x_{k+1} = f_k(x_k)$ on a seminormed additive commutative
group `E` is **uniformly globally exponentially stable (from initial time `0`)** if there exist
constants `c₁ > 0` and `c₂ > 1` such that every trajectory starting from `x₀` at time `0` satisfies
`‖nonautonomousOrbit f 0 x₀ k‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * k)` for all `k : ℕ`. -/
def IsDiscreteNonautonomousUGES (f : ℕ → E → E) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 1, ∀ (x₀ : E) (k : ℕ),
    ‖nonautonomousOrbit f 0 x₀ k‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * k)

/-- Definitional equality for `Dynamics.IsDiscreteNonautonomousUGES`. -/
theorem isDiscreteNonautonomousUGES_def (f : ℕ → E → E) :
    IsDiscreteNonautonomousUGES f =
      (∃ c₁ > 0, ∃ c₂ > 1, ∀ (x₀ : E) (k : ℕ),
        ‖nonautonomousOrbit f 0 x₀ k‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * k)) :=
  rfl

@[simp, grind =]
theorem isDiscreteNonautonomousUGES_iff {f : ℕ → E → E} :
    IsDiscreteNonautonomousUGES f ↔
      ∃ c₁ > 0, ∃ c₂ > 1, ∀ (x₀ : E) (k : ℕ),
        ‖nonautonomousOrbit f 0 x₀ k‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * k) :=
  Iff.rfl

/-- A discrete-time nonautonomous system $x_{k+1} = f_k(x_k)$ on a seminormed additive commutative
group `E` is **uniformly globally exponentially stable uniformly in initial time** if there exist
constants `c₁ > 0` and `c₂ > 1` independent of `k₀` and `x₀` such that
`‖nonautonomousOrbit f k₀ x₀ n‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * n)` for all `k₀ n : ℕ` and
`x₀ : E`. -/
def IsDiscreteNonautonomousUGESUniform (f : ℕ → E → E) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 1, ∀ (k₀ : ℕ) (x₀ : E) (n : ℕ),
    ‖nonautonomousOrbit f k₀ x₀ n‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * n)

/-- Definitional equality for `Dynamics.IsDiscreteNonautonomousUGESUniform`. -/
theorem isDiscreteNonautonomousUGESUniform_def (f : ℕ → E → E) :
    IsDiscreteNonautonomousUGESUniform f =
      (∃ c₁ > 0, ∃ c₂ > 1, ∀ (k₀ : ℕ) (x₀ : E) (n : ℕ),
        ‖nonautonomousOrbit f k₀ x₀ n‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * n)) :=
  rfl

@[simp, grind =]
theorem isDiscreteNonautonomousUGESUniform_iff {f : ℕ → E → E} :
    IsDiscreteNonautonomousUGESUniform f ↔
      ∃ c₁ > 0, ∃ c₂ > 1, ∀ (k₀ : ℕ) (x₀ : E) (n : ℕ),
        ‖nonautonomousOrbit f k₀ x₀ n‖ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * n) :=
  Iff.rfl

/-- Uniform-in-initial-time UGES implies zero-start UGES by specializing at `k₀ = 0`. -/
theorem IsDiscreteNonautonomousUGESUniform.isDiscreteNonautonomousUGES {f : ℕ → E → E}
    (hf : IsDiscreteNonautonomousUGESUniform f) :
    IsDiscreteNonautonomousUGES f := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ := hf
  exact ⟨c₁, hc₁, c₂, hc₂, fun x₀ k ↦ hbound 0 x₀ k⟩

end UGESDefs

/-! ### 3. Exponential decay implies `Memℓp` and norm convergence to `0` -/

section ExpDecayLp

/-- Any sequence `x : ℕ → E` in a seminormed group satisfying an exponential decay bound
`‖x k‖ ≤ C * Real.exp (-c₂⁻¹ * k)` with `0 < c₂` satisfies `‖x k‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_of_exp_decay {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {c₂ C : ℝ} (hc₂ : 0 < c₂) (hbound : ∀ k : ℕ, ‖x k‖ ≤ C * Real.exp (-c₂⁻¹ * k)) :
    Tendsto (fun k : ℕ ↦ ‖x k‖) atTop (𝓝 0) := by
  have hneg : -c₂⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hc₂)
  have hbot : Tendsto (fun k : ℕ ↦ -c₂⁻¹ * (k : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg hneg).mpr tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun k : ℕ ↦ C * Real.exp (-c₂⁻¹ * k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hbot).const_mul C
  exact squeeze_zero (fun k ↦ norm_nonneg (x k)) hbound hexp

/-- Any sequence `x : ℕ → E` in a normed additive commutative group satisfying
`‖x k‖ ≤ C * Real.exp (-c₂⁻¹ * k)` with `0 < c₂` and `0 ≤ C` belongs to `ℓ^p(ℕ, E)` (`Memℓp x p`)
for every exponent `p : ℝ≥0∞` with `1 ≤ p` (including `p = ∞`), and satisfies `‖x k‖ → 0`. -/
theorem memℓp_of_exp_decay {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {c₂ C : ℝ} (hc₂ : 0 < c₂) (hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, ‖x k‖ ≤ C * Real.exp (-c₂⁻¹ * k))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Memℓp x p ∧ Tendsto (fun k : ℕ ↦ ‖x k‖) atTop (𝓝 0) := by
  refine ⟨?_, tendsto_norm_of_exp_decay hc₂ hbound⟩
  have hr_nn : 0 ≤ Real.exp (-c₂⁻¹) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-c₂⁻¹) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hc₂))
  have hbound₁ : ∀ k : ℕ, ‖x k‖ ≤ C * (Real.exp (-c₂⁻¹)) ^ k := by
    intro k
    calc ‖x k‖ ≤ C * Real.exp (-c₂⁻¹ * k) := hbound k
      _ = C * Real.exp ((k : ℕ) * (-c₂⁻¹)) := by ring_nf
      _ = C * (Real.exp (-c₂⁻¹)) ^ k := by rw [Real.exp_natCast_mul]
  have hmem₁ : Memℓp x 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hsum : Summable (fun k : ℕ ↦ C * (Real.exp (-c₂⁻¹)) ^ k) :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left C
    have htsum : ∀ s : Finset ℕ, ∑ k ∈ s, ‖x k‖ ≤ ∑' k : ℕ, C * (Real.exp (-c₂⁻¹)) ^ k :=
      fun s ↦
        (Finset.sum_le_sum fun k _ ↦ hbound₁ k).trans
          (hsum.sum_le_tsum s fun k _ ↦ mul_nonneg hC (pow_nonneg hr_nn k))
    exact summable_of_sum_le (fun k ↦ norm_nonneg (x k)) htsum
  exact hmem₁.of_exponent_ge hp

end ExpDecayLp

/-! ### 4. Quadratic nonautonomous Lyapunov criterion for UGES -/

section QuadraticLyapunov

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma one_sub_div_nonneg_of_le {β γ : ℝ} (hβ : 0 < β) (hγβ : γ ≤ β) :
    0 ≤ 1 - γ / β := by
  rw [sub_nonneg, div_le_one hβ]
  exact hγβ

private lemma one_sub_div_lt_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    1 - γ / β < 1 := by
  linarith [div_pos hγ hβ]

private lemma quadraticLyapunov_descent_sub {f : ℕ → E → E} {V : ℕ → E → ℝ}
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2) :
    ∀ k x, V (k + 1) (f k x) ≤ (1 - γ / β) * V k x := by
  intro k x
  have hV_nn : 0 ≤ V k x := (mul_nonneg hα.le (sq_nonneg ‖x‖)).trans (hlo k x)
  have hdiv : (γ / β) * V k x ≤ γ * ‖x‖ ^ 2 := by
    calc (γ / β) * V k x
        ≤ (γ / β) * (β * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hhi k x) (div_nonneg hγ.le hβ.le)
      _ = γ * ‖x‖ ^ 2 := by
          field_simp [hβ.ne']
  have h1 := hdec k x
  linarith

private lemma quadraticLyapunov_iterate_le_of_lt {f : ℕ → E → E} {V : ℕ → E → ℝ}
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hγβ : γ ≤ β)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2)
    (k₀ : ℕ) (x₀ : E) (n : ℕ) :
    V (k₀ + n) (nonautonomousOrbit f k₀ x₀ n) ≤ (1 - γ / β) ^ n * V k₀ x₀ := by
  have hstep := quadraticLyapunov_descent_sub hα hβ hγ hlo hhi hdec
  have hρ_nn : 0 ≤ 1 - γ / β := one_sub_div_nonneg_of_le hβ hγβ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonautonomousOrbit_succ, ← Nat.add_assoc]
    calc V (k₀ + n + 1) (f (k₀ + n) (nonautonomousOrbit f k₀ x₀ n))
        ≤ (1 - γ / β) * V (k₀ + n) (nonautonomousOrbit f k₀ x₀ n) :=
          hstep (k₀ + n) (nonautonomousOrbit f k₀ x₀ n)
      _ ≤ (1 - γ / β) * ((1 - γ / β) ^ n * V k₀ x₀) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = (1 - γ / β) ^ (n + 1) * V k₀ x₀ := by ring

private lemma quadraticLyapunov_orbit_zero_of_le {f : ℕ → E → E} {V : ℕ → E → ℝ}
    {α β γ : ℝ} (hα : 0 < α) (hβγ : β ≤ γ)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2)
    (k₀ : ℕ) (x₀ : E) {n : ℕ} (hn : 1 ≤ n) :
    ‖nonautonomousOrbit f k₀ x₀ n‖ = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨m, rfl⟩
  rw [nonautonomousOrbit_succ]
  have hstep := hdec (k₀ + m) (nonautonomousOrbit f k₀ x₀ m)
  have hhi_m := hhi (k₀ + m) (nonautonomousOrbit f k₀ x₀ m)
  have hlo_succ := hlo (k₀ + m + 1) (f (k₀ + m) (nonautonomousOrbit f k₀ x₀ m))
  have hV_nonpos : V (k₀ + m + 1) (f (k₀ + m) (nonautonomousOrbit f k₀ x₀ m)) ≤ 0 := by
    have hdiff : (β - γ) * ‖nonautonomousOrbit f k₀ x₀ m‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβγ) (sq_nonneg _)
    linarith
  have hsq_nonpos : α * ‖f (k₀ + m) (nonautonomousOrbit f k₀ x₀ m)‖ ^ 2 ≤ 0 :=
    hlo_succ.trans hV_nonpos
  have hsq_zero : ‖f (k₀ + m) (nonautonomousOrbit f k₀ x₀ m)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖f (k₀ + m) (nonautonomousOrbit f k₀ x₀ m)‖]
  exact sq_eq_zero_iff.mp hsq_zero

/-- **Quadratic nonautonomous Lyapunov criterion (uniform in initial time)**:
if `V : ℕ → E → ℝ` satisfies quadratic bounds `α * ‖x‖ ^ 2 ≤ V k x ≤ β * ‖x‖ ^ 2` with
`0 < α`, `0 < β`, and strict one-step descent `V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2` with
`0 < γ`, then `f` is uniformly globally exponentially stable uniformly in initial time `k₀`. -/
theorem isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov
    {f : ℕ → E → E} {V : ℕ → E → ℝ} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2) :
    IsDiscreteNonautonomousUGESUniform f := by
  by_cases hγβ : γ < β
  · let ρ : ℝ := 1 - γ / β
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]
      rw [sub_pos, div_lt_one hβ]
      exact hγβ
    have hρ_lt : ρ < 1 := one_sub_div_lt_one hβ hγ
    have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
    have hneglog_pos : 0 < -Real.log ρ := neg_pos.mpr hlog_neg
    let c₁ : ℝ := √(β / α)
    have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (div_pos hβ hα)
    let c₂ : ℝ := max 2 (2 / (-Real.log ρ) + 1)
    have hc₂_gt_one : 1 < c₂ := by
      have h2 : (1 : ℝ) < 2 := by norm_num
      exact h2.trans_le (le_max_left _ _)
    have hc₂_ge : 2 / (-Real.log ρ) ≤ c₂ := by
      have hle : 2 / (-Real.log ρ) ≤ 2 / (-Real.log ρ) + 1 := le_add_of_nonneg_right zero_le_one
      exact hle.trans (le_max_right _ _)
    have hinv_le : c₂⁻¹ ≤ (-Real.log ρ) / 2 := by
      have h1 : (2 / (-Real.log ρ))⁻¹ = (-Real.log ρ) / 2 := by
        field_simp [hneglog_pos.ne']
      rw [← h1]
      exact inv_anti₀ (div_pos zero_lt_two hneglog_pos) hc₂_ge
    have hlog_div : (Real.log ρ) / 2 ≤ -c₂⁻¹ := by linarith
    refine ⟨c₁, hc₁_pos, c₂, hc₂_gt_one, fun k₀ x₀ n ↦ ?_⟩
    have hV_n : V (k₀ + n) (nonautonomousOrbit f k₀ x₀ n) ≤ ρ ^ n * (β * ‖x₀‖ ^ 2) := by
      calc V (k₀ + n) (nonautonomousOrbit f k₀ x₀ n)
          ≤ ρ ^ n * V k₀ x₀ :=
            quadraticLyapunov_iterate_le_of_lt hα hβ hγ hγβ.le hlo hhi hdec k₀ x₀ n
        _ ≤ ρ ^ n * (β * ‖x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hhi k₀ x₀) (pow_nonneg hρ_pos.le n)
    have hnorm_sq :
        ‖nonautonomousOrbit f k₀ x₀ n‖ ^ 2 ≤ (β / α) * ρ ^ n * ‖x₀‖ ^ 2 := by
      have h1 : α * ‖nonautonomousOrbit f k₀ x₀ n‖ ^ 2 ≤ ρ ^ n * (β * ‖x₀‖ ^ 2) :=
        (hlo (k₀ + n) _).trans hV_n
      have h2 : ‖nonautonomousOrbit f k₀ x₀ n‖ ^ 2 ≤ (ρ ^ n * (β * ‖x₀‖ ^ 2)) / α :=
        (le_div_iff₀ hα).mpr (by linarith)
      calc ‖nonautonomousOrbit f k₀ x₀ n‖ ^ 2
          ≤ (ρ ^ n * (β * ‖x₀‖ ^ 2)) / α := h2
        _ = (β / α) * ρ ^ n * ‖x₀‖ ^ 2 := by ring
    have hsqrt_le : ‖nonautonomousOrbit f k₀ x₀ n‖ ≤ c₁ * ‖x₀‖ * √(ρ ^ n) := by
      have hsq_eq : (c₁ * ‖x₀‖ * √(ρ ^ n)) ^ 2 = (β / α) * ρ ^ n * ‖x₀‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hβ hα).le,
          Real.sq_sqrt (pow_nonneg hρ_pos.le n)]
        ring
      rw [← hsq_eq] at hnorm_sq
      exact le_of_sq_le_sq hnorm_sq (by positivity)
    have hsqrt_exp : √(ρ ^ n) ≤ Real.exp (-c₂⁻¹ * n) := by
      have hlog_pow : √(ρ ^ n) = Real.exp ((n : ℝ) * ((Real.log ρ) / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_log (pow_pos hρ_pos n), ← Real.exp_mul,
          Real.log_pow]
        ring_nf
      rw [hlog_pow, Real.exp_le_exp]
      have hmul : (n : ℝ) * ((Real.log ρ) / 2) ≤ (n : ℝ) * (-c₂⁻¹) :=
        mul_le_mul_of_nonneg_left hlog_div (Nat.cast_nonneg n)
      linarith
    calc ‖nonautonomousOrbit f k₀ x₀ n‖
        ≤ c₁ * ‖x₀‖ * √(ρ ^ n) := hsqrt_le
      _ ≤ c₁ * ‖x₀‖ * Real.exp (-c₂⁻¹ * n) :=
          mul_le_mul_of_nonneg_left hsqrt_exp (mul_nonneg hc₁_pos.le (norm_nonneg x₀))
  · have hβγ : β ≤ γ := not_lt.mp hγβ
    have hc₁_ge : 1 ≤ max 1 (β / α) := le_max_left _ _
    refine ⟨max 1 (β / α), zero_lt_one.trans_le hc₁_ge, 2, one_lt_two, fun k₀ x₀ n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [nonautonomousOrbit_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg x₀) hc₁_ge
    · rw [quadraticLyapunov_orbit_zero_of_le hα hβγ hlo hhi hdec k₀ x₀ hn]
      positivity

/-- **Quadratic nonautonomous Lyapunov criterion (zero-start UGES)**:
if `V : ℕ → E → ℝ` satisfies `α * ‖x‖ ^ 2 ≤ V k x ≤ β * ‖x‖ ^ 2` (`0 < α`, `0 < β`) and
`V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2` (`0 < γ`), then `IsDiscreteNonautonomousUGES f`. -/
theorem isDiscreteNonautonomousUGES_of_quadraticLyapunov
    {f : ℕ → E → E} {V : ℕ → E → ℝ} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2) :
    IsDiscreteNonautonomousUGES f :=
  (isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov
    hα hβ hγ hlo hhi hdec).isDiscreteNonautonomousUGES

/-- Under the hypotheses of the quadratic nonautonomous Lyapunov criterion, every forward orbit
`nonautonomousOrbit f k₀ x₀` has `‖nonautonomousOrbit f k₀ x₀ n‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_nonautonomousOrbit_of_quadraticLyapunov
    {f : ℕ → E → E} {V : ℕ → E → ℝ} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2)
    (k₀ : ℕ) (x₀ : E) :
    Tendsto (fun n : ℕ ↦ ‖nonautonomousOrbit f k₀ x₀ n‖) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ :=
    isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov hα hβ hγ hlo hhi hdec
  exact tendsto_norm_of_exp_decay (zero_lt_one.trans hc₂) (fun n ↦ hbound k₀ x₀ n)

end QuadraticLyapunov

section QuadraticLyapunovNormed

/-- Under the hypotheses of the quadratic nonautonomous Lyapunov criterion on a normed additive
commutative group `E`, every forward orbit `nonautonomousOrbit f k₀ x₀` belongs to `ℓ^p(ℕ, E)`
(`Memℓp (nonautonomousOrbit f k₀ x₀) p`) for all `1 ≤ p` (including `p = ∞`) and converges in norm
to `0`. -/
theorem memℓp_nonautonomousOrbit_of_quadraticLyapunov
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E → E} {V : ℕ → E → ℝ} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlo : ∀ k x, α * ‖x‖ ^ 2 ≤ V k x)
    (hhi : ∀ k x, V k x ≤ β * ‖x‖ ^ 2)
    (hdec : ∀ k x, V (k + 1) (f k x) - V k x ≤ -γ * ‖x‖ ^ 2)
    (k₀ : ℕ) (x₀ : E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Memℓp (nonautonomousOrbit f k₀ x₀) p ∧
      Tendsto (fun n : ℕ ↦ ‖nonautonomousOrbit f k₀ x₀ n‖) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ :=
    isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov hα hβ hγ hlo hhi hdec
  exact memℓp_of_exp_decay (zero_lt_one.trans hc₂) (mul_nonneg hc₁.le (norm_nonneg x₀))
    (fun n ↦ hbound k₀ x₀ n) hp

end QuadraticLyapunovNormed

/-! ### 5. Nontrivial `EuclideanSpace ℝ (Fin 2)` positive and sharpness witnesses -/

section Witnesses

private noncomputable def timeVaryingHalfMap (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ))) • x

private noncomputable def timeVaryingQuadLyap (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + 1 / (k + 1 : ℝ)) * ‖x‖ ^ 2

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the genuinely time-varying
contraction `f k x = (1 / 2 + 1 / (4 * (k + 2))) • x` with time-varying quadratic Lyapunov
function `V k x = (1 + 1 / (k + 1 : ℝ)) * ‖x‖ ^ 2` satisfies
`1 * ‖x‖ ^ 2 ≤ V k x ≤ 2 * ‖x‖ ^ 2` and `V (k + 1) (f k x) - V k x ≤ -(1 / 4) * ‖x‖ ^ 2`,
proving UGES, uniform UGES, and `Memℓp` for every `p ≥ 1`. -/
theorem exists_isDiscreteNonautonomousUGESUniform_euclideanFinTwo :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsDiscreteNonautonomousUGESUniform f ∧
        IsDiscreteNonautonomousUGES f ∧
        (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
          1 * ‖x‖ ^ 2 ≤ V k x ∧ V k x ≤ 2 * ‖x‖ ^ 2 ∧
            V (k + 1) (f k x) - V k x ≤ -(1 / 4 : ℝ) * ‖x‖ ^ 2) ∧
        ∀ (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) {p : ℝ≥0∞}, 1 ≤ p →
          Memℓp (nonautonomousOrbit f k₀ x₀) p := by
  refine ⟨timeVaryingHalfMap, timeVaryingQuadLyap, ?_⟩
  have hlo : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)), 1 * ‖x‖ ^ 2 ≤ timeVaryingQuadLyap k x := by
    intro k x
    dsimp only [timeVaryingQuadLyap]
    have hcoeff : (1 : ℝ) ≤ 1 + 1 / (k + 1 : ℝ) := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hhi : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)), timeVaryingQuadLyap k x ≤ 2 * ‖x‖ ^ 2 := by
    intro k x
    dsimp only [timeVaryingQuadLyap]
    have hk_ge : (1 : ℝ) ≤ (k + 1 : ℝ) := by
      norm_cast
      omega
    have hinv : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge (by positivity)
    have hcoeff : 1 + 1 / (k + 1 : ℝ) ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hdec : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      timeVaryingQuadLyap (k + 1) (timeVaryingHalfMap k x) - timeVaryingQuadLyap k x ≤
        -(1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    intro k x
    dsimp only [timeVaryingQuadLyap, timeVaryingHalfMap]
    have hrate_nn : 0 ≤ (1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ)) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hrate_nn]
    have hk2_ge : (2 : ℝ) ≤ (k + 2 : ℝ) := by
      norm_cast
      omega
    have hrate_le : (1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ)) ≤ 5 / 8 := by
      have hdiv : 1 / (4 * (k + 2 : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hrate_sq : ((1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ))) ^ 2 ≤ 25 / 64 := by
      nlinarith
    have hV_succ_le : 1 + 1 / ((k + 1 : ℕ) + 1 : ℝ) ≤ 3 / 2 := by
      have hk_succ_ge : (2 : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by
        norm_cast
        omega
      have hdiv : 1 / ((k + 1 : ℕ) + 1 : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hV_curr_ge : (1 : ℝ) ≤ 1 + 1 / (k + 1 : ℝ) := le_add_of_nonneg_right (by positivity)
    have hcoeff :
        (1 + 1 / ((k + 1 : ℕ) + 1 : ℝ)) * ((1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ))) ^ 2 -
          (1 + 1 / (k + 1 : ℝ)) ≤ -(1 / 4 : ℝ) := by
      have hprod :
          (1 + 1 / ((k + 1 : ℕ) + 1 : ℝ)) * ((1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ))) ^ 2 ≤
            (3 / 2 : ℝ) * (25 / 64) :=
        mul_le_mul hV_succ_le hrate_sq (sq_nonneg _) (by positivity)
      linarith
    calc (1 + 1 / ((k + 1 : ℕ) + 1 : ℝ)) *
            (((1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ))) * ‖x‖) ^ 2 -
          (1 + 1 / (k + 1 : ℝ)) * ‖x‖ ^ 2
        = ((1 + 1 / ((k + 1 : ℕ) + 1 : ℝ)) * ((1 : ℝ) / 2 + 1 / (4 * (k + 2 : ℝ))) ^ 2 -
            (1 + 1 / (k + 1 : ℝ))) * ‖x‖ ^ 2 := by ring
      _ ≤ -(1 / 4 : ℝ) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hugesU := isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov
    zero_lt_one zero_lt_two (by norm_num : (0 : ℝ) < 1 / 4) hlo hhi hdec
  have huges := hugesU.isDiscreteNonautonomousUGES
  refine ⟨hugesU, huges, fun k x ↦ ⟨hlo k x, hhi k x, hdec k x⟩, fun k₀ x₀ p hp ↦ ?_⟩
  exact (memℓp_nonautonomousOrbit_of_quadraticLyapunov
    zero_lt_one zero_lt_two (by norm_num : (0 : ℝ) < 1 / 4) hlo hhi hdec k₀ x₀ hp).1

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`: when `γ = 0`, the identity system
`f k x = x` with `V k x = ‖x‖ ^ 2` satisfies `1 * ‖x‖ ^ 2 ≤ V k x ≤ 1 * ‖x‖ ^ 2` and
`V (k + 1) (f k x) - V k x ≤ -0 * ‖x‖ ^ 2`, yet nonzero orbits are constant and neither converge to
`0` nor satisfy `IsDiscreteNonautonomousUGES`. -/
theorem exists_not_tendsto_quadraticLyapunov_gamma_zero_euclideanFinTwo :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
        1 * ‖x‖ ^ 2 ≤ V k x ∧ V k x ≤ 1 * ‖x‖ ^ 2 ∧
          V (k + 1) (f k x) - V k x ≤ -(0 : ℝ) * ‖x‖ ^ 2) ∧
        (∃ x₀ : EuclideanSpace ℝ (Fin 2),
          ¬ Tendsto (fun k : ℕ ↦ ‖nonautonomousOrbit f 0 x₀ k‖) atTop (𝓝 0)) ∧
        ¬ IsDiscreteNonautonomousUGES f := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let V : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ ‖x‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      simp [x₀, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg x₀]
  have horbit : ∀ k : ℕ, nonautonomousOrbit f 0 x₀ k = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [f, nonautonomousOrbit_succ] using ih
  have hnot_lim : ¬ Tendsto (fun k : ℕ ↦ ‖nonautonomousOrbit f 0 x₀ k‖) atTop (𝓝 0) := by
    intro hlim
    have hconst : (fun k : ℕ ↦ ‖nonautonomousOrbit f 0 x₀ k‖) = fun _ ↦ (1 : ℝ) := by
      ext k
      rw [horbit k, hx₀_norm]
    rw [hconst] at hlim
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
    norm_num at h10
  have hnot_uges : ¬ IsDiscreteNonautonomousUGES f := by
    intro huges
    obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ := huges
    have hlim : Tendsto (fun k : ℕ ↦ ‖nonautonomousOrbit f 0 x₀ k‖) atTop (𝓝 0) :=
      tendsto_norm_of_exp_decay (zero_lt_one.trans hc₂) (fun k ↦ hbound x₀ k)
    exact hnot_lim hlim
  refine ⟨f, V, fun k x ↦ ⟨by simp [V], by simp [V], by simp [f, V]⟩, ⟨x₀, hnot_lim⟩, hnot_uges⟩

end Witnesses

end Dynamics
