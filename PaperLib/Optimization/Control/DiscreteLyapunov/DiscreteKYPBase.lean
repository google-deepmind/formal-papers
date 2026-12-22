module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.OutputGain
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Chain
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import TauCeti.LinearAlgebra.Matrix.MulVec.IntegralRecovery
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution

/-!
# Discrete-Time Signal Energies, Output-to-Output Gain, and KYP Weak Duality

Discrete-time $\ell_2$ output-to-output gain (`namespace Dynamics`), Schur stability under
similarity, reindexing, and block triangularization, discrete-time KYP block matrices, and
unconditional KYP weak duality (`namespace Matrix`).

## Main declarations

- `Dynamics.dtOutput`, `Dynamics.dtForcedOutput`, `Dynamics.dtTruncatedL2EnergySq`,
  `Dynamics.dtL2EnergySq`, `Dynamics.dtVanishingStateSubmodule`, `Dynamics.dtUnitPrimalOutputGain`,
  `Dynamics.dtUnitPrimalOutputGain_eq_dualOutputGain`, `Dynamics.dtUnitPrimalOutputGain_eq_iSup`,
  `Dynamics.dtL2EnergySq_le_mul_dtUnitPrimalOutputGain`.
- `Matrix.isSchurStable_conj`, `Matrix.isSchurStable_reindex`, `Matrix.isSchurStable_fromBlocks`.
- `Matrix.dtKypBlock`, `Matrix.dtOogSupply`, `Matrix.dtOogKypMatrix`,
  `Matrix.dtTruncatedL2EnergySq_le_of_dtOogKypMatrix`, `Matrix.dtL2EnergySq_le_of_dtOogKypMatrix`,
  `Matrix.dtUnitPrimalOutputGain_le_of_dtOogKypMatrix`.

## References

* Sribalaji C. Anand, André M. H. Teixeira, Anders Ahlén, *Risk assessment and optimal
  allocation of security measures under stealthy false data injection attacks*, arXiv:2207.04860
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ENNReal Topology Matrix

namespace Dynamics

section DiscreteOutput

variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Linear state-space output readout $y[k] = C x[k] + D u[k]$. -/
def dtOutput (C : Matrix p n R) (D : Matrix p m R) (x : ℕ → n → R) (u : ℕ → m → R) (k : ℕ) :
    p → R := C *ᵥ x k + D *ᵥ u k

/-- Pointwise evaluation of `Dynamics.dtOutput`. -/
@[simp, grind =] theorem dtOutput_apply (C : Matrix p n R) (D : Matrix p m R) (x : ℕ → n → R)
    (u : ℕ → m → R) (k : ℕ) : dtOutput C D x u k = C *ᵥ x k + D *ᵥ u k := rfl

/-- Forced discrete-time output $y[k] = C x(k; A, B, x_0, u) + D u[k]$. -/
def dtForcedOutput (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (D : Matrix p m R)
    (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) : p → R :=
  dtOutput C D (Matrix.controlTrajectory A B x₀ u) u k

/-- Pointwise evaluation of `Dynamics.dtForcedOutput`. -/
@[simp, grind =] theorem dtForcedOutput_apply (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    dtForcedOutput A B C D x₀ u k = C *ᵥ Matrix.controlTrajectory A B x₀ u k + D *ᵥ u k := rfl

/-- Under zero initial state and zero control, `Dynamics.dtForcedOutput` vanishes identically. -/
@[simp] theorem dtForcedOutput_zero_init_zero_control (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) : dtForcedOutput A B C D 0 0 = 0 :=
  funext fun _ ↦ by simp [Matrix.controlTrajectory_zero_init_zero_control]

/-- Joint additivity of `Dynamics.dtForcedOutput` in initial state and control input. -/
theorem dtForcedOutput_add (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (x₀ y₀ : n → R) (u v : ℕ → m → R) (k : ℕ) :
    dtForcedOutput A B C D (x₀ + y₀) (u + v) k =
      dtForcedOutput A B C D x₀ u k + dtForcedOutput A B C D y₀ v k := by
  simp only [dtForcedOutput_apply, Matrix.controlTrajectory_add, Matrix.mulVec_add, Pi.add_apply]
  abel

/-- Joint scalar homogeneity of `Dynamics.dtForcedOutput` in initial state and control input. -/
theorem dtForcedOutput_smul (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (c : R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    dtForcedOutput A B C D (c • x₀) (c • u) k = c • dtForcedOutput A B C D x₀ u k := by
  simp only [dtForcedOutput_apply, Matrix.controlTrajectory_smul, Pi.smul_apply, Matrix.mulVec_smul,
    smul_add]

/-- Causality of `Dynamics.dtForcedOutput`: agreeing controls for `t ≤ k` agree at step `k`. -/
theorem dtForcedOutput_congr_control {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {x₀ : n → R} {u v : ℕ → m → R} {k : ℕ} (huv : ∀ t ≤ k, u t = v t) :
    dtForcedOutput A B C D x₀ u k = dtForcedOutput A B C D x₀ v k := by
  simp only [dtForcedOutput_apply]
  rw [Matrix.controlTrajectory_congr fun t ht ↦ huv t ht.le, huv k le_rfl]

end DiscreteOutput

section DiscreteL2Energy

variable {q : Type*} [Fintype q]

/-- Finite-horizon discrete-time squared $\ell_2$ energy $\sum_{k=0}^{N-1} y[k] \cdot y[k]$. -/
def dtTruncatedL2EnergySq (y : ℕ → q → ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, (y k) ⬝ᵥ (y k)

/-- Unfolding formula for `Dynamics.dtTruncatedL2EnergySq`. -/
theorem dtTruncatedL2EnergySq_def (y : ℕ → q → ℝ) (N : ℕ) :
    dtTruncatedL2EnergySq y N = ∑ k ∈ Finset.range N, (y k) ⬝ᵥ (y k) := rfl

/-- Zero-horizon truncated discrete $\ell_2$ energy vanishes. -/
@[simp, grind =] theorem dtTruncatedL2EnergySq_zero_right (y : ℕ → q → ℝ) :
    dtTruncatedL2EnergySq y 0 = 0 := by simp [dtTruncatedL2EnergySq]

/-- Truncated discrete $\ell_2$ energy of the zero sequence vanishes. -/
@[simp, grind =] theorem dtTruncatedL2EnergySq_zero (N : ℕ) :
    dtTruncatedL2EnergySq (0 : ℕ → q → ℝ) N = 0 := by simp [dtTruncatedL2EnergySq]

/-- One-step recursion for `Dynamics.dtTruncatedL2EnergySq`. -/
theorem dtTruncatedL2EnergySq_succ (y : ℕ → q → ℝ) (N : ℕ) :
    dtTruncatedL2EnergySq y (N + 1) = dtTruncatedL2EnergySq y N + (y N) ⬝ᵥ (y N) :=
  Finset.sum_range_succ _ N

/-- Nonnegativity of `Dynamics.dtTruncatedL2EnergySq`. -/
theorem dtTruncatedL2EnergySq_nonneg (y : ℕ → q → ℝ) (N : ℕ) : 0 ≤ dtTruncatedL2EnergySq y N :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Monotonicity of `Dynamics.dtTruncatedL2EnergySq` in the horizon `N`. -/
theorem dtTruncatedL2EnergySq_mono (y : ℕ → q → ℝ) : Monotone (dtTruncatedL2EnergySq y) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Infinite-horizon discrete-time squared $\ell_2$ energy valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def dtL2EnergySq (y : ℕ → q → ℝ) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal ((y k) ⬝ᵥ (y k))

/-- Infinite-horizon discrete $\ell_2$ energy of the zero sequence vanishes. -/
@[simp, grind =] theorem dtL2EnergySq_zero : dtL2EnergySq (0 : ℕ → q → ℝ) = 0 := by
  simp [dtL2EnergySq]

/-- Quadratic scaling of `Dynamics.dtL2EnergySq` under `c • y`. -/
theorem dtL2EnergySq_smul (c : ℝ) (y : ℕ → q → ℝ) :
    dtL2EnergySq (c • y) = ENNReal.ofReal (c ^ 2) * dtL2EnergySq y := by
  rw [dtL2EnergySq, dtL2EnergySq, ← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by
    rw [← ENNReal.ofReal_mul (sq_nonneg c), Pi.smul_apply, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]

/-- Supremum formula identifying `dtL2EnergySq y` with
`⨆ N, ENNReal.ofReal (dtTruncatedL2EnergySq y N)`. -/
theorem dtL2EnergySq_eq_iSup (y : ℕ → q → ℝ) :
    dtL2EnergySq y = ⨆ N : ℕ, ENNReal.ofReal (dtTruncatedL2EnergySq y N) := by
  rw [dtL2EnergySq, ENNReal.tsum_eq_iSup_nat]; exact iSup_congr fun N ↦
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).symm

/-- Every finite-horizon truncated energy is bounded above by `dtL2EnergySq y`. -/
theorem ofReal_dtTruncatedL2EnergySq_le_dtL2EnergySq (y : ℕ → q → ℝ) (N : ℕ) :
    ENNReal.ofReal (dtTruncatedL2EnergySq y N) ≤ dtL2EnergySq y :=
  dtL2EnergySq_eq_iSup y ▸ le_iSup (fun M ↦ ENNReal.ofReal (dtTruncatedL2EnergySq y M)) N

/-- Finite-horizon bound characterization of `dtL2EnergySq y ≤ ENNReal.ofReal c` for `c ≥ 0`. -/
theorem dtL2EnergySq_le_ofReal_iff (y : ℕ → q → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    dtL2EnergySq y ≤ ENNReal.ofReal c ↔ ∀ N : ℕ, dtTruncatedL2EnergySq y N ≤ c := by
  simp only [dtL2EnergySq_eq_iSup, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hc]

/-- `dtL2EnergySq` satisfies `Dynamics.IsQuadraticEnergy`. -/
theorem isQuadraticEnergy_dtL2EnergySq : IsQuadraticEnergy (dtL2EnergySq (q := q)) :=
  ⟨dtL2EnergySq_zero, dtL2EnergySq_smul⟩

end DiscreteL2Energy

section DiscreteOOG

variable {n m p₁ p₂ : Type*} [Fintype n] [Fintype m]

/-- The $\mathbb{R}$-submodule of control inputs `u : ℕ → m → ℝ` whose zero-initial-state
trajectory converges to `0` as `k → ∞`. -/
def dtVanishingStateSubmodule (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Submodule ℝ (ℕ → m → ℝ) where
  carrier := {u : ℕ → m → ℝ | Tendsto (Matrix.controlTrajectory A B 0 u) atTop (𝓝 0)}
  add_mem' {u v} hu hv := by
    have h : Matrix.controlTrajectory A B 0 (u + v) =
        fun k ↦ Matrix.controlTrajectory A B 0 u k + Matrix.controlTrajectory A B 0 v k :=
      funext fun k ↦ by simpa using Matrix.controlTrajectory_add A B 0 0 u v k
    simpa [h] using hu.add hv
  zero_mem' := by
    change Tendsto (Matrix.controlTrajectory A B 0 0) atTop (𝓝 0)
    rw [show Matrix.controlTrajectory A B 0 0 = fun _ ↦ (0 : n → ℝ) from
      funext (Matrix.controlTrajectory_zero_init_zero_control A B)]
    exact tendsto_const_nhds
  smul_mem' c {u} hu := by
    have h : Matrix.controlTrajectory A B 0 (c • u) =
        fun k ↦ c • Matrix.controlTrajectory A B 0 u k :=
      funext fun k ↦ by simpa using Matrix.controlTrajectory_smul A B c 0 u k
    simpa [h] using hu.const_smul c

/-- Membership characterization for `Dynamics.dtVanishingStateSubmodule`. -/
@[simp, grind =] theorem mem_dtVanishingStateSubmodule_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u : ℕ → m → ℝ} : u ∈ dtVanishingStateSubmodule A B ↔
      Tendsto (Matrix.controlTrajectory A B 0 u) atTop (𝓝 0) := Iff.rfl

/-- Under `A.IsSchurStable`, every eventually-zero control belongs to
`dtVanishingStateSubmodule A B`. -/
theorem dtVanishingStateSubmodule_of_eventually_zero [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) {u : ℕ → m → ℝ} {T : ℕ}
    (hu : ∀ k ≥ T, u k = 0) : u ∈ dtVanishingStateSubmodule A B := by
  rw [mem_dtVanishingStateSubmodule_iff, ← tendsto_add_atTop_iff_nat T]
  rw [show (fun k : ℕ ↦ Matrix.controlTrajectory A B 0 u (k + T)) =
      fun k ↦ (A ^ k) *ᵥ Matrix.controlTrajectory A B 0 u T from funext fun k ↦ by
    rw [Nat.add_comm, Matrix.controlTrajectory_add_time,
      ← Matrix.controlTrajectory_zero_control A B _ k]
    exact Matrix.controlTrajectory_congr fun j _ ↦ hu (T + j) (Nat.le_add_right T j)]
  simpa [Function.comp_def] using ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦
    M *ᵥ Matrix.controlTrajectory A B 0 u T).tendsto 0).comp (Matrix.isSchurStable_iff.mp hA)

/-- Pulling back `dtL2EnergySq` along `dtForcedOutput A B C D 0` yields a quadratic energy. -/
theorem isQuadraticEnergy_dtForcedOutput [Fintype p₁] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p₁ n ℝ) (D : Matrix p₁ m ℝ) :
    IsQuadraticEnergy (fun u : ↥(dtVanishingStateSubmodule A B) ↦
        dtL2EnergySq (dtForcedOutput A B C D 0 u.val)) := by
  refine ⟨by change dtL2EnergySq (dtForcedOutput A B C D 0 0) = 0; simp, fun c u ↦ ?_⟩
  change dtL2EnergySq (dtForcedOutput A B C D 0 (c • u.val)) = _
  rw [show dtForcedOutput A B C D 0 (c • u.val) = c • dtForcedOutput A B C D 0 u.val from
    funext fun k ↦ by simpa using dtForcedOutput_smul A B C D c 0 u.val k, dtL2EnergySq_smul]

/-- Discrete-time output-to-output gain of `(A, B, C₁, D₁)` relative to `(A, B, C₂, D₂)`. -/
noncomputable def dtUnitPrimalOutputGain [Fintype p₁] [Fintype p₂]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) : ℝ≥0∞ :=
  unitPrimalOutputGain
    (fun u : ↥(dtVanishingStateSubmodule A B) ↦ dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u.val))
    (fun u : ↥(dtVanishingStateSubmodule A B) ↦ dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u.val))

/-- Explicit constrained-supremum expression for `Dynamics.dtUnitPrimalOutputGain`. -/
theorem dtUnitPrimalOutputGain_eq_iSup [Fintype p₁] [Fintype p₂] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ)
    (D₂ : Matrix p₂ m ℝ) : dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ =
      ⨆ (u : ℕ → m → ℝ) (_ : Tendsto (Matrix.controlTrajectory A B 0 u) atTop (𝓝 0) ∧
          dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u) ≤ 1),
        dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u) := by
  rw [dtUnitPrimalOutputGain, unitPrimalOutputGain_def, primalOutputGain_def, ENNReal.ofReal_one]
  exact le_antisymm
    (iSup₂_le fun u hu ↦ le_iSup₂_of_le u.val ⟨mem_dtVanishingStateSubmodule_iff.mp u.property,
        hu⟩ le_rfl)
    (iSup₂_le fun u ⟨h₁, h₂⟩ ↦
      le_iSup₂_of_le ⟨u, mem_dtVanishingStateSubmodule_iff.mpr h₁⟩ h₂ le_rfl)

/-- Strong primal-dual equivalence for `Dynamics.dtUnitPrimalOutputGain`. -/
theorem dtUnitPrimalOutputGain_eq_dualOutputGain [Fintype p₁] [Fintype p₂] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ)
    (D₂ : Matrix p₂ m ℝ) : dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ = dualOutputGain
      (fun u : ↥(dtVanishingStateSubmodule A B) ↦ dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u.val))
      (fun u : ↥(dtVanishingStateSubmodule A B) ↦ dtL2EnergySq
          (dtForcedOutput A B C₂ D₂ 0 u.val)) :=
  unitPrimalOutputGain_eq_dualOutputGain
    (isQuadraticEnergy_dtForcedOutput A B C₁ D₁) (isQuadraticEnergy_dtForcedOutput A B C₂ D₂)

/-- Dual-feasibility upper bound on `Dynamics.dtUnitPrimalOutputGain`. -/
theorem dtUnitPrimalOutputGain_le_of_forall [Fintype p₁] [Fintype p₂] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C₁ : Matrix p₁ n ℝ} {D₁ : Matrix p₁ m ℝ} {C₂ : Matrix p₂ n ℝ}
    {D₂ : Matrix p₂ m ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ u ∈ dtVanishingStateSubmodule A B, dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u) < ⊤ →
      dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u) ≤
        ENNReal.ofReal γ * dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u)) :
    dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ :=
  unitPrimalOutputGain_le_of_mem_dualFeasible ⟨hγ, fun u hu ↦ h u.val u.property hu⟩

/-- Whenever `dtUnitPrimalOutputGain ≤ ENNReal.ofReal γ`, every vanishing-state input with finite
`y₂` energy satisfies `‖y₁‖₂² ≤ ofReal γ * ‖y₂‖₂²`. -/
theorem dtL2EnergySq_le_mul_of_dtUnitPrimalOutputGain_le [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C₁ : Matrix p₁ n ℝ} {D₁ : Matrix p₁ m ℝ}
    {C₂ : Matrix p₂ n ℝ} {D₂ : Matrix p₂ m ℝ} {γ : ℝ}
    (hle : dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ)
    {u : ℕ → m → ℝ} (hu : u ∈ dtVanishingStateSubmodule A B)
    (hfin2 : dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u) < ⊤) :
    dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u) ≤
      ENNReal.ofReal γ * dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u) := by
  have hfin : dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  have hopt := (toReal_unitPrimalOutputGain_mem_dualFeasible
    (isQuadraticEnergy_dtForcedOutput A B C₁ D₁) (isQuadraticEnergy_dtForcedOutput A B C₂ D₂)
    hfin).2 ⟨u, hu⟩ hfin2
  change dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u) ≤
    ENNReal.ofReal (dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂).toReal * _ at hopt
  rw [ENNReal.ofReal_toReal hfin.ne] at hopt; exact hopt.trans (mul_le_mul_left hle _)

/-- Whenever `dtUnitPrimalOutputGain < ⊤`, its value bounds every vanishing-state energy ratio. -/
theorem dtL2EnergySq_le_mul_dtUnitPrimalOutputGain [Fintype p₁] [Fintype p₂] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C₁ : Matrix p₁ n ℝ} {D₁ : Matrix p₁ m ℝ} {C₂ : Matrix p₂ n ℝ}
    {D₂ : Matrix p₂ m ℝ} (hfin : dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ < ⊤) {u : ℕ → m → ℝ}
    (hu : u ∈ dtVanishingStateSubmodule A B)
    (hfin2 : dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u) < ⊤) :
    dtL2EnergySq (dtForcedOutput A B C₁ D₁ 0 u) ≤
      dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ * dtL2EnergySq (dtForcedOutput A B C₂ D₂ 0 u) := by
  have hle := dtL2EnergySq_le_mul_of_dtUnitPrimalOutputGain_le
    (le_of_eq (ENNReal.ofReal_toReal hfin.ne).symm) hu hfin2
  rwa [ENNReal.ofReal_toReal hfin.ne] at hle

end DiscreteOOG
end Dynamics

namespace Matrix

section SchurBlockAndSimilarity

variable {m n n₁ n₂ : Type*} [Fintype n] [DecidableEq n]

private lemma conj_pow_of_mul_eq_one {A Q Qinv : Matrix n n ℝ} (h1 : Qinv * Q = 1)
    (h2 : Q * Qinv = 1) (k : ℕ) : (Q * A * Qinv) ^ k = Q * (A ^ k) * Qinv := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qinv Q, h1, Matrix.one_mul]

/-- Conjugating by an invertible matrix `P` preserves Schur stability. -/
theorem isSchurStable_conj {A P : Matrix n n ℝ} (hP : IsUnit P.det) :
    (P * A * P⁻¹).IsSchurStable ↔ A.IsSchurStable := by
  have h1 : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have h2 : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  rw [isSchurStable_iff, isSchurStable_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : Tendsto (fun k ↦ P⁻¹ * ((P * A * P⁻¹) ^ k) * P) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((by fun_prop : Continuous fun X : Matrix n n ℝ ↦ P⁻¹ * X * P).tendsto 0).comp h
    exact h0.congr fun k ↦ by
      rw [conj_pow_of_mul_eq_one h1 h2 k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
        Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  · simpa [funext (conj_pow_of_mul_eq_one h1 h2), Function.comp_def] using
      ((by fun_prop : Continuous fun X : Matrix n n ℝ ↦ P * X * P⁻¹).tendsto 0).comp h

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` preserves Schur stability. -/
theorem isSchurStable_reindex [Fintype m] [DecidableEq m] (e : m ≃ n) (A : Matrix m m ℝ) :
    (reindex e e A).IsSchurStable ↔ A.IsSchurStable := by
  rw [isSchurStable_iff, isSchurStable_iff]
  simp_rw [show ∀ k : ℕ, (reindex e e A) ^ k = reindex e e (A ^ k) from
    fun k ↦ (map_pow (reindexRingEquiv ℝ e) A k).symm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc : Continuous (fun M : Matrix n n ℝ ↦ reindex e.symm e.symm M) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        change Continuous fun M : Matrix n n ℝ ↦ M (e i) (e j); fun_prop
    exact (by simpa [Function.comp_def] using (hc.tendsto 0).comp h :
      Tendsto (fun k ↦ reindex e.symm e.symm (reindex e e (A ^ k))) atTop (𝓝 0)).congr fun _ ↦ by
      ext i j; simp
  · have hc : Continuous (fun M : Matrix m m ℝ ↦ reindex e e M) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        change Continuous fun M : Matrix m m ℝ ↦ M (e.symm i) (e.symm j); fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp h

/-- A block upper-triangular matrix `fromBlocks A₁₁ A₁₂ 0 A₂₂` is Schur stable if and only if
both diagonal blocks `A₁₁` and `A₂₂` are Schur stable. -/
theorem isSchurStable_fromBlocks [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) :
    (fromBlocks A₁₁ A₁₂ 0 A₂₂).IsSchurStable ↔ A₁₁.IsSchurStable ∧ A₂₂.IsSchurStable := by
  simp_rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ ((fromBlocks A₁₁ A₁₂ 0 A₂₂).map Complex.ofRealHom) ↔
      μ ∈ spectrum ℂ (A₁₁.map Complex.ofRealHom) ∨ μ ∈ spectrum ℂ (A₂₂.map Complex.ofRealHom) :=
    fun μ ↦ by
      simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
      have hblk : μ • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) -
            (fromBlocks A₁₁ A₁₂ 0 A₂₂).map Complex.ofRealHom =
          fromBlocks (μ • 1 - A₁₁.map Complex.ofRealHom) (-(A₁₂.map Complex.ofRealHom)) 0
            (μ • 1 - A₂₂.map Complex.ofRealHom) := by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]; tauto
  simp_rw [hspec]
  exact ⟨fun h ↦ ⟨fun μ hμ ↦ h μ (Or.inl hμ), fun μ hμ ↦ h μ (Or.inr hμ)⟩,
    fun ⟨h₁, h₂⟩ μ hμ ↦ hμ.elim (h₁ μ) (h₂ μ)⟩

end SchurBlockAndSimilarity

section KypBlockMatrices

variable {n m p₁ p₂ : Type*}

/-- General discrete-time Kalman–Yakubovich–Popov block matrix. -/
def dtKypBlock [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ)
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (fromCols A B)ᵀ * P * (fromCols A B) - fromBlocks P 0 0 0 + Q

/-- Unfolding formula for `Matrix.dtKypBlock`. -/
theorem dtKypBlock_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ)
    (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    dtKypBlock A B P Q = (fromCols A B)ᵀ * P * (fromCols A B) - fromBlocks P 0 0 0 + Q := rfl

/-- Explicit `fromBlocks` decomposition of `dtKypBlock A B P 0`. -/
theorem dtKypBlock_zero_eq_fromBlocks [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) :
    dtKypBlock A B P 0 = fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) := by
  rw [dtKypBlock, add_zero, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
  ext (i | i) (j | j) <;> simp [Matrix.mul_assoc]

/-- Symmetry preservation of `Matrix.dtKypBlock`. -/
theorem isSymm_dtKypBlock [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {P : Matrix n n ℝ}
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm) :
    (dtKypBlock A B P Q).IsSymm := by
  rw [dtKypBlock]; refine (IsSymm.sub ?_ (by simp [IsSymm, fromBlocks_transpose, hP.eq])).add hQ
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

/-- Quadratic form identity for `Matrix.dtKypBlock`. -/
theorem dotProduct_dtKypBlock_mulVec [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (dtKypBlock A B P Q *ᵥ Sum.elim x u) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        Sum.elim x u ⬝ᵥ (Q *ᵥ Sum.elim x u) := by
  rw [dtKypBlock, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, fromCols_mulVec_sumElim,
    fromBlocks_mulVec]; simp [dotProduct_block]

/-- Output-to-output gain discrete-time KYP supply matrix. -/
def dtOogSupply [Fintype p₁] [Fintype p₂] (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (fromCols C₁ D₁)ᵀ * (fromCols C₁ D₁) - γ • ((fromCols C₂ D₂)ᵀ * (fromCols C₂ D₂))

/-- Unfolding formula for `Matrix.dtOogSupply`. -/
theorem dtOogSupply_def [Fintype p₁] [Fintype p₂] (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) : dtOogSupply C₁ D₁ C₂ D₂ γ =
      (fromCols C₁ D₁)ᵀ * (fromCols C₁ D₁) - γ • ((fromCols C₂ D₂)ᵀ * (fromCols C₂ D₂)) := rfl

/-- Symmetry of `Matrix.dtOogSupply`. -/
theorem isSymm_dtOogSupply [Fintype p₁] [Fintype p₂] (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) : (dtOogSupply C₁ D₁ C₂ D₂ γ).IsSymm := by
  rw [dtOogSupply]; refine IsSymm.sub ?_ (IsSymm.smul ?_ γ) <;>
    (rw [IsSymm, transpose_mul, transpose_transpose])

/-- Quadratic form identity for `Matrix.dtOogSupply`. -/
theorem dotProduct_dtOogSupply_mulVec [Fintype n] [Fintype m] [Fintype p₁] [Fintype p₂]
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    (γ : ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (dtOogSupply C₁ D₁ C₂ D₂ γ *ᵥ Sum.elim x u) =
      (C₁ *ᵥ x + D₁ *ᵥ u) ⬝ᵥ (C₁ *ᵥ x + D₁ *ᵥ u) -
        γ * ((C₂ *ᵥ x + D₂ *ᵥ u) ⬝ᵥ (C₂ *ᵥ x + D₂ *ᵥ u)) := by
  rw [dtOogSupply, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, fromCols_mulVec_sumElim,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, fromCols_mulVec_sumElim]

/-- Output-to-output gain discrete-time KYP matrix $M(\gamma, P)$. -/
def dtOogKypMatrix [Fintype n] [Fintype p₁] [Fintype p₂] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    (γ : ℝ) (P : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  dtKypBlock A B P (dtOogSupply C₁ D₁ C₂ D₂ γ)

/-- Unfolding formula for `Matrix.dtOogKypMatrix`. -/
theorem dtOogKypMatrix_def [Fintype n] [Fintype p₁] [Fintype p₂] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ)
    (D₂ : Matrix p₂ m ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P = dtKypBlock A B P (dtOogSupply C₁ D₁ C₂ D₂ γ) := rfl

/-- Explicit `fromBlocks` decomposition of `Matrix.dtOogKypMatrix`. -/
theorem dtOogKypMatrix_eq_fromBlocks [Fintype n] [Fintype p₁] [Fintype p₂]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P =
      fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) +
        fromBlocks (C₁ᵀ * C₁) (C₁ᵀ * D₁) (D₁ᵀ * C₁) (D₁ᵀ * D₁) -
        γ • fromBlocks (C₂ᵀ * C₂) (C₂ᵀ * D₂) (D₂ᵀ * C₂) (D₂ᵀ * D₂) := by
  rw [dtOogKypMatrix, dtKypBlock, dtOogSupply, add_sub_assoc,
    show (fromCols A B)ᵀ * P * (fromCols A B) - fromBlocks P 0 0 0 =
      fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) by
      simpa [dtKypBlock] using dtKypBlock_zero_eq_fromBlocks A B P,
    transpose_fromCols, fromRows_mul_fromCols, transpose_fromCols, fromRows_mul_fromCols]

/-- Symmetry preservation of `Matrix.dtOogKypMatrix`. -/
theorem isSymm_dtOogKypMatrix [Fintype n] [Fintype p₁] [Fintype p₂] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ)
    (D₂ : Matrix p₂ m ℝ) (γ : ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).IsSymm :=
  isSymm_dtKypBlock A B hP (isSymm_dtOogSupply C₁ D₁ C₂ D₂ γ)

/-- Quadratic form identity for `Matrix.dtOogKypMatrix`. -/
theorem dotProduct_dtOogKypMatrix_mulVec [Fintype n] [Fintype m] [Fintype p₁] [Fintype p₂]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) (P : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P *ᵥ Sum.elim x u) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        (C₁ *ᵥ x + D₁ *ᵥ u) ⬝ᵥ (C₁ *ᵥ x + D₁ *ᵥ u) -
        γ * ((C₂ *ᵥ x + D₂ *ᵥ u) ⬝ᵥ (C₂ *ᵥ x + D₂ *ᵥ u)) := by
  rw [dtOogKypMatrix, dotProduct_dtKypBlock_mulVec, dotProduct_dtOogSupply_mulVec]; ring

/-- Finite-horizon KYP dissipation inequality along any zero-initial-state trajectory. -/
theorem dtTruncatedL2EnergySq_le_of_dtOogKypMatrix [Fintype n] [Fintype m] [Fintype p₁]
    [Fintype p₂] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C₁ : Matrix p₁ n ℝ} {D₁ : Matrix p₁ m ℝ}
    {C₂ : Matrix p₂ n ℝ} {D₂ : Matrix p₂ m ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hKYP : (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef) (u : ℕ → m → ℝ) (N : ℕ) :
    Dynamics.dtTruncatedL2EnergySq (Dynamics.dtForcedOutput A B C₁ D₁ 0 u) N ≤
      γ * Dynamics.dtTruncatedL2EnergySq (Dynamics.dtForcedOutput A B C₂ D₂ 0 u) N -
        (controlTrajectory A B 0 u N) ⬝ᵥ (P *ᵥ controlTrajectory A B 0 u N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Dynamics.dtTruncatedL2EnergySq_succ]
    have h0 := hKYP.dotProduct_mulVec_nonneg (Sum.elim (controlTrajectory A B 0 u N) (u N))
    rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
      dotProduct_dtOogKypMatrix_mulVec] at h0
    simp only [controlTrajectory_succ, Dynamics.dtForcedOutput_apply] at h0 ⊢; linarith

/-- Infinite-horizon KYP weak duality for any vanishing-state trajectory. -/
theorem dtL2EnergySq_le_of_dtOogKypMatrix [Fintype n] [Fintype m] [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C₁ : Matrix p₁ n ℝ} {D₁ : Matrix p₁ m ℝ}
    {C₂ : Matrix p₂ n ℝ} {D₂ : Matrix p₂ m ℝ} {γ : ℝ} {P : Matrix n n ℝ} (hγ : 0 ≤ γ)
    (hKYP : (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef)
    {u : ℕ → m → ℝ} (hu : u ∈ Dynamics.dtVanishingStateSubmodule A B) :
    Dynamics.dtL2EnergySq (Dynamics.dtForcedOutput A B C₁ D₁ 0 u) ≤
      ENNReal.ofReal γ * Dynamics.dtL2EnergySq (Dynamics.dtForcedOutput A B C₂ D₂ 0 u) := by
  let y₁ := Dynamics.dtForcedOutput A B C₁ D₁ 0 u; let y₂ := Dynamics.dtForcedOutput A B C₂ D₂ 0 u
  have hxP : Tendsto (fun N : ℕ ↦ controlTrajectory A B 0 u N ⬝ᵥ
      (P *ᵥ controlTrajectory A B 0 u N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((by fun_prop : Continuous fun v : n → ℝ ↦ v ⬝ᵥ (P *ᵥ v)).tendsto 0).comp hu
  have hbound : ∀ B : ℝ, 0 ≤ B → (∀ K, γ * Dynamics.dtTruncatedL2EnergySq y₂ K ≤ B) →
      Dynamics.dtL2EnergySq y₁ ≤ ENNReal.ofReal B := fun B hB h2 ↦ by
    rw [Dynamics.dtL2EnergySq_le_ofReal_iff _ hB]; intro N
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hxP) ε hε
    have hKM := hM (max N M) (le_max_right N M); rw [Real.dist_eq, sub_zero, abs_lt] at hKM
    linarith [Dynamics.dtTruncatedL2EnergySq_mono y₁ (le_max_left N M),
      dtTruncatedL2EnergySq_le_of_dtOogKypMatrix hKYP u (max N M), h2 (max N M)]
  by_cases hγ0 : γ = 0
  · subst hγ0; simpa only [ENNReal.ofReal_zero, zero_mul] using hbound 0 le_rfl fun _ ↦ by simp
  · by_cases hfin2 : Dynamics.dtL2EnergySq y₂ = ⊤
    · rw [hfin2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hγ (Ne.symm hγ0))).ne']
      exact le_top
    · have hle := hbound (γ * (Dynamics.dtL2EnergySq y₂).toReal)
        (mul_nonneg hγ ENNReal.toReal_nonneg) fun K ↦ mul_le_mul_of_nonneg_left (by
          have h := ENNReal.toReal_mono hfin2
            (Dynamics.ofReal_dtTruncatedL2EnergySq_le_dtL2EnergySq y₂ K)
          rwa [ENNReal.toReal_ofReal (Dynamics.dtTruncatedL2EnergySq_nonneg y₂ K)] at h) hγ
      rwa [ENNReal.ofReal_mul hγ, ENNReal.ofReal_toReal hfin2] at hle

/-- **Weak KYP duality**: any `γ ≥ 0` and `P` satisfying `-dtOogKypMatrix ... γ P ⪰ 0`
upper-bounds `Dynamics.dtUnitPrimalOutputGain`. -/
theorem dtUnitPrimalOutputGain_le_of_dtOogKypMatrix [Fintype n] [Fintype m] [Fintype p₁]
    [Fintype p₂] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C₁ : Matrix p₁ n ℝ} {D₁ : Matrix p₁ m ℝ}
    {C₂ : Matrix p₂ n ℝ} {D₂ : Matrix p₂ m ℝ} {γ : ℝ} {P : Matrix n n ℝ} (hγ : 0 ≤ γ)
    (hKYP : (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef) :
    Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ :=
  Dynamics.dtUnitPrimalOutputGain_le_of_forall hγ fun _ hu _ ↦
    dtL2EnergySq_le_of_dtOogKypMatrix hγ hKYP hu

end KypBlockMatrices
end Matrix
