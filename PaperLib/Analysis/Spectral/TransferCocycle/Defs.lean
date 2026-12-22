module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear $\mathrm{SL}(2, \mathbb{C})$ Transfer Cocycles: Definitions and Symplectic Norm

This module defines the Borel measurable structure and symplectic Euclidean operator-norm
properties on $\mathrm{SL}(2, \mathbb{C})$, forward ergodic cocycle iterates and Lyapunov
exponents, two-sided quasiperiodic cocycle iterates and Lyapunov exponents, uniform
hyperbolicity, horizontal strips, analytic $1$-periodic cocycles, phase-complexified slices and
Lyapunov exponents, Avila's acceleration, real-slice cocycles, and Avila's global regimes
(subcritical, critical, and supercritical).

## Main declarations

- `Matrix.SpecialLinearGroup.instMeasurableSpace`, `Matrix.SpecialLinearGroup.instBorelSpace`,
  `Matrix.SpecialLinearGroup.l2_opNorm_map_conj`, `Matrix.SpecialLinearGroup.l2_opNorm_coe_inv`,
  `Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe`: Borel structure, conjugation invariance,
  symplectic inversion symmetry, and unit lower bound for the Euclidean operator norm on
  $\mathrm{SL}(2, \mathbb{C})$.
- `TransferCocycle.ergodicIterate`, `TransferCocycle.ergodicLyapunov`,
  `TransferCocycle.qpIterate`, `TransferCocycle.qpLyapunov`,
  `TransferCocycle.IsUniformlyHyperbolic`: ergodic and two-sided quasiperiodic cocycle iterates,
  Lyapunov exponents, and uniform hyperbolicity.
- `TransferCocycle.horizontalStrip`, `TransferCocycle.isOpen_horizontalStrip`,
  `TransferCocycle.isPreconnected_horizontalStrip`, `TransferCocycle.IsAnalyticCocycle`,
  `TransferCocycle.complexifiedSlice`, `TransferCocycle.complexifiedLyapunov`,
  `TransferCocycle.acceleration`, `TransferCocycle.HasRealSlice`, `TransferCocycle.IsSubcritical`,
  `TransferCocycle.IsCritical`, `TransferCocycle.IsSupercritical`: horizontal strips, analytic
  cocycles, complexified Lyapunov profiles, acceleration, and Avila's global regimes.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Matrix.SpecialLinearGroup

/-- Subspace measurable structure on $\mathrm{SL}(n, R)$ induced from $n \times n$ matrices. -/
instance instMeasurableSpace {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [MeasurableSpace R] : MeasurableSpace (SpecialLinearGroup n R) := Subtype.instMeasurableSpace

/-- Borel measurable structure on $\mathrm{SL}(n, R)$ induced from $n \times n$ matrices. -/
instance instBorelSpace {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [TopologicalSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] :
    BorelSpace (SpecialLinearGroup n R) :=
  inferInstanceAs (BorelSpace {A : Matrix n n R // A.det = 1})

private lemma l2_opNorm_map_conj_le (A : Mat2ℂ) : ‖A.map (starRingEnd ℂ)‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let xb : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ starRingEnd ℂ (x i)
  have hxb : ‖xb‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [xb])
  have hcoord : ∀ i : Fin 2,
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (A.map (starRingEnd ℂ)) x i =
        starRingEnd ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A xb i) := fun i ↦ by
    simp [xb, Matrix.mulVec, dotProduct]
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (A.map (starRingEnd ℂ)) x‖ =
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A xb‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt
      (Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, RingHomIsometric.norm_map])
  rw [hnorm, ← hxb, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A]
  exact ContinuousLinearMap.le_opNorm _ xb

/-- Entrywise complex conjugation preserves the Euclidean operator norm on $2 \times 2$ matrices. -/
theorem l2_opNorm_map_conj (A : Mat2ℂ) : ‖A.map (starRingEnd ℂ)‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_map_conj_le A) ?_
  simp

private lemma l2_opNorm_unitary_mul {U : Mat2ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Mat2ℂ) : ‖U * A‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

private lemma l2_opNorm_mul_unitary {U : Mat2ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Mat2ℂ) : ‖A * U‖ = ‖A‖ := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Unitary.star_mem hU
  rw [← Matrix.l2_opNorm_conjTranspose (A * U), Matrix.conjTranspose_mul,
    l2_opNorm_unitary_mul hUstar, Matrix.l2_opNorm_conjTranspose]

/-- Every $M \in \mathrm{SL}(2, \mathbb{C})$ has the same Euclidean operator norm as $M^{-1}$. -/
theorem l2_opNorm_coe_inv (M : SL2ℂ) : ‖((M⁻¹ : SL2ℂ) : Mat2ℂ)‖ = ‖(M : Mat2ℂ)‖ := by
  let J₀ : Mat2ℂ := Matrix.of ![![0, 1], ![-1, 0]]
  have hJ₀ : J₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ₀_star : J₀ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Unitary.star_mem hJ₀
  have hid : (((M⁻¹ : SL2ℂ) : Mat2ℂ))ᴴ = J₀ᴴ * (M : Mat2ℂ).map (starRingEnd ℂ) * J₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J₀, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
  rw [← Matrix.l2_opNorm_conjTranspose, hid, l2_opNorm_mul_unitary hJ₀,
    l2_opNorm_unitary_mul hJ₀_star, l2_opNorm_map_conj]

/-- Every $M \in \mathrm{SL}(2, \mathbb{C})$ has Euclidean operator norm at least $1$. -/
theorem one_le_l2_opNorm_coe (M : SL2ℂ) : 1 ≤ ‖(M : Mat2ℂ)‖ := by
  have hone : ‖(1 : Mat2ℂ)‖ = 1 := by rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
  have hmul : (1 : Mat2ℂ) = (M : Mat2ℂ) * ((M⁻¹ : SL2ℂ) : Mat2ℂ) := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  have hle : 1 ≤ ‖(M : Mat2ℂ)‖ * ‖((M⁻¹ : SL2ℂ) : Mat2ℂ)‖ :=
    (by rw [← hmul, hone] : (1 : ℝ) = ‖(M : Mat2ℂ) * ((M⁻¹ : SL2ℂ) : Mat2ℂ)‖).trans_le
      (Matrix.l2_opNorm_mul _ _)
  rw [l2_opNorm_coe_inv] at hle; nlinarith [norm_nonneg (M : Mat2ℂ)]

end Matrix.SpecialLinearGroup

namespace TransferCocycle

/-! ### Cocycle Iterates, Lyapunov Exponents, Horizontal Strips, and Global Regimes -/

section Definitions

/-- Forward cocycle iterates $A^{(n)}(\omega) = A(T^{n-1}\omega)\cdots A(\omega)$ over $T$. -/
def ergodicIterate {Ω : Type*} (T : Ω → Ω) (A : Ω → SL2ℂ) : ℕ → Ω → SL2ℂ
  | 0 => 1
  | n + 1 => fun ω ↦ A (T^[n] ω) * ergodicIterate T A n ω

/-- Recursive characterization of `ergodicIterate`. -/
lemma ergodicIterate_def {Ω : Type*} (T : Ω → Ω) (A : Ω → SL2ℂ) (n : ℕ) :
    ergodicIterate T A n = Nat.rec (motive := fun _ ↦ Ω → SL2ℂ) 1
      (fun k ih ω ↦ A (T^[k] ω) * ih ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun ω ↦ congrArg (A (T^[n] ω) * ·) (congrFun ih ω)

/-- Base case `ergodicIterate T A 0 ω = 1`. -/
@[simp, grind =] lemma ergodicIterate_zero {Ω : Type*} (T : Ω → Ω) (A : Ω → SL2ℂ) (ω : Ω) :
    ergodicIterate T A 0 ω = 1 := rfl

/-- One-step recursion `ergodicIterate T A (n + 1) ω = A (T^[n] ω) * ergodicIterate T A n ω`. -/
@[simp, grind =] lemma ergodicIterate_succ {Ω : Type*} (T : Ω → Ω) (A : Ω → SL2ℂ) (n : ℕ) (ω : Ω) :
    ergodicIterate T A (n + 1) ω = A (T^[n] ω) * ergodicIterate T A n ω := rfl

/-- Step-one evaluation `ergodicIterate T A 1 ω = A ω`. -/
@[grind =] lemma ergodicIterate_one {Ω : Type*} (T : Ω → Ω) (A : Ω → SL2ℂ) (ω : Ω) :
    ergodicIterate T A 1 ω = A ω := mul_one (A ω)

/-- Additive cocycle identity $A^{(m+n)}(\omega) = A^{(m)}(T^n\omega)\,A^{(n)}(\omega)$. -/
theorem ergodicIterate_add {Ω : Type*} (T : Ω → Ω) (A : Ω → SL2ℂ) (m n : ℕ) (ω : Ω) :
    ergodicIterate T A (m + n) ω = ergodicIterate T A m (T^[n] ω) * ergodicIterate T A n ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, ergodicIterate_succ, ergodicIterate_succ, ih, Function.iterate_add_apply,
      mul_assoc]

/-- Lyapunov exponent
$L(T, A) = \inf_{n \ge 1} \frac{1}{n} \int_\Omega \log \|A^{(n)}(\omega)\|\, d\mu(\omega)$. -/
noncomputable def ergodicLyapunov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω)
    (A : Ω → SL2ℂ) : ℝ :=
  sInf ((fun n : ℕ ↦ (∫ ω, Real.log ‖(ergodicIterate T A n ω : Mat2ℂ)‖ ∂μ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional equality for `ergodicLyapunov`. -/
lemma ergodicLyapunov_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω)
    (A : Ω → SL2ℂ) : ergodicLyapunov μ T A =
      sInf ((fun n : ℕ ↦ (∫ ω, Real.log ‖(ergodicIterate T A n ω : Mat2ℂ)‖ ∂μ) / (n : ℝ)) ''
        Set.Ici 1) := rfl

/-- Two-sided quasiperiodic cocycle iterates $A_n(\alpha, x)$ ($n \in \mathbb{Z}$). -/
def qpIterate (α : ℝ) (A : ℝ → SL2ℂ) : ℤ → ℝ → SL2ℂ
  | Int.ofNat n, x => ergodicIterate (fun y ↦ y + α) A n x
  | Int.negSucc n, x => (ergodicIterate (fun y ↦ y + α) A (n + 1) (x - ((n + 1 : ℕ) : ℝ) * α))⁻¹

/-- Definitional case split for `qpIterate`. -/
lemma qpIterate_def (α : ℝ) (A : ℝ → SL2ℂ) (m : ℤ) (x : ℝ) :
    qpIterate α A m x = match m with
      | Int.ofNat n => ergodicIterate (fun y ↦ y + α) A n x
      | Int.negSucc n =>
          (ergodicIterate (fun y ↦ y + α) A (n + 1) (x - ((n + 1 : ℕ) : ℝ) * α))⁻¹ := by
  cases m <;> rfl

/-- Nonnegative-time evaluation of `qpIterate` via `ergodicIterate`. -/
@[simp, grind =] lemma qpIterate_natCast (α : ℝ) (A : ℝ → SL2ℂ) (n : ℕ) (x : ℝ) :
    qpIterate α A (n : ℤ) x = ergodicIterate (fun y ↦ y + α) A n x := rfl

/-- Zero-time evaluation `qpIterate α A 0 x = 1`. -/
@[simp, grind =] lemma qpIterate_zero (α : ℝ) (A : ℝ → SL2ℂ) (x : ℝ) : qpIterate α A 0 x = 1 := rfl

/-- Step-one evaluation `qpIterate α A 1 x = A x`. -/
@[simp, grind =] lemma qpIterate_one (α : ℝ) (A : ℝ → SL2ℂ) (x : ℝ) :
    qpIterate α A 1 x = A x := mul_one (A x)

private lemma real_iterate_add (α : ℝ) (n : ℕ) (x : ℝ) :
    (fun y : ℝ ↦ y + α)^[n] x = x + (n : ℝ) * α := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

/-- Forward recursion $A_{n+1}(\alpha, x) = A(x + n\alpha)\,A_n(\alpha, x)$ ($n \in \mathbb{N}$). -/
theorem qpIterate_succ_natCast (α : ℝ) (A : ℝ → SL2ℂ) (n : ℕ) (x : ℝ) :
    qpIterate α A ((n + 1 : ℕ) : ℤ) x = A (x + (n : ℝ) * α) * qpIterate α A (n : ℤ) x := by
  rw [qpIterate_natCast, qpIterate_natCast, ergodicIterate_succ, real_iterate_add]

/-- Negative-time inversion $A_{-n}(\alpha, x) = A_n(\alpha, x - n\alpha)^{-1}$. -/
theorem qpIterate_neg_natCast (α : ℝ) (A : ℝ → SL2ℂ) (n : ℕ) (x : ℝ) :
    qpIterate α A (-(n : ℤ)) x = (qpIterate α A (n : ℤ) (x - (n : ℝ) * α))⁻¹ := by
  cases n with | zero => simp | succ _ => rfl

/-- Step-one recursion $A_{m+1}(\alpha, x) = A(x + m\alpha)\,A_m(\alpha, x)$. -/
theorem qpIterate_add_one (α : ℝ) (A : ℝ → SL2ℂ) (m : ℤ) (x : ℝ) :
    qpIterate α A (m + 1) x = A (x + (m : ℝ) * α) * qpIterate α A m x := by
  cases m with
  | ofNat n => exact qpIterate_succ_natCast α A n x
  | negSucc n =>
    cases n with
    | zero =>
      change qpIterate α A 0 x = A (x + ((-1 : ℤ) : ℝ) * α) *
        (ergodicIterate (fun y ↦ y + α) A 1 (x - ((1 : ℕ) : ℝ) * α))⁻¹
      rw [qpIterate_zero, ergodicIterate_one,
        show x + ((-1 : ℤ) : ℝ) * α = x - ((1 : ℕ) : ℝ) * α by push_cast; ring, mul_inv_cancel]
    | succ k =>
      change (ergodicIterate (fun y ↦ y + α) A (k + 1) (x - ((k + 1 : ℕ) : ℝ) * α))⁻¹ =
        A (x + (Int.negSucc (k + 1) : ℝ) * α) *
          (ergodicIterate (fun y ↦ y + α) A (k + 2) (x - ((k + 2 : ℕ) : ℝ) * α))⁻¹
      have h := ergodicIterate_add (fun y ↦ y + α) A (k + 1) 1 (x - ((k + 2 : ℕ) : ℝ) * α)
      rw [ergodicIterate_one] at h
      conv at h => rhs; rw [show (fun y ↦ y + α)^[1] (x - ((k + 2 : ℕ) : ℝ) * α) =
        x - ((k + 1 : ℕ) : ℝ) * α by simp only [Function.iterate_one]; push_cast; ring,
        show x - ((k + 2 : ℕ) : ℝ) * α = x + (Int.negSucc (k + 1) : ℝ) * α by push_cast; ring]
      rw [h, mul_inv_rev, mul_inv_cancel_left]

/-- Two-sided cocycle identity $A_{m+n}(\alpha, x) = A_m(\alpha, x + n\alpha)\,A_n(\alpha, x)$ for
all $m, n \in \mathbb{Z}$ and $x \in \mathbb{R}$. -/
theorem qpIterate_add (α : ℝ) (A : ℝ → SL2ℂ) (m n : ℤ) (x : ℝ) :
    qpIterate α A (m + n) x = qpIterate α A m (x + (n : ℝ) * α) * qpIterate α A n x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + n = ((k : ℤ) + n) + 1 by omega, qpIterate_add_one, ih,
      qpIterate_add_one, show x + (((k : ℤ) + n : ℤ) : ℝ) * α =
        (x + (n : ℝ) * α) + ((k : ℤ) : ℝ) * α by push_cast; ring, mul_assoc]
  | pred k ih =>
    set j : ℤ := -(k : ℤ)
    have hstep1 : qpIterate α A (j - 1 + 1 + n) x =
        A (x + ((j - 1 + n : ℤ) : ℝ) * α) * qpIterate α A (j - 1 + n) x := by
      rw [show j - 1 + 1 + n = (j - 1 + n) + 1 by omega, qpIterate_add_one]
    have hstep2 := qpIterate_add_one α A (j - 1) (x + (n : ℝ) * α)
    have harg : x + ((j - 1 + n : ℤ) : ℝ) * α = (x + (n : ℝ) * α) + ((j - 1 : ℤ) : ℝ) * α := by
      push_cast; ring
    refine mul_left_cancel (a := A (x + ((j - 1 + n : ℤ) : ℝ) * α)) ?_
    calc A (x + ((j - 1 + n : ℤ) : ℝ) * α) * qpIterate α A (j - 1 + n) x
        = qpIterate α A (j + n) x := by rw [← hstep1, sub_add_cancel]
      _ = qpIterate α A (j - 1 + 1) (x + (n : ℝ) * α) * qpIterate α A n x := by
          rw [sub_add_cancel, ih]
      _ = A (x + ((j - 1 + n : ℤ) : ℝ) * α) *
            (qpIterate α A (j - 1) (x + (n : ℝ) * α) * qpIterate α A n x) := by
          rw [hstep2, ← harg, mul_assoc]

/-- Two-sided inversion $A_{-m}(\alpha, x) = A_m(\alpha, x - m\alpha)^{-1}$ ($m \in \mathbb{Z}$). -/
theorem qpIterate_neg (α : ℝ) (A : ℝ → SL2ℂ) (m : ℤ) (x : ℝ) :
    qpIterate α A (-m) x = (qpIterate α A m (x - (m : ℝ) * α))⁻¹ := by
  apply mul_left_cancel (a := qpIterate α A m (x - (m : ℝ) * α))
  have h := qpIterate_add α A m (-m) x
  rw [add_neg_cancel, qpIterate_zero, show x + ((-m : ℤ) : ℝ) * α = x - (m : ℝ) * α by
    push_cast; ring] at h
  rw [mul_inv_cancel, h]

/-- Quasiperiodic Lyapunov exponent
$L(\alpha, A) = \inf_{n \ge 1} \frac{1}{n} \int_0^1 \log \|A_n(\alpha, x)\|\, dx$. -/
noncomputable def qpLyapunov (α : ℝ) (A : ℝ → SL2ℂ) : ℝ :=
  sInf ((fun n : ℕ ↦ (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ)) ''
    Set.Ici 1)

/-- Definitional equality for `qpLyapunov`. -/
lemma qpLyapunov_def (α : ℝ) (A : ℝ → SL2ℂ) :
    qpLyapunov α A = sInf ((fun n : ℕ ↦
      (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ)) '' Set.Ici 1) :=
  rfl

/-- Uniform hyperbolicity of a quasiperiodic $\mathrm{SL}(2, \mathbb{C})$-cocycle $(\alpha, A)$. -/
def IsUniformlyHyperbolic (α : ℝ) (A : ℝ → SL2ℂ) : Prop :=
  ∃ C > 0, ∃ γ > 0, ∀ x : ℝ, ∀ n : ℕ, 1 ≤ n →
    C * Real.exp (γ * (n : ℝ)) ≤ ‖(qpIterate α A (n : ℤ) x : Mat2ℂ)‖

/-- Definitional equality for `IsUniformlyHyperbolic`. -/
lemma isUniformlyHyperbolic_def (α : ℝ) (A : ℝ → SL2ℂ) :
    IsUniformlyHyperbolic α A = (∃ C > 0, ∃ γ > 0, ∀ x : ℝ, ∀ n : ℕ, 1 ≤ n →
      C * Real.exp (γ * (n : ℝ)) ≤ ‖(qpIterate α A (n : ℤ) x : Mat2ℂ)‖) := rfl

/-- Unfolded characterization of `IsUniformlyHyperbolic α A`. -/
@[simp, grind =] lemma isUniformlyHyperbolic_iff {α : ℝ} {A : ℝ → SL2ℂ} :
    IsUniformlyHyperbolic α A ↔ ∃ C > 0, ∃ γ > 0, ∀ x : ℝ, ∀ n : ℕ, 1 ≤ n →
      C * Real.exp (γ * (n : ℝ)) ≤ ‖(qpIterate α A (n : ℤ) x : Mat2ℂ)‖ := Iff.rfl

/-- Open horizontal strip $S_\delta = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < \delta\}$. -/
def horizontalStrip (δ : ℝ) : Set ℂ := {z : ℂ | |z.im| < δ}

/-- Definitional equality for `horizontalStrip`. -/
lemma horizontalStrip_def (δ : ℝ) : horizontalStrip δ = {z : ℂ | |z.im| < δ} := rfl

/-- Membership criterion `z ∈ horizontalStrip δ ↔ |z.im| < δ`. -/
@[simp, grind =] lemma mem_horizontalStrip {δ : ℝ} {z : ℂ} :
    z ∈ horizontalStrip δ ↔ |z.im| < δ := Iff.rfl

/-- Monotonicity $S_{\delta_1} \subseteq S_{\delta_2}$ for $\delta_1 \le \delta_2$. -/
lemma horizontalStrip_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    horizontalStrip δ₁ ⊆ horizontalStrip δ₂ := fun _ hz ↦ lt_of_lt_of_le hz h

/-- The horizontal strip $S_\delta$ is open in $\mathbb{C}$. -/
lemma isOpen_horizontalStrip (δ : ℝ) : IsOpen (horizontalStrip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- The horizontal strip $S_\delta$ is preconnected in $\mathbb{C}$. -/
lemma isPreconnected_horizontalStrip (δ : ℝ) : IsPreconnected (horizontalStrip δ) := by
  refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
  rw [mem_horizontalStrip] at hz₁ hz₂ ⊢
  calc |(a • z₁ + b • z₂).im| = |a * z₁.im + b * z₂.im| := by simp
    _ ≤ a * |z₁.im| + b * |z₂.im| := (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ < a * δ + b * δ := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hz₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha_pos)
            (mul_le_mul_of_nonneg_left hz₂.le hb)
    _ = δ := by linear_combination δ * hab

/-- Analytic $1$-periodic $\mathrm{SL}(2, \mathbb{C})$-cocycle on $S_{\delta_0}$. -/
def IsAnalyticCocycle (δ₀ : ℝ) (A : ℂ → SL2ℂ) : Prop :=
  0 < δ₀ ∧ DifferentiableOn ℂ (fun z ↦ (A z : Mat2ℂ)) (horizontalStrip δ₀) ∧
    ∀ z ∈ horizontalStrip δ₀, A (z + 1) = A z

/-- Definitional equality for `IsAnalyticCocycle`. -/
lemma isAnalyticCocycle_def (δ₀ : ℝ) (A : ℂ → SL2ℂ) :
    IsAnalyticCocycle δ₀ A = (0 < δ₀ ∧
      DifferentiableOn ℂ (fun z ↦ (A z : Mat2ℂ)) (horizontalStrip δ₀) ∧
        ∀ z ∈ horizontalStrip δ₀, A (z + 1) = A z) := rfl

/-- Unfolded characterization of `IsAnalyticCocycle δ₀ A`. -/
@[simp, grind =] lemma isAnalyticCocycle_iff {δ₀ : ℝ} {A : ℂ → SL2ℂ} :
    IsAnalyticCocycle δ₀ A ↔ 0 < δ₀ ∧
      DifferentiableOn ℂ (fun z ↦ (A z : Mat2ℂ)) (horizontalStrip δ₀) ∧
        ∀ z ∈ horizontalStrip δ₀, A (z + 1) = A z := Iff.rfl

/-- Horizontal phase-complexified slice $A_\varepsilon(x) = A(x + i\varepsilon)$. -/
def complexifiedSlice (A : ℂ → SL2ℂ) (ε x : ℝ) : SL2ℂ := A ((x : ℂ) + (ε : ℂ) * Complex.I)

/-- Definitional equality for `complexifiedSlice`. -/
lemma complexifiedSlice_def (A : ℂ → SL2ℂ) (ε : ℝ) :
    complexifiedSlice A ε = fun x : ℝ ↦ A ((x : ℂ) + (ε : ℂ) * Complex.I) := rfl

/-- Pointwise evaluation `complexifiedSlice A ε x = A (x + i ε)`. -/
@[simp, grind =] lemma complexifiedSlice_apply (A : ℂ → SL2ℂ) (ε x : ℝ) :
    complexifiedSlice A ε x = A ((x : ℂ) + (ε : ℂ) * Complex.I) := rfl

/-- Zero-imaginary-shift evaluation `complexifiedSlice A 0 x = A x`. -/
lemma complexifiedSlice_zero_apply (A : ℂ → SL2ℂ) (x : ℝ) :
    complexifiedSlice A 0 x = A x := by simp

/-- Complexified Lyapunov exponent $L(\alpha, A_\varepsilon)$. -/
noncomputable def complexifiedLyapunov (α : ℝ) (A : ℂ → SL2ℂ) (ε : ℝ) : ℝ :=
  qpLyapunov α (complexifiedSlice A ε)

/-- Definitional equality for `complexifiedLyapunov`. -/
lemma complexifiedLyapunov_def (α : ℝ) (A : ℂ → SL2ℂ) :
    complexifiedLyapunov α A = fun ε : ℝ ↦ qpLyapunov α (complexifiedSlice A ε) := rfl

/-- Pointwise evaluation `complexifiedLyapunov α A ε = qpLyapunov α (complexifiedSlice A ε)`. -/
@[simp, grind =] lemma complexifiedLyapunov_apply (α : ℝ) (A : ℂ → SL2ℂ) (ε : ℝ) :
    complexifiedLyapunov α A ε = qpLyapunov α (complexifiedSlice A ε) := rfl

/-- Avila's acceleration
$(2\pi)^{-1} \lim_{h \to 0^+} (L(\alpha, A_{\varepsilon+h}) - L(\alpha, A_\varepsilon)) / h$. -/
noncomputable def acceleration (α : ℝ) (A : ℂ → SL2ℂ) (ε : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * limUnder (𝓝[>] (0 : ℝ))
    (fun h : ℝ ↦ (complexifiedLyapunov α A (ε + h) - complexifiedLyapunov α A ε) / h)

/-- Definitional equality for `acceleration`. -/
lemma acceleration_def (α : ℝ) (A : ℂ → SL2ℂ) (ε : ℝ) :
    acceleration α A ε = (2 * Real.pi)⁻¹ * limUnder (𝓝[>] (0 : ℝ))
      (fun h : ℝ ↦ (complexifiedLyapunov α A (ε + h) - complexifiedLyapunov α A ε) / h) := rfl

/-- Real-slice condition $A(\mathbb{R}) \subseteq \mathrm{SL}(2, \mathbb{R})$. -/
def HasRealSlice (A : ℂ → SL2ℂ) : Prop := ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0

/-- Definitional equality for `HasRealSlice`. -/
lemma hasRealSlice_def (A : ℂ → SL2ℂ) :
    HasRealSlice A = (∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0) := rfl

/-- Unfolded characterization of `HasRealSlice A`. -/
@[simp, grind =] lemma hasRealSlice_iff {A : ℂ → SL2ℂ} :
    HasRealSlice A ↔ ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0 := Iff.rfl

/-- Avila's subcritical regime on $S_{\delta_0}$. -/
def IsSubcritical (δ₀ α : ℝ) (A : ℂ → SL2ℂ) : Prop :=
  IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧ ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧
    ∃ η ∈ Set.Ioo 0 δ₀, ∀ ε ∈ Set.Ioo (-η) η, complexifiedLyapunov α A ε = 0

/-- Definitional equality for `IsSubcritical`. -/
lemma isSubcritical_def (δ₀ α : ℝ) (A : ℂ → SL2ℂ) :
    IsSubcritical δ₀ α A = (IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧
      ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧
      ∃ η ∈ Set.Ioo 0 δ₀, ∀ ε ∈ Set.Ioo (-η) η, complexifiedLyapunov α A ε = 0) := rfl

/-- Unfolded characterization of `IsSubcritical δ₀ α A`. -/
@[simp, grind =] lemma isSubcritical_iff {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    IsSubcritical δ₀ α A ↔ IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧
      ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧
      ∃ η ∈ Set.Ioo 0 δ₀, ∀ ε ∈ Set.Ioo (-η) η, complexifiedLyapunov α A ε = 0 := Iff.rfl

/-- Avila's critical regime on $S_{\delta_0}$. -/
def IsCritical (δ₀ α : ℝ) (A : ℂ → SL2ℂ) : Prop :=
  IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧ ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧
    complexifiedLyapunov α A 0 = 0 ∧
    ∀ ε ∈ Set.Ioo (-δ₀) δ₀, ε ≠ 0 → 0 < complexifiedLyapunov α A ε

/-- Definitional equality for `IsCritical`. -/
lemma isCritical_def (δ₀ α : ℝ) (A : ℂ → SL2ℂ) :
    IsCritical δ₀ α A = (IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧
      ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧ complexifiedLyapunov α A 0 = 0 ∧
      ∀ ε ∈ Set.Ioo (-δ₀) δ₀, ε ≠ 0 → 0 < complexifiedLyapunov α A ε) := rfl

/-- Unfolded characterization of `IsCritical δ₀ α A`. -/
@[simp, grind =] lemma isCritical_iff {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    IsCritical δ₀ α A ↔ IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧
      ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧ complexifiedLyapunov α A 0 = 0 ∧
      ∀ ε ∈ Set.Ioo (-δ₀) δ₀, ε ≠ 0 → 0 < complexifiedLyapunov α A ε := Iff.rfl

/-- Avila's supercritical regime on $S_{\delta_0}$. -/
def IsSupercritical (δ₀ α : ℝ) (A : ℂ → SL2ℂ) : Prop :=
  IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧ ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧
    0 < complexifiedLyapunov α A 0

/-- Definitional equality for `IsSupercritical`. -/
lemma isSupercritical_def (δ₀ α : ℝ) (A : ℂ → SL2ℂ) :
    IsSupercritical δ₀ α A = (IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧
      ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧ 0 < complexifiedLyapunov α A 0) := rfl

/-- Unfolded characterization of `IsSupercritical δ₀ α A`. -/
@[simp, grind =] lemma isSupercritical_iff {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    IsSupercritical δ₀ α A ↔ IsAnalyticCocycle δ₀ A ∧ HasRealSlice A ∧
      ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0) ∧
      0 < complexifiedLyapunov α A 0 := Iff.rfl

end Definitions

end TransferCocycle
