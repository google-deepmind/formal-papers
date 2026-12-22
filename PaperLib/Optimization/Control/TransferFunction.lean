module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time SISO Transfer Functions, Relative Degree, and Invariant Zeros

Algebraic, time-domain, and frequency-domain theory of strictly proper SISO LTI triples
$(A, b, c)$ ($A \in M_V(R)$, $b, c \in R^V$): Markov parameters and relative degree with
Cayley–Hamilton bound $r \le |V|$; Rosenbrock zero dynamics, finite invariant zeros, and smooth
exponential trajectories with exact $L^2$ energy over $\mathbb{R}$; polynomial realization,
Cramer's formula, and the Faddeev–LeVerrier degree gap $\deg D - \deg N = r$; infinite-zero order
equivalence and six-way high-frequency gain-ratio asymptotics over $\mathbb{C}$; and `Fin 2`
witnesses.

## Main declarations

- `Matrix.markovParam`, `Matrix.HasRelativeDegree`, `Matrix.HasRelativeDegree.unique`,
  `Matrix.hasRelativeDegree_neg_iff`, `Matrix.HasRelativeDegree.le_card`,
  `Matrix.hasRelativeDegree_map_iff`, `Matrix.hasRelativeDegree_transpose_iff`.
- `Matrix.IsZeroDynamicsTuple`, `Matrix.IsFiniteInvariantZero`, `Matrix.zeroDynamicsState`,
  `Matrix.zeroDynamicsInput`, `Matrix.IsZeroDynamicsTuple.hasDerivAt_zeroDynamicsState`,
  `Matrix.intervalIntegral_sq_dotProduct_zeroDynamicsState`,
  `Matrix.tendsto_intervalIntegral_sq_dotProduct_zeroDynamicsState_atTop`.
- `Matrix.sisoDenomPoly`, `Matrix.sisoNumerPoly`, `Matrix.sisoTransferFun`,
  `Matrix.sisoTransferFun_eq_div`, `Matrix.sisoTransferFun_mul_denom`,
  `Matrix.isFiniteInvariantZero_iff_eval_sisoNumerPoly_eq_zero`,
  `Matrix.coeff_sisoNumerPoly_card_sub_one_sub`, `Matrix.HasRelativeDegree.natDegree_sisoNumerPoly`,
  `Matrix.HasRelativeDegree.leadingCoeff_sisoNumerPoly`,
  `Matrix.HasRelativeDegree.natDegree_sisoDenomPoly_sub_sisoNumerPoly`.
- `Matrix.HasInfiniteZeroOfOrder`, `Matrix.hasInfiniteZeroOfOrder_iff_hasRelativeDegree`,
  `Matrix.sisoGainRatioSq`, `Matrix.tendsto_sisoGainRatioSq_zero_of_lt`,
  `Matrix.tendsto_sisoGainRatioSq_of_eq`, `Matrix.tendsto_sisoGainRatioSq_atTop_of_lt`,
  `Matrix.tendsto_sisoGainRatioSq_imagAxis_atTop_of_lt`, `Matrix.sisoGainRatioSq_tfae`.

## References

* Anh Tung Nguyen, André M. H. Teixeira, Alexander Medvedev, *A Single-Adversary-Single-Detector
  Zero-Sum Game in Networked Control Systems*, arXiv:2205.14001 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Polynomial Filter Bornology Asymptotics
open scoped Topology

namespace Matrix

/-! ### Section 1: Markov parameters and relative degree -/

section Markov
variable {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]

/-- The $k$-th Markov parameter $c \cdot (A^k b)$ of a strictly proper SISO triple $(A, b, c)$. -/
def markovParam (A : Matrix V V R) (b c : V → R) (k : ℕ) : R := dotProduct c ((A ^ k).mulVec b)

theorem markovParam_def (A : Matrix V V R) (b c : V → R) (k : ℕ) :
    markovParam A b c k = dotProduct c ((A ^ k).mulVec b) := rfl

@[simp, grind =]
lemma markovParam_zero (A : Matrix V V R) (b c : V → R) :
    markovParam A b c 0 = dotProduct c b := by simp [markovParam]

lemma markovParam_one (A : Matrix V V R) (b c : V → R) :
    markovParam A b c 1 = dotProduct c (A.mulVec b) := by simp [markovParam]

/-- Functoriality of Markov parameters under a ring homomorphism $f : R \to+* S$. -/
theorem markovParam_map {S : Type*} [Semiring S] (f : R →+* S) (A : Matrix V V R) (b c : V → R)
    (k : ℕ) : markovParam (A.map f) (f ∘ b) (f ∘ c) k = f (markovParam A b c k) := by
  have hpow : (A.map f) ^ k = (A ^ k).map f := (f.mapMatrix.map_pow A k).symm
  rw [markovParam, markovParam, hpow]
  simp only [dotProduct, mulVec, Function.comp_apply, map_sum, map_mul, map_apply]

/-- Relative degree $r > 0$: $m_k(A, b, c) = 0$ for $k < r - 1$ and $m_{r-1}(A, b, c) \neq 0$. -/
def HasRelativeDegree (A : Matrix V V R) (b c : V → R) (r : ℕ) : Prop :=
  0 < r ∧ (∀ k < r - 1, markovParam A b c k = 0) ∧ markovParam A b c (r - 1) ≠ 0

theorem hasRelativeDegree_def (A : Matrix V V R) (b c : V → R) (r : ℕ) : HasRelativeDegree A b c r =
    (0 < r ∧ (∀ k < r - 1, markovParam A b c k = 0) ∧ markovParam A b c (r - 1) ≠ 0) := rfl

@[simp, grind =]
lemma hasRelativeDegree_iff (A : Matrix V V R) (b c : V → R) (r : ℕ) : HasRelativeDegree A b c r ↔
    0 < r ∧ (∀ k < r - 1, markovParam A b c k = 0) ∧ markovParam A b c (r - 1) ≠ 0 := Iff.rfl

/-- Relative degree is unique when it exists. -/
theorem HasRelativeDegree.unique {A : Matrix V V R} {b c : V → R} {r₁ r₂ : ℕ}
    (h₁ : HasRelativeDegree A b c r₁) (h₂ : HasRelativeDegree A b c r₂) : r₁ = r₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2.2 (h₂.2.1 (r₁ - 1) (by have := h₁.1; omega))
  · exact h₂.2.2 (h₁.2.1 (r₂ - 1) (by have := h₂.1; omega))

/-- Relative degree is invariant under injective ring homomorphisms $f : R \to+* S$. -/
theorem hasRelativeDegree_map_iff {S : Type*} [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) (A : Matrix V V R) (b c : V → R) (r : ℕ) :
    HasRelativeDegree (A.map f) (f ∘ b) (f ∘ c) r ↔ HasRelativeDegree A b c r := by
  simp only [hasRelativeDegree_iff, markovParam_map, ne_eq, map_eq_zero_iff f hf]

end Markov

section MarkovCommSemiring
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- Transposing $(A, b, c)$ to $(A^\top, c, b)$ preserves every Markov parameter. -/
theorem markovParam_transpose (A : Matrix V V R) (b c : V → R) (k : ℕ) :
    markovParam Aᵀ c b k = markovParam A b c k := by
  rw [markovParam, markovParam, ← transpose_pow, dotProduct_mulVec, dotProduct_comm,
    vecMul_transpose]

/-- Relative degree is invariant under transposition $(A, b, c) \mapsto (A^\top, c, b)$. -/
theorem hasRelativeDegree_transpose_iff (A : Matrix V V R) (b c : V → R) (r : ℕ) :
    HasRelativeDegree Aᵀ c b r ↔ HasRelativeDegree A b c r := by
  simp only [hasRelativeDegree_iff, markovParam_transpose]

end MarkovCommSemiring

section MarkovCommRing
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Negating the state matrix multiplies the $k$-th Markov parameter by $(-1)^k$. -/
theorem markovParam_neg (A : Matrix V V R) (b c : V → R) (k : ℕ) :
    markovParam (-A) b c k = (-1 : R) ^ k * markovParam A b c k := by
  rw [markovParam, markovParam, ← neg_one_smul R A, smul_pow, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- Relative degree is invariant under negation $A \mapsto -A$. -/
theorem hasRelativeDegree_neg_iff (A : Matrix V V R) (b c : V → R) (r : ℕ) :
    HasRelativeDegree (-A) b c r ↔ HasRelativeDegree A b c r := by
  have hunit : ∀ k : ℕ, ∀ x : R, (-1 : R) ^ k * x = 0 ↔ x = 0 := fun k x ↦ ⟨fun h ↦ by
    have hmul : (-1 : R) ^ k * ((-1 : R) ^ k * x) = 0 := by rw [h, mul_zero]
    rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul,
    fun h ↦ by simp [h]⟩
  simp only [hasRelativeDegree_iff, markovParam_neg, ne_eq, hunit]

/-- By Cayley–Hamilton, if the first $|V|$ Markov parameters vanish then all vanish. -/
theorem markovParam_eq_zero_of_forall_lt_card {A : Matrix V V R} {b c : V → R}
    (h : ∀ k < Fintype.card V, markovParam A b c k = 0) (k : ℕ) : markovParam A b c k = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let d : ℕ := Fintype.card V
  have hchar : A ^ d = -∑ j ∈ Finset.range d, A.charpoly.coeff j • A ^ j := by
    have heval := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Finset.sum_range_succ] at heval
    have hlead : A.charpoly.coeff d = 1 := by
      rw [show d = A.charpoly.natDegree from A.charpoly_natDegree_eq_dim.symm]
      exact A.charpoly_monic.leadingCoeff
    rwa [hlead, one_smul, add_comm, add_eq_zero_iff_eq_neg] at heval
  induction k using Nat.strong_induction_on with | ind k ih =>
    by_cases hk : k < d
    · exact h k hk
    · have hpow : A ^ k = -∑ j ∈ Finset.range d, A.charpoly.coeff j • A ^ (k - d + j) := by
        rw [show A ^ k = A ^ (k - d) * A ^ d by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          hchar, Matrix.mul_neg, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_smul, ← pow_add])
      rw [markovParam, hpow, neg_mulVec, dotProduct_neg, sum_mulVec, dotProduct_sum, neg_eq_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hj' : j < d := Finset.mem_range.mp hj
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← markovParam_def,
          ih (k - d + j) (by omega), mul_zero]

/-- Cayley–Hamilton upper bound: any relative degree of $(A, b, c)$ on $V$ satisfies $r \le |V|$. -/
theorem HasRelativeDegree.le_card {A : Matrix V V R} {b c : V → R} {r : ℕ}
    (h : HasRelativeDegree A b c r) : r ≤ Fintype.card V := by
  by_contra hlt
  exact h.2.2 (markovParam_eq_zero_of_forall_lt_card (fun k hk ↦ h.2.1 k (by omega)) (r - 1))

end MarkovCommRing

/-! ### Section 2: Rosenbrock zero dynamics, finite invariant zeros, and trajectories -/

section ZeroDynamics
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- A Rosenbrock zero-dynamics tuple $(\mu, x, g)$ for $(A, b, c)$: $x \neq 0$,
$(\mu I - A) x = g b$, and $c \cdot x = 0$. -/
def IsZeroDynamicsTuple (A : Matrix V V R) (b c : V → R) (μ : R) (x : V → R) (g : R) : Prop :=
  x ≠ 0 ∧ (μ • (1 : Matrix V V R) - A).mulVec x = g • b ∧ dotProduct c x = 0

theorem isZeroDynamicsTuple_def (A : Matrix V V R) (b c : V → R) (μ : R) (x : V → R) (g : R) :
    IsZeroDynamicsTuple A b c μ x g =
      (x ≠ 0 ∧ (μ • (1 : Matrix V V R) - A).mulVec x = g • b ∧ dotProduct c x = 0) := rfl

@[simp, grind =]
lemma isZeroDynamicsTuple_iff (A : Matrix V V R) (b c : V → R) (μ : R) (x : V → R) (g : R) :
    IsZeroDynamicsTuple A b c μ x g ↔
      x ≠ 0 ∧ (μ • (1 : Matrix V V R) - A).mulVec x = g • b ∧ dotProduct c x = 0 := Iff.rfl

/-- Scaling a zero-dynamics tuple $(x, g)$ by $a \in R$ preserves zero dynamics if $a x \neq 0$. -/
theorem IsZeroDynamicsTuple.smul {A : Matrix V V R} {b c : V → R} {μ : R} {x : V → R} {g a : R}
    (h : IsZeroDynamicsTuple A b c μ x g) (ha : a • x ≠ 0) :
    IsZeroDynamicsTuple A b c μ (a • x) (a * g) :=
  ⟨ha, by rw [mulVec_smul, h.2.1, smul_smul], by rw [dotProduct_smul, h.2.2, smul_zero]⟩

/-- Over an integral domain, scaling a zero-dynamics tuple by any nonzero scalar preserves it. -/
theorem IsZeroDynamicsTuple.smul_of_ne_zero [IsDomain R] {A : Matrix V V R} {b c : V → R} {μ : R}
    {x : V → R} {g a : R} (h : IsZeroDynamicsTuple A b c μ x g) (ha : a ≠ 0) :
    IsZeroDynamicsTuple A b c μ (a • x) (a * g) := h.smul (smul_ne_zero ha h.1)

/-- Transport of a zero-dynamics tuple along an injective ring homomorphism $f : R \to+* S$. -/
theorem IsZeroDynamicsTuple.map {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {A : Matrix V V R} {b c : V → R} {μ : R} {x : V → R} {g : R}
    (h : IsZeroDynamicsTuple A b c μ x g) :
    IsZeroDynamicsTuple (A.map f) (f ∘ b) (f ∘ c) (f μ) (f ∘ x) (f g) := by
  refine ⟨fun hzero ↦ h.1 (funext fun i ↦ hf (by simpa using congrFun hzero i)), funext fun i ↦ ?_,
    by simpa only [dotProduct, Function.comp_apply, map_sum, map_mul, map_zero] using
      congrArg f h.2.2⟩
  have hi := congrArg f (congrFun h.2.1 i)
  simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_sum, map_mul,
    map_sub] at hi ⊢
  rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- A scalar $\mu \in R$ is a finite invariant zero of $(A, b, c)$ if it admits a Rosenbrock
zero-dynamics tuple $(x, g)$ with $x \neq 0$. -/
def IsFiniteInvariantZero (A : Matrix V V R) (b c : V → R) (μ : R) : Prop :=
  ∃ x g, IsZeroDynamicsTuple A b c μ x g

theorem isFiniteInvariantZero_def (A : Matrix V V R) (b c : V → R) (μ : R) :
    IsFiniteInvariantZero A b c μ = ∃ x g, IsZeroDynamicsTuple A b c μ x g := rfl

@[simp, grind =]
lemma isFiniteInvariantZero_iff (A : Matrix V V R) (b c : V → R) (μ : R) :
    IsFiniteInvariantZero A b c μ ↔ ∃ x g, IsZeroDynamicsTuple A b c μ x g := Iff.rfl

/-- Transport of finite invariant zeros along an injective ring homomorphism $f : R \to+* S$. -/
theorem IsFiniteInvariantZero.map {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {A : Matrix V V R} {b c : V → R} {μ : R}
    (h : IsFiniteInvariantZero A b c μ) : IsFiniteInvariantZero (A.map f) (f ∘ b) (f ∘ c) (f μ) :=
  let ⟨x, g, hzg⟩ := h; ⟨f ∘ x, f g, hzg.map hf⟩

end ZeroDynamics

section ZeroDynamicsTrajectory

/-- The exponential zero-dynamics state trajectory $t \mapsto e^{\mu t} x$. -/
noncomputable def zeroDynamicsState {V : Type*} (μ : ℝ) (x : V → ℝ) (t : ℝ) : V → ℝ :=
  Real.exp (μ * t) • x

theorem zeroDynamicsState_def {V : Type*} (μ : ℝ) (x : V → ℝ) (t : ℝ) :
    zeroDynamicsState μ x t = Real.exp (μ * t) • x := rfl

@[simp, grind =] lemma zeroDynamicsState_apply {V : Type*} (μ : ℝ) (x : V → ℝ) (t : ℝ) (i : V) :
    zeroDynamicsState μ x t i = Real.exp (μ * t) * x i := rfl

@[simp, grind =] lemma zeroDynamicsState_zero {V : Type*} (μ : ℝ) (x : V → ℝ) :
    zeroDynamicsState μ x 0 = x := by simp [zeroDynamicsState]

/-- The exponential zero-dynamics input trajectory $t \mapsto e^{\mu t} g$. -/
noncomputable def zeroDynamicsInput (μ g : ℝ) (t : ℝ) : ℝ := Real.exp (μ * t) * g

theorem zeroDynamicsInput_def (μ g : ℝ) (t : ℝ) :
    zeroDynamicsInput μ g t = Real.exp (μ * t) * g := rfl

@[simp, grind =] lemma zeroDynamicsInput_zero (μ g : ℝ) :
    zeroDynamicsInput μ g 0 = g := by simp [zeroDynamicsInput]

/-- Exact squared $L^2$ output energy $\int_0^T (c_\tau \cdot (e^{\mu t} x))^2 \, dt$. -/
theorem intervalIntegral_sq_dotProduct_zeroDynamicsState {V : Type*} [Fintype V]
    (c_τ x : V → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (dotProduct c_τ (zeroDynamicsState μ x t)) ^ 2 =
      (dotProduct c_τ x) ^ 2 * ((Real.exp (2 * μ * T) - 1) / (2 * μ)) := by
  have hfun : (fun t ↦ (dotProduct c_τ (zeroDynamicsState μ x t)) ^ 2) =
      fun t ↦ (dotProduct c_τ x) ^ 2 * Real.exp (2 * μ * t) := funext fun t ↦ by
    rw [zeroDynamicsState_def, dotProduct_smul, smul_eq_mul, mul_pow, ← Real.exp_natCast_mul]
    push_cast; ring_nf
  rw [hfun, intervalIntegral.integral_const_mul]; congr 1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ Real.exp (2 * μ * s) / (2 * μ)) (Real.exp (2 * μ * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s ↦ 2 * μ * s) (2 * μ) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * μ)
    simpa [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hμ)] using (hlin.exp).div_const (2 * μ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
  simp [sub_div]

/-- For $\mu > 0$ and $c_\tau \cdot x \neq 0$, the target $L^2$ energy diverges to $+\infty$. -/
theorem tendsto_intervalIntegral_sq_dotProduct_zeroDynamicsState_atTop {V : Type*} [Fintype V]
    {c_τ x : V → ℝ} (hcx : dotProduct c_τ x ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, (dotProduct c_τ (zeroDynamicsState μ x t)) ^ 2)
      atTop atTop := by
  simp_rw [intervalIntegral_sq_dotProduct_zeroDynamicsState c_τ x hμ.ne']
  have hpos_2μ : 0 < 2 * μ := by linarith
  have hexp := Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hpos_2μ tendsto_id)
  have hdiv : Tendsto (fun T : ℝ ↦ (Real.exp (2 * μ * T) - 1) / (2 * μ)) atTop atTop := by
    simpa only [div_eq_inv_mul, sub_eq_add_neg, Function.comp_apply, id_eq] using
      Tendsto.const_mul_atTop (inv_pos.mpr hpos_2μ) (hexp.atTop_add tendsto_const_nhds)
  exact Tendsto.const_mul_atTop (sq_pos_of_ne_zero hcx) hdiv

end ZeroDynamicsTrajectory

section ZeroDynamicsReal
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complexification of a real zero-dynamics tuple via $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem IsZeroDynamicsTuple.complexify {A : Matrix V V ℝ} {b c : V → ℝ} {μ : ℝ} {x : V → ℝ}
    {g : ℝ} (h : IsZeroDynamicsTuple A b c μ x g) :
    IsZeroDynamicsTuple (A.map Complex.ofRealHom) ((↑) ∘ b) ((↑) ∘ c) (μ : ℂ) ((↑) ∘ x)
      (g : ℂ) := h.map Complex.ofReal_injective

/-- Complexification of a real finite invariant zero via $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem IsFiniteInvariantZero.complexify {A : Matrix V V ℝ} {b c : V → ℝ} {μ : ℝ}
    (h : IsFiniteInvariantZero A b c μ) :
    IsFiniteInvariantZero (A.map Complex.ofRealHom) ((↑) ∘ b) ((↑) ∘ c) (μ : ℂ) :=
  h.map Complex.ofReal_injective

/-- Any real zero-dynamics tuple $(\mu, x, g)$ solves $\dot{x} = A x + b u$ via
$x(t) = e^{\mu t} x$, $u(t) = e^{\mu t} g$. -/
theorem IsZeroDynamicsTuple.hasDerivAt_zeroDynamicsState {A : Matrix V V ℝ} {b c : V → ℝ}
    {μ : ℝ} {x : V → ℝ} {g : ℝ} (h : IsZeroDynamicsTuple A b c μ x g) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ zeroDynamicsState μ x s i)
      ((A.mulVec (zeroDynamicsState μ x t) + zeroDynamicsInput μ g t • b) i) t := by
  have hμx : μ • x = A.mulVec x + g • b := by
    have heq := h.2.1; rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add'] at heq
  have hcoord : μ * x i = A.mulVec x i + g * b i := by
    simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using congrFun hμx i
  have hlin : HasDerivAt (fun s ↦ μ * s) μ t := by simpa using (hasDerivAt_id t).const_mul μ
  have hval : (Real.exp (μ * t) * μ) * x i =
      (A.mulVec (zeroDynamicsState μ x t) + zeroDynamicsInput μ g t • b) i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroDynamicsState_def,
      zeroDynamicsInput_def, mulVec_smul]
    rw [mul_assoc, hcoord]; ring
  rw [← hval]; exact (hlin.exp).mul_const (x i)

/-- Along a zero-dynamics exponential trajectory, $c \cdot x(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem IsZeroDynamicsTuple.dotProduct_zeroDynamicsState {A : Matrix V V ℝ} {b c : V → ℝ}
    {μ : ℝ} {x : V → ℝ} {g : ℝ} (h : IsZeroDynamicsTuple A b c μ x g) (t : ℝ) :
    dotProduct c (zeroDynamicsState μ x t) = 0 := by
  rw [zeroDynamicsState_def, dotProduct_smul, h.2.2, smul_zero]

/-- The squared $L^2$ monitor energy $\int_0^T (c \cdot x(t))^2 \, dt$ vanishes identically. -/
theorem IsZeroDynamicsTuple.intervalIntegral_sq_monitor_zero {A : Matrix V V ℝ} {b c : V → ℝ}
    {μ : ℝ} {x : V → ℝ} {g : ℝ} (h : IsZeroDynamicsTuple A b c μ x g) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (dotProduct c (zeroDynamicsState μ x t)) ^ 2 = 0 := by
  simp [h.dotProduct_zeroDynamicsState]

end ZeroDynamicsReal

/-! ### Section 3: Transfer function, characteristic polynomials, and Faddeev–LeVerrier -/

section TransferPolynomials
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- The characteristic denominator polynomial $D(s) = \det(s I - A)$ of $(A, b, c)$. -/
noncomputable def sisoDenomPoly (A : Matrix V V R) : R[X] := A.charpoly

theorem sisoDenomPoly_def (A : Matrix V V R) : sisoDenomPoly A = A.charpoly := rfl

@[simp, grind =] lemma sisoDenomPoly_eval (A : Matrix V V R) (s : R) :
    (sisoDenomPoly A).eval s = (s • (1 : Matrix V V R) - A).det := by
  rw [sisoDenomPoly, eval_charpoly]
  exact congrArg Matrix.det (by ext i j; by_cases hij : i = j <;> simp [hij])

/-- `Matrix.sisoDenomPoly A` is monic. -/
theorem sisoDenomPoly_monic (A : Matrix V V R) : (sisoDenomPoly A).Monic := A.charpoly_monic

/-- Over a nontrivial commutative ring, $\deg D(s) = |V|$. -/
theorem sisoDenomPoly_natDegree [Nontrivial R] (A : Matrix V V R) :
    (sisoDenomPoly A).natDegree = Fintype.card V := A.charpoly_natDegree_eq_dim

/-- Functoriality of `Matrix.sisoDenomPoly` under ring homomorphisms. -/
theorem sisoDenomPoly_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix V V R) :
    sisoDenomPoly (A.map f) = (sisoDenomPoly A).map f := by
  rw [sisoDenomPoly, sisoDenomPoly, charpoly, charpoly, charmatrix_map]
  simpa only [RingHom.mapMatrix_apply, Polynomial.coe_mapRingHom] using
    ((Polynomial.mapRingHom f).map_det A.charmatrix).symm

/-- The adjugate numerator polynomial $N(s) = c \cdot (\mathrm{adj}(s I - A) b)$ of $(A, b, c)$. -/
noncomputable def sisoNumerPoly (A : Matrix V V R) (b c : V → R) : R[X] :=
  dotProduct (Polynomial.C ∘ c) ((Matrix.charmatrix A).adjugate.mulVec (Polynomial.C ∘ b))

theorem sisoNumerPoly_def (A : Matrix V V R) (b c : V → R) : sisoNumerPoly A b c =
    dotProduct (Polynomial.C ∘ c) ((Matrix.charmatrix A).adjugate.mulVec (Polynomial.C ∘ b)) := rfl

@[simp, grind =] lemma sisoNumerPoly_eval (A : Matrix V V R) (b c : V → R) (s : R) :
    (sisoNumerPoly A b c).eval s =
      dotProduct c ((s • (1 : Matrix V V R) - A).adjugate.mulVec b) := by
  have hcm : (Matrix.charmatrix A).map (Polynomial.evalRingHom s) = s • (1 : Matrix V V R) - A := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [hij]
  have hadj : (Matrix.charmatrix A).adjugate.map (Polynomial.evalRingHom s) =
      (s • (1 : Matrix V V R) - A).adjugate := by
    have h := (Polynomial.evalRingHom s).map_adjugate (Matrix.charmatrix A)
    simp only [RingHom.mapMatrix_apply] at h; rw [h, hcm]
  change Polynomial.evalRingHom s (sisoNumerPoly A b c) = _; rw [sisoNumerPoly_def]
  simp only [dotProduct, mulVec, Function.comp_apply, map_sum, map_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hij := congrFun (congrFun hadj i) j
  simp only [Matrix.map_apply, Polynomial.coe_evalRingHom] at hij; rw [hij]

/-- Functoriality of `Matrix.sisoNumerPoly` under ring homomorphisms. -/
theorem sisoNumerPoly_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix V V R)
    (b c : V → R) : sisoNumerPoly (A.map f) (f ∘ b) (f ∘ c) = (sisoNumerPoly A b c).map f := by
  have hadj : (Matrix.charmatrix (A.map f)).adjugate =
      (Matrix.charmatrix A).adjugate.map (Polynomial.mapRingHom f) := by
    have h := (Polynomial.mapRingHom f).map_adjugate (Matrix.charmatrix A)
    simp only [RingHom.mapMatrix_apply, Polynomial.coe_mapRingHom] at h
    rw [charmatrix_map, ← h]; rfl
  change _ = Polynomial.mapRingHom f (sisoNumerPoly A b c)
  rw [sisoNumerPoly_def, sisoNumerPoly_def, hadj]
  simp only [dotProduct, mulVec, Function.comp_apply, map_sum, map_mul,
    Polynomial.coe_mapRingHom, Polynomial.map_C, Matrix.map_apply]

private lemma coeff_sisoNumerPoly_eq_dotProduct_matPolyEquiv (A : Matrix V V R) (b c : V → R)
    (m : ℕ) : (sisoNumerPoly A b c).coeff m =
      dotProduct c (((matPolyEquiv (Matrix.charmatrix A).adjugate).coeff m).mulVec b) := by
  change (Polynomial.lcoeff R m) (sisoNumerPoly A b c) = _
  rw [sisoNumerPoly_def, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Function.comp_apply, Polynomial.coeff_C_mul, mulVec, dotProduct]
  congr 1; change (Polynomial.lcoeff R m) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.lcoeff_apply, Function.comp_apply, Polynomial.coeff_mul_C]
    exact congrArg (· * b j) (matPolyEquiv_coeff_apply _ m i j).symm

private lemma matPolyEquiv_adjugate_rec (A : Matrix V V R) (m : ℕ) :
    (matPolyEquiv (Matrix.charmatrix A).adjugate).coeff m =
      A * (matPolyEquiv (Matrix.charmatrix A).adjugate).coeff (m + 1) +
        (sisoDenomPoly A).coeff (m + 1) • (1 : Matrix V V R) := by
  set P : (Matrix V V R)[X] := matPolyEquiv (Matrix.charmatrix A).adjugate
  have hmul : (Polynomial.X - Polynomial.C A) * P =
      matPolyEquiv ((sisoDenomPoly A) • (1 : Matrix V V R[X])) := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, Matrix.mul_adjugate, sisoDenomPoly_def, charpoly]
  have hcoeff := congrArg (fun Q : (Matrix V V R)[X] ↦ Q.coeff (m + 1)) hmul
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hcoeff
  have hrhs : (matPolyEquiv ((sisoDenomPoly A) • (1 : Matrix V V R[X]))).coeff (m + 1) =
      (sisoDenomPoly A).coeff (m + 1) • (1 : Matrix V V R) := by
    ext i j; rw [matPolyEquiv_coeff_apply]; by_cases hij : i = j <;> simp [hij]
  rw [hrhs] at hcoeff; exact eq_add_of_sub_eq' hcoeff

private lemma matPolyEquiv_adjugate_coeff_eq_zero_of_card_le (A : Matrix V V R) {m : ℕ}
    (hm : Fintype.card V ≤ m) :
    (matPolyEquiv (Matrix.charmatrix A).adjugate).coeff m = 0 := by
  set P : (Matrix V V R)[X] := matPolyEquiv (Matrix.charmatrix A).adjugate
  have hstep : ∀ n : ℕ, Fintype.card V ≤ n → P.coeff n = A * P.coeff (n + 1) := fun n hn ↦ by
    have hdeg : (sisoDenomPoly A).natDegree ≤ Fintype.card V := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · simp [Subsingleton.elim (sisoDenomPoly A) 0]
      · exact le_of_eq (sisoDenomPoly_natDegree A)
    have hzero : (sisoDenomPoly A).coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simpa [P, hzero] using matPolyEquiv_adjugate_rec A n
  have hiter : ∀ t n : ℕ, Fintype.card V ≤ n → P.coeff n = A ^ t * P.coeff (n + t) := fun t ↦ by
    induction t with
    | zero => intro n _; simp
    | succ t ih =>
      intro n hn; rw [hstep n hn, ih (n + 1) (by omega), ← Matrix.mul_assoc, ← pow_succ']
      congr 2; omega
  rw [hiter (P.natDegree + 1) m hm,
    Polynomial.coeff_eq_zero_of_natDegree_lt (n := m + (P.natDegree + 1)) (by omega),
    Matrix.mul_zero]

private lemma matPolyEquiv_adjugate_coeff_card_sub_one_sub (A : Matrix V V R) {k : ℕ}
    (hk : k < Fintype.card V) :
    (matPolyEquiv (Matrix.charmatrix A).adjugate).coeff (Fintype.card V - 1 - k) =
      A ^ k + ∑ j ∈ Finset.range k, (sisoDenomPoly A).coeff (Fintype.card V - k + j) • A ^ j := by
  set N : ℕ := Fintype.card V
  induction k with
  | zero =>
    have hrec := matPolyEquiv_adjugate_rec A (N - 1)
    rw [show N - 1 + 1 = N by omega,
      matPolyEquiv_adjugate_coeff_eq_zero_of_card_le A le_rfl] at hrec
    have hlead : (sisoDenomPoly A).coeff N = 1 := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Subsingleton.elim _ _
      · rw [show N = (sisoDenomPoly A).natDegree from (sisoDenomPoly_natDegree A).symm]
        exact (sisoDenomPoly_monic A).leadingCoeff
    simpa [N, hlead] using hrec
  | succ k ih =>
    have hrec := matPolyEquiv_adjugate_rec A (N - 1 - (k + 1))
    rw [show N - 1 - (k + 1) + 1 = N - 1 - k by omega, ih (by omega)] at hrec
    rw [hrec, Matrix.mul_add, ← pow_succ', Finset.mul_sum, Finset.sum_range_succ']
    have hsum : ∑ j ∈ Finset.range k, A * ((sisoDenomPoly A).coeff (N - k + j) • A ^ j) =
        ∑ j ∈ Finset.range k, (sisoDenomPoly A).coeff (N - (k + 1) + (j + 1)) • A ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_smul, ← pow_succ', show N - k + j = N - (k + 1) + (j + 1) by omega]
    rw [hsum, show N - 1 - k = N - (k + 1) + 0 by omega, pow_zero, add_assoc]

/-- All coefficients of `Matrix.sisoNumerPoly A b c` of degree at least $|V|$ vanish. -/
theorem coeff_sisoNumerPoly_eq_zero_of_card_le (A : Matrix V V R) (b c : V → R) {m : ℕ}
    (hm : Fintype.card V ≤ m) : (sisoNumerPoly A b c).coeff m = 0 := by
  rw [coeff_sisoNumerPoly_eq_dotProduct_matPolyEquiv,
    matPolyEquiv_adjugate_coeff_eq_zero_of_card_le A hm, zero_mulVec, dotProduct_zero]

/-- Faddeev–LeVerrier coefficient formula for `Matrix.sisoNumerPoly`: for $0 \le k < |V|$,
$[X^{|V| - 1 - k}] N(X) = m_k(A, b, c) + \sum_{j=0}^{k-1} \chi_{|V| - k + j} m_j(A, b, c)$. -/
theorem coeff_sisoNumerPoly_card_sub_one_sub (A : Matrix V V R) (b c : V → R) {k : ℕ}
    (hk : k < Fintype.card V) :
    (sisoNumerPoly A b c).coeff (Fintype.card V - 1 - k) = markovParam A b c k +
      ∑ j ∈ Finset.range k,
        (sisoDenomPoly A).coeff (Fintype.card V - k + j) * markovParam A b c j := by
  rw [coeff_sisoNumerPoly_eq_dotProduct_matPolyEquiv,
    matPolyEquiv_adjugate_coeff_card_sub_one_sub A hk, add_mulVec, dotProduct_add,
    sum_mulVec, dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, markovParam_def])

private lemma HasRelativeDegree.coeff_sisoNumerPoly_card_sub {A : Matrix V V R} {b c : V → R}
    {r : ℕ} (h : HasRelativeDegree A b c r) :
    (sisoNumerPoly A b c).coeff (Fintype.card V - r) = markovParam A b c (r - 1) := by
  have hle := h.le_card; have hpos := h.1
  rw [show Fintype.card V - r = Fintype.card V - 1 - (r - 1) by omega,
    coeff_sisoNumerPoly_card_sub_one_sub A b c (by omega),
    Finset.sum_eq_zero fun j hj ↦ by rw [h.2.1 j (Finset.mem_range.mp hj), mul_zero], add_zero]

/-- If $(A, b, c)$ has relative degree $r$, its numerator polynomial is nonzero. -/
theorem HasRelativeDegree.sisoNumerPoly_ne_zero {A : Matrix V V R} {b c : V → R} {r : ℕ}
    (h : HasRelativeDegree A b c r) : sisoNumerPoly A b c ≠ 0 := fun hzero ↦ by
  have hcoeff := h.coeff_sisoNumerPoly_card_sub
  rw [hzero, Polynomial.coeff_zero] at hcoeff; exact h.2.2 hcoeff.symm

/-- If $(A, b, c)$ has relative degree $r$, then $\deg D(s) = |V|$. -/
theorem HasRelativeDegree.natDegree_sisoDenomPoly {A : Matrix V V R} {b c : V → R} {r : ℕ}
    (h : HasRelativeDegree A b c r) : (sisoDenomPoly A).natDegree = Fintype.card V := by
  have : Nontrivial R := ⟨⟨markovParam A b c (r - 1), 0, h.2.2⟩⟩; exact sisoDenomPoly_natDegree A

/-- If $(A, b, c)$ has relative degree $r$, then $\deg N(s) = |V| - r$. -/
theorem HasRelativeDegree.natDegree_sisoNumerPoly {A : Matrix V V R} {b c : V → R} {r : ℕ}
    (h : HasRelativeDegree A b c r) : (sisoNumerPoly A b c).natDegree = Fintype.card V - r := by
  have hle := h.le_card; have hpos := h.1
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (by rw [h.coeff_sisoNumerPoly_card_sub]; exact h.2.2)
  by_cases hmN : Fintype.card V ≤ m
  · exact coeff_sisoNumerPoly_eq_zero_of_card_le A b c hmN
  · let k : ℕ := Fintype.card V - 1 - m; have hk_lt : k < r - 1 := by omega
    rw [show m = Fintype.card V - 1 - k by omega,
      coeff_sisoNumerPoly_card_sub_one_sub A b c (by omega), h.2.1 k hk_lt, zero_add]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [h.2.1 j (lt_trans (Finset.mem_range.mp hj) hk_lt), mul_zero]

/-- If $(A, b, c)$ has relative degree $r$, the leading coefficient of $N(s)$ is $m_{r-1}$. -/
theorem HasRelativeDegree.leadingCoeff_sisoNumerPoly {A : Matrix V V R} {b c : V → R} {r : ℕ}
    (h : HasRelativeDegree A b c r) :
    (sisoNumerPoly A b c).leadingCoeff = markovParam A b c (r - 1) := by
  rw [Polynomial.leadingCoeff, h.natDegree_sisoNumerPoly, h.coeff_sisoNumerPoly_card_sub]

/-- Exact pole-zero degree excess equals the relative degree: $\deg D(s) - \deg N(s) = r$. -/
theorem HasRelativeDegree.natDegree_sisoDenomPoly_sub_sisoNumerPoly {A : Matrix V V R}
    {b c : V → R} {r : ℕ} (h : HasRelativeDegree A b c r) :
    (sisoDenomPoly A).natDegree - (sisoNumerPoly A b c).natDegree = r := by
  have hle := h.le_card; rw [h.natDegree_sisoDenomPoly, h.natDegree_sisoNumerPoly]; omega

end TransferPolynomials

section TransferField
variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

/-- The strictly proper SISO transfer function $G(s) = c \cdot ((s I - A)^{-1} b)$ at $s \in K$. -/
noncomputable def sisoTransferFun (A : Matrix V V K) (b c : V → K) (s : K) : K :=
  dotProduct c ((s • (1 : Matrix V V K) - A)⁻¹.mulVec b)

theorem sisoTransferFun_def (A : Matrix V V K) (b c : V → K) (s : K) :
    sisoTransferFun A b c s = dotProduct c ((s • (1 : Matrix V V K) - A)⁻¹.mulVec b) := rfl

/-- Cleared-denominator Cramer identity: away from eigenvalues, $G(s) D(s) = N(s)$. -/
theorem sisoTransferFun_mul_denom (A : Matrix V V K) (b c : V → K) {s : K}
    (hs : (sisoDenomPoly A).eval s ≠ 0) :
    sisoTransferFun A b c s * (sisoDenomPoly A).eval s = (sisoNumerPoly A b c).eval s := by
  set M : Matrix V V K := s • (1 : Matrix V V K) - A
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simpa [M] using hs)
  have hvec : M⁻¹.mulVec (M.det • b) = M.adjugate.mulVec b := by
    rw [← one_mulVec b, ← smul_mulVec, ← Matrix.mul_adjugate, ← mulVec_mulVec, mulVec_mulVec,
      Matrix.nonsing_inv_mul M hdet, one_mulVec, one_mulVec]
  rw [sisoTransferFun_def, sisoDenomPoly_eval, sisoNumerPoly_eval, mul_comm, ← smul_eq_mul,
    ← dotProduct_smul, ← mulVec_smul, hvec]

/-- Cramer's rational formula away from eigenvalues: $G(s) = N(s) / D(s)$. -/
theorem sisoTransferFun_eq_div (A : Matrix V V K) (b c : V → K) {s : K}
    (hs : (sisoDenomPoly A).eval s ≠ 0) :
    sisoTransferFun A b c s = (sisoNumerPoly A b c).eval s / (sisoDenomPoly A).eval s :=
  eq_div_of_mul_eq hs (sisoTransferFun_mul_denom A b c hs)

/-- Functoriality of `Matrix.sisoTransferFun` under field homomorphisms $f : K \to+* L$. -/
theorem sisoTransferFun_map {L : Type*} [Field L] (f : K →+* L) (A : Matrix V V K)
    (b c : V → K) (s : K) :
    sisoTransferFun (A.map f) (f ∘ b) (f ∘ c) (f s) = f (sisoTransferFun A b c s) := by
  simp only [sisoTransferFun_def, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← sisoNumerPoly_eval, ← sisoDenomPoly_eval, sisoNumerPoly_map,
    sisoDenomPoly_map, Polynomial.eval_map_apply, map_mul, map_inv₀]

/-- Every finite invariant zero away from the eigenvalues of $A$ is a root of $N(s)$. -/
theorem IsFiniteInvariantZero.eval_sisoNumerPoly_eq_zero {A : Matrix V V K} {b c : V → K} {μ : K}
    (hzero : IsFiniteInvariantZero A b c μ) (hden : (sisoDenomPoly A).eval μ ≠ 0) :
    (sisoNumerPoly A b c).eval μ = 0 := by
  rcases hzero with ⟨x, g, hx, hAx, hcx⟩
  set M : Matrix V V K := μ • (1 : Matrix V V K) - A
  have hdet : M.det ≠ 0 := by simpa [M] using hden
  have hadj : M.det • x = g • (M.adjugate.mulVec b) := by
    rw [← one_mulVec x, ← smul_mulVec, ← Matrix.adjugate_mul, ← mulVec_mulVec, hAx, mulVec_smul]
  have hg : g ≠ 0 := fun hg0 ↦ by
    rw [hg0, zero_smul] at hadj; exact hx ((smul_eq_zero.mp hadj).resolve_left hdet)
  have hdot : (0 : K) = g * (sisoNumerPoly A b c).eval μ := by
    rw [← mul_zero M.det, ← hcx, ← smul_eq_mul, ← dotProduct_smul, hadj, dotProduct_smul,
      smul_eq_mul, sisoNumerPoly_eval]
  exact (mul_eq_zero.mp hdot.symm).resolve_left hg

/-- Away from eigenvalues and with $b \neq 0$, every root of $N(s)$ is a finite invariant zero. -/
theorem isFiniteInvariantZero_of_eval_sisoNumerPoly_eq_zero {A : Matrix V V K} {b c : V → K}
    {μ : K} (hden : (sisoDenomPoly A).eval μ ≠ 0) (hnum : (sisoNumerPoly A b c).eval μ = 0)
    (hb : b ≠ 0) : IsFiniteInvariantZero A b c μ := by
  set M : Matrix V V K := μ • (1 : Matrix V V K) - A
  have hdet : M.det ≠ 0 := by simpa [M] using hden
  have hMb : M.mulVec (M.adjugate.mulVec b) = M.det • b := by
    rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec]
  refine ⟨M.adjugate.mulVec b, M.det, fun hx0 ↦ ?_, hMb, by simpa [M] using hnum⟩
  rw [hx0, mulVec_zero] at hMb; exact hb ((smul_eq_zero.mp hMb.symm).resolve_left hdet)

/-- Away from eigenvalues and with $b \neq 0$, finite invariant zeros are roots of $N(s)$. -/
theorem isFiniteInvariantZero_iff_eval_sisoNumerPoly_eq_zero {A : Matrix V V K} {b c : V → K}
    {μ : K} (hden : (sisoDenomPoly A).eval μ ≠ 0) (hb : b ≠ 0) :
    IsFiniteInvariantZero A b c μ ↔ (sisoNumerPoly A b c).eval μ = 0 :=
  ⟨fun h ↦ h.eval_sisoNumerPoly_eq_zero hden,
    fun h ↦ isFiniteInvariantZero_of_eval_sisoNumerPoly_eq_zero hden h hb⟩

end TransferField

/-! ### Section 4: Infinite zeros and high-frequency transfer-function ratio asymptotics -/

section InfiniteZeros
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex transfer function $G(s)$ of $(A, b, c)$ has an infinite zero of order $r$ if
$s^q G(s) \to 0$ as $|s| \to \infty$ for all $q < r$ and $s^r G(s) \to L \neq 0$. -/
def HasInfiniteZeroOfOrder (A : Matrix V V ℂ) (b c : V → ℂ) (r : ℕ) : Prop :=
  (∀ q < r, Tendsto (fun s : ℂ ↦ s ^ q * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 0)) ∧
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun s : ℂ ↦ s ^ r * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 L)

theorem hasInfiniteZeroOfOrder_def (A : Matrix V V ℂ) (b c : V → ℂ) (r : ℕ) :
    HasInfiniteZeroOfOrder A b c r =
      ((∀ q < r, Tendsto (fun s : ℂ ↦ s ^ q * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 0)) ∧
        ∃ L : ℂ, L ≠ 0 ∧
          Tendsto (fun s : ℂ ↦ s ^ r * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 L)) := rfl

@[simp, grind =]
lemma hasInfiniteZeroOfOrder_iff (A : Matrix V V ℂ) (b c : V → ℂ) (r : ℕ) :
    HasInfiniteZeroOfOrder A b c r ↔
      (∀ q < r, Tendsto (fun s : ℂ ↦ s ^ q * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 0)) ∧
        ∃ L : ℂ, L ≠ 0 ∧
          Tendsto (fun s : ℂ ↦ s ^ r * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 L) := Iff.rfl

/-- The order of an infinite zero is unique when it exists. -/
theorem HasInfiniteZeroOfOrder.unique {A : Matrix V V ℂ} {b c : V → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasInfiniteZeroOfOrder A b c r₁) (h₂ : HasInfiniteZeroOfOrder A b c r₂) : r₁ = r₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases h₁.2 with ⟨L, hL, hlim⟩; exact hL (tendsto_nhds_unique hlim (h₂.1 r₁ hlt))
  · rcases h₂.2 with ⟨L, hL, hlim⟩; exact hL (tendsto_nhds_unique hlim (h₁.1 r₂ hgt))

private lemma eventually_eval_ne_zero_cobounded {P : ℂ[X]} (hP : P ≠ 0) :
    ∀ᶠ s : ℂ in cobounded ℂ, P.eval s ≠ 0 :=
  isBounded_compl_iff.mp <| by
    simpa [Set.compl_ofPred] using (P.roots.toFinset.finite_toSet.subset fun s hs ↦ by
      simpa [Polynomial.mem_roots hP, Polynomial.IsRoot.def] using hs).isBounded

private lemma tendsto_eval_div_cobounded_of_degree_eq {P Q : ℂ[X]} (hdeg : P.degree = Q.degree) :
    Tendsto (fun s : ℂ ↦ P.eval s / Q.eval s) (cobounded ℂ)
      (𝓝 (P.leadingCoeff / Q.leadingCoeff)) := by
  have hdiv : (fun s : ℂ ↦ P.eval s / Q.eval s) ~[cobounded ℂ]
      fun s ↦ (P.leadingCoeff * s ^ P.natDegree) / (Q.leadingCoeff * s ^ Q.natDegree) :=
    (Polynomial.isEquivalent_cobounded_leading_monomial (P := P)).div
      (Polynomial.isEquivalent_cobounded_leading_monomial (P := Q))
  have hconst : (fun s : ℂ ↦ (P.leadingCoeff * s ^ P.natDegree) /
      (Q.leadingCoeff * s ^ Q.natDegree)) =ᶠ[cobounded ℂ] fun _ ↦ P.leadingCoeff / Q.leadingCoeff :=
    (eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)).mono fun s hs ↦ by
      dsimp only
      rw [Polynomial.natDegree_eq_natDegree hdeg,
        mul_div_mul_right _ _ (pow_ne_zero _ (norm_pos_iff.mp (by linarith)))]
  simpa using (hdiv.trans hconst.isEquivalent).tendsto_const

private lemma eventuallyEq_pow_mul_sisoTransferFun (A : Matrix V V ℂ) (b c : V → ℂ) (q : ℕ) :
    (fun s : ℂ ↦ s ^ q * sisoTransferFun A b c s) =ᶠ[cobounded ℂ]
      fun s ↦ (Polynomial.X ^ q * sisoNumerPoly A b c).eval s / (sisoDenomPoly A).eval s :=
  (eventually_eval_ne_zero_cobounded (sisoDenomPoly_monic A).ne_zero).mono fun s hs ↦ by
    dsimp only; rw [sisoTransferFun_eq_div A b c hs, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, mul_div_assoc']

private lemma HasRelativeDegree.degree_sisoNumerPoly {A : Matrix V V ℂ} {b c : V → ℂ} {r : ℕ}
    (h : HasRelativeDegree A b c r) :
    (sisoNumerPoly A b c).degree = ((Fintype.card V - r : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree h.sisoNumerPoly_ne_zero, h.natDegree_sisoNumerPoly]

/-- If $(A, b, c)$ over $\mathbb{C}$ has relative degree $r$, then $s^q G(s) \to 0$ for $q < r$. -/
theorem HasRelativeDegree.tendsto_pow_mul_sisoTransferFun_zero {A : Matrix V V ℂ} {b c : V → ℂ}
    {r q : ℕ} (h : HasRelativeDegree A b c r) (hq : q < r) :
    Tendsto (fun s : ℂ ↦ s ^ q * sisoTransferFun A b c s) (cobounded ℂ) (𝓝 0) := by
  refine ((Polynomial.isLittleO_cobounded_of_degree_lt ?_).tendsto_div_nhds_zero).congr'
    (eventuallyEq_pow_mul_sisoTransferFun A b c q).symm
  have hle := h.le_card
  rw [Polynomial.degree_mul, Polynomial.degree_X_pow, h.degree_sisoNumerPoly,
    Polynomial.degree_eq_natDegree (sisoDenomPoly_monic A).ne_zero, h.natDegree_sisoDenomPoly]
  exact_mod_cast (by omega : q + (Fintype.card V - r) < Fintype.card V)

/-- If $(A, b, c)$ over $\mathbb{C}$ has relative degree $r$, then $s^r G(s) \to m_{r-1}$. -/
theorem HasRelativeDegree.tendsto_pow_mul_sisoTransferFun {A : Matrix V V ℂ} {b c : V → ℂ}
    {r : ℕ} (h : HasRelativeDegree A b c r) :
    Tendsto (fun s : ℂ ↦ s ^ r * sisoTransferFun A b c s) (cobounded ℂ)
      (𝓝 (markovParam A b c (r - 1))) := by
  have hle := h.le_card
  have hdeg : (Polynomial.X ^ r * sisoNumerPoly A b c).degree = (sisoDenomPoly A).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_X_pow, h.degree_sisoNumerPoly,
      Polynomial.degree_eq_natDegree (sisoDenomPoly_monic A).ne_zero, h.natDegree_sisoDenomPoly]
    exact_mod_cast (by omega : r + (Fintype.card V - r) = Fintype.card V)
  have hlim := (tendsto_eval_div_cobounded_of_degree_eq hdeg).congr'
    (eventuallyEq_pow_mul_sisoTransferFun A b c r).symm
  rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, one_mul,
    h.leadingCoeff_sisoNumerPoly, (sisoDenomPoly_monic A).leadingCoeff, div_one] at hlim

/-- A complex SISO triple of relative degree $r$ has an infinite zero of order $r$. -/
theorem HasRelativeDegree.hasInfiniteZeroOfOrder {A : Matrix V V ℂ} {b c : V → ℂ} {r : ℕ}
    (h : HasRelativeDegree A b c r) : HasInfiniteZeroOfOrder A b c r :=
  ⟨fun _ hq ↦ h.tendsto_pow_mul_sisoTransferFun_zero hq,
    markovParam A b c (r - 1), h.2.2, h.tendsto_pow_mul_sisoTransferFun⟩

/-- Over $\mathbb{C}$, an infinite zero of order $r$ is equivalent to relative degree $r$. -/
theorem hasInfiniteZeroOfOrder_iff_hasRelativeDegree (A : Matrix V V ℂ) (b c : V → ℂ) (r : ℕ) :
    HasInfiniteZeroOfOrder A b c r ↔ HasRelativeDegree A b c r := by
  refine ⟨fun hinf ↦ ?_, HasRelativeDegree.hasInfiniteZeroOfOrder⟩
  have hex : ∃ k : ℕ, markovParam A b c k ≠ 0 := by
    by_contra hall; push Not at hall
    have hN0 : sisoNumerPoly A b c = 0 := by
      ext m; by_cases hm : Fintype.card V ≤ m
      · exact coeff_sisoNumerPoly_eq_zero_of_card_le A b c hm
      · let k : ℕ := Fintype.card V - 1 - m
        rw [show m = Fintype.card V - 1 - k by omega,
          coeff_sisoNumerPoly_card_sub_one_sub A b c (by omega), hall k, zero_add,
          Polynomial.coeff_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]
    have hev : (fun _ : ℂ ↦ (0 : ℂ)) =ᶠ[cobounded ℂ] fun s ↦ s ^ r * sisoTransferFun A b c s :=
      (eventually_eval_ne_zero_cobounded (sisoDenomPoly_monic A).ne_zero).mono fun s hs ↦ by
        dsimp only; rw [sisoTransferFun_eq_div A b c hs, hN0, Polynomial.eval_zero, zero_div,
          mul_zero]
    rcases hinf.2 with ⟨L, hL, hlim⟩
    exact hL (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev))
  classical
  let k₀ : ℕ := Nat.find hex
  have hrel : HasRelativeDegree A b c (k₀ + 1) :=
    ⟨Nat.succ_pos k₀, fun k hk ↦ by_contra fun hne ↦ Nat.find_min hex (by omega) hne,
      by simpa using Nat.find_spec hex⟩
  rwa [hinf.unique hrel.hasInfiniteZeroOfOrder]

/-- Squared transfer-function gain ratio $\|G_1(s) / G_2(s)\|^2$ for outputs $c_1, c_2$. -/
noncomputable def sisoGainRatioSq (A : Matrix V V ℂ) (b c₁ c₂ : V → ℂ) (s : ℂ) : ℝ :=
  ‖sisoTransferFun A b c₁ s / sisoTransferFun A b c₂ s‖ ^ 2

theorem sisoGainRatioSq_def (A : Matrix V V ℂ) (b c₁ c₂ : V → ℂ) (s : ℂ) :
    sisoGainRatioSq A b c₁ c₂ s = ‖sisoTransferFun A b c₁ s / sisoTransferFun A b c₂ s‖ ^ 2 := rfl

@[simp]
lemma sisoGainRatioSq_nonneg (A : Matrix V V ℂ) (b c₁ c₂ : V → ℂ) (s : ℂ) :
    0 ≤ sisoGainRatioSq A b c₁ c₂ s := sq_nonneg _

private lemma eventuallyEq_sisoTransferFun_div (A : Matrix V V ℂ) (b c₁ c₂ : V → ℂ) :
    (fun s : ℂ ↦ sisoTransferFun A b c₁ s / sisoTransferFun A b c₂ s) =ᶠ[cobounded ℂ]
      fun s ↦ (sisoNumerPoly A b c₁).eval s / (sisoNumerPoly A b c₂).eval s :=
  (eventually_eval_ne_zero_cobounded (sisoDenomPoly_monic A).ne_zero).mono fun s hs ↦ by
    dsimp only; rw [sisoTransferFun_eq_div A b c₁ hs, sisoTransferFun_eq_div A b c₂ hs,
      div_div_div_cancel_right₀ hs]

private lemma tendsto_ofReal_cobounded :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (cobounded ℝ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa only [Complex.norm_real] using tendsto_norm_cobounded_atTop (E := ℝ)

private lemma tendsto_imagAxis_atTop_cobounded :
    Tendsto (fun ω : ℝ ↦ Complex.I * (ω : ℂ)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_id.congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun ω hω ↦ by simp [abs_of_nonneg hω]

/-- When $r_2 < r_1$, $\|G_1(s) / G_2(s)\|^2 \to 0$ as $|s| \to \infty$. -/
theorem tendsto_sisoGainRatioSq_zero_of_lt {A : Matrix V V ℂ} {b c₁ c₂ : V → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasRelativeDegree A b c₁ r₁) (h₂ : HasRelativeDegree A b c₂ r₂) (hlt : r₂ < r₁) :
    Tendsto (sisoGainRatioSq A b c₁ c₂) (cobounded ℂ) (𝓝 0) := by
  have hle₁ := h₁.le_card
  have hdeg : (sisoNumerPoly A b c₁).degree < (sisoNumerPoly A b c₂).degree := by
    rw [h₁.degree_sisoNumerPoly, h₂.degree_sisoNumerPoly]
    exact_mod_cast (by omega : Fintype.card V - r₁ < Fintype.card V - r₂)
  have hrat := (Polynomial.isLittleO_cobounded_of_degree_lt hdeg).tendsto_div_nhds_zero.congr'
    (eventuallyEq_sisoTransferFun_div A b c₁ c₂).symm
  have hsq : Tendsto (sisoGainRatioSq A b c₁ c₂) (cobounded ℂ) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
    hrat.norm.pow 2
  simpa using hsq

/-- When $r_2 = r_1$, $\|G_1(s) / G_2(s)\|^2 \to \|m_{r_1-1}(c_1) / m_{r_2-1}(c_2)\|^2$. -/
theorem tendsto_sisoGainRatioSq_of_eq {A : Matrix V V ℂ} {b c₁ c₂ : V → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasRelativeDegree A b c₁ r₁) (h₂ : HasRelativeDegree A b c₂ r₂) (heq : r₂ = r₁) :
    Tendsto (sisoGainRatioSq A b c₁ c₂) (cobounded ℂ)
      (𝓝 (‖markovParam A b c₁ (r₁ - 1) / markovParam A b c₂ (r₂ - 1)‖ ^ 2)) := by
  have hdeg : (sisoNumerPoly A b c₁).degree = (sisoNumerPoly A b c₂).degree := by
    rw [h₁.degree_sisoNumerPoly, h₂.degree_sisoNumerPoly, heq]
  have hlim := (tendsto_eval_div_cobounded_of_degree_eq hdeg).congr'
    (eventuallyEq_sisoTransferFun_div A b c₁ c₂).symm
  rw [h₁.leadingCoeff_sisoNumerPoly, h₂.leadingCoeff_sisoNumerPoly] at hlim; exact hlim.norm.pow 2

/-- When $r_1 < r_2$, $\|G_1(s) / G_2(s)\|^2 \to +\infty$ as $|s| \to \infty$. -/
theorem tendsto_sisoGainRatioSq_atTop_of_lt {A : Matrix V V ℂ} {b c₁ c₂ : V → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasRelativeDegree A b c₁ r₁) (h₂ : HasRelativeDegree A b c₂ r₂) (hlt : r₁ < r₂) :
    Tendsto (sisoGainRatioSq A b c₁ c₂) (cobounded ℂ) atTop := by
  have hpos : ∀ᶠ s : ℂ in cobounded ℂ, 0 < sisoGainRatioSq A b c₂ c₁ s := by
    filter_upwards [eventually_eval_ne_zero_cobounded h₁.sisoNumerPoly_ne_zero,
      eventually_eval_ne_zero_cobounded h₂.sisoNumerPoly_ne_zero,
      eventuallyEq_sisoTransferFun_div A b c₂ c₁] with s h1 h2 heq
    rw [sisoGainRatioSq_def, heq]; exact sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero h2 h1))
  have hgt : Tendsto (sisoGainRatioSq A b c₂ c₁) (cobounded ℂ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_sisoGainRatioSq_zero_of_lt h₂ h₁ hlt) hpos
  exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero hgt).congr fun s ↦ by
    simp only [Pi.inv_apply, sisoGainRatioSq_def, norm_div, div_pow, inv_div]

/-- When $r_1 < r_2$, $\|G_1(i \omega) / G_2(i \omega)\|^2 \to +\infty$ as $\omega \to +\infty$. -/
theorem tendsto_sisoGainRatioSq_imagAxis_atTop_of_lt {A : Matrix V V ℂ} {b c₁ c₂ : V → ℂ}
    {r₁ r₂ : ℕ} (h₁ : HasRelativeDegree A b c₁ r₁) (h₂ : HasRelativeDegree A b c₂ r₂)
    (hlt : r₁ < r₂) :
    Tendsto (fun ω : ℝ ↦ sisoGainRatioSq A b c₁ c₂ (Complex.I * (ω : ℂ))) atTop atTop :=
  (tendsto_sisoGainRatioSq_atTop_of_lt h₁ h₂ hlt).comp tendsto_imagAxis_atTop_cobounded

/-- Six-way equivalence characterizing relative-degree dominance $r_2 \le r_1$ over $\mathbb{C}$. -/
theorem sisoGainRatioSq_tfae {A : Matrix V V ℂ} {b c₁ c₂ : V → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasRelativeDegree A b c₁ r₁) (h₂ : HasRelativeDegree A b c₂ r₂) : List.TFAE
      [ r₂ ≤ r₁,
        ∀ q < r₂, Tendsto (fun s : ℂ ↦ s ^ q * sisoTransferFun A b c₁ s) (cobounded ℂ) (𝓝 0),
        ∃ C : ℝ, ∀ᶠ s : ℂ in cobounded ℂ, sisoGainRatioSq A b c₁ c₂ s ≤ C,
        ∃ C : ℝ, ∀ᶠ x : ℝ in cobounded ℝ, sisoGainRatioSq A b c₁ c₂ (x : ℂ) ≤ C,
        ∃ C : ℝ, ∀ᶠ ω : ℝ in atTop, sisoGainRatioSq A b c₁ c₂ (Complex.I * (ω : ℂ)) ≤ C,
        ¬ Tendsto (fun ω : ℝ ↦ sisoGainRatioSq A b c₁ c₂ (Complex.I * (ω : ℂ))) atTop atTop ] := by
  tfae_have 1 → 2 := fun hle q hq ↦ h₁.tendsto_pow_mul_sisoTransferFun_zero (lt_of_lt_of_le hq hle)
  tfae_have 2 → 1 := fun hq ↦ by
    by_contra hlt; push Not at hlt
    exact h₁.2.2 (tendsto_nhds_unique h₁.tendsto_pow_mul_sisoTransferFun (hq r₁ hlt))
  tfae_have 1 → 3 := fun hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ⟨1, (tendsto_sisoGainRatioSq_zero_of_lt h₁ h₂ hlt).eventually
        (Iic_mem_nhds zero_lt_one)⟩
    · exact ⟨‖markovParam A b c₁ (r₁ - 1) / markovParam A b c₂ (r₂ - 1)‖ ^ 2 + 1,
        (tendsto_sisoGainRatioSq_of_eq h₁ h₂ heq).eventually (Iic_mem_nhds (lt_add_one _))⟩
  tfae_have 3 → 4 := fun ⟨C, hC⟩ ↦ ⟨C, tendsto_ofReal_cobounded.eventually hC⟩
  tfae_have 4 → 1 := fun ⟨C, hC⟩ ↦ by
    by_contra hlt; push Not at hlt
    have hdiv := (tendsto_sisoGainRatioSq_atTop_of_lt h₁ h₂ hlt).comp tendsto_ofReal_cobounded
    rcases (hC.and (hdiv.eventually (eventually_ge_atTop (C + 1)))).exists with ⟨_, h1, h2⟩
    dsimp only [Function.comp_apply] at h2; linarith
  tfae_have 3 → 5 := fun ⟨C, hC⟩ ↦ ⟨C, tendsto_imagAxis_atTop_cobounded.eventually hC⟩
  tfae_have 5 → 6 := fun ⟨C, hC⟩ hdiv ↦ by
    rcases (hC.and (hdiv.eventually (eventually_ge_atTop (C + 1)))).exists with ⟨_, h1, h2⟩
    linarith
  tfae_have 6 → 1 := fun hnot ↦ by
    by_contra hlt; push Not at hlt
    exact hnot (tendsto_sisoGainRatioSq_imagAxis_atTop_of_lt h₁ h₂ hlt)
  tfae_finish

end InfiniteZeros

/-! ### Section 5: Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive witness of relative degree $1$ (and not $2$) on `Fin 2`. -/
theorem exists_fin2_hasRelativeDegree_one (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (b c : Fin 2 → R),
      HasRelativeDegree A b c 1 ∧ ¬ HasRelativeDegree A b c 2 := by
  let b : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  have h1 : HasRelativeDegree (0 : Matrix (Fin 2) (Fin 2) R) b b 1 :=
    ⟨Nat.zero_lt_one, fun k hk ↦ (Nat.not_lt_zero k hk).elim, by
      simp [b, markovParam_zero, dotProduct]⟩
  exact ⟨0, b, b, h1, fun h2 ↦ by have := h1.unique h2; omega⟩

/-- Positive witness of relative degree $2$ on `Fin 2` with no finite invariant zeros. -/
theorem exists_fin2_hasRelativeDegree_two (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (b c : Fin 2 → R),
      HasRelativeDegree A b c 2 ∧ (∀ μ : R, ¬ IsFiniteInvariantZero A b c μ) ∧
      (∀ (μ : R) (x : Fin 2 → R) (g : R), ¬ IsZeroDynamicsTuple A b c μ x g) := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  let c : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  have hrel : HasRelativeDegree A b c 2 := ⟨by norm_num, fun k hk ↦ by
    obtain rfl : k = 0 := by omega
    simp [A, b, c, markovParam_zero, dotProduct], by
    simp [A, b, c, markovParam_one, dotProduct, mulVec]⟩
  have hno : ∀ (μ : R) (x : Fin 2 → R) (g : R), ¬ IsZeroDynamicsTuple A b c μ x g := by
    rintro μ x g ⟨hx, hAx, hcx⟩
    have hx0 : x 0 = 0 := by simpa [c, dotProduct, Fin.sum_univ_two] using hcx
    have hx1 : x 1 = 0 := by
      simpa [A, b, mulVec, dotProduct, Fin.sum_univ_two, hx0] using congrFun hAx 0
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  exact ⟨A, b, c, hrel, fun μ ⟨x, g, h⟩ ↦ hno μ x g h, hno⟩

/-- Negative witness on `Fin 2` with no relative degree and no infinite zero of any order. -/
theorem exists_fin2_not_hasRelativeDegree :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b c : Fin 2 → ℂ),
      (∀ r : ℕ, ¬ HasRelativeDegree A b c r) ∧ (∀ r : ℕ, ¬ HasInfiniteZeroOfOrder A b c r) := by
  let b : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let c : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  have hno : ∀ r : ℕ, ¬ HasRelativeDegree (0 : Matrix (Fin 2) (Fin 2) ℂ) b c r := fun r hr ↦
    hr.2.2 (by cases r - 1 <;> simp [b, c, markovParam_def, dotProduct])
  exact ⟨0, b, c, hno,
    fun r hr ↦ hno r ((hasInfiniteZeroOfOrder_iff_hasRelativeDegree 0 b c r).mp hr)⟩

/-- Positive witness on `Fin 2` over $\mathbb{R}$ of a zero-dynamics tuple at $\mu = 1$. -/
theorem exists_fin2_isZeroDynamicsTuple :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c c_τ x : Fin 2 → ℝ) (g : ℝ),
      IsZeroDynamicsTuple A b c 1 x g ∧ IsFiniteInvariantZero A b c 1 ∧ dotProduct c_τ x ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let c_τ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have htup : IsZeroDynamicsTuple A b b 1 x 1 := by
    refine ⟨fun hx0 ↦ by have := congrFun hx0 0; norm_num [x] at this, ?_, by
      simp [b, x, dotProduct, Fin.sum_univ_two]⟩
    funext i; fin_cases i <;> simp [A, b, x, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨A, b, b, c_τ, x, 1, htup, ⟨x, 1, htup⟩, by simp [c_τ, x, dotProduct, Fin.sum_univ_two]⟩

/-- Positive witness of an infinite zero of order $2$ on `Fin 2` over $\mathbb{C}$. -/
theorem exists_fin2_hasInfiniteZeroOfOrder_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b c : Fin 2 → ℂ), HasInfiniteZeroOfOrder A b c 2 := by
  rcases exists_fin2_hasRelativeDegree_two ℂ with ⟨A, b, c, hrel, _, _⟩
  exact ⟨A, b, c, hrel.hasInfiniteZeroOfOrder⟩

end Witnesses

end Matrix
