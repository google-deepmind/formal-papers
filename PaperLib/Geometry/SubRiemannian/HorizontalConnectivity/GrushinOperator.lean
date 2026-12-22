module

public import PaperLib.Geometry.SubRiemannian.NormalExtremal
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Generalized Grushin Vector Fields and Sum-of-Squares Differential Operators

This module develops two foundational components of sub-Riemannian bracket generation and
second-order sum-of-squares differential operators:

1. **Generalized $m$-step Grushin vector fields and $m$-fold iterated Lie brackets** (`Manifold`):
   the $m$-step Grushin frame `Manifold.grushinStepFrame` on `ℝ × ℝ` (`X₁(x, y) = (1, 0)`,
   `X₂^(m)(x, y) = (0, x^m)`), the inductive iterated Lie bracket `Manifold.iteratedLieBracket`,
   closed-form evaluation `Manifold.iteratedLieBracket_grushinStepFrame_le` and
   `Manifold.iteratedLieBracket_grushinStepFrame` (`ad_{X₁}^m(X₂^(m))(x, y) = (0, m!)`), rank
   degeneracy along `{x = 0}` versus rank `2` off `{x = 0}` for `1 ≤ m`, and global span
   generation at every point of `ℝ × ℝ`.
2. **Sum-of-squares differential operators and formal adjoint integration by parts** (`Manifold`):
   directional derivatives `Manifold.directionalDeriv`, sum-of-squares operators
   `Manifold.sumOfSquaresOp` with linearity and coordinate/Laplacian expansions, formal adjoints
   `Manifold.formalAdjoint`, integration by parts
   `Manifold.integral_directionalDeriv_mul_eq_formalAdjoint` for compactly supported $C^1$
   functions on `EuclideanSpace ℝ (Fin n)`, and the symmetric divergence-form identity
   `-(1 / 2) ∑ j, e_j^* (e_j f) = Δ_e f`.

## Main declarations

- `Manifold.grushinStepFrame`, `Manifold.grushinStepFrame_one_eq`, `Manifold.iteratedLieBracket`,
  `Manifold.iteratedLieBracket_grushinStepFrame_le`,
  `Manifold.iteratedLieBracket_grushinStepFrame`,
  `Manifold.finrank_frameDistribution_grushinStepFrame_zero_fst`,
  `Manifold.finrank_frameDistribution_grushinStepFrame_eq_two_iff`,
  `Manifold.span_grushinStepFrame_and_iteratedBracket`: generalized $m$-step Grushin frame,
  $m$-fold iterated commutator formula, singular-locus rank drop, and global bracket generation.
- `Manifold.directionalDeriv`, `Manifold.sumOfSquaresOp`,
  `Manifold.sumOfSquaresOp_euclideanSingle`,
  `Manifold.sumOfSquaresOp_euclideanSingle_eq_laplacian`,
  `Manifold.formalAdjoint`, `Manifold.integral_directionalDeriv_mul_eq_formalAdjoint`,
  `Manifold.neg_half_sum_formalAdjoint_eq_sumOfSquaresOp`,
  `Manifold.integral_sumOfSquaresOp_mul_eq`: sum-of-squares operator, formal adjoint, $L^2$
  integration by parts on `EuclideanSpace ℝ (Fin n)`, and symmetric divergence-form identity.

## References

* Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao, *The Analysis from Nonlinear
  Distance Metric to Kernel-based Drug Prescription Prediction System*, arXiv:2102.02446 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Generalized $m$-step Grushin vector fields and iterated Lie brackets -/

namespace Manifold

section GrushinStep

/-- **Generalized $m$-step Grushin frame** on `ℝ × ℝ`:
`grushinStepFrame m 0 (x, y) = (1, 0)` and `grushinStepFrame m 1 (x, y) = (0, x ^ m)`. -/
def grushinStepFrame (m : ℕ) : Fin 2 → (ℝ × ℝ) → (ℝ × ℝ)
  | 0 => fun _ ↦ (1, 0)
  | 1 => fun p ↦ (0, p.1 ^ m)

/-- Definitional branching formula for `Manifold.grushinStepFrame`. -/
theorem grushinStepFrame_def (m : ℕ) (i : Fin 2) (p : ℝ × ℝ) :
    grushinStepFrame m i p = if i = 0 then (1, 0) else (0, p.1 ^ m) := by
  fin_cases i <;> rfl

/-- First $m$-step Grushin frame vector field `grushinStepFrame m 0 (x, y) = (1, 0)`. -/
@[simp, grind =]
theorem grushinStepFrame_zero (m : ℕ) (p : ℝ × ℝ) : grushinStepFrame m 0 p = (1, 0) := rfl

/-- Second $m$-step Grushin frame vector field `grushinStepFrame m 1 (x, y) = (0, x ^ m)`. -/
@[simp, grind =]
theorem grushinStepFrame_one (m : ℕ) (p : ℝ × ℝ) : grushinStepFrame m 1 p = (0, p.1 ^ m) := rfl

/-- For `m = 1`, `Manifold.grushinStepFrame 1` coincides with `TauCeti.grushinFrame`. -/
theorem grushinStepFrame_one_eq : grushinStepFrame 1 = TauCeti.grushinFrame := by
  ext i p <;> fin_cases i <;> simp

/-- Fréchet derivative of the constant field `grushinStepFrame m 0` vanishes identically. -/
@[simp]
theorem fderiv_grushinStepFrame_zero (m : ℕ) (p : ℝ × ℝ) :
    fderiv ℝ (grushinStepFrame m 0) p = 0 :=
  fderiv_const_apply (1, 0)

/-- **Inductive iterated Lie bracket** `ad_{X₁}^k(X₂)` on a real normed space:
`iteratedLieBracket X₁ X₂ 0 = X₂` and
`iteratedLieBracket X₁ X₂ (k + 1) = [X₁, iteratedLieBracket X₁ X₂ k]`. -/
def iteratedLieBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X₁ X₂ : E → E) : ℕ → E → E
  | 0 => X₂
  | k + 1 => VectorField.lieBracket ℝ X₁ (iteratedLieBracket X₁ X₂ k)

/-- Base case `k = 0` of `Manifold.iteratedLieBracket`. -/
@[simp, grind =]
theorem iteratedLieBracket_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X₁ X₂ : E → E) : iteratedLieBracket X₁ X₂ 0 = X₂ := rfl

/-- Inductive step `k + 1` of `Manifold.iteratedLieBracket`. -/
@[simp, grind =]
theorem iteratedLieBracket_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X₁ X₂ : E → E) (k : ℕ) :
    iteratedLieBracket X₁ X₂ (k + 1) =
      VectorField.lieBracket ℝ X₁ (iteratedLieBracket X₁ X₂ k) := rfl

/-- Definitional recursor characterization of `Manifold.iteratedLieBracket`. -/
theorem iteratedLieBracket_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X₁ X₂ : E → E) (k : ℕ) :
    iteratedLieBracket X₁ X₂ k =
      Nat.rec X₂ (fun _ acc ↦ VectorField.lieBracket ℝ X₁ acc) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedLieBracket_succ, ih]

private lemma lieBracket_const_fst_snd_pow (c : ℝ) (r : ℕ) (p : ℝ × ℝ) :
    VectorField.lieBracket ℝ (fun _ : ℝ × ℝ ↦ (1, 0))
      (fun q : ℝ × ℝ ↦ ((0 : ℝ), c * q.1 ^ r)) p =
      (0, c * (r : ℝ) * p.1 ^ (r - 1)) := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hpair : HasFDerivAt (fun q : ℝ × ℝ ↦ ((0 : ℝ), c * q.1 ^ r))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        ((c * ((r : ℝ) * p.1 ^ (r - 1))) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    refine (hasFDerivAt_const (0 : ℝ) p).prodMk ?_
    simpa [smul_smul, nsmul_eq_mul, mul_assoc] using (hfst.pow r).const_mul c
  rw [VectorField.lieBracket, hpair.fderiv, fderiv_const_apply, zero_apply, sub_zero]
  simp [smul_eq_mul, mul_assoc]

/-- **Closed-form intermediate iterated Lie bracket** for the $m$-step Grushin frame:
for every `k ≤ m` and `p : ℝ × ℝ`,
`iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) k p =
  (0, (Nat.descFactorial m k : ℝ) * p.1 ^ (m - k))`. -/
theorem iteratedLieBracket_grushinStepFrame_le {m k : ℕ} (hk : k ≤ m) (p : ℝ × ℝ) :
    iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) k p =
      (0, (Nat.descFactorial m k : ℝ) * p.1 ^ (m - k)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hfun : iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) k =
        fun q : ℝ × ℝ ↦ ((0 : ℝ), (Nat.descFactorial m k : ℝ) * q.1 ^ (m - k)) :=
      funext fun q ↦ ih hk' q
    rw [iteratedLieBracket_succ, hfun]
    change VectorField.lieBracket ℝ (fun _ : ℝ × ℝ ↦ (1, 0))
      (fun q : ℝ × ℝ ↦ ((0 : ℝ), (Nat.descFactorial m k : ℝ) * q.1 ^ (m - k))) p = _
    rw [lieBracket_const_fst_snd_pow, Nat.sub_sub m k 1]
    have hdesc : (Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) =
        (Nat.descFactorial m (k + 1) : ℝ) := by
      exact_mod_cast (mul_comm (Nat.descFactorial m k) (m - k)).trans
        (Nat.descFactorial_succ m k).symm
    rw [hdesc]

/-- **Headline $m$-fold iterated commutator identity** for the generalized $m$-step Grushin
frame: for every `m : ℕ` and every point `p : ℝ × ℝ`,
`iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m p = (0, (m ! : ℝ))`. -/
theorem iteratedLieBracket_grushinStepFrame (m : ℕ) (p : ℝ × ℝ) :
    iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m p = (0, (m ! : ℝ)) := by
  rw [iteratedLieBracket_grushinStepFrame_le le_rfl p, Nat.descFactorial_self, Nat.sub_self,
    pow_zero, mul_one]

/-- Along the singular line `{p.1 = 0}`, for `1 ≤ m`, the $m$-step Grushin horizontal distribution
drops rank to `1`. -/
theorem finrank_frameDistribution_grushinStepFrame_zero_fst {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    Module.finrank ℝ (TauCeti.frameDistribution (grushinStepFrame m) (0, y)) = 1 := by
  have hspan : TauCeti.frameDistribution (grushinStepFrame m) (0, y) =
      Submodule.span ℝ {(1, 0)} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (TauCeti.apply_mem_frameDistribution (grushinStepFrame m) (0, y) 0))
    rw [TauCeti.frameDistribution_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span rfl
    · change grushinStepFrame m 1 (0, y) ∈ Submodule.span ℝ {(1, 0)}
      rw [grushinStepFrame_one, zero_pow (by omega : m ≠ 0)]
      exact Submodule.zero_mem _
  rw [hspan, finrank_span_singleton (by simp : ((1, 0) : ℝ × ℝ) ≠ 0)]

/-- **Rank-varying characterization of the $m$-step Grushin distribution** (`1 ≤ m`):
`finrank = 2` if and only if `p.1 ≠ 0`. -/
theorem finrank_frameDistribution_grushinStepFrame_eq_two_iff {m : ℕ} (hm : 1 ≤ m)
    (p : ℝ × ℝ) :
    Module.finrank ℝ (TauCeti.frameDistribution (grushinStepFrame m) p) = 2 ↔ p.1 ≠ 0 := by
  constructor
  · intro h hp0
    rcases p with ⟨x, y⟩
    dsimp at hp0
    subst hp0
    rw [finrank_frameDistribution_grushinStepFrame_zero_fst hm] at h
    omega
  · intro hp0
    have hpow : p.1 ^ m ≠ 0 := pow_ne_zero m hp0
    have hli : LinearIndependent ℝ (grushinStepFrame m · p) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      · simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
      · have h2 : c 1 * p.1 ^ m = 0 := by simpa [Fin.sum_univ_two] using congrArg Prod.snd hc
        exact (mul_eq_zero.mp h2).resolve_right hpow
    rw [TauCeti.frameDistribution_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- At `m = 0`, the $0$-step Grushin distribution is everywhere elliptic of rank `2`. -/
theorem finrank_frameDistribution_grushinStepFrame_zero (p : ℝ × ℝ) :
    Module.finrank ℝ (TauCeti.frameDistribution (grushinStepFrame 0) p) = 2 := by
  have hli : LinearIndependent ℝ (grushinStepFrame 0 · p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
    · simpa [Fin.sum_univ_two] using congrArg Prod.snd hc
  rw [TauCeti.frameDistribution_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Global bracket generation of the $m$-step Grushin distribution**: at every point `p : ℝ × ℝ`
and for every `m : ℕ`, the horizontal frame vectors together with the $m$-fold iterated Lie
bracket span `ℝ × ℝ`. -/
theorem span_grushinStepFrame_and_iteratedBracket (m : ℕ) (p : ℝ × ℝ) :
    Submodule.span ℝ
      {grushinStepFrame m 0 p, grushinStepFrame m 1 p,
        iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m p} = ⊤ := by
  let S : Set (ℝ × ℝ) :=
    {grushinStepFrame m 0 p, grushinStepFrame m 1 p,
      iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m p}
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have h0 : grushinStepFrame m 0 p ∈ Submodule.span ℝ S :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hm : iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m p ∈
      Submodule.span ℝ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hlin : (a, b) =
      a • grushinStepFrame m 0 p +
        (b / (m ! : ℝ)) •
          iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m p := by
    rw [iteratedLieBracket_grushinStepFrame]
    ext <;> simp [div_mul_cancel₀ _ hfac]
  rw [hlin]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ hm)

end GrushinStep

/-! ### 2. Sum-of-squares differential operators and formal adjoint integration by parts -/

section SumOfSquares

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Directional derivative** `(X f)(x) = Df(x)(X x)` of `f : E → ℝ` along a vector field
`X : E → E`. -/
def directionalDeriv (X : E → E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (X x)

/-- Definitional expansion of `Manifold.directionalDeriv`. -/
theorem directionalDeriv_def (X : E → E) (f : E → ℝ) (x : E) :
    directionalDeriv X f x = fderiv ℝ f x (X x) := rfl

/-- Functional equality for `Manifold.directionalDeriv`. -/
theorem directionalDeriv_eq (X : E → E) (f : E → ℝ) :
    directionalDeriv X f = fun x ↦ fderiv ℝ f x (X x) := rfl

/-- Evaluation formula for `Manifold.directionalDeriv`. -/
@[simp, grind =]
theorem directionalDeriv_apply (X : E → E) (f : E → ℝ) (x : E) :
    directionalDeriv X f x = fderiv ℝ f x (X x) := rfl

/-- The directional derivative of a constant function vanishes identically. -/
theorem directionalDeriv_const (X : E → E) (c : ℝ) (x : E) :
    directionalDeriv X (fun _ ↦ c) x = 0 := by
  simp [directionalDeriv_apply]

/-- Negation rule for `Manifold.directionalDeriv`. -/
theorem directionalDeriv_neg (X : E → E) (f : E → ℝ) (x : E) :
    directionalDeriv X (-f) x = -directionalDeriv X f x := by
  rw [directionalDeriv_apply, fderiv_neg]
  rfl

/-- Additivity of `Manifold.directionalDeriv` for functions differentiable at `x`. -/
theorem directionalDeriv_add (X : E → E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directionalDeriv X (f + g) x = directionalDeriv X f x + directionalDeriv X g x := by
  simp [directionalDeriv_apply, fderiv_add hf hg]

/-- Subtraction rule for `Manifold.directionalDeriv` for functions differentiable at `x`. -/
theorem directionalDeriv_sub (X : E → E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directionalDeriv X (f - g) x = directionalDeriv X f x - directionalDeriv X g x := by
  simp [directionalDeriv_apply, fderiv_sub hf hg]

/-- Scalar-multiplication linearity of `Manifold.directionalDeriv`. -/
theorem directionalDeriv_const_smul (X : E → E) (c : ℝ) (f : E → ℝ) (x : E) :
    directionalDeriv X (c • f) x = c * directionalDeriv X f x := by
  have hfd : fderiv ℝ (c • f) x = c • fderiv ℝ f x := by
    simpa using congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x
  simp [directionalDeriv_apply, hfd, smul_eq_mul]

/-- Pointwise scalar-multiple linearity of `Manifold.directionalDeriv`. -/
theorem directionalDeriv_const_mul (X : E → E) (c : ℝ) (f : E → ℝ) (x : E) :
    directionalDeriv X (fun y ↦ c * f y) x = c * directionalDeriv X f x := by
  have hfun : (fun y ↦ c * f y) = c • f := rfl
  rw [hfun, directionalDeriv_const_smul]

/-- Leibniz product rule for `Manifold.directionalDeriv`. -/
theorem directionalDeriv_mul (X : E → E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directionalDeriv X (f * g) x =
      f x * directionalDeriv X g x + directionalDeriv X f x * g x := by
  simp [directionalDeriv_apply, fderiv_mul hf hg, smul_eq_mul]
  ring

/-- **Sum-of-squares differential operator**
`Δ_X f(x) = (1 / 2) * ∑ j, (X_j (X_j f))(x)` associated with a finite family of vector fields
`X : Fin m → E → E`. -/
def sumOfSquaresOp {m : ℕ} (X : Fin m → E → E) (f : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin m, directionalDeriv (X j) (directionalDeriv (X j) f) x

/-- Definitional expansion of `Manifold.sumOfSquaresOp`. -/
theorem sumOfSquaresOp_def {m : ℕ} (X : Fin m → E → E) (f : E → ℝ) (x : E) :
    sumOfSquaresOp X f x =
      (1 / 2 : ℝ) * ∑ j : Fin m, directionalDeriv (X j) (directionalDeriv (X j) f) x := rfl

/-- Evaluation formula for `Manifold.sumOfSquaresOp`. -/
@[simp, grind =]
theorem sumOfSquaresOp_apply {m : ℕ} (X : Fin m → E → E) (f : E → ℝ) (x : E) :
    sumOfSquaresOp X f x =
      (1 / 2 : ℝ) * ∑ j : Fin m, directionalDeriv (X j) (directionalDeriv (X j) f) x := rfl

/-- The sum-of-squares operator applied to a constant function vanishes identically. -/
theorem sumOfSquaresOp_const {m : ℕ} (X : Fin m → E → E) (c : ℝ) (x : E) :
    sumOfSquaresOp X (fun _ ↦ c) x = 0 := by
  have h0 : ∀ j, directionalDeriv (X j) (fun _ ↦ c) = fun _ ↦ 0 := fun j ↦
    funext fun y ↦ directionalDeriv_const (X j) c y
  simp [sumOfSquaresOp_apply, h0]

/-- Negation rule for `Manifold.sumOfSquaresOp`. -/
theorem sumOfSquaresOp_neg {m : ℕ} (X : Fin m → E → E) (f : E → ℝ) (x : E) :
    sumOfSquaresOp X (-f) x = -sumOfSquaresOp X f x := by
  have hfun : ∀ j, directionalDeriv (X j) (-f) = -directionalDeriv (X j) f := fun j ↦
    funext fun y ↦ directionalDeriv_neg (X j) f y
  simp_rw [sumOfSquaresOp_apply, hfun, directionalDeriv_neg, Finset.sum_neg_distrib]
  ring

/-- Scalar-multiplication linearity of `Manifold.sumOfSquaresOp`. -/
theorem sumOfSquaresOp_const_smul {m : ℕ} (X : Fin m → E → E) (c : ℝ) (f : E → ℝ) (x : E) :
    sumOfSquaresOp X (c • f) x = c * sumOfSquaresOp X f x := by
  have hfun : ∀ j, directionalDeriv (X j) (c • f) = c • directionalDeriv (X j) f := fun j ↦
    funext fun y ↦ directionalDeriv_const_smul (X j) c f y
  simp_rw [sumOfSquaresOp_apply, hfun, directionalDeriv_const_smul, ← Finset.mul_sum]
  ring

/-- Pointwise scalar-multiple linearity of `Manifold.sumOfSquaresOp`. -/
theorem sumOfSquaresOp_const_mul {m : ℕ} (X : Fin m → E → E) (c : ℝ) (f : E → ℝ) (x : E) :
    sumOfSquaresOp X (fun y ↦ c * f y) x = c * sumOfSquaresOp X f x := by
  have hfun : (fun y ↦ c * f y) = c • f := rfl
  rw [hfun, sumOfSquaresOp_const_smul]

private lemma differentiableAt_directionalDeriv {X : E → E} {f : E → ℝ} {x : E}
    (hX : DifferentiableAt ℝ X x) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (directionalDeriv X f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply hX

/-- Additivity of `Manifold.sumOfSquaresOp` on `C²` functions along differentiable vector
fields. -/
theorem sumOfSquaresOp_add {m : ℕ} (X : Fin m → E → E) {f g : E → ℝ} {x : E}
    (hX : ∀ j, DifferentiableAt ℝ (X j) x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    sumOfSquaresOp X (f + g) x = sumOfSquaresOp X f x + sumOfSquaresOp X g x := by
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hterm : ∀ j,
      directionalDeriv (X j) (directionalDeriv (X j) (f + g)) x =
        directionalDeriv (X j) (directionalDeriv (X j) f) x +
          directionalDeriv (X j) (directionalDeriv (X j) g) x := fun j ↦ by
    have hev : directionalDeriv (X j) (f + g) =ᶠ[𝓝 x]
        directionalDeriv (X j) f + directionalDeriv (X j) g := by
      filter_upwards [hfd, hgd] with y hfy hgy
      exact directionalDeriv_add (X j) hfy hgy
    rw [directionalDeriv_apply, hev.fderiv_eq,
      fderiv_add (differentiableAt_directionalDeriv (hX j) hf)
        (differentiableAt_directionalDeriv (hX j) hg),
      add_apply]
    rfl
  simp only [sumOfSquaresOp_apply, hterm, Finset.sum_add_distrib, mul_add]

/-- Subtraction rule for `Manifold.sumOfSquaresOp` on `C²` functions along differentiable vector
fields. -/
theorem sumOfSquaresOp_sub {m : ℕ} (X : Fin m → E → E) {f g : E → ℝ} {x : E}
    (hX : ∀ j, DifferentiableAt ℝ (X j) x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    sumOfSquaresOp X (f - g) x = sumOfSquaresOp X f x - sumOfSquaresOp X g x := by
  have hsub : f - g = f + -g := rfl
  have hneg : ContDiffAt ℝ 2 (-g) x := hg.neg
  rw [hsub, sumOfSquaresOp_add X hX hf hneg, sumOfSquaresOp_neg]
  ring

/-- Expansion of `Manifold.sumOfSquaresOp` for constant vector fields in terms of the second
Fréchet derivative `fderiv ℝ (fderiv ℝ f) x`. -/
theorem sumOfSquaresOp_const_frame {m : ℕ} (v : Fin m → E) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    sumOfSquaresOp (fun j _ ↦ v j) f x =
      (1 / 2 : ℝ) * ∑ j : Fin m, fderiv ℝ (fderiv ℝ f) x (v j) (v j) := by
  simp only [sumOfSquaresOp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [directionalDeriv_apply, directionalDeriv_eq,
    fderiv_clm_apply hf (differentiableAt_const (v j))]
  simp

/-- Coordinate expansion of `Manifold.sumOfSquaresOp` for the standard orthonormal frame on
`EuclideanSpace ℝ (Fin n)`. -/
theorem sumOfSquaresOp_euclideanSingle {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) f x =
      (1 / 2 : ℝ) * ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) :=
  sumOfSquaresOp_const_frame (fun j ↦ EuclideanSpace.single j (1 : ℝ)) hf

/-- Identification of the standard Euclidean sum-of-squares operator with `(1 / 2) * Δ f`. -/
theorem sumOfSquaresOp_euclideanSingle_eq_laplacian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) f x =
      (1 / 2 : ℝ) * Laplacian.laplacian f x := by
  rw [sumOfSquaresOp_euclideanSingle hf,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp

/-- **Formal adjoint** `X^* ψ(x) = -(X ψ)(x) - div(X)(x) * ψ(x)` of a vector field `X` with
divergence function `divX`. -/
def formalAdjoint (divX : E → ℝ) (X : E → E) (ψ : E → ℝ) (x : E) : ℝ :=
  -directionalDeriv X ψ x - divX x * ψ x

/-- Definitional expansion of `Manifold.formalAdjoint`. -/
theorem formalAdjoint_def (divX : E → ℝ) (X : E → E) (ψ : E → ℝ) (x : E) :
    formalAdjoint divX X ψ x = -directionalDeriv X ψ x - divX x * ψ x := rfl

/-- Evaluation formula for `Manifold.formalAdjoint`. -/
@[simp, grind =]
theorem formalAdjoint_apply (divX : E → ℝ) (X : E → E) (ψ : E → ℝ) (x : E) :
    formalAdjoint divX X ψ x = -directionalDeriv X ψ x - divX x * ψ x := rfl

/-- When `divX = 0`, the formal adjoint reduces to `-directionalDeriv X ψ x`. -/
theorem formalAdjoint_zero_div (X : E → E) (ψ : E → ℝ) (x : E) :
    formalAdjoint 0 X ψ x = -directionalDeriv X ψ x := by
  simp [formalAdjoint_apply]

/-- When `divX = fun _ ↦ 0`, the formal adjoint reduces to `-directionalDeriv X ψ x`. -/
theorem formalAdjoint_const_zero (X : E → E) (ψ : E → ℝ) (x : E) :
    formalAdjoint (fun _ ↦ 0) X ψ x = -directionalDeriv X ψ x := by
  simp [formalAdjoint_apply]

/-- **Integration by parts on `EuclideanSpace ℝ (Fin n)`**: for any constant vector field
`X = fun _ ↦ v` and compactly supported $C^1$ functions `f g : EuclideanSpace ℝ (Fin n) → ℝ`,
`∫ x, directionalDeriv (fun _ ↦ v) f x * g x = -∫ x, f x * directionalDeriv (fun _ ↦ v) g x`. -/
theorem integral_directionalDeriv_mul_eq_neg {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    ∫ x, directionalDeriv (fun _ ↦ v) f x * g x =
      -∫ x, f x * directionalDeriv (fun _ ↦ v) g x := by
  have h1 : Integrable (fun x ↦ fderiv ℝ f x v * g x) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous)
      |>.integrable_of_hasCompactSupport hg_supp.mul_left
  have h2 : Integrable (fun x ↦ f x * fderiv ℝ g x v) :=
    (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hf_supp.mul_right
  have h3 : Integrable (fun x ↦ f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf_supp.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    h1 h2 h3 (fun x _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
    (fun x _ ↦ (hg.differentiable one_ne_zero).differentiableAt)
  simp only [directionalDeriv_apply]
  linarith

/-- **Formal adjoint integration by parts on `EuclideanSpace ℝ (Fin n)`**: for any constant
vector field `X = fun _ ↦ v` (in particular, any coordinate vector field
`EuclideanSpace.single j 1`) and compactly supported $C^1$ functions
`f g : EuclideanSpace ℝ (Fin n) → ℝ`,
`∫ x, directionalDeriv (fun _ ↦ v) f x * g x = ∫ x, f x * formalAdjoint 0 (fun _ ↦ v) g x`. -/
theorem integral_directionalDeriv_mul_eq_formalAdjoint {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    ∫ x, directionalDeriv (fun _ ↦ v) f x * g x =
      ∫ x, f x * formalAdjoint 0 (fun _ ↦ v) g x := by
  rw [integral_directionalDeriv_mul_eq_neg v hf hg hf_supp hg_supp]
  simp only [formalAdjoint_zero_div, mul_neg, integral_neg]

/-- Coordinate-field integration by parts on `EuclideanSpace ℝ (Fin n)` along the `j`-th
standard basis vector. -/
theorem integral_directionalDeriv_single_mul_eq_formalAdjoint {n : ℕ}
    (j : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    ∫ x, directionalDeriv (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) f x * g x =
      ∫ x, f x * formalAdjoint 0 (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) g x :=
  integral_directionalDeriv_mul_eq_formalAdjoint (EuclideanSpace.single j 1)
    hf hg hf_supp hg_supp

/-- **Symmetric Laplace–Beltrami identity** for divergence-free vector fields:
`-(1 / 2) * ∑ j, formalAdjoint 0 (e j) (directionalDeriv (e j) f) x = sumOfSquaresOp e f x`. -/
theorem neg_half_sum_formalAdjoint_eq_sumOfSquaresOp {n : ℕ}
    (e : Fin n → E → E) (f : E → ℝ) (x : E) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, formalAdjoint 0 (e j) (directionalDeriv (e j) f) x =
      sumOfSquaresOp e f x := by
  simp only [formalAdjoint_zero_div, Finset.sum_neg_distrib, sumOfSquaresOp_apply]
  ring

/-- General divergence-form identity: whenever `formalAdjoint (divX j) (X j) = -X_j`,
`-(1 / 2) * ∑ j, formalAdjoint (divX j) (X j) (directionalDeriv (X j) f) x =
  sumOfSquaresOp X f x`. -/
theorem neg_half_sum_formalAdjoint_eq_sumOfSquaresOp_of_eq_neg {n : ℕ}
    (divX : Fin n → E → ℝ) (X : Fin n → E → E)
    (hdiv : ∀ j ψ x, formalAdjoint (divX j) (X j) ψ x = -directionalDeriv (X j) ψ x)
    (f : E → ℝ) (x : E) :
    -(1 / 2 : ℝ) * ∑ j : Fin n,
      formalAdjoint (divX j) (X j) (directionalDeriv (X j) f) x =
      sumOfSquaresOp X f x := by
  simp only [hdiv, Finset.sum_neg_distrib, sumOfSquaresOp_apply]
  ring

private lemma contDiff_directionalDeriv_single {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1
      (directionalDeriv (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- **Symmetric integration by parts for the Euclidean sum-of-squares operator**:
for compactly supported $C^2$ functions `f g : EuclideanSpace ℝ (Fin n) → ℝ`,
`∫ x, sumOfSquaresOp e f x * g x = ∫ x, f x * sumOfSquaresOp e g x`. -/
theorem integral_sumOfSquaresOp_mul_eq {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    ∫ x, sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) f x * g x =
      ∫ x, f x * sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) g x := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun j _ ↦ EuclideanSpace.single j (1 : ℝ)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hterm : ∀ j : Fin n,
      ∫ x, directionalDeriv (e j) (directionalDeriv (e j) f) x * g x =
        ∫ x, f x * directionalDeriv (e j) (directionalDeriv (e j) g) x := fun j ↦ by
    have h1 := integral_directionalDeriv_single_mul_eq_formalAdjoint j
      (contDiff_directionalDeriv_single j hf) hg1
      (hf_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j (1 : ℝ))) hg_supp
    have h2 := integral_directionalDeriv_single_mul_eq_formalAdjoint j
      hf1 (contDiff_directionalDeriv_single j hg)
      hf_supp (hg_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j (1 : ℝ)))
    simp only [formalAdjoint_zero_div, mul_neg, integral_neg] at h1 h2
    linarith
  have hintL : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ directionalDeriv (e j) (directionalDeriv (e j) f) x * g x) :=
    fun j _ ↦
      ((((contDiff_directionalDeriv_single j hf).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hg1.continuous).integrable_of_hasCompactSupport hg_supp.mul_left
  have hintR : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ f x * directionalDeriv (e j) (directionalDeriv (e j) g) x) :=
    fun j _ ↦
      (hf1.continuous.mul
        (((contDiff_directionalDeriv_single j hg).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport hf_supp.mul_right
  have hL : (fun x ↦ sumOfSquaresOp e f x * g x) =
      fun x ↦ (1 / 2 : ℝ) * ∑ j : Fin n,
        directionalDeriv (e j) (directionalDeriv (e j) f) x * g x := by
    ext x; simp [sumOfSquaresOp_apply, Finset.sum_mul, mul_assoc]
  have hR : (fun x ↦ f x * sumOfSquaresOp e g x) =
      fun x ↦ (1 / 2 : ℝ) * ∑ j : Fin n,
        f x * directionalDeriv (e j) (directionalDeriv (e j) g) x := by
    ext x; simp [sumOfSquaresOp_apply, Finset.mul_sum, mul_left_comm]
  change ∫ x, sumOfSquaresOp e f x * g x = ∫ x, f x * sumOfSquaresOp e g x
  rw [hL, hR, integral_const_mul, integral_const_mul, integral_finsetSum _ hintL,
    integral_finsetSum _ hintR]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

end SumOfSquares

end Manifold

end
