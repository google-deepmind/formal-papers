/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Complex.ContinuousLog.Basic

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Distinguished Logarithms, Continuous Arguments, and Asymptotic Mean Motion

Let `X` be a topological space with a basepoint `0 : X`. A continuous complex-valued function
`ψ : X → ℂ` is a **distinguished logarithm** of `f : X → ℂ` (`PaperLib.Complex.IsDistinguishedLog f
ψ`) when `ψ 0 = 0` and `Complex.exp (ψ x) = f x` for every `x : X`. On any preconnected space `X`, a
distinguished logarithm of `f` is unique whenever it exists
(`PaperLib.Complex.IsDistinguishedLog.eq`), because any two continuous logarithms differ by a
locally constant integer multiple of `2πi` that vanishes at `0`.

When `E` is a topological real vector space (`[TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
[ContinuousSMul ℝ E]`), every continuous zero-free function `f : E → ℂ` admits a canonical global
continuous logarithm `PaperLib.Complex.continuousLog f : E → ℂ` normalized at the origin by
`continuousLog f 0 = Complex.log (f 0)`, together with its imaginary part, the continuous argument
`PaperLib.Complex.continuousArg f : E → ℝ`. In particular, when `f 0 = 1` (summarized by the
admissibility predicate `PaperLib.Complex.HasDistinguishedLog f`), `continuousLog f` is the unique
distinguished logarithm of `f` on `E`, satisfies full multiplicative-to-additive algebraic laws,
Hermitian symmetry, continuous polar factorization, principal-branch agreement and quantitative
Mercator bounds on subdisks of the open unit ball around `1`, stability under uniform convergence
along radial segments `[0, 1] • x`, and asymptotic mean motion limits on `ℝ` as `T → +∞`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Complex.IsDistinguishedLog`: predicate asserting that `ψ : X → ℂ` is continuous,
  satisfies `ψ 0 = 0`, and satisfies `∀ x, Complex.exp (ψ x) = f x`.
* `PaperLib.Complex.HasDistinguishedLog`: domain admissibility predicate asserting that
  `f : X → ℂ` is continuous, nowhere vanishing, and normalized by `f 0 = 1`.
* `PaperLib.Complex.continuousLog`: canonical continuous logarithm on a real module `E`, normalized
  by `continuousLog f 0 = Complex.log (f 0)`.
* `PaperLib.Complex.continuousArg`: canonical continuous argument `(continuousLog f x).im` on a
  real module `E`.

## Main results

* `PaperLib.Complex.IsDistinguishedLog.eq`, `PaperLib.Complex.exists_ne_isDistinguishedLog_int`:
  uniqueness of distinguished logarithms on preconnected spaces and non-uniqueness on a disconnected
  base.
* `PaperLib.Complex.IsDistinguishedLog.mul`, `PaperLib.Complex.IsDistinguishedLog.inv`,
  `PaperLib.Complex.IsDistinguishedLog.div`, `PaperLib.Complex.IsDistinguishedLog.pow`,
  `PaperLib.Complex.IsDistinguishedLog.zpow`, `PaperLib.Complex.IsDistinguishedLog.finset_prod`,
  `PaperLib.Complex.IsDistinguishedLog.comp`, `PaperLib.Complex.IsDistinguishedLog.conj_comp_neg`,
  `PaperLib.Complex.IsDistinguishedLog.map_neg_eq_conj`: algebraic, functorial, and Hermitian
  symmetry closure of distinguished logarithms.
* `PaperLib.Complex.continuous_continuousLog`, `PaperLib.Complex.exp_continuousLog`,
  `PaperLib.Complex.isDistinguishedLog_continuousLog`,
  `PaperLib.Complex.existsUnique_isDistinguishedLog`,
  `PaperLib.Complex.existsUnique_continuous_exp_eq`,
  `PaperLib.Complex.isDistinguishedLog_iff_eq_continuousLog`: global continuity, exponential
  recovery, and unique existence of distinguished logarithms on topological `ℝ`-modules.
* `PaperLib.Complex.continuousLog_mul`, `PaperLib.Complex.continuousLog_inv`,
  `PaperLib.Complex.continuousLog_div`, `PaperLib.Complex.continuousLog_pow`,
  `PaperLib.Complex.continuousLog_zpow`, `PaperLib.Complex.continuousLog_finset_prod`,
  `PaperLib.Complex.continuousLog_exp`, `PaperLib.Complex.continuousLog_comp`,
  `PaperLib.Complex.continuousLog_neg_eq_conj`: algebraic, naturality, and Hermitian identities for
  `continuousLog`.
* `PaperLib.Complex.continuous_continuousArg`, `PaperLib.Complex.re_continuousLog`,
  `PaperLib.Complex.continuousLog_eq_add_mul_I`,
  `PaperLib.Complex.norm_mul_exp_continuousArg_mul_I`,
  `PaperLib.Complex.continuousArg_eq_of_continuous`, `PaperLib.Complex.eq_continuousArg_iff`:
  continuous polar factorization and uniqueness of the continuous argument.
* `PaperLib.Complex.continuousLog_eq_log`, `PaperLib.Complex.norm_continuousLog_sub_le`,
  `PaperLib.Complex.norm_continuousLog_le`: principal-branch agreement on the slit plane and
  quantitative Mercator remainder and norm bounds on closed subdisks of the open unit ball around
  `1`.
* `PaperLib.Complex.tendsto_continuousLog_of_tendstoUniformlyOn_segment`: pointwise convergence of
  `continuousLog` at `x` from uniform convergence along the radial segment `t ∈ [0, 1] ↦ t • x`.
* `PaperLib.Complex.tendsto_continuousLog_div_I_mul_atTop`,
  `PaperLib.Complex.tendsto_continuousArg_div_atTop`,
  `PaperLib.Complex.continuousLog_eq_of_exp_linear_add`,
  `PaperLib.Complex.tendsto_continuousLog_div_I_mul_atTop_of_exp_eq`: asymptotic mean motion limits
  on `ℝ`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced
  Mathematics **68**, Cambridge University Press (1999), §7.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), §54.
* N. Wiener, *Tauberian Theorems*, Ann. of Math. **33** (1932), 1–100, `doi:10.2307/1968102`.
* C. Corduneanu, *Almost Periodic Oscillations and Waves*, Springer (2009),
  `doi:10.1007/978-0-387-09819-7`.
* D. Berger and A. Lindner, *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued
  distributions*, Bernoulli **28** (2022), 1276–1283, `doi:10.3150/21-bej1386`.
* David Berger, Alexander Lindner, *A Cram\'er--Wold device for infinite divisibility of
  $\mathbb{Z}^d$-valued distributions*, arXiv:2011.08530 (2020) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Complex

open _root_.Complex Filter Metric Set Topology

/-! ### Section 1: Distinguished Logarithm and Admissibility Predicates -/

section Predicate

variable {X : Type*} [TopologicalSpace X] [Zero X]

/-- `PaperLib.Complex.IsDistinguishedLog f ψ` asserts that `ψ : X → ℂ` is a continuous logarithm of
`f : X → ℂ` normalized to vanish at `0 : X`: `ψ` is continuous, `ψ 0 = 0`, and
`Complex.exp (ψ x) = f x` for every `x : X`. -/
def IsDistinguishedLog (f ψ : X → ℂ) : Prop :=
  Continuous ψ ∧ ψ 0 = 0 ∧ ∀ x, exp (ψ x) = f x

/-- Logical equivalence characterizing `PaperLib.Complex.IsDistinguishedLog f ψ` by continuity of
`ψ`, normalization `ψ 0 = 0`, and pointwise recovery `∀ x, exp (ψ x) = f x`. -/
theorem isDistinguishedLog_iff {f ψ : X → ℂ} :
    IsDistinguishedLog f ψ ↔ Continuous ψ ∧ ψ 0 = 0 ∧ ∀ x, exp (ψ x) = f x :=
  Iff.rfl

/-- A distinguished logarithm is continuous. -/
@[fun_prop]
theorem IsDistinguishedLog.continuous {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    Continuous ψ :=
  h.1

/-- A distinguished logarithm maps `0` to `0`. -/
theorem IsDistinguishedLog.map_zero {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    ψ 0 = 0 :=
  h.2.1

/-- Exponentiating a distinguished logarithm of `f` recovers `f` pointwise. -/
theorem IsDistinguishedLog.exp_eq {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) (x : X) :
    exp (ψ x) = f x :=
  h.2.2 x

/-- Any function admitting a distinguished logarithm is continuous. -/
@[fun_prop]
theorem IsDistinguishedLog.continuous_target {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    Continuous f := by
  have hf : f = fun x ↦ exp (ψ x) := funext fun x ↦ (h.exp_eq x).symm
  rw [hf]
  exact continuous_exp.comp h.continuous

/-- Any function admitting a distinguished logarithm takes the value `1` at `0`. -/
theorem IsDistinguishedLog.map_zero_eq_one {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    f 0 = 1 := by
  rw [← h.exp_eq 0, h.map_zero, exp_zero]

/-- Any function admitting a distinguished logarithm is everywhere nonzero. -/
theorem IsDistinguishedLog.ne_zero {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) (x : X) :
    f x ≠ 0 := by
  rw [← h.exp_eq x]
  exact exp_ne_zero (ψ x)

/-- A distinguished logarithm of `f` witnesses `TauCeti.HasContinuousLogOn f Set.univ`. -/
theorem IsDistinguishedLog.hasContinuousLogOn_univ {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    TauCeti.HasContinuousLogOn f univ :=
  TauCeti.hasContinuousLogOn_iff.mpr ⟨ψ, h.continuous.continuousOn, fun x _ ↦ h.exp_eq x⟩

/-- **Uniqueness of distinguished logarithms on preconnected spaces**: if `X` is preconnected, any
two distinguished logarithms of the same function `f : X → ℂ` are equal. -/
theorem IsDistinguishedLog.eq [PreconnectedSpace X] {f ψ₁ ψ₂ : X → ℂ}
    (h₁ : IsDistinguishedLog f ψ₁) (h₂ : IsDistinguishedLog f ψ₂) : ψ₁ = ψ₂ := by
  obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq h₂.continuous h₁.continuous
    fun x ↦ (h₂.exp_eq x).trans (h₁.exp_eq x).symm
  have hk0 : (k : ℂ) * (2 * ↑Real.pi * I) = 0 := by
    have h0 := hk 0
    rw [h₁.map_zero, h₂.map_zero, zero_add] at h0
    exact h0.symm
  ext x
  rw [hk x, hk0, add_zero]

/-- The constant function `0` is a distinguished logarithm of the constant function `1`. -/
theorem isDistinguishedLog_const_one : IsDistinguishedLog (1 : X → ℂ) 0 :=
  ⟨continuous_const, rfl, fun _ ↦ exp_zero⟩

/-- Every continuous function `ψ : X → ℂ` with `ψ 0 = 0` is a distinguished logarithm of
`x ↦ Complex.exp (ψ x)`. -/
theorem isDistinguishedLog_exp {ψ : X → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) :
    IsDistinguishedLog (fun x ↦ exp (ψ x)) ψ :=
  ⟨hψ, hψ0, fun _ ↦ rfl⟩

/-- If `f : X → ℂ` is continuous, satisfies `f 0 = 1`, and maps into `Complex.slitPlane`, then the
pointwise principal logarithm `x ↦ Complex.log (f x)` is a distinguished logarithm of `f`. -/
theorem isDistinguishedLog_log {f : X → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hslit : ∀ x, f x ∈ slitPlane) : IsDistinguishedLog f (fun x ↦ log (f x)) :=
  ⟨hf.clog hslit, by simp [hf0], fun x ↦ exp_log (slitPlane_ne_zero (hslit x))⟩

/-- Distinguished logarithms add under pointwise multiplication. -/
theorem IsDistinguishedLog.mul {f₁ f₂ ψ₁ ψ₂ : X → ℂ}
    (h₁ : IsDistinguishedLog f₁ ψ₁) (h₂ : IsDistinguishedLog f₂ ψ₂) :
    IsDistinguishedLog (f₁ * f₂) (ψ₁ + ψ₂) :=
  ⟨h₁.continuous.add h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    fun x ↦ by simp [exp_add, h₁.exp_eq x, h₂.exp_eq x]⟩

/-- Distinguished logarithms negate under pointwise inversion. -/
theorem IsDistinguishedLog.inv {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    IsDistinguishedLog f⁻¹ (-ψ) :=
  ⟨h.continuous.neg, by simp [h.map_zero], fun x ↦ by simp [exp_neg, h.exp_eq x]⟩

/-- Distinguished logarithms subtract under pointwise division. -/
theorem IsDistinguishedLog.div {f₁ f₂ ψ₁ ψ₂ : X → ℂ}
    (h₁ : IsDistinguishedLog f₁ ψ₁) (h₂ : IsDistinguishedLog f₂ ψ₂) :
    IsDistinguishedLog (f₁ / f₂) (ψ₁ - ψ₂) :=
  ⟨h₁.continuous.sub h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    fun x ↦ by simp [exp_sub, h₁.exp_eq x, h₂.exp_eq x]⟩

/-- Distinguished logarithms scale by `n : ℕ` under pointwise natural powers. -/
theorem IsDistinguishedLog.pow {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) (n : ℕ) :
    IsDistinguishedLog (f ^ n) (n • ψ) := by
  refine ⟨?_, by simp [h.map_zero], fun x ↦ by simp [nsmul_eq_mul, exp_natCast_mul, h.exp_eq x]⟩
  have hcont : Continuous fun x ↦ (n : ℂ) * ψ x := continuous_const.mul h.continuous
  simpa only [Pi.smul_def, nsmul_eq_mul] using hcont

/-- Distinguished logarithms scale by `n : ℤ` under pointwise integer powers. -/
theorem IsDistinguishedLog.zpow {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) (n : ℤ) :
    IsDistinguishedLog (f ^ n) (n • ψ) := by
  refine ⟨?_, by simp [h.map_zero], fun x ↦ by simp [zsmul_eq_mul, exp_intCast_mul, h.exp_eq x]⟩
  have hcont : Continuous fun x ↦ (n : ℂ) * ψ x := continuous_const.mul h.continuous
  simpa only [Pi.smul_def, zsmul_eq_mul] using hcont

/-- Distinguished logarithms sum over finite products. -/
theorem IsDistinguishedLog.finset_prod {ι : Type*} {s : Finset ι} {f ψ : ι → X → ℂ}
    (h : ∀ i ∈ s, IsDistinguishedLog (f i) (ψ i)) :
    IsDistinguishedLog (∏ i ∈ s, f i) (∑ i ∈ s, ψ i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using isDistinguishedLog_const_one
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Precomposing a distinguished logarithm with a continuous basepoint-preserving map yields a
distinguished logarithm of the precomposed target function. -/
theorem IsDistinguishedLog.comp {Y : Type*} [TopologicalSpace Y] [Zero Y] {f ψ : X → ℂ}
    (h : IsDistinguishedLog f ψ) {g : Y → X} (hg : Continuous g) (hg0 : g 0 = 0) :
    IsDistinguishedLog (f ∘ g) (ψ ∘ g) :=
  ⟨h.continuous.comp hg, by simp [hg0, h.map_zero], fun y ↦ h.exp_eq (g y)⟩

/-- A function `f : X → ℂ` satisfies `HasDistinguishedLog f` if it is continuous, nowhere vanishing
on `X`, and normalized by `f 0 = 1`. -/
def HasDistinguishedLog (f : X → ℂ) : Prop :=
  Continuous f ∧ (∀ x : X, f x ≠ 0) ∧ f 0 = 1

/-- Logical equivalence characterizing `PaperLib.Complex.HasDistinguishedLog f`. -/
theorem hasDistinguishedLog_iff {f : X → ℂ} :
    HasDistinguishedLog f ↔ Continuous f ∧ (∀ x : X, f x ≠ 0) ∧ f 0 = 1 :=
  Iff.rfl

/-- Every function satisfying `HasDistinguishedLog` is continuous. -/
@[fun_prop]
theorem HasDistinguishedLog.continuous {f : X → ℂ} (hf : HasDistinguishedLog f) : Continuous f :=
  hf.1

/-- Every function satisfying `HasDistinguishedLog` vanishes nowhere. -/
theorem HasDistinguishedLog.ne_zero {f : X → ℂ} (hf : HasDistinguishedLog f) (x : X) : f x ≠ 0 :=
  hf.2.1 x

/-- Every function satisfying `HasDistinguishedLog` has strictly positive norm everywhere. -/
theorem HasDistinguishedLog.norm_pos {f : X → ℂ} (hf : HasDistinguishedLog f) (x : X) :
    0 < ‖f x‖ :=
  norm_pos_iff.mpr (hf.ne_zero x)

/-- Every function satisfying `HasDistinguishedLog` takes the value `1` at `0`. -/
theorem HasDistinguishedLog.apply_zero {f : X → ℂ} (hf : HasDistinguishedLog f) : f 0 = 1 :=
  hf.2.2

/-- Any function admitting a distinguished logarithm satisfies `HasDistinguishedLog`. -/
theorem IsDistinguishedLog.hasDistinguishedLog {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ) :
    HasDistinguishedLog f :=
  ⟨h.continuous_target, h.ne_zero, h.map_zero_eq_one⟩

/-- The constant function `1 : X → ℂ` satisfies `HasDistinguishedLog`. -/
theorem hasDistinguishedLog_const_one : HasDistinguishedLog (fun _ : X ↦ (1 : ℂ)) :=
  ⟨continuous_const, fun _ ↦ one_ne_zero, rfl⟩

/-- If `g : X → ℂ` is continuous with `g 0 = 0`, then `x ↦ exp (g x)` satisfies
`HasDistinguishedLog`. -/
theorem hasDistinguishedLog_exp {g : X → ℂ} (hg : Continuous g) (hg0 : g 0 = 0) :
    HasDistinguishedLog (fun x ↦ exp (g x)) :=
  ⟨continuous_exp.comp hg, fun x ↦ exp_ne_zero (g x), by simp [hg0]⟩

/-- Pointwise products preserve `HasDistinguishedLog`. -/
theorem HasDistinguishedLog.mul {f g : X → ℂ}
    (hf : HasDistinguishedLog f) (hg : HasDistinguishedLog g) :
    HasDistinguishedLog (fun x ↦ f x * g x) :=
  ⟨hf.continuous.mul hg.continuous, fun x ↦ mul_ne_zero (hf.ne_zero x) (hg.ne_zero x),
    by simp [hf.apply_zero, hg.apply_zero]⟩

/-- Pointwise inversion preserves `HasDistinguishedLog`. -/
theorem HasDistinguishedLog.inv {f : X → ℂ} (hf : HasDistinguishedLog f) :
    HasDistinguishedLog (fun x ↦ (f x)⁻¹) :=
  ⟨hf.continuous.inv₀ hf.ne_zero, fun x ↦ inv_ne_zero (hf.ne_zero x), by simp [hf.apply_zero]⟩

/-- Pointwise division preserves `HasDistinguishedLog`. -/
theorem HasDistinguishedLog.div {f g : X → ℂ}
    (hf : HasDistinguishedLog f) (hg : HasDistinguishedLog g) :
    HasDistinguishedLog (fun x ↦ f x / g x) :=
  ⟨hf.continuous.div hg.continuous hg.ne_zero, fun x ↦ div_ne_zero (hf.ne_zero x) (hg.ne_zero x),
    by simp [hf.apply_zero, hg.apply_zero]⟩

/-- Pointwise natural-number powers preserve `HasDistinguishedLog`. -/
theorem HasDistinguishedLog.pow {f : X → ℂ} (hf : HasDistinguishedLog f) (n : ℕ) :
    HasDistinguishedLog (fun x ↦ f x ^ n) :=
  ⟨hf.continuous.pow n, fun x ↦ pow_ne_zero n (hf.ne_zero x), by simp [hf.apply_zero]⟩

/-- Pointwise integer powers preserve `HasDistinguishedLog`. -/
theorem HasDistinguishedLog.zpow {f : X → ℂ} (hf : HasDistinguishedLog f) (n : ℤ) :
    HasDistinguishedLog (fun x ↦ f x ^ n) :=
  ⟨hf.continuous.zpow₀ n fun x ↦ Or.inl (hf.ne_zero x), fun x ↦ zpow_ne_zero n (hf.ne_zero x),
    by simp [hf.apply_zero]⟩

/-- Precomposition with a continuous basepoint-preserving map preserves `HasDistinguishedLog`. -/
theorem HasDistinguishedLog.comp {Y : Type*} [TopologicalSpace Y] [Zero Y] {f : X → ℂ}
    (hf : HasDistinguishedLog f) {g : Y → X} (hg : Continuous g) (hg0 : g 0 = 0) :
    HasDistinguishedLog (f ∘ g) :=
  ⟨hf.continuous.comp hg, fun y ↦ hf.ne_zero (g y), by simp [hg0, hf.apply_zero]⟩

end Predicate

section HermitianSymmetry

variable {X : Type*} [TopologicalSpace X] [AddGroup X] [ContinuousNeg X]

/-- If `f : X → ℂ` satisfies the Hermitian symmetry `f (-x) = conj (f x)` and `ψ` is a
distinguished logarithm of `f`, then `x ↦ conj (ψ (-x))` is also a distinguished logarithm of
`f`. -/
theorem IsDistinguishedLog.conj_comp_neg {f ψ : X → ℂ} (h : IsDistinguishedLog f ψ)
    (hsym : ∀ x, f (-x) = starRingEnd ℂ (f x)) :
    IsDistinguishedLog f (fun x ↦ starRingEnd ℂ (ψ (-x))) := by
  refine ⟨continuous_conj.comp (h.continuous.comp continuous_neg), ?_, fun x ↦ ?_⟩
  · simp [h.map_zero]
  · dsimp only
    rw [exp_conj, h.exp_eq (-x), hsym x, conj_conj]

/-- **Hermitian symmetry of distinguished logarithms**: on a preconnected topological group with
continuous negation, any distinguished logarithm `ψ` of a Hermitian-symmetric function
`f (-x) = conj (f x)` satisfies `ψ (-x) = conj (ψ x)` for all `x`. -/
theorem IsDistinguishedLog.map_neg_eq_conj [PreconnectedSpace X] {f ψ : X → ℂ}
    (h : IsDistinguishedLog f ψ) (hsym : ∀ x, f (-x) = starRingEnd ℂ (f x)) (x : X) :
    ψ (-x) = starRingEnd ℂ (ψ x) := by
  have heq := congr_fun (h.eq (h.conj_comp_neg hsym)) x
  simpa only [conj_conj] using congrArg (starRingEnd ℂ) heq.symm

end HermitianSymmetry

/-! ### Section 2: Canonical `continuousLog` and `continuousArg` on Real TVS -/

section TopologicalVectorSpace

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma exists_continuous_exp_eq_radial {g : E → ℂ} {x : E}
    (hc : Continuous fun t : ℝ ↦ g (t • x)) (hne : ∀ t : ℝ, g (t • x) ≠ 0) :
    ∃ H : ℝ → ℂ, Continuous H ∧ ∀ t : ℝ, exp (H t) = g (t • x) := by
  have hsimply : IsSimplyConnected (univ : Set ℝ) :=
    (Homeomorph.Set.univ ℝ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨H, hHc, hH⟩ := exists_continuousOn_eqOn_exp_comp hsimply isOpen_univ hc.continuousOn
    (by rintro ⟨t, -, ht⟩; exact hne t ht)
  exact ⟨H, continuousOn_univ.mp hHc, fun t ↦ hH (mem_univ t)⟩

private noncomputable def radialZeroLift (g : E → ℂ) (x : E) : ℂ := by
  classical
  exact if h : (Continuous fun t : ℝ ↦ g (t • x)) ∧ ∀ t : ℝ, g (t • x) ≠ 0 then
    let H := (exists_continuous_exp_eq_radial h.1 h.2).choose
    H 1 - H 0
  else 0

private lemma radialZeroLift_zero (g : E → ℂ) : radialZeroLift g (0 : E) = 0 := by
  classical
  dsimp only [radialZeroLift]
  split_ifs with h
  · set H := (exists_continuous_exp_eq_radial h.1 h.2).choose
    have hHc : Continuous H := (exists_continuous_exp_eq_radial h.1 h.2).choose_spec.1
    have hH : ∀ t : ℝ, exp (H t) = g (t • (0 : E)) :=
      (exists_continuous_exp_eq_radial h.1 h.2).choose_spec.2
    have hg0 : g 0 ≠ 0 := by simpa only [zero_smul] using h.2 0
    have hexp1 : ∀ t : ℝ, exp (H t - H 0) = 1 := fun t ↦ by
      rw [exp_sub, hH t, hH 0, smul_zero, smul_zero, div_self hg0]
    have heq := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
      (isPreconnected_range (hHc.sub continuous_const))
      (by rintro _ ⟨t, rfl⟩; exact hexp1 t)
      (mem_range_self (1 : ℝ)) (mem_range_self (0 : ℝ))
    simp only [Pi.sub_apply] at heq
    linear_combination heq
  · rfl

private lemma exists_radialLift_curve {g : E → ℂ} {x : E}
    (hc : Continuous fun t : ℝ ↦ g (t • x)) (hg0 : g 0 = 1) (hne : ∀ t : ℝ, g (t • x) ≠ 0) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = 0 ∧ γ 1 = radialZeroLift g x ∧
      ∀ t : ℝ, exp (γ t) = g (t • x) := by
  classical
  have h : (Continuous fun t : ℝ ↦ g (t • x)) ∧ ∀ t : ℝ, g (t • x) ≠ 0 := ⟨hc, hne⟩
  set H := (exists_continuous_exp_eq_radial h.1 h.2).choose
  have hHc : Continuous H := (exists_continuous_exp_eq_radial h.1 h.2).choose_spec.1
  have hH : ∀ t : ℝ, exp (H t) = g (t • x) :=
    (exists_continuous_exp_eq_radial h.1 h.2).choose_spec.2
  refine ⟨fun t ↦ H t - H 0, hHc.sub continuous_const, sub_self _, ?_, fun t ↦ ?_⟩
  · dsimp only [radialZeroLift]
    split_ifs
    rfl
  · rw [exp_sub, hH t, hH 0, zero_smul, hg0, div_one]

private lemma exp_radialZeroLift {g : E → ℂ} {x : E}
    (hc : Continuous fun t : ℝ ↦ g (t • x)) (hne : ∀ t : ℝ, g (t • x) ≠ 0) :
    exp (radialZeroLift g x) = g x / g 0 := by
  classical
  have h : (Continuous fun t : ℝ ↦ g (t • x)) ∧ ∀ t : ℝ, g (t • x) ≠ 0 := ⟨hc, hne⟩
  set H := (exists_continuous_exp_eq_radial h.1 h.2).choose
  have hH : ∀ t : ℝ, exp (H t) = g (t • x) :=
    (exists_continuous_exp_eq_radial h.1 h.2).choose_spec.2
  have hrad : radialZeroLift g x = H 1 - H 0 := by
    dsimp only [radialZeroLift]
    split_ifs
    rfl
  rw [hrad, exp_sub, hH 1, hH 0, one_smul, zero_smul]

private lemma div_mem_slitPlane_of_norm_sub_lt {z w : ℂ} (h : ‖z - w‖ < ‖w‖) :
    z / w ∈ slitPlane := by
  have hw_pos : 0 < ‖w‖ := (norm_nonneg _).trans_lt h
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hrw : z / w = 1 + (z - w) / w := by
    rw [one_add_div hw_ne, add_sub_cancel]
  rw [hrw]
  refine mem_slitPlane_of_norm_lt_one ?_
  rwa [norm_div, div_lt_one hw_pos]

private lemma radialCurve_sub_eq_log {g : E → ℂ} {x : E} {γ : ℝ → ℂ}
    (hγc : Continuous γ) (hγexp : ∀ t : ℝ, exp (γ t) = g (t • x))
    (hgc : Continuous fun t : ℝ ↦ g (t • x)) {a b : ℝ} (hab : a ≤ b)
    (hslit : ∀ s ∈ Icc a b, g (s • x) / g (a • x) ∈ slitPlane) :
    γ b - γ a = log (g (b • x) / g (a • x)) := by
  let u : ℝ → ℂ := fun s ↦ γ s - γ a
  let v : ℝ → ℂ := fun s ↦ log (g (s • x) / g (a • x))
  have hu : ContinuousOn u (Icc a b) := (hγc.sub continuous_const).continuousOn
  have hv : ContinuousOn v (Icc a b) :=
    (hgc.div_const (g (a • x))).continuousOn.clog hslit
  have hexp1 : ∀ s ∈ Icc a b, exp (u s - v s) = 1 := by
    intro s hs
    have hne : g (s • x) / g (a • x) ≠ 0 := slitPlane_ne_zero (hslit s hs)
    have hexpu : exp (u s) = g (s • x) / g (a • x) := by
      simp only [u, exp_sub, hγexp s, hγexp a]
    have hexpv : exp (v s) = g (s • x) / g (a • x) := exp_log hne
    rw [exp_sub, hexpu, hexpv, div_self hne]
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  have heq := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
    (isPreconnected_Icc.image _ (hu.sub hv))
    (by rintro _ ⟨s, hs, rfl⟩; exact hexp1 s hs)
    (mem_image_of_mem _ hb_mem) (mem_image_of_mem _ ha_mem)
  have hga : g (a • x) ≠ 0 := by
    rw [← hγexp a]
    exact exp_ne_zero _
  have hva : v a = 0 := by simp only [v, div_self hga, log_one]
  have hua : u a = 0 := sub_self _
  dsimp only [Pi.sub_apply] at heq
  rw [hua, hva, sub_zero] at heq
  exact sub_eq_zero.mp heq

private lemma radialZeroLift_eq_sum_log {g : E → ℂ} {x : E}
    (hgc : Continuous fun t : ℝ ↦ g (t • x)) (hg0 : g 0 = 1) (hne : ∀ t : ℝ, g (t • x) ≠ 0)
    {N : ℕ} (hN : 0 < N)
    (hslit : ∀ k < N, ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      g (s • x) / g (((k : ℝ) / N) • x) ∈ slitPlane) :
    radialZeroLift g x =
      ∑ k ∈ Finset.range N, log (g ((((k : ℝ) + 1) / N) • x) / g (((k : ℝ) / N) • x)) := by
  obtain ⟨γ, hγc, hγ0, hγ1, hγexp⟩ := exists_radialLift_curve hgc hg0 hne
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : ∀ k ∈ Finset.range N,
      γ (((k + 1 : ℕ) : ℝ) / N) - γ ((k : ℝ) / N) =
        log (g ((((k : ℝ) + 1) / N) • x) / g (((k : ℝ) / N) • x)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hab : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    rw [Nat.cast_add, Nat.cast_one]
    exact radialCurve_sub_eq_log hγc hγexp hgc hab (hslit k hkN)
  have hsum := Finset.sum_range_sub (fun k : ℕ ↦ γ ((k : ℝ) / N)) N
  rw [Finset.sum_congr rfl hstep] at hsum
  rw [Nat.cast_zero, zero_div, hγ0, sub_zero, div_self hN_pos.ne', hγ1] at hsum
  exact hsum.symm

/-- The canonical **distinguished logarithm** of `f : E → ℂ` on a real module `E`, defined at each
`x : E` by `Complex.log (f 0)` plus the normalized covering lift increment of `y ↦ f y / f 0` along
the radial line `t ∈ ℝ ↦ t • x`. When `E` carries a topology with continuous scalar multiplication
by `ℝ` and `f` is continuous and zero-free, `PaperLib.Complex.continuousLog f` is the unique
continuous function `ψ : E → ℂ` satisfying `ψ 0 = Complex.log (f 0)` and `Complex.exp (ψ x) = f x`
for all `x : E` (and the unique distinguished logarithm of `f` when `f 0 = 1`). -/
noncomputable def continuousLog (f : E → ℂ) (x : E) : ℂ :=
  log (f 0) + radialZeroLift (fun y ↦ f y / f 0) x

/-- At the origin `0 : E`, `PaperLib.Complex.continuousLog f 0` equals the principal logarithm
`Complex.log (f 0)`. -/
@[simp, grind =]
theorem continuousLog_zero (f : E → ℂ) : continuousLog f 0 = log (f 0) := by
  simp [continuousLog, radialZeroLift_zero]

/-- When `f 0 = 1`, `PaperLib.Complex.continuousLog f` vanishes at the origin. -/
theorem continuousLog_zero_of_eq_one {f : E → ℂ} (hf0 : f 0 = 1) :
    continuousLog f 0 = 0 := by
  simp [hf0]

/-- The canonical **continuous argument** of `f : E → ℂ` on a real module `E`, defined as the
imaginary part of `PaperLib.Complex.continuousLog f`. -/
noncomputable def continuousArg (f : E → ℂ) (x : E) : ℝ :=
  (continuousLog f x).im

/-- Evaluation of `PaperLib.Complex.continuousArg` as the imaginary part of
`PaperLib.Complex.continuousLog`. -/
theorem continuousArg_apply (f : E → ℂ) (x : E) :
    continuousArg f x = (continuousLog f x).im := by
  unfold continuousArg
  rfl

/-- At the origin `0 : E`, `PaperLib.Complex.continuousArg f 0 = (Complex.log (f 0)).im`. -/
@[simp]
theorem continuousArg_zero (f : E → ℂ) : continuousArg f 0 = (log (f 0)).im := by
  rw [continuousArg_apply, continuousLog_zero]

/-- When `f 0 = 1`, `PaperLib.Complex.continuousArg f` vanishes at the origin. -/
theorem continuousArg_zero_of_eq_one {f : E → ℂ} (hf0 : f 0 = 1) :
    continuousArg f 0 = 0 := by
  simp [hf0]

variable [TopologicalSpace E] [ContinuousSMul ℝ E]

private lemma preconnectedSpace_of_module_real : PreconnectedSpace E :=
  ⟨isPreconnected_of_forall (0 : E) fun y _ ↦
    ⟨range fun t : ℝ ↦ t • y, subset_univ _, ⟨0, zero_smul ℝ y⟩, ⟨1, one_smul ℝ y⟩,
      isPreconnected_range (continuous_id.smul continuous_const)⟩⟩

private lemma continuous_radialZeroLift {g : E → ℂ} (hg : Continuous g) (hg0 : g 0 = 1)
    (hne : ∀ y, g y ≠ 0) : Continuous (radialZeroLift g) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  have hlocal : ∀ t : ℝ, ∃ δ > (0 : ℝ), ∃ U ∈ 𝓝 x₀,
      ∀ s x, |s - t| < 2 * δ → x ∈ U → ‖g (s • x) / g (t • x₀) - 1‖ < 1 / 3 := by
    intro t
    let Φ : ℝ × E → ℂ := fun p ↦ g (p.1 • p.2) / g (t • x₀)
    have hΦ_cont : Continuous Φ := (hg.comp continuous_smul).div_const _
    have hΦ_val : Φ (t, x₀) = 1 := div_self (hne (t • x₀))
    have hball1 : ball (1 : ℂ) (1 / 3 : ℝ) ∈ 𝓝 (Φ (t, x₀)) := by
      rw [hΦ_val]
      exact ball_mem_nhds 1 (by norm_num)
    have hmem : Φ ⁻¹' ball (1 : ℂ) (1 / 3 : ℝ) ∈ 𝓝 (t, x₀) :=
      hΦ_cont.continuousAt.preimage_mem_nhds hball1
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨A, hA, U, hU, hAU⟩ := hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hA
    refine ⟨ε / 2, half_pos hε, U, hU, fun s x hs hx ↦ ?_⟩
    have hsA : s ∈ A := hball (by rw [mem_ball, Real.dist_eq]; linarith)
    have hΦ_mem : Φ (s, x) ∈ ball (1 : ℂ) (1 / 3 : ℝ) := hAU ⟨hsA, hx⟩
    simpa only [Φ, mem_ball, dist_eq_norm] using hΦ_mem
  choose δ hδ U hU hbound using hlocal
  obtain ⟨F, hF_sub⟩ := isCompact_Icc.elim_finite_subcover (fun t : ℝ ↦ ball t (δ t))
    (fun _ ↦ isOpen_ball) (fun t _ ↦ mem_iUnion.mpr ⟨t, mem_ball_self (hδ t)⟩)
  have hF_ne : F.Nonempty := by
    have h0 : (0 : ℝ) ∈ ⋃ t ∈ F, ball t (δ t) := hF_sub (left_mem_Icc.mpr zero_le_one)
    obtain ⟨t, htF, -⟩ := mem_iUnion₂.mp h0
    exact ⟨t, htF⟩
  set δ_min : ℝ := F.inf' hF_ne δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ hδ t
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ_min)
  have hN_pos_real : (0 : ℝ) < N := (div_pos one_pos hδ_min_pos).trans hN_gt
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  have hinv_lt : 1 / (N : ℝ) < δ_min :=
    (div_lt_iff₀ hN_pos_real).mpr ((div_lt_iff₀ hδ_min_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
  let W : Set E := ⋂ t ∈ F, U t
  have hW_nhds : W ∈ 𝓝 x₀ := (Filter.biInter_finset_mem F).mpr fun t _ ↦ hU t
  have hslit_on_W : ∀ x ∈ W, ∀ k < N, ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      g (s • x) / g (((k : ℝ) / N) • x) ∈ slitPlane := by
    intro x hxW k hkN s hs
    have hk_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg k) hN_pos_real.le, (div_le_one hN_pos_real).mpr ?_⟩
      exact Nat.cast_le.mpr hkN.le
    obtain ⟨t, htF, hkt_ball⟩ := mem_iUnion₂.mp (hF_sub hk_mem)
    rw [mem_ball, Real.dist_eq] at hkt_ball
    have hδt_ge : δ_min ≤ δ t := Finset.inf'_le δ htF
    have hsk : |s - (k : ℝ) / N| < δ t := by
      have hsub_nonneg : 0 ≤ s - (k : ℝ) / N := sub_nonneg.mpr hs.1
      have hsub_le : s - (k : ℝ) / N ≤ 1 / (N : ℝ) := by
        have hlen : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / (N : ℝ) := by ring
        linarith [hs.2]
      rw [abs_of_nonneg hsub_nonneg]
      exact hsub_le.trans_lt (hinv_lt.trans_le hδt_ge)
    have hst : |s - t| < 2 * δ t := by
      have htri : |s - t| ≤ |s - (k : ℝ) / N| + |(k : ℝ) / N - t| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (s - (k : ℝ) / N) ((k : ℝ) / N - t)
      linarith
    have hkt2 : |(k : ℝ) / N - t| < 2 * δ t := by linarith [hδ t]
    have hxUt : x ∈ U t := mem_iInter₂.mp hxW t htF
    set u := g (s • x) / g (t • x₀)
    set v := g (((k : ℝ) / N) • x) / g (t • x₀)
    have hu : ‖u - 1‖ < 1 / 3 := hbound t s x hst hxUt
    have hv : ‖v - 1‖ < 1 / 3 := hbound t ((k : ℝ) / N) x hkt2 hxUt
    have hv_norm : 2 / 3 < ‖v‖ := by
      have h1 : (1 : ℝ) ≤ ‖v‖ + ‖v - 1‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖v - (v - 1)‖ := by ring_nf
          _ ≤ ‖v‖ + ‖v - 1‖ := norm_sub_le v (v - 1)
      linarith
    have huv : ‖u - v‖ < ‖v‖ := by
      have htri : ‖u - v‖ ≤ ‖u - 1‖ + ‖v - 1‖ := by
        calc ‖u - v‖ = ‖(u - 1) - (v - 1)‖ := by ring_nf
          _ ≤ ‖u - 1‖ + ‖v - 1‖ := norm_sub_le (u - 1) (v - 1)
      linarith
    have hdiv_eq : g (s • x) / g (((k : ℝ) / N) • x) = u / v := by
      dsimp only [u, v]
      exact (div_div_div_cancel_right₀ (hne (t • x₀)) _ _).symm
    rw [hdiv_eq]
    exact div_mem_slitPlane_of_norm_sub_lt huv
  let S : E → ℂ := fun x ↦
    ∑ k ∈ Finset.range N, log (g ((((k : ℝ) + 1) / N) • x) / g (((k : ℝ) / N) • x))
  have hS_contAt : ContinuousAt S x₀ := by
    rw [ContinuousAt]
    dsimp only [S]
    refine tendsto_finsetSum (Finset.range N) fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hratio_cont : Continuous fun x : E ↦
        g ((((k : ℝ) + 1) / N) • x) / g (((k : ℝ) / N) • x) :=
      (hg.comp (continuous_const.smul continuous_id)).div
        (hg.comp (continuous_const.smul continuous_id)) fun x ↦ hne _
    have hx₀W : x₀ ∈ W := mem_of_mem_nhds hW_nhds
    have hslit_x₀ : g ((((k : ℝ) + 1) / N) • x₀) / g (((k : ℝ) / N) • x₀) ∈ slitPlane :=
      hslit_on_W x₀ hx₀W k hkN (((k : ℝ) + 1) / N)
        (right_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hN_pos_real.le))
    exact hratio_cont.continuousAt.clog hslit_x₀
  have hS_eq : S =ᶠ[𝓝 x₀] radialZeroLift g := by
    filter_upwards [hW_nhds] with x hxW
    symm
    exact radialZeroLift_eq_sum_log (hg.comp (continuous_id.smul continuous_const)) hg0
      (fun t ↦ hne (t • x)) hN_pos (hslit_on_W x hxW)
  exact hS_contAt.congr hS_eq

/-- **Continuity of the canonical distinguished logarithm**: for any continuous zero-free function
`f : E → ℂ` on a topological real vector space `E` (without requiring `f 0 = 1`),
`PaperLib.Complex.continuousLog f` is continuous on `E`. -/
@[fun_prop]
theorem continuous_continuousLog {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous (continuousLog f) :=
  continuous_const.add <|
    continuous_radialZeroLift (hf.div_const (f 0)) (div_self (hne 0))
      fun y ↦ div_ne_zero (hne y) (hne 0)

/-- **Exponential recovery for `PaperLib.Complex.continuousLog`**: for any continuous zero-free
function `f : E → ℂ` on a topological real vector space `E`, `Complex.exp (continuousLog f x) = f x`
for every `x : E`. -/
theorem exp_continuousLog {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) (x : E) :
    exp (continuousLog f x) = f x := by
  have hrad : exp (radialZeroLift (fun y ↦ f y / f 0) x) = f x / f 0 := by
    rw [exp_radialZeroLift (g := fun y ↦ f y / f 0)
      ((hf.div_const (f 0)).comp (continuous_id.smul continuous_const))
      (fun t ↦ div_ne_zero (hne (t • x)) (hne 0))]
    simp [div_self (hne 0)]
  rw [continuousLog, exp_add, exp_log (hne 0), hrad, mul_div_cancel₀ _ (hne 0)]

/-- Every continuous zero-free complex-valued function on a topological real vector space admits a
global continuous logarithm on `Set.univ`. -/
theorem hasContinuousLogOn_univ_of_continuous {f : E → ℂ} (hf : Continuous f)
    (hne : ∀ x, f x ≠ 0) : TauCeti.HasContinuousLogOn f univ :=
  TauCeti.hasContinuousLogOn_iff.mpr
    ⟨continuousLog f, (continuous_continuousLog hf hne).continuousOn,
      fun x _ ↦ exp_continuousLog hf hne x⟩

/-- If `f : E → ℂ` is continuous and maps into `Complex.slitPlane`, its canonical logarithm
`PaperLib.Complex.continuousLog f` coincides everywhere with the principal branch
`x ↦ Complex.log (f x)`. -/
theorem continuousLog_eq_log {f : E → ℂ} (hf : Continuous f)
    (hslit : ∀ x, f x ∈ slitPlane) : continuousLog f = fun x ↦ log (f x) := by
  have _ : PreconnectedSpace E := preconnectedSpace_of_module_real
  have hne : ∀ x, f x ≠ 0 := fun x ↦ slitPlane_ne_zero (hslit x)
  obtain ⟨k, hk⟩ :=
    TauCeti.exists_int_forall_eq_add_of_exp_eq (hf.clog hslit) (continuous_continuousLog hf hne)
      fun x ↦ (exp_log (hne x)).trans (exp_continuousLog hf hne x).symm
  have hk0 : (k : ℂ) * (2 * ↑Real.pi * I) = 0 := by
    have h0 := hk 0
    rw [continuousLog_zero] at h0
    linear_combination -h0
  ext x
  rw [hk x, hk0, add_zero]

/-- For any continuous zero-free `f : E → ℂ`, `continuousLog f` decomposes as `log (f 0)` plus
the normalized distinguished logarithm of `y ↦ f y / f 0`. -/
theorem continuousLog_eq_log_zero_add {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0)
    (x : E) : continuousLog f x = log (f 0) + continuousLog (fun y ↦ f y / f 0) x := by
  have hg_cont : Continuous fun y ↦ f y / f 0 := hf.div_const (f 0)
  have hg0 : (fun y ↦ f y / f 0) 0 = 1 := div_self (hne 0)
  have hg_ne : ∀ y, (fun y ↦ f y / f 0) y ≠ 0 := fun y ↦ div_ne_zero (hne y) (hne 0)
  have _ : PreconnectedSpace E := preconnectedSpace_of_module_real
  obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq
    (u := fun z ↦ log (f 0) + continuousLog (fun y ↦ f y / f 0) z)
    (continuous_const.add (continuous_continuousLog hg_cont hg_ne))
    (continuous_continuousLog hf hne) fun z ↦ by
      rw [exp_add, exp_log (hne 0), exp_continuousLog hg_cont hg_ne z,
        mul_div_cancel₀ _ (hne 0), exp_continuousLog hf hne z]
  have hk0 : (k : ℂ) * (2 * ↑Real.pi * I) = 0 := by
    have h0 := hk 0
    rw [continuousLog_zero, continuousLog_zero_of_eq_one hg0, add_zero] at h0
    linear_combination -h0
  rw [hk x, hk0, add_zero]

/-- **Existence of distinguished logarithms on topological real vector spaces**: for any continuous
zero-free `f : E → ℂ` with `f 0 = 1`, `PaperLib.Complex.continuousLog f` is a distinguished
logarithm of `f`. -/
theorem isDistinguishedLog_continuousLog {f : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hne : ∀ x, f x ≠ 0) : IsDistinguishedLog f (continuousLog f) :=
  ⟨continuous_continuousLog hf hne, continuousLog_zero_of_eq_one hf0,
    exp_continuousLog hf hne⟩

/-- Any distinguished logarithm `ψ` of `f : E → ℂ` on a topological real vector space coincides
with `PaperLib.Complex.continuousLog f`. -/
theorem IsDistinguishedLog.continuousLog_eq {f ψ : E → ℂ} (h : IsDistinguishedLog f ψ) :
    continuousLog f = ψ := by
  have _ : PreconnectedSpace E := preconnectedSpace_of_module_real
  exact (isDistinguishedLog_continuousLog h.continuous_target h.map_zero_eq_one h.ne_zero).eq h

/-- **Unique existence of distinguished logarithms** on a topological real vector space `E`: every
continuous zero-free `f : E → ℂ` with `f 0 = 1` admits a unique distinguished logarithm. -/
theorem existsUnique_isDistinguishedLog {f : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hne : ∀ x, f x ≠ 0) : ∃! ψ : E → ℂ, IsDistinguishedLog f ψ :=
  ⟨continuousLog f, isDistinguishedLog_continuousLog hf hf0 hne,
    fun _ hψ ↦ hψ.continuousLog_eq.symm⟩

/-- On a topological real vector space `E`, `ψ` is a distinguished logarithm of a continuous
zero-free function `f` with `f 0 = 1` if and only if `ψ = PaperLib.Complex.continuousLog f`. -/
theorem isDistinguishedLog_iff_eq_continuousLog {f ψ : E → ℂ} (hf : Continuous f)
    (hf0 : f 0 = 1) (hne : ∀ x, f x ≠ 0) :
    IsDistinguishedLog f ψ ↔ ψ = continuousLog f :=
  ⟨fun h ↦ h.continuousLog_eq.symm,
    fun h ↦ h ▸ isDistinguishedLog_continuousLog hf hf0 hne⟩

/-- On a topological real vector space `E`, `HasDistinguishedLog f` implies
`IsDistinguishedLog f (continuousLog f)`. -/
theorem HasDistinguishedLog.isDistinguishedLog_continuousLog {f : E → ℂ}
    (hf : HasDistinguishedLog f) : IsDistinguishedLog f (continuousLog f) :=
  PaperLib.Complex.isDistinguishedLog_continuousLog hf.continuous hf.apply_zero hf.ne_zero

/-- Every `f : E → ℂ` on a topological real vector space satisfying `HasDistinguishedLog f` admits
a unique continuous lift `L : E → ℂ` through `Complex.exp` normalized by `L 0 = 0`. -/
theorem existsUnique_continuous_exp_eq {f : E → ℂ} (hf : HasDistinguishedLog f) :
    ∃! L : E → ℂ, Continuous L ∧ L 0 = 0 ∧ ∀ x : E, exp (L x) = f x :=
  existsUnique_isDistinguishedLog hf.continuous hf.apply_zero hf.ne_zero

/-- Any continuous `L : E → ℂ` with `L 0 = 0` and `∀ x, exp (L x) = f x` coincides with
`PaperLib.Complex.continuousLog f`. -/
theorem continuousLog_eq_of_continuous_of_exp_eq {f L : E → ℂ}
    (hL : Continuous L) (hL0 : L 0 = 0) (hexp : ∀ x : E, exp (L x) = f x) :
    continuousLog f = L :=
  (isDistinguishedLog_iff.mpr ⟨hL, hL0, hexp⟩).continuousLog_eq

/-- The canonical distinguished logarithm of the constant function `1 : E → ℂ` is `0`. -/
@[simp]
theorem continuousLog_const_one : continuousLog (1 : E → ℂ) = 0 :=
  isDistinguishedLog_const_one.continuousLog_eq

/-- For any continuous `ψ : E → ℂ` with `ψ 0 = 0`, `PaperLib.Complex.continuousLog` recovers `ψ`
from `x ↦ Complex.exp (ψ x)`. -/
theorem continuousLog_exp {ψ : E → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) :
    continuousLog (fun x ↦ exp (ψ x)) = ψ :=
  (isDistinguishedLog_exp hψ hψ0).continuousLog_eq

/-- **Multiplicativity-to-additivity** for `PaperLib.Complex.continuousLog` on normalized continuous
zero-free functions. -/
theorem continuousLog_mul {f g : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ x, f x ≠ 0) (hg : Continuous g) (hg0 : g 0 = 1) (hgne : ∀ x, g x ≠ 0) :
    continuousLog (f * g) = continuousLog f + continuousLog g :=
  ((isDistinguishedLog_continuousLog hf hf0 hfne).mul
    (isDistinguishedLog_continuousLog hg hg0 hgne)).continuousLog_eq

/-- **Inversion identity** for `PaperLib.Complex.continuousLog` on normalized continuous zero-free
functions. -/
theorem continuousLog_inv {f : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ x, f x ≠ 0) : continuousLog f⁻¹ = -continuousLog f :=
  (isDistinguishedLog_continuousLog hf hf0 hfne).inv.continuousLog_eq

/-- **Division identity** for `PaperLib.Complex.continuousLog` on normalized continuous zero-free
functions. -/
theorem continuousLog_div {f g : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ x, f x ≠ 0) (hg : Continuous g) (hg0 : g 0 = 1) (hgne : ∀ x, g x ≠ 0) :
    continuousLog (f / g) = continuousLog f - continuousLog g :=
  ((isDistinguishedLog_continuousLog hf hf0 hfne).div
    (isDistinguishedLog_continuousLog hg hg0 hgne)).continuousLog_eq

/-- **Natural power identity** for `PaperLib.Complex.continuousLog` on normalized continuous
zero-free functions. -/
theorem continuousLog_pow {f : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ x, f x ≠ 0) (n : ℕ) : continuousLog (f ^ n) = n • continuousLog f :=
  ((isDistinguishedLog_continuousLog hf hf0 hfne).pow n).continuousLog_eq

/-- **Integer power identity** for `PaperLib.Complex.continuousLog` on normalized continuous
zero-free functions. -/
theorem continuousLog_zpow {f : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ x, f x ≠ 0) (n : ℤ) : continuousLog (f ^ n) = n • continuousLog f :=
  ((isDistinguishedLog_continuousLog hf hf0 hfne).zpow n).continuousLog_eq

/-- **Finite product identity** for `PaperLib.Complex.continuousLog` on normalized continuous
zero-free functions. -/
theorem continuousLog_finset_prod {ι : Type*} {s : Finset ι} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (hf0 : ∀ i ∈ s, f i 0 = 1)
    (hfne : ∀ i ∈ s, ∀ x, f i x ≠ 0) :
    continuousLog (∏ i ∈ s, f i) = ∑ i ∈ s, continuousLog (f i) :=
  (IsDistinguishedLog.finset_prod fun i hi ↦
    isDistinguishedLog_continuousLog (hf i hi) (hf0 i hi) (hfne i hi)).continuousLog_eq

/-- **Naturality of `PaperLib.Complex.continuousLog`** under continuous origin-preserving maps
between topological real vector spaces (without requiring `f 0 = 1`). -/
theorem continuousLog_comp {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    [ContinuousSMul ℝ F] {f : E → ℂ} (hf : Continuous f) (hfne : ∀ x, f x ≠ 0) {L : F → E}
    (hL : Continuous L) (hL0 : L 0 = 0) :
    continuousLog (f ∘ L) = continuousLog f ∘ L := by
  have _ : PreconnectedSpace F := preconnectedSpace_of_module_real
  obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq
    ((continuous_continuousLog hf hfne).comp hL)
    (continuous_continuousLog (hf.comp hL) fun y ↦ hfne (L y))
    fun y ↦ (exp_continuousLog hf hfne (L y)).trans
      (exp_continuousLog (hf.comp hL) (fun z ↦ hfne (L z)) y).symm
  have hk0 : (k : ℂ) * (2 * ↑Real.pi * I) = 0 := by
    have h0 := hk 0
    simp only [Function.comp_apply, continuousLog_zero, hL0] at h0
    linear_combination -h0
  ext y
  rw [hk y, hk0, add_zero]

/-! #### Continuous argument, polar factorization, and Mercator bounds -/

/-- Continuity of the canonical continuous argument `PaperLib.Complex.continuousArg f`. -/
@[fun_prop]
theorem continuous_continuousArg {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous (continuousArg f) :=
  continuous_im.comp (continuous_continuousLog hf hne)

/-- The real part of `PaperLib.Complex.continuousLog f x` is `Real.log ‖f x‖`. -/
theorem re_continuousLog {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) (x : E) :
    (continuousLog f x).re = Real.log ‖f x‖ := by
  rw [← exp_continuousLog hf hne x, norm_exp, Real.log_exp]

/-- Cartesian decomposition
`continuousLog f x = (Real.log ‖f x‖ : ℂ) + (continuousArg f x : ℂ) * I`. -/
theorem continuousLog_eq_add_mul_I {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) (x : E) :
    continuousLog f x = (Real.log ‖f x‖ : ℂ) + (continuousArg f x : ℂ) * I := by
  rw [← re_continuousLog hf hne x, continuousArg_apply, re_add_im]

/-- Polar factorization `(‖f x‖ : ℂ) * exp ((continuousArg f x : ℂ) * I) = f x`. -/
theorem norm_mul_exp_continuousArg_mul_I {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0)
    (x : E) : (‖f x‖ : ℂ) * exp ((continuousArg f x : ℂ) * I) = f x := by
  have hnorm : (‖f x‖ : ℂ) = exp (Real.log ‖f x‖ : ℂ) := by
    rw [← ofReal_exp, Real.exp_log (norm_pos_iff.mpr (hne x))]
  rw [hnorm, ← exp_add, ← continuousLog_eq_add_mul_I hf hne x, exp_continuousLog hf hne x]

/-- Any continuous phase `θ : E → ℝ` with `θ 0 = 0` and
`∀ x, f x = (‖f x‖ : ℂ) * exp ((θ x : ℂ) * I)` coincides with `PaperLib.Complex.continuousArg f`
whenever `f` is continuous, zero-free, and satisfies `f 0 = 1`. -/
theorem continuousArg_eq_of_continuous {f : E → ℂ} {θ : E → ℝ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hne : ∀ x, f x ≠ 0) (hθ : Continuous θ) (hθ0 : θ 0 = 0)
    (hpolar : ∀ x : E, f x = (‖f x‖ : ℂ) * exp ((θ x : ℂ) * I)) :
    continuousArg f = θ := by
  let L : E → ℂ := fun x ↦ (Real.log ‖f x‖ : ℂ) + (θ x : ℂ) * I
  have hL_cont : Continuous L :=
    (continuous_ofReal.comp (hf.norm.log fun x ↦ (norm_pos_iff.mpr (hne x)).ne')).add
      ((continuous_ofReal.comp hθ).mul continuous_const)
  have hL_exp (x : E) : exp (L x) = f x := by
    rw [show L x = (Real.log ‖f x‖ : ℂ) + (θ x : ℂ) * I from rfl, exp_add, ← ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr (hne x)), ← hpolar x]
  have hEq := continuousLog_eq_of_continuous_of_exp_eq hL_cont (by simp [L, hf0, hθ0]) hL_exp
  funext x
  simpa [L, continuousArg_apply] using congrArg im (congrFun hEq x)

/-- Uniqueness characterization of `PaperLib.Complex.continuousArg f` via continuous polar
representation on a topological real vector space `E`. -/
theorem eq_continuousArg_iff {f : E → ℂ} {θ : E → ℝ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hne : ∀ x, f x ≠ 0) :
    (Continuous θ ∧ θ 0 = 0 ∧ ∀ x : E, f x = (‖f x‖ : ℂ) * exp ((θ x : ℂ) * I)) ↔
      θ = continuousArg f :=
  ⟨fun ⟨hθ, hθ0, hp⟩ ↦ (continuousArg_eq_of_continuous hf hf0 hne hθ hθ0 hp).symm,
    fun h ↦ h ▸ ⟨continuous_continuousArg hf hne, continuousArg_zero_of_eq_one hf0,
      fun x ↦ (norm_mul_exp_continuousArg_mul_I hf hne x).symm⟩⟩

/-- **Quantitative Mercator linear remainder bound** for `PaperLib.Complex.continuousLog`: if
`f : E → ℂ` is continuous and `‖f y - 1‖ ≤ r` for all `y : E` with `r < 1`, then
`‖continuousLog f x - (f x - 1)‖ ≤ r ^ 2 * (1 - r)⁻¹ / 2` for every `x : E`. -/
theorem norm_continuousLog_sub_le {f : E → ℂ} {r : ℝ} (hf : Continuous f) (hr : r < 1)
    (hb : ∀ y : E, ‖f y - 1‖ ≤ r) (x : E) :
    ‖continuousLog f x - (f x - 1)‖ ≤ r ^ 2 * (1 - r)⁻¹ / 2 := by
  have hlt (y : E) : ‖f y - 1‖ < 1 := (hb y).trans_lt hr
  have hslit (y : E) : f y ∈ slitPlane := by
    simpa using mem_slitPlane_of_norm_lt_one (hlt y)
  rw [congrFun (continuousLog_eq_log hf hslit) x]
  have h1 := norm_log_one_add_sub_self_le (hlt x)
  rw [add_sub_cancel] at h1
  have : 0 < 1 - r := sub_pos.mpr hr
  have : 0 ≤ (1 - ‖f x - 1‖)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (hlt x).le)
  have : ‖f x - 1‖ ≤ r := hb x
  exact h1.trans (by gcongr)

/-- **Quantitative Mercator norm bound** for `PaperLib.Complex.continuousLog` on closed subdisks of
the open unit disk around `1`: if `f : E → ℂ` is continuous and `‖f y - 1‖ ≤ r` for all `y : E`
with `r < 1`, then `‖continuousLog f x‖ ≤ r ^ 2 * (1 - r)⁻¹ / 2 + r` for every `x : E`. -/
theorem norm_continuousLog_le {f : E → ℂ} {r : ℝ} (hf : Continuous f) (hr : r < 1)
    (hb : ∀ y : E, ‖f y - 1‖ ≤ r) (x : E) :
    ‖continuousLog f x‖ ≤ r ^ 2 * (1 - r)⁻¹ / 2 + r := by
  have hlt (y : E) : ‖f y - 1‖ < 1 := (hb y).trans_lt hr
  have hslit (y : E) : f y ∈ slitPlane := by
    simpa using mem_slitPlane_of_norm_lt_one (hlt y)
  rw [congrFun (continuousLog_eq_log hf hslit) x]
  have h1 := norm_log_one_add_le (hlt x)
  rw [add_sub_cancel] at h1
  have : 0 < 1 - r := sub_pos.mpr hr
  have : 0 ≤ (1 - ‖f x - 1‖)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (hlt x).le)
  have : ‖f x - 1‖ ≤ r := hb x
  exact h1.trans (by gcongr)

/-! ### Section 3: Pointwise Convergence from Uniform Convergence on Radial Segments -/

/-- **Pointwise convergence of `PaperLib.Complex.continuousLog` from uniform convergence along a
radial segment**: if a family `F : ι → E → ℂ` of continuous zero-free functions with `F i 0 = 1`
converges uniformly to `f` along `t ∈ [0, 1] ↦ t • x` for a continuous zero-free `f : E → ℂ` with
`f 0 = 1`, then `continuousLog (F i) x` converges to `continuousLog f x`. -/
theorem tendsto_continuousLog_of_tendstoUniformlyOn_segment {ι : Type*} {l : Filter ι}
    {F : ι → E → ℂ} {f : E → ℂ} (hF : ∀ i, Continuous (F i)) (hF0 : ∀ i, F i 0 = 1)
    (hFne : ∀ i y, F i y ≠ 0) (hf : Continuous f) (hf0 : f 0 = 1) (hfne : ∀ y, f y ≠ 0)
    {x : E}
    (hunif : TendstoUniformlyOn (fun i (t : ℝ) ↦ F i (t • x)) (fun t ↦ f (t • x)) l (Icc 0 1)) :
    Tendsto (fun i ↦ continuousLog (F i) x) l (𝓝 (continuousLog f x)) := by
  have hf_seg_cont : Continuous fun t : ℝ ↦ f (t • x) :=
    hf.comp (continuous_id.smul continuous_const)
  obtain ⟨t₀, -, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hf_seg_cont.norm.continuousOn
  set m : ℝ := ‖f (t₀ • x)‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hfne (t₀ • x))
  have hm_le : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖f (t • x)‖ := fun t ht ↦ ht₀_min ht
  have hunif_f : UniformContinuousOn (fun t : ℝ ↦ f (t • x)) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_seg_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif_f (m / 4) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos_real : (0 : ℝ) < N := (div_pos one_pos hδ_pos).trans hN_gt
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  have hinv_lt : 1 / (N : ℝ) < δ :=
    (div_lt_iff₀ hN_pos_real).mpr ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
  have hk_Icc : ∀ k < N, ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      s ∈ Icc (0 : ℝ) 1 ∧ (k : ℝ) / N ∈ Icc (0 : ℝ) 1 ∧ dist s ((k : ℝ) / N) < δ := by
    intro k hkN s hs
    have hk0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_pos_real.le
    have hk1 : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hN_pos_real).mpr (by exact_mod_cast hkN)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hk0.trans hs.1, hs.2.trans hk1⟩
    have hk_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨hk0, (hs.1.trans hs.2).trans hk1⟩
    have hdist : dist s ((k : ℝ) / N) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hlen : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / (N : ℝ) := by ring
      have hsub : s - (k : ℝ) / N ≤ 1 / (N : ℝ) := by linarith [hs.2, hlen]
      exact hsub.trans_lt hinv_lt
    exact ⟨hs_mem, hk_mem, hdist⟩
  have hslit_f : ∀ k < N, ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      f (s • x) / f (((k : ℝ) / N) • x) ∈ slitPlane := by
    intro k hkN s hs
    obtain ⟨hs_mem, hk_mem, hdist⟩ := hk_Icc k hkN s hs
    have hdiff : ‖f (s • x) - f (((k : ℝ) / N) • x)‖ < m / 4 := by
      simpa only [dist_eq_norm] using hδ s hs_mem ((k : ℝ) / N) hk_mem hdist
    have hnorm : m ≤ ‖f (((k : ℝ) / N) • x)‖ := hm_le _ hk_mem
    exact div_mem_slitPlane_of_norm_sub_lt (by linarith)
  have hsum_f : continuousLog f x =
      ∑ k ∈ Finset.range N, log (f ((((k : ℝ) + 1) / N) • x) / f (((k : ℝ) / N) • x)) := by
    have hrad := radialZeroLift_eq_sum_log hf_seg_cont hf0 (fun t ↦ hfne (t • x)) hN_pos hslit_f
    simpa [continuousLog, hf0] using hrad
  have hev_sum_F : ∀ᶠ i in l, continuousLog (F i) x =
      ∑ k ∈ Finset.range N, log (F i ((((k : ℝ) + 1) / N) • x) / F i (((k : ℝ) / N) • x)) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (m / 4) (by positivity)] with i hi
    have hslit_Fi : ∀ k < N, ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
        F i (s • x) / F i (((k : ℝ) / N) • x) ∈ slitPlane := by
      intro k hkN s hs
      obtain ⟨hs_mem, hk_mem, hdist⟩ := hk_Icc k hkN s hs
      have hdiff_f : ‖f (s • x) - f (((k : ℝ) / N) • x)‖ < m / 4 := by
        simpa only [dist_eq_norm] using hδ s hs_mem ((k : ℝ) / N) hk_mem hdist
      have his : ‖f (s • x) - F i (s • x)‖ < m / 4 := by
        simpa only [dist_eq_norm] using hi s hs_mem
      have hik : ‖f (((k : ℝ) / N) • x) - F i (((k : ℝ) / N) • x)‖ < m / 4 := by
        simpa only [dist_eq_norm] using hi ((k : ℝ) / N) hk_mem
      have hnorm_fk : m ≤ ‖f (((k : ℝ) / N) • x)‖ := hm_le _ hk_mem
      have hnorm_Fik : 3 * m / 4 < ‖F i (((k : ℝ) / N) • x)‖ := by
        have htri := norm_sub_le (F i (((k : ℝ) / N) • x))
          (F i (((k : ℝ) / N) • x) - f (((k : ℝ) / N) • x))
        rw [sub_sub_cancel, norm_sub_rev] at htri
        linarith
      have hdiff_Fi : ‖F i (s • x) - F i (((k : ℝ) / N) • x)‖ < 3 * m / 4 := by
        have h1 : ‖F i (s • x) - F i (((k : ℝ) / N) • x)‖ =
            ‖(f (s • x) - f (((k : ℝ) / N) • x)) - (f (s • x) - F i (s • x)) +
              (f (((k : ℝ) / N) • x) - F i (((k : ℝ) / N) • x))‖ :=
          congrArg norm (by ring)
        have h2 := norm_add_le
          ((f (s • x) - f (((k : ℝ) / N) • x)) - (f (s • x) - F i (s • x)))
          (f (((k : ℝ) / N) • x) - F i (((k : ℝ) / N) • x))
        have h3 := norm_sub_le (f (s • x) - f (((k : ℝ) / N) • x)) (f (s • x) - F i (s • x))
        linarith
      exact div_mem_slitPlane_of_norm_sub_lt (hdiff_Fi.trans hnorm_Fik)
    have hrad := radialZeroLift_eq_sum_log ((hF i).comp (continuous_id.smul continuous_const))
      (hF0 i) (fun t ↦ hFne i (t • x)) hN_pos hslit_Fi
    simpa [continuousLog, hF0 i] using hrad
  rw [hsum_f]
  refine Tendsto.congr' (hev_sum_F.mono fun i hi ↦ hi.symm) ?_
  refine tendsto_finsetSum (Finset.range N) fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hs_Icc : ((k : ℝ) + 1) / N ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
    right_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hN_pos_real.le)
  obtain ⟨hk1_mem, hk_mem, -⟩ := hk_Icc k hkN (((k : ℝ) + 1) / N) hs_Icc
  have ht_num : Tendsto (fun i ↦ F i ((((k : ℝ) + 1) / N) • x)) l
      (𝓝 (f ((((k : ℝ) + 1) / N) • x))) := hunif.tendsto_at hk1_mem
  have ht_den : Tendsto (fun i ↦ F i (((k : ℝ) / N) • x)) l (𝓝 (f (((k : ℝ) / N) • x))) :=
    hunif.tendsto_at hk_mem
  exact (ht_num.div ht_den (hfne _)).clog (hslit_f k hkN _ hs_Icc)

end TopologicalVectorSpace

section TopologicalVectorSpaceGroup

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [ContinuousNeg E] [Module ℝ E]
  [ContinuousSMul ℝ E]

/-- **Hermitian symmetry of `PaperLib.Complex.continuousLog`** on a topological real vector space
with continuous negation: if `f : E → ℂ` is continuous, zero-free, satisfies `f 0 = 1`, and
satisfies `f (-x) = conj (f x)` for all `x`, then `continuousLog f (-x) = conj (continuousLog f x)`
for all `x`. -/
theorem continuousLog_neg_eq_conj {f : E → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ x, f x ≠ 0) (hsym : ∀ x, f (-x) = starRingEnd ℂ (f x)) (x : E) :
    continuousLog f (-x) = starRingEnd ℂ (continuousLog f x) :=
  have _ : PreconnectedSpace E := preconnectedSpace_of_module_real
  (isDistinguishedLog_continuousLog hf hf0 hfne).map_neg_eq_conj hsym x

end TopologicalVectorSpaceGroup

/-! ### Section 4: Asymptotic Mean Motion on `ℝ` -/

section MeanMotion

/-- **Asymptotic mean motion via `continuousLog`**: if
`continuousLog f t = I * t * c + ψ t` with `ψ` uniformly bounded in norm on `ℝ`, then
`continuousLog f T / (I * T) → c` as `T → +∞`. -/
theorem tendsto_continuousLog_div_I_mul_atTop {f ψ : ℝ → ℂ} {c : ℂ}
    (hdecomp : ∀ t : ℝ, continuousLog f t = I * (t : ℂ) * c + ψ t)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ M) :
    Tendsto (fun T : ℝ ↦ continuousLog f T / (I * (T : ℂ))) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := hbdd
  have hψ_zero : Tendsto (fun T : ℝ ↦ ψ T / (I * (T : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun T : ℝ ↦ max M 0 / T)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [norm_div, norm_mul, norm_I, one_mul, _root_.Complex.norm_of_nonneg hT.le]
      exact div_le_div_of_nonneg_right ((hM T).trans (le_max_left M 0)) hT.le
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := max M 0)).mul tendsto_inv_atTop_zero
  have hsum : Tendsto (fun T : ℝ ↦ c + ψ T / (I * (T : ℂ))) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hψ_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hIT : I * (T : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hT.ne')
  rw [hdecomp T, add_div, mul_div_cancel_left₀ c hIT]

/-- **Asymptotic mean motion via `continuousArg`**: if
`continuousArg f t = t * γ + θ t` with `θ` uniformly bounded in absolute value on `ℝ`, then
`continuousArg f T / T → γ` as `T → +∞`. -/
theorem tendsto_continuousArg_div_atTop {f : ℝ → ℂ} {θ : ℝ → ℝ} {γ : ℝ}
    (hdecomp : ∀ t : ℝ, continuousArg f t = t * γ + θ t)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |θ t| ≤ M) :
    Tendsto (fun T : ℝ ↦ continuousArg f T / T) atTop (𝓝 γ) := by
  obtain ⟨M, hM⟩ := hbdd
  have hθ_zero : Tendsto (fun T : ℝ ↦ θ T / T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun T : ℝ ↦ max M 0 / T)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
      exact div_le_div_of_nonneg_right ((hM T).trans (le_max_left M 0)) hT.le
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := max M 0)).mul tendsto_inv_atTop_zero
  have hsum : Tendsto (fun T : ℝ ↦ γ + θ T / T) atTop (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).add hθ_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hdecomp T, add_div, mul_div_cancel_left₀ γ hT.ne']

/-- If `f : ℝ → ℂ` satisfies `f 0 = 1` and `f t = exp (I * t * c + ψ t)` for a continuous
`ψ : ℝ → ℂ`, then `continuousLog f t = I * t * c + (ψ t - ψ 0)`. -/
theorem continuousLog_eq_of_exp_linear_add {f ψ : ℝ → ℂ} {c : ℂ} (hf0 : f 0 = 1)
    (hψ : Continuous ψ) (hexp : ∀ t : ℝ, f t = exp (I * (t : ℂ) * c + ψ t)) (t : ℝ) :
    continuousLog f t = I * (t : ℂ) * c + (ψ t - ψ 0) := by
  have hψ0 : exp (ψ 0) = 1 := by simpa [hf0] using (hexp 0).symm
  have hcont : Continuous (fun s : ℝ ↦ I * (s : ℂ) * c + (ψ s - ψ 0)) := by fun_prop
  exact congrFun (continuousLog_eq_of_continuous_of_exp_eq hcont (by simp) fun s ↦ by
    rw [← add_sub_assoc, exp_sub, ← hexp s, hψ0, div_one]) t

/-- **Exponential-form asymptotic mean motion**: if `f 0 = 1` and `f t = exp (I * t * c + ψ t)`
for a continuous uniformly bounded `ψ : ℝ → ℂ`, then `continuousLog f T / (I * T) → c` as
`T → +∞`. -/
theorem tendsto_continuousLog_div_I_mul_atTop_of_exp_eq {f ψ : ℝ → ℂ} {c : ℂ} (hf0 : f 0 = 1)
    (hψ : Continuous ψ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ M)
    (hexp : ∀ t : ℝ, f t = exp (I * (t : ℂ) * c + ψ t)) :
    Tendsto (fun T : ℝ ↦ continuousLog f T / (I * (T : ℂ))) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := hbdd
  exact tendsto_continuousLog_div_I_mul_atTop (continuousLog_eq_of_exp_linear_add hf0 hψ hexp)
    ⟨M + ‖ψ 0‖, fun t ↦ (norm_sub_le (ψ t) (ψ 0)).trans (add_le_add (hM t) le_rfl)⟩

end MeanMotion

/-! ### Section 5: Winding, Branch-Cut Separation, and Disconnectedness Examples -/

section Examples

/-- `x ↦ I * x` is a distinguished logarithm of the winding character `x ↦ exp (I * x)` on `ℝ`. -/
theorem isDistinguishedLog_exp_I_mul :
    IsDistinguishedLog (fun x : ℝ ↦ exp (I * x)) (fun x : ℝ ↦ I * x) :=
  isDistinguishedLog_exp (continuous_const.mul continuous_ofReal) (by simp)

/-- The canonical `PaperLib.Complex.continuousLog` of `x ↦ exp (I * x)` is the unbounded
continuous linear lift `x ↦ I * x`. -/
theorem continuousLog_exp_I_mul :
    continuousLog (fun x : ℝ ↦ exp (I * x)) = fun x : ℝ ↦ I * x :=
  continuousLog_exp (continuous_const.mul continuous_ofReal) (by simp)

/-- Composing `x ↦ exp (I * x)` with the principal logarithm `Complex.log` fails to be a
distinguished logarithm on `ℝ` due to the branch-cut discontinuity along `(-∞, 0]`. -/
theorem not_isDistinguishedLog_clog_exp_I_mul :
    ¬ IsDistinguishedLog (fun x : ℝ ↦ exp (I * x)) (fun x : ℝ ↦ log (exp (I * x))) := by
  intro h
  have heq := congr_fun (h.eq isDistinguishedLog_exp_I_mul) (2 * Real.pi)
  have hexp : exp (I * ↑(2 * Real.pi)) = 1 := by
    have hrw : I * (↑(2 * Real.pi) : ℂ) = 2 * ↑Real.pi * I := by push_cast; ring
    rw [hrw, exp_two_pi_mul_I]
  rw [hexp, log_one] at heq
  have hne : I * (↑(2 * Real.pi) : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  exact hne heq.symm

/-- `x ↦ Complex.log (Complex.exp (I * x))` is not continuous on `ℝ`. -/
theorem not_continuous_clog_exp_I_mul :
    ¬ Continuous (fun x : ℝ ↦ log (exp (I * x))) := fun hc ↦
  not_isDistinguishedLog_clog_exp_I_mul ⟨hc, by simp, fun x ↦ exp_log (exp_ne_zero _)⟩

/-- On the discrete group `ℤ`, the constant function `1 : ℤ → ℂ` admits two distinct distinguished
logarithms `0` and `n ↦ n * (2 * π * I)`, showing that preconnectedness cannot be dropped from
`PaperLib.Complex.IsDistinguishedLog.eq`. -/
theorem exists_ne_isDistinguishedLog_int :
    ∃ ψ₁ ψ₂ : ℤ → ℂ, IsDistinguishedLog 1 ψ₁ ∧ IsDistinguishedLog 1 ψ₂ ∧ ψ₁ ≠ ψ₂ := by
  refine ⟨0, fun n : ℤ ↦ (n : ℂ) * (2 * ↑Real.pi * I), isDistinguishedLog_const_one, ?_, ?_⟩
  · refine ⟨continuous_of_discreteTopology, by simp, fun n ↦ ?_⟩
    exact exp_int_mul_two_pi_mul_I n
  · intro heq
    have h1 := congr_fun heq 1
    simp only [Pi.zero_apply, Int.cast_one, one_mul] at h1
    have hne : (2 : ℂ) * ↑Real.pi * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact hne h1.symm

example :
    ∃ f : ℝ → ℂ, HasDistinguishedLog f ∧ continuousLog f 1 ≠ log (f 1) := by
  refine ⟨fun t : ℝ ↦ exp (2 * Real.pi * I * t), hasDistinguishedLog_exp (by fun_prop) (by simp),
    ?_⟩
  have hlog : continuousLog (fun t : ℝ ↦ exp (2 * Real.pi * I * t)) =
      fun t : ℝ ↦ 2 * Real.pi * I * t :=
    continuousLog_exp (by fun_prop) (by simp)
  rw [congrFun hlog 1]
  simp

example : ¬ HasDistinguishedLog (fun t : ℝ ↦ (1 - t : ℂ)) :=
  fun hf ↦ by simpa using hf.ne_zero 1

end Examples

end PaperLib.Complex

end
