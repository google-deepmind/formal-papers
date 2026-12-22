module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Step-Initial TASEP, Directed Last-Passage Percolation, and Rost Corner-Growth Coupling

Foundations (under standard Lean axioms) for the one-dimensional totally asymmetric simple exclusion
process (TASEP) on $\mathbb{Z}$, exponential directed last-passage percolation on
$\mathbb{N}_{\ge 1}^2$, and Rost's corner-growth waiting-time coupling.

## Main declarations

- Exclusion kinematics & generator: `IsExclusionConfig`, `tasepFlux`, `rostHydrodynamicShape`,
  `rostHydrodynamicShape_antiDiag_quad`, `tasepSiteSwap`, `IsCylinderConfigFun`,
  `tasepLineGenerator`, `tasepStepInitial`, `IsRightFiniteConfig`, `tasepOriginCurrent`,
  `tasepHeightProfile`.
- Directed LPP & i.i.d.\ $\mathrm{Exp}(1)$ weights: `IsUpRightLatticePath`, `cornerUpRightPath`,
  `upRightPathWeight`, `snocUpRightPath`, `directedLastPassageTime`,
  `directedLastPassageTime_eq_sSup_upRightPath`, `measurable_directedLastPassageTime`,
  `IsIIDExpOneWeights`, `exists_isIIDExpOneWeights`.
- Rost corner-growth coupling & duality: `tasepStepPos`, `tasepCoupledCurrent`,
  `tasepCoupledTrajectory`, `le_tasepCoupledCurrent_iff_directedLastPassageTime_le`,
  `tasepOriginCurrent_tasepCoupledTrajectory`,
  `IsIIDExpOneWeights.measure_le_tasepCoupledCurrent_eq`,
  `IsIIDExpOneWeights.measureReal_le_tasepCoupledCurrent_eq`, `IsTASEPProcess`,
  `isTASEPProcess_const_zero`, `isTASEPProcess_const_one`,
  `not_isTASEPProcess_frozen_stepInitial`, `not_isTASEPProcess_jump_at_one`,
  `IsIIDExpOneWeights.hasDerivWithinAt_tasepCoupledTrajectory_zero`,
  `exists_stepInitialTASEP_lpp_originCurrent_duality`.
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Exclusion Configurations, TASEP Generator, and Step-Initial Height Profile -/

section ExclusionKinematics

/-- Predicate asserting that $\eta : \mathbb{Z} \to \mathbb{N}$ is a $\{0, 1\}$-valued
exclusion occupation configuration. -/
def IsExclusionConfig (η : ℤ → ℕ) : Prop := ∀ x : ℤ, η x = 0 ∨ η x = 1
@[simp] lemma isExclusionConfig_iff (η : ℤ → ℕ) :
    IsExclusionConfig η ↔ ∀ x : ℤ, η x = 0 ∨ η x = 1 := Iff.rfl
/-- Every site occupation of an exclusion configuration is at most $1$. -/
lemma IsExclusionConfig.le_one {η : ℤ → ℕ} (hη : IsExclusionConfig η) (x : ℤ) : η x ≤ 1 := by
  rcases hη x with h | h <;> omega
/-- The empty configuration $\eta \equiv 0$ is an exclusion configuration. -/
lemma isExclusionConfig_const_zero : IsExclusionConfig (fun _ : ℤ ↦ 0) := fun _ ↦ Or.inl rfl
/-- The fully occupied configuration $\eta \equiv 1$ is an exclusion configuration. -/
lemma isExclusionConfig_const_one : IsExclusionConfig (fun _ : ℤ ↦ 1) := fun _ ↦ Or.inr rfl
/-- The constant configuration $\eta \equiv 2$ violates single-occupancy exclusion. -/
lemma not_isExclusionConfig_const_two : ¬ IsExclusionConfig (fun _ : ℤ ↦ 2) := fun h ↦ by
  have h0 := h 0; dsimp at h0; omega

/-- Hydrodynamic TASEP particle flux $j(r) = r(1 - r)$ at density $r \in \mathbb{R}$. -/
def tasepFlux (r : ℝ) : ℝ := r * (1 - r)
lemma tasepFlux_def (r : ℝ) : tasepFlux r = r * (1 - r) := rfl
@[simp] lemma tasepFlux_zero : tasepFlux 0 = 0 := by rw [tasepFlux_def]; ring
@[simp] lemma tasepFlux_one : tasepFlux 1 = 0 := by rw [tasepFlux_def]; ring
lemma tasepFlux_half : tasepFlux (1 / 2) = 1 / 4 := by rw [tasepFlux_def]; norm_num
/-- Particle-hole symmetry $j(1 - r) = j(r)$ of the TASEP flux. -/
lemma tasepFlux_symm (r : ℝ) : tasepFlux (1 - r) = tasepFlux r := by
  rw [tasepFlux_def, tasepFlux_def]; ring
/-- Maximal current bound $j(r) \le 1/4$ for the TASEP flux. -/
lemma tasepFlux_le_quarter (r : ℝ) : tasepFlux r ≤ 1 / 4 := by
  rw [tasepFlux_def]; nlinarith [sq_nonneg (r - 1 / 2)]

/-- Rost's macroscopic corner-growth hydrodynamic shape $\Phi(x) = \frac{1 + x^2}{2}$ for
$|x| \le 1$ and $\Phi(x) = |x|$ for $|x| > 1$. -/
noncomputable def rostHydrodynamicShape (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 + x ^ 2) / 2 else |x|
lemma rostHydrodynamicShape_def (x : ℝ) :
    rostHydrodynamicShape x = if |x| ≤ 1 then (1 + x ^ 2) / 2 else |x| := rfl
@[simp] lemma rostHydrodynamicShape_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    rostHydrodynamicShape x = (1 + x ^ 2) / 2 := by simp [rostHydrodynamicShape_def, hx]
@[simp] lemma rostHydrodynamicShape_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    rostHydrodynamicShape x = |x| := by simp [rostHydrodynamicShape_def, not_le.mpr hx]
lemma rostHydrodynamicShape_zero : rostHydrodynamicShape 0 = 1 / 2 := by
  rw [rostHydrodynamicShape_of_abs_le_one (by norm_num)]; norm_num
lemma rostHydrodynamicShape_one : rostHydrodynamicShape 1 = 1 := by
  rw [rostHydrodynamicShape_of_abs_le_one (by norm_num)]; norm_num
@[simp] lemma rostHydrodynamicShape_neg (x : ℝ) :
    rostHydrodynamicShape (-x) = rostHydrodynamicShape x := by
  simp only [rostHydrodynamicShape_def, abs_neg, neg_sq]
/-- Rarefaction-fan quadratic identity $(1 - \Phi(x))^2 = \Phi(x)^2 - x^2$ for $|x| \le 1$. -/
theorem rostHydrodynamicShape_antiDiag_quad {x : ℝ} (hx : |x| ≤ 1) :
    (1 - rostHydrodynamicShape x) ^ 2 = rostHydrodynamicShape x ^ 2 - x ^ 2 := by
  rw [rostHydrodynamicShape_of_abs_le_one hx]; ring

/-- Nearest-neighbor site exchange $\eta^{x, x+1}$ swapping sites $x$ and $x + 1$. -/
def tasepSiteSwap (η : ℤ → ℕ) (x y : ℤ) : ℕ :=
  if y = x then η (x + 1) else if y = x + 1 then η x else η y
lemma tasepSiteSwap_def (η : ℤ → ℕ) (x y : ℤ) :
    tasepSiteSwap η x y = if y = x then η (x + 1) else if y = x + 1 then η x else η y := rfl
@[simp] lemma tasepSiteSwap_self (η : ℤ → ℕ) (x : ℤ) : tasepSiteSwap η x x = η (x + 1) := by
  simp [tasepSiteSwap_def]
@[simp] lemma tasepSiteSwap_add_one (η : ℤ → ℕ) (x : ℤ) : tasepSiteSwap η x (x + 1) = η x := by
  simp [tasepSiteSwap_def, show x + 1 ≠ x by omega]
@[simp] lemma tasepSiteSwap_of_ne (η : ℤ → ℕ) {x y : ℤ} (hyx : y ≠ x) (hyx1 : y ≠ x + 1) :
    tasepSiteSwap η x y = η y := by simp [tasepSiteSwap_def, hyx, hyx1]
@[simp] lemma tasepSiteSwap_tasepSiteSwap (η : ℤ → ℕ) (x : ℤ) :
    tasepSiteSwap (tasepSiteSwap η x) x = η := by
  ext y; by_cases h1 : y = x
  · subst h1; simp
  · by_cases h2 : y = x + 1
    · subst h2; simp
    · simp [h1, h2]
/-- Nearest-neighbor site exchange preserves $\{0, 1\}$-valued exclusion configurations. -/
lemma IsExclusionConfig.tasepSiteSwap {η : ℤ → ℕ} (hη : IsExclusionConfig η) (x : ℤ) :
    IsExclusionConfig (ProbabilityTheory.tasepSiteSwap η x) := fun y ↦ by
  rw [tasepSiteSwap_def]; split_ifs <;> exact hη _

/-- Predicate asserting that an observable $f : (\mathbb{Z} \to \mathbb{N}) \to \mathbb{R}$
depends only on occupation values on some finite set $S \subseteq \mathbb{Z}$. -/
def IsCylinderConfigFun (f : (ℤ → ℕ) → ℝ) : Prop :=
  ∃ S : Finset ℤ, ∀ η₁ η₂ : ℤ → ℕ, (∀ x ∈ S, η₁ x = η₂ x) → f η₁ = f η₂
@[simp] lemma isCylinderConfigFun_iff (f : (ℤ → ℕ) → ℝ) :
    IsCylinderConfigFun f ↔
      ∃ S : Finset ℤ, ∀ η₁ η₂ : ℤ → ℕ, (∀ x ∈ S, η₁ x = η₂ x) → f η₁ = f η₂ := Iff.rfl
/-- Origin occupation evaluation $\eta \mapsto (\eta(0) : \mathbb{R})$ is a cylinder observable. -/
lemma isCylinderConfigFun_eval_zero : IsCylinderConfigFun (fun η : ℤ → ℕ ↦ (η 0 : ℝ)) :=
  ⟨{0}, fun _ _ h ↦ by simp [h 0 (Finset.mem_singleton_self 0)]⟩
/-- The infinite-range tail series $\eta \mapsto \sum_{n=0}^\infty 2^{-n}\mathbf{1}_{\eta(n)=1}$
is not a local cylinder observable. -/
lemma not_isCylinderConfigFun_tailSeries :
    ¬ IsCylinderConfigFun
      (fun η : ℤ → ℕ ↦ ∑' n : ℕ, if η (n : ℤ) = 1 then ((1 / 2 : ℝ) ^ n) else 0) := by
  rintro ⟨S, hS⟩; let m : ℕ := S.sup Int.natAbs + 1
  have hm_not : (m : ℤ) ∉ S := fun hm ↦ by
    have hle := Finset.le_sup (f := Int.natAbs) hm; simp only [Int.natAbs_natCast, m] at hle; omega
  have hf := hS (fun _ ↦ 0) (fun y ↦ if y = (m : ℤ) then 1 else 0) fun x hx ↦ by
    simp [show x ≠ (m : ℤ) from fun h ↦ hm_not (h ▸ hx)]
  have h₂ : (∑' n : ℕ, if (if (n : ℤ) = (m : ℤ) then 1 else 0) = 1 then ((1 / 2 : ℝ) ^ n) else 0)
      = (1 / 2 : ℝ) ^ m := by
    rw [show (fun n : ℕ ↦ if (if (n : ℤ) = (m : ℤ) then 1 else 0) = 1
        then ((1 / 2 : ℝ) ^ n) else 0) = fun n : ℕ ↦ if n = m then ((1 / 2 : ℝ) ^ n) else 0 by
      ext n; by_cases hn : n = m <;> simp [hn], tsum_ite_eq]
  simp only [zero_ne_one, ↓reduceIte, tsum_zero, h₂] at hf
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]

/-- Full-line continuous-time TASEP Markov generator
$(\mathcal{L}_{\mathrm{TASEP}} f)(\eta) = \sum_{x \in \mathbb{Z}} \eta(x)(1 - \eta(x + 1))
(f(\eta^{x, x+1}) - f(\eta))$. -/
noncomputable def tasepLineGenerator (f : (ℤ → ℕ) → ℝ) (η : ℤ → ℕ) : ℝ :=
  ∑' x : ℤ, (η x : ℝ) * (1 - (η (x + 1) : ℝ)) * (f (tasepSiteSwap η x) - f η)
lemma tasepLineGenerator_def (f : (ℤ → ℕ) → ℝ) (η : ℤ → ℕ) :
    tasepLineGenerator f η =
      ∑' x : ℤ, (η x : ℝ) * (1 - (η (x + 1) : ℝ)) * (f (tasepSiteSwap η x) - f η) := rfl
@[simp] lemma tasepLineGenerator_const (c : ℝ) (η : ℤ → ℕ) :
    tasepLineGenerator (fun _ ↦ c) η = 0 := by simp [tasepLineGenerator_def]
@[simp] lemma tasepLineGenerator_const_zero (f : (ℤ → ℕ) → ℝ) :
    tasepLineGenerator f (fun _ ↦ 0) = 0 := by simp [tasepLineGenerator_def]
@[simp] lemma tasepLineGenerator_const_one (f : (ℤ → ℕ) → ℝ) :
    tasepLineGenerator f (fun _ ↦ 1) = 0 := by simp [tasepLineGenerator_def]
/-- On any cylinder observable $f$, the full-line TASEP generator series is finitely supported
and hence summable. -/
theorem summable_tasepLineGenerator_of_isCylinderConfigFun {f : (ℤ → ℕ) → ℝ}
    (hf : IsCylinderConfigFun f) (η : ℤ → ℕ) :
    Summable (fun x : ℤ ↦ (η x : ℝ) * (1 - (η (x + 1) : ℝ)) * (f (tasepSiteSwap η x) - f η)) := by
  classical
  rcases hf with ⟨S, hS⟩
  refine summable_of_ne_finset_zero (s := S ∪ S.image (· - 1)) fun x hx ↦ ?_
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
  simp [hS (tasepSiteSwap η x) η fun y hy ↦
    tasepSiteSwap_of_ne η (fun h ↦ hx.1 (h ▸ hy)) (fun h ↦ hx.2 y hy (by omega))]

/-- Step initial occupation configuration $\eta_0(x) = \mathbf{1}_{x \le 0}$ on $\mathbb{Z}$. -/
def tasepStepInitial (x : ℤ) : ℕ := if x ≤ 0 then 1 else 0
lemma tasepStepInitial_def (x : ℤ) : tasepStepInitial x = if x ≤ 0 then 1 else 0 := rfl
@[simp] lemma tasepStepInitial_of_le_zero {x : ℤ} (hx : x ≤ 0) : tasepStepInitial x = 1 := by
  simp [tasepStepInitial_def, hx]
@[simp] lemma tasepStepInitial_of_pos {x : ℤ} (hx : 0 < x) : tasepStepInitial x = 0 := by
  simp [tasepStepInitial_def, not_le.mpr hx]
/-- The step-initial configuration $\eta_0(x) = \mathbf{1}_{x \le 0}$ is an exclusion config. -/
lemma isExclusionConfig_tasepStepInitial : IsExclusionConfig tasepStepInitial := fun x ↦ by
  rw [tasepStepInitial_def]; split_ifs <;> simp
/-- Evaluating `tasepLineGenerator` at `tasepStepInitial` isolates the active bond $(0, 1)$. -/
theorem tasepLineGenerator_tasepStepInitial (f : (ℤ → ℕ) → ℝ) :
    tasepLineGenerator f tasepStepInitial =
      f (tasepSiteSwap tasepStepInitial 0) - f tasepStepInitial := by
  rw [tasepLineGenerator_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro x hx; rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [tasepStepInitial_of_le_zero (by omega : x + 1 ≤ 0)]
    · simp [tasepStepInitial_of_pos hgt]

/-- Predicate asserting that $\xi : \mathbb{Z} \to \mathbb{N}$ has finitely many occupied sites
on $\mathbb{Z}_{\ge 1}$, ensuring `tasepOriginCurrent` is a genuine finite sum. -/
def IsRightFiniteConfig (ξ : ℤ → ℕ) : Prop := {k : ℕ | ξ ((k : ℤ) + 1) ≠ 0}.Finite
@[simp, grind =] lemma isRightFiniteConfig_iff (ξ : ℤ → ℕ) :
    IsRightFiniteConfig ξ ↔ {k : ℕ | ξ ((k : ℤ) + 1) ≠ 0}.Finite := Iff.rfl
/-- The step-initial configuration $\mathbf{1}_{\le 0}$ has no particles on $\mathbb{Z}_{\ge 1}$. -/
lemma isRightFiniteConfig_tasepStepInitial : IsRightFiniteConfig tasepStepInitial := by
  simp [isRightFiniteConfig_iff]

/-- Integrated particle current $J(\eta) = \sum_{k \ge 0} \eta(k + 1)$ across the bond $(0, 1)$. -/
noncomputable def tasepOriginCurrent (η : ℤ → ℕ) : ℕ := ∑' k : ℕ, η ((k : ℤ) + 1)
lemma tasepOriginCurrent_def (η : ℤ → ℕ) :
    tasepOriginCurrent η = ∑' k : ℕ, η ((k : ℤ) + 1) := rfl
@[simp] lemma tasepOriginCurrent_tasepStepInitial : tasepOriginCurrent tasepStepInitial = 0 := by
  simp [tasepOriginCurrent_def]
/-- When $\eta$ vanishes outside a finite set $S$ on $\mathbb{Z}_{\ge 1}$, `tasepOriginCurrent`
reduces to the finite sum over $S$. -/
lemma tasepOriginCurrent_eq_sum_of_support_subset {η : ℤ → ℕ} {S : Finset ℕ}
    (hS : ∀ k : ℕ, k ∉ S → η ((k : ℤ) + 1) = 0) :
    tasepOriginCurrent η = ∑ k ∈ S, η ((k : ℤ) + 1) := tsum_eq_sum hS

/-- KPZ hypograph-oriented TASEP height profile $h^{\mathrm{TASEP}}(\eta) : \mathbb{Z} \to
\mathbb{Z}$, anchored at $h^{\mathrm{TASEP}}(\eta, 0) = -2 J(\eta)$ with forward increments
$h^{\mathrm{TASEP}}(\eta, x + 1) - h^{\mathrm{TASEP}}(\eta, x) = 2\eta(x + 1) - 1$, so that step
initial data satisfies $h^{\mathrm{TASEP}}(\eta_0, x) = -|x|$. -/
noncomputable def tasepHeightProfile (η : ℤ → ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x then
    -2 * (tasepOriginCurrent η : ℤ) + ∑ k ∈ range x.toNat, (2 * (η ((k : ℤ) + 1) : ℤ) - 1)
  else
    -2 * (tasepOriginCurrent η : ℤ) - ∑ k ∈ range (-x).toNat, (2 * (η (-(k : ℤ)) : ℤ) - 1)
lemma tasepHeightProfile_def (η : ℤ → ℕ) (x : ℤ) :
    tasepHeightProfile η x = if 0 ≤ x then
      -2 * (tasepOriginCurrent η : ℤ) + ∑ k ∈ range x.toNat, (2 * (η ((k : ℤ) + 1) : ℤ) - 1)
    else
      -2 * (tasepOriginCurrent η : ℤ) - ∑ k ∈ range (-x).toNat, (2 * (η (-(k : ℤ)) : ℤ) - 1) := rfl
@[simp] lemma tasepHeightProfile_zero (η : ℤ → ℕ) :
    tasepHeightProfile η 0 = -2 * (tasepOriginCurrent η : ℤ) := by simp [tasepHeightProfile_def]

@[simp] lemma tasepHeightProfile_add_one_sub (η : ℤ → ℕ) (x : ℤ) :
    tasepHeightProfile η (x + 1) - tasepHeightProfile η x = 2 * (η (x + 1) : ℤ) - 1 := by
  rw [tasepHeightProfile_def, tasepHeightProfile_def]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left (by omega : 0 ≤ x + 1), ite_eq_left hx, show (x + 1).toNat = x.toNat + 1 by
      omega, sum_range_succ, Int.toNat_of_nonneg hx]; ring
  · by_cases hx1 : 0 ≤ x + 1
    · have : x = -1 := by omega
      subst this; simp
    · rw [ite_eq_right hx1, ite_eq_right hx, show (-x).toNat = (-(x + 1)).toNat + 1 by omega,
        sum_range_succ, show -((-(x + 1)).toNat : ℤ) = x + 1 by omega]; ring

/-- Under step initial data $\eta_0(x) = \mathbf{1}_{x \le 0}$, the TASEP height profile equals
the discrete narrow wedge $h^{\mathrm{TASEP}}(\eta_0, x) = -|x|$. -/
@[simp] theorem tasepHeightProfile_tasepStepInitial (x : ℤ) :
    tasepHeightProfile tasepStepInitial x = -|x| := by
  rw [tasepHeightProfile_def, tasepOriginCurrent_tasepStepInitial]
  by_cases hx : 0 ≤ x
  · have ht : ∀ k ∈ range x.toNat, (2 * (tasepStepInitial ((k : ℤ) + 1) : ℤ) - 1) = -1 :=
      fun k _ ↦ by rw [tasepStepInitial_of_pos (by omega)]; norm_num
    rw [ite_eq_left hx, sum_congr rfl ht]; simp [Int.toNat_of_nonneg hx, abs_of_nonneg hx]
  · have ht : ∀ k ∈ range (-x).toNat, (2 * (tasepStepInitial (-(k : ℤ)) : ℤ) - 1) = 1 :=
      fun k _ ↦ by rw [tasepStepInitial_of_le_zero (by omega)]; norm_num
    rw [ite_eq_right hx, sum_congr rfl ht]
    simp [abs_of_neg (not_le.mp hx), Int.toNat_of_nonneg (by omega : 0 ≤ -x)]

end ExclusionKinematics

/-! ### 2. Exponential Directed Last-Passage Percolation -/

section DirectedLastPassagePercolation

/-- Predicate characterizing valid directed up-right lattice paths
$\pi : \mathrm{Fin}(M + N - 1) \to \mathbb{N} \times \mathbb{N}$ from $(1, 1)$ to $(M, N)$. -/
def IsUpRightLatticePath (M N : ℕ) (π : Fin (M + N - 1) → ℕ × ℕ) : Prop :=
  ∃ (hM : 1 ≤ M) (hN : 1 ≤ N),
    π ⟨0, by omega⟩ = (1, 1) ∧ π ⟨M + N - 2, by omega⟩ = (M, N) ∧
    ∀ (k : ℕ) (hk : k + 1 < M + N - 1),
      π ⟨k + 1, hk⟩ = ((π ⟨k, by omega⟩).1 + 1, (π ⟨k, by omega⟩).2) ∨
        π ⟨k + 1, hk⟩ = ((π ⟨k, by omega⟩).1, (π ⟨k, by omega⟩).2 + 1)
@[simp] lemma isUpRightLatticePath_iff (M N : ℕ) (π : Fin (M + N - 1) → ℕ × ℕ) :
    IsUpRightLatticePath M N π ↔
      ∃ (hM : 1 ≤ M) (hN : 1 ≤ N), π ⟨0, by omega⟩ = (1, 1) ∧ π ⟨M + N - 2, by omega⟩ = (M, N) ∧
        ∀ (k : ℕ) (hk : k + 1 < M + N - 1),
          π ⟨k + 1, hk⟩ = ((π ⟨k, by omega⟩).1 + 1, (π ⟨k, by omega⟩).2) ∨
            π ⟨k + 1, hk⟩ = ((π ⟨k, by omega⟩).1, (π ⟨k, by omega⟩).2 + 1) := Iff.rfl

/-- Canonical L-shaped up-right lattice path $(1, 1) \to \dots \to (M, 1) \to \dots \to (M, N)$. -/
def cornerUpRightPath (M N : ℕ) : Fin (M + N - 1) → ℕ × ℕ :=
  fun r ↦ if r.val < M - 1 then (r.val + 1, 1) else (M, r.val - (M - 1) + 1)
lemma cornerUpRightPath_def (M N : ℕ) (r : Fin (M + N - 1)) :
    cornerUpRightPath M N r =
      if r.val < M - 1 then (r.val + 1, 1) else (M, r.val - (M - 1) + 1) := rfl
/-- For all $M, N \ge 1$, `cornerUpRightPath M N` is a valid up-right lattice path. -/
theorem isUpRightLatticePath_cornerUpRightPath {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    IsUpRightLatticePath M N (cornerUpRightPath M N) := by
  refine ⟨hM, hN, ?_, by simp [cornerUpRightPath_def, show ¬ (M + N - 2 < M - 1) by omega]; omega,
    fun k hk ↦ ?_⟩
  · simp only [cornerUpRightPath_def]; split_ifs with h
    · rfl
    · exact Prod.ext (by omega) (by omega)
  · simp only [cornerUpRightPath_def]
    by_cases hk1 : k + 1 < M - 1
    · simp only [hk1, show k < M - 1 by omega, ↓reduceIte]; exact Or.inl trivial
    · by_cases hk0 : k < M - 1
      · simp only [hk1, hk0, ↓reduceIte]; left; exact Prod.ext (by omega) (by omega)
      · simp only [hk1, hk0, ↓reduceIte]; right; exact Prod.ext rfl (by omega)
/-- The constant origin path $(0, 0)$ is not a valid up-right lattice path. -/
lemma not_isUpRightLatticePath_zero (M N : ℕ) : ¬ IsUpRightLatticePath M N (fun _ ↦ (0, 0)) := by
  rintro ⟨_, _, h0, _, _⟩; simp at h0

/-- Total passage weight $\sum_{i} W_{\pi(i)}$ of a lattice path $\pi$. -/
def upRightPathWeight (W : ℕ → ℕ → ℝ) {M N : ℕ} (π : Fin (M + N - 1) → ℕ × ℕ) : ℝ :=
  ∑ i : Fin (M + N - 1), W (π i).1 (π i).2
lemma upRightPathWeight_def (W : ℕ → ℕ → ℝ) {M N : ℕ} (π : Fin (M + N - 1) → ℕ × ℕ) :
    upRightPathWeight W π = ∑ i : Fin (M + N - 1), W (π i).1 (π i).2 := rfl

/-- Appending one terminal vertex $p$ to a lattice path $\pi$. -/
def snocUpRightPath {M' N' M N : ℕ}
    (π : Fin (M' + N' - 1) → ℕ × ℕ) (p : ℕ × ℕ) : Fin (M + N - 1) → ℕ × ℕ :=
  fun r ↦ if hr : r.val < M' + N' - 1 then π ⟨r.val, hr⟩ else p
lemma snocUpRightPath_def {M' N' M N : ℕ}
    (π : Fin (M' + N' - 1) → ℕ × ℕ) (p : ℕ × ℕ) (r : Fin (M + N - 1)) :
    snocUpRightPath (M := M) (N := N) π p r =
      if hr : r.val < M' + N' - 1 then π ⟨r.val, hr⟩ else p := rfl

/-- Directed last-passage percolation time $L(M, N)$ on $\mathbb{N}_{\ge 1}^2$ by corner DP
with boundary $L(0, \cdot) = L(\cdot, 0) = 0$. -/
def directedLastPassageTime (W : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | 0 + 1, 0 + 1 => W 1 1
  | 0 + 1, n + 2 => directedLastPassageTime W 1 (n + 1) + W 1 (n + 2)
  | m + 2, 0 + 1 => directedLastPassageTime W (m + 1) 1 + W (m + 2) 1
  | m + 2, n + 2 => max (directedLastPassageTime W (m + 1) (n + 2))
      (directedLastPassageTime W (m + 2) (n + 1)) + W (m + 2) (n + 2)
@[simp] lemma directedLastPassageTime_zero_left (W : ℕ → ℕ → ℝ) (N : ℕ) :
    directedLastPassageTime W 0 N = 0 := by simp [directedLastPassageTime]
@[simp] lemma directedLastPassageTime_zero_right (W : ℕ → ℕ → ℝ) (M : ℕ) :
    directedLastPassageTime W M 0 = 0 := by cases M <;> simp [directedLastPassageTime]
@[simp] lemma directedLastPassageTime_one_one (W : ℕ → ℕ → ℝ) :
    directedLastPassageTime W 1 1 = W 1 1 := by simp [directedLastPassageTime]
@[simp] lemma directedLastPassageTime_one_succ (W : ℕ → ℕ → ℝ) (n : ℕ) :
    directedLastPassageTime W 1 (n + 2) = directedLastPassageTime W 1 (n + 1) + W 1 (n + 2) := by
  simp [directedLastPassageTime]
@[simp] lemma directedLastPassageTime_succ_one (W : ℕ → ℕ → ℝ) (m : ℕ) :
    directedLastPassageTime W (m + 2) 1 = directedLastPassageTime W (m + 1) 1 + W (m + 2) 1 := by
  simp [directedLastPassageTime]
@[simp] lemma directedLastPassageTime_succ_succ (W : ℕ → ℕ → ℝ) (m n : ℕ) :
    directedLastPassageTime W (m + 2) (n + 2) = max (directedLastPassageTime W (m + 1) (n + 2))
      (directedLastPassageTime W (m + 2) (n + 1)) + W (m + 2) (n + 2) := by
  simp [directedLastPassageTime]

/-- Bottom-row last-passage time equals the partial row sum $\sum_{k=0}^{M-1} W(k + 1, 1)$. -/
lemma directedLastPassageTime_one_right (W : ℕ → ℕ → ℝ) (M : ℕ) :
    directedLastPassageTime W M 1 = ∑ k ∈ range M, W (k + 1) 1 := by
  induction M with
  | zero => simp
  | succ m ih => rcases m with _ | m; · simp
                 · rw [directedLastPassageTime_succ_one, ih, ← sum_range_succ]

/-- Congruence of `directedLastPassageTime` under weight agreement on $\mathbb{N}_{\ge 1}^2$. -/
lemma directedLastPassageTime_congr {W₁ W₂ : ℕ → ℕ → ℝ}
    (h : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → W₁ m n = W₂ m n) :
    ∀ M N : ℕ, directedLastPassageTime W₁ M N = directedLastPassageTime W₂ M N
  | 0, _ | _ + 1, 0 => by simp
  | 1, 1 => by simp [h 1 1 le_rfl le_rfl]
  | 1, n + 2 => by simp only [directedLastPassageTime_one_succ,
      directedLastPassageTime_congr h 1 (n + 1), h 1 (n + 2) le_rfl (by omega)]
  | m + 2, 1 => by simp only [directedLastPassageTime_succ_one,
      directedLastPassageTime_congr h (m + 1) 1, h (m + 2) 1 (by omega) le_rfl]
  | m + 2, n + 2 => by simp only [directedLastPassageTime_succ_succ,
      directedLastPassageTime_congr h (m + 1) (n + 2),
      directedLastPassageTime_congr h (m + 2) (n + 1), h (m + 2) (n + 2) (by omega) (by omega)]

private lemma directedLastPassageTime_add_step_right (W : ℕ → ℕ → ℝ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    directedLastPassageTime W i j + W (i + 1) j ≤ directedLastPassageTime W (i + 1) j := by
  rcases i with _ | m; · omega
  match j with
  | 0 => omega
  | 1 => simp
  | _ + 2 =>
    simp only [directedLastPassageTime_succ_succ]; exact add_le_add_left (le_max_left _ _) _

private lemma directedLastPassageTime_add_step_up (W : ℕ → ℕ → ℝ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    directedLastPassageTime W i j + W i (j + 1) ≤ directedLastPassageTime W i (j + 1) := by
  rcases j with _ | n; · omega
  match i with
  | 0 => omega
  | 1 => simp
  | _ + 2 =>
    simp only [directedLastPassageTime_succ_succ]; exact add_le_add_left (le_max_right _ _) _

/-- Both coordinates of every vertex along a valid up-right lattice path are at least $1$. -/
lemma IsUpRightLatticePath.coords_ge_one {M N : ℕ} {π : Fin (M + N - 1) → ℕ × ℕ}
    (hπ : IsUpRightLatticePath M N π) (k : ℕ) (hk : k < M + N - 1) :
    1 ≤ (π ⟨k, hk⟩).1 ∧ 1 ≤ (π ⟨k, hk⟩).2 := by
  rcases hπ with ⟨_, _, h0, _, hstep⟩
  induction k with
  | zero => rw [h0]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hi, hj⟩ := ih (by omega)
    rcases hstep k hk with hr | hu
    · rw [hr]; exact ⟨by omega, hj⟩
    · rw [hu]; exact ⟨hi, by omega⟩

/-- Every valid up-right lattice path from $(1, 1)$ to $(M, N)$ has weight at most $L(M, N)$. -/
theorem upRightPathWeight_le_directedLastPassageTime (W : ℕ → ℕ → ℝ) {M N : ℕ}
    {π : Fin (M + N - 1) → ℕ × ℕ} (hπ : IsUpRightLatticePath M N π) :
    upRightPathWeight W π ≤ directedLastPassageTime W M N := by
  have hge := hπ.coords_ge_one; rcases hπ with ⟨hM, hN, h0, hlast, hstep⟩
  have hprefix : ∀ (k : ℕ) (hk : k < M + N - 1),
      (∑ j ∈ range (k + 1), if hj : j < M + N - 1 then W (π ⟨j, hj⟩).1 (π ⟨j, hj⟩).2 else 0) ≤
        directedLastPassageTime W (π ⟨k, hk⟩).1 (π ⟨k, hk⟩).2 := fun k ↦ by
    induction k with
    | zero => intro hk; simp [hk, h0]
    | succ k ih =>
      intro hk; rw [sum_range_succ]; simp only [hk, ↓reduceDIte]
      have hk0 : k < M + N - 1 := by omega
      have hprev := ih hk0; obtain ⟨hi, hj⟩ := hge k hk0
      rcases hstep k hk with hr | hu
      · rw [hr]; linarith [directedLastPassageTime_add_step_right W hi hj]
      · rw [hu]; linarith [directedLastPassageTime_add_step_up W hi hj]
  have htop := hprefix (M + N - 2) (by omega)
  rw [hlast, show M + N - 2 + 1 = M + N - 1 by omega] at htop
  rwa [show upRightPathWeight W π = ∑ j ∈ range (M + N - 1),
      if hj : j < M + N - 1 then W (π ⟨j, hj⟩).1 (π ⟨j, hj⟩).2 else 0 by
    rw [upRightPathWeight_def, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun r _ ↦ by simp [r.isLt]]

/-- Appending $p$ adds $W_p$ to `upRightPathWeight`. -/
lemma upRightPathWeight_snocUpRightPath {M' N' M N : ℕ}
    (hLen : (M' + N' - 1) + 1 = M + N - 1) (W : ℕ → ℕ → ℝ)
    (π : Fin (M' + N' - 1) → ℕ × ℕ) (p : ℕ × ℕ) :
    upRightPathWeight W (snocUpRightPath (M := M) (N := N) π p) =
      upRightPathWeight W π + W p.1 p.2 := by
  let g : ℕ → ℝ := fun j ↦
    if hr : j < M' + N' - 1 then W (π ⟨j, hr⟩).1 (π ⟨j, hr⟩).2 else W p.1 p.2
  have hlhs : upRightPathWeight W (snocUpRightPath (M := M) (N := N) π p) =
      ∑ r : Fin (M + N - 1), g r.val :=
    sum_congr rfl fun r _ ↦ by simp only [snocUpRightPath_def, g]; split_ifs <;> rfl
  have hrhs : upRightPathWeight W π = ∑ r : Fin (M' + N' - 1), g r.val :=
    sum_congr rfl fun r _ ↦ by simp [g, r.isLt]
  rw [hlhs, hrhs, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, ← hLen, sum_range_succ]
  simp [g]

/-- Appending one horizontal or vertical step preserves `IsUpRightLatticePath`. -/
lemma isUpRightLatticePath_snocUpRightPath {M' N' M N : ℕ}
    (hLen : (M' + N' - 1) + 1 = M + N - 1) {π : Fin (M' + N' - 1) → ℕ × ℕ}
    (hπ : IsUpRightLatticePath M' N' π)
    (hstep_end : (M, N) = (M' + 1, N') ∨ (M, N) = (M', N' + 1)) :
    IsUpRightLatticePath M N (snocUpRightPath (M := M) (N := N) π (M, N)) := by
  rcases hπ with ⟨hM', hN', h0, hlast, hstep⟩
  refine ⟨by rcases hstep_end with h | h <;> cases h <;> omega,
    by rcases hstep_end with h | h <;> cases h <;> omega,
    by simpa [snocUpRightPath_def, show 0 < M' + N' - 1 by omega] using h0,
    by simp [snocUpRightPath_def, show ¬ (M + N - 2 < M' + N' - 1) by omega], fun k hk ↦ ?_⟩
  by_cases hk1 : k + 1 < M' + N' - 1
  · simpa [snocUpRightPath_def, hk1, show k < M' + N' - 1 by omega] using hstep k hk1
  · have hk0 : k < M' + N' - 1 := by omega
    simp only [snocUpRightPath_def, hk1, hk0, ↓reduceDIte]
    rw [show (⟨k, hk0⟩ : Fin (M' + N' - 1)) = ⟨M' + N' - 2, by omega⟩ from
      Fin.ext (by dsimp; omega), hlast]
    exact hstep_end

/-- For every $M, N \ge 1$ and arbitrary real vertex weights $W$, some up-right lattice path
attains $L(M, N)$. -/
theorem exists_isUpRightLatticePath_upRightPathWeight_eq (W : ℕ → ℕ → ℝ) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∃ π : Fin (M + N - 1) → ℕ × ℕ,
      IsUpRightLatticePath M N π ∧ upRightPathWeight W π = directedLastPassageTime W M N := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hM; obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hN
  suffices h : ∀ s m n : ℕ, m + n = s →
      ∃ π : Fin ((m + 1) + (n + 1) - 1) → ℕ × ℕ, IsUpRightLatticePath (m + 1) (n + 1) π ∧
          upRightPathWeight W π = directedLastPassageTime W (m + 1) (n + 1) from
    h (m₀ + n₀) m₀ n₀ rfl
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro m n hsum; subst hsum
    rcases m with _ | m <;> rcases n with _ | n
    · exact ⟨cornerUpRightPath 1 1, isUpRightLatticePath_cornerUpRightPath le_rfl le_rfl,
        by simp [upRightPathWeight_def, cornerUpRightPath_def]⟩
    · obtain ⟨π', hπ', hw'⟩ := ih n (by omega) 0 n (Nat.zero_add n)
      exact ⟨snocUpRightPath (M := 1) (N := n + 2) π' (1, n + 2),
        isUpRightLatticePath_snocUpRightPath (by omega) hπ' (Or.inr rfl),
        by rw [upRightPathWeight_snocUpRightPath (by omega), hw']; simp⟩
    · obtain ⟨π', hπ', hw'⟩ := ih m (by omega) m 0 rfl
      exact ⟨snocUpRightPath (M := m + 2) (N := 1) π' (m + 2, 1),
        isUpRightLatticePath_snocUpRightPath (by omega) hπ' (Or.inl rfl),
        by rw [upRightPathWeight_snocUpRightPath (by omega), hw']; simp⟩
    · by_cases hcmp : directedLastPassageTime W (m + 2) (n + 1) ≤
          directedLastPassageTime W (m + 1) (n + 2)
      · obtain ⟨π', hπ', hw'⟩ := ih (m + (n + 1)) (by omega) m (n + 1) rfl
        exact ⟨snocUpRightPath (M := m + 2) (N := n + 2) π' (m + 2, n + 2),
          isUpRightLatticePath_snocUpRightPath (by omega) hπ' (Or.inl rfl),
          by rw [upRightPathWeight_snocUpRightPath (by omega), hw',
            directedLastPassageTime_succ_succ, max_eq_left hcmp]⟩
      · obtain ⟨π', hπ', hw'⟩ := ih ((m + 1) + n) (by omega) (m + 1) n rfl
        exact ⟨snocUpRightPath (M := m + 2) (N := n + 2) π' (m + 2, n + 2),
          isUpRightLatticePath_snocUpRightPath (by omega) hπ' (Or.inr rfl),
          by rw [upRightPathWeight_snocUpRightPath (by omega), hw',
            directedLastPassageTime_succ_succ, max_eq_right (le_of_not_ge hcmp)]⟩

/-- Exact variational characterization
$L(M, N) = \sup_{\pi : (1, 1) \nearrow (M, N)} \sum_{i} W_{\pi(i)}$ for all $M, N \ge 1$. -/
theorem directedLastPassageTime_eq_sSup_upRightPath (W : ℕ → ℕ → ℝ) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    directedLastPassageTime W M N =
      sSup (upRightPathWeight W '' {π : Fin (M + N - 1) → ℕ × ℕ | IsUpRightLatticePath M N π}) := by
  obtain ⟨π₀, hπ₀, hw₀⟩ := exists_isUpRightLatticePath_upRightPathWeight_eq W hM hN
  symm
  refine IsGreatest.csSup_eq ⟨⟨π₀, hπ₀, hw₀⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩; exact upRightPathWeight_le_directedLastPassageTime W hπ

/-- Under unit weights $W \equiv 1$, $L(M, N) = M + N - 1$ for all $M, N \ge 1$. -/
@[simp] theorem directedLastPassageTime_const_one {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    directedLastPassageTime (fun _ _ ↦ (1 : ℝ)) M N = ((M + N - 1 : ℕ) : ℝ) := by
  obtain ⟨π, _, hw⟩ := exists_isUpRightLatticePath_upRightPathWeight_eq (fun _ _ ↦ (1 : ℝ)) hM hN
  rw [← hw, upRightPathWeight_def]; simp

/-- Nonnegativity of $L(M, N)$ for nonnegative vertex weights $W \ge 0$. -/
theorem directedLastPassageTime_nonneg {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) (M N : ℕ) :
    0 ≤ directedLastPassageTime W M N := by
  rcases Nat.eq_zero_or_pos M with rfl | hM; · simp
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hc := isUpRightLatticePath_cornerUpRightPath hM hN
  refine (sum_nonneg fun r _ ↦
    hW _ _ (hc.coords_ge_one r.val r.isLt).1 (hc.coords_ge_one r.val r.isLt).2).trans
      (upRightPathWeight_le_directedLastPassageTime W hc)

/-- Unified dynamic-programming recurrence
$L(M, N) = \max(L(M - 1, N), L(M, N - 1)) + W(M, N)$ for $M, N \ge 1$ under $W \ge 0$. -/
theorem directedLastPassageTime_eq_max_add {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    directedLastPassageTime W M N =
      max (directedLastPassageTime W (M - 1) N) (directedLastPassageTime W M (N - 1)) + W M N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rcases m with _ | m <;> rcases n with _ | n
  · simp
  · simp only [Nat.zero_add, Nat.sub_self, Nat.add_sub_cancel, directedLastPassageTime_zero_left,
      max_eq_right (directedLastPassageTime_nonneg hW 1 (n + 1)), directedLastPassageTime_one_succ]
  · simp only [Nat.zero_add, Nat.sub_self, Nat.add_sub_cancel, directedLastPassageTime_zero_right,
      max_eq_left (directedLastPassageTime_nonneg hW (m + 1) 1), directedLastPassageTime_succ_one]
  · simp only [Nat.add_sub_cancel, directedLastPassageTime_succ_succ]

/-- Coordinate monotonicity of $L(M, N)$ under nonnegative vertex weights $W \ge 0$. -/
theorem directedLastPassageTime_mono {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {M₁ M₂ N₁ N₂ : ℕ}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    directedLastPassageTime W M₁ N₁ ≤ directedLastPassageTime W M₂ N₂ := by
  have h1 : Monotone fun m ↦ directedLastPassageTime W m N₁ := monotone_nat_of_le_succ fun m ↦ by
    rcases Nat.eq_zero_or_pos N₁ with rfl | hn; · simp
    rw [directedLastPassageTime_eq_max_add hW (M := m + 1) (N := N₁) (by omega) hn,
      Nat.add_sub_cancel]
    linarith [le_max_left (directedLastPassageTime W m N₁)
      (directedLastPassageTime W (m + 1) (N₁ - 1)), hW (m + 1) N₁ (by omega) hn]
  have h2 : Monotone fun n ↦ directedLastPassageTime W M₂ n := monotone_nat_of_le_succ fun n ↦ by
    rcases Nat.eq_zero_or_pos M₂ with rfl | hm; · simp
    rw [directedLastPassageTime_eq_max_add hW (M := M₂) (N := n + 1) hm (by omega),
      Nat.add_sub_cancel]
    linarith [le_max_right (directedLastPassageTime W (M₂ - 1) (n + 1))
      (directedLastPassageTime W M₂ n), hW M₂ (n + 1) hm (by omega)]
  exact (h1 hM).trans (h2 hN)

/-- Measurability of $L(M, N; W(\omega))$ whenever all vertex weights on $\mathbb{N}_{\ge 1}^2$
are measurable. -/
lemma measurable_directedLastPassageTime {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℕ → ℕ → ℝ}
    (hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Measurable (fun ω ↦ W ω m n)) :
    ∀ M N : ℕ, Measurable (fun ω ↦ directedLastPassageTime (W ω) M N)
  | 0, _ | _ + 1, 0 => by simp
  | 1, 1 => by simpa using hm 1 1 le_rfl le_rfl
  | 1, n + 2 => by
    simp only [directedLastPassageTime_one_succ]
    exact (measurable_directedLastPassageTime hm 1 (n + 1)).add (hm 1 (n + 2) le_rfl (by omega))
  | m + 2, 1 => by
    simp only [directedLastPassageTime_succ_one]
    exact (measurable_directedLastPassageTime hm (m + 1) 1).add (hm (m + 2) 1 (by omega) le_rfl)
  | m + 2, n + 2 => by
    simp only [directedLastPassageTime_succ_succ]
    exact ((measurable_directedLastPassageTime hm (m + 1) (n + 2)).max
      (measurable_directedLastPassageTime hm (m + 2) (n + 1))).add
      (hm (m + 2) (n + 2) (by omega) (by omega))

section IIDWeights
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate asserting that $W : \Omega \to \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is an
array of independent identically distributed $\mathrm{Exp}(1)$ vertex weights on
$\mathbb{N}_{\ge 1}^2$. -/
def IsIIDExpOneWeights (μ : Measure Ω) (W : Ω → ℕ → ℕ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → HasLaw (fun ω ↦ W ω m n) (expMeasure 1) μ) ∧
  iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ W ω (p.1 + 1) (p.2 + 1)) μ
@[simp] lemma isIIDExpOneWeights_iff (μ : Measure Ω) (W : Ω → ℕ → ℕ → ℝ) :
    IsIIDExpOneWeights μ W ↔
      IsProbabilityMeasure μ ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → HasLaw (fun ω ↦ W ω m n) (expMeasure 1) μ) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ W ω (p.1 + 1) (p.2 + 1)) μ := Iff.rfl
/-- Deterministic zero weights do not satisfy `IsIIDExpOneWeights`. -/
lemma not_isIIDExpOneWeights_zero (μ : Measure Ω) : ¬ IsIIDExpOneWeights μ (fun _ _ _ ↦ 0) := by
  rintro ⟨hprob, hlaw, -⟩; have _ : IsProbabilityMeasure μ := hprob
  have hpos := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw 1 1 le_rfl le_rfl)
  obtain ⟨_, h0⟩ := hpos.exists; exact lt_irrefl (0 : ℝ) h0

variable {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ}
/-- Almost-sure strict positivity of all vertex weights on $\mathbb{N}_{\ge 1}^2$. -/
lemma IsIIDExpOneWeights.ae_pos (hW : IsIIDExpOneWeights μ W) :
    ∀ᵐ ω ∂μ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 < W ω m n := by
  rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro n
  by_cases hmn : 1 ≤ m ∧ 1 ≤ n
  · filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hW.2.1 m n hmn.1 hmn.2)]
      with ω hω _ _ using hω
  · exact Eventually.of_forall fun _ hm hn ↦ False.elim (hmn ⟨hm, hn⟩)
/-- Marginal upper-tail probability $\mu(W_{m, n} > t) = e^{-t}$ for $t \ge 0$. -/
lemma IsIIDExpOneWeights.measure_gt_eq (hW : IsIIDExpOneWeights μ W) {t : ℝ} (ht : 0 ≤ t)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    μ {ω | t < W ω m n} = ENNReal.ofReal (Real.exp (-t)) := by
  rw [(hW.2.1 m n hm hn).measure_eq measurableSet_Ioi]
  change (expMeasure 1) (Ioi t) = _
  rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one t, ite_eq_left ht, one_mul]
/-- Marginal lower-tail probability $\mu(W_{m, n} \le t) = 1 - e^{-t}$ for $t \ge 0$. -/
lemma IsIIDExpOneWeights.measure_le_eq (hW : IsIIDExpOneWeights μ W) {t : ℝ} (ht : 0 ≤ t)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    μ {ω | W ω m n ≤ t} = ENNReal.ofReal (1 - Real.exp (-t)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [(hW.2.1 m n hm hn).measure_eq measurableSet_Iic]
  change (expMeasure 1) (Iic t) = _
  have hcdf := cdf_expMeasure_eq zero_lt_one t; rw [cdf_eq_real, Measure.real] at hcdf
  rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Iic t)), hcdf, ite_eq_left ht,
    one_mul]
/-- Exact $1 \times 1$ last-passage exponential CDF $\mathbb{P}(L(1, 1) \le t) = 1 - e^{-t}$. -/
theorem IsIIDExpOneWeights.measureReal_directedLastPassageTime_one_one_le
    (hW : IsIIDExpOneWeights μ W) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | directedLastPassageTime (W ω) 1 1 ≤ t} = 1 - Real.exp (-t) := by
  simp only [directedLastPassageTime_one_one]
  rw [Measure.real, hW.measure_le_eq ht le_rfl le_rfl,
    ENNReal.toReal_ofReal (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])]

private lemma IsIIDExpOneWeights.ae_unbounded_along (hW : IsIIDExpOneWeights μ W)
    (emb : ℕ ↪ ℕ × ℕ) (t : ℝ) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, t < W ω ((emb k).1 + 1) ((emb k).2 + 1) := by
  let M : ℝ := max t 1; have hM : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  suffices hnull : μ {ω | ∀ k : ℕ, W ω ((emb k).1 + 1) ((emb k).2 + 1) ≤ M} = 0 by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    by_contra hall; exact hω fun k ↦ le_of_not_gt fun hgt ↦ hall ⟨k, (le_max_left t 1).trans_lt hgt⟩
  have hbound : ∀ m : ℕ, μ {ω | ∀ k : ℕ, W ω ((emb k).1 + 1) ((emb k).2 + 1) ≤ M} ≤
      ENNReal.ofReal (1 - Real.exp (-M)) ^ m := fun m ↦ by
    let S : Finset (ℕ × ℕ) := (range m).map emb
    have hsub : {ω | ∀ k : ℕ, W ω ((emb k).1 + 1) ((emb k).2 + 1) ≤ M} ⊆
        ⋂ p ∈ S, {ω | W ω (p.1 + 1) (p.2 + 1) ≤ M} := fun ω hω ↦ mem_iInter₂.mpr fun p hp ↦ by
      rcases mem_map.mp hp with ⟨r, -, rfl⟩; exact hω r
    have hprod : μ (⋂ p ∈ S, {ω | W ω (p.1 + 1) (p.2 + 1) ≤ M}) =
        ∏ p ∈ S, μ {ω | W ω (p.1 + 1) (p.2 + 1) ≤ M} :=
      hW.2.2.meas_biInter (hs := fun _ _ ↦ ⟨Iic M, measurableSet_Iic, rfl⟩)
    refine (measure_mono hsub).trans (hprod.trans_le ?_)
    rw [prod_congr rfl fun p _ ↦ hW.measure_le_eq hM (by omega) (by omega),
      prod_const, card_map, card_range]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.ofReal_lt_one.mpr (by linarith [Real.exp_pos (-M)]))) hbound)
/-- Almost-sure unboundedness of diagonal $\mathrm{Exp}(1)$ weights. -/
lemma IsIIDExpOneWeights.ae_unbounded_diag (hW : IsIIDExpOneWeights μ W) (t : ℝ) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, 1 ≤ k ∧ t < W ω k k := by
  filter_upwards [hW.ae_unbounded_along ⟨fun r ↦ (r, r), fun _ _ h ↦ congrArg Prod.fst h⟩ t]
    with ω ⟨r, hr⟩ using ⟨r + 1, by omega, hr⟩
/-- Almost-sure unboundedness of first-column $\mathrm{Exp}(1)$ weights. -/
lemma IsIIDExpOneWeights.ae_unbounded_first_col (hW : IsIIDExpOneWeights μ W) (t : ℝ) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, 1 ≤ k ∧ t < W ω k 1 := by
  filter_upwards [hW.ae_unbounded_along ⟨fun r ↦ (r, 0), fun _ _ h ↦ congrArg Prod.fst h⟩ t]
    with ω ⟨r, hr⟩ using ⟨r + 1, by omega, hr⟩

private lemma IsIIDExpOneWeights.exists_measurable_mod (hW : IsIIDExpOneWeights μ W) :
    ∃ W_m : Ω → ℕ → ℕ → ℝ, (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Measurable (fun ω ↦ W_m ω m n)) ∧
      IsIIDExpOneWeights μ W_m ∧ ∀ᵐ ω ∂μ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → W_m ω m n = W ω m n := by
  let W_m : Ω → ℕ → ℕ → ℝ := fun ω m n ↦
    if h : 1 ≤ m ∧ 1 ≤ n then (hW.2.1 m n h.1 h.2).aemeasurable.mk (fun ω' ↦ W ω' m n) ω else 0
  have hae : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (fun ω ↦ W_m ω m n) =ᵐ[μ] fun ω ↦ W ω m n :=
    fun m n hm hn ↦ by
      filter_upwards [(hW.2.1 m n hm hn).aemeasurable.ae_eq_mk] with ω hω; simp [W_m, hm, hn, hω]
  refine ⟨W_m, fun m n hm hn ↦ ?_,
    ⟨hW.1, fun m n hm hn ↦ (hW.2.1 m n hm hn).congr (hae m n hm hn),
      hW.2.2.congr fun p ↦ (hae (p.1 + 1) (p.2 + 1) (by omega) (by omega)).symm⟩, ?_⟩
  · rw [show (fun ω ↦ W_m ω m n) = (hW.2.1 m n hm hn).aemeasurable.mk (fun ω' ↦ W ω' m n) by
      ext ω; simp [W_m, hm, hn]]
    exact (hW.2.1 m n hm hn).aemeasurable.measurable_mk
  · rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro n
    by_cases hmn : 1 ≤ m ∧ 1 ≤ n
    · filter_upwards [hae m n hmn.1 hmn.2] with ω hω _ _ using hω
    · exact Eventually.of_forall fun _ hm hn ↦ False.elim (hmn ⟨hm, hn⟩)
end IIDWeights

/-- Kolmogorov infinite-product existence witness for `IsIIDExpOneWeights`. -/
theorem exists_isIIDExpOneWeights :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (W : Ω → ℕ → ℕ → ℝ),
      @IsIIDExpOneWeights Ω mΩ μ W := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨(ℕ × ℕ) → ℝ, inferInstance, Measure.infinitePi (fun _ : ℕ × ℕ ↦ expMeasure 1),
    fun ω m n ↦ if 1 ≤ m ∧ 1 ≤ n then ω (m - 1, n - 1) else 0, inferInstance, ?_, ?_⟩
  · intro m n hm hn
    rw [show (fun ω : (ℕ × ℕ) → ℝ ↦ if 1 ≤ m ∧ 1 ≤ n then ω (m - 1, n - 1) else 0) =
        fun ω ↦ ω (m - 1, n - 1) by ext ω; simp [hm, hn]]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ expMeasure 1) (m - 1, n - 1)).hasLaw
  · rw [show (fun p : ℕ × ℕ ↦ fun ω : (ℕ × ℕ) → ℝ ↦
        if 1 ≤ p.1 + 1 ∧ 1 ≤ p.2 + 1 then ω (p.1 + 1 - 1, p.2 + 1 - 1) else 0) =
        fun p ω ↦ ω p by ext p ω; simp]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ × ℕ ↦ expMeasure 1)

end DirectedLastPassagePercolation

/-! ### 3. TASEP Corner-Growth Coupling, `IsTASEPProcess`, and Exact Finite-$N$ Duality -/

section CornerGrowthCoupling

/-- Step-initial TASEP position $X_n(t) = 1 - n + \#\{m \ge 1 : L(m, n) \le t\}$ of particle
$n$ coupled to corner-growth waiting times $W$. -/
noncomputable def tasepStepPos (W : ℕ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℤ :=
  1 - (n : ℤ) + (Set.ncard {m : ℕ | 1 ≤ m ∧ directedLastPassageTime W m n ≤ t} : ℤ)
lemma tasepStepPos_def (W : ℕ → ℕ → ℝ) (t : ℝ) (n : ℕ) :
    tasepStepPos W t n =
      1 - (n : ℤ) + (Set.ncard {m : ℕ | 1 ≤ m ∧ directedLastPassageTime W m n ≤ t} : ℤ) := rfl

/-- Coupled integrated TASEP origin current $J_t = \#\{n \ge 1 : L(n, n) \le t\}$. -/
noncomputable def tasepCoupledCurrent (W : ℕ → ℕ → ℝ) (t : ℝ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ directedLastPassageTime W n n ≤ t}
lemma tasepCoupledCurrent_def (W : ℕ → ℕ → ℝ) (t : ℝ) :
    tasepCoupledCurrent W t = Set.ncard {n : ℕ | 1 ≤ n ∧ directedLastPassageTime W n n ≤ t} := rfl

/-- Concrete LPP-coupled step-initial TASEP occupation trajectory $\eta_t(x) \in \{0, 1\}$. -/
noncomputable def tasepCoupledTrajectory (W : ℕ → ℕ → ℝ) (t : ℝ) (x : ℤ) : ℕ :=
  {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos W t j = y}.indicator 1 x
lemma tasepCoupledTrajectory_def (W : ℕ → ℕ → ℝ) (t : ℝ) (x : ℤ) :
    tasepCoupledTrajectory W t x =
      {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos W t j = y}.indicator 1 x := rfl
/-- Every time slice of `tasepCoupledTrajectory` is an exclusion configuration. -/
lemma isExclusionConfig_tasepCoupledTrajectory (W : ℕ → ℕ → ℝ) (t : ℝ) :
    IsExclusionConfig (tasepCoupledTrajectory W t) := fun x ↦ by
  rw [tasepCoupledTrajectory_def]
  by_cases h : x ∈ {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos W t j = y}
  · exact Or.inr (by rw [indicator_of_mem h]; rfl)
  · exact Or.inl (indicator_of_notMem h _)

private lemma le_ncard_setOf_le_iff {g : ℕ → ℝ} (hg : Monotone g) {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hfin : ∃ K : ℕ, 1 ≤ K ∧ t < g K) :
    n ≤ Set.ncard {k : ℕ | 1 ≤ k ∧ g k ≤ t} ↔ g n ≤ t := by
  obtain ⟨K, _, hK⟩ := hfin; let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ g k ≤ t}
  have hS_fin : S.Finite := (Set.finite_Icc 1 K).subset fun k hk ↦
    ⟨hk.1, le_of_not_gt fun hgt ↦ by linarith [hg (le_of_lt hgt), hk.2]⟩
  refine ⟨fun hncard ↦ by_contra fun hnt ↦ ?_, fun hle_t ↦ ?_⟩
  · have hle := Set.ncard_le_ncard (s := S) (t := Set.Icc 1 (n - 1))
      (fun k hk ↦ ⟨hk.1, le_of_not_gt fun _ ↦ hnt ((hg (by omega)).trans hk.2)⟩)
      (Set.finite_Icc 1 (n - 1))
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hle; dsimp only [S] at hle; omega
  · have hle := Set.ncard_le_ncard (s := Set.Icc 1 n) (t := S)
      (fun k hk ↦ ⟨hk.1, (hg hk.2).trans hle_t⟩) hS_fin
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hle; dsimp only [S] at hle; omega

/-- Step particle $n \ge 1$ has reached $[1, \infty)$ by time $t$ iff $L(n, n) \le t$. -/
theorem one_le_tasepStepPos_iff_directedLastPassageTime_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hfin : ∃ K : ℕ, 1 ≤ K ∧ t < directedLastPassageTime W K n) :
    (1 : ℤ) ≤ tasepStepPos W t n ↔ directedLastPassageTime W n n ≤ t := by
  rw [tasepStepPos_def]
  have h := le_ncard_setOf_le_iff (fun _ _ hab ↦ directedLastPassageTime_mono hW hab le_rfl) hn hfin
  exact ⟨fun h1 ↦ h.mp (by omega), fun h2 ↦ by have := h.mpr h2; omega⟩

/-- Exact deterministic TASEP–LPP current-to-passage duality: for nonnegative vertex weights
$W \ge 0$, $N \ge 1$, and any $t < L(K, K)$, one has $J_t \ge N \iff L(N, N) \le t$. -/
theorem le_tasepCoupledCurrent_iff_directedLastPassageTime_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hfin : ∃ K : ℕ, 1 ≤ K ∧ t < directedLastPassageTime W K K) :
    N ≤ tasepCoupledCurrent W t ↔ directedLastPassageTime W N N ≤ t :=
  le_ncard_setOf_le_iff (fun _ _ hab ↦ directedLastPassageTime_mono hW hab hab) hN hfin

/-- Before $W(1, 1)$, every particle $j \ge 1$ sits at $1 - j$. -/
lemma tasepStepPos_of_lt_first {W : ℕ → ℕ → ℝ} {t : ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) (ht : t < W 1 1) {j : ℕ} (hj : 1 ≤ j) :
    tasepStepPos W t j = 1 - (j : ℤ) := by
  have hempty : {m : ℕ | 1 ≤ m ∧ directedLastPassageTime W m j ≤ t} = ∅ := by
    ext m; simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun hm ↦ ht.trans_le (by simpa using directedLastPassageTime_mono hW hm hj)
  simp only [tasepStepPos_def, hempty, Set.ncard_empty, Nat.cast_zero, add_zero]

/-- Before $W(1, 1)$, `tasepCoupledTrajectory` coincides identically with `tasepStepInitial`. -/
theorem tasepCoupledTrajectory_of_lt_first {W : ℕ → ℕ → ℝ} {t : ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) (ht : t < W 1 1) :
    tasepCoupledTrajectory W t = tasepStepInitial := by
  ext x; rw [tasepCoupledTrajectory_def]
  by_cases hx : x ≤ 0
  · have hmem : x ∈ {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos W t j = y} :=
      ⟨(1 - x).toNat, by omega, by rw [tasepStepPos_of_lt_first hW ht (by omega)]; omega⟩
    rw [indicator_of_mem hmem, Pi.one_apply, tasepStepInitial_of_le_zero hx]
  · have hnmem : x ∉ {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos W t j = y} := by
      rintro ⟨j, hj, rfl⟩; have := tasepStepPos_of_lt_first hW ht hj; omega
    rw [indicator_of_notMem hnmem, tasepStepInitial_of_pos (not_le.mp hx)]

/-- For strictly positive waiting times, at $t = 0$ `tasepCoupledTrajectory` equals
`tasepStepInitial`. -/
@[simp] theorem tasepCoupledTrajectory_zero {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 < W m n) :
    tasepCoupledTrajectory W 0 = tasepStepInitial :=
  tasepCoupledTrajectory_of_lt_first (fun m n hm hn ↦ (hW m n hm hn).le) (hW 1 1 le_rfl le_rfl)

/-- Coupled particle positions $X_j(t)$ are strictly decreasing in $j \ge 1$. -/
theorem strictAntiOn_tasepStepPos {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {t : ℝ}
    (hfin : ∃ K : ℕ, 1 ≤ K ∧ t < directedLastPassageTime W K 1) :
    StrictAntiOn (tasepStepPos W t) (Ici 1) := by
  intro j₁ hj₁ j₂ _ hlt; obtain ⟨K, _, htK⟩ := hfin
  have hfin₁ : {m : ℕ | 1 ≤ m ∧ directedLastPassageTime W m j₁ ≤ t}.Finite :=
    (Set.finite_Icc 1 K).subset fun m hm ↦ ⟨hm.1, le_of_not_gt fun hgt ↦
      not_lt_of_ge hm.2 (htK.trans_le (directedLastPassageTime_mono hW (le_of_lt hgt) hj₁))⟩
  have hle : Set.ncard {m : ℕ | 1 ≤ m ∧ directedLastPassageTime W m j₂ ≤ t} ≤
      Set.ncard {m : ℕ | 1 ≤ m ∧ directedLastPassageTime W m j₁ ≤ t} := Set.ncard_le_ncard
    (fun m hm ↦ ⟨hm.1, (directedLastPassageTime_mono hW le_rfl hlt.le).trans hm.2⟩) hfin₁
  rw [tasepStepPos_def, tasepStepPos_def]
  have : (j₁ : ℤ) < (j₂ : ℤ) := Nat.cast_lt.mpr hlt; omega

/-- Deterministic Rost current-to-LPP identity: the integrated origin current of
`tasepCoupledTrajectory` equals `tasepCoupledCurrent`. -/
theorem tasepOriginCurrent_tasepCoupledTrajectory {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {t : ℝ}
    (hfin : ∃ K : ℕ, 1 ≤ K ∧ t < directedLastPassageTime W K 1) :
    tasepOriginCurrent (tasepCoupledTrajectory W t) = tasepCoupledCurrent W t := by
  classical
  obtain ⟨K, hK1, htK⟩ := hfin
  let S : Set ℕ := {j : ℕ | 1 ≤ j ∧ directedLastPassageTime W j j ≤ t}
  let P : Set ℕ := {k : ℕ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos W t j = (k : ℤ) + 1}
  have hS_fin : S.Finite := (Set.finite_Icc 1 K).subset fun j hj ↦ ⟨hj.1, le_of_not_gt fun hgt ↦
    not_lt_of_ge hj.2 (htK.trans_le (directedLastPassageTime_mono hW (le_of_lt hgt) hj.1))⟩
  have hanti := strictAntiOn_tasepStepPos hW ⟨K, hK1, htK⟩
  have hiff : ∀ {j : ℕ}, 1 ≤ j →
      ((1 : ℤ) ≤ tasepStepPos W t j ↔ directedLastPassageTime W j j ≤ t) := fun {j} hj ↦
    one_le_tasepStepPos_iff_directedLastPassageTime_le hW hj
      ⟨K, hK1, htK.trans_le (directedLastPassageTime_mono hW le_rfl hj)⟩
  have hbij : Set.BijOn (fun j : ℕ ↦ (tasepStepPos W t j - 1).toNat) S P :=
    ⟨fun j hj ↦ ⟨j, hj.1, by have := (hiff hj.1).mpr hj.2; dsimp only; omega⟩,
     fun j₁ hj₁ j₂ hj₂ heq ↦ hanti.injOn hj₁.1 hj₂.1 (by
       have := (hiff hj₁.1).mpr hj₁.2; have := (hiff hj₂.1).mpr hj₂.2; dsimp only at heq; omega),
     fun k ⟨j, hj1, hjk⟩ ↦ ⟨j, ⟨hj1, (hiff hj1).mp (by omega)⟩, by dsimp only; omega⟩⟩
  have hP_fin : P.Finite := (hS_fin.image _).subset hbij.surjOn
  let FP : Finset ℕ := hP_fin.toFinset
  have hterm : ∀ k : ℕ, tasepCoupledTrajectory W t ((k : ℤ) + 1) = if k ∈ FP then 1 else 0 :=
    fun k ↦ by
      rw [tasepCoupledTrajectory_def]
      by_cases hk : k ∈ P
      · rw [indicator_of_mem (show ((k : ℤ) + 1) ∈ _ from hk), Pi.one_apply,
          ite_eq_left (hP_fin.mem_toFinset.mpr hk)]
      · rw [indicator_of_notMem (show ((k : ℤ) + 1) ∉ _ from hk),
          ite_eq_right (by simpa [FP] using hk)]
  rw [tasepOriginCurrent_def, tasepCoupledCurrent_def]; simp_rw [hterm]
  rw [tsum_eq_sum (s := FP) (fun k hk ↦ ite_eq_right hk), sum_ite_mem, Finset.inter_self,
    sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset, hP_fin.coe_toFinset, hbij.ncard_eq]

private lemma weight_le_directedLastPassageTime {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    W m n ≤ directedLastPassageTime W m n := by
  rw [directedLastPassageTime_eq_max_add hW hm hn]
  linarith [le_max_left (directedLastPassageTime W (m - 1) n) (directedLastPassageTime W m (n - 1)),
    directedLastPassageTime_nonneg hW (m - 1) n]

/-- Predicate asserting that $\eta : \mathbb{R} \to \Omega \to \mathbb{Z} \to \mathbb{N}$ is a
one-dimensional continuous-time TASEP on $\{0, 1\}^{\mathbb{Z}}$ under $\mu$, satisfying the
all-time Stroock--Varadhan / Liggett integral martingale problem for `tasepLineGenerator` on
cylinder observables. -/
def IsTASEPProcess.{u} {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (η : ℝ → Ω → ℤ → ℕ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, IsExclusionConfig (η t ω)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : ℤ, AEMeasurable (fun ω ↦ η t ω x) μ) ∧
  (∀ (f : (ℤ → ℕ) → ℝ), IsCylinderConfigFun f →
    ∀ (k : ℕ) (s : Fin k → ℝ) (g : Fin k → (ℤ → ℕ) → ℝ),
      (∀ i, IsCylinderConfigFun (g i)) →
      ∀ (t₁ : ℝ), 0 ≤ t₁ → (∀ i, 0 ≤ s i ∧ s i ≤ t₁) →
        ContinuousOn (fun u ↦ ∫ ω, tasepLineGenerator f (η u ω) *
            ∏ i : Fin k, g i (η (s i) ω) ∂μ) (Ici t₁) ∧
        ∀ (t₂ : ℝ), t₁ ≤ t₂ →
          (∫ ω, (f (η t₂ ω) - f (η t₁ ω)) * ∏ i : Fin k, g i (η (s i) ω) ∂μ) =
            ∫ u in Icc t₁ t₂, ∫ ω, tasepLineGenerator f (η u ω) *
              ∏ i : Fin k, g i (η (s i) ω) ∂μ)

@[simp] lemma isTASEPProcess_iff.{u} {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (η : ℝ → Ω → ℤ → ℕ) :
    IsTASEPProcess μ η ↔
      IsProbabilityMeasure μ ∧ (∀ t : ℝ, 0 ≤ t → ∀ ω : Ω, IsExclusionConfig (η t ω)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℤ, AEMeasurable (fun ω ↦ η t ω x) μ) ∧
      (∀ (f : (ℤ → ℕ) → ℝ), IsCylinderConfigFun f →
        ∀ (k : ℕ) (s : Fin k → ℝ) (g : Fin k → (ℤ → ℕ) → ℝ),
          (∀ i, IsCylinderConfigFun (g i)) →
          ∀ (t₁ : ℝ), 0 ≤ t₁ → (∀ i, 0 ≤ s i ∧ s i ≤ t₁) →
            ContinuousOn (fun u ↦ ∫ ω, tasepLineGenerator f (η u ω) *
                ∏ i : Fin k, g i (η (s i) ω) ∂μ) (Ici t₁) ∧
            ∀ (t₂ : ℝ), t₁ ≤ t₂ →
              (∫ ω, (f (η t₂ ω) - f (η t₁ ω)) * ∏ i : Fin k, g i (η (s i) ω) ∂μ) =
                ∫ u in Icc t₁ t₂, ∫ ω, tasepLineGenerator f (η u ω) *
                  ∏ i : Fin k, g i (η (s i) ω) ∂μ) := Iff.rfl

/-- The empty configuration $\eta_t \equiv 0$ is a stationary TASEP process. -/
theorem isTASEPProcess_const_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsTASEPProcess μ (fun _ _ _ ↦ 0) :=
  ⟨inferInstance, fun _ _ _ ↦ isExclusionConfig_const_zero, fun _ _ _ ↦ aemeasurable_const,
    fun _ _ _ _ _ _ _ _ _ ↦ ⟨by simp [continuousOn_const], fun _ _ ↦ by simp⟩⟩

/-- The fully occupied configuration $\eta_t \equiv 1$ is a stationary TASEP process. -/
theorem isTASEPProcess_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsTASEPProcess μ (fun _ _ _ ↦ 1) :=
  ⟨inferInstance, fun _ _ _ ↦ isExclusionConfig_const_one, fun _ _ _ ↦ aemeasurable_const,
    fun _ _ _ _ _ _ _ _ _ ↦ ⟨by simp [continuousOn_const], fun _ _ ↦ by simp⟩⟩

/-- The frozen step configuration $\eta_t \equiv \mathbf{1}_{\le 0}$ fails `IsTASEPProcess`
because the particle at $0$ jumps into site $1$ at unit rate. -/
lemma not_isTASEPProcess_frozen_stepInitial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsTASEPProcess μ (fun _ _ ↦ tasepStepInitial) := by
  rintro ⟨hprob, _, _, hgen⟩
  let f : (ℤ → ℕ) → ℝ := fun ξ ↦ (ξ 1 : ℝ)
  have hf : IsCylinderConfigFun f := ⟨{1}, fun _ _ h ↦ by dsimp only [f]; rw [h 1 (by simp)]⟩
  have h1 : tasepLineGenerator f tasepStepInitial = 1 := by
    have hsw : tasepSiteSwap tasepStepInitial 0 1 = 1 := by
      simpa using tasepSiteSwap_add_one tasepStepInitial 0
    rw [tasepLineGenerator_tasepStepInitial]; simp [f, hsw]
  have _ : IsProbabilityMeasure μ := hprob
  have heq := (hgen f hf 0 Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0 le_rfl
    (fun i ↦ Fin.elim0 i)).2 1 zero_le_one
  simp [h1] at heq

/-- A deterministic jump process $\eta_t \equiv \mathbf{1}_{t \ge 1}$ satisfies the $t = 0$
generator equation yet fails the all-time martingale problem of `IsTASEPProcess`. -/
lemma not_isTASEPProcess_jump_at_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsTASEPProcess μ (fun t _ _ ↦ if t < 1 then 0 else 1) := by
  rintro ⟨hprob, _, _, hgen⟩
  have _ : IsProbabilityMeasure μ := hprob
  have heq := (hgen (fun ξ ↦ (ξ 0 : ℝ)) isCylinderConfigFun_eval_zero 0 Fin.elim0 Fin.elim0
    (fun i ↦ Fin.elim0 i) 0 le_rfl (fun i ↦ Fin.elim0 i)).2 2 (by norm_num)
  have hzero : ∀ u : ℝ,
      tasepLineGenerator (fun ξ ↦ (ξ 0 : ℝ)) (fun _ ↦ if u < 1 then 0 else 1) = 0 := fun u ↦ by
    by_cases hu : u < 1 <;> simp [hu]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hzero, integral_zero,
    show ¬((2 : ℝ) < 1) by norm_num, show (0 : ℝ) < 1 by norm_num, ↓reduceIte, Nat.cast_one,
    Nat.cast_zero, sub_zero, integral_const, probReal_univ, one_smul] at heq
  norm_num at heq

section ProbabilisticCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ}

/-- Exact TASEP–LPP current probability identity $\mu(J_t \ge N) = \mu(L(N, N) \le t)$ for all
$t \in \mathbb{R}$ and $N \ge 1$ under i.i.d.\ $\mathrm{Exp}(1)$ weights. -/
theorem IsIIDExpOneWeights.measure_le_tasepCoupledCurrent_eq (hW : IsIIDExpOneWeights μ W)
    (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    μ {ω | N ≤ tasepCoupledCurrent (W ω) t} = μ {ω | directedLastPassageTime (W ω) N N ≤ t} := by
  refine measure_congr ?_
  filter_upwards [hW.ae_pos, hW.ae_unbounded_diag t] with ω hpos ⟨K, hK1, htK⟩
  have hω : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W ω m n := fun m n hm hn ↦ (hpos m n hm hn).le
  exact le_tasepCoupledCurrent_iff_directedLastPassageTime_le hω hN
    ⟨K, hK1, htK.trans_le (weight_le_directedLastPassageTime hω hK1 hK1)⟩

/-- Real-valued exact TASEP–LPP current probability identity
$\mathbb{P}(J_t \ge N) = \mathbb{P}(L(N, N) \le t)$ for all $t \in \mathbb{R}$ and $N \ge 1$. -/
theorem IsIIDExpOneWeights.measureReal_le_tasepCoupledCurrent_eq (hW : IsIIDExpOneWeights μ W)
    (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    μ.real {ω | N ≤ tasepCoupledCurrent (W ω) t} =
      μ.real {ω | directedLastPassageTime (W ω) N N ≤ t} :=
  congrArg ENNReal.toReal (hW.measure_le_tasepCoupledCurrent_eq t hN)

/-- Almost-everywhere measurability of `tasepCoupledCurrent` under `IsIIDExpOneWeights`. -/
lemma IsIIDExpOneWeights.aemeasurable_tasepCoupledCurrent (hW : IsIIDExpOneWeights μ W) (t : ℝ) :
    AEMeasurable (fun ω ↦ tasepCoupledCurrent (W ω) t) μ := by
  obtain ⟨W_m, hmW_m, _, hae⟩ := hW.exists_measurable_mod
  have hge : ∀ n : ℕ, 1 ≤ n → NullMeasurableSet {ω | n ≤ tasepCoupledCurrent (W ω) t} μ := by
    intro n hn
    refine (measurable_directedLastPassageTime hmW_m n n
      (measurableSet_Iic (a := t))).nullMeasurableSet.congr ?_
    filter_upwards [hae, hW.ae_pos, hW.ae_unbounded_diag t] with ω hωeq hpos ⟨K, hK1, htK⟩
    have hω : ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → 0 ≤ W ω m k := fun m k hm hk ↦ (hpos m k hm hk).le
    change directedLastPassageTime (W_m ω) n n ≤ t ↔ _
    rw [directedLastPassageTime_congr hωeq n n]
    exact (le_tasepCoupledCurrent_iff_directedLastPassageTime_le hω hn
      ⟨K, hK1, htK.trans_le (weight_le_directedLastPassageTime hω hK1 hK1)⟩).symm
  have hsingle : ∀ m : ℕ, NullMeasurableSet ((fun ω ↦ tasepCoupledCurrent (W ω) t) ⁻¹' {m}) μ :=
    fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show (fun ω ↦ tasepCoupledCurrent (W ω) t) ⁻¹' {0} =
            {ω | 1 ≤ tasepCoupledCurrent (W ω) t}ᶜ by ext ω; simp]; exact (hge 1 le_rfl).compl
      · rw [show (fun ω ↦ tasepCoupledCurrent (W ω) t) ⁻¹' {m} =
            {ω | m ≤ tasepCoupledCurrent (W ω) t} \ {ω | m + 1 ≤ tasepCoupledCurrent (W ω) t}
            by ext ω; simp; omega]; exact (hge m hm).diff (hge (m + 1) (by omega))
  exact (show NullMeasurable (fun ω ↦ tasepCoupledCurrent (W ω) t) μ from fun s _ ↦ by
    rw [show (fun ω ↦ tasepCoupledCurrent (W ω) t) ⁻¹' s =
        ⋃ m ∈ s, (fun ω ↦ tasepCoupledCurrent (W ω) t) ⁻¹' {m} by ext ω; simp]
    exact NullMeasurableSet.biUnion (to_countable s) fun m _ ↦ hsingle m).aemeasurable

/-- Under `IsIIDExpOneWeights`, the origin current of `tasepCoupledTrajectory` has the exact
marginal law of `tasepCoupledCurrent` at every time $t \in \mathbb{R}$. -/
theorem IsIIDExpOneWeights.identDistrib_tasepOriginCurrent_tasepCoupledTrajectory
    (hW : IsIIDExpOneWeights μ W) (t : ℝ) :
    IdentDistrib (fun ω ↦ tasepOriginCurrent (tasepCoupledTrajectory (W ω) t))
      (fun ω ↦ tasepCoupledCurrent (W ω) t) μ μ := by
  have hae : (fun ω ↦ tasepCoupledCurrent (W ω) t) =ᵐ[μ]
      fun ω ↦ tasepOriginCurrent (tasepCoupledTrajectory (W ω) t) := by
    filter_upwards [hW.ae_pos, hW.ae_unbounded_first_col t] with ω hpos ⟨K, hK1, htK⟩
    have hw0 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W ω m n := fun m n hm hn ↦ (hpos m n hm hn).le
    exact (tasepOriginCurrent_tasepCoupledTrajectory hw0
      ⟨K, hK1, htK.trans_le (weight_le_directedLastPassageTime hw0 hK1 le_rfl)⟩).symm
  have hm := hW.aemeasurable_tasepCoupledCurrent t
  exact ⟨hm.congr hae, hm, (Measure.map_congr hae).symm⟩

end ProbabilisticCoupling

private def tasepGoodWeightEvent {Ω : Type*} (W : Ω → ℕ → ℕ → ℝ) : Set Ω :=
  (⋂ p : ℕ × ℕ, {ω | 0 < W ω (p.1 + 1) (p.2 + 1)}) ∩
    ⋂ M : ℕ, ⋃ k : ℕ, {ω | (M : ℝ) < W ω (k + 1) 1}

private noncomputable def tasepRegularizedWeights {Ω : Type*} (W : Ω → ℕ → ℕ → ℝ) (ω : Ω)
    (m n : ℕ) : ℝ :=
  (tasepGoodWeightEvent W).indicator (fun ω' ↦ W ω' m n) ω + (tasepGoodWeightEvent W)ᶜ.indicator 1 ω

private lemma tasepRegularizedWeights_of_mem {Ω : Type*} {W : Ω → ℕ → ℕ → ℝ} {ω : Ω}
    (hω : ω ∈ tasepGoodWeightEvent W) (m n : ℕ) : tasepRegularizedWeights W ω m n = W ω m n := by
  have hc : ω ∉ (tasepGoodWeightEvent W)ᶜ := fun hc ↦ hc hω
  rw [tasepRegularizedWeights, indicator_of_mem hω, indicator_of_notMem hc, add_zero]

private lemma tasepRegularizedWeights_pos {Ω : Type*} (W : Ω → ℕ → ℕ → ℝ) (ω : Ω) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < tasepRegularizedWeights W ω m n := by
  by_cases hω : ω ∈ tasepGoodWeightEvent W
  · rw [tasepRegularizedWeights_of_mem hω]
    simpa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn] using mem_iInter.mp hω.1 (m - 1, n - 1)
  · simp [tasepRegularizedWeights, indicator_of_notMem hω, indicator_of_mem (mem_compl hω)]

private lemma tasepRegularizedWeights_unbounded {Ω : Type*} (W : Ω → ℕ → ℕ → ℝ) (ω : Ω) (t : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ t < directedLastPassageTime (tasepRegularizedWeights W ω) K 1 := by
  let M : ℕ := ⌈max t 0⌉₊ + 1
  have htM : t < (M : ℝ) := (le_max_left t 0).trans_lt
    ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have hw0 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ tasepRegularizedWeights W ω m n := fun m n hm hn ↦
    (tasepRegularizedWeights_pos W ω hm hn).le
  by_cases hω : ω ∈ tasepGoodWeightEvent W
  · obtain ⟨k, hkM⟩ := mem_iUnion.mp (mem_iInter.mp hω.2 M)
    exact ⟨k + 1, by omega, (htM.trans hkM).trans_le
      (tasepRegularizedWeights_of_mem hω (k + 1) 1 ▸
        weight_le_directedLastPassageTime hw0 (by omega) le_rfl)⟩
  · have hterm : ∀ k ∈ range M, tasepRegularizedWeights W ω (k + 1) 1 = 1 := fun k _ ↦ by
      simp [tasepRegularizedWeights, indicator_of_notMem hω, indicator_of_mem (mem_compl hω)]
    exact ⟨M, by omega, by rw [directedLastPassageTime_one_right, sum_congr rfl hterm]; simpa⟩

private lemma tasepCoupledTrajectory_of_one_jump {w : ℕ → ℕ → ℝ} {t : ℝ}
    (hw : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 < w m n)
    (h11 : w 1 1 ≤ t) (h21 : t < w 2 1) (h12 : t < w 1 2) :
    tasepCoupledTrajectory w t = tasepSiteSwap tasepStepInitial 0 := by
  have hw0 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ w m n := fun m n hm hn ↦ (hw m n hm hn).le
  have hpos1 : tasepStepPos w t 1 = 1 := by
    have hset : {m : ℕ | 1 ≤ m ∧ directedLastPassageTime w m 1 ≤ t} = {1} := by
      ext m; simp only [mem_ofPred, mem_singleton_iff]
      refine ⟨fun ⟨hm1, hle⟩ ↦ by_contra fun hne ↦ ?_,
        fun hm ↦ ⟨by omega, by simpa [hm] using h11⟩⟩
      have h2 : w 1 1 + w 2 1 = directedLastPassageTime w 2 1 := by simp
      linarith [hw 1 1 le_rfl le_rfl, h21, h2,
        directedLastPassageTime_mono hw0 (show 2 ≤ m by omega) (le_rfl : 1 ≤ 1)]
    simp only [tasepStepPos_def, hset, Set.ncard_singleton, Nat.cast_one, sub_self, zero_add]
  have hpos_ge2 : ∀ {j : ℕ}, 2 ≤ j → tasepStepPos w t j = 1 - (j : ℤ) := fun {j} hj ↦ by
    have hset : {m : ℕ | 1 ≤ m ∧ directedLastPassageTime w m j ≤ t} = ∅ := by
      ext m; simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hm1; have h2 : w 1 1 + w 1 2 = directedLastPassageTime w 1 2 := by simp
      linarith [hw 1 1 le_rfl le_rfl, h12, h2, directedLastPassageTime_mono hw0 hm1 hj]
    simp only [tasepStepPos_def, hset, Set.ncard_empty, Nat.cast_zero, add_zero]
  have hnot_nn : ∀ y : ℤ, 0 ≤ y → y ≠ 1 →
      y ∉ {z : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos w t j = z} := fun y hy hy1 ⟨j, hj1, hjy⟩ ↦ by
    rcases eq_or_lt_of_le hj1 with rfl | hj2; · omega
    have := hpos_ge2 hj2; omega
  ext x; rw [tasepCoupledTrajectory_def]
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hmem : x ∈ {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos w t j = y} :=
      ⟨(1 - x).toNat, by omega, by rw [hpos_ge2 (by omega)]; omega⟩
    rw [indicator_of_mem hmem, Pi.one_apply, tasepSiteSwap_of_ne _ hxneg.ne (by omega),
      tasepStepInitial_of_le_zero hxneg.le]
  · rw [indicator_of_notMem (hnot_nn 0 le_rfl (by omega)), tasepSiteSwap_self, zero_add,
      tasepStepInitial_of_pos one_pos]
  · rcases eq_or_lt_of_le (by omega : 1 ≤ x) with rfl | hx2
    · have h1m : (1 : ℤ) ∈ {y : ℤ | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos w t j = y} := ⟨1, le_rfl, hpos1⟩
      rw [indicator_of_mem h1m, Pi.one_apply]
      simpa using (tasepSiteSwap_add_one tasepStepInitial 0).symm
    · rw [indicator_of_notMem (hnot_nn x hxpos.le (by omega)),
        tasepSiteSwap_of_ne _ (by omega) (by omega), tasepStepInitial_of_pos hxpos]

private def cylinderBoolConfig (S : Finset ℤ) (σ : S → Bool) (y : ℤ) : ℕ :=
  if hy : y ∈ S then (if σ ⟨y, hy⟩ then 1 else 0) else 0

private lemma exclusion_eq_sum_cylinderBoolConfig {S : Finset ℤ} {f : (ℤ → ℕ) → ℝ}
    (hS : ∀ η₁ η₂ : ℤ → ℕ, (∀ x ∈ S, η₁ x = η₂ x) → f η₁ = f η₂) {ξ : ℤ → ℕ}
    (hξ : IsExclusionConfig ξ) :
    f ξ = ∑ σ : S → Bool, f (cylinderBoolConfig S σ) *
      ∏ x : S, (if σ x then (ξ x.val : ℝ) else 1 - (ξ x.val : ℝ)) := by
  let σ₀ : S → Bool := fun x ↦ decide (ξ x.val = 1)
  rw [sum_eq_single σ₀]
  · rw [hS ξ (cylinderBoolConfig S σ₀)
        fun y hy ↦ by rcases hξ y with h | h <;> simp [cylinderBoolConfig, hy, σ₀, h],
      prod_eq_one fun x _ ↦ by rcases hξ x.val with h | h <;> simp [σ₀, h], mul_one]
  · intro σ _ hne
    obtain ⟨x, hx⟩ : ∃ x : S, σ x ≠ σ₀ x := by
      by_contra hall; exact hne (funext fun x ↦ by by_contra hx; exact hall ⟨x, hx⟩)
    have h0 : (if σ x then (ξ x.val : ℝ) else 1 - (ξ x.val : ℝ)) = 0 := by
      rcases hξ x.val with h | h <;> cases hσ : σ x <;> simp_all [σ₀]
    rw [prod_eq_zero (mem_univ x) h0, mul_zero]
  · exact fun h ↦ False.elim (h (mem_univ _))

private lemma IsCylinderConfigFun.exists_abs_le_of_isExclusionConfig {f : (ℤ → ℕ) → ℝ}
    (hf : IsCylinderConfigFun f) : ∃ B : ℝ, ∀ ξ : ℤ → ℕ, IsExclusionConfig ξ → |f ξ| ≤ B := by
  rcases hf with ⟨S, hS⟩
  refine ⟨∑ σ : S → Bool, |f (cylinderBoolConfig S σ)|, fun ξ hξ ↦ ?_⟩
  rw [exclusion_eq_sum_cylinderBoolConfig hS hξ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
  rw [abs_mul]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
  by_cases h0 : ∃ x : S, (if σ x then (ξ x.val : ℝ) else 1 - (ξ x.val : ℝ)) = 0
  · obtain ⟨x, hx⟩ := h0; rw [prod_eq_zero (mem_univ x) hx, abs_zero]; norm_num
  · rw [prod_eq_one, abs_one]; intro x _
    rcases hξ x.val with h | h <;> cases hσ : σ x <;>
      first | (simp [h]; done) | exact False.elim (h0 ⟨x, by simp [h, hσ]⟩)

private lemma tasepStepPos_eq_iff {w : ℕ → ℕ → ℝ}
    (hw : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ w m n) {t : ℝ} {j : ℕ}
    (hfin : ∃ K : ℕ, 1 ≤ K ∧ t < directedLastPassageTime w K j) (x : ℤ) :
    tasepStepPos w t j = x ↔
      if x < 1 - (j : ℤ) then False
      else if x = 1 - (j : ℤ) then t < directedLastPassageTime w 1 j
      else directedLastPassageTime w (x + (j : ℤ) - 1).toNat j ≤ t ∧
        t < directedLastPassageTime w (x + (j : ℤ)).toNat j := by
  have hmono : Monotone (fun m ↦ directedLastPassageTime w m j) :=
    fun _ _ hab ↦ directedLastPassageTime_mono hw hab le_rfl
  by_cases hlt : x < 1 - (j : ℤ)
  · simp only [hlt, ↓reduceIte, iff_false, tasepStepPos_def]; omega
  · simp only [hlt, ↓reduceIte]
    by_cases heq0 : x = 1 - (j : ℤ)
    · simp only [heq0, ↓reduceIte, tasepStepPos_def]
      have h1 := le_ncard_setOf_le_iff hmono le_rfl hfin
      exact ⟨fun h ↦ by by_contra hle; have := h1.mpr (not_lt.mp hle); omega,
        fun ht ↦ by have : ¬ 1 ≤ Set.ncard {m | 1 ≤ m ∧ directedLastPassageTime w m j ≤ t} :=
          fun h ↦ not_le_of_gt ht (h1.mp h); omega⟩
    · simp only [heq0, ↓reduceIte, tasepStepPos_def]
      have h1 := le_ncard_setOf_le_iff hmono (by omega : 1 ≤ (x + (j : ℤ) - 1).toNat) hfin
      have h2 := le_ncard_setOf_le_iff hmono (by omega : 1 ≤ (x + (j : ℤ)).toNat) hfin
      refine ⟨fun h ↦ ⟨h1.mp (by omega), by by_contra hle; have := h2.mpr (not_lt.mp hle); omega⟩,
        fun ⟨ha, hb⟩ ↦ ?_⟩
      have := h1.mpr ha
      have : ¬ (x + (j : ℤ)).toNat ≤ Set.ncard {m | 1 ≤ m ∧ directedLastPassageTime w m j ≤ t} :=
        fun h ↦ not_le_of_gt hb (h2.mp h)
      omega

private lemma hasDerivWithinAt_of_exp_one_jump_bound {G : ℝ → ℝ} {Δ C : ℝ}
    (hbnd : ∀ {t : ℝ}, 0 < t →
      |G t - G 0 - (1 - Real.exp (-t)) * Real.exp (-2 * t) * Δ| ≤ C * (1 - Real.exp (-t)) ^ 2) :
    HasDerivWithinAt G Δ (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp.const_sub 1
  have hd_main : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) * Real.exp (-2 * t) * Δ) Δ 0 := by
    simpa [neg_mul] using (hd_sub.mul ((((hasDerivAt_id (0 : ℝ)).const_mul 2).neg).exp)).mul_const Δ
  have hd_err : HasDerivAt (fun t : ℝ ↦ C * (1 - Real.exp (-t)) ^ 2) 0 0 := by
    simpa using (hd_sub.pow 2).const_mul C
  have hs1 := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp
    ((hd_main.sub hd_err).hasDerivWithinAt (s := Ici 0)))
  have hs2 := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp
    ((hd_main.add hd_err).hasDerivWithinAt (s := Ici 0)))
  intro ε hε; obtain ⟨δ₁, hδ₁, H₁⟩ := hs1 ε hε; obtain ⟨δ₂, hδ₂, H₂⟩ := hs2 ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  have h1 := H₁ ht (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 := H₂ ht (lt_of_lt_of_le hdist (min_le_right _ _))
  simp only [slope_def_field, sub_self, sub_zero, add_zero, neg_zero, Real.exp_zero, sq, mul_zero,
    zero_mul, Real.dist_eq, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
  have hdiff := abs_le.mp (hbnd ht_pos)
  have hd1 := div_le_div_of_nonneg_right (show ((1 - Real.exp (-t)) * Real.exp (-2 * t) * Δ -
      C * ((1 - Real.exp (-t)) * (1 - Real.exp (-t)))) ≤ G t - G 0 by
        linarith [sq (1 - Real.exp (-t))]) ht_pos.le
  have hd2 := div_le_div_of_nonneg_right (show G t - G 0 ≤ ((1 - Real.exp (-t)) *
      Real.exp (-2 * t) * Δ + C * ((1 - Real.exp (-t)) * (1 - Real.exp (-t)))) by
        linarith [sq (1 - Real.exp (-t))]) ht_pos.le
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩

section GeneratorCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ}

private lemma IsIIDExpOneWeights.ae_mem_goodWeightEvent (hW : IsIIDExpOneWeights μ W) :
    tasepGoodWeightEvent W ∈ ae μ := by
  have h1 : ∀ᵐ ω ∂μ, ∀ p : ℕ × ℕ, 0 < W ω (p.1 + 1) (p.2 + 1) := ae_all_iff.mpr fun p ↦ by
    filter_upwards [hW.ae_pos] with ω hω using hω (p.1 + 1) (p.2 + 1) (by omega) (by omega)
  have h2 : ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ k : ℕ, (M : ℝ) < W ω (k + 1) 1 := ae_all_iff.mpr fun M ↦ by
    filter_upwards [hW.ae_unbounded_first_col M] with ω ⟨k, hk1, hkM⟩
    exact ⟨k - 1, by simpa [Nat.sub_add_cancel hk1] using hkM⟩
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨mem_iInter.mpr hω1, mem_iInter.mpr fun M ↦ mem_iUnion.mpr (hω2 M)⟩

private lemma IsIIDExpOneWeights.tasepRegularized (hW : IsIIDExpOneWeights μ W) :
    IsIIDExpOneWeights μ (tasepRegularizedWeights W) := by
  have hae : ∀ m n : ℕ, (fun ω ↦ tasepRegularizedWeights W ω m n) =ᵐ[μ] fun ω ↦ W ω m n :=
    fun m n ↦ by filter_upwards [hW.ae_mem_goodWeightEvent] with ω hω using
      tasepRegularizedWeights_of_mem hω m n
  exact ⟨hW.1, fun m n hm hn ↦ (hW.2.1 m n hm hn).congr (hae m n),
    hW.2.2.congr fun p ↦ (hae (p.1 + 1) (p.2 + 1)).symm⟩

private lemma measurable_tasepRegularizedWeights
    (hmW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Measurable (fun ω ↦ W ω m n))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Measurable (fun ω ↦ tasepRegularizedWeights W ω m n) := by
  have hG : MeasurableSet (tasepGoodWeightEvent W) := MeasurableSet.inter
    (MeasurableSet.iInter fun p : ℕ × ℕ ↦
      (hmW (p.1 + 1) (p.2 + 1) (by omega) (by omega)) measurableSet_Ioi)
    (MeasurableSet.iInter fun M : ℕ ↦ MeasurableSet.iUnion fun k : ℕ ↦
      (hmW (k + 1) 1 (by omega) le_rfl) measurableSet_Ioi)
  exact ((hmW m n hm hn).indicator hG).add (measurable_const.indicator hG.compl)

private lemma IsCylinderConfigFun.aemeasurable_comp_isExclusionConfig {f : (ℤ → ℕ) → ℝ}
    (hf : IsCylinderConfigFun f) {ξ : Ω → ℤ → ℕ} (hξ : ∀ ω, IsExclusionConfig (ξ ω))
    (hm : ∀ x : ℤ, AEMeasurable (fun ω ↦ ξ ω x) μ) : AEMeasurable (fun ω ↦ f (ξ ω)) μ := by
  rcases hf with ⟨S, hS⟩
  rw [show (fun ω ↦ f (ξ ω)) = fun ω ↦ ∑ σ : S → Bool, f (cylinderBoolConfig S σ) *
      ∏ x : S, (if σ x then (ξ ω x.val : ℝ) else 1 - (ξ ω x.val : ℝ)) from
    funext fun ω ↦ exclusion_eq_sum_cylinderBoolConfig hS (hξ ω)]
  refine aemeasurable_fun_sum _ fun σ _ ↦ (aemeasurable_fun_prod _ fun x _ ↦ ?_).const_mul _
  have hmx : AEMeasurable (fun ω ↦ (ξ ω x.val : ℝ)) μ :=
    measurable_from_top.comp_aemeasurable (hm x.val)
  cases σ x
  · exact aemeasurable_const.sub hmx
  · exact hmx

private lemma measurable_tasepCoupledTrajectory_of_measurable
    (hmW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Measurable (fun ω ↦ W ω m n)) (t : ℝ) (x : ℤ) :
    Measurable (fun ω ↦ tasepCoupledTrajectory (tasepRegularizedWeights W ω) t x) := by
  let W' := tasepRegularizedWeights W
  have hmL := measurable_directedLastPassageTime fun m n hm hn ↦
    measurable_tasepRegularizedWeights hmW hm hn
  have hocc : MeasurableSet {ω | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos (W' ω) t j = x} := by
    have heq : {ω | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos (W' ω) t j = x} =
        ⋃ j : {j : ℕ // 1 ≤ j}, if x < 1 - (j.val : ℤ) then ∅
          else if x = 1 - (j.val : ℤ) then {ω | t < directedLastPassageTime (W' ω) 1 j.val}
          else {ω | directedLastPassageTime (W' ω) (x + (j.val : ℤ) - 1).toNat j.val ≤ t} ∩
            {ω | t < directedLastPassageTime (W' ω) (x + (j.val : ℤ)).toNat j.val} := by
      ext ω; simp only [mem_ofPred, mem_iUnion, Subtype.exists, exists_prop]
      have hw0 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 0 ≤ W' ω a b := fun a b ha hb ↦
        (tasepRegularizedWeights_pos W ω ha hb).le
      obtain ⟨K, hK1, htK⟩ := tasepRegularizedWeights_unbounded W ω t
      refine exists_congr fun j ↦ and_congr_right fun hj1 ↦ ?_
      rw [tasepStepPos_eq_iff hw0
        ⟨K, hK1, htK.trans_le (directedLastPassageTime_mono hw0 le_rfl hj1)⟩ x]
      split_ifs <;> simp
    rw [heq]; refine MeasurableSet.iUnion fun j ↦ ?_; split_ifs
    · exact MeasurableSet.empty
    · exact hmL 1 j.val measurableSet_Ioi
    · exact (hmL _ j.val measurableSet_Iic).inter (hmL _ j.val measurableSet_Ioi)
  rw [show (fun ω ↦ tasepCoupledTrajectory (W' ω) t x) =
      {ω | ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos (W' ω) t j = x}.indicator 1 by
    ext ω; rw [tasepCoupledTrajectory_def]
    by_cases h : ∃ j : ℕ, 1 ≤ j ∧ tasepStepPos (W' ω) t j = x
    · rw [indicator_of_mem (show x ∈ _ from h), indicator_of_mem (show ω ∈ _ from h)]; rfl
    · rw [indicator_of_notMem (show x ∉ _ from h), indicator_of_notMem (show ω ∉ _ from h)]]
  exact measurable_const.indicator hocc

private lemma IsIIDExpOneWeights.measureReal_oneJumpEvent (hW : IsIIDExpOneWeights μ W)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | W ω 1 1 ≤ t ∧ t < W ω 2 1 ∧ t < W ω 1 2} =
      (1 - Real.exp (-t)) * Real.exp (-2 * t) := by
  let S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}
  let A : ℕ × ℕ → Set ℝ := fun p ↦ if p = (0, 0) then Iic t else Ioi t
  have hsub : {ω | W ω 1 1 ≤ t ∧ t < W ω 2 1 ∧ t < W ω 1 2} =
      ⋂ p ∈ S, {ω | W ω (p.1 + 1) (p.2 + 1) ∈ A p} := by ext ω; simp [S, A]
  have hprod : μ (⋂ p ∈ S, {ω | W ω (p.1 + 1) (p.2 + 1) ∈ A p}) =
      ∏ p ∈ S, μ {ω | W ω (p.1 + 1) (p.2 + 1) ∈ A p} :=
    hW.2.2.meas_biInter fun p _ ↦ ⟨A p, by dsimp only [A]; split_ifs <;>
      first | exact measurableSet_Iic | exact measurableSet_Ioi, rfl⟩
  rw [Measure.real, hsub, hprod, prod_insert (by decide), prod_insert (by decide),
    Finset.prod_singleton]
  simp only [A, ↓reduceIte, Prod.mk.injEq, one_ne_zero, and_true, and_false]
  change (μ {ω | W ω 1 1 ≤ t} * (μ {ω | t < W ω 2 1} * μ {ω | t < W ω 1 2})).toReal = _
  have hexp0 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  rw [hW.measure_le_eq ht le_rfl le_rfl, hW.measure_gt_eq ht (by omega) le_rfl,
    hW.measure_gt_eq ht le_rfl (by omega), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul hexp0, ENNReal.toReal_ofReal (by positivity), ← Real.exp_add]
  ring_nf

private lemma IsIIDExpOneWeights.measureReal_multiJumpEvent_le (hW : IsIIDExpOneWeights μ W)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real ({ω | t < W ω 1 1} ∪ {ω | W ω 1 1 ≤ t ∧ t < W ω 2 1 ∧ t < W ω 1 2})ᶜ ≤
      2 * (1 - Real.exp (-t)) ^ 2 := by
  have hp_pair : ∀ q : ℕ × ℕ, (0, 0) ≠ q →
      μ ({ω | W ω 1 1 ≤ t} ∩ {ω | W ω (q.1 + 1) (q.2 + 1) ≤ t}) =
        ENNReal.ofReal ((1 - Real.exp (-t)) ^ 2) := fun q hne ↦ by
    let S₂ : Finset (ℕ × ℕ) := {(0, 0), q}
    have hsub : {ω | W ω 1 1 ≤ t} ∩ {ω | W ω (q.1 + 1) (q.2 + 1) ≤ t} =
        ⋂ p ∈ S₂, {ω | W ω (p.1 + 1) (p.2 + 1) ≤ t} := by ext ω; simp [S₂]
    have hprod : μ (⋂ p ∈ S₂, {ω | W ω (p.1 + 1) (p.2 + 1) ≤ t}) =
        ∏ p ∈ S₂, μ {ω | W ω (p.1 + 1) (p.2 + 1) ≤ t} :=
      hW.2.2.meas_biInter (hs := fun _ _ ↦ ⟨Iic t, measurableSet_Iic, rfl⟩)
    rw [hsub, hprod, prod_pair hne, hW.measure_le_eq ht le_rfl le_rfl,
      hW.measure_le_eq ht (by omega) (by omega),
      ← ENNReal.ofReal_mul (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]), sq]
  have hcov : ({ω | t < W ω 1 1} ∪ {ω | W ω 1 1 ≤ t ∧ t < W ω 2 1 ∧ t < W ω 1 2})ᶜ ⊆
      ({ω | W ω 1 1 ≤ t} ∩ {ω | W ω 2 1 ≤ t}) ∪
      ({ω | W ω 1 1 ≤ t} ∩ {ω | W ω 1 2 ≤ t}) := fun ω hω ↦ by
    simp only [mem_compl_iff, Set.mem_union, mem_ofPred, not_or, not_lt] at hω
    by_cases h21 : W ω 2 1 ≤ t
    · exact Or.inl ⟨hω.1, h21⟩
    · exact Or.inr ⟨hω.1, le_of_not_gt fun hgt ↦ hω.2 ⟨hω.1, not_le.mp h21, hgt⟩⟩
  have hle_enn : μ ({ω | t < W ω 1 1} ∪ {ω | W ω 1 1 ≤ t ∧ t < W ω 2 1 ∧ t < W ω 1 2})ᶜ ≤
      ENNReal.ofReal (2 * (1 - Real.exp (-t)) ^ 2) :=
    (measure_mono hcov).trans ((measure_union_le _ _).trans <| by
      rw [hp_pair (1, 0) (by decide), hp_pair (0, 1) (by decide),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl))
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma IsIIDExpOneWeights.abs_integral_coupled_sub_le_of_measurable
    (hW : IsIIDExpOneWeights μ W)
    (hmW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Measurable (fun ω ↦ W ω m n))
    {f : (ℤ → ℕ) → ℝ} (hf : IsCylinderConfigFun f)
    {B : ℝ} (hbnd : ∀ ξ : ℤ → ℕ, IsExclusionConfig ξ → |f ξ| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    |(∫ ω, f (tasepCoupledTrajectory (tasepRegularizedWeights W ω) t) ∂μ) -
        (∫ ω, f (tasepCoupledTrajectory (tasepRegularizedWeights W ω) 0) ∂μ) -
        (1 - Real.exp (-t)) * Real.exp (-2 * t) *
          (f (tasepSiteSwap tasepStepInitial 0) - f tasepStepInitial)| ≤
      4 * B * (1 - Real.exp (-t)) ^ 2 := by
  let W' := tasepRegularizedWeights W; have hW' : IsIIDExpOneWeights μ W' := hW.tasepRegularized
  have _ : IsProbabilityMeasure μ := hW'.1
  let η : ℝ → Ω → ℤ → ℕ := fun s ω ↦ tasepCoupledTrajectory (W' ω) s
  have h0_all : ∀ ω : Ω, η 0 ω = tasepStepInitial := fun ω ↦
    tasepCoupledTrajectory_zero (fun m n hm hn ↦ tasepRegularizedWeights_pos W ω hm hn)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hbnd _ isExclusionConfig_tasepStepInitial)
  have hint : ∀ s : ℝ, Integrable (fun ω ↦ f (η s ω)) μ := fun s ↦ Integrable.of_bound
    (hf.aemeasurable_comp_isExclusionConfig
      (fun ω ↦ isExclusionConfig_tasepCoupledTrajectory (W' ω) s)
      (fun x ↦ (measurable_tasepCoupledTrajectory_of_measurable hmW s x).aemeasurable)
      ).aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ hbnd _ (isExclusionConfig_tasepCoupledTrajectory (W' ω) s))
  let Δ : ℝ := f (tasepSiteSwap tasepStepInitial 0) - f tasepStepInitial
  let E₀ : Set Ω := {ω | t < W' ω 1 1}
  let E₁ : Set Ω := {ω | W' ω 1 1 ≤ t ∧ t < W' ω 2 1 ∧ t < W' ω 1 2}
  let E₂ : Set Ω := (E₀ ∪ E₁)ᶜ
  have hE₀ : MeasurableSet E₀ :=
    (measurable_tasepRegularizedWeights hmW le_rfl le_rfl) measurableSet_Ioi
  have hE₁ : MeasurableSet E₁ :=
    ((measurable_tasepRegularizedWeights hmW le_rfl le_rfl) measurableSet_Iic).inter
      (((measurable_tasepRegularizedWeights hmW (by omega) le_rfl) measurableSet_Ioi).inter
        ((measurable_tasepRegularizedWeights hmW le_rfl (by omega)) measurableSet_Ioi))
  have hE₂ : MeasurableSet E₂ := (hE₀.union hE₁).compl
  have hpt : ∀ ω, f (η t ω) - f (η 0 ω) =
      E₁.indicator (fun _ ↦ Δ) ω + E₂.indicator (fun ω ↦ f (η t ω) - f tasepStepInitial) ω := by
    intro ω; simp only [h0_all]; dsimp only [η]
    by_cases h0 : ω ∈ E₀
    · rw [indicator_of_notMem (fun h : ω ∈ E₁ ↦ not_lt_of_ge h.1 h0),
        indicator_of_notMem (fun h : ω ∈ E₂ ↦ h (Or.inl h0)), add_zero,
        tasepCoupledTrajectory_of_lt_first
          (fun m n hm hn ↦ (tasepRegularizedWeights_pos W ω hm hn).le) h0, sub_self]
    · by_cases h1 : ω ∈ E₁
      · rw [indicator_of_mem h1, indicator_of_notMem (fun h : ω ∈ E₂ ↦ h (Or.inr h1)), add_zero,
          tasepCoupledTrajectory_of_one_jump
            (fun m n hm hn ↦ tasepRegularizedWeights_pos W ω hm hn) h1.1 h1.2.1 h1.2.2]
      · rw [indicator_of_notMem h1, indicator_of_mem (show ω ∈ E₂ from fun h ↦ h.elim h0 h1),
          zero_add]
  have hint_diff : Integrable (fun ω ↦ f (η t ω) - f tasepStepInitial) μ :=
    (hint t).sub (integrable_const _)
  have hint_eq : (∫ ω, f (η t ω) ∂μ) - (∫ ω, f (η 0 ω) ∂μ) =
      μ.real E₁ * Δ + ∫ ω in E₂, (f (η t ω) - f tasepStepInitial) ∂μ := by
    rw [← integral_sub (hint t) (hint 0)]; simp_rw [hpt]
    rw [integral_add ((integrable_const Δ).indicator hE₁) (hint_diff.indicator hE₂),
      integral_indicator hE₁, integral_indicator hE₂, setIntegral_const, smul_eq_mul]
  have hmE₂ := hW'.measureReal_multiJumpEvent_le ht
  rw [hint_eq, hW'.measureReal_oneJumpEvent ht, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ E₂) (C := 2 * B) fun ω _ ↦
    ?_).trans (by linarith [mul_le_mul_of_nonneg_left hmE₂ (by positivity : 0 ≤ 2 * B)])
  rw [Real.norm_eq_abs]; dsimp only [η]
  have h1 := hbnd _ (isExclusionConfig_tasepCoupledTrajectory (W' ω) t)
  have h2 := hbnd _ isExclusionConfig_tasepStepInitial
  exact (abs_sub _ _).trans (by linarith)

/-- For any i.i.d.\ $\mathrm{Exp}(1)$ weight array $W$, the coupled trajectory
`tasepCoupledTrajectory (W ω) t` has exact initial Kolmogorov generator derivative
`tasepLineGenerator f` at $t = 0$ on every cylinder observable $f$. -/
theorem IsIIDExpOneWeights.hasDerivWithinAt_tasepCoupledTrajectory_zero
    (hW : IsIIDExpOneWeights μ W) {f : (ℤ → ℕ) → ℝ} (hf : IsCylinderConfigFun f) :
    HasDerivWithinAt (fun t ↦ ∫ ω, f (tasepCoupledTrajectory (W ω) t) ∂μ)
      (∫ ω, tasepLineGenerator f (tasepCoupledTrajectory (W ω) 0) ∂μ) (Ici 0) 0 := by
  obtain ⟨W_m, hmW_m, hW_m, hae_all⟩ := hW.exists_measurable_mod
  have hae_traj : ∀ s : ℝ,
      (fun ω ↦ tasepCoupledTrajectory (tasepRegularizedWeights W_m ω) s) =ᵐ[μ]
      fun ω ↦ tasepCoupledTrajectory (W ω) s := fun s ↦ by
    filter_upwards [hae_all, hW_m.ae_mem_goodWeightEvent] with ω hω hG
    have hreg : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → tasepRegularizedWeights W_m ω m n = W ω m n :=
      fun m n hm hn ↦ (tasepRegularizedWeights_of_mem hG m n).trans (hω m n hm hn)
    have hpos_eq : ∀ j : ℕ, tasepStepPos (tasepRegularizedWeights W_m ω) s j =
        tasepStepPos (W ω) s j := fun j ↦ by
      simp only [tasepStepPos_def]
      rw [show {m : ℕ | 1 ≤ m ∧ directedLastPassageTime (tasepRegularizedWeights W_m ω) m j ≤ s} =
        {m : ℕ | 1 ≤ m ∧ directedLastPassageTime (W ω) m j ≤ s} by
          ext m; simp only [mem_ofPred, directedLastPassageTime_congr hreg]]
    ext x; simp only [tasepCoupledTrajectory_def, hpos_eq]
  have _ : IsProbabilityMeasure μ := hW.1
  have hgen0 : (∫ ω, tasepLineGenerator f (tasepCoupledTrajectory (W ω) 0) ∂μ) =
      f (tasepSiteSwap tasepStepInitial 0) - f tasepStepInitial := by
    have h0 : (fun ω ↦ tasepLineGenerator f (tasepCoupledTrajectory (W ω) 0)) =ᵐ[μ]
        fun _ ↦ f (tasepSiteSwap tasepStepInitial 0) - f tasepStepInitial := by
      filter_upwards [hW.ae_pos] with ω hpos
      rw [tasepCoupledTrajectory_zero hpos, tasepLineGenerator_tasepStepInitial]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  obtain ⟨B, hbnd⟩ := hf.exists_abs_le_of_isExclusionConfig; rw [hgen0]
  refine hasDerivWithinAt_of_exp_one_jump_bound (C := 4 * B) fun {t} ht ↦ ?_
  rw [integral_congr_ae ((hae_traj t).symm.mono fun ω hω ↦ congrArg f hω),
    integral_congr_ae ((hae_traj 0).symm.mono fun ω hω ↦ congrArg f hω)]
  exact hW_m.abs_integral_coupled_sub_le_of_measurable hmW_m hf hbnd ht.le

end GeneratorCoupling

/-- Unified (under standard Lean axioms) realization coupling a step-initial exclusion trajectory
$\eta$ to i.i.d.\ $\mathrm{Exp}(1)$ last-passage percolation weights with initial narrow-wedge
height profile $h(\eta_0, x) = -|x|$, initial Kolmogorov generator derivative at $t = 0$, and exact
origin-current duality $\mathbb{P}(J_t \ge N) = \mathbb{P}(L(N, N) \le t)$ for all
$t \in \mathbb{R}$ and $N \ge 1$. -/
theorem exists_stepInitialTASEP_lpp_originCurrent_duality :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (η : ℝ → Ω → ℤ → ℕ) (W : Ω → ℕ → ℕ → ℝ),
      @IsIIDExpOneWeights Ω mΩ μ W ∧ (∀ (t : ℝ) (ω : Ω), IsExclusionConfig (η t ω)) ∧
      (∀ ω : Ω, η 0 ω = tasepStepInitial) ∧
      (∀ (ω : Ω) (x : ℤ), tasepHeightProfile (η 0 ω) x = -|x|) ∧
      (∀ f : (ℤ → ℕ) → ℝ, IsCylinderConfigFun f →
        HasDerivWithinAt (fun t ↦ ∫ ω, f (η t ω) ∂μ)
          (∫ ω, tasepLineGenerator f (η 0 ω) ∂μ) (Ici 0) 0) ∧
      ∀ (t : ℝ) {N : ℕ}, 1 ≤ N →
        μ {ω | N ≤ tasepOriginCurrent (η t ω)} =
          μ {ω | directedLastPassageTime (W ω) N N ≤ t} := by
  obtain ⟨Ω, mΩ, μ, W₀, hW₀⟩ := exists_isIIDExpOneWeights
  have hW : @IsIIDExpOneWeights Ω mΩ μ (tasepRegularizedWeights W₀) :=
    @IsIIDExpOneWeights.tasepRegularized Ω mΩ μ W₀ hW₀
  have h0 : ∀ ω : Ω, tasepCoupledTrajectory (tasepRegularizedWeights W₀ ω) 0 = tasepStepInitial :=
    fun ω ↦ tasepCoupledTrajectory_zero fun _ _ hm hn ↦ tasepRegularizedWeights_pos W₀ ω hm hn
  have hcur : ∀ (t : ℝ) (ω : Ω),
      tasepOriginCurrent (tasepCoupledTrajectory (tasepRegularizedWeights W₀ ω) t) =
        tasepCoupledCurrent (tasepRegularizedWeights W₀ ω) t := fun t ω ↦
    tasepOriginCurrent_tasepCoupledTrajectory
      (fun _ _ hm hn ↦ (tasepRegularizedWeights_pos W₀ ω hm hn).le)
      (tasepRegularizedWeights_unbounded W₀ ω t)
  refine ⟨Ω, mΩ, μ, fun t ω ↦ tasepCoupledTrajectory (tasepRegularizedWeights W₀ ω) t,
    tasepRegularizedWeights W₀, hW, fun t ω ↦ isExclusionConfig_tasepCoupledTrajectory _ t, h0,
    fun ω x ↦ by dsimp only; rw [h0 ω, tasepHeightProfile_tasepStepInitial],
    fun f hf ↦ @IsIIDExpOneWeights.hasDerivWithinAt_tasepCoupledTrajectory_zero Ω mΩ μ _ hW f hf,
    fun t {N} hN ↦ ?_⟩
  simp_rw [hcur]; exact @IsIIDExpOneWeights.measure_le_tasepCoupledCurrent_eq Ω mΩ μ _ hW t N hN

end CornerGrowthCoupling

end ProbabilityTheory
