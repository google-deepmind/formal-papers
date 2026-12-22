module

public import PaperLib.Analysis.NormedSpace.PowerSmoothness
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.ModulusOfConvexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Modulus $p$-Convexity, Lindenstrauss Power Duality, and $L^p$ Spaces

This module develops modulus $p$-convexity (`NormedSpace.IsPowerConvexWith` and
`NormedSpace.IsPowerConvex`), Lindenstrauss's quantitative duality between modulus $p$-convexity and
$q$-smoothness under Hölder conjugate exponents ($1 / p + 1 / q = 1$), equivalence with
duality-set $p$-convexity (`NormedSpace.IsPConvex`) for $p \ge 2$ and in spaces of rank at least
two, the dimensional lower bound $p \ge 2$, dual $q$-smooth Bregman constants, and concrete
instantiations on Hilbert spaces, Lebesgue spaces `MeasureTheory.Lp`, and sequence spaces `lp`
($1 < p < \infty$), including explicit coordinate evaluation of `NormedSpace.dualityMapP` on `lp`.

## Main declarations

* `NormedSpace.IsPowerConvexWith`, `NormedSpace.IsPowerConvex`,
  `NormedSpace.isPowerConvexWith_of_subsingleton`,
  `NormedSpace.IsPowerConvexWith.uniformConvexSpace`, `LinearIsometry.isPowerConvexWith`,
  `LinearIsometryEquiv.isPowerConvex_iff`, `Submodule.isPowerConvex`: quantitative modulus
  $p$-convexity, uniform convexity, and isometric permanence.
* `NormedSpace.IsPowerConvexWith.isQSmoothWith_strongDual`,
  `NormedSpace.IsPowerConvex.isQSmooth_strongDual`,
  `NormedSpace.IsQSmoothWith.isPowerConvexWith_strongDual`,
  `NormedSpace.IsQSmooth.isPowerConvex_strongDual`,
  `NormedSpace.isPowerConvex_iff_isQSmooth_strongDual`,
  `NormedSpace.isQSmooth_iff_isPowerConvex_strongDual`: Lindenstrauss quantitative power duality
  and bidual equivalences.
* `NormedSpace.IsPConvexWith.isPowerConvexWith`, `NormedSpace.IsPConvex.isPowerConvex`,
  `NormedSpace.IsPowerConvex.isPConvex_of_two_le`,
  `NormedSpace.isPowerConvex_iff_isPConvex_of_two_le`,
  `NormedSpace.IsPowerConvex.two_le_of_rank_ge_two`,
  `NormedSpace.isPowerConvex_iff_isPConvex_of_rank_ge_two`,
  `NormedSpace.IsPConvex.isSmoothNorm_strongDual`,
  `NormedSpace.IsPConvex.exists_dual_bregman_constants`: equivalence with `IsPConvex`, rank `≥ 2`
  lower bound `2 ≤ p`, and dual Bregman upper-bound constants.
* `InnerProductSpace.isPowerConvexWith_two`, `InnerProductSpace.isPowerConvex_two`,
  `NormedSpace.isPowerConvexWith_real_three_halves`, `NormedSpace.isPowerConvex_real_three_halves`,
  `NormedSpace.not_isPConvex_real_three_halves`: Hilbert-space $2$-convexity and rank-one
  sharpness witness at `p = 3 / 2`.
* `MeasureTheory.Lp.isPowerConvex_of_two_le`, `MeasureTheory.Lp.isQSmooth_two_of_two_le`,
  `MeasureTheory.Lp.isQSmooth_of_le_two`, `MeasureTheory.Lp.isPowerConvex_two_of_le_two`,
  `MeasureTheory.Lp.isPowerConvex`, `MeasureTheory.Lp.isPConvex`, `MeasureTheory.Lp.isQSmooth`,
  `MeasureTheory.Lp.isSmoothNorm`: power convexity, $p$-convexity, $q$-smoothness, and norm
  smoothness of `MeasureTheory.Lp` for `1 < p < ∞`.
* `lp.isPowerConvex`, `lp.isPConvex`, `lp.isQSmooth`, `lp.isSmoothNorm`, `lp.dualityMapP_apply`:
  sequence-space specializations and explicit coordinate formula for `NormedSpace.dualityMapP`.

## References

* B. Jin, Z. Kereta, *On the Convergence of Stochastic Gradient Descent for Linear Inverse
  Problems in Banach Spaces*, arXiv:2302.05197 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace NormedSpace

/-! ### Modulus $p$-convexity definitions and basic properties -/

section PowerConvexDefs

/-- A real seminormed group `E` is **modulus $p$-convex with constant `K`** if `1 < p`, `0 < K`,
and `K * τ ^ p ≤ TauCeti.modulusOfConvexity E τ` for all `τ ∈ Set.Ioc (0 : ℝ) 2`. -/
def IsPowerConvexWith (E : Type*) [SeminormedAddCommGroup E] (p K : ℝ) : Prop :=
  1 < p ∧ 0 < K ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) 2, K * τ ^ p ≤ TauCeti.modulusOfConvexity E τ

/-- A real seminormed group `E` is **modulus $p$-convex** if it is modulus $p$-convex with some
constant `K > 0`. -/
def IsPowerConvex (E : Type*) [SeminormedAddCommGroup E] (p : ℝ) : Prop :=
  ∃ K, IsPowerConvexWith E p K

variable (E : Type*) [SeminormedAddCommGroup E]

/-- Definitional equality for `NormedSpace.IsPowerConvexWith`. -/
theorem isPowerConvexWith_def (p K : ℝ) :
    IsPowerConvexWith E p K =
      (1 < p ∧ 0 < K ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) 2, K * τ ^ p ≤ TauCeti.modulusOfConvexity E τ) :=
  rfl

/-- Definitional equality for `NormedSpace.IsPowerConvex`. -/
theorem isPowerConvex_def (p : ℝ) :
    IsPowerConvex E p = ∃ K, IsPowerConvexWith E p K :=
  rfl

/-- Every subsingleton real seminormed group is modulus $p$-convex with constant `K` whenever
`1 < p`, `0 < K`, and `K * 2 ^ p ≤ 1`. -/
theorem isPowerConvexWith_of_subsingleton [Subsingleton E] {p K : ℝ} (hp : 1 < p) (hK : 0 < K)
    (hK2 : K * 2 ^ p ≤ 1) : IsPowerConvexWith E p K := by
  refine ⟨hp, hK, fun τ hτ ↦ ?_⟩
  rw [TauCeti.modulusOfConvexity_eq_one_of_subsingleton]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.1.le hτ.2 (by linarith)) hK.le).trans hK2

/-- Every subsingleton real seminormed group is modulus $p$-convex for any `1 < p`. -/
theorem isPowerConvex_of_subsingleton [Subsingleton E] {p : ℝ} (hp : 1 < p) :
    IsPowerConvex E p := by
  refine ⟨2 ^ (-p), isPowerConvexWith_of_subsingleton E hp (by positivity) ?_⟩
  rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]

variable {E}

/-- Characterization of `NormedSpace.IsPowerConvexWith`. -/
theorem isPowerConvexWith_iff {p K : ℝ} :
    IsPowerConvexWith E p K ↔
      1 < p ∧ 0 < K ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) 2, K * τ ^ p ≤ TauCeti.modulusOfConvexity E τ :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsPowerConvex`. -/
theorem isPowerConvex_iff {p : ℝ} :
    IsPowerConvex E p ↔ ∃ K, IsPowerConvexWith E p K :=
  Iff.rfl

/-- Quantitative modulus $p$-convexity implies modulus $p$-convexity. -/
theorem IsPowerConvexWith.isPowerConvex {p K : ℝ} (h : IsPowerConvexWith E p K) :
    IsPowerConvex E p :=
  ⟨K, h⟩

/-- The convexity exponent `p` of `IsPowerConvexWith E p K` satisfies `1 < p`. -/
theorem IsPowerConvexWith.one_lt {p K : ℝ} (h : IsPowerConvexWith E p K) : 1 < p :=
  h.1

/-- The convexity constant `K` of `IsPowerConvexWith E p K` satisfies `0 < K`. -/
theorem IsPowerConvexWith.const_pos {p K : ℝ} (h : IsPowerConvexWith E p K) : 0 < K :=
  h.2.1

/-- The convexity exponent `p` of `IsPowerConvex E p` satisfies `1 < p`. -/
theorem IsPowerConvex.one_lt {p : ℝ} (h : IsPowerConvex E p) : 1 < p :=
  h.choose_spec.one_lt

/-- Quantitative modulus $p$-convexity lower bound on `Set.Icc (0 : ℝ) 2`. -/
theorem IsPowerConvexWith.le_modulusOfConvexity {p K : ℝ} (h : IsPowerConvexWith E p K)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 2) :
    K * τ ^ p ≤ TauCeti.modulusOfConvexity E τ := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · simp [Real.zero_rpow (by linarith [h.one_lt] : p ≠ 0), TauCeti.modulusOfConvexity_nonneg]
  · exact h.2.2 τ ⟨hτ_pos, hτ.2⟩

/-- Every modulus $p$-convex space is uniformly convex. -/
theorem IsPowerConvexWith.uniformConvexSpace [NormedSpace ℝ E] {p K : ℝ}
    (h : IsPowerConvexWith E p K) : UniformConvexSpace E := by
  rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  intro ε hε
  rcases le_or_gt ε 2 with hε2 | hε2
  · exact lt_of_lt_of_le (mul_pos h.const_pos (Real.rpow_pos_of_pos hε _))
      (h.2.2 ε ⟨hε, hε2⟩)
  · rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt E hε2]
    exact zero_lt_one

/-- Every modulus $p$-convex space is uniformly convex. -/
theorem IsPowerConvex.uniformConvexSpace [NormedSpace ℝ E] {p : ℝ} (h : IsPowerConvex E p) :
    UniformConvexSpace E :=
  h.choose_spec.uniformConvexSpace

end PowerConvexDefs

end NormedSpace

namespace LinearIsometry

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear isometric embeddings pull back `IsPowerConvexWith F p K` to
`IsPowerConvexWith E p K`. -/
theorem isPowerConvexWith {p K : ℝ} (f : E →ₗᵢ[ℝ] F) (h : NormedSpace.IsPowerConvexWith F p K) :
    NormedSpace.IsPowerConvexWith E p K :=
  ⟨h.one_lt, h.const_pos, fun τ hτ ↦ (h.2.2 τ hτ).trans (f.modulusOfConvexity_le τ)⟩

/-- Linear isometric embeddings pull back `IsPowerConvex F p` to `IsPowerConvex E p`. -/
theorem isPowerConvex {p : ℝ} (f : E →ₗᵢ[ℝ] F) (h : NormedSpace.IsPowerConvex F p) :
    NormedSpace.IsPowerConvex E p :=
  ⟨h.choose, f.isPowerConvexWith h.choose_spec⟩

end LinearIsometry

namespace LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear isometric equivalences preserve and reflect `IsPowerConvexWith`. -/
theorem isPowerConvexWith_iff (f : E ≃ₗᵢ[ℝ] F) (p K : ℝ) :
    NormedSpace.IsPowerConvexWith E p K ↔ NormedSpace.IsPowerConvexWith F p K :=
  ⟨fun h ↦ f.symm.toLinearIsometry.isPowerConvexWith h,
    fun h ↦ f.toLinearIsometry.isPowerConvexWith h⟩

/-- Linear isometric equivalences preserve and reflect `IsPowerConvex`. -/
theorem isPowerConvex_iff (f : E ≃ₗᵢ[ℝ] F) (p : ℝ) :
    NormedSpace.IsPowerConvex E p ↔ NormedSpace.IsPowerConvex F p :=
  ⟨fun h ↦ f.symm.toLinearIsometry.isPowerConvex h, fun h ↦ f.toLinearIsometry.isPowerConvex h⟩

end LinearIsometryEquiv

namespace Submodule

variable {R E : Type*} [SMul ℝ R] [Ring R] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Module R E] [IsScalarTower ℝ R E]

/-- Every submodule of a modulus $p$-convex space with constant `K` is modulus $p$-convex with
constant `K`. -/
theorem isPowerConvexWith (s : Submodule R E) {p K : ℝ}
    (h : NormedSpace.IsPowerConvexWith E p K) : NormedSpace.IsPowerConvexWith s p K :=
  (s.restrictScalars ℝ).subtypeₗᵢ.isPowerConvexWith h

/-- Every submodule of a modulus $p$-convex space is modulus $p$-convex. -/
theorem isPowerConvex (s : Submodule R E) {p : ℝ} (h : NormedSpace.IsPowerConvex E p) :
    NormedSpace.IsPowerConvex s p :=
  (s.restrictScalars ℝ).subtypeₗᵢ.isPowerConvex h

end Submodule

/-! ### Lindenstrauss quantitative power duality (`1 / p + 1 / q = 1`) -/

namespace NormedSpace

section LindenstraussPowerDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma subsingleton_strongDual [Subsingleton E] : Subsingleton (StrongDual ℝ E) :=
  ⟨fun f g ↦ ContinuousLinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- **Lindenstrauss quantitative power duality (primal convexity to dual smoothness)**: if `E` is
modulus $p$-convex with constant `K` and `p.HolderConjugate q`, then `StrongDual ℝ E` is
$q$-smooth with some constant `K' > 0`. -/
theorem IsPowerConvexWith.isQSmoothWith_strongDual {p q K : ℝ} (hpq : p.HolderConjugate q)
    (h : IsPowerConvexWith E p K) : ∃ K', IsQSmoothWith (StrongDual ℝ E) q K' := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hK : 0 < K := h.const_pos
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have : Subsingleton (StrongDual ℝ E) := subsingleton_strongDual
    exact ⟨1, isQSmoothWith_of_subsingleton (StrongDual ℝ E) hq1 zero_lt_one⟩
  · set c : ℝ := (p * K) ^ p⁻¹
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hp_pos hK) _
    set K' : ℝ := (q * (2 * c) ^ q)⁻¹
    have hK'_pos : 0 < K' := by positivity
    refine ⟨K', hq1, hK'_pos, fun τ hτ ↦ ?_⟩
    rw [modulusOfSmoothness_strongDual_eq (𝕜 := ℝ) (E := E) hτ.le]
    refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_two⟩, by simp⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hδ : K * ε ^ p ≤ TauCeti.modulusOfConvexity E ε := h.le_modulusOfConvexity hε
    have hyoung := Real.young_inequality_of_nonneg (mul_nonneg hc_pos.le hε.1)
      (div_nonneg hτ.le (by positivity : 0 ≤ 2 * c)) hpq
    have hab : (c * ε) * (τ / (2 * c)) = τ * ε / 2 := by
      field_simp [hc_pos.ne']
    have ha_pow : (c * ε) ^ p / p = K * ε ^ p := by
      rw [Real.mul_rpow hc_pos.le hε.1]
      dsimp only [c]
      rw [Real.rpow_inv_rpow (mul_pos hp_pos hK).le hp_pos.ne']
      field_simp [hp_pos.ne']
    have hb_pow : (τ / (2 * c)) ^ q / q = K' * τ ^ q := by
      rw [Real.div_rpow hτ.le (by positivity : 0 ≤ 2 * c)]
      dsimp only [K']
      field_simp [hq_pos.ne', hc_pos.ne']
    linarith

/-- If `E` is modulus $p$-convex and `p.HolderConjugate q`, then `StrongDual ℝ E` is $q$-smooth. -/
theorem IsPowerConvex.isQSmooth_strongDual {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : IsPowerConvex E p) : IsQSmooth (StrongDual ℝ E) q :=
  let ⟨_, hK'⟩ := h.choose_spec.isQSmoothWith_strongDual hpq
  ⟨_, hK'⟩

/-- **Lindenstrauss quantitative power duality (primal smoothness to dual convexity)**: if `E` is
$q$-smooth with constant `K` and `p.HolderConjugate q`, then `StrongDual ℝ E` is modulus
$p$-convex with some constant `K' > 0`. -/
theorem IsQSmoothWith.isPowerConvexWith_strongDual {p q K : ℝ} (hpq : p.HolderConjugate q)
    (h : IsQSmoothWith E q K) : ∃ K', IsPowerConvexWith (StrongDual ℝ E) p K' := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := by linarith
  have hK : 0 < K := h.const_pos
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have : Subsingleton (StrongDual ℝ E) := subsingleton_strongDual
    exact ⟨_, isPowerConvex_of_subsingleton (StrongDual ℝ E) hp1 |>.choose_spec⟩
  · set K' : ℝ := (q - 1) * K / (2 * q * K) ^ p
    have hK'_pos : 0 < K' := by
      have hq1' : 0 < q - 1 := by linarith
      positivity
    refine ⟨K', hp1, hK'_pos, fun ε hε ↦ ?_⟩
    have hε_pos : 0 < ε := hε.1
    set u : ℝ := ε / (2 * q * K)
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    set τ : ℝ := u ^ (p - 1)
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hu_pos _
    have hdual : τ * ε / 2 - TauCeti.modulusOfConvexity (StrongDual ℝ E) ε ≤
        modulusOfSmoothness E τ := by
      rw [modulusOfSmoothness_eq_sSup_strongDual (𝕜 := ℝ) (E := E) hτ_pos.le]
      refine le_csSup ?_ ⟨ε, ⟨hε.1.le, hε.2⟩, rfl⟩
      refine ⟨|τ|, ?_⟩
      rintro _ ⟨η, ⟨hη0, hη2⟩, rfl⟩
      have hδ := TauCeti.modulusOfConvexity_nonneg (StrongDual ℝ E) η
      have hτη : τ * η ≤ |τ| * 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self τ) hη0).trans
          (mul_le_mul_of_nonneg_left hη2 (abs_nonneg τ))
      linarith
    have hrho : modulusOfSmoothness E τ ≤ K * τ ^ q := h.2.2 τ hτ_pos
    have hterm1 : τ * ε / 2 = q * K * u ^ p := by
      have hε_eq : ε = 2 * q * K * u := by
        dsimp only [u]
        field_simp [hK.ne']
      have hu_pow : u ^ (p - 1) * u = u ^ p := by
        nth_rw 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu_pos]
        ring_nf
      dsimp only [τ]
      rw [hε_eq]
      calc u ^ (p - 1) * (2 * q * K * u) / 2
          = q * K * (u ^ (p - 1) * u) := by ring
        _ = q * K * u ^ p := by rw [hu_pow]
    have hterm2 : K * τ ^ q = K * u ^ p := by
      dsimp only [τ]
      rw [← Real.rpow_mul hu_pos.le, hpq.sub_one_mul_conj]
    have hdiff : τ * ε / 2 - K * τ ^ q = K' * ε ^ p := by
      rw [hterm1, hterm2]
      dsimp only [u, K']
      rw [Real.div_rpow hε.1.le (by positivity : 0 ≤ 2 * q * K)]
      ring
    linarith

/-- If `E` is $q$-smooth and `p.HolderConjugate q`, then `StrongDual ℝ E` is modulus $p$-convex. -/
theorem IsQSmooth.isPowerConvex_strongDual {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : IsQSmooth E q) : IsPowerConvex (StrongDual ℝ E) p :=
  let ⟨_, hK'⟩ := h.choose_spec.isPowerConvexWith_strongDual hpq
  ⟨_, hK'⟩

/-- **Lindenstrauss quantitative power duality equivalence (primal convexity)**: for Hölder
conjugate exponents `p.HolderConjugate q`, `E` is modulus $p$-convex if and only if
`StrongDual ℝ E` is $q$-smooth. -/
theorem isPowerConvex_iff_isQSmooth_strongDual {p q : ℝ} (hpq : p.HolderConjugate q) :
    IsPowerConvex E p ↔ IsQSmooth (StrongDual ℝ E) q :=
  ⟨fun h ↦ h.isQSmooth_strongDual hpq,
    fun h ↦ (inclusionInDoubleDualLi ℝ (E := E)).isPowerConvex (h.isPowerConvex_strongDual hpq)⟩

/-- **Lindenstrauss quantitative power duality equivalence (primal smoothness)**: for Hölder
conjugate exponents `p.HolderConjugate q`, `E` is $q$-smooth if and only if `StrongDual ℝ E` is
modulus $p$-convex. -/
theorem isQSmooth_iff_isPowerConvex_strongDual {p q : ℝ} (hpq : p.HolderConjugate q) :
    IsQSmooth E q ↔ IsPowerConvex (StrongDual ℝ E) p := by
  refine ⟨fun h ↦ h.isPowerConvex_strongDual hpq, fun h ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.isQSmooth_strongDual hpq
  refine ⟨K, hK.one_lt, hK.const_pos, fun τ hτ ↦ ?_⟩
  rw [← modulusOfSmoothness_doubleDual_eq (𝕜 := ℝ) (E := E) τ]
  exact hK.2.2 τ hτ

end LindenstraussPowerDuality

/-! ### Equivalence with `IsPConvex`, rank `≥ 2` lower bound, and dual Bregman constants -/

section PConvexEquivalenceAndRankBound

private lemma bernoulli_rpow_le {u r : ℝ} (hu : 0 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    u ^ r ≤ 1 - r * (1 - u) := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hgm := Real.geom_mean_le_arith_mean2_weighted hr0 h1r hu zero_le_one (add_sub_cancel r 1)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  linarith

section SeminormedPConvex

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every $p$-convex real seminormed space with `1 < p` and constant `C` is modulus $p$-convex
with constant `min (C / (p * 2 ^ p)) (2 ^ (-p))`. -/
theorem IsPConvexWith.isPowerConvexWith {p C : ℝ} (hp : 1 < p) (h : IsPConvexWith E p C) :
    IsPowerConvexWith E p (min (C / (p * 2 ^ p)) (2 ^ (-p))) := by
  rw [isPConvexWith_iff] at h
  obtain ⟨hC, hineq⟩ := h
  have hp_pos : 0 < p := by linarith
  set K : ℝ := min (C / (p * 2 ^ p)) (2 ^ (-p))
  have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
  refine ⟨hp, hK_pos, fun τ hτ ↦ ?_⟩
  rw [TauCeti.le_modulusOfConvexity_iff]
  refine ⟨?_, fun x y hx hy hxy ↦ ?_⟩
  · calc K * τ ^ p ≤ 2 ^ (-p) * 2 ^ p :=
          mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow hτ.1.le hτ.2 hp_pos.le)
            (Real.rpow_nonneg hτ.1.le p) (by positivity)
      _ = 1 := by rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  · let m : E := (2 : ℝ)⁻¹ • (x + y)
    let d : E := (2 : ℝ)⁻¹ • (x - y)
    obtain ⟨j, hj⟩ := dualitySetP_nonempty hp m
    have hmd1 : m - (-d) = x := by
      dsimp only [m, d]
      rw [sub_neg_eq_add, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    have hmd2 : m - d = y := by
      dsimp only [m, d]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ y, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    have h1 := hineq m (-d) j hj
    have h2 := hineq m d j hj
    rw [hmd1, map_neg, norm_neg, sub_neg_eq_add] at h1
    rw [hmd2] at h2
    have hx_pow : ‖x‖ ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow (norm_nonneg x) hx hp_pos.le
    have hy_pow : ‖y‖ ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow (norm_nonneg y) hy hp_pos.le
    have hsum : ‖m‖ ^ p + C * ‖d‖ ^ p ≤ 1 := by
      have hadd : 2 * (‖m‖ ^ p / p) + 2 * (C / p * ‖d‖ ^ p) ≤ 2 * (1 / p) := by
        have h1' : ‖m‖ ^ p / p + j d + C / p * ‖d‖ ^ p ≤ 1 / p :=
          h1.trans (div_le_div_of_nonneg_right hx_pow hp_pos.le)
        have h2' : ‖m‖ ^ p / p - j d + C / p * ‖d‖ ^ p ≤ 1 / p :=
          h2.trans (div_le_div_of_nonneg_right hy_pow hp_pos.le)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ p / 2)
      have hlhs : p / 2 * (2 * (‖m‖ ^ p / p) + 2 * (C / p * ‖d‖ ^ p)) =
          ‖m‖ ^ p + C * ‖d‖ ^ p := by field_simp [hp_pos.ne']
      have hrhs : p / 2 * (2 * (1 / p)) = 1 := by field_simp [hp_pos.ne']
      linarith
    have hm_norm : ‖m‖ = ‖x + y‖ / 2 := by
      dsimp only [m]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_eq_div]
    have hd_norm : τ / 2 ≤ ‖d‖ := by
      dsimp only [d]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_eq_div]
      linarith
    have hd_pow : C / 2 ^ p * τ ^ p ≤ C * ‖d‖ ^ p := by
      have hp1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hτ.1.le zero_le_two) hd_norm hp_pos.le) hC.le
      rw [Real.div_rpow hτ.1.le zero_le_two] at hp1
      linarith [show C * (τ ^ p / 2 ^ p) = C / 2 ^ p * τ ^ p by ring]
    set a : ℝ := K * p * τ ^ p
    have ha_le : a ≤ C / 2 ^ p * τ ^ p := by
      have hKp : K * p ≤ C / 2 ^ p := by
        have hle := mul_le_mul_of_nonneg_right (min_le_left (C / (p * 2 ^ p)) (2 ^ (-p))) hp_pos.le
        have heq : C / (p * 2 ^ p) * p = C / 2 ^ p := by field_simp [hp_pos.ne']
        exact hle.trans_eq heq
      exact mul_le_mul_of_nonneg_right hKp (Real.rpow_nonneg hτ.1.le p)
    have hm_pow : ‖m‖ ^ p ≤ 1 - a := by linarith
    have ha1 : 0 ≤ 1 - a := (Real.rpow_nonneg (norm_nonneg m) p).trans hm_pow
    have hm_le : ‖m‖ ≤ (1 - a) ^ p⁻¹ := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg m) p) hm_pow
        (inv_nonneg.mpr hp_pos.le)
      rwa [← Real.rpow_mul (norm_nonneg m), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hr
    have hbern := bernoulli_rpow_le ha1 (inv_nonneg.mpr hp_pos.le)
      (inv_le_one_of_one_le₀ hp.le)
    have hr_mul : p⁻¹ * (1 - (1 - a)) = K * τ ^ p := by
      dsimp only [a]
      field_simp [hp_pos.ne']
      ring
    rw [hr_mul] at hbern
    linarith

/-- Every $p$-convex real seminormed space with `1 < p` is modulus $p$-convex. -/
theorem IsPConvex.isPowerConvex {p : ℝ} (hp : 1 < p) (h : IsPConvex E p) :
    IsPowerConvex E p := by
  rw [isPConvex_iff] at h
  obtain ⟨_, hC⟩ := h
  exact (hC.isPowerConvexWith hp).isPowerConvex

end SeminormedPConvex

section NormedPConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a nontrivial real normed space, $p$-convexity with constant `C` (`1 < p`) implies
modulus $p$-convexity with constant `C / (p * 2 ^ p)`. -/
theorem IsPConvexWith.isPowerConvexWith_of_nontrivial [Nontrivial E] {p C : ℝ} (hp : 1 < p)
    (h : IsPConvexWith E p C) : IsPowerConvexWith E p (C / (p * 2 ^ p)) := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hj0 : (0 : StrongDual ℝ E) ∈ dualitySetP p (0 : E) := by
    rw [dualitySetP_zero hp, mem_singleton_iff]
  have hspec := (isPConvexWith_iff.mp h).2 0 y 0 hj0
  rw [norm_zero, Real.zero_rpow hp_pos.ne', zero_div, zero_sub, zero_apply, neg_zero, zero_add,
    zero_sub, norm_neg] at hspec
  have hC1 : C ≤ 1 := by
    have hdiv := div_le_div_of_nonneg_right hspec
      (div_pos (Real.rpow_pos_of_pos hy_pos p) hp_pos).le
    have hyp_ne : ‖y‖ ^ p / p ≠ 0 := (div_pos (Real.rpow_pos_of_pos hy_pos p) hp_pos).ne'
    have h1 : C / p * ‖y‖ ^ p / (‖y‖ ^ p / p) = C := by field_simp [hp_pos.ne']
    have h2 : ‖y‖ ^ p / p / (‖y‖ ^ p / p) = 1 := div_self hyp_ne
    linarith
  have hmin : min (C / (p * 2 ^ p)) (2 ^ (-p)) = C / (p * 2 ^ p) := by
    refine min_eq_left ?_
    have h2p : (2 : ℝ) ^ (-p) = 1 / 2 ^ p := by rw [Real.rpow_neg zero_le_two, one_div]
    rw [h2p]
    exact div_le_div₀ zero_le_one hC1 (by positivity) (le_mul_of_one_le_left (by positivity) hp.le)
  simpa only [hmin] using h.isPowerConvexWith hp

private lemma inclusionInDoubleDual_mem_dualitySetP {p q : ℝ} (hpq : p.HolderConjugate q)
    {x : E} {j : StrongDual ℝ E} (hj : j ∈ dualitySetP p x) :
    inclusionInDoubleDual ℝ E x ∈ dualitySetP q j := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  obtain ⟨hjx, hjn⟩ := (mem_dualitySetP_iff_of_one_lt hp1).mp hj
  rw [mem_dualitySetP_iff_of_one_lt hq1]
  refine ⟨?_, ?_⟩
  · change j x = ‖j‖ ^ q
    rw [hjx, hjn, ← Real.rpow_mul (norm_nonneg x), hpq.sub_one_mul_conj]
  · have hnorm : ‖inclusionInDoubleDual ℝ E x‖ = ‖x‖ :=
      (inclusionInDoubleDualLi ℝ (E := E)).norm_map x
    rw [hnorm, hjn, ← Real.rpow_mul (norm_nonneg x),
      show (p - 1) * (q - 1) = 1 by linarith [hpq.sub_one_mul_conj], Real.rpow_one]

/-- **Equivalence of modulus $p$-convexity and $p$-convexity for `2 ≤ p`**: every modulus
$p$-convex real normed space with `2 ≤ p` is $p$-convex. -/
theorem IsPowerConvex.isPConvex_of_two_le {p : ℝ} (hp2 : 2 ≤ p) (h : IsPowerConvex E p) :
    IsPConvex E p := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  set q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq1 : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := by linarith
  have hq2 : q ≤ 2 := by
    have hinv_p : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
    have hinv_q : (2 : ℝ)⁻¹ ≤ q⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact le_of_not_gt fun hq2' ↦ by linarith [inv_strictAnti₀ zero_lt_two hq2']
  have hsmooth_q : IsQSmooth (StrongDual ℝ E) q := h.isQSmooth_strongDual hpq
  have : IsSmoothNorm (StrongDual ℝ E) := hsmooth_q.isSmoothNorm
  obtain ⟨G, hG⟩ := IsQSmooth.exists_isQSmoothBregmanWith hq1 hq2 hsmooth_q
  have hG_pos : 0 < G := hG.1
  set C : ℝ := G ^ (-(p - 1))
  rw [isPConvex_iff]
  refine ⟨C, isPConvexWith_iff.mpr ⟨by positivity, fun x y j hj ↦ ?_⟩⟩
  obtain ⟨hjx, hjn⟩ := (mem_dualitySetP_iff_of_one_lt hp1).mp hj
  have hj_pow : ‖j‖ ^ q = ‖x‖ ^ p := by
    rw [hjn, ← Real.rpow_mul (norm_nonneg x), hpq.sub_one_mul_conj]
  have hJ_eq : dualityMapP q j = inclusionInDoubleDual ℝ E x :=
    (eq_dualityMapP_of_mem_dualitySetP hq1 (inclusionInDoubleDual_mem_dualitySetP hpq hj)).symm
  obtain ⟨g₀, hg₀_norm, hg₀_y⟩ := exists_dual_vector'' ℝ y
  have hg₀_y' : g₀ y = ‖y‖ := by simpa using hg₀_y
  set t : ℝ := (‖y‖ / G) ^ (p - 1)
  have ht_nn : 0 ≤ t := by positivity
  set g : StrongDual ℝ E := -(t • g₀)
  have hxu := hG.norm_add_rpow_le j g
  have hJ_apply : dualityMapP q j g = g x := by rw [hJ_eq]; rfl
  rw [hj_pow, hJ_apply] at hxu
  have hyoung :=
    Real.young_inequality_of_nonneg (norm_nonneg (j + g)) (norm_nonneg (x - y)) hpq.symm
  have hpair : (j + g) (x - y) ≤ ‖j + g‖ ^ q / q + ‖x - y‖ ^ p / p :=
    ((le_abs_self _).trans ((j + g).le_opNorm (x - y))).trans hyoung
  have hpair_eq : (j + g) (x - y) = ‖x‖ ^ p - j y + g x - g y := by
    simp only [add_apply, map_sub, hjx]; ring
  have h1_sub_q : 1 - 1 / q = 1 / p := by
    have hconj := hpq.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hconj
    linarith
  have hp_split : ‖x‖ ^ p - ‖x‖ ^ p / q = ‖x‖ ^ p / p :=
    calc ‖x‖ ^ p - ‖x‖ ^ p / q
        = (1 - 1 / q) * ‖x‖ ^ p := by ring
      _ = (1 / p) * ‖x‖ ^ p := by rw [h1_sub_q]
      _ = ‖x‖ ^ p / p := by ring
  have hgy : -g y = C * ‖y‖ ^ p := by
    dsimp only [g, t, C]
    rw [neg_apply, neg_neg, smul_apply, smul_eq_mul, hg₀_y',
      Real.div_rpow (norm_nonneg y) hG_pos.le, Real.rpow_neg hG_pos.le, div_eq_mul_inv]
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · rw [← hy0, Real.zero_rpow hp_pos.ne', mul_zero, mul_zero]
    · have hy_pow : ‖y‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p := by
        conv_lhs => rhs; rw [← Real.rpow_one ‖y‖]
        rw [← Real.rpow_add hy_pos]; ring_nf
      calc ‖y‖ ^ (p - 1) * (G ^ (p - 1))⁻¹ * ‖y‖
          = (G ^ (p - 1))⁻¹ * (‖y‖ ^ (p - 1) * ‖y‖) := by ring
        _ = (G ^ (p - 1))⁻¹ * ‖y‖ ^ p := by rw [hy_pow]
  have hg_norm : G / q * ‖g‖ ^ q ≤ (1 / q) * (C * ‖y‖ ^ p) := by
    have hgn : ‖g‖ ≤ t := by
      dsimp only [g]; rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_nn]
      exact mul_le_of_le_one_right ht_nn hg₀_norm
    have hgq : ‖g‖ ^ q ≤ C * ‖y‖ ^ p / G := by
      have hp1' := Real.rpow_le_rpow (norm_nonneg g) hgn hq_pos.le
      dsimp only [t, C] at hp1' ⊢
      rw [← Real.rpow_mul (by positivity), hpq.sub_one_mul_conj,
        Real.div_rpow (norm_nonneg y) hG_pos.le] at hp1'
      have hGp : G ^ (p - 1) * G = G ^ p := by
        conv_lhs => rhs; rw [← Real.rpow_one G]
        rw [← Real.rpow_add hG_pos]; ring_nf
      rw [Real.rpow_neg hG_pos.le, inv_mul_eq_div, div_div, hGp]
      exact hp1'
    have hmul := mul_le_mul_of_nonneg_left hgq (by positivity : 0 ≤ G / q)
    exact hmul.trans_eq (by field_simp [hG_pos.ne', hq_pos.ne'])
  have hlow : C / p * ‖y‖ ^ p ≤ -g y - G / q * ‖g‖ ^ q := by
    rw [hgy]
    have hsplit : C * ‖y‖ ^ p - 1 / q * (C * ‖y‖ ^ p) = C / p * ‖y‖ ^ p :=
      calc C * ‖y‖ ^ p - 1 / q * (C * ‖y‖ ^ p)
          = (1 - 1 / q) * (C * ‖y‖ ^ p) := by ring
        _ = (1 / p) * (C * ‖y‖ ^ p) := by rw [h1_sub_q]
        _ = C / p * ‖y‖ ^ p := by ring
    linarith
  have h1 : ‖x‖ ^ p - j y + g x - g y ≤ ‖x‖ ^ p / q + g x + G / q * ‖g‖ ^ q + ‖x - y‖ ^ p / p :=
    hpair_eq ▸ hpair.trans (add_le_add_left hxu _)
  have h2 : C / p * ‖y‖ ^ p + G / q * ‖g‖ ^ q ≤ -g y := le_sub_iff_add_le.mp hlow
  have h3 : ‖x‖ ^ p - j y + C / p * ‖y‖ ^ p ≤ ‖x‖ ^ p / q + ‖x - y‖ ^ p / p := by linarith
  linarith [hp_split]

/-- For `2 ≤ p`, modulus $p$-convexity and $p$-convexity are equivalent. -/
theorem isPowerConvex_iff_isPConvex_of_two_le {p : ℝ} (hp2 : 2 ≤ p) :
    IsPowerConvex E p ↔ IsPConvex E p :=
  ⟨IsPowerConvex.isPConvex_of_two_le hp2, IsPConvex.isPowerConvex (by linarith)⟩

private lemma rank_ge_two_strongDual_of_rank_ge_two (hrank : 2 ≤ Module.rank ℝ E) :
    2 ≤ Module.rank ℝ (StrongDual ℝ E) := by
  have hnontriv : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hr0 : Module.rank ℝ E = 0 := rank_subsingleton' ℝ E
    rw [hr0] at hrank
    norm_num at hrank
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : E)
  let S : Submodule ℝ E := Submodule.span ℝ {e₁}
  have hnot_top : S ≠ ⊤ := by
    intro htop
    have hr1 : Module.rank ℝ S ≤ 1 := by simpa [S] using rank_span_le ({e₁} : Set E)
    have hrE : Module.rank ℝ E ≤ 1 := by rw [← rank_top ℝ E, ← htop]; exact hr1
    exact absurd (hrank.trans hrE) (by norm_num)
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : E, e₂ ∉ S := by
    by_contra! hall
    exact hnot_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨f₁, _, hf₁⟩ := exists_dual_vector ℝ e₁ (norm_ne_zero_iff.mpr he₁)
  have hf₁_ne : f₁ e₁ ≠ 0 := by rw [hf₁]; exact norm_ne_zero_iff.mpr he₁
  have hS_cl : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  have he₂_cl : e₂ ∉ S.topologicalClosure := by rwa [hS_cl.submodule_topologicalClosure_eq]
  have hex : ∃ f₂ : StrongDual ℝ E, (∀ y ∈ S, f₂ y = 0) ∧ f₂ e₂ ≠ 0 := by
    by_contra! hall
    exact he₂_cl ((S.mem_topologicalClosure_iff_forall_dual_eq_zero e₂).mpr hall)
  obtain ⟨f₂, hf₂_ker, hf₂_ne⟩ := hex
  have hf₂_e₁ : f₂ e₁ = 0 := hf₂_ker e₁ (Submodule.subset_span (mem_singleton e₁))
  let v : Fin 2 → StrongDual ℝ E := ![f₁, f₂]
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun φ : StrongDual ℝ E ↦ φ e₁) hc
    have h1 := congrArg (fun φ : StrongDual ℝ E ↦ φ e₂) hc
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_apply, smul_apply, smul_eq_mul, zero_apply, hf₂_e₁, mul_zero, add_zero] at h0 h1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hf₁_ne
    rw [hc0, zero_mul, zero_add] at h1
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hf₂_ne
    fin_cases i <;> assumption
  simpa using hlin.cardinal_lift_le_rank

/-- **Dimensional lower bound on the convexity exponent**: any real normed space `E` with
`2 ≤ Module.rank ℝ E` that is modulus $p$-convex with constant `K` satisfies `2 ≤ p`. -/
theorem IsPowerConvexWith.two_le_of_rank_ge_two (hrank : 2 ≤ Module.rank ℝ E) {p K : ℝ}
    (h : IsPowerConvexWith E p K) : 2 ≤ p := by
  have hp1 : 1 < p := h.one_lt
  set q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hsmooth := h.isPowerConvex.isQSmooth_strongDual hpq
  have hq2 : q ≤ 2 := hsmooth.le_two_of_rank_ge_two (rank_ge_two_strongDual_of_rank_ge_two hrank)
  have hq_pos : 0 < q := hpq.symm.pos
  have hinv_q : (2 : ℝ)⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hq2
  have hinv_p : p⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  exact le_of_not_gt fun hp2 ↦ by linarith [inv_strictAnti₀ (by linarith) hp2]

/-- Any modulus $p$-convex real normed space with `2 ≤ Module.rank ℝ E` satisfies `2 ≤ p`. -/
theorem IsPowerConvex.two_le_of_rank_ge_two (hrank : 2 ≤ Module.rank ℝ E) {p : ℝ}
    (h : IsPowerConvex E p) : 2 ≤ p :=
  h.choose_spec.two_le_of_rank_ge_two hrank

/-- When `2 ≤ Module.rank ℝ E` and `1 < p`, modulus $p$-convexity and $p$-convexity are
equivalent. -/
theorem isPowerConvex_iff_isPConvex_of_rank_ge_two (hrank : 2 ≤ Module.rank ℝ E) {p : ℝ}
    (hp1 : 1 < p) : IsPowerConvex E p ↔ IsPConvex E p :=
  ⟨fun h ↦ h.isPConvex_of_two_le (h.two_le_of_rank_ge_two hrank), IsPConvex.isPowerConvex hp1⟩

/-- Every $p$-convex real normed space (`1 < p`) has a smooth strong dual. -/
theorem IsPConvex.isSmoothNorm_strongDual {p : ℝ} (hp : 1 < p) (h : IsPConvex E p) :
    IsSmoothNorm (StrongDual ℝ E) :=
  ((h.isPowerConvex hp).isQSmooth_strongDual (Real.HolderConjugate.conjExponent hp)).isSmoothNorm

/-- Every $p$-convex real normed space (`1 < p`) admits both a positive $p$-convexity constant `C`
and, for any Hölder conjugate `q`, a positive $q$-smooth Bregman constant `G` on
`StrongDual ℝ E`. -/
theorem IsPConvex.exists_dual_bregman_constants {p : ℝ} (hp : 1 < p) (h : IsPConvex E p) :
    (∃ C > 0, IsPConvexWith E p C) ∧
      ∀ {q : ℝ}, p.HolderConjugate q → ∃ G > 0,
        let : IsSmoothNorm (StrongDual ℝ E) := h.isSmoothNorm_strongDual hp
        IsQSmoothBregmanWith (StrongDual ℝ E) q G := by
  have hsm : IsSmoothNorm (StrongDual ℝ E) := h.isSmoothNorm_strongDual hp
  rw [isPConvex_iff] at h
  obtain ⟨C, hC⟩ := h
  refine ⟨⟨C, (isPConvexWith_iff.mp hC).1, hC⟩, fun {q} hpq ↦ ?_⟩
  have : IsSmoothNorm (StrongDual ℝ E) := hsm
  have hq1 : 1 < q := hpq.symm.lt
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have : Subsingleton (StrongDual ℝ E) := subsingleton_strongDual
    refine ⟨1, zero_lt_one, zero_lt_one, fun f g ↦ ?_⟩
    rw [Subsingleton.elim f g, bregmanDist_self, sub_self, norm_zero,
      Real.zero_rpow (by linarith : q ≠ 0), mul_zero]
  · have hp2 : 2 ≤ p := hC.two_le_of_nontrivial hp.le
    have hq2 : q ≤ 2 := by
      have hinv_p : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
      have hinv_q : (2 : ℝ)⁻¹ ≤ q⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
      exact le_of_not_gt fun hq2' ↦ by linarith [inv_strictAnti₀ zero_lt_two hq2']
    have hsmooth := (hC.isPowerConvexWith hp).isPowerConvex.isQSmooth_strongDual hpq
    obtain ⟨G, hG⟩ := IsQSmooth.exists_isQSmoothBregmanWith hq1 hq2 hsmooth
    exact ⟨G, hG.1, hG⟩

end NormedPConvex

end PConvexEquivalenceAndRankBound

end NormedSpace

/-! ### Inner product space specializations and sharpness witnesses -/

namespace InnerProductSpace

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every real inner product space is modulus $2$-convex with constant `1 / 8`. -/
theorem isPowerConvexWith_two : NormedSpace.IsPowerConvexWith H 2 (1 / 8) := by
  refine ⟨one_lt_two, by norm_num, fun τ hτ ↦ ?_⟩
  obtain ⟨hτ0, hτ2⟩ := hτ
  have hτ_sq : τ ^ (2 : ℕ) ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ2) (by linarith : 0 ≤ 2 + τ)]
  rw [Real.rpow_two, TauCeti.le_modulusOfConvexity_iff]
  refine ⟨by linarith, fun x y hx hy hxy ↦ ?_⟩
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    parallelogram_law_with_norm ℝ x y
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have htau2 : τ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
  have hadd2 : ‖x + y‖ ^ 2 ≤ 4 - τ ^ 2 := by linarith
  have hrhs : (2 - 1 / 4 * τ ^ 2) ^ 2 = 4 - τ ^ 2 + 1 / 16 * τ ^ 4 := by ring
  have hsq : ‖x + y‖ ^ 2 ≤ (2 - 1 / 4 * τ ^ 2) ^ 2 := by nlinarith [sq_nonneg (τ ^ 2)]
  have h2τ : 0 ≤ 2 - 1 / 4 * τ ^ 2 := by linarith
  have hle : ‖x + y‖ ≤ 2 - 1 / 4 * τ ^ 2 := le_of_sq_le_sq hsq h2τ
  linarith

/-- Every real inner product space is modulus $2$-convex. -/
theorem isPowerConvex_two : NormedSpace.IsPowerConvex H 2 :=
  isPowerConvexWith_two.isPowerConvex

end Seminormed

end InnerProductSpace

namespace NormedSpace

/-- `ℝ` is modulus $2$-convex with constant `1 / 8`. -/
theorem isPowerConvexWith_real_two : IsPowerConvexWith ℝ 2 (1 / 8) :=
  InnerProductSpace.isPowerConvexWith_two

/-- `ℝ` is modulus $2$-convex. -/
theorem isPowerConvex_real_two : IsPowerConvex ℝ 2 :=
  InnerProductSpace.isPowerConvex_two

/-- Rank-one sharpness witness: `ℝ` (rank `1`) is modulus `(3 / 2)`-convex with constant
`1 / 4`. -/
theorem isPowerConvexWith_real_three_halves : IsPowerConvexWith ℝ (3 / 2) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, fun τ hτ ↦ ?_⟩
  have htau_mod : τ / 2 ≤ TauCeti.modulusOfConvexity ℝ τ := by
    rw [TauCeti.le_modulusOfConvexity_iff]
    refine ⟨by linarith [hτ.2], fun x y hx hy hxy ↦ ?_⟩
    simp only [Real.norm_eq_abs] at hx hy hxy ⊢
    rcases le_total x y with hle | hle
    · have hsub : τ ≤ y - x := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hxy
      have habs : |x + y| ≤ 2 - τ := abs_le.mpr
        ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hy).2]⟩
      linarith
    · have hsub : τ ≤ x - y := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
      have habs : |x + y| ≤ 2 - τ := abs_le.mpr
        ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hx).2]⟩
      linarith
  have hhalf : τ ^ (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.rpow_le_rpow hτ.1.le (by linarith [hτ.2] : τ ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
    linarith
  have h32 : τ ^ (3 / 2 : ℝ) = τ * τ ^ (1 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ.1]; norm_num
  have hle : 1 / 4 * τ ^ (3 / 2 : ℝ) ≤ τ / 2 := by rw [h32]; nlinarith [hτ.1]
  exact hle.trans htau_mod

/-- `ℝ` is modulus `(3 / 2)`-convex. -/
theorem isPowerConvex_real_three_halves : IsPowerConvex ℝ (3 / 2) :=
  isPowerConvexWith_real_three_halves.isPowerConvex

/-- Sharpness of `2 ≤ p` in `IsPowerConvex.isPConvex_of_two_le` and of `2 ≤ Module.rank ℝ E` in
`IsPowerConvex.two_le_of_rank_ge_two`: `ℝ` is modulus `(3 / 2)`-convex yet not `(3 / 2)`-convex. -/
theorem not_isPConvex_real_three_halves : ¬ IsPConvex ℝ (3 / 2) := by
  rw [isPConvex_iff]
  rintro ⟨C, hC⟩
  have h2 := hC.two_le_of_nontrivial (by norm_num)
  norm_num at h2

/-- Negative witness: `Fin 2 → ℝ` with the supremum norm is not modulus $p$-convex for any
`p : ℝ`. -/
theorem not_isPowerConvex_pi_fin_two (p : ℝ) : ¬ IsPowerConvex (Fin 2 → ℝ) p := by
  intro h
  have : UniformConvexSpace (Fin 2 → ℝ) := h.uniformConvexSpace
  obtain ⟨δ, hδ, hball⟩ := UniformConvexSpace.uniform_convex (E := Fin 2 → ℝ) zero_lt_one
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by
    rw [Pi.norm_def]
    have h1 : (Finset.univ.sup fun i : Fin 2 ↦ ‖y i‖₊) = (1 : NNReal) := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [y]) ?_
      exact le_trans (by simp [y]) (Finset.le_sup (f := fun i : Fin 2 ↦ ‖y i‖₊) (Finset.mem_univ 0))
    simp [h1]
  have hsub : 1 ≤ ‖x - y‖ := by
    have h1 : (1 : ℝ) = ‖(x - y) 1‖ := by simp [x, y]
    rw [h1]; exact norm_le_pi_norm (x - y) 1
  have hadd : 2 ≤ ‖x + y‖ := by
    have h0 : (2 : ℝ) = ‖(x + y) 0‖ := by simp [x, y]; norm_num
    rw [h0]; exact norm_le_pi_norm (x + y) 0
  linarith [hball hx hy hsub]

/-- Rank `≥ 2` sharpness witness: `EuclideanSpace ℝ (Fin 2)` is not modulus $p$-convex for
`p < 2`. -/
theorem not_isPowerConvex_euclidean_fin_two_of_lt_two {p : ℝ} (hp : p < 2) :
    ¬ IsPowerConvex (EuclideanSpace ℝ (Fin 2)) p := by
  intro h
  have hrank : 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  linarith [h.two_le_of_rank_ge_two hrank]

/-- Constant sharpness witness: `EuclideanSpace ℝ (Fin 2)` is $2$-convex with constant `1`, yet
fails `IsPowerConvexWith (EuclideanSpace ℝ (Fin 2)) 2 (1 / 4)` (showing the `1 / p` factor in
`C / (p * 2 ^ p)` is essential). -/
theorem not_isPowerConvexWith_euclidean_fin_two_two_one_fourth :
    ¬ IsPowerConvexWith (EuclideanSpace ℝ (Fin 2)) 2 (1 / 4) := by
  intro h
  have hspec := h.2.2 1 ⟨zero_lt_one, one_le_two⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hnorm_sq : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      horth]; ring
  let x : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • e₀ + (0 : ℝ) • e₁
  let y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (√3 / 2 : ℝ) • e₁
  have hx_norm : ‖x‖ = 1 := (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp
    (by dsimp only [x]; rw [hnorm_sq]; norm_num)
  have hy_norm : ‖y‖ = 1 := (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp
    (by dsimp only [y]; rw [hnorm_sq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  have hsub_norm : 1 ≤ ‖x - y‖ := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [show x - y = (1 / 2 : ℝ) • e₀ + (-√3 / 2 : ℝ) • e₁ by dsimp only [x, y]; module, hnorm_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) |>.ge
  have hmod := TauCeti.modulusOfConvexity_le (EuclideanSpace ℝ (Fin 2)) hx_norm.le hy_norm.le
    hsub_norm
  have hadd_sq : ‖x + y‖ ^ 2 = 3 := by
    rw [show x + y = (3 / 2 : ℝ) • e₀ + (√3 / 2 : ℝ) • e₁ by dsimp only [x, y]; module, hnorm_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hadd_ge : √3 ≤ ‖x + y‖ := by rw [← Real.sqrt_sq (norm_nonneg _), hadd_sq]
  have hsqrt3 : √3 ≤ 3 / 2 := by simp only [Real.one_rpow, mul_one] at hspec; linarith
  have h3_le : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hsqrt3 2
    rwa [Real.sq_sqrt (by norm_num)] at hp
  norm_num at h3_le

end NormedSpace

/-! ### Lebesgue spaces `MeasureTheory.Lp` and sequence spaces `lp` (`1 < p < ∞`) -/

namespace MeasureTheory.Lp

section TwoLeConvex

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpaceable E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `2 ≤ p < ∞` and any inner-product-spaceable normed space `E`, `Lp E p μ` is
modulus `p.toReal`-convex. -/
theorem isPowerConvex_of_two_le (hp : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.IsPowerConvex (Lp E p μ) p.toReal := by
  have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq1 : 1 < p.toReal := by linarith
  have hq_pos : 0 < p.toReal := by linarith
  set q : ℝ := p.toReal
  set K : ℝ := (q * 2 ^ q)⁻¹
  refine ⟨K, hq1, by positivity, fun τ hτ ↦ ?_⟩
  have hclark := le_modulusOfConvexity (E := E) (μ := μ) hp hp_top hτ.1.le hτ.2
  set x : ℝ := (τ / 2) ^ q
  have hx1 : x ≤ 1 := by
    simpa using Real.rpow_le_rpow (div_nonneg hτ.1.le zero_le_two)
      (div_le_one_of_le₀ hτ.2 zero_le_two) hq_pos.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hq_pos.le)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le)) (sub_nonneg.mpr hx1) zero_le_one
    (add_sub_cancel q⁻¹ 1)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hbern : q⁻¹ * x ≤ 1 - (1 - x) ^ q⁻¹ := by linarith
  have hdiv_eq : (2 ^ q - τ ^ q) ^ q⁻¹ / 2 = (1 - x) ^ q⁻¹ := by
    have h2q : (2 : ℝ) ^ q > 0 := by positivity
    have h2_eq : (2 : ℝ) = ((2 : ℝ) ^ q) ^ q⁻¹ := by
      rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
    nth_rw 2 [h2_eq]
    rw [← Real.div_rpow (sub_nonneg.mpr (Real.rpow_le_rpow hτ.1.le hτ.2 hq_pos.le)) h2q.le,
      sub_div, div_self h2q.ne', ← Real.div_rpow hτ.1.le zero_le_two]
  have hK_eq : K * τ ^ q = q⁻¹ * x := by
    dsimp only [K, x]
    rw [Real.div_rpow hτ.1.le zero_le_two]
    ring
  linarith

end TwoLeConvex

section TwoLeSmooth

private lemma abs_add_rpow_add_abs_sub_rpow_le {q : ℝ} (hq : 2 ≤ q) (a b : ℝ) :
    |a + b| ^ q + |a - b| ^ q ≤
      2 * (|a| ^ 2 + max 4 ((q - 1) * 2 ^ (q - 2)) * |b| ^ 2) ^ (q / 2) := by
  set C : ℝ := max 4 ((q - 1) * 2 ^ (q - 2))
  have hC4 : 4 ≤ C := le_max_left _ _
  have hCq : (q - 1) * 2 ^ (q - 2) ≤ C := le_max_right _ _
  have hC_pos : 0 < C := by linarith
  have hq_pos : 0 < q := by linarith
  have h_nonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x + y) ^ q + |x - y| ^ q ≤ 2 * (x ^ 2 + C * y ^ 2) ^ (q / 2) := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · have h1 : (x + y) ^ q ≤ (2 * y) ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq_pos.le
      have h2 : |x - y| ^ q ≤ y ^ q := Real.rpow_le_rpow (abs_nonneg _)
        (abs_le.mpr ⟨by linarith, by linarith⟩) hq_pos.le
      have h2q : 2 ^ q + 1 ≤ 2 * C ^ (q / 2) := by
        have hpow := Real.rpow_le_rpow (by norm_num) hC4 (by positivity : 0 ≤ q / 2)
        have h4q : (4 : ℝ) ^ (q / 2) = 2 ^ q := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; ring_nf
        have h1_le : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow one_le_two hq_pos.le
        linarith
      calc (x + y) ^ q + |x - y| ^ q
          ≤ (2 * y) ^ q + y ^ q := add_le_add h1 h2
        _ = (2 ^ q + 1) * y ^ q := by rw [Real.mul_rpow zero_le_two hy]; ring
        _ ≤ 2 * C ^ (q / 2) * y ^ q := mul_le_mul_of_nonneg_right h2q (Real.rpow_nonneg hy q)
        _ = 2 * (C * y ^ 2) ^ (q / 2) := by
            rw [Real.mul_rpow hC_pos.le (sq_nonneg y), ← Real.rpow_natCast y 2,
              ← Real.rpow_mul hy, Nat.cast_ofNat, show (2 : ℝ) * (q / 2) = q by ring]; ring
        _ ≤ 2 * (x ^ 2 + C * y ^ 2) ^ (q / 2) := by
            gcongr; exact le_add_of_nonneg_left (sq_nonneg x)
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · obtain rfl : y = 0 := le_antisymm hyx hy
        simp [Real.zero_rpow hq_pos.ne', Real.zero_rpow (by positivity : q / 2 ≠ 0)]
      · set t : ℝ := y / x
        have ht0 : 0 ≤ t := div_nonneg hy hx_pos.le
        have ht1 : t ≤ 1 := div_le_one_of_le₀ hyx hx_pos.le
        have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        let h : ℝ → ℝ := fun s ↦ (1 + s) ^ q + (1 - s) ^ q - 2 - q * C * s ^ 2
        let h' : ℝ → ℝ := fun s ↦ q * ((1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)) - 2 * q * C * s
        have hcont : ContinuousOn h (Icc 0 1) :=
          (((((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
            Or.inl (by dsimp; linarith [hs.1])).add
            ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
              Or.inr hq_pos.le)).sub continuousOn_const).sub
            (continuousOn_const.mul (continuousOn_id.pow 2)))
        have hderiv : ∀ s ∈ interior (Icc (0 : ℝ) 1),
            HasDerivWithinAt h (h' s) (interior (Icc 0 1)) s := by
          rw [interior_Icc]
          intro s hs
          have hid : HasDerivAt (fun z : ℝ ↦ z) 1 s := hasDerivAt_id s
          have d1 : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ q) (1 * q * (1 + s) ^ (q - 1)) s :=
            (hid.const_add 1).rpow_const (p := q) (Or.inl (by linarith [hs.1]))
          have d2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ q) (-1 * q * (1 - s) ^ (q - 1)) s :=
            (hid.const_sub 1).rpow_const (p := q) (Or.inl (by linarith [hs.2]))
          have d3 : HasDerivAt (fun z : ℝ ↦ q * C * z ^ 2) (q * C * (1 * s + s * 1)) s := by
            simpa [sq] using (hid.mul hid).const_mul (q * C)
          refine ((d1.add d2).sub_const 2).sub d3 |>.hasDerivWithinAt.congr_deriv ?_
          dsimp only [h']; ring
        have hanti : AntitoneOn h (Icc 0 1) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont hderiv fun s hs ↦ ?_
          rw [interior_Icc] at hs
          have hmvt_cont : ContinuousOn (fun z : ℝ ↦ z ^ (q - 1)) (Icc (1 - s) (1 + s)) :=
            continuousOn_id.rpow_const fun z hz ↦ Or.inl (by dsimp; linarith [hz.1, hs.2])
          have hmvt_deriv : ∀ z ∈ Ioo (1 - s) (1 + s),
              HasDerivAt (fun w : ℝ ↦ w ^ (q - 1)) ((q - 1) * z ^ (q - 2)) z := fun z hz ↦ by
            have d := Real.hasDerivAt_rpow_const (p := q - 1)
              (Or.inl (by linarith [hz.1, hs.2] : z ≠ 0))
            rwa [show q - 1 - 1 = q - 2 by ring] at d
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (q - 1))
            (fun z ↦ (q - 1) * z ^ (q - 2)) (by linarith [hs.1]) hmvt_cont hmvt_deriv
          rw [eq_div_iff (by linarith [hs.1] : (1 + s) - (1 - s) ≠ 0)] at hslope
          have hcpow : c ^ (q - 2) ≤ 2 ^ (q - 2) :=
            Real.rpow_le_rpow (by linarith [hc.1, hs.2]) (by linarith [hc.2, hs.2]) (by linarith)
          have hdiff_pow :
              (1 + s) ^ (q - 1) - (1 - s) ^ (q - 1) ≤ 2 * (q - 1) * 2 ^ (q - 2) * s := by
            have h1 : (q - 1) * c ^ (q - 2) ≤ (q - 1) * 2 ^ (q - 2) :=
              mul_le_mul_of_nonneg_left hcpow (by linarith)
            nlinarith [hs.1]
          have hq_mul : q * ((1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)) ≤ 2 * q * C * s := by
            have h1 := mul_le_mul_of_nonneg_left hdiff_pow hq_pos.le
            have h2 := mul_le_mul_of_nonneg_left hCq
              (mul_nonneg (mul_nonneg zero_le_two hq_pos.le) hs.1.le)
            linarith [show q * (2 * (q - 1) * 2 ^ (q - 2) * s) =
              2 * q * s * ((q - 1) * 2 ^ (q - 2)) by ring]
          dsimp only [h']; linarith
        have ht_bound : (1 + t) ^ q + (1 - t) ^ q ≤ 2 + q * C * t ^ 2 := by
          have h0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
          dsimp only [h] at h0; norm_num at h0; linarith
        let m : ℝ → ℝ := fun u ↦ (1 + u) ^ (q / 2) - 1 - (q / 2) * u
        have mmono : MonotoneOn m (Ici 0) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
            (((continuousOn_const.add continuousOn_id).rpow_const fun u hu ↦
              Or.inl (by dsimp; linarith [mem_Ici.mp hu])).sub continuousOn_const |>.sub
              (continuousOn_const.mul continuousOn_id))
            (f' := fun u : ℝ ↦ 1 * (q / 2) * (1 + u) ^ (q / 2 - 1) - q / 2 * 1)
            (fun u hu ↦ ?_) (fun u hu ↦ ?_)
          · rw [interior_Ici] at hu
            have hu0 : 0 < u := mem_Ioi.mp hu
            have hid : HasDerivAt (fun z : ℝ ↦ z) 1 u := hasDerivAt_id u
            have d1 : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ (q / 2))
                (1 * (q / 2) * (1 + u) ^ (q / 2 - 1)) u :=
              (hid.const_add 1).rpow_const (p := q / 2) (Or.inl (by linarith))
            exact ((d1.sub_const 1).sub (hid.const_mul (q / 2))).hasDerivWithinAt
          · rw [interior_Ici] at hu
            have hu0 : 0 < u := mem_Ioi.mp hu
            have h1u : (1 : ℝ) ≤ (1 + u) ^ (q / 2 - 1) :=
              Real.one_le_rpow (by linarith) (by linarith)
            nlinarith
        have hbern_u : 1 + (q / 2) * (C * t ^ 2) ≤ (1 + C * t ^ 2) ^ (q / 2) := by
          have h0 := mmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity))
            (by positivity : 0 ≤ C * t ^ 2)
          dsimp only [m] at h0; norm_num at h0; linarith
        have hunit : (1 + t) ^ q + (1 - t) ^ q ≤ 2 * (1 + C * t ^ 2) ^ (q / 2) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hx_pos.le q)
        have hlhs1 : x ^ q * (1 + t) ^ q = (x + y) ^ q := by
          rw [← Real.mul_rpow hx_pos.le (by positivity)]
          congr 1; dsimp only [t]; field_simp [hx_pos.ne']
        have hlhs2 : x ^ q * (1 - t) ^ q = |x - y| ^ q := by
          rw [← Real.mul_rpow hx_pos.le h1t0, abs_of_nonneg (sub_nonneg.mpr hyx)]
          congr 1; dsimp only [t]; field_simp [hx_pos.ne']
        have hrhs' :
            x ^ q * (2 * (1 + C * t ^ 2) ^ (q / 2)) = 2 * (x ^ 2 + C * y ^ 2) ^ (q / 2) := by
          have hxq : x ^ q = (x ^ 2) ^ (q / 2) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]; ring_nf
          rw [mul_left_comm, hxq, ← Real.mul_rpow (sq_nonneg x) (by positivity)]
          congr 2; dsimp only [t]; field_simp [hx_pos.ne']
        linarith
  set u : ℝ := max |a| |b|
  set v : ℝ := min |a| |b|
  have hkey := h_nonneg u v
    (le_max_of_le_left (abs_nonneg a)) (le_min (abs_nonneg a) (abs_nonneg b))
  have hmin_add : u + v = |a| + |b| := max_add_min |a| |b|
  have hmin_sub : |u - v| = |(|a| - |b|)| := by
    dsimp only [u, v]
    rcases le_total |a| |b| with h | h <;> simp [h, abs_sub_comm]
  have hpow_pair : |a + b| ^ q + |a - b| ^ q ≤ (u + v) ^ q + |u - v| ^ q := by
    rw [hmin_add, hmin_sub]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, sub_neg_eq_add, ← sub_eq_add_neg,
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha)), add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)),
        neg_sub, ← abs_neg (a + b), neg_add, sub_eq_neg_add b a, ← sub_eq_add_neg (-a) b, add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb),
        ← abs_neg (a - b), neg_sub, sub_neg_eq_add, neg_add, ← sub_eq_add_neg (-a) b,
        sub_eq_neg_add b a]
  have hquad_le : u ^ 2 + C * v ^ 2 ≤ |a| ^ 2 + C * |b| ^ 2 := by
    dsimp only [u, v]
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h, min_eq_left h]
      have hsq : |a| ^ 2 ≤ |b| ^ 2 := sq_le_sq' (by linarith [abs_nonneg a]) h
      nlinarith
    · rw [max_eq_left h, min_eq_right h]
  exact (hpow_pair.trans hkey).trans (by gcongr)

/-- For `2 ≤ p < ∞`, `Lp ℝ p μ` is $2$-smooth. -/
theorem isQSmooth_two_of_two_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞) :
    NormedSpace.IsQSmooth (Lp ℝ p μ) 2 := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq_pos : 0 < p.toReal := by linarith
  set q : ℝ := p.toReal
  set C : ℝ := max 4 ((q - 1) * 2 ^ (q - 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C / 2, one_lt_two, by positivity, fun τ hτ ↦ ?_⟩
  rw [NormedSpace.modulusOfSmoothness_le_iff]
  refine ⟨by positivity, fun f g hf hg ↦ ?_⟩
  set r : ℝ := q / 2
  have hr1 : 1 ≤ r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := by positivity
  set u : α → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)
  set v : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * τ ^ 2) * ‖g x‖ₑ ^ (2 : ℝ)
  have hmink : (∫⁻ a, (u + v) a ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ a, u a ^ r ∂μ) ^ (1 / r) + (∫⁻ a, v a ^ r ∂μ) ^ (1 / r) :=
    ENNReal.lintegral_Lp_add_le ((Lp.aestronglyMeasurable f).eNorm.pow_const 2)
      (((Lp.aestronglyMeasurable g).eNorm.pow_const 2).const_mul
        (ENNReal.ofReal (C * τ ^ 2))) hr1
  have elp_rpow : ∀ h : Lp ℝ p μ, ∫⁻ x, ‖h x‖ₑ ^ q ∂μ = eLpNorm h p μ ^ q := fun h ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable h),
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  have elp_sq : ∀ h : Lp ℝ p μ, ‖h‖ ≤ 1 →
      (∫⁻ x, (‖h x‖ₑ ^ (2 : ℝ)) ^ r ∂μ) ^ (1 / r) ≤ 1 := fun h hh ↦ by
    have hpow : (fun x ↦ (‖h x‖ₑ ^ (2 : ℝ)) ^ r) = fun x ↦ ‖h x‖ₑ ^ q := by
      ext x; rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r]; ring
    rw [hpow, elp_rpow h, ← ENNReal.rpow_mul, show q * (1 / r) = 2 by
      dsimp only [r]; field_simp [hq_pos.ne']]
    have h1 : eLpNorm (h : α → ℝ) p μ ≤ 1 := by
      simpa [Lp.eNorm_def] using ENNReal.ofReal_le_ofReal hh
    exact (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq (ENNReal.one_rpow 2)
  have hu_int : (∫⁻ x, u x ^ r ∂μ) ^ (1 / r) ≤ 1 := elp_sq f hf
  have hv_int : (∫⁻ x, v x ^ r ∂μ) ^ (1 / r) ≤ ENNReal.ofReal (C * τ ^ 2) := by
    have hpow : (fun x ↦ v x ^ r) =
        fun x ↦ ENNReal.ofReal (C * τ ^ 2) ^ r * (‖g x‖ₑ ^ (2 : ℝ)) ^ r := by
      ext x; dsimp only [v]; rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    rw [hpow, lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    exact mul_le_of_le_one_right (by positivity) (elp_sq g hg)
  have huv_int : ∫⁻ x, (u x + v x) ^ r ∂μ ≤ ENNReal.ofReal ((1 + C * τ ^ 2) ^ r) := by
    have hsum : (∫⁻ x, (u x + v x) ^ r ∂μ) ^ (1 / r) ≤ ENNReal.ofReal (1 + C * τ ^ 2) :=
      (hmink.trans (add_le_add hu_int hv_int)).trans_eq
        (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)])
    have hpow := ENNReal.rpow_le_rpow hsum hr_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le] at hpow
  have hae : ∀ᵐ x ∂μ,
      ‖(f + τ • g) x‖ₑ ^ q + ‖(f - τ • g) x‖ₑ ^ q ≤ 2 * (u x + v x) ^ r := by
    filter_upwards [Lp.coeFn_add f (τ • g), Lp.coeFn_sub f (τ • g), Lp.coeFn_smul τ g]
      with x hadd hsub hsmul
    have hpt := abs_add_rpow_add_abs_sub_rpow_le hq2 (f x) (τ * g x)
    have h1 : ‖(f + τ • g) x‖ₑ ^ q = ENNReal.ofReal (|f x + τ * g x| ^ q) := by
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    have h2 : ‖(f - τ • g) x‖ₑ ^ q = ENNReal.ofReal (|f x - τ * g x| ^ q) := by
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    have huv_eq : u x + v x = ENNReal.ofReal (|f x| ^ (2 : ℝ) + C * |τ * g x| ^ (2 : ℝ)) := by
      dsimp only [u, v]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.rpow_two |τ|,
        sq_abs τ]; ring
    have hnonneg : 0 ≤ |f x| ^ (2 : ℝ) + C * |τ * g x| ^ (2 : ℝ) := by positivity
    have hrpow : ENNReal.ofReal (|f x| ^ (2 : ℝ) + C * |τ * g x| ^ (2 : ℝ)) ^ r =
        ENNReal.ofReal ((|f x| ^ (2 : ℝ) + C * |τ * g x| ^ (2 : ℝ)) ^ r) :=
      ENNReal.ofReal_rpow_of_nonneg hnonneg hr_pos.le
    have hpt' : |f x + τ * g x| ^ q + |f x - τ * g x| ^ q ≤
        2 * (|f x| ^ (2 : ℝ) + C * |τ * g x| ^ (2 : ℝ)) ^ r := by
      simpa only [Real.rpow_two] using hpt
    rw [h1, h2, huv_eq, hrpow, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hpt'
  have hint_enorm :
      ‖f + τ • g‖ₑ ^ q + ‖f - τ • g‖ₑ ^ q ≤ ENNReal.ofReal (2 * (1 + C * τ ^ 2) ^ r) := by
    rw [Lp.eNorm_def, Lp.eNorm_def, ← elp_rpow (f + τ • g), ← elp_rpow (f - τ • g),
      ← lintegral_add_left' ((Lp.aestronglyMeasurable _).eNorm.pow_const q)]
    calc ∫⁻ x, ‖(f + τ • g) x‖ₑ ^ q + ‖(f - τ • g) x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x, 2 * (u x + v x) ^ r ∂μ := lintegral_mono_ae hae
      _ = 2 * ∫⁻ x, (u x + v x) ^ r ∂μ := lintegral_const_mul' 2 _ (by norm_num)
      _ ≤ 2 * ENNReal.ofReal ((1 + C * τ ^ 2) ^ r) := mul_le_mul_of_nonneg_left huv_int zero_le_two
      _ = ENNReal.ofReal (2 * (1 + C * τ ^ 2) ^ r) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  have hint_real : ‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q ≤ 2 * (1 + C * τ ^ 2) ^ r := by
    have hto := ENNReal.toReal_le_of_le_ofReal (by positivity) hint_enorm
    have hne : ∀ h : Lp ℝ p μ, ‖h‖ₑ ≠ ∞ := fun h ↦ by
      rw [Lp.eNorm_def]; exact (Lp.eLpNorm_lt_top h).ne
    rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (hne _))
      (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (hne _)),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      Lp.eNorm_def, Lp.eNorm_def, ← Lp.norm_def, ← Lp.norm_def] at hto
    exact hto
  have hmean : (‖f + τ • g‖ + ‖f - τ • g‖) / 2 ≤
      ((‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) / 2) ^ q⁻¹ := by
    have hnn : (‖f + τ • g‖ + ‖f - τ • g‖) ^ q ≤
        2 ^ (q - 1) * (‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖f + τ • g‖₊ ‖f - τ • g‖₊ (by linarith)
    have h2q : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
      nth_rw 2 [← Real.rpow_one 2]; rw [← Real.rpow_add zero_lt_two]; ring_nf
    have hdiv : ((‖f + τ • g‖ + ‖f - τ • g‖) / 2) ^ q ≤
        (‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) / 2 := by
      rw [Real.div_rpow (by positivity) zero_le_two, div_le_iff₀ (by positivity)]
      calc (‖f + τ • g‖ + ‖f - τ • g‖) ^ q
          ≤ 2 ^ (q - 1) * (‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) := hnn
        _ = (‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) / 2 * 2 ^ q := by rw [h2q]; ring
    have hr := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr hq_pos.le)
    rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hr
  have hsqrt : ((‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) / 2) ^ q⁻¹ ≤ √(1 + C * τ ^ 2) := by
    have hdiv : (‖f + τ • g‖ ^ q + ‖f - τ • g‖ ^ q) / 2 ≤ (1 + C * τ ^ 2) ^ r := by linarith
    have hr := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr hq_pos.le)
    rw [← Real.rpow_mul (by positivity), show r * q⁻¹ = 1 / 2 by
      dsimp only [r]; field_simp [hq_pos.ne'], ← Real.sqrt_eq_rpow] at hr
    exact hr
  have hsqrt_le : √(1 + C * τ ^ 2) ≤ 1 + C / 2 * τ ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg (C * τ ^ 2)])
  have hchain := (hmean.trans hsqrt).trans hsqrt_le
  rw [Real.rpow_two]
  exact sub_le_iff_le_add.mpr (hchain.trans_eq (add_comm 1 (C / 2 * τ ^ 2)))

end TwoLeSmooth

section DualAndUnified

private lemma two_le_conjExponent_of_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    2 ≤ ENNReal.conjExponent p := by
  have hinv_p : 2⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp2
  have hinv_q : (ENNReal.conjExponent p)⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.HolderConjugate.one_sub_inv p (ENNReal.conjExponent p)]
    exact tsub_le_iff_left.mpr
      (by simpa [ENNReal.inv_two_add_inv_two, add_comm] using add_le_add_right hinv_p 2⁻¹)
  exact ENNReal.inv_le_inv.mp hinv_q

private noncomputable def lpDualEquivOfNeTop {α : Type*} {mα : MeasurableSpace α}
    (μ : Measure α) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℝ p μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ q μ) := by
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  let mkIso : ∀ (a b : ℝ≥0∞) [Fact (1 ≤ a)] [Fact (1 ≤ b)] [a.HolderConjugate b],
      a ≠ ∞ → Lp ℝ a μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ b μ) := fun a b _ _ _ ha_top ↦
    { toLinearMap := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ a b :
        Lp ℝ a μ →ₗ[ℝ] StrongDual ℝ (Lp ℝ b μ))
      norm_map' := fun g ↦ by
        set Λ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ a b g
        rw [ContinuousLinearMap.coe_coe, ← toReal_eNorm, ← toReal_eNorm]
        congr 1
        refine le_antisymm (Λ.opENorm_le_bound fun f ↦ ?_) ?_
        · rw [ContinuousLinearMap.lpPairing_eq_integral (ContinuousLinearMap.mul ℝ ℝ),
            Lp.eNorm_def, Lp.eNorm_def]
          exact TauCeti.enorm_integral_mul_le
        · rw [Lp.eNorm_def]
          exact (Lp.memLp g).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top ha_top fun σ hσ ↦
            Lp.enorm_integral_mul_le_of_apply_eq Λ hσ
              (ContinuousLinearMap.lpPairing_eq_integral (ContinuousLinearMap.mul ℝ ℝ) g _) }
  let T : Lp ℝ p μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ q μ) := mkIso p q hp_top
  let T' : Lp ℝ q μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ) := mkIso q p hq_top
  refine LinearIsometryEquiv.ofSurjective T fun Λ ↦ ?_
  let S := T.toLinearMap.range
  have hS : IsClosed (S : Set (StrongDual ℝ (Lp ℝ q μ))) :=
    T.isometry.isClosedEmbedding.isClosed_range
  suffices Λ ∈ S.topologicalClosure by rwa [hS.submodule_topologicalClosure_eq] at this
  rw [S.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro Ψ hΨ
  obtain ⟨f, rfl⟩ := surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) hq1 hq_top Ψ
  have hf : f = 0 := by
    apply T'.injective
    apply ContinuousLinearMap.ext
    intro g
    have hzero : (T g) f = 0 := hΨ (T g) (LinearMap.mem_range_self T.toLinearMap g)
    have h1 : (T g) f = ∫ x, g x * f x ∂μ :=
      ContinuousLinearMap.lpPairing_eq_integral (ContinuousLinearMap.mul ℝ ℝ) g f
    have h2 : (T' f) g = ∫ x, f x * g x ∂μ :=
      ContinuousLinearMap.lpPairing_eq_integral (ContinuousLinearMap.mul ℝ ℝ) f g
    rw [map_zero, zero_apply, h2, ← hzero, h1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (f x) (g x))
  simp [hf]

/-- For `1 < p ≤ 2`, `Lp ℝ p μ` is `p.toReal`-smooth. -/
theorem isQSmooth_of_le_two {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsQSmooth (Lp ℝ p μ) p.toReal := by
  set q : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hp2 (by norm_num)).ne
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hsm_dual : NormedSpace.IsQSmooth (StrongDual ℝ (Lp ℝ q μ)) p.toReal :=
    (isPowerConvex_of_two_le (two_le_conjExponent_of_le_two hp2) hq_top).isQSmooth_strongDual
      hpq_real.symm
  exact ((lpDualEquivOfNeTop μ p q hp1 hp_top).isQSmooth_iff p.toReal).mpr hsm_dual

/-- For `1 < p ≤ 2`, `Lp ℝ p μ` is modulus `2`-convex. -/
theorem isPowerConvex_two_of_le_two {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsPowerConvex (Lp ℝ p μ) 2 := by
  set q : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hp2 (by norm_num)).ne
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hconv_dual : NormedSpace.IsPowerConvex (StrongDual ℝ (Lp ℝ q μ)) 2 :=
    (isQSmooth_two_of_two_le (two_le_conjExponent_of_le_two hp2) hq_top).isPowerConvex_strongDual
      Real.HolderConjugate.two_two
  exact ((lpDualEquivOfNeTop μ p q hp1 hp_top).isPowerConvex_iff 2).mpr hconv_dual

/-- For `1 < p < ∞`, `Lp ℝ p μ` is modulus `(max p.toReal 2)`-convex. -/
theorem isPowerConvex {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsPowerConvex (Lp ℝ p μ) (max p.toReal 2) := by
  rcases le_total p 2 with hp2 | h2p
  · rw [max_eq_right (by simpa using ENNReal.toReal_mono (by norm_num) hp2)]
    exact isPowerConvex_two_of_le_two hp1 hp2
  · rw [max_eq_left (by simpa using ENNReal.toReal_mono hp_top h2p)]
    exact isPowerConvex_of_two_le h2p hp_top

/-- For `1 < p < ∞`, `Lp ℝ p μ` is `(max p.toReal 2)`-convex. -/
theorem isPConvex {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsPConvex (Lp ℝ p μ) (max p.toReal 2) :=
  (isPowerConvex hp1 hp_top).isPConvex_of_two_le (le_max_right _ _)

/-- For `1 < p < ∞`, `Lp ℝ p μ` is `(min p.toReal 2)`-smooth. -/
theorem isQSmooth {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsQSmooth (Lp ℝ p μ) (min p.toReal 2) := by
  rcases le_total p 2 with hp2 | h2p
  · rw [min_eq_left (by simpa using ENNReal.toReal_mono (by norm_num) hp2)]
    exact isQSmooth_of_le_two hp1 hp2
  · rw [min_eq_right (by simpa using ENNReal.toReal_mono hp_top h2p)]
    exact isQSmooth_two_of_two_le h2p hp_top

/-- For `1 < p < ∞`, `Lp ℝ p μ` has a smooth norm. -/
theorem isSmoothNorm {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsSmoothNorm (Lp ℝ p μ) :=
  (isQSmooth hp1 hp_top).isSmoothNorm

end DualAndUnified

end MeasureTheory.Lp

namespace lp

private lemma tsum_enorm_rpow_eq_of_summable {ι : Type*} {f : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun i ↦ ‖f i‖ ^ r) :
    (∑' i, ‖f i‖ₑ ^ r) = ENNReal.ofReal (∑' i, ‖f i‖ ^ r) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity : ∀ i, 0 ≤ ‖f i‖ ^ r) hsum]
  refine tsum_congr fun i ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  rfl

private noncomputable def lpEquivLpCount (ι : Type*) [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hmeas : ∀ s : Set ι, MeasurableSet s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ p (Measure.count : Measure ι) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hsm : ∀ f : ι → ℝ, AEStronglyMeasurable f (Measure.count : Measure ι) :=
    fun f ↦ Measurable.aestronglyMeasurable (fun _ _ ↦ hmeas _)
  have htsum_eq : ∀ f : lp (fun _ : ι ↦ ℝ) p,
      eLpNorm (f : ι → ℝ) p Measure.count =
        ENNReal.ofReal (∑' i, ‖(f : ι → ℝ) i‖ ^ p.toReal) ^ (1 / p.toReal) := fun f ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hsm f), lintegral_count]
    exact congrArg (· ^ (1 / p.toReal))
      (tsum_enorm_rpow_eq_of_summable hp_pos ((lp.memℓp f).summable hp_pos))
  have hmem : ∀ f : lp (fun _ : ι ↦ ℝ) p, MemLp (f : ι → ℝ) p Measure.count := fun f ↦ by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm Fact.out, htsum_eq f]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hmem_inv : ∀ g : MeasureTheory.Lp ℝ p Measure.count, Memℓp (g : ι → ℝ) p := fun g ↦ by
    refine memℓp_gen ?_
    have hlt := Lp.eLpNorm_lt_top g
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable g),
      lintegral_count] at hlt
    have hlt' : (∑' i, ‖g i‖ₑ ^ p.toReal) < ∞ := by
      by_contra! htop
      rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ∞ hlt
    have hcoe : (fun i ↦ ‖g i‖ₑ ^ p.toReal) =
        fun i ↦ ENNReal.ofNNReal (Real.toNNReal (‖g i‖ ^ p.toReal)) := by
      ext i
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g i)) hp_pos.le]
      rfl
    rw [hcoe] at hlt'
    exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt'.ne)).congr
      fun i ↦ Real.coe_toNNReal _ (by positivity)
  let e : lp (fun _ : ι ↦ ℝ) p ≃ₗ[ℝ] MeasureTheory.Lp ℝ p Measure.count :=
    { toFun := fun f ↦ (hmem f).toLp f
      invFun := fun g ↦ ⟨⇑g, hmem_inv g⟩
      left_inv := fun f ↦ by ext i; exact (Measure.ae_count_iff.mp (hmem f).coeFn_toLp) i
      right_inv := fun g ↦ Lp.ext (hmem ⟨⇑g, hmem_inv g⟩).coeFn_toLp
      map_add' := fun f₁ f₂ ↦ by rw [← MemLp.toLp_add]; rfl
      map_smul' := fun c f ↦ by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl }
  refine { e with norm_map' := fun f ↦ ?_ }
  change ‖(hmem f).toLp f‖ = ‖f‖
  have hlp : ‖f‖ = (∑' i, ‖(f : ι → ℝ) i‖ ^ p.toReal) ^ (1 / p.toReal) :=
    lp.norm_eq_tsum_rpow hp_pos f
  rw [Lp.norm_def, eLpNorm_congr_ae (hmem f).coeFn_toLp, htsum_eq f,
    ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg ((f : ι → ℝ) i)) p.toReal)
      (by positivity),
    ENNReal.toReal_ofReal (by positivity), hlp]

/-- For `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is modulus `(max p.toReal 2)`-convex. -/
theorem isPowerConvex {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsPowerConvex (lp (fun _ : ι ↦ ℝ) p) (max p.toReal 2) := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  exact ((lpEquivLpCount ι (fun _ ↦ trivial) p (zero_lt_one.trans hp1).ne' hp_top).isPowerConvex_iff
    (max p.toReal 2)).mpr (MeasureTheory.Lp.isPowerConvex hp1 hp_top)

/-- For `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is `(max p.toReal 2)`-convex. -/
theorem isPConvex {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsPConvex (lp (fun _ : ι ↦ ℝ) p) (max p.toReal 2) :=
  (isPowerConvex hp1 hp_top).isPConvex_of_two_le (le_max_right _ _)

/-- For `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is `(min p.toReal 2)`-smooth. -/
theorem isQSmooth {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsQSmooth (lp (fun _ : ι ↦ ℝ) p) (min p.toReal 2) := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  exact ((lpEquivLpCount ι (fun _ ↦ trivial) p (zero_lt_one.trans hp1).ne' hp_top).isQSmooth_iff
    (min p.toReal 2)).mpr (MeasureTheory.Lp.isQSmooth hp1 hp_top)

/-- For `1 < p < ∞`, `lp (fun _ : ι ↦ ℝ) p` has a smooth norm. -/
theorem isSmoothNorm {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsSmoothNorm (lp (fun _ : ι ↦ ℝ) p) :=
  (isQSmooth hp1 hp_top).isSmoothNorm

/-- Explicit coordinate evaluation of the $q$-duality map `NormedSpace.dualityMapP q` on
`lp (fun _ : ι ↦ ℝ) p` for `1 < p < ∞` and `q : ℝ`. -/
theorem dualityMapP_apply {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {q : ℝ}
    [NormedSpace.IsSmoothNorm (lp (fun _ : ι ↦ ℝ) p)] (x y : lp (fun _ : ι ↦ ℝ) p) :
    NormedSpace.dualityMapP q x y =
      ‖x‖ ^ (q - p.toReal) * ∑' i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i := by
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hr_pos : 0 < p.toReal := by linarith
  have hr1_pos : 0 < p.toReal - 1 := by linarith
  set r : ℝ := p.toReal
  set p' : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp1).ne
  have hrr' : r.HolderConjugate p'.toReal := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'_top
  have hr'_pos : 0 < p'.toReal := hrr'.symm.pos
  let a : ι → ℝ := fun i ↦ |x i| ^ (r - 1) * Real.sign (x i)
  have ha_rpow : ∀ i, ‖a i‖ ^ p'.toReal ≤ ‖x i‖ ^ r := fun i ↦ by
    have hsign : |Real.sign (x i)| ≤ 1 := by
      rcases Real.sign_apply_eq (x i) with h | h | h <;> simp [h]
    have ha_norm : ‖a i‖ ≤ |x i| ^ (r - 1) := by
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) hsign
    exact (Real.rpow_le_rpow (norm_nonneg _) ha_norm hr'_pos.le).trans_eq
      (by rw [← Real.rpow_mul (abs_nonneg _), hrr'.sub_one_mul_conj, Real.norm_eq_abs])
  let a₀ : lp (fun _ : ι ↦ ℝ) p' := ⟨a, memℓp_gen
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) ha_rpow ((lp.memℓp x).summable hr_pos))⟩
  let f₀ : StrongDual ℝ (lp (fun _ : ι ↦ ℝ) p) := lp.dualEquiv ℝ ι p' p hp_top a₀
  have hsign_mul : ∀ t : ℝ, Real.sign t * t = |t| := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
    · simp
    · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
  have hf₀_mem : f₀ ∈ NormedSpace.dualitySetP r x := by
    rw [NormedSpace.mem_dualitySetP_iff_norm_le_of_one_lt hr1]
    refine ⟨?_, ?_⟩
    · rw [lp.dualEquiv_apply]
      have hterm : (fun i ↦ a₀ i * x i) = fun i ↦ ‖x i‖ ^ r := by
        ext i; dsimp only [a₀, a]
        rw [lp.coe_mk, mul_assoc, hsign_mul (x i), ← Real.norm_eq_abs]
        rcases eq_or_lt_of_le (norm_nonneg (x i)) with hi0 | hi_pos
        · rw [← hi0, Real.zero_rpow hr1_pos.ne', Real.zero_rpow hr_pos.ne', zero_mul]
        · nth_rw 2 [← Real.rpow_one ‖x i‖]; rw [← Real.rpow_add hi_pos]; ring_nf
      rw [hterm, ← lp.norm_rpow_eq_tsum hr_pos x]
    · rw [(lp.dualEquiv ℝ ι p' p hp_top).norm_map a₀, lp.norm_eq_tsum_rpow hr'_pos a₀]
      have hsum_le : ∑' i, ‖a₀ i‖ ^ p'.toReal ≤ ‖x‖ ^ r := by
        rw [lp.norm_rpow_eq_tsum hr_pos x]
        exact ((lp.memℓp a₀).summable hr'_pos).tsum_le_tsum ha_rpow ((lp.memℓp x).summable hr_pos)
      have hp1' := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsum_le
        (by positivity : 0 ≤ 1 / p'.toReal)
      rwa [← Real.rpow_mul (norm_nonneg x), mul_one_div, hrr'.div_conj_eq_sub_one] at hp1'
  have hJr : NormedSpace.dualityMapP r x = f₀ :=
    (NormedSpace.eq_dualityMapP_of_mem_dualitySetP hr1 hf₀_mem).symm
  have hf₀_y : f₀ y = ∑' i, |x i| ^ (r - 1) * Real.sign (x i) * y i :=
    lp.dualEquiv_apply hp_top a₀ y
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · obtain rfl : x = 0 := lp.norm_eq_zero_iff.mp hx0.symm
    simp [Real.zero_rpow hr1_pos.ne']
  · have hJq : NormedSpace.dualityMapP q x = ‖x‖ ^ (q - r) • NormedSpace.dualityMapP r x := by
      rw [NormedSpace.dualityMapP_def, NormedSpace.dualityMapP_def, smul_smul,
        ← Real.rpow_add hx_pos]; ring_nf
    rw [hJq, smul_apply, smul_eq_mul, hJr, hf₀_y]

end lp
