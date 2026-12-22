module

public import PaperLib.Analysis.Semigroups.Approximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Banach-Space Approximation Sequences and Varying-Space Trotter–Kato Convergence

This module develops general Banach-space approximation sequences $(Z_n, P_n, E_n)$ approximating
a real normed or Banach space $Z$, together with growth-bound transfer, strong-operator-topology
(SOT) operator-norm upper bounds, the varying-space Ito–Kappel Trotter–Kato approximation theorem
([ItoK98, Theorem 2.1]), the core-consistency generation-convergence criterion
([ItoK98, Proposition 3.1]), and domain-authentic Hilbert-space and sharpness witnesses.

## Main declarations

* `SemigroupTheory.IsApproxSequence`, `SemigroupTheory.TendstoApprox`,
  `SemigroupTheory.TendstoSemigroupSOT`: approximation-sequence predicates and APIs, including
  `tendstoApprox_proj`, linear combinations, and `tendstoSemigroupSOT_iff_proj`.
* `SemigroupTheory.norm_realOperator_le_of_tendstoSemigroupSOT_of_tendsto`,
  `SemigroupTheory.hasGrowthBound_of_tendstoSemigroupSOT_of_tendsto`,
  `SemigroupTheory.hasGrowthBound_of_tendstoSemigroupSOT_of_cauchySeq`,
  `SemigroupTheory.hasGrowthBound_of_tendstoSemigroupSOT_of_hasGrowthBound_cauchySeq_nontrivial`:
  explicit-limit and Cauchy-sequence growth-bound transfer theorems.
* `SemigroupTheory.norm_le_mul_of_tendsto_embed_of_tendsto_norm`,
  `SemigroupTheory.norm_le_mul_of_tendsto_embed_of_eventually_norm_le`,
  `SemigroupTheory.exists_norm_le_of_tendsto_embed`: SOT operator-norm upper bounds and
  Banach–Steinhaus uniform boundedness.
* `SemigroupTheory.tendstoUniformlyOn_realOperator_of_tendsto_resolvent`,
  `SemigroupTheory.tendstoSemigroupSOT_of_tendsto_resolvent`,
  `SemigroupTheory.tendsto_resolvent_of_tendstoSemigroupSOT`,
  `SemigroupTheory.tendstoSemigroupSOT_iff_tendsto_resolvent`: varying-space Ito–Kappel
  Trotter–Kato theorem and Laplace converse equivalence.
* `SemigroupTheory.dense_of_dense_smul_sub_generator`,
  `SemigroupTheory.tendsto_resolvent_of_core_consistency`,
  `SemigroupTheory.tendstoSemigroupSOT_of_core_consistency`,
  `SemigroupTheory.tendstoUniformlyOn_realOperator_of_core_consistency`: core-consistency
  resolvent and semigroup convergence criteria.
* `SemigroupTheory.lpTwoTruncProj`, `SemigroupTheory.lpTwoZeroEmbed`,
  `SemigroupTheory.lpTwoTruncDiagSemigroup`, `SemigroupTheory.lpTwoDiagSemigroup`,
  `SemigroupTheory.lpTwo_diag_trotter_kato_witness`,
  `SemigroupTheory.lpTwoSpuriousTailEmbed_not_tendsto_proj_comp`: concrete $\ell^2$
  approximation witness and spurious-tail sharpness counterexample.

## References

* Birgit Hillebrecht, Benjamin Unger, *Prediction error certification for PINNs: Theory,
  computation, and application to Stokes flow*, arXiv:2508.07994 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped ENNReal NNReal Topology
namespace SemigroupTheory
open TauCeti.Semigroups
/-! ### 1. Approximation sequences and varying-space SOT convergence -/
section ApproxSequence
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Zₙ : ℕ → Type*} [∀ n, NormedAddCommGroup (Zₙ n)] [∀ n, NormedSpace ℝ (Zₙ n)]

/-- A sequence `(Zₙ n, Pₙ n, Eₙ n)` is a `(μp, μe)`-approximation sequence for `Z` if `0 < μp`,
`0 < μe`, `Pₙ n (Eₙ n w) = w`, `‖Pₙ n z‖ → ‖z‖`, `‖Pₙ n‖ ≤ μp`, and `‖Eₙ n‖ ≤ μe`. -/
def IsApproxSequence (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (Eₙ : ∀ n, Zₙ n →L[ℝ] Z)
    (μp μe : ℝ) : Prop :=
  0 < μp ∧ 0 < μe ∧ (∀ n w, Pₙ n (Eₙ n w) = w) ∧
    (∀ z : Z, Tendsto (fun n ↦ ‖Pₙ n z‖) atTop (𝓝 ‖z‖)) ∧
    (∀ n, ‖Pₙ n‖ ≤ μp) ∧ (∀ n, ‖Eₙ n‖ ≤ μe)

/-- Definitional unfolding of `IsApproxSequence`. -/
theorem isApproxSequence_def (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (Eₙ : ∀ n, Zₙ n →L[ℝ] Z) (μp μe : ℝ) :
    IsApproxSequence Pₙ Eₙ μp μe =
      (0 < μp ∧ 0 < μe ∧ (∀ n w, Pₙ n (Eₙ n w) = w) ∧
        (∀ z : Z, Tendsto (fun n ↦ ‖Pₙ n z‖) atTop (𝓝 ‖z‖)) ∧
        (∀ n, ‖Pₙ n‖ ≤ μp) ∧ (∀ n, ‖Eₙ n‖ ≤ μe)) := (rfl)

@[simp, grind =]
theorem isApproxSequence_iff (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (Eₙ : ∀ n, Zₙ n →L[ℝ] Z) (μp μe : ℝ) :
    IsApproxSequence Pₙ Eₙ μp μe ↔
      0 < μp ∧ 0 < μe ∧ (∀ n w, Pₙ n (Eₙ n w) = w) ∧
        (∀ z : Z, Tendsto (fun n ↦ ‖Pₙ n z‖) atTop (𝓝 ‖z‖)) ∧
        (∀ n, ‖Pₙ n‖ ≤ μp) ∧ (∀ n, ‖Eₙ n‖ ≤ μe) := (Iff.rfl)

namespace IsApproxSequence

variable {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {μp μe : ℝ}

/-- Positivity of the projection norm bound. -/
theorem pos_proj (h : IsApproxSequence Pₙ Eₙ μp μe) : 0 < μp := h.1

/-- Positivity of the extension norm bound. -/
theorem pos_embed (h : IsApproxSequence Pₙ Eₙ μp μe) : 0 < μe := h.2.1

/-- Right-inverse identity `Pₙ n (Eₙ n w) = w`. -/
theorem proj_embed (h : IsApproxSequence Pₙ Eₙ μp μe) (n : ℕ) (w : Zₙ n) :
    Pₙ n (Eₙ n w) = w := h.2.2.1 n w

/-- Operator-level right-inverse identity `(Pₙ n).comp (Eₙ n) = id`. -/
theorem proj_comp_embed (h : IsApproxSequence Pₙ Eₙ μp μe) (n : ℕ) :
    (Pₙ n).comp (Eₙ n) = ContinuousLinearMap.id ℝ (Zₙ n) :=
  ContinuousLinearMap.ext (h.proj_embed n)

/-- Asymptotic norm preservation `‖Pₙ n z‖ → ‖z‖`. -/
theorem tendsto_norm_proj (h : IsApproxSequence Pₙ Eₙ μp μe) (z : Z) :
    Tendsto (fun n ↦ ‖Pₙ n z‖) atTop (𝓝 ‖z‖) := h.2.2.2.1 z

/-- Uniform projection operator-norm bound `‖Pₙ n‖ ≤ μp`. -/
theorem norm_proj_le (h : IsApproxSequence Pₙ Eₙ μp μe) (n : ℕ) : ‖Pₙ n‖ ≤ μp := h.2.2.2.2.1 n

/-- Uniform extension operator-norm bound `‖Eₙ n‖ ≤ μe`. -/
theorem norm_embed_le (h : IsApproxSequence Pₙ Eₙ μp μe) (n : ℕ) : ‖Eₙ n‖ ≤ μe := h.2.2.2.2.2 n

/-- Whenever some approximating space `Zₙ n` is nontrivial, `Pₙ n ∘ Eₙ n = id` forces
`1 ≤ μp * μe`. -/
theorem one_le_mul_of_nontrivial (h : IsApproxSequence Pₙ Eₙ μp μe) (n : ℕ)
    [Nontrivial (Zₙ n)] : 1 ≤ μp * μe := by
  calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ (Zₙ n)‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖(Pₙ n).comp (Eₙ n)‖ := by rw [h.proj_comp_embed n]
    _ ≤ ‖Pₙ n‖ * ‖Eₙ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ μp * μe := mul_le_mul (h.norm_proj_le n) (h.norm_embed_le n) (norm_nonneg _) h.pos_proj.le

/-- Whenever the limit space `Z` is nontrivial, asymptotic norm preservation forces `1 ≤ μp`. -/
theorem one_le_proj_of_nontrivial (h : IsApproxSequence Pₙ Eₙ μp μe) [Nontrivial Z] : 1 ≤ μp := by
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hle : ‖z‖ ≤ μp * ‖z‖ :=
    le_of_tendsto (h.tendsto_norm_proj z) <|
      Eventually.of_forall fun n ↦
        ((Pₙ n).le_opNorm z).trans (mul_le_mul_of_nonneg_right (h.norm_proj_le n) hz_pos.le)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hz_pos

/-- Whenever `Z` is nontrivial, at least one approximating space `Zₙ n` is nontrivial. -/
theorem exists_nontrivial_of_nontrivial (h : IsApproxSequence Pₙ Eₙ μp μe) [Nontrivial Z] :
    ∃ n, Nontrivial (Zₙ n) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  obtain ⟨n, hn⟩ :=
    ((h.tendsto_norm_proj z).eventually (Ioi_mem_nhds (norm_pos_iff.mpr hz))).exists
  exact ⟨n, ⟨⟨Pₙ n z, 0, fun h0 ↦ by simp [h0] at hn⟩⟩⟩

end IsApproxSequence

/-- Varying-space approximation convergence `xₙ n → x`: `‖Pₙ n x - xₙ n‖ → 0` as `n → ∞`. -/
def TendstoApprox (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (xₙ : ∀ n, Zₙ n) (x : Z) : Prop :=
  Tendsto (fun n ↦ ‖Pₙ n x - xₙ n‖) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoApprox`. -/
theorem tendstoApprox_def (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (xₙ : ∀ n, Zₙ n) (x : Z) :
    TendstoApprox Pₙ xₙ x = Tendsto (fun n ↦ ‖Pₙ n x - xₙ n‖) atTop (𝓝 0) := (rfl)

@[simp, grind =]
theorem tendstoApprox_iff (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (xₙ : ∀ n, Zₙ n) (x : Z) :
    TendstoApprox Pₙ xₙ x ↔ Tendsto (fun n ↦ ‖Pₙ n x - xₙ n‖) atTop (𝓝 0) := (Iff.rfl)

/-- The canonical projection sequence `n ↦ Pₙ n x` always approximates `x`. -/
theorem tendstoApprox_proj (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (x : Z) :
    TendstoApprox Pₙ (fun n ↦ Pₙ n x) x := by simp

/-- The zero sequence approximates `0`. -/
theorem tendstoApprox_zero (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) : TendstoApprox Pₙ (fun _ ↦ 0) 0 := by simp

namespace TendstoApprox

variable {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {xₙ yₙ : ∀ n, Zₙ n} {x y : Z}

/-- Varying-space approximation convergence is preserved under addition. -/
theorem add (hx : TendstoApprox Pₙ xₙ x) (hy : TendstoApprox Pₙ yₙ y) :
    TendstoApprox Pₙ (fun n ↦ xₙ n + yₙ n) (x + y) := by
  rw [tendstoApprox_iff] at hx hy ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hx.add hy)
  calc ‖Pₙ n (x + y) - (xₙ n + yₙ n)‖
      = ‖(Pₙ n x - xₙ n) + (Pₙ n y - yₙ n)‖ := by rw [map_add]; abel_nf
    _ ≤ ‖Pₙ n x - xₙ n‖ + ‖Pₙ n y - yₙ n‖ := norm_add_le _ _

/-- Varying-space approximation convergence is preserved under negation. -/
theorem neg (hx : TendstoApprox Pₙ xₙ x) : TendstoApprox Pₙ (fun n ↦ -xₙ n) (-x) := by
  rw [tendstoApprox_iff] at hx ⊢
  exact hx.congr fun n ↦ by rw [map_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]

/-- Varying-space approximation convergence is preserved under subtraction. -/
theorem sub (hx : TendstoApprox Pₙ xₙ x) (hy : TendstoApprox Pₙ yₙ y) :
    TendstoApprox Pₙ (fun n ↦ xₙ n - yₙ n) (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Varying-space approximation convergence is preserved under real scalar multiplication. -/
theorem smul (hx : TendstoApprox Pₙ xₙ x) (c : ℝ) :
    TendstoApprox Pₙ (fun n ↦ c • xₙ n) (c • x) := by
  rw [tendstoApprox_iff] at hx ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hx.const_mul |c|)
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- Under `‖Pₙ n x‖ → ‖x‖`, any approximating sequence `xₙ` for `x` satisfies `‖xₙ n‖ → ‖x‖`. -/
theorem tendsto_norm (hnorm : Tendsto (fun n ↦ ‖Pₙ n x‖) atTop (𝓝 ‖x‖))
    (hx : TendstoApprox Pₙ xₙ x) : Tendsto (fun n ↦ ‖xₙ n‖) atTop (𝓝 ‖x‖) := by
  have hdiff : Tendsto (fun n ↦ ‖xₙ n‖ - ‖Pₙ n x‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hx
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le (Pₙ n x) (xₙ n)
  simpa using hdiff.add hnorm

end TendstoApprox

/-- If `Pₙ n ∘ Eₙ n = id`, `‖Pₙ n‖ ≤ μp`, and `Eₙ n (xₙ n) → x`, then `xₙ` approximates `x`. -/
theorem tendstoApprox_of_tendsto_embed {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {μp : ℝ} (hPE : ∀ n w, Pₙ n (Eₙ n w) = w) (hP : ∀ n, ‖Pₙ n‖ ≤ μp)
    {xₙ : ∀ n, Zₙ n} {x : Z} (hE : Tendsto (fun n ↦ Eₙ n (xₙ n)) atTop (𝓝 x)) :
    TendstoApprox Pₙ xₙ x := by
  rw [tendstoApprox_iff]
  have hμp : 0 ≤ μp := (norm_nonneg (Pₙ 0)).trans (hP 0)
  have hzero : Tendsto (fun n ↦ μp * ‖x - Eₙ n (xₙ n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hE).congr fun n ↦ norm_sub_rev _ _).const_mul μp
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  calc ‖Pₙ n x - xₙ n‖ = ‖Pₙ n (x - Eₙ n (xₙ n))‖ := by rw [map_sub, hPE n (xₙ n)]
    _ ≤ μp * ‖x - Eₙ n (xₙ n)‖ := (Pₙ n).le_of_opNorm_le (hP n) _

/-- If `‖Eₙ n‖ ≤ μe`, `Eₙ n (Pₙ n x) → x`, and `xₙ` approximates `x`, then `Eₙ n (xₙ n) → x`. -/
theorem TendstoApprox.tendsto_embed_of_proj {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {μe : ℝ} (hE : ∀ n, ‖Eₙ n‖ ≤ μe) {xₙ : ∀ n, Zₙ n} {x : Z}
    (hEP : Tendsto (fun n ↦ Eₙ n (Pₙ n x)) atTop (𝓝 x)) (hx : TendstoApprox Pₙ xₙ x) :
    Tendsto (fun n ↦ Eₙ n (xₙ n)) atTop (𝓝 x) := by
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  have hdiff : Tendsto (fun n ↦ Eₙ n (xₙ n) - Eₙ n (Pₙ n x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hx.const_mul μe)
    rw [← map_sub, norm_sub_rev]
    exact (Eₙ n).le_of_opNorm_le (hE n) _
  simpa using hdiff.add hEP

/-- Varying-space SOT convergence `Sₙ → S`: for all `t : ℝ≥0`, `xₙ`, `x` with
`TendstoApprox Pₙ xₙ x`, `Eₙ n (Sₙ n t (xₙ n)) → S t x`. -/
def TendstoSemigroupSOT (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (Eₙ : ∀ n, Zₙ n →L[ℝ] Z)
    (Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)) (S : StronglyContinuousSemigroup Z) : Prop :=
  ∀ (t : ℝ≥0) (xₙ : ∀ n, Zₙ n) (x : Z),
    TendstoApprox Pₙ xₙ x → Tendsto (fun n ↦ Eₙ n (Sₙ n t (xₙ n))) atTop (𝓝 (S t x))

/-- Definitional unfolding of `TendstoSemigroupSOT`. -/
theorem tendstoSemigroupSOT_def (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (Eₙ : ∀ n, Zₙ n →L[ℝ] Z)
    (Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)) (S : StronglyContinuousSemigroup Z) :
    TendstoSemigroupSOT Pₙ Eₙ Sₙ S =
      (∀ (t : ℝ≥0) (xₙ : ∀ n, Zₙ n) (x : Z),
        TendstoApprox Pₙ xₙ x → Tendsto (fun n ↦ Eₙ n (Sₙ n t (xₙ n))) atTop (𝓝 (S t x))) := (rfl)

@[simp, grind =]
theorem tendstoSemigroupSOT_iff (Pₙ : ∀ n, Z →L[ℝ] Zₙ n) (Eₙ : ∀ n, Zₙ n →L[ℝ] Z)
    (Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)) (S : StronglyContinuousSemigroup Z) :
    TendstoSemigroupSOT Pₙ Eₙ Sₙ S ↔
      ∀ (t : ℝ≥0) (xₙ : ∀ n, Zₙ n) (x : Z),
        TendstoApprox Pₙ xₙ x → Tendsto (fun n ↦ Eₙ n (Sₙ n t (xₙ n))) atTop (𝓝 (S t x)) :=
  (Iff.rfl)

/-- Specializing `TendstoSemigroupSOT` to the canonical projections `xₙ n := Pₙ n x`. -/
theorem TendstoSemigroupSOT.tendsto_proj {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    (h : TendstoSemigroupSOT Pₙ Eₙ Sₙ S) (t : ℝ≥0) (x : Z) :
    Tendsto (fun n ↦ Eₙ n (Sₙ n t (Pₙ n x))) atTop (𝓝 (S t x)) :=
  h t (fun n ↦ Pₙ n x) x (tendstoApprox_proj Pₙ x)

/-- Real-time form of `TendstoSemigroupSOT` for every `t : ℝ`. -/
theorem TendstoSemigroupSOT.tendsto_realOperator {Pₙ : ∀ n, Z →L[ℝ] Zₙ n}
    {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {S : StronglyContinuousSemigroup Z} (h : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (t : ℝ) {xₙ : ∀ n, Zₙ n} {x : Z} (hx : TendstoApprox Pₙ xₙ x) :
    Tendsto (fun n ↦ Eₙ n ((Sₙ n).realOperator t (xₙ n))) atTop (𝓝 (S.realOperator t x)) := by
  simpa only [StronglyContinuousSemigroup.realOperator_def] using h t.toNNReal xₙ x hx

/-- Under `‖Eₙ n‖ ≤ μe` and local uniform bounds on `[0, T]`, `TendstoSemigroupSOT` is equivalent
to convergence on canonical projections `Pₙ n x`. -/
theorem tendstoSemigroupSOT_iff_proj {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    (Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)) (S : StronglyContinuousSemigroup Z)
    {μe : ℝ} (hE : ∀ n, ‖Eₙ n‖ ≤ μe)
    (hS_bdd : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ‖(Sₙ n).realOperator t‖ ≤ C) :
    TendstoSemigroupSOT Pₙ Eₙ Sₙ S ↔
      ∀ (t : ℝ≥0) (x : Z), Tendsto (fun n ↦ Eₙ n (Sₙ n t (Pₙ n x))) atTop (𝓝 (S t x)) := by
  refine ⟨fun h ↦ h.tendsto_proj, fun hproj t xₙ x hx ↦ ?_⟩
  obtain ⟨C, hC⟩ := hS_bdd (t : ℝ) t.coe_nonneg
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((Sₙ 0).realOperator t)).trans (hC 0 (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩)
  have hdiff : Tendsto (fun n ↦ Eₙ n (Sₙ n t (xₙ n)) - Eₙ n (Sₙ n t (Pₙ n x))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hx.const_mul (μe * C))
    calc ‖Eₙ n (Sₙ n t (xₙ n)) - Eₙ n (Sₙ n t (Pₙ n x))‖
        = ‖Eₙ n (Sₙ n t (Pₙ n x - xₙ n))‖ := by
          rw [← map_sub, ← map_sub, ← neg_sub (Pₙ n x), map_neg, map_neg, norm_neg]
      _ ≤ μe * (C * ‖Pₙ n x - xₙ n‖) := by
          refine ((Eₙ n).le_of_opNorm_le (hE n) _).trans (mul_le_mul_of_nonneg_left ?_ hμe)
          rw [← StronglyContinuousSemigroup.realOperator_coe]
          exact ((Sₙ n).realOperator t).le_of_opNorm_le (hC n (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩) _
      _ = μe * C * ‖Pₙ n x - xₙ n‖ := by ring
  simpa using hdiff.add (hproj t x)

end ApproxSequence

/-! ### 2. Growth-bound transfer under approximation convergence -/

section GrowthBoundTransfer

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Zₙ : ℕ → Type*} [∀ n, NormedAddCommGroup (Zₙ n)] [∀ n, NormedSpace ℝ (Zₙ n)]

private theorem norm_realOperator_le_embed_mul_of_tendsto
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe M ω : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hM_nn : ∀ n, 0 ≤ Mₙ n)
    (hbound : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖(Sₙ n).realOperator t‖ ≤ Mₙ n * Real.exp (ωₙ n * t))
    (hM : Tendsto Mₙ atTop (𝓝 M)) (hω : Tendsto ωₙ atTop (𝓝 ω)) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t‖ ≤ (μe * M) * Real.exp (ω * t) := by
  have hM0 : 0 ≤ M := ge_of_tendsto hM (Eventually.of_forall hM_nn)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [happrox.pos_embed.le]) fun x ↦ ?_
  have hlim_lhs : Tendsto (fun n ↦ ‖Eₙ n (Sₙ n t.toNNReal (Pₙ n x))‖) atTop
      (𝓝 ‖S.realOperator t x‖) := by
    simpa only [← StronglyContinuousSemigroup.realOperator_def] using
      (hSOT.tendsto_proj t.toNNReal x).norm
  have hlim_rhs : Tendsto (fun n ↦ μe * Mₙ n * Real.exp (ωₙ n * t) * ‖Pₙ n x‖) atTop
      (𝓝 (μe * M * Real.exp (ω * t) * ‖x‖)) :=
    (((hM.const_mul μe).mul ((Real.continuous_exp.tendsto _).comp (hω.mul_const t))).mul
      (happrox.tendsto_norm_proj x))
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  calc ‖Eₙ n (Sₙ n t.toNNReal (Pₙ n x))‖
      ≤ μe * ((Mₙ n * Real.exp (ωₙ n * t)) * ‖Pₙ n x‖) := by
        refine ((Eₙ n).le_of_opNorm_le (happrox.norm_embed_le n) _).trans
          (mul_le_mul_of_nonneg_left ?_ happrox.pos_embed.le)
        rw [← StronglyContinuousSemigroup.realOperator_def]
        exact (((Sₙ n).realOperator t).le_of_opNorm_le (hbound n t ht) _)
    _ = μe * Mₙ n * Real.exp (ωₙ n * t) * ‖Pₙ n x‖ := by ring

/-- **Explicit-limit growth-bound transfer**: under an approximation sequence `(Pₙ, Eₙ)` with
constants `(μp, μe)` and SOT semigroup convergence `Sₙ → S`, if `0 ≤ Mₙ n`,
`‖(Sₙ n).realOperator t‖ ≤ Mₙ n * exp (ωₙ n * t)`, `Mₙ → M`, and `ωₙ → ω`, then
`‖S.realOperator t‖ ≤ (μp * μe * M) * exp (ω * t)` for all `t ≥ 0`. -/
theorem norm_realOperator_le_of_tendstoSemigroupSOT_of_tendsto
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe M ω : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hM_nn : ∀ n, 0 ≤ Mₙ n)
    (hbound : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖(Sₙ n).realOperator t‖ ≤ Mₙ n * Real.exp (ωₙ n * t))
    (hM : Tendsto Mₙ atTop (𝓝 M)) (hω : Tendsto ωₙ atTop (𝓝 ω)) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t‖ ≤ (μp * μe * M) * Real.exp (ω * t) := by
  have hM0 : 0 ≤ M := ge_of_tendsto hM (Eventually.of_forall hM_nn)
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · have hzero : S.realOperator t = 0 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg happrox.pos_proj.le happrox.pos_embed.le) hM0)
      (Real.exp_nonneg _)
  · refine (norm_realOperator_le_embed_mul_of_tendsto happrox hSOT hM_nn hbound hM hω ht).trans ?_
    have hcoeff : μe * M ≤ μp * μe * M := by
      calc μe * M = 1 * (μe * M) := (one_mul _).symm
        _ ≤ μp * (μe * M) := mul_le_mul_of_nonneg_right
            happrox.one_le_proj_of_nontrivial (mul_nonneg happrox.pos_embed.le hM0)
        _ = μp * μe * M := by ring
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)

/-- Overload of `norm_realOperator_le_of_tendstoSemigroupSOT_of_tendsto` taking bundled
`(Sₙ n).HasGrowthBound (ωₙ n) (Mₙ n)` hypotheses. -/
theorem norm_realOperator_le_of_tendstoSemigroupSOT_of_hasGrowthBound_tendsto
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe M ω : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hb : ∀ n, (Sₙ n).HasGrowthBound (ωₙ n) (Mₙ n))
    (hM : Tendsto Mₙ atTop (𝓝 M)) (hω : Tendsto ωₙ atTop (𝓝 ω)) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t‖ ≤ (μp * μe * M) * Real.exp (ω * t) :=
  norm_realOperator_le_of_tendstoSemigroupSOT_of_tendsto happrox hSOT
    (fun n ↦ zero_le_one.trans (hb n).one_le) (fun n t ht' ↦ (hb n).bound t ht') hM hω ht

/-- Explicit-limit growth-bound transfer producing `S.HasGrowthBound ω (μp * μe * M)` when
`1 ≤ μp * μe * M`. -/
theorem hasGrowthBound_of_tendstoSemigroupSOT_of_tendsto
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe M ω : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hM_nn : ∀ n, 0 ≤ Mₙ n)
    (hbound : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖(Sₙ n).realOperator t‖ ≤ Mₙ n * Real.exp (ωₙ n * t))
    (hM : Tendsto Mₙ atTop (𝓝 M)) (hω : Tendsto ωₙ atTop (𝓝 ω)) (hM_one : 1 ≤ μp * μe * M) :
    S.HasGrowthBound ω (μp * μe * M) :=
  S.hasGrowthBound_of_bound hM_one fun _ ht ↦
    norm_realOperator_le_of_tendstoSemigroupSOT_of_tendsto happrox hSOT hM_nn hbound hM hω ht

/-- When `(Sₙ n).HasGrowthBound (ωₙ n) (Mₙ n)` holds with `Mₙ → M` and `ωₙ → ω`, and some
`Zₙ k` is nontrivial, `S` inherits `S.HasGrowthBound ω (μp * μe * M)`. -/
theorem hasGrowthBound_of_tendstoSemigroupSOT_of_nontrivial
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe M ω : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hb : ∀ n, (Sₙ n).HasGrowthBound (ωₙ n) (Mₙ n))
    (hM : Tendsto Mₙ atTop (𝓝 M)) (hω : Tendsto ωₙ atTop (𝓝 ω))
    (hk : ∃ k, Nontrivial (Zₙ k)) : S.HasGrowthBound ω (μp * μe * M) := by
  obtain ⟨k, _⟩ := hk
  have hμ_ge : 1 ≤ μp * μe := happrox.one_le_mul_of_nontrivial k
  have hM_ge : 1 ≤ M := ge_of_tendsto hM (Eventually.of_forall fun n ↦ (hb n).one_le)
  have hprod : 1 ≤ μp * μe * M := by
    simpa only [one_mul] using mul_le_mul hμ_ge hM_ge zero_le_one (zero_le_one.trans hμ_ge)
  exact hasGrowthBound_of_tendstoSemigroupSOT_of_tendsto happrox hSOT
    (fun n ↦ zero_le_one.trans (hb n).one_le) (fun n t ht ↦ (hb n).bound t ht) hM hω hprod

/-- **Cauchy-sequence growth-bound transfer**: if `(Mₙ)` and `(ωₙ)` are Cauchy sequences in `ℝ`,
then `‖S.realOperator t‖ ≤ (μp * μe * limUnder atTop Mₙ) * exp (limUnder atTop ωₙ * t)`
for all `t ≥ 0`. -/
theorem norm_realOperator_le_of_tendstoSemigroupSOT_of_cauchySeq
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hM_nn : ∀ n, 0 ≤ Mₙ n)
    (hbound : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖(Sₙ n).realOperator t‖ ≤ Mₙ n * Real.exp (ωₙ n * t))
    (hM_cauchy : CauchySeq Mₙ) (hω_cauchy : CauchySeq ωₙ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t‖ ≤ (μp * μe * limUnder atTop Mₙ) * Real.exp (limUnder atTop ωₙ * t) :=
  norm_realOperator_le_of_tendstoSemigroupSOT_of_tendsto happrox hSOT hM_nn hbound
    (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hM_cauchy))
    (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hω_cauchy)) ht

/-- Cauchy-sequence growth-bound transfer yielding `S.HasGrowthBound` when
`1 ≤ μp * μe * limUnder atTop Mₙ`. -/
theorem hasGrowthBound_of_tendstoSemigroupSOT_of_cauchySeq
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hM_nn : ∀ n, 0 ≤ Mₙ n)
    (hbound : ∀ n, ∀ t : ℝ, 0 ≤ t → ‖(Sₙ n).realOperator t‖ ≤ Mₙ n * Real.exp (ωₙ n * t))
    (hM_cauchy : CauchySeq Mₙ) (hω_cauchy : CauchySeq ωₙ)
    (hM_one : 1 ≤ μp * μe * limUnder atTop Mₙ) :
    S.HasGrowthBound (limUnder atTop ωₙ) (μp * μe * limUnder atTop Mₙ) :=
  hasGrowthBound_of_tendstoSemigroupSOT_of_tendsto happrox hSOT hM_nn hbound
    (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hM_cauchy))
    (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hω_cauchy)) hM_one

/-- Cauchy-sequence growth-bound transfer taking `(Sₙ n).HasGrowthBound (ωₙ n) (Mₙ n)` and a
nontrivial approximating space `Zₙ k`. -/
theorem hasGrowthBound_of_tendstoSemigroupSOT_of_hasGrowthBound_cauchySeq_nontrivial
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)} {S : StronglyContinuousSemigroup Z}
    {μp μe : ℝ} {Mₙ ωₙ : ℕ → ℝ}
    (happrox : IsApproxSequence Pₙ Eₙ μp μe) (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S)
    (hb : ∀ n, (Sₙ n).HasGrowthBound (ωₙ n) (Mₙ n))
    (hM_cauchy : CauchySeq Mₙ) (hω_cauchy : CauchySeq ωₙ) (hk : ∃ k, Nontrivial (Zₙ k)) :
    S.HasGrowthBound (limUnder atTop ωₙ) (μp * μe * limUnder atTop Mₙ) :=
  hasGrowthBound_of_tendstoSemigroupSOT_of_nontrivial happrox hSOT hb
    (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hM_cauchy))
    (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hω_cauchy)) hk

end GrowthBoundTransfer

/-! ### 3. SOT operator-norm upper bounds and Banach–Steinhaus -/

section SOTOperatorNorm

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Zₙ : ℕ → Type*} [∀ n, NormedAddCommGroup (Zₙ n)] [∀ n, NormedSpace ℝ (Zₙ n)]

/-- **Uniform-bound SOT operator-norm estimate**: if `‖Eₙ n‖ ≤ μe`, `Eₙ n (Bₙ n u) → B u`
pointwise for all `u : U`, and eventually `‖Bₙ n‖ ≤ C`, then `‖B‖ ≤ μe * C`. -/
theorem norm_le_mul_of_tendsto_embed_of_eventually_norm_le
    {B : U →L[ℝ] Z} {Bₙ : ∀ n, U →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {μe C : ℝ} (hE : ∀ n, ‖Eₙ n‖ ≤ μe)
    (hconv : ∀ u : U, Tendsto (fun n ↦ Eₙ n (Bₙ n u)) atTop (𝓝 (B u)))
    (hBₙ : ∀ᶠ n in atTop, ‖Bₙ n‖ ≤ C) : ‖B‖ ≤ μe * C := by
  obtain ⟨k, hk⟩ := hBₙ.exists
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  have hC : 0 ≤ C := (norm_nonneg (Bₙ k)).trans hk
  refine ContinuousLinearMap.opNorm_le_bound B (mul_nonneg hμe hC) fun u ↦ ?_
  refine le_of_tendsto (hconv u).norm ?_
  filter_upwards [hBₙ] with n hn
  calc ‖Eₙ n (Bₙ n u)‖ ≤ μe * (C * ‖u‖) :=
        ((Eₙ n).le_of_opNorm_le (hE n) _).trans
          (mul_le_mul_of_nonneg_left ((Bₙ n).le_of_opNorm_le hn u) hμe)
    _ = μe * C * ‖u‖ := by ring

/-- **Convergent-norm SOT operator-norm estimate**: if `‖Eₙ n‖ ≤ μe`, `Eₙ n (Bₙ n u) → B u`
pointwise for all `u : U`, and `‖Bₙ n‖ → L`, then `‖B‖ ≤ μe * L`. -/
theorem norm_le_mul_of_tendsto_embed_of_tendsto_norm
    {B : U →L[ℝ] Z} {Bₙ : ∀ n, U →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {μe L : ℝ} (hE : ∀ n, ‖Eₙ n‖ ≤ μe)
    (hconv : ∀ u : U, Tendsto (fun n ↦ Eₙ n (Bₙ n u)) atTop (𝓝 (B u)))
    (hnorm : Tendsto (fun n ↦ ‖Bₙ n‖) atTop (𝓝 L)) : ‖B‖ ≤ μe * L := by
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  have hL : 0 ≤ L := ge_of_tendsto hnorm (Eventually.of_forall fun n ↦ norm_nonneg (Bₙ n))
  refine ContinuousLinearMap.opNorm_le_bound B (mul_nonneg hμe hL) fun u ↦ ?_
  refine le_of_tendsto_of_tendsto (hconv u).norm ((hnorm.const_mul μe).mul_const ‖u‖) ?_
  refine Eventually.of_forall fun n ↦ ?_
  calc ‖Eₙ n (Bₙ n u)‖ ≤ μe * (‖Bₙ n‖ * ‖u‖) :=
        ((Eₙ n).le_of_opNorm_le (hE n) _).trans (mul_le_mul_of_nonneg_left ((Bₙ n).le_opNorm u) hμe)
    _ = μe * ‖Bₙ n‖ * ‖u‖ := by ring

/-- **Banach–Steinhaus uniform boundedness for varying-space SOT limits**: when `U` is complete,
`Pₙ n (Eₙ n w) = w`, `‖Pₙ n‖ ≤ μp`, and `Eₙ n (Bₙ n u) → B u` pointwise, the operators `Bₙ n`
are uniformly bounded in operator norm. -/
theorem exists_norm_le_of_tendsto_embed [CompleteSpace U]
    {B : U →L[ℝ] Z} {Bₙ : ∀ n, U →L[ℝ] Zₙ n} {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z}
    {μp : ℝ} (hPE : ∀ n w, Pₙ n (Eₙ n w) = w) (hP : ∀ n, ‖Pₙ n‖ ≤ μp)
    (hconv : ∀ u : U, Tendsto (fun n ↦ Eₙ n (Bₙ n u)) atTop (𝓝 (B u))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Bₙ n‖ ≤ C := by
  have hpt : ∀ u : U, ∃ C, ∀ n, ‖((Eₙ n).comp (Bₙ n)) u‖ ≤ C := fun u ↦ by
    obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto _ (hconv u)).exists_norm_le
    exact ⟨r, fun n ↦ hr _ ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  have hμp : 0 ≤ μp := (norm_nonneg (Pₙ 0)).trans (hP 0)
  have hC'0 : 0 ≤ C' := (norm_nonneg ((Eₙ 0).comp (Bₙ 0))).trans (hC' 0)
  refine ⟨μp * C', mul_nonneg hμp hC'0, fun n ↦ ?_⟩
  have hcomp : Bₙ n = (Pₙ n).comp ((Eₙ n).comp (Bₙ n)) :=
    ContinuousLinearMap.ext fun u ↦ (hPE n (Bₙ n u)).symm
  rw [hcomp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hP n) (hC' n)
    (norm_nonneg _) hμp)

end SOTOperatorNorm

/-! ### 4. Varying-space Ito–Kappel Trotter–Kato and core-consistency theorems -/

section VaryingSpaceTrotterKato

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Zₙ : ℕ → Type*} [∀ n, NormedAddCommGroup (Zₙ n)] [∀ n, NormedSpace ℝ (Zₙ n)]

private theorem tendstoUniformlyOn_apply_of_isCompact'
    {L : ℕ → Z →L[ℝ] Z} {L₀ : Z →L[ℝ] Z} {K : Set Z} {C : ℝ}
    (hL : ∀ᶠ n in atTop, ‖L n‖ ≤ C) (hK : IsCompact K)
    (hpt : ∀ y ∈ K, Tendsto (fun n ↦ L n y) atTop (𝓝 (L₀ y))) :
    TendstoUniformlyOn (fun n y ↦ L n y) (fun y ↦ L₀ y) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let B : ℝ := |C| + ‖L₀‖ + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := ε / (2 * B)
  have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hB)
  obtain ⟨F, hFK, hFfin, hcov⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hδ))
  have hFconv : ∀ᶠ n in atTop, ∀ y ∈ F, ‖L n y - L₀ y‖ < ε / 2 :=
    (eventually_all_finite hFfin).mpr fun y hy ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (hpt y (hFK hy)) (ε / 2) (half_pos hε)] with n hn
      simpa [dist_eq_norm] using hn
  filter_upwards [hL, hFconv] with n hn hFn x hx
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  rw [dist_eq_norm, norm_sub_rev]
  have hstep := ContinuousLinearMap.norm_sub_apply_le_of_norm_le
    (T := L n) (S := L₀) (hn.trans (le_abs_self C)) le_rfl x y
  have htail : (|C| + ‖L₀‖) * ‖x - y‖ < B * δ :=
    (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hxy hB)
  have hBδ : B * δ = ε / 2 := by dsimp only [δ]; field_simp
  linarith [hFn y hyF]

private theorem hasDerivWithinAt_clm_apply_realOperator_of_tendsto
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup Z) (F : ℝ → Z →L[ℝ] Y) (x : Z) {s : ℝ} (hs : 0 ≤ s)
    {b c : Y}
    (hquot : Tendsto (fun u : ℝ ↦
      F u ((u - s)⁻¹ • (S.realOperator (u - s) (S.realOperator s x) - S.realOperator s x)))
      (𝓝[>] s) (𝓝 b))
    (hslope : HasDerivWithinAt (fun v : ℝ ↦ F v (S.realOperator s x)) c (Ici s) s) :
    HasDerivWithinAt (fun u : ℝ ↦ F u (S.realOperator u x)) (b + c) (Ici s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hslope ⊢
  refine (hquot.add hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hSu : S.realOperator u x = S.realOperator (u - s) (S.realOperator s x) := by
    rw [← S.realOperator_add_apply (u - s) s (sub_nonneg.mpr hu.le) hs, sub_add_cancel]
  simp only [slope_def_module, hSu, map_smul, map_sub, smul_sub]
  abel

private theorem exists_resolvent_resolvent_eq_of_mem_domainPow_two
    (S : StronglyContinuousSemigroup Z) {μ₀ : ℝ}
    (hres : μ₀ ∈ LinearPMap.continuousResolventSet S.generator) {x : Z}
    (hx : x ∈ S.generator.domainPow 2) :
    ∃ z : Z, LinearPMap.resolvent S.generator μ₀
      (LinearPMap.resolvent S.generator μ₀ z) = x := by
  obtain ⟨hx1, hAx⟩ := LinearPMap.mem_domainPow_succ.mp hx
  rw [LinearPMap.domainPow_one] at hAx
  let y : Z := μ₀ • x - S.generator ⟨x, hx1⟩
  have hy : y ∈ S.generator.domain := sub_mem (Submodule.smul_mem _ μ₀ hx1) hAx
  exact ⟨μ₀ • y - S.generator ⟨y, hy⟩, by
    rw [LinearPMap.resolvent_smul_sub_apply hres ⟨y, hy⟩,
      LinearPMap.resolvent_smul_sub_apply hres ⟨x, hx1⟩]⟩

private theorem norm_proj_resolvent_comp_le {Z₁ Z₂ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (E : Z₂ →L[ℝ] Z₁) (R : Z₂ →L[ℝ] Z₂) (P : Z₁ →L[ℝ] Z₂)
    {μe M μp : ℝ} (hE : ‖E‖ ≤ μe) (hR : ‖R‖ ≤ M) (hP : ‖P‖ ≤ μp)
    (hμe : 0 ≤ μe) (hM : 0 ≤ M) :
    ‖E.comp (R.comp P)‖ ≤ μe * M * μp := by
  calc ‖E.comp (R.comp P)‖ ≤ ‖E‖ * ‖R.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖E‖ * (‖R‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ μe * (M * μp) :=
        mul_le_mul hE (mul_le_mul hR hP (norm_nonneg _) hM)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hμe
    _ = μe * M * μp := by ring

variable [CompleteSpace Z] [∀ n, CompleteSpace (Zₙ n)]

private theorem hasDerivWithinAt_kato_space_interpolate
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (S : StronglyContinuousSemigroup Z) (T : StronglyContinuousSemigroup Y)
    (P : Z →L[ℝ] Y) (E : Y →L[ℝ] Z) (hPE : ∀ w, P (E w) = w)
    {ω M μ₀ t s : ℝ} (hbS : S.HasGrowthBound ω M) (hbT : T.HasGrowthBound ω M)
    (hμ₀ : ω < μ₀) (hs0 : 0 ≤ s) (hst : s < t) (z : Z) :
    HasDerivWithinAt
      (fun u : ℝ ↦ T.realOperator (t - u)
        (LinearPMap.resolvent T.generator μ₀ (P (S.realOperator u
          (LinearPMap.resolvent S.generator μ₀ z)))))
      (T.realOperator (t - s)
        (P (LinearPMap.resolvent S.generator μ₀ (S.realOperator s z) -
          E (LinearPMap.resolvent T.generator μ₀ (P (S.realOperator s z))))))
      (Ici s) s := by
  have hresS := S.mem_continuousResolventSet_generator hbS hμ₀
  have hresT := T.mem_continuousResolventSet_generator hbT hμ₀
  let R : Z →L[ℝ] Z := LinearPMap.resolvent S.generator μ₀
  let R' : Y →L[ℝ] Y := LinearPMap.resolvent T.generator μ₀
  let y : Z := R z
  have hy : y ∈ S.domain := by
    rw [← S.generator_domain]; exact LinearPMap.resolvent_mem_domain hresS z
  let ys : Z := S.realOperator s y
  have hys : ys ∈ S.domain := S.realOperator_mem_domain hy
  let w : Y := R' (P ys)
  have hw : w ∈ T.domain := by
    rw [← T.generator_domain]; exact LinearPMap.resolvent_mem_domain hresT (P ys)
  have houter : HasDerivAt (fun u : ℝ ↦ T.realOperator (t - u) w)
      (-(T.realOperator (t - s) (μ₀ • w - P ys))) s := by
    have hpsi := (T.realOperator_hasDerivWithinAt_Ici ⟨w, hw⟩ (sub_pos.mpr hst).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hst))
    rw [T.realOperator_generator_map ⟨w, hw⟩, LinearPMap.apply_resolvent hresT (P ys)] at hpsi
    exact HasDerivAt.comp_const_sub t s hpsi
  let F : ℝ → Z →L[ℝ] Y := fun u ↦ (T.realOperator (t - u)).comp (R'.comp P)
  let a : Z := S.generator ⟨ys, S.generator_domain.symm ▸ hys⟩
  have hquot : Tendsto
      (fun u : ℝ ↦ F u ((u - s)⁻¹ • (S.realOperator (u - s) ys - ys)))
      (𝓝[>] s) (𝓝 (T.realOperator (t - s) (R' (P a)))) :=
    T.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds)
      (((R'.comp P).continuous.tendsto a).comp (S.generator_tendsto_comp_sub_const ⟨ys, hys⟩ s))
  refine (hasDerivWithinAt_clm_apply_realOperator_of_tendsto S F y hs0 hquot
    houter.hasDerivWithinAt).congr_deriv ?_
  have ha_eq : a = μ₀ • ys - S.realOperator s z := by
    change S.generator ⟨S.realOperator s y, _⟩ = _
    rw [S.realOperator_generator_map ⟨y, hy⟩, LinearPMap.apply_resolvent hresS z, map_sub, map_smul]
  have hys_comm : ys = R (S.realOperator s z) :=
    DFunLike.congr_fun (S.commute_realOperator_resolvent hresS s).eq z
  rw [show R' (P a) = μ₀ • w - R' (P (S.realOperator s z)) by
      rw [ha_eq, map_sub, map_smul, map_sub, map_smul],
    ← sub_eq_add_neg, ← map_sub]
  congr 1
  rw [map_sub, hPE, hys_comm]
  dsimp only [R, R', w]; abel

private theorem tendstoUniformlyOn_realOperator_resolvent_sq_of_tendsto_resolvent
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe μ₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hμ₀ : ω < μ₀)
    (hres : ∀ w : Z, Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ₀ (Pₙ n w)))
      atTop (𝓝 (LinearPMap.resolvent S.generator μ₀ w)))
    (z : Z) (r : ℝ) (hr : 0 ≤ r) :
    TendstoUniformlyOn
      (fun n (t : ℝ) ↦ Eₙ n ((Sₙ n).realOperator t (Pₙ n
        (LinearPMap.resolvent S.generator μ₀ (LinearPMap.resolvent S.generator μ₀ z)))))
      (fun t : ℝ ↦ S.realOperator t
        (LinearPMap.resolvent S.generator μ₀ (LinearPMap.resolvent S.generator μ₀ z)))
      atTop (Icc 0 r) := by
  let R : Z →L[ℝ] Z := LinearPMap.resolvent S.generator μ₀
  let Rₙ : ∀ n, Zₙ n →L[ℝ] Zₙ n := fun n ↦ LinearPMap.resolvent (Sₙ n).generator μ₀
  let Lₙ : ℕ → Z →L[ℝ] Z := fun n ↦ (Eₙ n).comp ((Rₙ n).comp (Pₙ n))
  let y : Z := R z
  have hμp : 0 ≤ μp := (norm_nonneg (Pₙ 0)).trans (hP 0)
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  let BT : ℝ := M * Real.exp (max ω 0 * r)
  have hBT_pos : 0 < BT := mul_pos (zero_lt_one.trans_le hbS.one_le) (Real.exp_pos _)
  have hL_bound : ∀ᶠ n in atTop, ‖Lₙ n‖ ≤ μe * (M / (μ₀ - ω)) * μp :=
    Eventually.of_forall fun n ↦ norm_proj_resolvent_comp_le (Eₙ n) (Rₙ n) (Pₙ n)
      (hE n) ((Sₙ n).norm_generator_resolvent_le (hbSₙ n) hμ₀) (hP n) hμe
      (div_nonneg (zero_le_one.trans hbS.one_le) (sub_pos.mpr hμ₀).le)
  have hunif_z := tendstoUniformlyOn_apply_of_isCompact' hL_bound
    ((isCompact_Icc (a := (0 : ℝ)) (b := r)).image (S.continuous_realOperator_apply z))
    fun w _ ↦ hres w
  have hunif_y := tendstoUniformlyOn_apply_of_isCompact' hL_bound
    ((isCompact_Icc (a := (0 : ℝ)) (b := r)).image (S.continuous_realOperator_apply y))
    fun w _ ↦ hres w
  have hresS := S.mem_continuousResolventSet_generator hbS hμ₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η₁ : ℝ := ε / (3 * (μe * BT * μp + 1))
  let η₂ : ℝ := ε / (3 * (μe * BT * μp * r + 1))
  have hD₁ : 0 < μe * BT * μp + 1 := by positivity
  have hD₂ : 0 < μe * BT * μp * r + 1 := by positivity
  have hη₁ : 0 < η₁ := div_pos hε (by positivity)
  have hη₂ : 0 < η₂ := div_pos hε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hres y) η₁ hη₁,
    (Metric.tendstoUniformlyOn_iff.mp hunif_z) η₂ hη₂,
    (Metric.tendstoUniformlyOn_iff.mp hunif_y) (ε / 3) (by positivity)] with n hn1 hn2 hn3 t ht
  have hT_le : ‖(Sₙ n).realOperator t‖ ≤ BT :=
    (hbSₙ n).norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2
  have hterm1 :
      ‖Eₙ n ((Sₙ n).realOperator t (Pₙ n (R y))) -
        Eₙ n ((Sₙ n).realOperator t (Rₙ n (Pₙ n y)))‖ < ε / 3 := by
    rw [← map_sub, ← map_sub,
      show Pₙ n (R y) - Rₙ n (Pₙ n y) = Pₙ n (R y - Eₙ n (Rₙ n (Pₙ n y))) by
        rw [map_sub, hPE n (Rₙ n (Pₙ n y))]]
    have hny : ‖R y - Eₙ n (Rₙ n (Pₙ n y))‖ < η₁ := by
      simpa [dist_eq_norm, norm_sub_rev, R, Rₙ] using hn1
    calc ‖Eₙ n ((Sₙ n).realOperator t (Pₙ n (R y - Eₙ n (Rₙ n (Pₙ n y)))))‖
        ≤ μe * (BT * (μp * ‖R y - Eₙ n (Rₙ n (Pₙ n y))‖)) :=
          ((Eₙ n).le_of_opNorm_le (hE n) _).trans (mul_le_mul_of_nonneg_left
            ((((Sₙ n).realOperator t).le_of_opNorm_le hT_le _).trans
              (mul_le_mul_of_nonneg_left ((Pₙ n).le_of_opNorm_le (hP n) _) hBT_pos.le)) hμe)
      _ ≤ (μe * BT * μp + 1) * ‖R y - Eₙ n (Rₙ n (Pₙ n y))‖ := by
          nlinarith [norm_nonneg (R y - Eₙ n (Rₙ n (Pₙ n y)))]
      _ < (μe * BT * μp + 1) * η₁ := mul_lt_mul_of_pos_left hny hD₁
      _ = ε / 3 := by dsimp only [η₁]; field_simp
  let φ : ℝ → Zₙ n := fun u ↦ (Sₙ n).realOperator (t - u) (Rₙ n (Pₙ n (S.realOperator u y)))
  let φ' : ℝ → Zₙ n := fun u ↦ (Sₙ n).realOperator (t - u)
    (Pₙ n (R (S.realOperator u z) - Eₙ n (Rₙ n (Pₙ n (S.realOperator u z)))))
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    (Sₙ n).continuousOn_realOperator_apply (continuous_sub_left t).continuousOn
      (((Rₙ n).comp (Pₙ n)).continuous.comp (S.continuous_realOperator_apply y)).continuousOn
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hφ_cont
    (fun s hs ↦ hasDerivWithinAt_kato_space_interpolate S (Sₙ n) (Pₙ n) (Eₙ n) (hPE n)
      hbS (hbSₙ n) hμ₀ hs.1 hs.2 z)
    (fun s hs ↦ by
      have hSn_s : ‖(Sₙ n).realOperator (t - s)‖ ≤ BT :=
        (hbSₙ n).norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2.le)
          (by linarith [hs.1, ht.2])
      have hnz : ‖R (S.realOperator s z) - Eₙ n (Rₙ n (Pₙ n (S.realOperator s z)))‖ < η₂ := by
        simpa [dist_eq_norm, norm_sub_rev, R, Rₙ, Lₙ] using
          hn2 (S.realOperator s z) ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, rfl⟩
      calc ‖φ' s‖ ≤ BT * (μp * ‖R (S.realOperator s z) -
              Eₙ n (Rₙ n (Pₙ n (S.realOperator s z)))‖) :=
            (((Sₙ n).realOperator (t - s)).le_of_opNorm_le hSn_s _).trans
              (mul_le_mul_of_nonneg_left ((Pₙ n).le_of_opNorm_le (hP n) _) hBT_pos.le)
        _ ≤ BT * (μp * η₂) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnz.le hμp)
            hBT_pos.le
        _ = BT * μp * η₂ := by ring)
    t (right_mem_Icc.mpr ht.1)
  simp only [φ, sub_self, sub_zero, (Sₙ n).realOperator_zero_apply, S.realOperator_zero_apply]
    at hmvt
  have hterm2 :
      ‖Eₙ n ((Sₙ n).realOperator t (Rₙ n (Pₙ n y))) -
        Eₙ n (Rₙ n (Pₙ n (S.realOperator t y)))‖ < ε / 3 := by
    rw [← map_sub]
    calc ‖Eₙ n ((Sₙ n).realOperator t (Rₙ n (Pₙ n y)) - Rₙ n (Pₙ n (S.realOperator t y)))‖
        ≤ μe * ‖Rₙ n (Pₙ n (S.realOperator t y)) - (Sₙ n).realOperator t (Rₙ n (Pₙ n y))‖ := by
          rw [norm_sub_rev]; exact (Eₙ n).le_of_opNorm_le (hE n) _
      _ ≤ μe * (BT * μp * η₂ * t) := mul_le_mul_of_nonneg_left hmvt hμe
      _ ≤ (μe * BT * μp * r) * η₂ := by
          rw [show μe * (BT * μp * η₂ * t) = (μe * BT * μp * t) * η₂ by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hη₂.le
      _ < (μe * BT * μp * r + 1) * η₂ := mul_lt_mul_of_pos_right (lt_add_one _) hη₂
      _ = ε / 3 := by dsimp only [η₂]; field_simp
  have hterm3 : ‖Eₙ n (Rₙ n (Pₙ n (S.realOperator t y))) - S.realOperator t (R y)‖ < ε / 3 := by
    have hcomm_t : S.realOperator t (R y) = R (S.realOperator t y) :=
      DFunLike.congr_fun (S.commute_realOperator_resolvent hresS t).eq y
    rw [hcomm_t]
    simpa [dist_eq_norm, norm_sub_rev, R, Rₙ, Lₙ] using hn3 (S.realOperator t y) ⟨t, ht, rfl⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (Eₙ n (Rₙ n (Pₙ n (S.realOperator t y)))) _).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
      (Eₙ n ((Sₙ n).realOperator t (Rₙ n (Pₙ n y)))) _) le_rfl)).trans_lt (by linarith)

/-- **Varying-Space Ito–Kappel Trotter–Kato Theorem** (`[ItoK98, Thm. 2.1]`, compact-time uniform
form): under uniform `(ω, M)` growth bounds, `‖Pₙ n‖ ≤ μp`, `‖Eₙ n‖ ≤ μe`, `Pₙ n (Eₙ n w) = w`,
and `Eₙ n (R(μ₀, Aₙ) (Pₙ n x)) → R(μ₀, A) x` for some `μ₀ > ω`, we have
`Eₙ n ((Sₙ n).realOperator t (Pₙ n x)) → S.realOperator t x` uniformly on `Set.Icc 0 r`. -/
theorem tendstoUniformlyOn_realOperator_of_tendsto_resolvent
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe μ₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hμ₀ : ω < μ₀)
    (hres : ∀ x : Z, Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ₀ (Pₙ n x)))
      atTop (𝓝 (LinearPMap.resolvent S.generator μ₀ x)))
    (x : Z) (r : ℝ) :
    TendstoUniformlyOn (fun n (t : ℝ) ↦ Eₙ n ((Sₙ n).realOperator t (Pₙ n x)))
      (fun t : ℝ ↦ S.realOperator t x) atTop (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Icc_eq_empty (not_le.mpr hr)]; exact tendstoUniformlyOn_empty
  have hresS := S.mem_continuousResolventSet_generator hbS hμ₀
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  let B : ℝ := M * Real.exp (max ω 0 * r)
  let C : ℝ := max 1 (μe * μp) * B
  refine tendstoUniformlyOn_apply_of_dense (S.dense_domainPow 2)
    (f := fun n (t : ℝ) ↦ (Eₙ n).comp (((Sₙ n).realOperator t).comp (Pₙ n)))
    (g := fun t : ℝ ↦ S.realOperator t) (s := Icc (0 : ℝ) r) (C := C) ?_ ?_ (fun w hw ↦ ?_) x
  · refine Eventually.of_forall fun n t ht ↦ ?_
    refine (norm_proj_resolvent_comp_le (Eₙ n) ((Sₙ n).realOperator t) (Pₙ n) (hE n)
      ((hbSₙ n).norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2) (hP n) hμe
      (mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _))
  · intro t ht
    calc ‖S.realOperator t‖ ≤ 1 * B := by
          simpa only [one_mul] using hbS.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2
      _ ≤ C := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _))
  · obtain ⟨z, rfl⟩ := exists_resolvent_resolvent_eq_of_mem_domainPow_two S hresS hw
    exact tendstoUniformlyOn_realOperator_resolvent_sq_of_tendsto_resolvent S hbS hbSₙ
      hP hE hPE hμ₀ hres z r hr

/-- **Varying-Space Ito–Kappel Trotter–Kato Theorem** (general approximating initial data):
under the hypotheses of `tendstoUniformlyOn_realOperator_of_tendsto_resolvent`, if
`TendstoApprox Pₙ xₙ x`, then `Eₙ n ((Sₙ n).realOperator t (xₙ n)) → S.realOperator t x` uniformly
for `t ∈ Set.Icc 0 r`. -/
theorem tendstoUniformlyOn_realOperator_of_tendstoApprox_of_tendsto_resolvent
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe μ₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hμ₀ : ω < μ₀)
    (hres : ∀ x : Z, Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ₀ (Pₙ n x)))
      atTop (𝓝 (LinearPMap.resolvent S.generator μ₀ x)))
    {xₙ : ∀ n, Zₙ n} {x : Z} (hx : TendstoApprox Pₙ xₙ x) (r : ℝ) :
    TendstoUniformlyOn (fun n (t : ℝ) ↦ Eₙ n ((Sₙ n).realOperator t (xₙ n)))
      (fun t : ℝ ↦ S.realOperator t x) atTop (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Icc_eq_empty (not_le.mpr hr)]; exact tendstoUniformlyOn_empty
  have hproj :=
    tendstoUniformlyOn_realOperator_of_tendsto_resolvent S hbS hbSₙ hP hE hPE hμ₀ hres x r
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  let B : ℝ := M * Real.exp (max ω 0 * r)
  have hB_pos : 0 < B := mul_pos (zero_lt_one.trans_le hbS.one_le) (Real.exp_pos _)
  have hD : 0 < μe * B + 1 := by positivity
  rw [tendstoApprox_iff] at hx
  rw [Metric.tendstoUniformlyOn_iff] at hproj ⊢
  intro ε hε
  filter_upwards [hproj (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hx (ε / (2 * (μe * B + 1))) (by positivity)] with n hn_proj hn_x t ht
  have hproj_t : ‖S.realOperator t x - Eₙ n ((Sₙ n).realOperator t (Pₙ n x))‖ < ε / 2 := by
    simpa [dist_eq_norm] using hn_proj t ht
  have hx_lt : ‖Pₙ n x - xₙ n‖ < ε / (2 * (μe * B + 1)) := by
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn_x
  have hrem : ‖Eₙ n ((Sₙ n).realOperator t (Pₙ n x)) - Eₙ n ((Sₙ n).realOperator t (xₙ n))‖ <
      ε / 2 := by
    rw [← map_sub, ← map_sub]
    calc ‖Eₙ n ((Sₙ n).realOperator t (Pₙ n x - xₙ n))‖
        ≤ μe * (B * ‖Pₙ n x - xₙ n‖) := ((Eₙ n).le_of_opNorm_le (hE n) _).trans
          (mul_le_mul_of_nonneg_left (((Sₙ n).realOperator t).le_of_opNorm_le
            ((hbSₙ n).norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2) _) hμe)
      _ ≤ (μe * B + 1) * ‖Pₙ n x - xₙ n‖ := by nlinarith [norm_nonneg (Pₙ n x - xₙ n)]
      _ < (μe * B + 1) * (ε / (2 * (μe * B + 1))) := mul_lt_mul_of_pos_left hx_lt hD
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

/-- **Varying-Space Ito–Kappel Trotter–Kato Theorem** (`[ItoK98, Thm. 2.1]`, SOT form):
single-point strong resolvent convergence at `μ₀ > ω` implies `TendstoSemigroupSOT Pₙ Eₙ Sₙ S`. -/
theorem tendstoSemigroupSOT_of_tendsto_resolvent
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe μ₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hμ₀ : ω < μ₀)
    (hres : ∀ x : Z, Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ₀ (Pₙ n x)))
      atTop (𝓝 (LinearPMap.resolvent S.generator μ₀ x))) :
    TendstoSemigroupSOT Pₙ Eₙ Sₙ S := fun t _ x hx ↦ by
  simpa only [StronglyContinuousSemigroup.realOperator_coe] using
    (tendstoUniformlyOn_realOperator_of_tendstoApprox_of_tendsto_resolvent S hbS hbSₙ
      hP hE hPE hμ₀ hres hx (t : ℝ)).tendsto_at (right_mem_Icc.mpr t.coe_nonneg)

/-- **Converse Laplace direction of varying-space Trotter–Kato**: under uniform `(ω, M)` growth
bounds, `‖Pₙ n‖ ≤ μp`, and `‖Eₙ n‖ ≤ μe`, `TendstoSemigroupSOT Pₙ Eₙ Sₙ S` implies strong
resolvent convergence `Eₙ n (R(μ, Aₙ) (Pₙ n x)) → R(μ, A) x` for every `μ > ω` and `x : Z`. -/
theorem tendsto_resolvent_of_tendstoSemigroupSOT
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe)
    (hSOT : TendstoSemigroupSOT Pₙ Eₙ Sₙ S) {μ : ℝ} (hμ : ω < μ) (x : Z) :
    Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ (Pₙ n x))) atTop
      (𝓝 (LinearPMap.resolvent S.generator μ x)) := by
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  have heq_n : ∀ n, Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ (Pₙ n x)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(μ * t)) • Eₙ n ((Sₙ n).realOperator t (Pₙ n x)) :=
    fun n ↦ by
      rw [(Sₙ n).generator_resolvent_eq (hbSₙ n) hμ,
        (Sₙ n).resolvent_apply (hbSₙ n) μ hμ (Pₙ n x),
        ← (Eₙ n).integral_comp_comm ((Sₙ n).integrableOn_resolvent_integrand (hbSₙ n) μ hμ
          (Pₙ n x)).integrable]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [map_smul]
  have heq_S : LinearPMap.resolvent S.generator μ x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(μ * t)) • S.realOperator t x := by
    rw [S.generator_resolvent_eq hbS hμ, S.resolvent_apply hbS μ hμ x]
  simp_rw [heq_n, heq_S]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ (μe * M * μp * ‖x‖) * Real.exp (-(μ - ω) * t)) ?_ ?_
    ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hμ)).integrable.const_mul (μe * M * μp * ‖x‖)) ?_
  · exact Eventually.of_forall fun n ↦ by
      simpa only [map_smul] using (Eₙ n).continuous.comp_aestronglyMeasurable
        ((Sₙ n).integrableOn_resolvent_integrand (hbSₙ n) μ hμ (Pₙ n x)).aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-(μ * t)) * ‖Eₙ n ((Sₙ n).realOperator t (Pₙ n x))‖
        ≤ Real.exp (-(μ * t)) * (μe * ((M * Real.exp (ω * t)) * (μp * ‖x‖))) := by
          refine mul_le_mul_of_nonneg_left (((Eₙ n).le_of_opNorm_le (hE n) _).trans
            (mul_le_mul_of_nonneg_left ?_ hμe)) (Real.exp_nonneg _)
          exact (((Sₙ n).realOperator t).le_of_opNorm_le ((hbSₙ n).bound t (mem_Ioi.mp ht).le)
            _).trans (mul_le_mul_of_nonneg_left ((Pₙ n).le_of_opNorm_le (hP n) x)
            (mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _)))
      _ = (μe * M * μp * ‖x‖) * Real.exp (-(μ - ω) * t) := by
          rw [show -(μ - ω) * t = -(μ * t) + ω * t by ring, Real.exp_add]; ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
    simp_rw [StronglyContinuousSemigroup.realOperator_def]
    exact (hSOT.tendsto_proj t.toNNReal x).const_smul (Real.exp (-(μ * t)))

/-- **Varying-space Trotter–Kato equivalence** (`[ItoK98, Thm. 2.1]`): under uniform `(ω, M)`
growth bounds, `‖Pₙ n‖ ≤ μp`, `‖Eₙ n‖ ≤ μe`, and `Pₙ n (Eₙ n w) = w`, `TendstoSemigroupSOT`
holds if and only if single-point strong resolvent convergence holds at a fixed `μ₀ > ω`. -/
theorem tendstoSemigroupSOT_iff_tendsto_resolvent
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe μ₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hμ₀ : ω < μ₀) :
    TendstoSemigroupSOT Pₙ Eₙ Sₙ S ↔
      ∀ x : Z, Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator μ₀ (Pₙ n x)))
        atTop (𝓝 (LinearPMap.resolvent S.generator μ₀ x)) :=
  ⟨fun hSOT x ↦ tendsto_resolvent_of_tendstoSemigroupSOT S hbS hbSₙ hP hE hSOT hμ₀ x,
    tendstoSemigroupSOT_of_tendsto_resolvent S hbS hbSₙ hP hE hPE hμ₀⟩

/-- Any subset `D ⊆ S.domain` such that `(lam₀ I - A)(D)` is dense in `Z` for some `lam₀ > ω` is
automatically dense in `Z`. -/
theorem dense_of_dense_smul_sub_generator
    (S : StronglyContinuousSemigroup Z) {ω M lam₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hlam₀ : ω < lam₀) {D : Set Z}
    (hrange : Dense ((fun z : S.generator.domain ↦ lam₀ • (z : Z) - S.generator z) ''
      {z | (z : Z) ∈ D})) : Dense D := by
  have hres := S.mem_continuousResolventSet_generator hbS hlam₀
  let R : Z →L[ℝ] Z := LinearPMap.resolvent S.generator lam₀
  have hD_dom : ∀ z : S.generator.domain, (z : Z) ∈ closure D := fun z ↦ by
    have hR_mem : R (lam₀ • (z : Z) - S.generator z) ∈
        closure (R '' ((fun w : S.generator.domain ↦ lam₀ • (w : Z) - S.generator w) ''
          {w | (w : Z) ∈ D})) :=
      image_closure_subset_closure_image R.continuous ⟨_, hrange _, rfl⟩
    rw [LinearPMap.resolvent_smul_sub_apply hres z] at hR_mem
    refine closure_mono ?_ hR_mem
    rintro _ ⟨_, ⟨w, hwD, rfl⟩, rfl⟩
    rwa [LinearPMap.resolvent_smul_sub_apply hres w]
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_univ_subset ((dense_iff_closure_eq.mp S.dense_domain).symm.trans_subset
    (closure_minimal (fun x hx ↦ hD_dom ⟨x, S.generator_domain.symm ▸ hx⟩) isClosed_closure))

/-- **Core-consistency resolvent convergence** (`[ItoK98, Prop. 3.1]`, resolvent half): if
`D ⊆ S.domain` satisfies `(lam₀ I - A)(D)` dense in `Z` for some `lam₀ > ω`, and every `z ∈ D`
admits `zₙ n ∈ (Sₙ n).generator.domain` with `Eₙ n (zₙ n) → z` and
`Eₙ n ((Sₙ n).generator (zₙ n)) → S.generator z`, then `Eₙ n (R(lam₀, Aₙ) (Pₙ n y)) → R(lam₀, A) y`
for every `y : Z`. -/
theorem tendsto_resolvent_of_core_consistency
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe lam₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hlam₀ : ω < lam₀) {D : Set Z} (hD : D ⊆ (S.domain : Set Z))
    (hrange : Dense ((fun z : S.generator.domain ↦ lam₀ • (z : Z) - S.generator z) ''
      {z | (z : Z) ∈ D}))
    (hcons : ∀ (z : Z) (hz : z ∈ D), ∃ zₙ : ∀ n, (Sₙ n).generator.domain,
      Tendsto (fun n ↦ Eₙ n (zₙ n : Zₙ n)) atTop (𝓝 z) ∧
      Tendsto (fun n ↦ Eₙ n ((Sₙ n).generator (zₙ n))) atTop
        (𝓝 (S.generator ⟨z, S.generator_domain.symm ▸ hD hz⟩)))
    (y : Z) :
    Tendsto (fun n ↦ Eₙ n (LinearPMap.resolvent (Sₙ n).generator lam₀ (Pₙ n y))) atTop
      (𝓝 (LinearPMap.resolvent S.generator lam₀ y)) := by
  let R : Z →L[ℝ] Z := LinearPMap.resolvent S.generator lam₀
  let Rₙ : ∀ n, Zₙ n →L[ℝ] Zₙ n := fun n ↦ LinearPMap.resolvent (Sₙ n).generator lam₀
  let Lₙ : ℕ → Z →L[ℝ] Z := fun n ↦ (Eₙ n).comp ((Rₙ n).comp (Pₙ n))
  have hμe : 0 ≤ μe := (norm_nonneg (Eₙ 0)).trans (hE 0)
  have hL_bound : ∀ᶠ n in atTop, ‖Lₙ n‖ ≤ μe * (M / (lam₀ - ω)) * μp :=
    Eventually.of_forall fun n ↦ norm_proj_resolvent_comp_le (Eₙ n) (Rₙ n) (Pₙ n)
      (hE n) ((Sₙ n).norm_generator_resolvent_le (hbSₙ n) hlam₀) (hP n) hμe
      (div_nonneg (zero_le_one.trans hbS.one_le) (sub_pos.mpr hlam₀).le)
  have hresS := S.mem_continuousResolventSet_generator hbS hlam₀
  refine ContinuousLinearMap.tendsto_apply_of_dense hrange hL_bound ?_ y
  rintro w ⟨z, hzD, rfl⟩
  obtain ⟨zₙ, hz₁, hz₂⟩ := hcons (z : Z) hzD
  rw [congrArg S.generator (Subtype.ext rfl : (⟨(z : Z), _⟩ : S.generator.domain) = z)] at hz₂
  let yₙ : ∀ n, Zₙ n := fun n ↦ lam₀ • (zₙ n : Zₙ n) - (Sₙ n).generator (zₙ n)
  have hEy_tendsto :
      Tendsto (fun n ↦ Eₙ n (yₙ n)) atTop (𝓝 (lam₀ • (z : Z) - S.generator z)) := by
    have heq : (fun n ↦ Eₙ n (yₙ n)) =
        fun n ↦ lam₀ • Eₙ n (zₙ n : Zₙ n) - Eₙ n ((Sₙ n).generator (zₙ n)) :=
      funext fun n ↦ by simp only [yₙ, map_sub, map_smul]
    rw [heq]; exact (hz₁.const_smul lam₀).sub hz₂
  have hdiff :
      Tendsto (fun n ↦ Lₙ n (lam₀ • (z : Z) - S.generator z) - Eₙ n (zₙ n : Zₙ n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hEy_tendsto).congr
        fun n ↦ norm_sub_rev _ _).const_mul (μe * (M / (lam₀ - ω)) * μp))
    have hRn_y : Rₙ n (yₙ n) = (zₙ n : Zₙ n) :=
      LinearPMap.resolvent_smul_sub_apply
        ((Sₙ n).mem_continuousResolventSet_generator (hbSₙ n) hlam₀) (zₙ n)
    have hstep : Lₙ n (lam₀ • (z : Z) - S.generator z) - Eₙ n (zₙ n : Zₙ n) =
        Lₙ n ((lam₀ • (z : Z) - S.generator z) - Eₙ n (yₙ n)) := by
      calc Eₙ n (Rₙ n (Pₙ n (lam₀ • (z : Z) - S.generator z))) - Eₙ n (zₙ n : Zₙ n)
          = Eₙ n (Rₙ n (Pₙ n (lam₀ • (z : Z) - S.generator z))) - Eₙ n (Rₙ n (yₙ n)) := by
            rw [hRn_y]
        _ = Lₙ n ((lam₀ • (z : Z) - S.generator z) - Eₙ n (yₙ n)) := by
            simp only [Lₙ, ContinuousLinearMap.comp_apply, map_sub, hPE n (yₙ n)]
    rw [hstep]
    exact (Lₙ n).le_of_opNorm_le (norm_proj_resolvent_comp_le (Eₙ n) (Rₙ n) (Pₙ n)
      (hE n) ((Sₙ n).norm_generator_resolvent_le (hbSₙ n) hlam₀) (hP n) hμe
      (div_nonneg (zero_le_one.trans hbS.one_le) (sub_pos.mpr hlam₀).le)) _
  simpa only [LinearPMap.resolvent_smul_sub_apply hresS z, zero_add, sub_add_cancel] using
    hdiff.add hz₁

/-- **Core-consistency Trotter–Kato theorem** (`[ItoK98, Prop. 3.1]`, SOT form): core consistency
at `lam₀ > ω` implies `TendstoSemigroupSOT Pₙ Eₙ Sₙ S`. -/
theorem tendstoSemigroupSOT_of_core_consistency
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe lam₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hlam₀ : ω < lam₀) {D : Set Z} (hD : D ⊆ (S.domain : Set Z))
    (hrange : Dense ((fun z : S.generator.domain ↦ lam₀ • (z : Z) - S.generator z) ''
      {z | (z : Z) ∈ D}))
    (hcons : ∀ (z : Z) (hz : z ∈ D), ∃ zₙ : ∀ n, (Sₙ n).generator.domain,
      Tendsto (fun n ↦ Eₙ n (zₙ n : Zₙ n)) atTop (𝓝 z) ∧
      Tendsto (fun n ↦ Eₙ n ((Sₙ n).generator (zₙ n))) atTop
        (𝓝 (S.generator ⟨z, S.generator_domain.symm ▸ hD hz⟩))) :
    TendstoSemigroupSOT Pₙ Eₙ Sₙ S :=
  tendstoSemigroupSOT_of_tendsto_resolvent S hbS hbSₙ hP hE hPE hlam₀
    (tendsto_resolvent_of_core_consistency S hbS hbSₙ hP hE hPE hlam₀ hD hrange hcons)

/-- **Core-consistency Trotter–Kato theorem** (`[ItoK98, Prop. 3.1]`, compact-time uniform form):
core consistency at `lam₀ > ω` implies compact-time uniform convergence on `Set.Icc 0 r`. -/
theorem tendstoUniformlyOn_realOperator_of_core_consistency
    (S : StronglyContinuousSemigroup Z) {Sₙ : ∀ n, StronglyContinuousSemigroup (Zₙ n)}
    {Pₙ : ∀ n, Z →L[ℝ] Zₙ n} {Eₙ : ∀ n, Zₙ n →L[ℝ] Z} {ω M μp μe lam₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbSₙ : ∀ n, (Sₙ n).HasGrowthBound ω M)
    (hP : ∀ n, ‖Pₙ n‖ ≤ μp) (hE : ∀ n, ‖Eₙ n‖ ≤ μe) (hPE : ∀ n w, Pₙ n (Eₙ n w) = w)
    (hlam₀ : ω < lam₀) {D : Set Z} (hD : D ⊆ (S.domain : Set Z))
    (hrange : Dense ((fun z : S.generator.domain ↦ lam₀ • (z : Z) - S.generator z) ''
      {z | (z : Z) ∈ D}))
    (hcons : ∀ (z : Z) (hz : z ∈ D), ∃ zₙ : ∀ n, (Sₙ n).generator.domain,
      Tendsto (fun n ↦ Eₙ n (zₙ n : Zₙ n)) atTop (𝓝 z) ∧
      Tendsto (fun n ↦ Eₙ n ((Sₙ n).generator (zₙ n))) atTop
        (𝓝 (S.generator ⟨z, S.generator_domain.symm ▸ hD hz⟩)))
    (x : Z) (r : ℝ) :
    TendstoUniformlyOn (fun n (t : ℝ) ↦ Eₙ n ((Sₙ n).realOperator t (Pₙ n x)))
      (fun t : ℝ ↦ S.realOperator t x) atTop (Icc 0 r) :=
  tendstoUniformlyOn_realOperator_of_tendsto_resolvent S hbS hbSₙ hP hE hPE hlam₀
    (tendsto_resolvent_of_core_consistency S hbS hbSₙ hP hE hPE hlam₀ hD hrange hcons) x r

end VaryingSpaceTrotterKato

/-! ### 5. Domain-authentic `ℓ²` approximation and sharpness witnesses -/

section Witnesses

private def zeroExtendFun (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  if h : k < n then w ⟨k, h⟩ else 0

private lemma memℓp_zeroExtendFun (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    Memℓp (zeroExtendFun n w) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
  simp [zeroExtendFun, show ¬ k < n by simpa [Finset.mem_range] using hk]

private lemma tsum_zeroExtendFun_sq (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ∑' k : ℕ, ‖zeroExtendFun n w k‖ ^ (2 : ℝ≥0∞).toReal = ‖w‖ ^ 2 := by
  have hsum_eq : ∑' k : ℕ, ‖zeroExtendFun n w k‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ k ∈ Finset.range n, ‖zeroExtendFun n w k‖ ^ (2 : ℝ≥0∞).toReal :=
    tsum_eq_sum fun k hk ↦ by
      simp [zeroExtendFun, show ¬ k < n by simpa [Finset.mem_range] using hk]
  rw [hsum_eq, ← Fin.sum_univ_eq_sum_range, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [zeroExtendFun, i.isLt, ENNReal.toReal_ofNat]

/-- Canonical truncation projection `lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin n)`. -/
def lpTwoTruncProj (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x (i : ℕ))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1
    fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ i : Fin n, ‖(WithLp.toLp 2 (fun j : Fin n ↦ x (j : ℕ))) i‖ ^ 2) =
          ∑ k ∈ Finset.range n, ‖x k‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [ENNReal.toReal_ofNat]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsum]
      calc ∑ k ∈ Finset.range n, ‖x k‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal :=
            lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x (Finset.range n)
        _ = ‖x‖ ^ 2 := by simp [ENNReal.toReal_ofNat]

/-- Coordinate action of `lpTwoTruncProj`. -/
@[simp]
theorem lpTwoTruncProj_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : Fin n) :
    lpTwoTruncProj n x i = x (i : ℕ) := by
  rw [lpTwoTruncProj, LinearMap.mkContinuous_apply]; rfl

/-- Canonical zero-extension embedding `EuclideanSpace ℝ (Fin n) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`. -/
def lpTwoZeroEmbed (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨zeroExtendFun n w, memℓp_zeroExtendFun n w⟩
      map_add' := fun u v ↦ by
        ext k; rw [FunLike.coe_add, Pi.add_apply]
        by_cases hk : k < n <;> simp [zeroExtendFun, hk]
      map_smul' := fun c w ↦ by
        ext k; rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k < n <;> simp [zeroExtendFun, hk] }
    1
    fun w ↦ by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg _) ?_
      change ∑' k : ℕ, ‖zeroExtendFun n w k‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖w‖ ^ (2 : ℝ≥0∞).toReal
      rw [tsum_zeroExtendFun_sq n w, ENNReal.toReal_ofNat]; norm_cast

/-- Coordinate action of `lpTwoZeroEmbed`. -/
@[simp]
theorem lpTwoZeroEmbed_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    lpTwoZeroEmbed n w k = if h : k < n then w ⟨k, h⟩ else 0 := by
  rw [lpTwoZeroEmbed, LinearMap.mkContinuous_apply]; rfl

/-- `lpTwoZeroEmbed n` is a linear isometry into `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem norm_lpTwoZeroEmbed (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖lpTwoZeroEmbed n w‖ = ‖w‖ := by
  have hsq : ‖lpTwoZeroEmbed n w‖ ^ 2 = ‖w‖ ^ 2 := by
    calc ‖lpTwoZeroEmbed n w‖ ^ 2 = ‖lpTwoZeroEmbed n w‖ ^ (2 : ℝ≥0∞).toReal := by
          simp [ENNReal.toReal_ofNat]
      _ = ∑' k : ℕ, ‖zeroExtendFun n w k‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
          exact tsum_congr fun k ↦ by rw [lpTwoZeroEmbed_apply]; rfl
      _ = ‖w‖ ^ 2 := tsum_zeroExtendFun_sq n w
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right-inverse identity `lpTwoTruncProj n (lpTwoZeroEmbed n w) = w`. -/
@[simp]
theorem lpTwoTruncProj_lpTwoZeroEmbed (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    lpTwoTruncProj n (lpTwoZeroEmbed n w) = w := by ext i; simp [i.isLt]

/-- Operator-norm bound `‖lpTwoTruncProj n‖ ≤ 1`. -/
theorem norm_lpTwoTruncProj_le_one (n : ℕ) : ‖lpTwoTruncProj n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Operator-norm bound `‖lpTwoZeroEmbed n‖ ≤ 1`. -/
theorem norm_lpTwoZeroEmbed_le_one (n : ℕ) : ‖lpTwoZeroEmbed n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Asymptotic norm preservation `‖lpTwoTruncProj n z‖ → ‖z‖` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem tendsto_norm_lpTwoTruncProj (z : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun n ↦ ‖lpTwoTruncProj n z‖) atTop (𝓝 ‖z‖) := by
  have hsum : Summable fun k : ℕ ↦ ‖z k‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp z).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htsum : ∑' k : ℕ, ‖z k‖ ^ (2 : ℝ≥0∞).toReal = ‖z‖ ^ 2 := by
    rw [← lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z]; simp [ENNReal.toReal_ofNat]
  have hlim_sq : Tendsto (fun n ↦ ‖lpTwoTruncProj n z‖ ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
    have heq : (fun n ↦ ‖lpTwoTruncProj n z‖ ^ 2) =
        fun n ↦ ∑ k ∈ Finset.range n, ‖z k‖ ^ (2 : ℝ≥0∞).toReal := funext fun n ↦ by
      rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ENNReal.toReal_ofNat]
    rw [heq, ← htsum]
    exact hsum.tendsto_sum_tsum_nat
  have hsqrt := (Real.continuous_sqrt.tendsto (‖z‖ ^ 2)).comp hlim_sq
  change Tendsto (fun n ↦ √(‖lpTwoTruncProj n z‖ ^ 2)) atTop (𝓝 √(‖z‖ ^ 2)) at hsqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- `(lpTwoTruncProj, lpTwoZeroEmbed)` is a `(1, 1)`-approximation sequence. -/
theorem isApproxSequence_lpTwoTruncProj_zeroEmbed :
    IsApproxSequence lpTwoTruncProj lpTwoZeroEmbed 1 1 :=
  ⟨one_pos, one_pos, lpTwoTruncProj_lpTwoZeroEmbed, tendsto_norm_lpTwoTruncProj,
    norm_lpTwoTruncProj_le_one, norm_lpTwoZeroEmbed_le_one⟩

private def lpTwoTruncDiagOp (n : ℕ) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (-((t : ℝ) * ((i : ℝ) + 1))) * w i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c w ↦ by ext i; simp; ring }
    (Real.exp (-(t : ℝ)))
    fun w ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hexp : Real.exp (-((t : ℝ) * ((i : ℝ) + 1))) ≤ Real.exp (-(t : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [t.coe_nonneg, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ i)])
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.toLp_apply, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr hexp) (sq_nonneg _)

/-- Truncated diagonal decay semigroup on `EuclideanSpace ℝ (Fin n)` acting by
`w i ↦ exp (-t * (i + 1)) * w i`. -/
def lpTwoTruncDiagSemigroup (n : ℕ) :
    StronglyContinuousSemigroup (EuclideanSpace ℝ (Fin n)) where
  toFun := lpTwoTruncDiagOp n
  map_zero' := by ext w i; simp [lpTwoTruncDiagOp]
  map_add' s t := by
    ext w i
    simp only [ContinuousLinearMap.comp_apply, lpTwoTruncDiagOp, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, NNReal.coe_add]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  continuousAt_zero' w := by
    have hzero : lpTwoTruncDiagOp n 0 w = w := by ext i; simp [lpTwoTruncDiagOp]
    have hcont : Continuous fun t : ℝ≥0 ↦ lpTwoTruncDiagOp n t w :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ (by fun_prop :
        Continuous fun t : ℝ≥0 ↦ Real.exp (-((t : ℝ) * ((i : ℝ) + 1))) * w i))
    rw [ContinuousAt, hzero]
    exact hcont.continuousAt.tendsto.trans (by rw [hzero])

/-- Coordinate action of `lpTwoTruncDiagSemigroup`. -/
@[simp]
theorem lpTwoTruncDiagSemigroup_apply_apply_apply (n : ℕ) (t : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lpTwoTruncDiagSemigroup n t w i = Real.exp (-((t : ℝ) * ((i : ℝ) + 1))) * w i := by
  change (lpTwoTruncDiagOp n t w) i = _
  rw [lpTwoTruncDiagOp, LinearMap.mkContinuous_apply]; rfl

/-- Growth bound `(-1, 1)` for `lpTwoTruncDiagSemigroup n`. -/
theorem lpTwoTruncDiagSemigroup_hasGrowthBound (n : ℕ) :
    (lpTwoTruncDiagSemigroup n).HasGrowthBound (-1) 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, one_mul, neg_one_mul]
    calc ‖lpTwoTruncDiagSemigroup n t.toNNReal‖
        = ‖lpTwoTruncDiagOp n t.toNNReal‖ := rfl
      _ ≤ Real.exp (-(t.toNNReal : ℝ)) := LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _
      _ = Real.exp (-t) := by rw [Real.coe_toNNReal t ht]

private def lpTwoTruncDiagGen (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := WithLp.toLp 2 (fun i : Fin n ↦ -((i : ℝ) + 1) * w i)
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c w := by ext i; simp; ring

private lemma lpTwoTruncDiagSemigroup_generator_eq (n : ℕ) :
    (lpTwoTruncDiagSemigroup n).domain = ⊤ ∧
      (lpTwoTruncDiagSemigroup n).generator = (lpTwoTruncDiagGen n).toPMap ⊤ := by
  refine (lpTwoTruncDiagSemigroup n).generator_eq_toPMap_top_of_forall_tendsto
    (lpTwoTruncDiagGen n) fun u ↦ ?_
  have hcont : ContinuousAt (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (fun j : Fin n ↦ -((j : ℝ) + 1) * u j) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt
  have hpi : Tendsto (fun (t : ℝ) (j : Fin n) ↦
      (1 / t) * (Real.exp (-(t * ((j : ℝ) + 1))) * u j - u j))
      (𝓝[>] 0) (𝓝 (fun j : Fin n ↦ -((j : ℝ) + 1) * u j)) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    exact (((Real.tendsto_exp_mul_sub_one_div (-((j : ℝ) + 1))).mono_left
      (nhdsGT_le_nhdsNE 0)).mul_const (u j)).congr fun t ↦ by ring_nf
  refine (hcont.tendsto.comp hpi).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  ext j
  simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    StronglyContinuousSemigroup.realOperator_def, lpTwoTruncDiagSemigroup_apply_apply_apply,
    Real.coe_toNNReal t ht.le]

/-- Every vector of `EuclideanSpace ℝ (Fin n)` lies in `(lpTwoTruncDiagSemigroup n).domain`. -/
theorem lpTwoTruncDiagSemigroup_domain (n : ℕ) : (lpTwoTruncDiagSemigroup n).domain = ⊤ :=
  (lpTwoTruncDiagSemigroup_generator_eq n).1

/-- Generator action for `lpTwoTruncDiagSemigroup n`. -/
theorem lpTwoTruncDiagSemigroup_generator_apply_apply (n : ℕ)
    (w : (lpTwoTruncDiagSemigroup n).generator.domain) (i : Fin n) :
    (lpTwoTruncDiagSemigroup n).generator w i =
      -((i : ℝ) + 1) * (w : EuclideanSpace ℝ (Fin n)) i := by
  have hgen := (lpTwoTruncDiagSemigroup_generator_eq n).2
  have hw_top : (w : EuclideanSpace ℝ (Fin n)) ∈ ((lpTwoTruncDiagGen n).toPMap ⊤).domain := by simp
  rw [LinearPMap.congr_fun hgen w.property hw_top]; rfl

/-- Ambient diagonal decay semigroup on `lp (fun _ : ℕ ↦ ℝ) 2` acting by
`x k ↦ exp (-t * (k + 1)) * x k`. -/
def lpTwoDiagSemigroup : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2) :=
  StronglyContinuousSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun k : ℕ ↦ (k : ℝ) + 1) 1 (fun k ↦ by linarith)

@[simp]
theorem lpTwoDiagSemigroup_apply_apply_apply (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    lpTwoDiagSemigroup t x k = Real.exp (-((t : ℝ) * ((k : ℝ) + 1))) * x k :=
  StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply _ _ _ _ t x k

/-- Growth bound `(-1, 1)` for `lpTwoDiagSemigroup`. -/
theorem lpTwoDiagSemigroup_hasGrowthBound : lpTwoDiagSemigroup.HasGrowthBound (-1) 1 :=
  StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound _ _ _ _

/-- **Concrete `ℓ²` Trotter–Kato and core-consistency witness**: on `Z = lp (fun _ : ℕ ↦ ℝ) 2`
approximated by `Zₙ n = EuclideanSpace ℝ (Fin n)`, the truncated diagonal semigroups satisfy
core consistency on finitely supported sequences at `λ₀ = 0 > -1`, hence converge strongly and
compact-time uniformly to `lpTwoDiagSemigroup`. -/
theorem lpTwo_diag_trotter_kato_witness :
    IsApproxSequence lpTwoTruncProj lpTwoZeroEmbed 1 1 ∧
    lpTwoDiagSemigroup.HasGrowthBound (-1) 1 ∧
    (∀ n, (lpTwoTruncDiagSemigroup n).HasGrowthBound (-1) 1) ∧
    TendstoSemigroupSOT lpTwoTruncProj lpTwoZeroEmbed
      lpTwoTruncDiagSemigroup lpTwoDiagSemigroup ∧
    (∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (r : ℝ),
      TendstoUniformlyOn
        (fun n (t : ℝ) ↦ lpTwoZeroEmbed n ((lpTwoTruncDiagSemigroup n).realOperator t
          (lpTwoTruncProj n x)))
        (fun t : ℝ ↦ lpTwoDiagSemigroup.realOperator t x) atTop (Icc 0 r)) := by
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {z | ∃ N : ℕ, ∀ k ≥ N, z k = 0}
  have hD_sub : D ⊆ (lpTwoDiagSemigroup.domain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rintro z ⟨N, hN⟩
    rw [SetLike.mem_coe, lpTwoDiagSemigroup,
      StronglyContinuousSemigroup.ofLpMultiplication_mem_domain_iff,
      memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
    simp [hN k (by simpa [Finset.mem_range] using hk)]
  have hrange : Dense ((fun z : lpTwoDiagSemigroup.generator.domain ↦
      (0 : ℝ) • (z : lp (fun _ : ℕ ↦ ℝ) 2) - lpTwoDiagSemigroup.generator z) ''
      {z | (z : lp (fun _ : ℕ ↦ ℝ) 2) ∈ D}) := by
    intro y
    refine mem_closure_of_tendsto
      ((lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y).tendsto_sum_nat)
      (Eventually.of_forall fun N ↦ ?_)
    let sN : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ k ∈ Finset.range N, lp.single 2 k (y k)
    let f : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ * sN k
    have hf_supp : ∀ k ≥ N, f k = 0 := fun k hk ↦ by
      have hsN : sN k = 0 := by
        simp only [sN, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j hj ↦ by
          simp [lp.single_apply, ((Finset.mem_range.mp hj).trans_le hk).ne]
      simp [f, hsN]
    have hf_mem : Memℓp f 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
      simp [hf_supp k (by simpa [Finset.mem_range] using hk)]
    let z : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨f, hf_mem⟩
    refine ⟨⟨z, lpTwoDiagSemigroup.generator_domain.symm ▸ hD_sub ⟨N, hf_supp⟩⟩, ⟨N, hf_supp⟩, ?_⟩
    ext k
    simp only [zero_smul, zero_sub, FunLike.coe_neg, Pi.neg_apply, lpTwoDiagSemigroup]
    rw [StronglyContinuousSemigroup.ofLpMultiplication_generator_apply_apply]
    change -(-((k : ℝ) + 1) * f k) = sN k
    have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [f, neg_mul, neg_neg]; field_simp
  have hcons : ∀ (z : lp (fun _ : ℕ ↦ ℝ) 2) (hz : z ∈ D),
      ∃ zₙ : ∀ n, (lpTwoTruncDiagSemigroup n).generator.domain,
        Tendsto (fun n ↦ lpTwoZeroEmbed n (zₙ n : EuclideanSpace ℝ (Fin n))) atTop (𝓝 z) ∧
        Tendsto (fun n ↦ lpTwoZeroEmbed n ((lpTwoTruncDiagSemigroup n).generator (zₙ n)))
          atTop (𝓝 (lpTwoDiagSemigroup.generator
            ⟨z, lpTwoDiagSemigroup.generator_domain.symm ▸ hD_sub hz⟩)) := by
    rintro z ⟨N, hN⟩
    let zₙ : ∀ n, (lpTwoTruncDiagSemigroup n).generator.domain := fun n ↦
      ⟨lpTwoTruncProj n z, by
        rw [(lpTwoTruncDiagSemigroup n).generator_domain, lpTwoTruncDiagSemigroup_domain n]
        trivial⟩
    refine ⟨zₙ, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop N] with n hn
      ext k; by_cases hk : k < n
      · simp [zₙ, hk]
      · simp [zₙ, hk, hN k (hn.trans (not_lt.mp hk))]
    · filter_upwards [eventually_ge_atTop N] with n hn
      ext k; rw [lpTwoZeroEmbed_apply]; by_cases hk : k < n
      · rw [dite_eq_left hk, lpTwoTruncDiagSemigroup_generator_apply_apply]
        simp only [zₙ, lpTwoTruncProj_apply, lpTwoDiagSemigroup]
        rw [StronglyContinuousSemigroup.ofLpMultiplication_generator_apply_apply]
      · rw [dite_eq_right hk]; simp only [lpTwoDiagSemigroup]
        rw [StronglyContinuousSemigroup.ofLpMultiplication_generator_apply_apply]
        simp [hN k (hn.trans (not_lt.mp hk))]
  exact ⟨isApproxSequence_lpTwoTruncProj_zeroEmbed, lpTwoDiagSemigroup_hasGrowthBound,
    lpTwoTruncDiagSemigroup_hasGrowthBound,
    tendstoSemigroupSOT_of_core_consistency lpTwoDiagSemigroup
      lpTwoDiagSemigroup_hasGrowthBound lpTwoTruncDiagSemigroup_hasGrowthBound
      norm_lpTwoTruncProj_le_one norm_lpTwoZeroEmbed_le_one lpTwoTruncProj_lpTwoZeroEmbed
      (by norm_num : (-1 : ℝ) < 0) hD_sub hrange hcons,
    tendstoUniformlyOn_realOperator_of_core_consistency lpTwoDiagSemigroup
      lpTwoDiagSemigroup_hasGrowthBound lpTwoTruncDiagSemigroup_hasGrowthBound
      norm_lpTwoTruncProj_le_one norm_lpTwoZeroEmbed_le_one lpTwoTruncProj_lpTwoZeroEmbed
      (by norm_num : (-1 : ℝ) < 0) hD_sub hrange hcons⟩

/-- Spurious-tail extension `EuclideanSpace ℝ (Fin n) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`: agrees with
`0` for `n = 0`, and adds `(w 0) • eₙ` in the tail coordinate `n` for `n ≥ 1`. -/
def lpTwoSpuriousTailEmbed (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := (fun w ↦ if hn : 0 < n then
        lpTwoZeroEmbed n w + (w ⟨0, hn⟩) • (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) else 0 :
        EuclideanSpace ℝ (Fin n) → lp (fun _ : ℕ ↦ ℝ) 2)
      map_add' := fun u v ↦ by
        split_ifs with hn
        · simp only [map_add, PiLp.add_apply, add_smul]; abel
        · simp
      map_smul' := fun c w ↦ by
        split_ifs with hn
        · simp only [map_smul, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul,
            RingHom.id_apply]
        · simp }
    2
    fun w ↦ by
      split_ifs with hn
      · have hw0 : |w ⟨0, hn⟩| ≤ ‖w‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w ⟨0, hn⟩
        have hsingle : ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ 1 := by
          simp [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) n (1 : ℝ)]
        calc ‖lpTwoZeroEmbed n w +
              (w ⟨0, hn⟩) • (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖
            ≤ ‖lpTwoZeroEmbed n w‖ +
                ‖(w ⟨0, hn⟩) • (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ := norm_add_le _ _
          _ = ‖w‖ + |w ⟨0, hn⟩| * ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ := by
              rw [norm_lpTwoZeroEmbed, norm_smul, Real.norm_eq_abs]
          _ ≤ ‖w‖ + ‖w‖ * 1 := by gcongr
          _ = 2 * ‖w‖ := by ring
      · simp

/-- **Sharpness witness (`Pₙ Eₙ = id` and `‖Pₙ z‖ → ‖z‖` do not force `Eₙ (Pₙ z) → z`)**:
`(lpTwoTruncProj, lpTwoSpuriousTailEmbed)` forms a `(1, 2)`-approximation sequence on
`lp (fun _ : ℕ ↦ ℝ) 2`, yet `lpTwoSpuriousTailEmbed n (lpTwoTruncProj n e₀)` stays at unit
distance from `e₀ = lp.single 2 0 1` for every `n ≥ 1`. -/
theorem lpTwoSpuriousTailEmbed_not_tendsto_proj_comp :
    IsApproxSequence lpTwoTruncProj lpTwoSpuriousTailEmbed 1 2 ∧
    ∃ z : lp (fun _ : ℕ ↦ ℝ) 2,
      ¬ Tendsto (fun n ↦ lpTwoSpuriousTailEmbed n (lpTwoTruncProj n z)) atTop (𝓝 z) := by
  have hPE : ∀ n w, lpTwoTruncProj n (lpTwoSpuriousTailEmbed n w) = w := fun n w ↦ by
    ext i
    simp only [lpTwoSpuriousTailEmbed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, lpTwoTruncProj_apply]
    split_ifs with hn
    · rw [FunLike.coe_add, Pi.add_apply, lpTwoZeroEmbed_apply, dite_eq_left i.isLt,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      simp [i.isLt.ne]
    · exact False.elim (hn (Nat.zero_lt_of_lt i.isLt))
  have happrox : IsApproxSequence lpTwoTruncProj lpTwoSpuriousTailEmbed 1 2 :=
    ⟨one_pos, by norm_num, hPE, tendsto_norm_lpTwoTruncProj, norm_lpTwoTruncProj_le_one,
      fun n ↦ LinearMap.mkContinuous_norm_le _ (by norm_num) _⟩
  let z₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  refine ⟨happrox, z₀, fun htend ↦ ?_⟩
  have hnorm_tend := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr htend)
  have hconst : ∀ n ≥ 1, ‖lpTwoSpuriousTailEmbed n (lpTwoTruncProj n z₀) - z₀‖ = 1 := by
    intro n hn
    have hzero_ext : lpTwoZeroEmbed n (lpTwoTruncProj n z₀) = z₀ := by
      ext k; by_cases hk : k < n
      · simp [z₀, hk]
      · simp [z₀, hk, lp.single_apply, (Nat.lt_of_lt_of_le hn (not_lt.mp hk)).ne']
    have hdiff : lpTwoSpuriousTailEmbed n (lpTwoTruncProj n z₀) - z₀ =
        (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) := by
      rw [lpTwoSpuriousTailEmbed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only
      have hn0 : 0 < n := hn
      rw [dite_eq_left hn0, hzero_ext, add_sub_cancel_left]
      simp [z₀]
    rw [hdiff]
    exact (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) n (1 : ℝ)).trans
      (by norm_num)
  exact zero_ne_one (tendsto_nhds_unique hnorm_tend
    (tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hconst n hn).symm)))

end Witnesses
end SemigroupTheory
end
end
