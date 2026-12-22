module

public import PaperLib.MeasureTheory.Function.NFunction
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.Superlinear

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Anisotropic Trudinger $G$-Functions, Fenchel Conjugates, and $\Delta_2$-Conditions

Extended-valued (`E → EReal`) and finite-valued (`E → ℝ`) anisotropic Trudinger $G$-functions on a
real inner product space `E`, their Legendre–Fenchel complementary functions `gConj` and
`realGConj`, elementary properties (P1)–(P5), biconjugation and conjugation stability, the
anisotropic $\Delta_2$-condition, and canonical radial and quadratic witnesses.

## Main declarations

* `MeasureTheory.IsGFunction`, `isGFunction_def`, `isGFunction_iff`, and projections (`nonneg`,
  `convex_epigraph`, `tendsto_cobounded`, `map_zero`, `map_neg`, `exists_bdd_nhds_zero`,
  `lowerSemicontinuous`, `ne_bot`, `smul_le_of_le_one`).
* `MeasureTheory.IsRealGFunction`, `isRealGFunction_def`, `isRealGFunction_iff`,
  `isRealGFunction_of_convexOn`, `IsRealGFunction.continuous`, `IsRealGFunction.isGFunction`,
  `IsRealGFunction.bddAbove_closedBall`, `IsRealGFunction.bddAbove_ball`.
* `MeasureTheory.gConj`, `gConj_def`, `gConj_apply`, `MeasureTheory.realGConj`, `realGConj_def`,
  `realGConj_apply`.
* Properties (P1)–(P5): `IsGFunction.smul_add_smul_le`, `IsRealGFunction.smul_add_smul_le`,
  `inner_le_add_gConj`, `IsGFunction.inner_le_add_gConj`, `IsRealGFunction.inner_le_add_gConj`,
  `mem_subdifferential_iff_inner_eq_add_gConj`, `IsGFunction.mem_subdifferential_gConj_iff`,
  `IsRealGFunction.mem_subdifferential_iff_inner_eq_add_realGConj`,
  `IsRealGFunction.mem_subdifferential_gConj_iff`,
  `IsGFunction.inner_le_two_smul_of_mem_subdifferential`,
  `IsRealGFunction.inner_gradient_le_two_smul`, `IsRealGFunction.inner_gradient_nonneg`,
  `IsGFunction.exists_pos_mul_norm_le_add_one`, `IsRealGFunction.exists_pos_mul_norm_le_add_one`.
* Conjugation stability & biconjugation: `IsGFunction.gConj_gConj`, `IsGFunction.gConj`,
  `IsRealGFunction.gConj_ne_top_iff_superlinear`, `IsRealGFunction.coe_realGConj_of_superlinear`,
  `IsRealGFunction.realGConj_of_superlinear`,
  `IsRealGFunction.realGConj_realGConj_of_superlinear`,
  `IsRealGFunction.differentiableAt_zero_gConj_pos`.
* $\Delta_2$-theory: `SatisfiesAnisoDelta2`, `SatisfiesRealAnisoDelta2`,
  `SatisfiesGlobalAnisoDelta2`, `SatisfiesAnisoDelta2.ne_top_of_isGFunction`,
  `IsRealGFunction.superlinear_of_realGConj_delta2`, `IsRealGFunction.realGConj_of_gConj_delta2`,
  `IsRealGFunction.satisfiesRealAnisoDelta2_realGConj`, `SatisfiesRealAnisoDelta2.smul_le`,
  `satisfiesRealAnisoDelta2_iff_exterior_of_pos`, `not_satisfiesRealAnisoDelta2_flatBall`.
* Witnesses: `IsNFunction.isRealGFunction_comp_norm`, `isRealGFunction_half_norm_sq`,
  `differentiable_half_norm_sq`, `gConj_half_norm_sq`, `realGConj_half_norm_sq`,
  `satisfiesGlobalAnisoDelta2_half_norm_sq`.

## References

* Stefania M. Demaria, Fernando D. Mazzone, *Existence of periodic solutions for Hamiltonian
  inclusion systems using Clarke duality*, arXiv:2608.19289 (2026) (source licensed under CC BY
  4.0).
-/

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace

namespace MeasureTheory

@[expose] public noncomputable section

section GFunctionDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An extended-real function `φ : E → EReal` is a *Trudinger $G$-function* if it is nonnegative,
has convex real epigraph, diverges to `⊤` along `cobounded E`, vanishes at `0`, is even, is bounded
above on some ball around `0`, and is lower semicontinuous. -/
def IsGFunction (φ : E → EReal) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
    Tendsto φ (cobounded E) (𝓝 (⊤ : EReal)) ∧ φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧
    (∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ (M : EReal)) ∧ LowerSemicontinuous φ

theorem isGFunction_def (φ : E → EReal) :
    IsGFunction φ = ((∀ x, 0 ≤ φ x) ∧ Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
      Tendsto φ (cobounded E) (𝓝 (⊤ : EReal)) ∧ φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧
      (∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ (M : EReal)) ∧
      LowerSemicontinuous φ) := rfl

@[simp, grind =] theorem isGFunction_iff {φ : E → EReal} :
    IsGFunction φ ↔ (∀ x, 0 ≤ φ x) ∧ Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
      Tendsto φ (cobounded E) (𝓝 (⊤ : EReal)) ∧ φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧
      (∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ (M : EReal)) ∧
      LowerSemicontinuous φ := Iff.rfl

/-- Every Trudinger $G$-function is nonnegative. -/
theorem IsGFunction.nonneg {φ : E → EReal} (hφ : IsGFunction φ) (x : E) : 0 ≤ φ x := hφ.1 x

/-- Every Trudinger $G$-function has a convex real epigraph. -/
theorem IsGFunction.convex_epigraph {φ : E → EReal} (hφ : IsGFunction φ) :
    Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := hφ.2.1

/-- Every Trudinger $G$-function tends to `⊤` along `cobounded E`. -/
theorem IsGFunction.tendsto_cobounded {φ : E → EReal} (hφ : IsGFunction φ) :
    Tendsto φ (cobounded E) (𝓝 (⊤ : EReal)) := hφ.2.2.1

/-- Every Trudinger $G$-function vanishes at `0`. -/
theorem IsGFunction.map_zero {φ : E → EReal} (hφ : IsGFunction φ) : φ 0 = 0 := hφ.2.2.2.1

/-- Every Trudinger $G$-function is even. -/
theorem IsGFunction.map_neg {φ : E → EReal} (hφ : IsGFunction φ) (x : E) : φ (-x) = φ x :=
  hφ.2.2.2.2.1 x

/-- Every Trudinger $G$-function is bounded above on a closed ball centered at `0`. -/
theorem IsGFunction.exists_bdd_nhds_zero {φ : E → EReal} (hφ : IsGFunction φ) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ (M : EReal) := hφ.2.2.2.2.2.1

/-- Every Trudinger $G$-function is lower semicontinuous. -/
theorem IsGFunction.lowerSemicontinuous {φ : E → EReal} (hφ : IsGFunction φ) :
    LowerSemicontinuous φ := hφ.2.2.2.2.2.2

/-- Every Trudinger $G$-function never takes the value `⊥`. -/
theorem IsGFunction.ne_bot {φ : E → EReal} (hφ : IsGFunction φ) (x : E) : φ x ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hφ.nonneg x))

/-- Convex star-shaped scaling bound for an extended Trudinger $G$-function:
`φ (t • x) ≤ (t : EReal) * φ x` for `t ∈ [0, 1]`. -/
theorem IsGFunction.smul_le_of_le_one {φ : E → EReal} (hφ : IsGFunction φ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : E) : φ (t • x) ≤ (t : EReal) * φ x := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [hφ.map_zero]
  rcases eq_or_ne (φ x) ⊤ with hx | hx
  · rw [hx, EReal.coe_mul_top_of_pos ht_pos]; exact le_top
  have hle := TauCeti.le_coe_of_convex_epigraph hφ.convex_epigraph hx
    (by rw [hφ.map_zero]; exact EReal.coe_ne_top 0) ht0 (sub_nonneg.2 ht1) (add_sub_cancel t 1)
  rwa [smul_zero, add_zero, hφ.map_zero, EReal.toReal_zero, mul_zero, add_zero,
    EReal.coe_mul, EReal.coe_toReal hx (hφ.ne_bot x)] at hle

/-- A finite-valued function `φ : E → ℝ` is a *finite-valued Trudinger $G$-function* if it is
nonnegative, convex on `E`, diverges to `+∞` along `cobounded E`, vanishes at `0`, is even, and
is bounded above on some closed ball around `0`. -/
def IsRealGFunction (φ : E → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ ConvexOn ℝ Set.univ φ ∧ Tendsto φ (cobounded E) atTop ∧
    φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧ (∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ M)

theorem isRealGFunction_def (φ : E → ℝ) :
    IsRealGFunction φ = ((∀ x, 0 ≤ φ x) ∧ ConvexOn ℝ Set.univ φ ∧
      Tendsto φ (cobounded E) atTop ∧ φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧
      (∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ M)) := rfl

@[simp, grind =] theorem isRealGFunction_iff {φ : E → ℝ} :
    IsRealGFunction φ ↔ (∀ x, 0 ≤ φ x) ∧ ConvexOn ℝ Set.univ φ ∧
      Tendsto φ (cobounded E) atTop ∧ φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧
      (∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ M) := Iff.rfl

/-- Every finite-valued $G$-function is nonnegative. -/
theorem IsRealGFunction.nonneg {φ : E → ℝ} (hφ : IsRealGFunction φ) (x : E) : 0 ≤ φ x := hφ.1 x

/-- Every finite-valued $G$-function is convex on `E`. -/
theorem IsRealGFunction.convexOn {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    ConvexOn ℝ Set.univ φ := hφ.2.1

/-- Every finite-valued $G$-function diverges to `+∞` along `cobounded E`. -/
theorem IsRealGFunction.tendsto_cobounded {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    Tendsto φ (cobounded E) atTop := hφ.2.2.1

/-- Every finite-valued $G$-function vanishes at `0`. -/
theorem IsRealGFunction.map_zero {φ : E → ℝ} (hφ : IsRealGFunction φ) : φ 0 = 0 := hφ.2.2.2.1

/-- Every finite-valued $G$-function is even. -/
theorem IsRealGFunction.map_neg {φ : E → ℝ} (hφ : IsRealGFunction φ) (x : E) : φ (-x) = φ x :=
  hφ.2.2.2.2.1 x

/-- Every finite-valued $G$-function is bounded above on a closed ball centered at `0`. -/
theorem IsRealGFunction.exists_bdd_nhds_zero {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ x : E, ‖x‖ ≤ δ → φ x ≤ M := hφ.2.2.2.2.2

/-- Convex star-shaped scaling bound for a finite-valued $G$-function:
`φ (t • x) ≤ t * φ x` for `t ∈ [0, 1]`. -/
theorem IsRealGFunction.smul_le_of_le_one {φ : E → ℝ} (hφ : IsRealGFunction φ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : E) : φ (t • x) ≤ t * φ x := by
  have hc := hφ.convexOn.2 (mem_univ x) (mem_univ (0 : E)) ht0 (sub_nonneg.2 ht1)
    (add_sub_cancel t 1)
  simpa [smul_eq_mul, hφ.map_zero] using hc

/-- On a finite-dimensional real inner product space, any even convex function `φ : E → ℝ`
vanishing at `0` and tending to `+∞` along `cobounded E` is automatically a finite-valued
$G$-function. -/
theorem isRealGFunction_of_convexOn [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (htend : Tendsto φ (cobounded E) atTop)
    (h0 : φ 0 = 0) (heven : ∀ x, φ (-x) = φ x) : IsRealGFunction φ := by
  have hnn (x : E) : 0 ≤ φ x := by
    have hc := hconv.2 (mem_univ x) (mem_univ (-x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, heven] at hc
    rw [smul_neg, add_neg_cancel, h0] at hc; linarith
  have hcont : Continuous φ := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image hcont.continuousOn
  refine ⟨hnn, hconv, htend, h0, heven, 1, zero_lt_one, M, fun x hx ↦ hM ⟨x, ?_, rfl⟩⟩
  simpa [mem_closedBall, dist_zero_right] using hx

/-- Every finite-valued $G$-function is globally continuous (in arbitrary dimension, using
boundedness near `0`). -/
@[fun_prop] theorem IsRealGFunction.continuous {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    Continuous φ := by
  obtain ⟨δ, hδ, M, hM⟩ := hφ.exists_bdd_nhds_zero
  have hbdd : (𝓝 (0 : E)).IsBoundedUnder (· ≤ ·) φ :=
    ⟨M, eventually_map.2 (eventually_of_mem (Metric.ball_mem_nhds (0 : E) hδ) fun x hx ↦
      hM x (mem_ball_zero_iff.1 hx).le)⟩
  have htfae : (∃ x₀ ∈ (Set.univ : Set E), (𝓝 x₀).IsBoundedUnder (· ≤ ·) φ) ↔
      ContinuousOn φ Set.univ :=
    (hφ.convexOn.continuousOn_tfae isOpen_univ ⟨0, mem_univ 0⟩).out 4 2
  exact continuousOn_univ.1 (htfae.mp ⟨0, mem_univ 0, hbdd⟩)

/-- Coercing a finite-valued $G$-function to `EReal` yields an extended Trudinger $G$-function. -/
theorem IsRealGFunction.isGFunction {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    IsGFunction (fun x ↦ (φ x : EReal)) := by
  refine ⟨fun x ↦ EReal.coe_nonneg.2 (hφ.nonneg x), ?_,
    EReal.tendsto_coe_nhds_top_iff.2 hφ.tendsto_cobounded, by simp [hφ.map_zero],
    fun x ↦ by simp [hφ.map_neg], ?_,
    (continuous_coe_real_ereal.comp hφ.continuous).lowerSemicontinuous⟩
  · simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hφ.convexOn
  · obtain ⟨δ, hδ, M, hM⟩ := hφ.exists_bdd_nhds_zero
    exact ⟨δ, hδ, M, fun x hx ↦ EReal.coe_le_coe_iff.2 (hM x hx)⟩

/-- In a proper (hence finite-dimensional) inner product space, a finite-valued $G$-function is
bounded above on every closed ball. -/
theorem IsRealGFunction.bddAbove_closedBall [ProperSpace E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (x : E) (r : ℝ) : BddAbove (φ '' Metric.closedBall x r) :=
  (isCompact_closedBall x r).bddAbove_image hφ.continuous.continuousOn

/-- In a proper (hence finite-dimensional) inner product space, a finite-valued $G$-function is
bounded above on every open ball. -/
theorem IsRealGFunction.bddAbove_ball [ProperSpace E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (x : E) (r : ℝ) : BddAbove (φ '' Metric.ball x r) :=
  (hφ.bddAbove_closedBall x r).mono (Set.image_mono Metric.ball_subset_closedBall)

end GFunctionDefinitions

section ComplementaryFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre–Fenchel complementary function `φ⋆` of `φ : E → EReal` with respect to the
inner product pairing on `E`. -/
def gConj (φ : E → EReal) : E → EReal := TauCeti.fenchelConjugate (innerₗ E) φ

theorem gConj_def (φ : E → EReal) : gConj φ = TauCeti.fenchelConjugate (innerₗ E) φ := rfl

@[simp, grind =] theorem gConj_apply (φ : E → EReal) (y : E) :
    gConj φ y = TauCeti.fenchelConjugate (innerₗ E) φ y := rfl

/-- The real-valued representative of the complementary function of `φ : E → ℝ`. -/
def realGConj (φ : E → ℝ) (y : E) : ℝ := (gConj (fun x ↦ (φ x : EReal)) y).toReal

theorem realGConj_def (φ : E → ℝ) :
    realGConj φ = fun y ↦ (gConj (fun x ↦ (φ x : EReal)) y).toReal := rfl

@[simp, grind =] theorem realGConj_apply (φ : E → ℝ) (y : E) :
    realGConj φ y = (gConj (fun x ↦ (φ x : EReal)) y).toReal := rfl

private lemma IsGFunction.gConj_nonneg {φ : E → EReal} (hφ : IsGFunction φ) (y : E) :
    0 ≤ gConj φ y := by
  simpa [gConj_def, hφ.map_zero] using TauCeti.sub_le_fenchelConjugate (innerₗ E) φ 0 y

private lemma IsGFunction.gConj_map_zero {φ : E → EReal} (hφ : IsGFunction φ) :
    gConj φ 0 = 0 := by
  refine le_antisymm ?_ (hφ.gConj_nonneg 0)
  rw [gConj_apply]
  refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
  simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
  rw [← neg_zero]; exact EReal.neg_le_neg_iff.2 (hφ.nonneg x)

private lemma IsGFunction.gConj_map_neg {φ : E → EReal} (hφ : IsGFunction φ) (y : E) :
    gConj φ (-y) = gConj φ y := by
  simp only [gConj_apply, TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_ <;> refine iSup_le fun x ↦ ?_
  · simpa [hφ.map_neg x] using le_iSup (fun z ↦ ((innerₗ E z y : ℝ) : EReal) - φ z) (-x)
  · simpa [hφ.map_neg x] using le_iSup (fun z ↦ ((innerₗ E z (-y) : ℝ) : EReal) - φ z) (-x)

end ComplementaryFunction

section PropertiesP1ToP5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(P1) Superadditivity along rays** for extended $G$-functions:
`φ (a • x) + φ (b • x) ≤ φ ((a + b) • x)` for `0 ≤ a, b`. -/
theorem IsGFunction.smul_add_smul_le {φ : E → EReal} (hφ : IsGFunction φ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    φ (a • x) + φ (b • x) ≤ φ ((a + b) • x) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · simp [le_antisymm (by linarith) ha, le_antisymm (by linarith) hb, hφ.map_zero]
  have h1 := hφ.smul_le_of_le_one (div_nonneg ha hab.le)
    ((div_le_one hab).2 (le_add_of_nonneg_right hb)) ((a + b) • x)
  have h2 := hφ.smul_le_of_le_one (div_nonneg hb hab.le)
    ((div_le_one hab).2 (le_add_of_nonneg_left ha)) ((a + b) • x)
  rw [smul_smul, div_mul_cancel₀ _ hab.ne'] at h1 h2
  have hsum := add_le_add h1 h2
  rcases eq_or_ne (φ ((a + b) • x)) ⊤ with htop | htop
  · rw [htop] at hsum ⊢; exact le_top
  have hr : φ ((a + b) • x) = ((φ ((a + b) • x)).toReal : EReal) :=
    (EReal.coe_toReal htop (hφ.ne_bot _)).symm
  rw [hr] at hsum ⊢
  refine hsum.trans_eq ?_
  norm_cast; ring_nf; field_simp [hab.ne']

/-- **(P1) Superadditivity along rays** for finite-valued $G$-functions:
`φ (a • x) + φ (b • x) ≤ φ ((a + b) • x)` for `0 ≤ a, b`. -/
theorem IsRealGFunction.smul_add_smul_le {φ : E → ℝ} (hφ : IsRealGFunction φ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    φ (a • x) + φ (b • x) ≤ φ ((a + b) • x) := by
  have h := hφ.isGFunction.smul_add_smul_le ha hb x
  rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- **(P2) Fenchel–Young inequality** for `gConj`: `(⟪x, y⟫_ℝ : EReal) ≤ φ x + gConj φ y`
whenever neither summand is `⊥`. -/
theorem inner_le_add_gConj {φ : E → EReal} {x y : E} (hx : φ x ≠ ⊥) (hy : gConj φ y ≠ ⊥) :
    (⟪x, y⟫_ℝ : EReal) ≤ φ x + gConj φ y := by
  simpa only [gConj_def, innerₗ_apply_apply] using TauCeti.le_add_fenchelConjugate (innerₗ E) hx hy

/-- **(P2) Fenchel–Young inequality** for an extended $G$-function:
`(⟪x, y⟫_ℝ : EReal) ≤ φ x + gConj φ y` with no side conditions. -/
theorem IsGFunction.inner_le_add_gConj {φ : E → EReal} (hφ : IsGFunction φ) (x y : E) :
    (⟪x, y⟫_ℝ : EReal) ≤ φ x + gConj φ y :=
  _root_.MeasureTheory.inner_le_add_gConj (hφ.ne_bot x)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0)
      (by rw [hφ.map_zero]; exact EReal.coe_ne_top 0) y)

/-- **(P2) Real Fenchel–Young inequality** for a finite-valued $G$-function at points where
`gConj` is finite: `⟪x, y⟫_ℝ ≤ φ x + realGConj φ y`. -/
theorem IsRealGFunction.inner_le_add_gConj {φ : E → ℝ} (hφ : IsRealGFunction φ) (x : E) {y : E}
    (hy : gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤) : ⟪x, y⟫_ℝ ≤ φ x + realGConj φ y := by
  have h := hφ.isGFunction.inner_le_add_gConj x y
  have hbot : gConj (fun z ↦ (φ z : EReal)) y ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hφ.isGFunction.gConj_nonneg y))
  rwa [← EReal.coe_toReal hy hbot, ← realGConj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- **(P3) Fenchel identity** characterizing the subdifferential:
`y ∈ TauCeti.subdifferential (innerₗ E) φ x ↔ φ x + gConj φ y = (⟪x, y⟫_ℝ : EReal)`. -/
theorem mem_subdifferential_iff_inner_eq_add_gConj (φ : E → EReal) (x y : E) :
    y ∈ TauCeti.subdifferential (innerₗ E) φ x ↔ φ x + gConj φ y = (⟪x, y⟫_ℝ : EReal) := by
  simpa only [gConj_def, innerₗ_apply_apply] using
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E) (f := φ) (x := x) (y := y)

/-- **(P5) Coercive linear lower bound** for an extended $G$-function:
`∃ C > 0, ∀ x, (C * ‖x‖ : EReal) ≤ φ x + 1`. -/
theorem IsGFunction.exists_pos_mul_norm_le_add_one {φ : E → EReal} (hφ : IsGFunction φ) :
    ∃ C > (0 : ℝ), ∀ x : E, (C * ‖x‖ : EReal) ≤ φ x + 1 := by
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
    (hφ.tendsto_cobounded (Ioi_mem_nhds (EReal.coe_lt_top 1)))
  set R₀ : ℝ := max R 0 + 1
  have hR₀ : 0 < R₀ := by positivity
  refine ⟨1 / R₀, by positivity, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ R₀ with hx | hx
  · have hmul : (1 / R₀) * ‖x‖ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ hR₀]; simpa using hx
    exact (EReal.coe_le_coe_iff.2 hmul).trans
      (by simpa using add_le_add (hφ.nonneg x) (le_rfl : (1 : EReal) ≤ 1))
  · have hx_pos : 0 < ‖x‖ := hR₀.trans hx
    set t : ℝ := R₀ / ‖x‖
    have ht0 : 0 ≤ t := by positivity
    have hy_not : t • x ∉ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
        div_mul_cancel₀ _ hx_pos.ne', not_le]; linarith [le_max_left R 0]
    have h1_lt : (1 : EReal) ≤ (t : EReal) * φ x :=
      (hR hy_not).le.trans (hφ.smul_le_of_le_one ht0 ((div_le_one hx_pos).2 hx.le) x)
    rcases eq_or_ne (φ x) ⊤ with htop | htop
    · rw [htop, ← EReal.coe_one, EReal.top_add_of_ne_bot (EReal.coe_ne_bot 1)]; exact le_top
    have hr : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal htop (hφ.ne_bot x)).symm
    rw [hr, ← EReal.coe_one, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1_lt
    have hmul := mul_le_mul_of_nonneg_right h1_lt hx_pos.le
    have hprod : ‖x‖ * (t * (φ x).toReal) = R₀ * (φ x).toReal := by
      dsimp [t]; field_simp [hx_pos.ne']
    have hle_real : (1 / R₀) * ‖x‖ ≤ (φ x).toReal := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hR₀]; nlinarith
    rw [hr, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **(P5) Coercive linear lower bound** for a finite-valued $G$-function:
`∃ C > 0, ∀ x, C * ‖x‖ ≤ φ x + 1`. -/
theorem IsRealGFunction.exists_pos_mul_norm_le_add_one {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    ∃ C > (0 : ℝ), ∀ x : E, C * ‖x‖ ≤ φ x + 1 := by
  obtain ⟨C, hC, h⟩ := hφ.isGFunction.exists_pos_mul_norm_le_add_one
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hx := h x
  rwa [← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx

/-- **(P4) Subgradient form** for an extended $G$-function:
if `y ∈ ∂φ(x)`, then `(⟪y, x⟫_ℝ : EReal) ≤ φ (2 • x)`. -/
theorem IsGFunction.inner_le_two_smul_of_mem_subdifferential {φ : E → EReal} (hφ : IsGFunction φ)
    {x y : E} (hy : y ∈ TauCeti.subdifferential (innerₗ E) φ x) :
    (⟪y, x⟫_ℝ : EReal) ≤ φ (2 • x) := by
  have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hy (2 • x)
  have h2x : (2 : ℕ) • x - x = x := by rw [two_smul, add_sub_cancel_right]
  rw [h2x, innerₗ_apply_apply, real_inner_comm] at hsub
  exact (zero_add _).symm.trans_le ((add_le_add (hφ.nonneg x) le_rfl).trans hsub)

/-- **(P4) Differentiable form** for a finite-valued $G$-function on a Hilbert space:
`⟪gradient φ x, x⟫_ℝ ≤ φ (2 • x)`. -/
theorem IsRealGFunction.inner_gradient_le_two_smul [CompleteSpace E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) {x : E} (hd : DifferentiableAt ℝ φ x) :
    ⟪gradient φ x, x⟫_ℝ ≤ φ (2 • x) := by
  have htan := hφ.convexOn.inner_gradient_sub_le hd (2 • x)
  have h2x : (2 : ℕ) • x - x = x := by rw [two_smul, add_sub_cancel_right]
  rw [h2x] at htan; linarith [hφ.nonneg x]

/-- Nonnegativity of the radial derivative `⟪gradient φ x, x⟫_ℝ ≥ 0` for a finite-valued
$G$-function on a Hilbert space. -/
theorem IsRealGFunction.inner_gradient_nonneg [CompleteSpace E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) {x : E} (hd : DifferentiableAt ℝ φ x) :
    0 ≤ ⟪gradient φ x, x⟫_ℝ := by
  have htan := hφ.convexOn.inner_gradient_sub_le hd 0
  rw [zero_sub, inner_neg_right, hφ.map_zero, zero_sub] at htan; linarith [hφ.nonneg x]

end PropertiesP1ToP5

section ConjugationAndBiconjugation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fenchel–Moreau biconjugation** for extended Trudinger $G$-functions on a complete inner
product space: `gConj (gConj φ) = φ`. -/
theorem IsGFunction.gConj_gConj [CompleteSpace E] {φ : E → EReal} (hφ : IsGFunction φ) :
    gConj (gConj φ) = φ := by
  simpa only [gConj_def] using TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hφ.convex_epigraph hφ.lowerSemicontinuous hφ.ne_bot

/-- **(P3) Conjugate–subgradient reciprocity** for extended Trudinger $G$-functions on a complete
inner product space. -/
theorem IsGFunction.mem_subdifferential_gConj_iff [CompleteSpace E] {φ : E → EReal}
    (hφ : IsGFunction φ) (x y : E) :
    x ∈ TauCeti.subdifferential (innerₗ E) (gConj φ) y ↔
      y ∈ TauCeti.subdifferential (innerₗ E) φ x := by
  simpa only [gConj_def, _root_.flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) (f := φ) (x := x) (y := y)
      (by simpa only [gConj_def, _root_.flip_innerₗ] using congrFun hφ.gConj_gConj x)

/-- **(P3) Real Fenchel identity** for a finite-valued $G$-function: `y ∈ ∂φ(x)` if and only if
`gConj φ y ≠ ⊤` and `φ x + realGConj φ y = ⟪x, y⟫_ℝ`. -/
theorem IsRealGFunction.mem_subdifferential_iff_inner_eq_add_realGConj {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (x y : E) :
    y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x ↔
      gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤ ∧ φ x + realGConj φ y = ⟪x, y⟫_ℝ := by
  rw [mem_subdifferential_iff_inner_eq_add_gConj]
  have hbot : gConj (fun z ↦ (φ z : EReal)) y ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hφ.isGFunction.gConj_nonneg y))
  refine ⟨fun h ↦ ?_, fun ⟨hne, heq⟩ ↦ ?_⟩
  · have hne : gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.coe_add_top] at h; exact EReal.coe_ne_top _ h.symm
    exact ⟨hne, by rwa [← EReal.coe_toReal hne hbot, ← realGConj_apply, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at h⟩
  · rwa [← EReal.coe_toReal hne hbot, ← realGConj_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff]

/-- **(P3) Conjugate–subgradient reciprocity** for finite-valued $G$-functions on a complete inner
product space. -/
theorem IsRealGFunction.mem_subdifferential_gConj_iff [CompleteSpace E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (x y : E) :
    x ∈ TauCeti.subdifferential (innerₗ E) (gConj (fun z ↦ (φ z : EReal))) y ↔
      y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x :=
  hφ.isGFunction.mem_subdifferential_gConj_iff x y

/-- **Stability of Trudinger $G$-functions under Legendre–Fenchel conjugation**: if `φ` is an
extended $G$-function, then `gConj φ` is also an extended $G$-function (in arbitrary dimension). -/
theorem IsGFunction.gConj {φ : E → EReal} (hφ : IsGFunction φ) :
    IsGFunction (MeasureTheory.gConj φ) := by
  obtain ⟨δ, hδ, M, hM⟩ := hφ.exists_bdd_nhds_zero
  obtain ⟨C, hC, hP5⟩ := hφ.exists_pos_mul_norm_le_add_one
  refine ⟨hφ.gConj_nonneg, TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) φ, ?_,
    hφ.gConj_map_zero, hφ.gConj_map_neg, ?_,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ⟩
  · have hM_nn : 0 ≤ M := by
      have h0 := hM 0 (by simpa using hδ.le)
      rwa [hφ.map_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    have hlow : ∀ y : E, ((δ * ‖y‖ - M : ℝ) : EReal) ≤ MeasureTheory.gConj φ y := fun y ↦ by
      rcases eq_or_ne y 0 with rfl | hy
      · simp only [norm_zero, mul_zero, zero_sub, hφ.gConj_map_zero]
        exact EReal.coe_le_coe_iff.2 (neg_nonpos.2 hM_nn)
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      set x : E := (δ / ‖y‖) • y
      have hx_norm : ‖x‖ ≤ δ := by simp [x, norm_smul, abs_of_pos hδ, div_mul_cancel₀ _ hy_pos.ne']
      have hinner : ⟪x, y⟫_ℝ = δ * ‖y‖ := by
        simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div]
        field_simp [hy_pos.ne']
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ x y
      rw [innerₗ_apply_apply, hinner, ← gConj_apply] at hsub
      exact (EReal.coe_sub _ _ ▸ EReal.sub_le_sub le_rfl (hM x hx_norm)).trans hsub
    refine EReal.tendsto_nhds_top_iff_real.2 fun r ↦ ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.const_mul_atTop hδ).eventually_gt_atTop (r + M)]
      with y hy
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) (hlow y)
  · refine ⟨C, hC, 1, fun y hy ↦ ?_⟩
    rw [gConj_apply]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rcases eq_or_ne (φ x) ⊤ with htop | htop
    · rw [htop, EReal.sub_top]; exact bot_le
    have hx_coe : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal htop (hφ.ne_bot x)).symm
    have hP5_x := hP5 x
    rw [hx_coe, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at hP5_x
    rw [innerₗ_apply_apply, hx_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪x, y⟫_ℝ ≤ C * ‖x‖ := (real_inner_le_norm x y).trans
      ((mul_le_mul_of_nonneg_left hy (norm_nonneg x)).trans_eq (mul_comm _ _))
    linarith

private lemma IsGFunction.isRealGFunction_toReal {ψ : E → EReal} (hψ : IsGFunction ψ)
    (hfin : ∀ y, ψ y ≠ ⊤) : IsRealGFunction (fun y ↦ (ψ y).toReal) := by
  have hcoe : ∀ y, ((ψ y).toReal : EReal) = ψ y := fun y ↦ EReal.coe_toReal (hfin y) (hψ.ne_bot y)
  refine ⟨fun y ↦ EReal.toReal_nonneg (hψ.nonneg y),
    by simpa [hfin] using TauCeti.convexOn_toReal hψ.convex_epigraph hψ.ne_bot,
    by rw [← EReal.tendsto_coe_nhds_top_iff]; simpa [hcoe] using hψ.tendsto_cobounded,
    by simp [hψ.map_zero], fun y ↦ by dsimp only; rw [hψ.map_neg], ?_⟩
  obtain ⟨δ, hδ, M, hM⟩ := hψ.exists_bdd_nhds_zero
  refine ⟨δ, hδ, M, fun y hy ↦ ?_⟩
  have hle := hM y hy
  rwa [← hcoe y, EReal.coe_le_coe_iff] at hle

/-- **Finiteness of the conjugate equals superlinearity**: in finite dimensions, the conjugate of
a finite-valued $G$-function is finite everywhere if and only if `φ x / ‖x‖ → +∞` along
`cobounded E`. -/
theorem IsRealGFunction.gConj_ne_top_iff_superlinear [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) :
    (∀ y, gConj (fun x ↦ (φ x : EReal)) y ≠ ⊤) ↔
      Tendsto (fun x ↦ φ x / ‖x‖) (cobounded E) atTop := by
  constructor
  · intro hfin
    by_cases hd : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.1 hd
      have h0 : (Metric.closedBall (0 : E) 0)ᶜ ∈ cobounded E :=
        (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).mem_iff.2 ⟨0, trivial, Subset.rfl⟩
      exact Filter.tendsto_atTop.2 fun B ↦ Filter.mem_of_superset h0 fun x hx ↦
        absurd (by simp [Subsingleton.elim x 0]) hx
    have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    set d : ℕ := Module.finrank ℝ E
    set b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
    rw [Filter.tendsto_atTop]; intro B
    set A : ℝ := (max B 0 + 1) * (d : ℝ)
    let f : Fin d → ℝ := fun i ↦ realGConj φ (A • b i) + realGConj φ (-(A • b i))
    set K : ℝ := ∑ i : Fin d, f i
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max (K + 1) 1)] with x hx
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx)
    have hK_lt : K ≤ ‖x‖ := (le_trans (by linarith) (le_max_left _ _)).trans hx
    have hnorm_sum : ‖x‖ ≤ ∑ i : Fin d, |⟪b i, x⟫_ℝ| := calc
      ‖x‖ = ‖∑ i : Fin d, ⟪b i, x⟫_ℝ • b i‖ := by rw [b.sum_repr' x]
      _ ≤ ∑ i : Fin d, ‖⟪b i, x⟫_ℝ • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |⟪b i, x⟫_ℝ| := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one i, mul_one]
    have hex_i : ∃ i : Fin d, ‖x‖ / (d : ℝ) ≤ |⟪b i, x⟫_ℝ| := by
      by_contra! hlt
      have hsum_lt : ∑ i : Fin d, |⟪b i, x⟫_ℝ| < ∑ _i : Fin d, ‖x‖ / (d : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ (hlt i).le) ⟨⟨0, hd_pos⟩, Finset.mem_univ _, hlt _⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      rw [mul_div_cancel₀ ‖x‖ (Nat.cast_ne_zero.2 hd)] at hsum_lt; linarith
    obtain ⟨i, hi⟩ := hex_i
    set y : E := if 0 ≤ ⟪b i, x⟫_ℝ then A • b i else -(A • b i)
    have hinner : ⟪x, y⟫_ℝ = A * |⟪b i, x⟫_ℝ| := by
      rw [real_inner_comm]
      by_cases hsgn : 0 ≤ ⟪b i, x⟫_ℝ
      · simp [y, hsgn, real_inner_smul_left, abs_of_nonneg hsgn]
      · simp [y, hsgn, real_inner_smul_left, abs_of_neg (not_le.1 hsgn)]
    have hy_le_K : realGConj φ y ≤ K := by
      have hp_nn : 0 ≤ realGConj φ (A • b i) := EReal.toReal_nonneg (hφ.isGFunction.gConj_nonneg _)
      have hm_nn : 0 ≤ realGConj φ (-(A • b i)) :=
        EReal.toReal_nonneg (hφ.isGFunction.gConj_nonneg _)
      have hterm : realGConj φ y ≤ f i := by dsimp only [y, f]; split_ifs <;> linarith
      exact hterm.trans (Finset.single_le_sum (fun j _ ↦ by
        dsimp only [f]
        exact add_nonneg (EReal.toReal_nonneg (hφ.isGFunction.gConj_nonneg _))
          (EReal.toReal_nonneg (hφ.isGFunction.gConj_nonneg _))) (Finset.mem_univ i))
    have hfy := hφ.inner_le_add_gConj x (hfin y)
    have hA_mul : (max B 0 + 1) * ‖x‖ ≤ ⟪x, y⟫_ℝ := by
      rw [hinner]
      calc
        (max B 0 + 1) * ‖x‖ = A * (‖x‖ / (d : ℝ)) := by
          dsimp [A]; field_simp [Nat.cast_ne_zero.2 hd]
        _ ≤ A * |⟪b i, x⟫_ℝ| := mul_le_mul_of_nonneg_left hi (by positivity)
    rw [le_div_iff₀ hx_pos]
    calc
      B * ‖x‖ ≤ max B 0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le
      _ = (max B 0 + 1) * ‖x‖ - ‖x‖ := by ring
      _ ≤ ⟪x, y⟫_ℝ - K := sub_le_sub hA_mul hK_lt
      _ ≤ ⟪x, y⟫_ℝ - realGConj φ y := sub_le_sub_left hy_le_K _
      _ ≤ φ x := by linarith
  · intro htend y
    rw [Metric.cobounded_eq_cocompact] at htend
    rw [gConj_apply]
    exact hφ.continuous.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear htend y

/-- When `φ` is superlinear in finite dimensions, `realGConj φ` agrees with `gConj φ` everywhere. -/
theorem IsRealGFunction.coe_realGConj_of_superlinear [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (htend : Tendsto (fun x ↦ φ x / ‖x‖) (cobounded E) atTop)
    (y : E) : (realGConj φ y : EReal) = gConj (fun x ↦ (φ x : EReal)) y :=
  EReal.coe_toReal (hφ.gConj_ne_top_iff_superlinear.2 htend y) (hφ.isGFunction.gConj.ne_bot y)

/-- When `φ` is a superlinear finite-valued $G$-function in finite dimensions, `realGConj φ` is
also a finite-valued $G$-function. -/
theorem IsRealGFunction.realGConj_of_superlinear [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (htend : Tendsto (fun x ↦ φ x / ‖x‖) (cobounded E) atTop) :
    IsRealGFunction (realGConj φ) :=
  hφ.isGFunction.gConj.isRealGFunction_toReal (hφ.gConj_ne_top_iff_superlinear.2 htend)

/-- **Real biconjugation**: when `φ` is a superlinear finite-valued $G$-function in finite
dimensions, `realGConj (realGConj φ) = φ`. -/
theorem IsRealGFunction.realGConj_realGConj_of_superlinear [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (htend : Tendsto (fun x ↦ φ x / ‖x‖) (cobounded E) atTop) :
    realGConj (realGConj φ) = φ := by
  ext x
  have hcoe : (fun y ↦ (realGConj φ y : EReal)) = gConj (fun z ↦ (φ z : EReal)) :=
    funext (hφ.coe_realGConj_of_superlinear htend)
  rw [realGConj_apply, hcoe, congrFun hφ.isGFunction.gConj_gConj x, EReal.toReal_coe]

/-- If a finite-valued $G$-function `φ` is differentiable at `0`, then its conjugate is strictly
positive away from `0`. -/
theorem IsRealGFunction.differentiableAt_zero_gConj_pos {φ : E → ℝ} (hφ : IsRealGFunction φ)
    (hd : DifferentiableAt ℝ φ 0) {y : E} (hy : y ≠ 0) :
    (0 : EReal) < gConj (fun x ↦ (φ x : EReal)) y := by
  have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun x ↦ hφ.map_zero ▸ hφ.nonneg x
  have hf0 : HasFDerivAt φ (0 : E →L[ℝ] ℝ) 0 := hmin.fderiv_eq_zero ▸ hd.hasFDerivAt
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hlo : ∀ᶠ x in 𝓝 (0 : E), ‖φ x‖ ≤ (‖y‖ / 2) * ‖x‖ := by
    simpa [hφ.map_zero] using (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf0).def (half_pos hy_pos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  set x : E := ((r / 2) / ‖y‖) • y
  have hnorm_x : ‖x‖ = r / 2 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr) hy_pos),
      div_mul_cancel₀ _ hy_pos.ne']
  have hφx : φ x ≤ (‖y‖ / 2) * ‖x‖ := by
    have h := hball (by rw [dist_zero_right, hnorm_x]; linarith)
    rwa [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg x)] at h
  have hinner : ⟪x, y⟫_ℝ = (r / 2) * ‖y‖ := by
    simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hy_pos.ne']
  have hpos_val : 0 < ⟪x, y⟫_ℝ - φ x := by
    rw [hnorm_x] at hφx; linarith [mul_pos (half_pos hr) (half_pos hy_pos)]
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) x y
  rw [innerₗ_apply_apply, ← EReal.coe_sub, ← gConj_apply] at hsub
  exact lt_of_lt_of_le (EReal.coe_pos.2 hpos_val) hsub

end ConjugationAndBiconjugation

section AnisotropicDelta2Defs

variable {E : Type*} [AddCommMonoid E]

/-- An extended-valued function `φ : E → EReal` satisfies the *anisotropic $\Delta_2$-condition*
if there exists `C > 0` such that `φ (2 • x) ≤ C * φ x + 1` for all `x : E`. -/
def SatisfiesAnisoDelta2 (φ : E → EReal) : Prop :=
  ∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ (C : EReal) * φ x + 1

theorem satisfiesAnisoDelta2_def (φ : E → EReal) :
    SatisfiesAnisoDelta2 φ = (∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ (C : EReal) * φ x + 1) := rfl

@[simp, grind =] theorem satisfiesAnisoDelta2_iff {φ : E → EReal} :
    SatisfiesAnisoDelta2 φ ↔ ∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ (C : EReal) * φ x + 1 := Iff.rfl

/-- A finite-valued function `φ : E → ℝ` satisfies the *anisotropic $\Delta_2$-condition* if
there exists `C > 0` such that `φ (2 • x) ≤ C * φ x + 1` for all `x : E`. -/
def SatisfiesRealAnisoDelta2 (φ : E → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ C * φ x + 1

theorem satisfiesRealAnisoDelta2_def (φ : E → ℝ) :
    SatisfiesRealAnisoDelta2 φ = (∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ C * φ x + 1) := rfl

@[simp, grind =] theorem satisfiesRealAnisoDelta2_iff {φ : E → ℝ} :
    SatisfiesRealAnisoDelta2 φ ↔ ∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ C * φ x + 1 := Iff.rfl

/-- A finite-valued function `φ : E → ℝ` satisfies the *global anisotropic $\Delta_2$-condition*
if there exists `C > 0` such that `φ (2 • x) ≤ C * φ x` for all `x : E`. -/
def SatisfiesGlobalAnisoDelta2 (φ : E → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ C * φ x

theorem satisfiesGlobalAnisoDelta2_def (φ : E → ℝ) :
    SatisfiesGlobalAnisoDelta2 φ = (∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ C * φ x) := rfl

@[simp, grind =] theorem satisfiesGlobalAnisoDelta2_iff {φ : E → ℝ} :
    SatisfiesGlobalAnisoDelta2 φ ↔ ∃ C > (0 : ℝ), ∀ x, φ (2 • x) ≤ C * φ x := Iff.rfl

/-- Global anisotropic $\Delta_2$ implies the standard anisotropic $\Delta_2$-condition. -/
theorem SatisfiesGlobalAnisoDelta2.satisfiesRealAnisoDelta2 {φ : E → ℝ}
    (h : SatisfiesGlobalAnisoDelta2 φ) : SatisfiesRealAnisoDelta2 φ :=
  let ⟨C, hC, hbound⟩ := h
  ⟨C, hC, fun x ↦ (hbound x).trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Real and extended anisotropic $\Delta_2$-conditions coincide for `ℝ`-valued functions. -/
theorem satisfiesRealAnisoDelta2_iff_anisoDelta2 {φ : E → ℝ} :
    SatisfiesRealAnisoDelta2 φ ↔ SatisfiesAnisoDelta2 (fun x ↦ (φ x : EReal)) := by
  simp only [satisfiesRealAnisoDelta2_iff, satisfiesAnisoDelta2_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff]

end AnisotropicDelta2Defs

section AnisotropicDelta2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An extended Trudinger $G$-function satisfying `SatisfiesAnisoDelta2` is finite everywhere. -/
theorem SatisfiesAnisoDelta2.ne_top_of_isGFunction {ψ : E → EReal}
    (hd2 : SatisfiesAnisoDelta2 ψ) (hψ : IsGFunction ψ) (y : E) : ψ y ≠ ⊤ := by
  obtain ⟨δ, hδ, M, hM⟩ := hψ.exists_bdd_nhds_zero
  obtain ⟨C, _, hC⟩ := hd2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖y‖ / δ) one_lt_two
  set z₀ : E := ((2 : ℝ) ^ n)⁻¹ • y
  have hz₀_norm : ‖z₀‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hδ).1 hn.le]
  have hfin_pow : ∀ k : ℕ, ψ (((2 : ℝ) ^ k) • z₀) ≠ ⊤ := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, one_smul]; exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM z₀ hz₀_norm)
    | succ k ih =>
      have h2 : ((2 : ℝ) ^ (k + 1)) • z₀ = (2 : ℕ) • (((2 : ℝ) ^ k) • z₀) := by
        rw [pow_succ', mul_smul, ← Nat.cast_smul_eq_nsmul ℝ 2]; simp
      rw [h2]
      refine ne_top_of_le_ne_top (EReal.add_ne_top ?_ (EReal.coe_ne_top 1)) (hC _)
      exact (EReal.mul_ne_top (C : EReal) (ψ (((2 : ℝ) ^ k) • z₀))).2
        ⟨.inl (EReal.coe_ne_bot C), .inr (hψ.ne_bot _), .inl (EReal.coe_ne_top C), .inr ih⟩
  have hy_eq : ((2 : ℝ) ^ n) • z₀ = y := by
    dsimp only [z₀]; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  simpa only [hy_eq] using hfin_pow n

/-- If `φ` is a finite-valued $G$-function whose extended conjugate satisfies
`SatisfiesAnisoDelta2`, then `φ` is superlinear (`φ x / ‖x‖ → +∞`). -/
theorem IsRealGFunction.superlinear_of_realGConj_delta2 [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (hd2 : SatisfiesAnisoDelta2 (gConj (fun x ↦ (φ x : EReal)))) :
    Tendsto (fun x ↦ φ x / ‖x‖) (cobounded E) atTop :=
  hφ.gConj_ne_top_iff_superlinear.1 (hd2.ne_top_of_isGFunction hφ.isGFunction.gConj)

/-- If `φ` is a finite-valued $G$-function whose extended conjugate satisfies
`SatisfiesAnisoDelta2`, then `realGConj φ` is a finite-valued $G$-function. -/
theorem IsRealGFunction.realGConj_of_gConj_delta2 [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (hd2 : SatisfiesAnisoDelta2 (gConj (fun x ↦ (φ x : EReal)))) :
    IsRealGFunction (realGConj φ) :=
  hφ.realGConj_of_superlinear (hφ.superlinear_of_realGConj_delta2 hd2)

/-- If `φ` is a finite-valued $G$-function whose extended conjugate satisfies
`SatisfiesAnisoDelta2`, then `realGConj φ` satisfies `SatisfiesRealAnisoDelta2`. -/
theorem IsRealGFunction.satisfiesRealAnisoDelta2_realGConj [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (hd2 : SatisfiesAnisoDelta2 (gConj (fun x ↦ (φ x : EReal)))) :
    SatisfiesRealAnisoDelta2 (realGConj φ) := by
  have hcoe : (fun y ↦ (realGConj φ y : EReal)) = gConj (fun x ↦ (φ x : EReal)) :=
    funext (hφ.coe_realGConj_of_superlinear (hφ.superlinear_of_realGConj_delta2 hd2))
  rwa [satisfiesRealAnisoDelta2_iff_anisoDelta2, hcoe]

/-- Iteration of the $\Delta_2$-condition: for any scalar `c : ℝ`, there exist `K > 0` and
`M ≥ 0` such that `φ (c • x) ≤ K * φ x + M` for all `x : E`. -/
theorem SatisfiesRealAnisoDelta2.smul_le {φ : E → ℝ} (hd2 : SatisfiesRealAnisoDelta2 φ)
    (hφ : IsRealGFunction φ) (c : ℝ) :
    ∃ K > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ x, φ (c • x) ≤ K * φ x + M := by
  obtain ⟨C, hC, hstep⟩ := hd2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |c| one_lt_two
  have hpow_le : ∀ k : ℕ, ∃ K > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ x, φ (((2 : ℝ) ^ k) • x) ≤ K * φ x + M := fun k ↦ by
    induction k with
    | zero => exact ⟨1, zero_lt_one, 0, le_rfl, fun x ↦ by simp⟩
    | succ k ih =>
      obtain ⟨K, hK, M, hM, hk⟩ := ih
      refine ⟨C * K, mul_pos hC hK, C * M + 1, by positivity, fun x ↦ ?_⟩
      have h2 : ((2 : ℝ) ^ (k + 1)) • x = (2 : ℕ) • (((2 : ℝ) ^ k) • x) := by
        rw [pow_succ', mul_smul, ← Nat.cast_smul_eq_nsmul ℝ 2]; simp
      rw [h2]
      calc
        φ ((2 : ℕ) • (((2 : ℝ) ^ k) • x)) ≤ C * φ (((2 : ℝ) ^ k) • x) + 1 := hstep _
        _ ≤ C * (K * φ x + M) + 1 := by gcongr; exact hk x
        _ = C * K * φ x + (C * M + 1) := by ring
  obtain ⟨K, hK, M, hM, hkn⟩ := hpow_le n
  refine ⟨K, hK, M, hM, fun x ↦ ?_⟩
  have hneg : φ (c • x) = φ (|c| • x) := (le_total 0 c).elim
    (fun hc ↦ by rw [abs_of_nonneg hc]) (fun hc ↦ by rw [abs_of_nonpos hc, neg_smul, hφ.map_neg])
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsm := hφ.smul_le_of_le_one (div_nonneg (abs_nonneg c) h2n_pos.le)
    ((div_le_one h2n_pos).2 hn.le) (((2 : ℝ) ^ n) • x)
  rw [smul_smul, div_mul_cancel₀ _ h2n_pos.ne'] at hsm
  rw [hneg]
  exact (hsm.trans (mul_le_of_le_one_left (hφ.nonneg _) ((div_le_one h2n_pos).2 hn.le))).trans
    (hkn x)

/-- In finite dimensions, if a finite-valued $G$-function `φ` is strictly positive away from `0`,
then `SatisfiesRealAnisoDelta2 φ` is equivalent to the classical exterior $\Delta_2$-condition
`∃ r₀ > 0, ∃ C > 0, ∀ x, r₀ < ‖x‖ → φ (2 • x) ≤ C * φ x`. -/
theorem satisfiesRealAnisoDelta2_iff_exterior_of_pos [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (hpos : ∀ x ≠ 0, 0 < φ x) :
    SatisfiesRealAnisoDelta2 φ ↔
      ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x, r₀ < ‖x‖ → φ (2 • x) ≤ C * φ x := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
      (hφ.tendsto_cobounded.eventually (eventually_ge_atTop (1 : ℝ)))
    refine ⟨max R 0 + 1, by positivity, C + 1, by positivity, fun x hx ↦ ?_⟩
    have hx_not : x ∉ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith [le_max_left R 0]
    linarith [hbound x, hR hx_not]
  · rintro ⟨r₀, hr₀, C, hC, hext⟩
    have hcont2 : Continuous (fun x : E ↦ φ ((2 : ℕ) • x)) :=
      hφ.continuous.comp (continuous_const_smul 2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcont2.tendsto 0).eventually (Iio_mem_nhds (by simp [hφ.map_zero] : φ ((2 : ℕ) • 0) < 1)))
    set K : Set E := Metric.closedBall (0 : E) r₀ ∩ {x : E | δ ≤ ‖x‖}
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall (0 : E) r₀).inter_right (isClosed_le continuous_const continuous_norm)
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine ⟨C, hC, fun x ↦ ?_⟩
      rcases lt_or_ge ‖x‖ δ with hxd | hxd
      · linarith [hball (by simpa [dist_zero_right] using hxd), mul_nonneg hC.le (hφ.nonneg x)]
      · exact (lt_or_ge r₀ ‖x‖).elim (fun hxr ↦ by linarith [hext x hxr]) fun hxr ↦
          (hK_emp.subset ⟨by simpa [mem_closedBall, dist_zero_right] using hxr, hxd⟩).elim
    · obtain ⟨xₘ, hxₘ, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hφ.continuous.continuousOn
      obtain ⟨x_M, -, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hcont2.continuousOn
      have hm_pos : 0 < φ xₘ := hpos xₘ fun h0 ↦ by
        have h : δ ≤ ‖xₘ‖ := hxₘ.2; rw [h0, norm_zero] at h; linarith
      set C' : ℝ := max C (φ ((2 : ℕ) • x_M) / φ xₘ)
      have hC'_le : C ≤ C' := le_max_left _ _
      have hC'_pos : 0 < C' := lt_of_lt_of_le hC hC'_le
      refine ⟨C', hC'_pos, fun x ↦ ?_⟩
      rcases lt_or_ge ‖x‖ δ with hxd | hxd
      · linarith [hball (by simpa [dist_zero_right] using hxd), mul_nonneg hC'_pos.le (hφ.nonneg x)]
      · rcases lt_or_ge r₀ ‖x‖ with hxr | hxr
        · linarith [(hext x hxr).trans (mul_le_mul_of_nonneg_right hC'_le (hφ.nonneg x))]
        · have hxK : x ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hxr, hxd⟩
          have h1 : φ ((2 : ℕ) • x) ≤ φ ((2 : ℕ) • x_M) := hmax hxK
          have h3 : φ ((2 : ℕ) • x_M) ≤ C' * φ xₘ := (div_le_iff₀ hm_pos).1 (le_max_right _ _)
          linarith [h1, h3, mul_le_mul_of_nonneg_left (hmin hxK : φ xₘ ≤ φ x) hC'_pos.le]

/-- The flat-ball radial quadratic `x ↦ 100 * (max (|x| - 1) 0) ^ 2` on `ℝ` is a finite-valued
$G$-function. -/
theorem isRealGFunction_flatBall :
    IsRealGFunction (fun x : ℝ ↦ 100 * (max (|x| - 1) 0) ^ 2) := by
  have hconv_abs : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have hconv_max : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (|x| - 1) 0) :=
    (hconv_abs.add (convexOn_const (-1 : ℝ) convex_univ)).sup (convexOn_const 0 convex_univ)
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ 100 * (max (|x| - 1) 0) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hm := hconv_max.2 (mem_univ x) (mem_univ y) ha hb hab
    have hsq := (convexOn_pow 2).2 (mem_Ici.2 (le_max_right (|x| - 1) 0))
      (mem_Ici.2 (le_max_right (|y| - 1) 0)) ha hb hab
    simp only [smul_eq_mul] at hm hsq
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2, hsq]
  refine ⟨fun _ ↦ by positivity, hconv, ?_, by norm_num, fun x ↦ by simp [abs_neg],
    1, zero_lt_one, 0, fun x hx ↦ ?_⟩
  · have ht1 : Tendsto (fun x : ℝ ↦ max (|x| - 1) 0) (cobounded ℝ) atTop :=
      tendsto_atTop_mono (fun x ↦ le_max_left (|x| - 1) 0) (by
        simpa only [Real.norm_eq_abs, sub_eq_add_neg] using
          tendsto_atTop_add_const_right (cobounded ℝ) (-1) (tendsto_norm_cobounded_atTop (E := ℝ)))
    exact ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp ht1).const_mul_atTop
      (by norm_num : (0 : ℝ) < 100)
  · simp [max_eq_right (sub_nonpos.2 (by simpa [Real.norm_eq_abs] using hx))]

/-- The flat-ball function `x ↦ 100 * (max (|x| - 1) 0) ^ 2` satisfies the exterior
$\Delta_2$-condition with `r₀ = 2` and `C = 9`. -/
theorem flatBall_exterior_le :
    ∀ x : ℝ, (2 : ℝ) < ‖x‖ →
      100 * (max (|2 • x| - 1) 0) ^ 2 ≤ 9 * (100 * (max (|x| - 1) 0) ^ 2) := by
  intro x hx
  rw [Real.norm_eq_abs] at hx
  have h2x : |2 • x| = 2 * |x| := by rw [two_smul, ← two_mul, abs_mul, abs_of_pos zero_lt_two]
  rw [h2x, max_eq_left (by linarith : 0 ≤ 2 * |x| - 1), max_eq_left (by linarith : 0 ≤ |x| - 1)]
  nlinarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * |x| - 1 ≤ 3 * (|x| - 1)) 2]

/-- **Sharpness counterexample**: `x ↦ 100 * (max (|x| - 1) 0) ^ 2` is a finite-valued
$G$-function satisfying the exterior $\Delta_2$-condition yet failing `SatisfiesRealAnisoDelta2`
because it vanishes on `[-1, 1]`. -/
theorem not_satisfiesRealAnisoDelta2_flatBall :
    ¬ SatisfiesRealAnisoDelta2 (fun x : ℝ ↦ 100 * (max (|x| - 1) 0) ^ 2) := by
  rintro ⟨C, _, hbound⟩
  have h1 := hbound 1
  norm_num [two_smul] at h1

end AnisotropicDelta2

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Bridge from real $N$-functions to finite-valued $G$-functions**: if `Φ : ℝ → ℝ` is an
$N$-function, then `x ↦ Φ ‖x‖` is a finite-valued Trudinger $G$-function on `E`. -/
theorem IsNFunction.isRealGFunction_comp_norm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    IsRealGFunction (fun x : E ↦ Φ ‖x‖) := by
  refine ⟨fun x ↦ hΦ.nonneg ‖x‖, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    hΦ.tendsto_atTop.comp tendsto_norm_cobounded_atTop, by simp [hΦ.map_zero],
    fun x ↦ by simp [norm_neg], 1, zero_lt_one, Φ 1, fun x hx ↦
      hΦ.strictMonoOn_Ici.monotoneOn (mem_Ici.2 (norm_nonneg x)) (mem_Ici.2 zero_le_one) hx⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb])
  have hmon := hΦ.strictMonoOn_Ici.monotoneOn (mem_Ici.2 (norm_nonneg _))
    (mem_Ici.2 (add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y)))) hnorm
  have hconv := hΦ.convexOn.2 (mem_univ ‖x‖) (mem_univ ‖y‖) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hmon.trans hconv

/-- **Quadratic witness**: `x ↦ (1 / 2) * ‖x‖ ^ 2` is a finite-valued Trudinger $G$-function. -/
theorem isRealGFunction_half_norm_sq :
    IsRealGFunction (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  convert (isNFunction_rpow_div one_lt_two).isRealGFunction_comp_norm (E := E) using 2 with x
  rw [abs_of_nonneg (norm_nonneg x), Real.rpow_two]; ring

/-- The quadratic $G$-function `x ↦ (1 / 2) * ‖x‖ ^ 2` is globally Fréchet differentiable. -/
theorem differentiable_half_norm_sq :
    Differentiable ℝ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
  fun x ↦ ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt).const_mul (1 / 2 : ℝ)

/-- Extended self-duality of `x ↦ (1 / 2) * ‖x‖ ^ 2` under `gConj`. -/
theorem gConj_half_norm_sq (y : E) :
    gConj (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rw [gConj_apply]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq; linarith
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) y y
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← EReal.coe_sub] at h
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans h

/-- Real self-duality of `x ↦ (1 / 2) * ‖x‖ ^ 2` under `realGConj`. -/
theorem realGConj_half_norm_sq :
    realGConj (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  ext y; rw [realGConj_apply, gConj_half_norm_sq, EReal.toReal_coe]

/-- The quadratic $G$-function `x ↦ (1 / 2) * ‖x‖ ^ 2` satisfies `SatisfiesGlobalAnisoDelta2`
with constant `4`. -/
theorem satisfiesGlobalAnisoDelta2_half_norm_sq :
    SatisfiesGlobalAnisoDelta2 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨4, by norm_num, fun x ↦ ?_⟩
  dsimp only
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num; linarith

/-- Negative non-tautology witness: the zero function on a nontrivial inner product space is not
an extended Trudinger $G$-function. -/
theorem not_isGFunction_zero [Nontrivial E] :
    ¬ IsGFunction (fun _ : E ↦ (0 : EReal)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
    (h.tendsto_cobounded (Ioi_mem_nhds (EReal.coe_lt_top 0)))
  set y : E := ((max R 0 + 1) / ‖x‖) • x
  have hy_norm : max R 0 + 1 ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne']
  have hy_not : y ∉ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith [le_max_left R 0]
  exact lt_irrefl (0 : EReal) (hR hy_not)

/-- Negative non-tautology witness: the zero function on a nontrivial inner product space is not
a finite-valued $G$-function. -/
theorem not_isRealGFunction_zero [Nontrivial E] :
    ¬ IsRealGFunction (fun _ : E ↦ (0 : ℝ)) := fun h ↦
  not_isGFunction_zero (E := E) (by simpa using h.isGFunction)

end Witnesses

end

end MeasureTheory
