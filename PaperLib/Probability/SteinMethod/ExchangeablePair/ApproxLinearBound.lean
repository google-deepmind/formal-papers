module

public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Approximate-Linear Stein Exchangeable Pairs and Wasserstein Bounds

General approximate-linear Stein exchangeable-pair definitions, `[Nontrivial]` Gaussian positive
and negative witnesses, the approximate exchangeable-pair Stein identity for bounded measurable
test functions, and Eichelsbacher–Löwe / Chen–Goldstein–Shao $1$-Wasserstein normal approximation
bounds.

## Main declarations

* `ProbabilityTheory.IsApproxLinearSteinPair`,
  `ProbabilityTheory.isApproxLinearSteinPair_def`,
  `ProbabilityTheory.isApproxLinearSteinPair_iff`,
  `ProbabilityTheory.IsLinearSteinPair.isApproxLinearSteinPair`,
  `ProbabilityTheory.isApproxLinearSteinPair_gaussianReal_neg`,
  `ProbabilityTheory.isApproxLinearSteinPair_gaussianReal_self_neg`,
  `ProbabilityTheory.not_isApproxLinearSteinPair_gaussianReal_self_zero`,
  `ProbabilityTheory.exists_isApproxLinearSteinPair`,
  `ProbabilityTheory.exists_not_isApproxLinearSteinPair`: approximate linear-regression Stein
  exchangeable pairs `P[W - W' | m] =ᵐ[P] lam * (W + R)` with `[Nontrivial]` positive and
  negative Gaussian witnesses.
* `ProbabilityTheory.IsApproxLinearSteinPair.memLp_snd`,
  `ProbabilityTheory.IsApproxLinearSteinPair.integrable_sub_sq`,
  `ProbabilityTheory.IsApproxLinearSteinPair.integral_mul_eq_of_bounded`: $L^p$ transfer and
  approximate exchangeable-pair Stein identity for bounded measurable test functions.
* `ProbabilityTheory.IsApproxLinearSteinPair.abs_integral_sub_gaussianReal_le`,
  `ProbabilityTheory.IsApproxLinearSteinPair.wassersteinEDist_map_gaussianReal_le`: approximate
  linear Stein $1$-Wasserstein normal approximation bounds.

## References

* Lê Vǎn Thành, Nguyen Ngoc Tu, *Error bounds in normal approximation for the squared-length of
  total spin in the mean field classical $N$-vector models*, arXiv:1903.02216 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Approximate-Linear Stein Exchangeable Pairs and Stein Identity -/

section ApproxLinearSteinDefs

/-- `(W, W')` is an approximate `lam`-linear Stein exchangeable pair on `(Ω, m₀, P)` with
respect to a sub-σ-algebra `m ≤ m₀` and remainder `R : Ω → ℝ` if `0 < lam`, `W` is `m`-measurable,
`W`, `W'`, and `R` are `P`-integrable, `(W, W')` is exchangeable under `P`, and
`P[W - W' | m] =ᵐ[P] lam * (W + R)`. -/
def IsApproxLinearSteinPair {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ) (W W' R : Ω → ℝ) : Prop :=
  m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧ Integrable R P ∧
    IsExchangeablePair P W W' ∧
    P[fun x ↦ W x - W' x | m] =ᵐ[P] fun x ↦ lam * (W x + R x)

/-- Definitional equation for `IsApproxLinearSteinPair`. -/
theorem isApproxLinearSteinPair_def {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ) (W W' R : Ω → ℝ) :
    IsApproxLinearSteinPair m P lam W W' R =
      (m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧ Integrable R P ∧
        IsExchangeablePair P W W' ∧
        P[fun x ↦ W x - W' x | m] =ᵐ[P] fun x ↦ lam * (W x + R x)) := by rfl

/-- Unfolding characterization of `IsApproxLinearSteinPair m P lam W W' R`. -/
@[simp, grind =] theorem isApproxLinearSteinPair_iff {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' R : Ω → ℝ} :
    IsApproxLinearSteinPair m P lam W W' R ↔
      m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧ Integrable R P ∧
        IsExchangeablePair P W W' ∧
        P[fun x ↦ W x - W' x | m] =ᵐ[P] fun x ↦ lam * (W x + R x) := by
  rw [isApproxLinearSteinPair_def]

/-- Every exact `lam`-linear Stein exchangeable pair is an approximate `lam`-linear Stein
exchangeable pair with remainder `R = 0`. -/
theorem IsLinearSteinPair.isApproxLinearSteinPair {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') :
    IsApproxLinearSteinPair m P lam W W' 0 := by
  rcases isLinearSteinPair_iff.mp h with ⟨hm, hlam, hWm, hW_int, hW'_int, hexch, hreg⟩
  refine ⟨hm, hlam, hWm, hW_int, hW'_int, integrable_zero Ω ℝ P, hexch, ?_⟩
  have hneg_fn : (fun x ↦ W x - W' x) = -(fun x ↦ W' x - W x) := funext fun x ↦ by simp
  have hneg_ce : P[fun x ↦ W x - W' x | m] =ᵐ[P] -P[fun x ↦ W' x - W x | m] := by
    rw [hneg_fn]; exact condExp_neg (fun x ↦ W' x - W x) m
  filter_upwards [hneg_ce, hreg] with x hx1 hx2
  simp only [Pi.neg_apply, Pi.zero_apply] at hx1 ⊢
  rw [hx1, hx2]; ring

/-- Positive `[Nontrivial]` witness for `IsApproxLinearSteinPair` with zero remainder: the
antithetic pair `(id, -id)` under `gaussianReal 0 1` at rate `2`. -/
theorem isApproxLinearSteinPair_gaussianReal_neg :
    IsApproxLinearSteinPair (inferInstance : MeasurableSpace ℝ) (gaussianReal 0 1) 2
      (id : ℝ → ℝ) (fun x : ℝ ↦ -x) 0 :=
  isLinearSteinPair_gaussianReal_neg.isApproxLinearSteinPair

/-- Positive `[Nontrivial]` witness for `IsApproxLinearSteinPair` with nonzero remainder: the
diagonal pair `(id, id)` under `gaussianReal 0 1` at rate `1` with `R = -id`. -/
theorem isApproxLinearSteinPair_gaussianReal_self_neg :
    IsApproxLinearSteinPair (inferInstance : MeasurableSpace ℝ) (gaussianReal 0 1) 1
      (id : ℝ → ℝ) (id : ℝ → ℝ) (fun x : ℝ ↦ -x) := by
  have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  refine ⟨le_rfl, zero_lt_one, measurable_id, hid_int, hid_int, hid_int.neg,
    isExchangeablePair_iff.mpr ⟨measurable_id, measurable_id, rfl⟩, ?_⟩
  have hfn : (fun x : ℝ ↦ (id : ℝ → ℝ) x - (id : ℝ → ℝ) x) = (0 : ℝ → ℝ) :=
    funext fun x ↦ sub_self x
  rw [hfn, condExp_zero]
  exact Eventually.of_forall fun x ↦ by simp

/-- Negative `[Nontrivial]` witness for `IsApproxLinearSteinPair`: the diagonal pair `(id, id)`
under `gaussianReal 0 1` fails `IsApproxLinearSteinPair` at rate `1` with zero remainder. -/
theorem not_isApproxLinearSteinPair_gaussianReal_self_zero :
    ¬ IsApproxLinearSteinPair (inferInstance : MeasurableSpace ℝ) (gaussianReal 0 1) 1
        (id : ℝ → ℝ) (id : ℝ → ℝ) 0 := by
  intro h
  apply not_isLinearSteinPair_gaussianReal_self
  rcases isApproxLinearSteinPair_iff.mp h with ⟨hm, hlam, hWm, hW_int, hW'_int, -, hexch, hreg⟩
  refine isLinearSteinPair_iff.mpr ⟨hm, hlam, hWm, hW_int, hW'_int, hexch, ?_⟩
  have hneg_fn : (fun x : ℝ ↦ (id : ℝ → ℝ) x - (id : ℝ → ℝ) x) =
      -(fun x : ℝ ↦ (id : ℝ → ℝ) x - (id : ℝ → ℝ) x) := funext fun x ↦ by simp
  have hneg_ce :
      (gaussianReal 0 1)[fun x : ℝ ↦ (id : ℝ → ℝ) x - (id : ℝ → ℝ) x | inferInstance]
        =ᵐ[gaussianReal 0 1]
      -(gaussianReal 0 1)[fun x : ℝ ↦ (id : ℝ → ℝ) x - (id : ℝ → ℝ) x | inferInstance] := by
    conv_lhs => rw [hneg_fn]
    exact condExp_neg _ _
  filter_upwards [hneg_ce, hreg] with x hx1 hx2
  simp only [Pi.neg_apply, Pi.zero_apply] at hx1 hx2 ⊢
  linarith

/-- Existential positive non-vacuity witness for `IsApproxLinearSteinPair` on a `[Nontrivial]`
probability space. -/
theorem exists_isApproxLinearSteinPair :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (m : MeasurableSpace Ω)
      (P : @Measure Ω m₀) (_ : IsProbabilityMeasure P) (lam : ℝ) (W W' R : Ω → ℝ),
      @IsApproxLinearSteinPair Ω m m₀ P lam W W' R :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, 2, id,
    fun x ↦ -x, 0, isApproxLinearSteinPair_gaussianReal_neg⟩

/-- Existential negative non-tautology witness for `IsApproxLinearSteinPair` on a `[Nontrivial]`
probability space. -/
theorem exists_not_isApproxLinearSteinPair :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (m : MeasurableSpace Ω)
      (P : @Measure Ω m₀) (_ : IsProbabilityMeasure P) (W W' R : Ω → ℝ),
      @IsExchangeablePair Ω ℝ m₀ inferInstance P W W' ∧
        ¬ @IsApproxLinearSteinPair Ω m m₀ P 1 W W' R :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, id, id, 0,
    isExchangeablePair_iff.mpr ⟨measurable_id, measurable_id, rfl⟩,
    not_isApproxLinearSteinPair_gaussianReal_self_zero⟩

/-- Second-coordinate `Lᵖ` membership `MemLp W' p P` from `MemLp W p P`. -/
theorem IsApproxLinearSteinPair.memLp_snd {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' R : Ω → ℝ}
    (h : IsApproxLinearSteinPair m P lam W W' R) {p : ℝ≥0∞} (hW : MemLp W p P) :
    MemLp W' p P :=
  ((isApproxLinearSteinPair_iff.mp h).2.2.2.2.2.2.1.memLp_iff p).mp hW

/-- Integrability of `(W - W') ^ 2` when `MemLp W 2 P` holds. -/
theorem IsApproxLinearSteinPair.integrable_sub_sq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' R : Ω → ℝ}
    (h : IsApproxLinearSteinPair m P lam W W' R) (hW2 : MemLp W 2 P) :
    Integrable (fun x ↦ (W x - W' x) ^ 2) P :=
  (hW2.sub (h.memLp_snd hW2)).integrable_sq

private lemma integrable_mul_of_bdd_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g h : Ω → ℝ} (hg : Measurable g) (hh : Integrable h P) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ g x * h x) P :=
  (hh.norm.const_mul B).mono' (hg.aestronglyMeasurable.mul hh.1)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))

private lemma integrable_mul_of_bdd_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g h : Ω → ℝ} (hg : Integrable g P) (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    Integrable (fun x ↦ g x * h x) P := by
  simpa only [mul_comm] using integrable_mul_of_bdd_left hh hg hB

private lemma integral_mul_eq_integral_mul_condExp' {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P]
    {g Z : Ω → ℝ} (hg_meas : Measurable[m] g) (hg_bdd : ∃ B, ∀ x, |g x| ≤ B)
    (hZ_int : Integrable Z P) :
    ∫ x, g x * Z x ∂P = ∫ x, g x * (P[Z | m]) x ∂P := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hgZ_int : Integrable (g * Z) P :=
    integrable_mul_of_bdd_left (hg_meas.mono hm le_rfl) hZ_int hB
  calc ∫ x, g x * Z x ∂P
      = ∫ x, P[g * Z | m] x ∂P := (integral_condExp hm).symm
    _ = ∫ x, g x * (P[Z | m]) x ∂P :=
        integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgZ_int hZ_int)

/-- **Approximate Exchangeable-Pair Stein Identity (Bounded Measurable Test Functions)**: if
`(W, W')` is an approximate `lam`-linear Stein exchangeable pair with remainder `R` under a finite
measure `P`, then for every bounded measurable function `f : ℝ → ℝ`,
`∫ x, W x * f (W x) ∂P = (1 / (2 * lam)) * ∫ x, (W x - W' x) * (f (W x) - f (W' x)) ∂P -
  ∫ x, f (W x) * R x ∂P`. -/
theorem IsApproxLinearSteinPair.integral_mul_eq_of_bounded {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {lam : ℝ}
    {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ A, ∀ u, |f u| ≤ A) :
    ∫ x, W x * f (W x) ∂P =
      (1 / (2 * lam)) * ∫ x, (W x - W' x) * (f (W x) - f (W' x)) ∂P -
        ∫ x, f (W x) * R x ∂P := by
  obtain ⟨A, hA⟩ := hf_bdd
  rcases isApproxLinearSteinPair_iff.mp h with
    ⟨hm, hlam, hWm, hW_int, hW'_int, hR_int, hexch, hreg⟩
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have hdiff_int : Integrable (fun x ↦ W x - W' x) P := hW_int.sub hW'_int
  let F : ℝ → ℝ → ℝ := fun u v ↦ (u - v) * (f u + f v)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_fst.sub measurable_snd).mul
      ((hf_meas.comp measurable_fst).add (hf_meas.comp measurable_snd))
  have hF_int : Integrable (fun x ↦ F (W x) (W' x)) P :=
    integrable_mul_of_bdd_right hdiff_int ((hf_meas.comp hW).add (hf_meas.comp hW'))
      (B := A + A) fun x ↦ (abs_add_le _ _).trans (add_le_add (hA (W x)) (hA (W' x)))
  have hzero : ∫ x, F (W x) (W' x) ∂P = 0 :=
    hexch.integral_eq_zero_of_antisymm hF_meas hF_int (fun u v ↦ by dsimp only [F]; ring)
  have hterm1 : Integrable (fun x ↦ (W x - W' x) * (f (W x) - f (W' x))) P :=
    integrable_mul_of_bdd_right hdiff_int ((hf_meas.comp hW).sub (hf_meas.comp hW'))
      (B := A + A) fun x ↦ (abs_sub _ _).trans (add_le_add (hA (W x)) (hA (W' x)))
  have hterm2 : Integrable (fun x ↦ f (W x) * (W x - W' x)) P :=
    integrable_mul_of_bdd_left (hf_meas.comp hW) hdiff_int fun x ↦ hA (W x)
  have hfW_int : Integrable (fun x ↦ W x * f (W x)) P :=
    integrable_mul_of_bdd_right hW_int (hf_meas.comp hW) fun x ↦ hA (W x)
  have hfR_int : Integrable (fun x ↦ f (W x) * R x) P :=
    integrable_mul_of_bdd_left (hf_meas.comp hW) hR_int fun x ↦ hA (W x)
  have hsplit : ∫ x, F (W x) (W' x) ∂P =
      2 * ∫ x, f (W x) * (W x - W' x) ∂P -
        ∫ x, (W x - W' x) * (f (W x) - f (W' x)) ∂P := by
    rw [show (fun x ↦ F (W x) (W' x)) =
        fun x ↦ 2 * (f (W x) * (W x - W' x)) - (W x - W' x) * (f (W x) - f (W' x)) from
        funext fun x ↦ by dsimp only [F]; ring,
      integral_sub (hterm2.const_mul 2) hterm1, integral_const_mul]
  have hpull : ∫ x, f (W x) * (W x - W' x) ∂P =
      lam * (∫ x, W x * f (W x) ∂P + ∫ x, f (W x) * R x ∂P) := by
    rw [integral_mul_eq_integral_mul_condExp' hm (g := fun x ↦ f (W x))
      (Z := fun x ↦ W x - W' x) (hf_meas.comp hWm) ⟨A, fun x ↦ hA (W x)⟩ hdiff_int]
    calc ∫ x, f (W x) * (P[fun y ↦ W y - W' y | m]) x ∂P
        = ∫ x, f (W x) * (lam * (W x + R x)) ∂P :=
          integral_congr_ae (hreg.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      _ = ∫ x, (lam * (W x * f (W x)) + lam * (f (W x) * R x)) ∂P :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ = lam * (∫ x, W x * f (W x) ∂P + ∫ x, f (W x) * R x ∂P) := by
          rw [integral_add (hfW_int.const_mul lam) (hfR_int.const_mul lam),
            integral_const_mul, integral_const_mul, mul_add]
  rw [hsplit, hpull] at hzero
  have h2lam : 2 * lam ≠ 0 := by positivity
  field_simp [h2lam]; linarith

end ApproxLinearSteinDefs

/-! ### 2. Approximate-Linear $1$-Wasserstein Normal Approximation Bounds -/

section ApproxLinearWasserstein

private lemma abs_sub_sub_mul_deriv_le_sq {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hC : ∀ u v, |deriv f u - deriv f v| ≤ 2 * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ_hd : ∀ u, HasDerivAt ψ (2 * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2) (2 * (u - x)) u :=
        (((hasDerivAt_id' u).sub_const x).pow 2).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f s - f x - (s - x) * deriv f x)
          (deriv f u - deriv f x) u :=
        (((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv (by ring)
      exact hd1.sub (hd2.const_mul ε)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases le_total x y with hxy | hyx
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_pos (sub_pos.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ 2 * (s - x) := by
            rw [abs_mul, hε_abs, one_mul]; exact hstep
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm self_mem_Ici hxy hxy
      dsimp only [ψ] at h0; linarith
    · have hm := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_neg (sub_neg.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ -(2 * (s - x)) := by
            rw [abs_mul, hε_abs, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm hyx self_mem_Iic hyx
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (Or.inr rfl)], by linarith [hbound 1 (Or.inl rfl)]⟩

/-- **Approximate-Linear Stein Test-Function Bound (Eichelsbacher–Löwe / Chen–Goldstein–Shao)**:
for an approximate `lam`-linear Stein exchangeable pair `(W, W')` with remainder `R` and
`MemLp W 3 P`, every `1`-Lipschitz test function `g : ℝ → ℝ` satisfies
`|∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1| ≤
  √(2 / π) * ∫ x, |1 - (1 / (2 * lam)) * (P[(W - W')^2 | m]) x| ∂P +
  (1 / (2 * lam)) * ∫ x, |W x - W' x|^3 ∂P + 2 * ∫ x, |R x| ∂P`. -/
theorem IsApproxLinearSteinPair.abs_integral_sub_gaussianReal_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R)
    (hW3 : MemLp W 3 P) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    |∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1| ≤
      Real.sqrt (2 / Real.pi) *
          (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        (1 / (2 * lam)) * (∫ x, |W x - W' x| ^ 3 ∂P) +
        2 * ∫ x, |R x| ∂P := by
  have hW2 : MemLp W 2 P := hW3.mono_exponent (by norm_num)
  have hdiff3_mem : MemLp (W - W') 3 P := hW3.sub (h.memLp_snd hW3)
  have hdiff3_int : Integrable (fun x ↦ |W x - W' x| ^ 3) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, Pi.sub_apply] using
      hdiff3_mem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hsq_int : Integrable (fun x ↦ (W x - W' x) ^ 2) P := h.integrable_sub_sq hW2
  obtain ⟨hm, hlam, hWm, hW_int, -, hR_int, hexch, _⟩ := isApproxLinearSteinPair_iff.mp h
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  set f : ℝ → ℝ := normalSteinSol g
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hg
  have hf_meas : Measurable f := hf_c1.continuous.measurable
  have hdf_meas : Measurable (deriv f) := (hf_c1.continuous_deriv le_rfl).measurable
  have hf_bdd : ∀ u, |f u| ≤ 1 := fun u ↦ by
    simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hg u
  have hdf_bdd : ∀ u, |deriv f u| ≤ sqrt (2 / π) := fun u ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hg u
  have hdf_lip : ∀ u v, |deriv f u - deriv f v| ≤ 2 * |u - v| := fun u v ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hg u v
  have hgW_int : Integrable (fun x ↦ g (W x)) P := by
    refine ((integrable_const |g 0|).add (hW_int.norm.const_mul 1)).mono'
      (hg.continuous.measurable.comp hW).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hlip := hg.dist_le_mul (W x) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
      Real.norm_eq_abs] at hlip ⊢
    linarith [abs_sub_abs_le_abs_sub (g (W x)) (g 0)]
  have hdfW_int : Integrable (fun x ↦ deriv f (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW).aestronglyMeasurable (sqrt (2 / π))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hWf_int : Integrable (fun x ↦ W x * f (W x)) P :=
    integrable_mul_of_bdd_right hW_int (hf_meas.comp hW) fun x ↦ hf_bdd (W x)
  have hode_exp : ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P := by
    calc ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1
        = ∫ x, (g (W x) - ∫ z, g z ∂gaussianReal 0 1) ∂P := by
          rw [integral_sub hgW_int (integrable_const _), integral_const]; simp [probReal_univ]
      _ = ∫ x, normalSteinOp f (W x) ∂P :=
          integral_congr_ae (Eventually.of_forall fun x ↦
            (normalSteinOp_normalSteinSol_of_lipschitzWith hg (W x)).symm)
      _ = ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P := by
          simp only [normalSteinOp_apply]; exact integral_sub hdfW_int hWf_int
  have hpull_sq := integral_mul_eq_integral_mul_condExp' hm (hdf_meas.comp hWm)
    ⟨sqrt (2 / π), fun x ↦ hdf_bdd (W x)⟩ hsq_int
  let V : Ω → ℝ := fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x
  have hV_int : Integrable V P := integrable_condExp.const_mul (1 / (2 * lam))
  have hdfV_int : Integrable (fun x ↦ deriv f (W x) * (1 - V x)) P :=
    integrable_mul_of_bdd_left (hdf_meas.comp hW) ((integrable_const 1).sub hV_int)
      fun x ↦ hdf_bdd (W x)
  have hrem_pt (x : Ω) :
      |(W x - W' x) * (f (W x) - f (W' x)) - (W x - W' x) ^ 2 * deriv f (W x)| ≤
        |W x - W' x| ^ 3 := by
    have htaylor := abs_sub_sub_mul_deriv_le_sq hf_c1 hdf_lip (W x) (W' x)
    calc |(W x - W' x) * (f (W x) - f (W' x)) - (W x - W' x) ^ 2 * deriv f (W x)|
        = |-(W x - W' x) * (f (W' x) - f (W x) - (W' x - W x) * deriv f (W x))| := by
          congr 1; ring
      _ = |W x - W' x| * |f (W' x) - f (W x) - (W' x - W x) * deriv f (W x)| := by
          rw [abs_mul, abs_neg]
      _ ≤ |W x - W' x| * (W' x - W x) ^ 2 := mul_le_mul_of_nonneg_left htaylor (abs_nonneg _)
      _ = |W x - W' x| ^ 3 := by rw [← sq_abs, abs_sub_comm (W' x) (W x)]; ring
  have hrem_int :
      Integrable (fun x ↦ (W x - W' x) * (f (W x) - f (W' x)) -
        (W x - W' x) ^ 2 * deriv f (W x)) P :=
    hdiff3_int.mono'
      ((((hW.sub hW').mul ((hf_meas.comp hW).sub (hf_meas.comp hW'))).sub
        (((hW.sub hW').pow_const 2).mul (hdf_meas.comp hW)))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hrem_pt x)
  have hsq_df_int : Integrable (fun x ↦ (W x - W' x) ^ 2 * deriv f (W x)) P :=
    integrable_mul_of_bdd_right hsq_int (hdf_meas.comp hW) fun x ↦ hdf_bdd (W x)
  have hdecomp : ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P =
      ((∫ x, deriv f (W x) * (1 - V x) ∂P) -
        (1 / (2 * lam)) * ∫ x, ((W x - W' x) * (f (W x) - f (W' x)) -
          (W x - W' x) ^ 2 * deriv f (W x)) ∂P) +
        ∫ x, f (W x) * R x ∂P := by
    have hv_prod_int : Integrable (fun x ↦ deriv f (W x) * V x) P :=
      (hdfW_int.sub hdfV_int).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have h1 : ∫ x, deriv f (W x) * (1 - V x) ∂P =
        ∫ x, deriv f (W x) ∂P - (1 / (2 * lam)) * ∫ x, (W x - W' x) ^ 2 * deriv f (W x) ∂P := by
      rw [show (fun x ↦ deriv f (W x) * (1 - V x)) = fun x ↦ deriv f (W x) - deriv f (W x) * V x
          from funext fun x ↦ by ring, integral_sub hdfW_int hv_prod_int]
      congr 1; dsimp only [V]
      calc ∫ x, deriv f (W x) * ((1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x) ∂P
          = (1 / (2 * lam)) * ∫ x, deriv f (W x) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x ∂P := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
        _ = (1 / (2 * lam)) * ∫ x, deriv f (W x) * (W x - W' x) ^ 2 ∂P := by
            dsimp only [Function.comp_apply] at hpull_sq; rw [← hpull_sq]
        _ = (1 / (2 * lam)) * ∫ x, (W x - W' x) ^ 2 * deriv f (W x) ∂P := by
            congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have h2 : ∫ x, (W x - W' x) * (f (W x) - f (W' x)) ∂P =
        ∫ x, ((W x - W' x) * (f (W x) - f (W' x)) -
          (W x - W' x) ^ 2 * deriv f (W x)) ∂P +
        ∫ x, (W x - W' x) ^ 2 * deriv f (W x) ∂P := by
      rw [← integral_add hrem_int hsq_df_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
    rw [h.integral_mul_eq_of_bounded hf_meas ⟨1, hf_bdd⟩, h1, h2]; ring
  rw [hode_exp, hdecomp]
  have hb1 : |∫ x, deriv f (W x) * (1 - V x) ∂P| ≤ sqrt (2 / π) * ∫ x, |1 - V x| ∂P := by
    calc |∫ x, deriv f (W x) * (1 - V x) ∂P|
        ≤ ∫ x, |deriv f (W x) * (1 - V x)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ x, sqrt (2 / π) * |1 - V x| ∂P :=
          integral_mono hdfV_int.abs (((integrable_const 1).sub hV_int).abs.const_mul _) fun x ↦ by
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hdf_bdd (W x)) (abs_nonneg _)
      _ = sqrt (2 / π) * ∫ x, |1 - V x| ∂P := integral_const_mul _ _
  have hb2 : |(1 / (2 * lam)) * ∫ x, ((W x - W' x) * (f (W x) - f (W' x)) -
        (W x - W' x) ^ 2 * deriv f (W x)) ∂P| ≤ (1 / (2 * lam)) * ∫ x, |W x - W' x| ^ 3 ∂P := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * lam))]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_le_integral_abs.trans (integral_mono hrem_int.abs hdiff3_int hrem_pt))
      (by positivity)
  have hfR_int : Integrable (fun x ↦ f (W x) * R x) P :=
    integrable_mul_of_bdd_left (hf_meas.comp hW) hR_int fun x ↦ hf_bdd (W x)
  have hb3 : |∫ x, f (W x) * R x ∂P| ≤ 2 * ∫ x, |R x| ∂P := by
    have h1 := abs_integral_le_integral_abs.trans (integral_mono hfR_int.abs hR_int.abs fun x ↦ by
      dsimp only; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd (W x)))
    linarith [integral_nonneg (μ := P) fun x ↦ abs_nonneg (R x)]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hb1 hb2)) hb3)

/-- **Approximate-Linear Stein $1$-Wasserstein Normal Approximation Theorem**: if `(W, W')` is an
approximate `lam`-linear Stein exchangeable pair with remainder `R` on a probability space
`(Ω, m₀, P)` and `MemLp W 3 P`, then `TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1)`
is bounded by `ENNReal.ofReal` of the conditional quadratic-variation defect, cubic increment
moment, and `2 * ∫ |R|`. -/
theorem IsApproxLinearSteinPair.wassersteinEDist_map_gaussianReal_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R)
    (hW3 : MemLp W 3 P) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
          (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        (1 / (2 * lam)) * (∫ x, |W x - W' x| ^ 3 ∂P) +
        2 * ∫ x, |R x| ∂P) := by
  obtain ⟨-, -, -, hW_int, -, -, hexch, -⟩ := isApproxLinearSteinPair_iff.mp h
  obtain ⟨hW, -, -⟩ := isExchangeablePair_iff.mp hexch
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hγ_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun g hg ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hg.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (h.abs_integral_sub_gaussianReal_le hW3 hg)

end ApproxLinearWasserstein

end ProbabilityTheory

end
