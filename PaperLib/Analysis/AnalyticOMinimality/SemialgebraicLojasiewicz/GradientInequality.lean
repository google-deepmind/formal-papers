module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
public import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multivariate Semialgebraic Łojasiewicz Gradient Inequality

Proves the multivariate Łojasiewicz gradient inequality for differentiable functions definable in
any polynomially bounded geometric o-minimal structure on `ℝ` (in particular, all differentiable
semialgebraic functions `Real.semialgebraicOMinimalStructure` and polynomials) via canonical
definable curve selection
(`PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.Basic`) and Miller's power-law
valuation theorem
(`Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded`).

## Main declarations

- `EuclideanSpace.HasLocalLojasiewiczGradientAt`,
  `EuclideanSpace.hasLocalLojasiewiczGradientAt_def`,
  `EuclideanSpace.hasLocalLojasiewiczGradientAt_iff`: multivariate local Łojasiewicz gradient
  inequality `|f x - f x₀| ^ θ ≤ c * ‖gradient f x‖` on a neighborhood of `x₀`.
- `EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isDefinableFun`: Łojasiewicz gradient
  inequality for `D`-definable differentiable functions in any polynomially bounded o-minimal
  structure `D` on `ℝ`, with exponent `θ ∈ [1 / 2, 1) ∩ D.definableExponents`.
- `EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isSemialgebraic`,
  `EuclideanSpace.hasLocalLojasiewiczGradientAt_mvPolynomial`: multivariate semialgebraic and
  polynomial specializations with rational exponent `θ ∈ [1 / 2, 1) ∩ ℚ`.

## References

* Dohyun Kim, Hansol Park, Woojoo Shim, *Higher-order interaction model from geometric
  measurements*, arXiv:2211.13001 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology Real
open scoped Gradient RealInnerProductSpace

/-! ### Multivariate Local Łojasiewicz Gradient Inequality Predicate -/

namespace EuclideanSpace

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfies the *local Łojasiewicz gradient
inequality* at `x₀` with exponent `θ ∈ Set.Ico 0 1` if there exist `c > 0` and `δ > 0` such that
`|f x - f x₀| ^ θ ≤ c * ‖∇ f x‖` for all `x ∈ Metric.ball x₀ δ`. -/
def HasLocalLojasiewiczGradientAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : Prop :=
  θ ∈ Ico (0 : ℝ) 1 ∧ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ Metric.ball x₀ δ, |f x - f x₀| ^ θ ≤ c * ‖∇ f x‖

/-- Definitional unfolding of `EuclideanSpace.HasLocalLojasiewiczGradientAt`. -/
theorem hasLocalLojasiewiczGradientAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasLocalLojasiewiczGradientAt f x₀ θ =
      (θ ∈ Ico (0 : ℝ) 1 ∧ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.ball x₀ δ, |f x - f x₀| ^ θ ≤ c * ‖∇ f x‖) :=
  rfl

/-- Characterization of `EuclideanSpace.HasLocalLojasiewiczGradientAt`. -/
@[simp, grind =]
theorem hasLocalLojasiewiczGradientAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {θ : ℝ} :
    HasLocalLojasiewiczGradientAt f x₀ θ ↔
      θ ∈ Ico (0 : ℝ) 1 ∧ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.ball x₀ δ, |f x - f x₀| ^ θ ≤ c * ‖∇ f x‖ :=
  Iff.rfl

/-- Raising the exponent `θ₁ ≤ θ₂` in `HasLocalLojasiewiczGradientAt` when `f` is continuous at
`x₀`. -/
theorem HasLocalLojasiewiczGradientAt.mono_exp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {θ₁ θ₂ : ℝ}
    (h : HasLocalLojasiewiczGradientAt f x₀ θ₁) (hf : ContinuousAt f x₀)
    (hle : θ₁ ≤ θ₂) (hlt : θ₂ < 1) :
    HasLocalLojasiewiczGradientAt f x₀ θ₂ := by
  obtain ⟨hθ₁, c, hc, δ₁, hδ₁, hbd⟩ := h
  obtain ⟨δ₂, hδ₂, hsmall⟩ := Metric.continuousAt_iff.mp hf 1 one_pos
  refine ⟨⟨hθ₁.1.trans hle, hlt⟩, c, hc, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball x₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hx₂ : x ∈ Metric.ball x₀ δ₂ := Metric.ball_subset_ball (min_le_right _ _) hx
  have habs_le1 : |f x - f x₀| ≤ 1 := by
    simpa only [Real.dist_eq] using (hsmall hx₂).le
  by_cases h0 : |f x - f x₀| = 0
  · by_cases hθ₂0 : θ₂ = 0
    · have hθ₁0 : θ₁ = 0 := by linarith [hθ₁.1]
      have h1 := hbd x hx₁
      rwa [hθ₂0, ← hθ₁0]
    · rw [h0, Real.zero_rpow hθ₂0]
      exact mul_nonneg hc.le (norm_nonneg _)
  · have hpos : 0 < |f x - f x₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have hpow : |f x - f x₀| ^ θ₂ ≤ |f x - f x₀| ^ θ₁ :=
      Real.rpow_le_rpow_of_exponent_ge hpos habs_le1 hle
    exact hpow.trans (hbd x hx₁)

end EuclideanSpace

/-! ### Definable Gradient Helpers and One-Sided Łojasiewicz Inequality -/

namespace Real.OMinimalStructure

section GradientHelpers

private lemma isOpen_preimage_toLp {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) :
    IsOpen ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U) :=
  hUo.preimage (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous

private lemma definable_ball_pi_euclid (D : OMinimalStructure) {n : ℕ}
    (x₀ : Fin n → ℝ) {r : ℝ} :
    D.IsDefinable {x : Fin n → ℝ | ∑ i : Fin n, (x i - x₀ i) ^ 2 < r ^ 2} := by
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x₀ i)) ^ 2
  refine (IsDefinable.poly_le D (MvPolynomial.C (r ^ 2)) P).compl.of_eq (Set.ext fun x ↦ ?_)
  simp [P]

private lemma mem_ball_euclid_iff_sum_sq_lt {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    WithLp.toLp 2 x ∈ Metric.ball x₀ r ↔ ∑ i : Fin n, (x i - x₀ i) ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq]
  have hsum : (∑ i : Fin n, dist (x i) (x₀ i) ^ 2) = ∑ i : Fin n, (x i - x₀ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]
  change Real.sqrt (∑ i : Fin n, dist (x i) (x₀ i) ^ 2) < r ↔ _
  rw [hsum, Real.sqrt_lt' hr]

private lemma norm_gradient_eq_sqrt_sum_partialDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    ‖∇ f x‖ =
      Real.sqrt (∑ i : Fin n,
        partialDeriv i (fun y ↦ f (WithLp.toLp 2 y)) (WithLp.ofLp x) ^ 2) := by
  have hpd : ∀ i : Fin n,
      partialDeriv i (fun y ↦ f (WithLp.toLp 2 y)) (WithLp.ofLp x) =
        ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫ := by
    intro i
    have hline : HasDerivAt (fun t : ℝ ↦ Function.update (WithLp.ofLp x) i t)
        (Pi.single i (1 : ℝ)) (WithLp.ofLp x i) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji; simpa [Pi.single_apply] using hasDerivAt_id' (WithLp.ofLp x j)
      · simpa [Function.update_of_ne hji, Pi.single_apply, hji] using
          hasDerivAt_const (WithLp.ofLp x i) (WithLp.ofLp x j)
    have hfd_upd : DifferentiableAt ℝ f
        (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (WithLp.ofLp x i))) := by
      simpa [Function.update_eq_self] using hf
    have hupd : HasDerivAt
        (fun t : ℝ ↦ (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t) :
          EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 (Pi.single i (1 : ℝ))) (WithLp.ofLp x i) := by
      have h0 :=
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt).comp_hasDerivAt
          (WithLp.ofLp x i) hline
      simpa [Function.comp_def, Function.update_eq_self] using h0
    have h2 : HasDerivAt
        (fun t : ℝ ↦ f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)))
        (fderiv ℝ f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (WithLp.ofLp x i)))
          (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) (WithLp.ofLp x i) :=
      hfd_upd.hasFDerivAt.comp_hasDerivAt (WithLp.ofLp x i) hupd
    have hgrad_fderiv :
        fderiv ℝ f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (WithLp.ofLp x i))) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f x) := by
      rw [Function.update_eq_self, WithLp.toLp_ofLp]
      exact hf.hasGradientAt.hasFDerivAt.fderiv
    have hsingle : (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin n)) =
        EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [PiLp.single_apply, Pi.single_apply]
    have hderiv_eq := h2.deriv
    rw [hgrad_fderiv, InnerProductSpace.toDual_apply_apply, hsingle] at hderiv_eq
    simpa [partialDeriv] using hderiv_eq
  have hsq : ‖∇ f x‖ ^ 2 =
      ∑ i : Fin n, partialDeriv i (fun y ↦ f (WithLp.toLp 2 y)) (WithLp.ofLp x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpd i, EuclideanSpace.inner_single_right]
    simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma isDefinableFun_norm_gradient_on_ball {D : OMinimalStructure} {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf : D.IsDefinableFun ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U)
      (fun y ↦ f (WithLp.toLp 2 y)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U) :
    D.IsDefinableFun {y : Fin n → ℝ | WithLp.toLp 2 y ∈ Metric.ball x₀ r}
      (fun y ↦ ‖∇ f (WithLp.toLp 2 y)‖) := by
  let U' : Set (Fin n → ℝ) := (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U
  let B : Set (Fin n → ℝ) := {y | WithLp.toLp 2 y ∈ Metric.ball x₀ r}
  have hU'_open : IsOpen U' := isOpen_preimage_toLp hUo
  have hBU' : B ⊆ U' := fun y hy ↦ hball hy
  have hB_def : D.IsDefinable B := by
    refine (definable_ball_pi_euclid D (WithLp.ofLp x₀) (r := r)).of_eq (Set.ext fun y ↦ ?_)
    exact (mem_ball_euclid_iff_sum_sq_lt x₀ hr y).symm
  have hpd_diff : ∀ y ∈ B, ∀ i : Fin n,
      DifferentiableAt ℝ (fun t : ℝ ↦ f (WithLp.toLp 2 (Function.update y i t))) (y i) := by
    intro y hy i
    have hfd_y : DifferentiableAt ℝ f (WithLp.toLp 2 (Function.update y i (y i))) := by
      simpa [Function.update_eq_self] using hfd _ (hBU' hy)
    have hline : HasDerivAt (fun t : ℝ ↦ Function.update y i t) (Pi.single i (1 : ℝ)) (y i) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji; simpa [Pi.single_apply] using hasDerivAt_id' (y j)
      · simpa [Function.update_of_ne hji, Pi.single_apply, hji] using
          hasDerivAt_const (y i) (y j)
    have htoLp : HasDerivAt
        (fun t : ℝ ↦ (WithLp.toLp 2 (Function.update y i t) : EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 (Pi.single i (1 : ℝ))) (y i) := by
      have hupd :=
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt).comp_hasDerivAt
          (y i) hline
      simpa [Function.comp_def, Function.update_eq_self] using hupd
    exact (hfd_y.hasFDerivAt.comp_hasDerivAt (y i) htoLp).differentiableAt
  have hpd_def : ∀ i : Fin n,
      D.IsDefinableFun B (partialDeriv i (fun y ↦ f (WithLp.toLp 2 y))) := fun i ↦ by
    refine (hf.partialDeriv hU'_open i).mono hB_def fun y hy ↦ ⟨hBU' hy, hpd_diff y hy i⟩
  have hsum_def : ∀ s : Finset (Fin n),
      D.IsDefinableFun B (fun y ↦ ∑ i ∈ s, partialDeriv i (fun z ↦ f (WithLp.toLp 2 z)) y ^ 2) :=
    fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using IsDefinableFun.const hB_def 0
      | insert a s ha ih =>
        exact (((hpd_def a).mul (hpd_def a)).add ih).congr fun y _ ↦ by
          simp [Finset.sum_insert ha, sq]
  have hsqrt_def : D.IsDefinableFun B
      (fun y ↦ Real.sqrt (∑ i : Fin n, partialDeriv i (fun z ↦ f (WithLp.toLp 2 z)) y ^ 2)) :=
    (hsum_def Finset.univ).sqrt fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hsqrt_def.congr fun y hy ↦ (norm_gradient_eq_sqrt_sum_partialDeriv (hfd _ (hBU' hy))).symm

private lemma isDefinableFun_level_inf_grad {D : OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (n + 1) → ℝ)} {B : Set (Fin n → ℝ)} {gNorm : (Fin n → ℝ) → ℝ}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B)
    (hAB : ∀ w ∈ A, Fin.tail w ∈ B)
    (hgNorm : D.IsDefinableFun B gNorm)
    (hgNorm_nn : ∀ y ∈ B, 0 ≤ gNorm y)
    (hsub : ∀ t ∈ Set.Ioo 0 δ₀, ∃ y : Fin n → ℝ, Fin.cons t y ∈ A) :
    D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A ∧ r = gNorm y}) := by
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (n + 1) → Fin (2 + n) :=
    Fin.cons (Fin.castAdd n 0) (fun j ↦ Fin.natAdd 2 j)
  have hlb : D.IsDefinable {u : Fin 2 → ℝ | ∀ y : Fin n → ℝ,
      Fin.cons (u 0) y ∈ A → u 1 ≤ gNorm y} := by
    let W₂ : Set (Fin (2 + n) → ℝ) := {w | splitRight w ∈ B}
    have hW₂ : D.IsDefinable W₂ := hB.preimage_splitRight
    have hg_W₂ : D.IsDefinableFun W₂ (fun w ↦ gNorm (splitRight w)) :=
      hgNorm.comp_map ⟨hW₂, fun j ↦ IsDefinableFun.proj hW₂ (Fin.natAdd 2 j)⟩ (fun _ hw ↦ hw)
    have hle_set : D.IsDefinable {w : Fin (2 + n) → ℝ |
        w ∈ W₂ ∧ w (Fin.castAdd n 1) ≤ gNorm (splitRight w)} :=
      IsDefinable.le_fun (IsDefinableFun.proj hW₂ (Fin.castAdd n 1)) hg_W₂
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, splitRight_append, W₂]
    refine forall_congr' fun y ↦ ?_
    have hσeq : Fin.append u y ∘ σA₁ = Fin.cons (u 0) y := by
      ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · change Fin.append u y (Fin.castAdd n 0) = u 0; rw [Fin.append_left]
      · simp [σA₁, Fin.append_right]
    rw [hσeq]
    constructor
    · intro h hyA
      rcases h with hnot | ⟨_, hle⟩
      · exact False.elim (hnot hyA)
      · exact hle
    · intro h
      by_cases hyA : Fin.cons (u 0) y ∈ A
      · right
        have htail : y ∈ B := by
          have := hAB _ hyA
          simpa only [Fin.tail_cons] using this
        exact ⟨htail, h hyA⟩
      · left; exact hyA
  let σA₂ : Fin (n + 1) → Fin (3 + n) :=
    Fin.cons (Fin.castAdd n 0) (fun j ↦ Fin.natAdd 3 j)
  have hub : D.IsDefinable {u : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ y : Fin n → ℝ,
      Fin.cons (u 0) y ∈ A ∧ gNorm y < u 1 + ε} := by
    let W₃ : Set (Fin (3 + n) → ℝ) := {w | splitRight w ∈ B}
    have hW₃ : D.IsDefinable W₃ := hB.preimage_splitRight
    have hg_W₃ : D.IsDefinableFun W₃ (fun w ↦ gNorm (splitRight w)) :=
      hgNorm.comp_map ⟨hW₃, fun j ↦ IsDefinableFun.proj hW₃ (Fin.natAdd 3 j)⟩ (fun _ hw ↦ hw)
    have hsum_W₃ : D.IsDefinableFun W₃ (fun w ↦
        w (Fin.castAdd n 1) + w (Fin.castAdd n (Fin.last 2))) :=
      (IsDefinableFun.proj hW₃ (Fin.castAdd n 1)).add
        (IsDefinableFun.proj hW₃ (Fin.castAdd n (Fin.last 2)))
    have hlt_set : D.IsDefinable {w : Fin (3 + n) → ℝ |
        w ∈ W₃ ∧ gNorm (splitRight w) <
          w (Fin.castAdd n 1) + w (Fin.castAdd n (Fin.last 2))} :=
      IsDefinable.lt_fun hg_W₃ hsum_W₃
    have hex_y := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hex_y).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last, W₃]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ y : Fin n → ℝ, Fin.append (Fin.snoc u ε) y ∘ σA₂ ∈ A ∧
        splitRight (Fin.append (Fin.snoc u ε) y) ∈ B ∧
        gNorm (splitRight (Fin.append (Fin.snoc u ε) y)) <
          Fin.append (Fin.snoc u ε) y (Fin.castAdd n 1) +
          Fin.append (Fin.snoc u ε) y (Fin.castAdd n (Fin.last 2))) ↔
      (∃ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A ∧ gNorm y < u 1 + ε) := by
      refine exists_congr fun y ↦ ?_
      have hσeq : Fin.append (Fin.snoc u ε) y ∘ σA₂ = Fin.cons (u 0) y := by
        ext k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · change Fin.append (Fin.snoc u ε) y (Fin.castAdd n 0) = u 0
          rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 0
        · simp [σA₂, Fin.append_right]
      have h1 : Fin.append (Fin.snoc u ε) y (Fin.castAdd n 1) = u 1 := by
        rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 1
      have h2 : Fin.append (Fin.snoc u ε) y (Fin.castAdd n (Fin.last 2)) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσeq, h1, h2, splitRight_append]
      exact ⟨fun ⟨hyA, _, hlt⟩ ↦ ⟨hyA, hlt⟩, fun ⟨hyA, hlt⟩ ↦
        ⟨hyA, by simpa only [Fin.tail_cons] using hAB _ hyA, hlt⟩⟩
    rw [hiff]; tauto
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  change (Fin.init u ∈ U₀ ∧
      (∀ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A → u 1 ≤ gNorm y) ∧
      (∀ ε > (0 : ℝ), ∃ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A ∧ gNorm y < u 1 + ε)) ↔
    (Fin.init u ∈ U₀ ∧ u 1 = sInf {r : ℝ | ∃ y : Fin n → ℝ,
      Fin.cons (u 0) y ∈ A ∧ r = gNorm y})
  refine and_congr_right fun hu0 ↦ ?_
  have hne : ({r : ℝ | ∃ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A ∧ r = gNorm y}).Nonempty := by
    obtain ⟨y, hy⟩ := hsub (u 0) hu0; exact ⟨gNorm y, y, hy, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A ∧ r = gNorm y} :=
    ⟨0, by
      rintro _ ⟨y, hyA, rfl⟩
      exact hgNorm_nn y (by simpa only [Fin.tail_cons] using hAB _ hyA)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨y, hy, hlt⟩ := h2 ε hε
    exact (csInf_le hbdd ⟨y, hy, rfl⟩).trans hlt.le
  · intro heq; rw [heq]
    refine ⟨fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨y, hy, hlt⟩

private lemma isEventuallyDefinableFun_inv {D : OMinimalStructure} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    D.IsEventuallyDefinableFun (fun u ↦ f u⁻¹) := by
  let U : Set (Fin 1 → ℝ) := {u | δ₀⁻¹ < u 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D δ₀⁻¹ 0
  have hinv : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by
      fin_cases i
      exact (IsDefinableFun.proj hU 0).inv fun _ hu ↦ ((inv_pos.2 hδ₀).trans hu).ne'⟩
  refine ⟨δ₀⁻¹, (hf.comp_map hinv fun _ hu ↦ ?_).congr fun _ _ ↦ rfl⟩
  have hpos : (0 : ℝ) < _ := (inv_pos.2 hδ₀).trans hu
  exact ⟨inv_pos.2 hpos, (inv_lt_comm₀ hpos hδ₀).2 hu⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun
    {D : OMinimalStructure} {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hinv_map : D.IsDefinableMap U (fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map hinv_map fun _ ht ↦ haM.trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hsub | hdisj⟩ :=
    hZ.isFiniteUnionOfPointsAndIntervals_fin_one.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  · left
    refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ.1).trans hu
    have hmem := hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ.1).2 hu⟩
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using hmem.2
  · right
    refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have huδ : δ⁻¹ < u := (le_max_right _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    exact Set.disjoint_left.1 hdisj ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ.1).2 huδ⟩ (by
      simp only [mem_ofPred_eq, U, Matrix.cons_val_zero, inv_inv]
      exact ⟨⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, h0⟩)

private lemma exists_mul_deriv_tendsto_zero_and_const_or_power
    {D : OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {z_i : ℝ} {γ_i : ℝ → ℝ}
    (hγ_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ_i (u 0)))
    (hγ_lim : Tendsto γ_i (𝓝[>] 0) (𝓝 z_i)) :
    ∃ δi ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ γ_i t) ∧
      ((∀ t ∈ Set.Ioo 0 δi, γ_i t = z_i) ∨
        ∃ βi ∈ D.definableExponents, 0 < βi ∧ ∃ ci : ℝ, ci ≠ 0 ∧
          Tendsto (fun t ↦ (γ_i t - z_i) * t ^ (-βi)) (𝓝[>] 0) (𝓝 ci) ∧
          Tendsto (fun t ↦ deriv γ_i t * t ^ (1 - βi)) (𝓝[>] 0) (𝓝 (βi * ci))) := by
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hg_def : D.IsEventuallyDefinableFun (fun u ↦ γ_i u⁻¹ - z_i) := by
    have h1 := isEventuallyDefinableFun_inv (f := fun t ↦ γ_i t - z_i) hδ₀
      (hγ_def.sub (IsDefinableFun.const hU₀ z_i))
    simpa only [isEventuallyDefinableFun_iff] using h1
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hg_def with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ δ₀⁻¹ + 1
    have ha_pos : 0 < a := by positivity
    let δi : ℝ := a⁻¹
    have hδi_pos : 0 < δi := inv_pos.2 ha_pos
    have hδi_lt : δi < δ₀ := (inv_lt_comm₀ ha_pos hδ₀).2
      ((le_max_right a₀ δ₀⁻¹).trans_lt (lt_add_one _))
    have heq : ∀ t ∈ Set.Ioo 0 δi, γ_i t = z_i := fun t ht ↦ by
      have hta : a₀ < t⁻¹ := (le_max_left a₀ δ₀⁻¹).trans_lt
        ((lt_add_one _).trans ((lt_inv_comm₀ ha_pos ht.1).2 ht.2))
      have h0 := ha₀ t⁻¹ hta.le
      rw [inv_inv] at h0
      linarith
    refine ⟨δi, ⟨hδi_pos, hδi_lt⟩, fun t ht ↦ ?_, Or.inl heq⟩
    have hda : HasDerivAt γ_i 0 t := (hasDerivAt_const t z_i).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun r hr ↦ heq r hr)
    exact hda.differentiableAt
  · obtain ⟨a, ha_pos, f', _, hf'_deriv, e, ⟨c, ⟨he_mem, hc_ne, hpow, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hPoly hg_def hne
    have hinv_zero : Tendsto (fun u : ℝ ↦ γ_i u⁻¹ - z_i) atTop (𝓝 0) := by
      have h1 := (hγ_lim.comp tendsto_inv_atTop_nhdsGT_zero).sub_const z_i
      simpa only [Function.comp_def, sub_self] using h1
    have he_neg : e < 0 := by
      by_contra! he_nn
      have hev1 : ∀ᶠ u in atTop, |c| / 2 < |(γ_i u⁻¹ - z_i) * u ^ (-e)| :=
        hpow.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hc_ne)))
      have hev2 : ∀ᶠ u in atTop, |(γ_i u⁻¹ - z_i)| < |c| / 2 :=
        hinv_zero.abs.eventually (Iio_mem_nhds (by simpa using half_pos (abs_pos.2 hc_ne)))
      obtain ⟨u, hu1, h1, h2⟩ :=
        ((eventually_ge_atTop (1 : ℝ)).and (hev1.and hev2)).exists
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hpow_le : u ^ (-e) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (neg_nonpos.2 he_nn)
      have habs : |(γ_i u⁻¹ - z_i) * u ^ (-e)| ≤ |γ_i u⁻¹ - z_i| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos (-e))]
        exact mul_le_of_le_one_right (abs_nonneg _) hpow_le
      linarith
    let δi : ℝ := min (δ₀ / 2) (a⁻¹ / 2)
    have hδi_pos : 0 < δi := lt_min (half_pos hδ₀) (half_pos (inv_pos.2 ha_pos))
    have hδi_lt : δi < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    have hδi_inv : δi < a⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 ha_pos))
    have hchain : ∀ t ∈ Set.Ioo 0 δi,
        HasDerivAt γ_i (f' t⁻¹ * (-(t ^ 2)⁻¹)) t := fun t ht ↦ by
      have hta : a < t⁻¹ := (lt_inv_comm₀ ha_pos ht.1).2 (ht.2.trans hδi_inv)
      have h1 : HasDerivAt (fun r ↦ γ_i r - z_i) (f' t⁻¹ * (-(t ^ 2)⁻¹)) t := by
        refine (((hf'_deriv t⁻¹ hta)).comp t (hasDerivAt_inv ht.1.ne')).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht.1] with r _; simp [Function.comp_apply]
      simpa using h1.add_const z_i
    have hβ_mem : -e ∈ D.definableExponents := by
      rw [mem_definableExponents_iff]
      have he_fun : D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ (x 0) ^ e) :=
        isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents he_mem
      let U1 : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 1 < x 0}
      have hU1 : D.IsDefinable U1 := IsDefinable.const_lt_coord D 1 0
      refine ⟨1, ((IsDefinableFun.const hU1 (1 : ℝ)).div (he_fun.mono hU1
        (fun (x : Fin 1 → ℝ) (hx : 1 < x 0) ↦ show (0 : ℝ) < x 0 from zero_lt_one.trans hx))
        (fun _ hx ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).ne')).congr fun x hx ↦ ?_⟩
      dsimp only; rw [one_div, ← Real.rpow_neg (zero_lt_one.trans hx).le]
    have hpow_t : Tendsto (fun t : ℝ ↦ (γ_i t - z_i) * t ^ (-(-e))) (𝓝[>] 0) (𝓝 c) := by
      refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [neg_neg, inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    have hlog_t : Tendsto (fun t : ℝ ↦ t⁻¹ * f' t⁻¹ / (γ_i t - z_i)) (𝓝[>] 0) (𝓝 e) := by
      refine (hlog.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      simp [Function.comp_apply]
    have hderiv_lim :
        Tendsto (fun t ↦ deriv γ_i t * t ^ (1 - (-e))) (𝓝[>] 0) (𝓝 ((-e) * c)) := by
      have hmul := (hlog_t.neg).mul hpow_t
      have hcongr : Tendsto (fun t ↦ deriv γ_i t * t ^ (1 - (-e))) (𝓝[>] 0) (𝓝 (-e * c)) := by
        refine hmul.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδi_pos,
          (tendsto_inv_nhdsGT_zero.eventually hne)] with t ht hgt_ne
        have hne_t : γ_i t - z_i ≠ 0 := by simpa only [inv_inv] using hgt_ne
        rw [(hchain t ht).deriv]
        have heq_pow : t ^ (1 - (-e)) = t * t ^ e := by
          rw [show (1 - (-e) : ℝ) = 1 + e by ring, Real.rpow_add ht.1, Real.rpow_one]
        rw [heq_pow, neg_neg]
        calc -(t⁻¹ * f' t⁻¹ / (γ_i t - z_i)) * ((γ_i t - z_i) * t ^ e)
            = -(t⁻¹ * f' t⁻¹ * t ^ e) := by field_simp [hne_t, ht.1.ne']
          _ = f' t⁻¹ * (-(t ^ 2)⁻¹) * (t * t ^ e) := by field_simp [ht.1.ne']
      exact hcongr
    exact ⟨δi, ⟨hδi_pos, hδi_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt,
      Or.inr ⟨-e, hβ_mem, neg_pos.2 he_neg, c, hc_ne, hpow_t, hderiv_lim⟩⟩

private lemma exists_one_sided_lojasiewicz_of_isDefinableFun {D : OMinimalStructure}
    (hPoly : D.IsPolynomiallyBounded) {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf : D.IsDefinableFun ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U)
      (fun y ↦ f (WithLp.toLp 2 y)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      θ ∈ D.definableExponents ∧
      ∀ x ∈ Metric.ball x₀ δ, 0 < f x - f x₀ →
        (f x - f x₀) ^ θ ≤ c * ‖∇ f x‖ := by
  let U' : Set (Fin n → ℝ) := (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U
  have hU'_open : IsOpen U' := isOpen_preimage_toLp hUo
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hx₀)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hball_closed_sub : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hball_sub : Metric.ball x₀ r ⊆ U := Metric.ball_subset_closedBall.trans hball_closed_sub
  let B : Set (Fin n → ℝ) := {y | WithLp.toLp 2 y ∈ Metric.ball x₀ r}
  have hB_def : D.IsDefinable B := by
    refine (definable_ball_pi_euclid D (WithLp.ofLp x₀) (r := r)).of_eq (Set.ext fun y ↦ ?_)
    exact (mem_ball_euclid_iff_sum_sq_lt x₀ hr_pos y).symm
  have hf_B : D.IsDefinableFun B (fun y ↦ f (WithLp.toLp 2 y)) :=
    hf.mono hB_def (fun _ hy ↦ hball_sub hy)
  have hgNorm_B : D.IsDefinableFun B (fun y ↦ ‖∇ f (WithLp.toLp 2 y)‖) :=
    isDefinableFun_norm_gradient_on_ball hUo hfd hf hr_pos hball_sub
  let gNorm : (Fin n → ℝ) → ℝ := fun y ↦ ‖∇ f (WithLp.toLp 2 y)‖
  let W : Set (Fin (1 + n) → ℝ) := {w | splitRight w ∈ B}
  have hW_def : D.IsDefinable W := hB_def.preimage_splitRight
  have hsplitRight_map : D.IsDefinableMap W splitRight :=
    ⟨hW_def, fun j ↦ IsDefinableFun.proj hW_def (Fin.natAdd 1 j)⟩
  have hf_W : D.IsDefinableFun W (fun w ↦ f (WithLp.toLp 2 (splitRight w)) - f x₀) :=
    (hf_B.comp_map hsplitRight_map (fun _ hw ↦ hw)).sub (IsDefinableFun.const hW_def (f x₀))
  let A_ap : Set (Fin (1 + n) → ℝ) :=
    {w | 0 < w 0 ∧ splitRight w ∈ B ∧ f (WithLp.toLp 2 (splitRight w)) - f x₀ = w 0}
  have hA_ap_def : D.IsDefinable A_ap :=
    ((IsDefinable.const_lt_coord D 0 0).inter
      (IsDefinable.eq_fun hf_W (IsDefinableFun.proj hW_def 0))).of_eq (by
        ext w; simp only [mem_inter_iff, mem_ofPred_eq, W, A_ap])
  let econs : Fin (1 + n) → Fin (n + 1) := Fin.addCases (fun _ ↦ 0) Fin.succ
  let A : Set (Fin (n + 1) → ℝ) := {w | w ∘ econs ∈ A_ap}
  have hA_def : D.IsDefinable A := hA_ap_def.preimage_coord econs
  have hA_iff : ∀ (t : ℝ) (y : Fin n → ℝ),
      Fin.cons t y ∈ A ↔
        0 < t ∧ WithLp.toLp 2 y ∈ Metric.ball x₀ r ∧ f (WithLp.toLp 2 y) - f x₀ = t := by
    intro t y
    have hcomp : Fin.cons t y ∘ econs = Fin.append ![t] y := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · fin_cases i; simp [econs, Fin.append_left]
      · simp [econs, Fin.append_right]
    simp only [A, A_ap, mem_ofPred_eq, hcomp]
    have h0 : Fin.append ![t] y 0 = t := rfl
    rw [h0, splitRight_append]; rfl
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ y : Fin n → ℝ, Fin.cons (u 0) y ∈ A}
  have hT_def : D.IsDefinable Tset := by
    refine hA_ap_def.exists_append.of_eq (Set.ext fun u ↦ ?_)
    have hu : ![u 0] = u := funext fun j ↦ by fin_cases j; rfl
    simp only [Tset, mem_ofPred_eq]
    refine exists_congr fun y ↦ ?_
    have hcomp : Fin.cons (u 0) y ∘ econs = Fin.append u y := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · fin_cases i; simp [econs, Fin.append_left]
      · simp [econs, Fin.append_right]
    simp only [A, mem_ofPred_eq, hcomp]
  by_cases hpos_ex : ∃ x₁ ∈ Metric.ball x₀ r, 0 < f x₁ - f x₀
  swap
  · refine ⟨r, hr_pos, 1, one_pos, 1 / 2, ⟨le_rfl, by norm_num⟩,
      by simpa using D.ratCast_mem_definableExponents (1 / 2 : ℚ), fun x hx hpos ↦ ?_⟩
    exact False.elim (hpos_ex ⟨x, hx, hpos⟩)
  obtain ⟨x₁, hx₁_ball, ht₀_pos⟩ := hpos_ex
  let t₀ : ℝ := f x₁ - f x₀
  have hsub : ∀ t ∈ Set.Ioo 0 t₀, ∃ y : Fin n → ℝ, Fin.cons t y ∈ A := fun t ht ↦ by
    let φseg : ℝ → ℝ := fun s ↦ f (x₀ + s • (x₁ - x₀)) - f x₀
    have hseg_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, x₀ + s • (x₁ - x₀) ∈ Metric.ball x₀ r := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      rw [Metric.mem_ball, dist_eq_norm] at hx₁_ball
      have hle : s * ‖x₁ - x₀‖ ≤ 1 * ‖x₁ - x₀‖ :=
        mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      exact hle.trans_lt (by simpa using hx₁_ball)
    have hseg_at : Continuous (fun s : ℝ ↦ x₀ + s • (x₁ - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hseg_cont : ContinuousOn φseg (Set.Icc 0 1) := fun s hs ↦
      ((ContinuousAt.comp (g := f) (f := fun r : ℝ ↦ x₀ + r • (x₁ - x₀))
        (hfd _ (hball_sub (hseg_ball s hs))).continuousAt hseg_at.continuousAt).sub
        continuousAt_const).continuousWithinAt
    have ht_mem : t ∈ Set.Icc (φseg 0) (φseg 1) := by
      simp only [φseg, zero_smul, add_zero, sub_self, one_smul, add_sub_cancel]
      exact ⟨ht.1.le, ht.2.le⟩
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc zero_le_one hseg_cont ht_mem
    refine ⟨WithLp.ofLp (x₀ + s • (x₁ - x₀)), (hA_iff t _).2 ?_⟩
    exact ⟨ht.1, hseg_ball s hs, by simpa [φseg] using hs_eq⟩
  let m : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ y : Fin n → ℝ, Fin.cons t y ∈ A ∧ r = gNorm y}
  have hm_ne : ∀ t ∈ Set.Ioo 0 t₀,
      ({r : ℝ | ∃ y : Fin n → ℝ, Fin.cons t y ∈ A ∧ r = gNorm y}).Nonempty := fun t ht ↦ by
    obtain ⟨y, hy⟩ := hsub t ht; exact ⟨gNorm y, y, hy, rfl⟩
  have hm_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ y : Fin n → ℝ, Fin.cons t y ∈ A ∧ r = gNorm y} :=
    fun _ ↦ ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  have hm_nonneg : ∀ t ∈ Set.Ioo 0 t₀, 0 ≤ m t := fun t ht ↦
    le_csInf (hm_ne t ht) (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _)
  have hm_le : ∀ (t : ℝ) (y : Fin n → ℝ), Fin.cons t y ∈ A → m t ≤ gNorm y := fun t y hy ↦
    csInf_le (hm_bdd t) ⟨y, hy, rfl⟩
  have hAB : ∀ w ∈ A, Fin.tail w ∈ B := fun w hw ↦ by
    have := (hA_iff (w 0) (Fin.tail w)).1 (by simpa [Fin.cons_self_tail] using hw)
    exact this.2.1
  have hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < t₀} (fun u ↦ m (u 0)) :=
    isDefinableFun_level_inf_grad hA_def hB_def hAB hgNorm_B (fun _ _ ↦ norm_nonneg _) hsub
  let A_sel : Set (Fin (n + 1) → ℝ) :=
    {w | 0 < w 0 ∧ w 0 < t₀ ∧ w ∈ A ∧ gNorm (Fin.tail w) ≤ 2 * m (w 0) + w 0}
  have hA_sel_def : D.IsDefinable A_sel := by
    let Wsel : Set (Fin (n + 1) → ℝ) := {w | 0 < w 0 ∧ w 0 < t₀ ∧ Fin.tail w ∈ B}
    have hWsel : D.IsDefinable Wsel :=
      (((IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 t₀)).inter
        (hB_def.preimage_coord Fin.succ)).of_eq (by
          ext w; simp only [Wsel, mem_inter_iff, mem_ofPred_eq, and_assoc]; rfl)
    have hg_W : D.IsDefinableFun Wsel (fun w ↦ gNorm (Fin.tail w)) :=
      hgNorm_B.comp_map ⟨hWsel, fun j ↦ IsDefinableFun.proj hWsel j.succ⟩ (fun _ hw ↦ hw.2.2)
    have hm_W : D.IsDefinableFun Wsel (fun w ↦ m (w 0)) :=
      hm_def.comp_map (f := fun w : Fin (n + 1) → ℝ ↦ ![w 0])
        ⟨hWsel, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hWsel 0⟩
        (fun _ hw ↦ ⟨hw.1, hw.2.1⟩)
    have hrhs_W : D.IsDefinableFun Wsel (fun w ↦ 2 * m (w 0) + w 0) :=
      ((IsDefinableFun.const hWsel 2).mul hm_W).add (IsDefinableFun.proj hWsel 0)
    exact ((IsDefinable.coord_lt_const D 0 t₀).inter
        (hA_def.inter (IsDefinable.le_fun hg_W hrhs_W))).of_eq
      (Set.ext fun w ↦ by
        simp only [A_sel, Wsel, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hlt, hwA, ⟨h0, _, _⟩, hle⟩
          exact ⟨h0, hlt, hwA, hle⟩
        · rintro ⟨h0, hlt, hwA, hle⟩
          exact ⟨hlt, hwA, ⟨h0, hlt, hAB w hwA⟩, hle⟩)
  obtain ⟨γ, hγ_map, hγ_sel⟩ := exists_isDefinableMap_choice_cons (D := D) hA_sel_def
  have hγ_spec : ∀ t ∈ Set.Ioo 0 t₀,
      WithLp.toLp 2 (γ t) ∈ Metric.ball x₀ r ∧
      f (WithLp.toLp 2 (γ t)) - f x₀ = t ∧
      ‖∇ f (WithLp.toLp 2 (γ t))‖ ≤ 2 * m t + t := fun t ht ↦ by
    obtain ⟨y, hy⟩ := hsub t ht
    have hex_sel : ∃ y : Fin n → ℝ, Fin.cons t y ∈ A_sel := by
      obtain ⟨_, ⟨y', hy', rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hm_ne t ht)
        (lt_add_of_pos_right (m t) ht.1)
      refine ⟨y', ht.1, ht.2, hy', ?_⟩
      rw [Fin.tail_cons, Fin.cons_zero]
      linarith [hm_nonneg t ht]
    have hsel := hγ_sel t hex_sel
    have hA' := (hA_iff t (γ t)).1 hsel.2.2.1
    refine ⟨hA'.2.1, hA'.2.2, ?_⟩
    simpa only [Fin.cons_zero, Fin.tail_cons, gNorm] using hsel.2.2.2
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < t₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 t₀)
  have hγ_dom_sub : U₀ ⊆ {z : Fin 1 → ℝ | ∃ y : Fin n → ℝ, Fin.cons (z 0) y ∈ A_sel} :=
    fun z hz ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hm_ne (z 0) hz)
        (lt_add_of_pos_right (m (z 0)) hz.1)
      refine ⟨y, hz.1, hz.2, hy, ?_⟩
      rw [Fin.tail_cons, Fin.cons_zero]
      linarith [hm_nonneg (z 0) hz]
  have hγ_coord_lim : ∀ i : Fin n, ∃ z_i : ℝ, Tendsto (fun t ↦ γ t i) (𝓝[>] 0) (𝓝 z_i) := by
    intro i
    have hi_def : D.IsDefinableFun U₀ (fun u ↦ γ (u 0) i) :=
      (hγ_map.2 i).mono hU₀ hγ_dom_sub
    have hi_def₁ : D.lang.IsDefinable₁On Set.univ (fun t ↦ γ t i) (Set.Ioo 0 t₀) :=
      ⟨definable_lang_iff.mpr hU₀, definable_lang_iff.mpr (IsDefinable.of_eq hi_def <| Set.ext
        fun _ ↦ by
          simp only [mem_ofPred_eq, Set.mem_graphOn, Fin.init, Fin.castSucc_zero, Fin.last]
          tauto)⟩
    have hbd : ∀ t ∈ Set.Ioo 0 t₀, |γ t i - x₀ i| ≤ r := fun t ht ↦ by
      have hball_t : dist (WithLp.toLp 2 (γ t)) x₀ < r := Metric.mem_ball.1 (hγ_spec t ht).1
      simpa only [Real.dist_eq] using
        (PiLp.dist_apply_le (WithLp.toLp 2 (γ t)) x₀ i).trans hball_t.le
    have hbelow : BddBelow ((fun t ↦ γ t i) '' Set.Ioo 0 t₀) :=
      ⟨x₀ i - r, by rintro _ ⟨t, ht, rfl⟩; linarith only [abs_le.1 (hbd t ht)]⟩
    have habove : BddAbove ((fun t ↦ γ t i) '' Set.Ioo 0 t₀) :=
      ⟨x₀ i + r, by rintro _ ⟨t, ht, rfl⟩; linarith only [abs_le.1 (hbd t ht)]⟩
    exact FirstOrder.Language.exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On
      ⟨ht₀_pos, le_rfl⟩ hi_def₁ hbelow habove
  choose z hz_lim using hγ_coord_lim
  have hz_tendsto : Tendsto (fun t ↦ WithLp.toLp 2 (γ t)) (𝓝[>] 0) (𝓝 (WithLp.toLp 2 z)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.tendsto z).comp
      (tendsto_pi_nhds.2 hz_lim)
  have hz_ball : WithLp.toLp 2 z ∈ Metric.closedBall x₀ r := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hz_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    exact Metric.ball_subset_closedBall (hγ_spec t ht).1
  have hfz : f (WithLp.toLp 2 z) = f x₀ := by
    have hf_cont : ContinuousAt f (WithLp.toLp 2 z) :=
      (hfd _ (hball_closed_sub hz_ball)).continuousAt
    have hflim : Tendsto (fun t ↦ f (WithLp.toLp 2 (γ t))) (𝓝[>] 0)
        (𝓝 (f (WithLp.toLp 2 z))) := hf_cont.tendsto.comp hz_tendsto
    have hflim0 : Tendsto (fun t ↦ f (WithLp.toLp 2 (γ t))) (𝓝[>] 0) (𝓝 (f x₀)) := by
      have h0 : Tendsto (fun t : ℝ ↦ f x₀ + t) (𝓝[>] 0) (𝓝 (f x₀)) := by
        have h_add : Tendsto (fun t : ℝ ↦ f x₀ + t) (𝓝[>] 0) (𝓝 (f x₀ + 0)) :=
          tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa only [add_zero] using h_add
      refine h0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
      linarith only [(hγ_spec t ht).2.1]
    exact tendsto_nhds_unique hflim hflim0
  have hγ_coord_pow : ∀ i : Fin n, ∃ δi ∈ Set.Ioo 0 t₀,
      (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
      ((∀ t ∈ Set.Ioo 0 δi, γ t i = z i) ∨
        ∃ βi ∈ D.definableExponents, 0 < βi ∧ ∃ ci : ℝ, ci ≠ 0 ∧
          Tendsto (fun t ↦ (γ t i - z i) * t ^ (-βi)) (𝓝[>] 0) (𝓝 ci) ∧
          Tendsto (fun t ↦ deriv (fun r ↦ γ r i) t * t ^ (1 - βi)) (𝓝[>] 0) (𝓝 (βi * ci))) :=
    fun i ↦ exists_mul_deriv_tendsto_zero_and_const_or_power hPoly ht₀_pos
      ((hγ_map.2 i).mono hU₀ hγ_dom_sub) (hz_lim i)
  choose δc hδc_mem hδc_diff hδc_case using hγ_coord_pow
  let δ₁ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
    then min (Finset.univ.inf' h δc) (1 / 2) else min (t₀ / 2) (1 / 2)
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with h
    · exact lt_min ((Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1) (by norm_num)
    · exact lt_min (half_pos ht₀_pos) (by norm_num)
  have hδ₁_le_one : δ₁ ≤ 1 / 2 := by dsimp [δ₁]; split_ifs <;> exact min_le_right _ _
  have hδ₁_lt_t₀ : δ₁ < t₀ := by
    dsimp [δ₁]; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (min_le_left _ _).trans_lt ((Finset.inf'_le δc hi).trans_lt (hδc_mem i).2)
    · exact (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)
  have hδ₁_le_c : ∀ i : Fin n, δ₁ ≤ δc i := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ₁, hne, ↓reduceDIte]
    exact (min_le_left _ _).trans (Finset.inf'_le δc (Finset.mem_univ i))
  have hIplus : ∃ i₀ : Fin n, ¬ (∀ t ∈ Set.Ioo 0 δ₁, γ t i₀ = z i₀) := by
    by_contra hnone
    push Not at hnone
    have h1 : γ (δ₁ / 2) = z :=
      funext fun i ↦ hnone i (δ₁ / 2) ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
    have hfv : f (WithLp.toLp 2 (γ (δ₁ / 2))) - f x₀ = δ₁ / 2 :=
      (hγ_spec (δ₁ / 2) ⟨half_pos hδ₁_pos, (half_lt_self hδ₁_pos).trans hδ₁_lt_t₀⟩).2.1
    rw [h1, hfz, sub_self] at hfv
    linarith
  classical
  let Iplus : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ (∀ t ∈ Set.Ioo 0 δ₁, γ t i = z i)
  have hIplus_ne : Iplus.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hIplus
    exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hIplus_pow : ∀ i ∈ Iplus, ∃ βi ∈ D.definableExponents, 0 < βi ∧ ∃ ci : ℝ, ci ≠ 0 ∧
      Tendsto (fun t ↦ deriv (fun r ↦ γ r i) t * t ^ (1 - βi)) (𝓝[>] 0) (𝓝 (βi * ci)) := by
    intro i hi
    rcases hδc_case i with hconst | ⟨βi, hβi_mem, hβi_pos, ci, hci, _, hderiv⟩
    · exact False.elim
        ((Finset.mem_filter.1 hi).2 fun t ht ↦ hconst t ⟨ht.1, ht.2.trans_le (hδ₁_le_c i)⟩)
    · exact ⟨βi, hβi_mem, hβi_pos, ci, hci, hderiv⟩
  choose βf hβf_mem hβf_pos cf hcf_ne hβf_lim using
    fun i (hi : i ∈ Iplus) ↦ hIplus_pow i hi
  have hIplus_attach_ne : Iplus.attach.Nonempty := Finset.attach_nonempty_iff.2 hIplus_ne
  let β_min : ℝ := Iplus.attach.inf' hIplus_attach_ne fun i ↦ βf i.val i.property
  obtain ⟨i_min, _, hi_min⟩ :=
      Finset.exists_mem_eq_inf' hIplus_attach_ne (fun i ↦ βf i.val i.property)
  have hβ_min_mem : β_min ∈ D.definableExponents := by
    dsimp only [β_min]; rw [hi_min]; exact hβf_mem i_min.val i_min.property
  have hβ_min_pos : 0 < β_min :=
      (Finset.lt_inf'_iff hIplus_attach_ne).2 fun i _ ↦ hβf_pos i.val i.property
  have hβ_min_le : ∀ (i : Fin n) (hi : i ∈ Iplus), β_min ≤ βf i hi := fun i hi ↦
    Finset.inf'_le (fun j : Iplus ↦ βf j.val j.property) (Finset.mem_attach Iplus ⟨i, hi⟩)
  have hcoord_deriv_bdd : ∀ i : Fin n,
      ∃ δ' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ t ∈ Set.Ioo 0 δ',
        |deriv (fun r ↦ γ r i) t| ≤ C' * t ^ (β_min - 1) := by
    intro i
    by_cases hi : i ∈ Iplus
    · obtain ⟨δ'₁, hδ'₁, hbd⟩ := Metric.mem_nhdsWithin_iff.1
        ((hβf_lim i hi).eventually (Metric.ball_mem_nhds (βf i hi * cf i hi) one_pos))
      refine ⟨min δ₁ δ'₁, lt_min hδ₁_pos hδ'₁, |βf i hi * cf i hi| + 1,
        by positivity, fun t ht ↦ ?_⟩
      have ht_ball := hbd ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ht.2.trans_le (min_le_right _ _),
        ht.1⟩
      change dist (deriv (fun r ↦ γ r i) t * t ^ (1 - βf i hi)) (βf i hi * cf i hi) < 1 at ht_ball
      rw [Real.dist_eq] at ht_ball
      have habs_le : |deriv (fun r ↦ γ r i) t * t ^ (1 - βf i hi)| ≤ |βf i hi * cf i hi| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (deriv (fun r ↦ γ r i) t * t ^ (1 - βf i hi))
          (βf i hi * cf i hi)]
      have ht_lt1 : t ≤ 1 :=
        (ht.2.trans_le ((min_le_left _ _).trans (hδ₁_le_one.trans
          (by norm_num : (1 / 2 : ℝ) ≤ 1)))).le
      have hpow_le : t ^ (βf i hi - 1) ≤ t ^ (β_min - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht_lt1 (sub_le_sub_right (hβ_min_le i hi) 1)
      have hmul := mul_le_mul_of_nonneg_right habs_le (Real.rpow_pos_of_pos ht.1 (βf i hi - 1)).le
      have hpow_pos : 0 < t ^ (1 - βf i hi) := Real.rpow_pos_of_pos ht.1 _
      rw [abs_mul, abs_of_pos hpow_pos, mul_assoc, ← Real.rpow_add ht.1,
        show (1 - βf i hi) + (βf i hi - 1) = 0 by ring, Real.rpow_zero, mul_one] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    · have hconst : ∀ t ∈ Set.Ioo 0 δ₁, γ t i = z i := by
        simpa [Iplus] using hi
      refine ⟨δ₁, hδ₁_pos, 0, le_rfl, fun t ht ↦ ?_⟩
      have hda : HasDerivAt (fun r ↦ γ r i) 0 t := (hasDerivAt_const t (z i)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr ↦ hconst r hr)
      rw [hda.deriv, abs_zero, zero_mul]
  choose δb hδb_pos Cb hCb_nn hδb_bd using hcoord_deriv_bdd
  let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
    then min δ₁ (Finset.univ.inf' h δb) else δ₁
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with h
    · exact lt_min hδ₁_pos ((Finset.lt_inf'_iff h).2 fun i _ ↦ hδb_pos i)
    · exact hδ₁_pos
  have hδ₂_le₁ : δ₂ ≤ δ₁ := by dsimp [δ₂]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hδ₂_le_b : ∀ i : Fin n, δ₂ ≤ δb i := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ₂, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le δb (Finset.mem_univ i))
  let C₁ : ℝ := (∑ i : Fin n, Cb i) + 1
  have hC₁_pos : 0 < C₁ := by
    have hnn : 0 ≤ ∑ i : Fin n, Cb i := Finset.sum_nonneg fun i _ ↦ hCb_nn i
    linarith
  have hγ'_bound : ∀ t ∈ Set.Ioo 0 δ₂,
      ‖WithLp.toLp 2 (deriv γ t)‖ ≤ C₁ * t ^ (β_min - 1) := fun t ht ↦ by
    have hderiv_pi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
      (hasDerivAt_pi.2 fun i ↦
        (hδc_diff i t ⟨ht.1, (ht.2.trans_le hδ₂_le₁).trans_le (hδ₁_le_c i)⟩).hasDerivAt).deriv
    have hnorm_l1 : ‖WithLp.toLp 2 (deriv γ t)‖ ≤ ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by
      have hsq :
          ‖WithLp.toLp 2 (deriv γ t)‖ ^ 2 ≤ (∑ i : Fin n, |deriv (fun r ↦ γ r i) t|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have heq_sq : (∑ i : Fin n, (WithLp.toLp 2 (deriv γ t) i) ^ 2) =
            ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change deriv γ t i ^ 2 = |deriv (fun r ↦ γ r i) t| ^ 2
          rw [hderiv_pi, sq_abs]
        rw [heq_sq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    have hnorm_sum : ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| ≤
        (∑ i : Fin n, Cb i) * t ^ (β_min - 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        hδb_bd i t ⟨ht.1, ht.2.trans_le (hδ₂_le_b i)⟩
    have hle_C₁ : (∑ i : Fin n, Cb i) * t ^ (β_min - 1) ≤ C₁ * t ^ (β_min - 1) :=
      mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith)
        (Real.rpow_pos_of_pos ht.1 _).le
    exact hnorm_l1.trans (hnorm_sum.trans hle_C₁)
  have hchain_bound :
      ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * m t + t) * (C₁ * t ^ (β_min - 1)) := fun t ht ↦ by
    have ht₀ : t ∈ Set.Ioo 0 t₀ := ⟨ht.1, (ht.2.trans_le hδ₂_le₁).trans hδ₁_lt_t₀⟩
    have hγ_at :
        HasDerivAt (fun r ↦ WithLp.toLp 2 (γ r)) (WithLp.toLp 2 (deriv γ t)) t := by
      have hpi : HasDerivAt γ (deriv γ t) t := by
        have hp := hasDerivAt_pi.2 fun i ↦
          (hδc_diff i t ⟨ht.1, (ht.2.trans_le hδ₂_le₁).trans_le (hδ₁_le_c i)⟩).hasDerivAt
        rw [hp.deriv]; exact hp
      have h0 :=
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt).comp_hasDerivAt
          t hpi
      simpa [Function.comp_def] using h0
    have hfd_t : DifferentiableAt ℝ f (WithLp.toLp 2 (γ t)) :=
      hfd _ (hball_sub (hγ_spec t ht₀).1)
    have hcomp := hfd_t.hasFDerivAt.comp_hasDerivAt t hγ_at
    have hconst_deriv : HasDerivAt (fun r : ℝ ↦ f x₀ + r) 1 t := by
      simpa using (hasDerivAt_id t).const_add (f x₀)
    have hfg_deriv : HasDerivAt (fun r ↦ f (WithLp.toLp 2 (γ r))) 1 t :=
      hconst_deriv.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀] with r hr
        linarith [(hγ_spec r hr).2.1])
    have hinner_one : ⟪∇ f (WithLp.toLp 2 (γ t)), WithLp.toLp 2 (deriv γ t)⟫ = 1 := by
      have hu := hcomp.unique hfg_deriv
      rw [hfd_t.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hu
      exact hu
    calc (1 : ℝ) = |⟪∇ f (WithLp.toLp 2 (γ t)), WithLp.toLp 2 (deriv γ t)⟫| := by
          rw [hinner_one, abs_one]
      _ ≤ ‖∇ f (WithLp.toLp 2 (γ t))‖ * ‖WithLp.toLp 2 (deriv γ t)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * m t + t) * (C₁ * t ^ (β_min - 1)) :=
          mul_le_mul (hγ_spec t ht₀).2.2 (hγ'_bound t ht) (norm_nonneg _)
            (by linarith [hm_nonneg t ht₀, ht.1])
  let θ₁ : ℝ := 1 - β_min
  let θ : ℝ := max (1 / 2) θ₁
  have hθ_half : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    have hθ₁_lt1 : θ₁ < 1 := by dsimp [θ₁]; linarith
    exact ⟨le_max_left _ _, max_lt (by norm_num) hθ₁_lt1⟩
  have hθ_exp : θ ∈ D.definableExponents := by
    dsimp only [θ]
    rcases le_total (1 / 2 : ℝ) θ₁ with hle | hle
    · rw [max_eq_right hle, mem_definableExponents_iff]
      have h1_fun : D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ x 0) :=
        IsDefinableFun.proj (IsDefinable.const_lt_coord D 0 0) 0
      have hβ_fun : D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ (x 0) ^ β_min) :=
        isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents hβ_min_mem
      let U1 : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 1 < x 0}
      have hU1 : D.IsDefinable U1 := IsDefinable.const_lt_coord D 1 0
      refine ⟨1, ((h1_fun.mono hU1 (fun (x : Fin 1 → ℝ) (hx : 1 < x 0) ↦
        show (0 : ℝ) < x 0 from zero_lt_one.trans hx)).div
        (hβ_fun.mono hU1 (fun (x : Fin 1 → ℝ) (hx : 1 < x 0) ↦
          show (0 : ℝ) < x 0 from zero_lt_one.trans hx))
        (fun _ hx ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).ne')).congr
        fun x hx ↦ ?_⟩
      have hx0 : 0 < x 0 := zero_lt_one.trans hx
      dsimp only
      rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
      nth_rw 1 [← Real.rpow_one (x 0)]
      rw [← Real.rpow_add hx0, ← sub_eq_add_neg]
    · rw [max_eq_left hle]
      simpa using D.ratCast_mem_definableExponents (1 / 2 : ℚ)
  have hθ_ge_θ₁ : θ₁ ≤ θ := le_max_right _ _
  let δ₃ : ℝ := min δ₂ ((2 * C₁)⁻¹ ^ ((1 - θ)⁻¹))
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_half.2
  have hδ₃_pos : 0 < δ₃ :=
    lt_min hδ₂_pos (Real.rpow_pos_of_pos (inv_pos.2 (mul_pos two_pos hC₁_pos)) _)
  have hm_lb4 : ∀ t ∈ Set.Ioo 0 δ₃, (4 * C₁)⁻¹ * t ^ θ ≤ m t := fun t ht ↦ by
    have ht_δ₂ : t ∈ Set.Ioo 0 δ₂ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have ht_le_one : t ≤ 1 :=
      (ht_δ₂.2.trans_le hδ₂_le₁).le.trans (hδ₁_le_one.trans (by norm_num))
    have hpow_pos : 0 < C₁ * t ^ (β_min - 1) := mul_pos hC₁_pos (Real.rpow_pos_of_pos ht.1 _)
    have hdiv : C₁⁻¹ * t ^ θ₁ ≤ 2 * m t + t := by
      have h1 := hchain_bound t ht_δ₂
      have h2 : (C₁ * t ^ (β_min - 1))⁻¹ ≤ 2 * m t + t :=
        (inv_le_iff_one_le_mul₀' hpow_pos).2 (by rw [mul_comm]; exact h1)
      have hinv_eq : (C₁ * t ^ (β_min - 1))⁻¹ = C₁⁻¹ * t ^ θ₁ := by
        rw [mul_inv, ← Real.rpow_neg ht.1.le, neg_sub]
      rwa [hinv_eq] at h2
    have hpow_θ : t ^ θ ≤ t ^ θ₁ := Real.rpow_le_rpow_of_exponent_ge ht.1 ht_le_one hθ_ge_θ₁
    have ht_small : t ^ (1 - θ) ≤ (2 * C₁)⁻¹ := by
      have hle_r : t ≤ ((2 * C₁)⁻¹) ^ ((1 - θ)⁻¹) := ht.2.le.trans (min_le_right _ _)
      have h1 := Real.rpow_le_rpow ht.1.le hle_r h1θ_pos.le
      rwa [← Real.rpow_mul (inv_nonneg.2 (by positivity)), inv_mul_cancel₀ h1θ_pos.ne',
        Real.rpow_one] at h1
    have ht_le_half : t ≤ (2 * C₁)⁻¹ * t ^ θ := by
      calc t = t ^ (1 - θ) * t ^ θ := by rw [← Real.rpow_add ht.1, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * C₁)⁻¹ * t ^ θ := mul_le_mul_of_nonneg_right ht_small
            (Real.rpow_pos_of_pos ht.1 θ).le
    have h2m_ge : C₁⁻¹ * t ^ θ ≤ 2 * m t + t :=
      (mul_le_mul_of_nonneg_left hpow_θ (inv_nonneg.2 hC₁_pos.le)).trans hdiv
    have hdiff_eq : C₁⁻¹ * t ^ θ - (2 * C₁)⁻¹ * t ^ θ = (2 * C₁)⁻¹ * t ^ θ := by
      field_simp [hC₁_pos.ne']; ring
    have h2m' : (2 * C₁)⁻¹ * t ^ θ ≤ 2 * m t := by linarith
    linarith [show (4 * C₁)⁻¹ * t ^ θ = ((2 * C₁)⁻¹ * t ^ θ) / 2 by
      field_simp [hC₁_pos.ne']; ring]
  have hf_cont : ContinuousAt f x₀ := (hfd x₀ hx₀).continuousAt
  obtain ⟨δ₄, hδ₄_pos, hδ₄⟩ := Metric.continuousAt_iff.mp hf_cont δ₃ hδ₃_pos
  refine ⟨min r δ₄, lt_min hr_pos hδ₄_pos, 4 * C₁, by positivity, θ, hθ_half, hθ_exp,
    fun x hx hpos ↦ ?_⟩
  have hxr : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hx
  have hxδ₄ : x ∈ Metric.ball x₀ δ₄ := Metric.ball_subset_ball (min_le_right _ _) hx
  have hfx_lt : f x - f x₀ < δ₃ := by
    have hdist := hδ₄ hxδ₄
    rw [Real.dist_eq] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hmemA : Fin.cons (f x - f x₀) (WithLp.ofLp x) ∈ A :=
    (hA_iff (f x - f x₀) (WithLp.ofLp x)).2 ⟨hpos, by simpa using hxr, rfl⟩
  have hm_le_x : m (f x - f x₀) ≤ ‖∇ f x‖ := by
    simpa only [gNorm, WithLp.toLp_ofLp] using hm_le (f x - f x₀) (WithLp.ofLp x) hmemA
  have hmul := mul_le_mul_of_nonneg_left
    ((hm_lb4 (f x - f x₀) ⟨hpos, hfx_lt⟩).trans hm_le_x) (by positivity : (0 : ℝ) ≤ 4 * C₁)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul

end GradientHelpers

end Real.OMinimalStructure

/-! ### Multivariate Semialgebraic and Definable Łojasiewicz Gradient Theorems -/

namespace EuclideanSpace

open Real.OMinimalStructure

/-- **Multivariate O-Minimal Łojasiewicz Gradient Inequality**: if `D` is a polynomially bounded
geometric o-minimal structure on `ℝ`, `U ⊆ EuclideanSpace ℝ (Fin n)` is open, and
`f : EuclideanSpace ℝ (Fin n) → ℝ` is Fréchet differentiable on `U` and `D`-definable on the
coordinate preimage of `U`, then at every `x₀ ∈ U` there exist an exponent
`θ ∈ Set.Ico (1 / 2) 1 ∩ D.definableExponents` and `c, δ > 0` satisfying
`HasLocalLojasiewiczGradientAt f x₀ θ`. -/
theorem hasLocalLojasiewiczGradientAt_of_isDefinableFun
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded) {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf : D.IsDefinableFun ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U)
      (fun y ↦ f (WithLp.toLp 2 y)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, θ ∈ D.definableExponents ∧
      HasLocalLojasiewiczGradientAt f x₀ θ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hx₀)
  obtain ⟨δ₁, hδ₁, c₁, hc₁, θ₁, hθ₁, hθ₁_exp, hpos⟩ :=
    exists_one_sided_lojasiewicz_of_isDefinableFun hPoly hUo hfd hf x₀ hx₀
  have hfd_neg : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ -f y) x := fun x hx ↦ (hfd x hx).neg
  obtain ⟨δ₂, hδ₂, c₂, hc₂, θ₂, hθ₂, hθ₂_exp, hneg⟩ :=
    exists_one_sided_lojasiewicz_of_isDefinableFun hPoly hUo hfd_neg hf.neg x₀ hx₀
  let θ : ℝ := max θ₁ θ₂
  have hθ_half : θ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨le_trans hθ₁.1 (le_max_left _ _), max_lt hθ₁.2 hθ₂.2⟩
  have hθ_exp : θ ∈ D.definableExponents := by
    rcases le_total θ₁ θ₂ with hle | hle
    · simpa [θ, max_eq_right hle] using hθ₂_exp
    · simpa [θ, max_eq_left hle] using hθ₁_exp
  have hθ_nonneg : 0 ≤ θ := by linarith [hθ_half.1]
  obtain ⟨δ₃, hδ₃_pos, hsmall⟩ := Metric.continuousAt_iff.mp (hfd x₀ hx₀).continuousAt 1 one_pos
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ r)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃_pos hr_pos)
  refine ⟨θ, hθ_half, hθ_exp, ⟨hθ_nonneg, hθ_half.2⟩, max c₁ c₂, lt_max_iff.2 (Or.inl hc₁),
    δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball x₀ δ₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hx₂ : x ∈ Metric.ball x₀ δ₂ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hx₃ : x ∈ Metric.ball x₀ δ₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
  have habs_le1 : |f x - f x₀| ≤ 1 := by
    simpa only [Real.dist_eq] using (hsmall hx₃).le
  rcases lt_trichotomy (f x) (f x₀) with hlt | heq | hgt
  · have hsub_pos : 0 < (-f x) - (-f x₀) := by linarith
    have habs : |f x - f x₀| = (-f x) - (-f x₀) := by
      rw [abs_of_neg (sub_neg.2 hlt)]; ring
    have hgrad_neg : ‖∇ (fun y ↦ -f y) x‖ = ‖∇ f x‖ := by
      have hgrad_at : HasGradientAt (fun y ↦ -f y) (-∇ f x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hfd x (hr_sub (Metric.ball_subset_ball
          ((min_le_right _ _).trans (min_le_right _ _)) hx))).hasGradientAt.hasFDerivAt.neg
      rw [hgrad_at.gradient, norm_neg]
    have h1 := hneg x hx₂ hsub_pos
    rw [hgrad_neg, ← habs] at h1
    have hpow : |f x - f x₀| ^ θ ≤ |f x - f x₀| ^ θ₂ :=
      Real.rpow_le_rpow_of_exponent_ge (habs ▸ hsub_pos) habs_le1 (le_max_right _ _)
    exact hpow.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  · rw [heq, sub_self, abs_zero, Real.zero_rpow (by linarith [hθ_half.1])]
    exact mul_nonneg (le_trans hc₁.le (le_max_left _ _)) (norm_nonneg _)
  · have hsub_pos : 0 < f x - f x₀ := sub_pos.2 hgt
    have habs : |f x - f x₀| = f x - f x₀ := abs_of_pos hsub_pos
    have h1 := hpos x hx₁ hsub_pos
    rw [← habs] at h1
    have hpow : |f x - f x₀| ^ θ ≤ |f x - f x₀| ^ θ₁ :=
      Real.rpow_le_rpow_of_exponent_ge (by rwa [habs]) habs_le1 (le_max_left _ _)
    exact hpow.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-- **Multivariate Semialgebraic Łojasiewicz Gradient Inequality**: if
`U ⊆ EuclideanSpace ℝ (Fin n)` is open and semialgebraic, `f : EuclideanSpace ℝ (Fin n) → ℝ` is
Fréchet differentiable on `U` with semialgebraic graph over `U`, and `x₀ ∈ U`, then there exist a
rational exponent `q ∈ ℚ` with `(q : ℝ) ∈ Set.Ico (1 / 2) 1`, `c > 0`, and `δ > 0` such that
`|f x - f x₀| ^ (q : ℝ) ≤ c * ‖∇ f x‖` for all `x ∈ Metric.ball x₀ δ`. -/
theorem hasLocalLojasiewiczGradientAt_of_isSemialgebraic {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hG_sa : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
      WithLp.toLp 2 (Fin.init z) ∈ U ∧ z (Fin.last n) = f (WithLp.toLp 2 (Fin.init z))})
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
      HasLocalLojasiewiczGradientAt f x₀ q := by
  let D := Real.semialgebraicOMinimalStructure
  have hf_def : D.IsDefinableFun
      ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U)
      (fun y ↦ f (WithLp.toLp 2 y)) := by
    rw [isDefinableFun_iff, isDefinable_iff,
      Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
    exact hG_sa
  obtain ⟨θ, hθ_half, hθ_exp, hkl⟩ :=
    hasLocalLojasiewiczGradientAt_of_isDefinableFun
      Real.isPolynomiallyBounded_semialgebraicOMinimalStructure hUo hfd hf_def hx₀
  rw [Real.definableExponents_semialgebraicOMinimalStructure] at hθ_exp
  obtain ⟨q, rfl⟩ := hθ_exp
  exact ⟨q, hθ_half, hkl⟩

/-- **Polynomial Łojasiewicz Gradient Inequality**: every multivariate polynomial
`P : MvPolynomial (Fin n) ℝ` evaluated on `EuclideanSpace ℝ (Fin n)` satisfies the local
Łojasiewicz gradient inequality at every point `x₀` with a rational exponent
`q ∈ [1 / 2, 1) ∩ ℚ`. -/
theorem hasLocalLojasiewiczGradientAt_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
      HasLocalLojasiewiczGradientAt (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P) x₀ q := by
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ (fun y ↦ MvPolynomial.eval (WithLp.ofLp y) P) x := fun x ↦ by
    have hpoly : Differentiable ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y P) := by
      induction P using MvPolynomial.induction_on with
      | C a =>
        simpa only [MvPolynomial.eval_C] using (differentiable_const a :
          Differentiable ℝ (fun _ : Fin n → ℝ ↦ a))
      | add p q hp hq =>
        simpa only [map_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (differentiable_apply i)
    exact (hpoly (WithLp.ofLp x)).comp x (PiLp.hasFDerivAt_ofLp 2 x).differentiableAt
  have hG_sa : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
      WithLp.toLp 2 (Fin.init z) ∈ Set.univ ∧
        z (Fin.last n) = MvPolynomial.eval (WithLp.ofLp (WithLp.toLp 2 (Fin.init z))) P} := by
    convert TauCeti.isSemialgebraic_eval_eq_zero
      (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc P) using 1
    ext z
    simp only [mem_ofPred_eq, mem_univ, true_and, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_rename, sub_eq_zero]
    rfl
  exact hasLocalLojasiewiczGradientAt_of_isSemialgebraic isOpen_univ (fun x _ ↦ hdiff x)
    hG_sa (Set.mem_univ x₀)

end EuclideanSpace

