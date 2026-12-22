module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.MellinTransform.Inversion

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Steen's Mellin–Barnes Function $V(w \mid a_1, \dots, a_n)$

Steen's multivariate Gamma-product Mellin–Barnes integral
$V(w \mid a_1, \dots, a_n) = G^{n, 0}_{0, n}(w \mid \text{---}; a_1, \dots, a_n)$ in
universal-cover coordinates $u = \log w \in \mathbb{C}$ (`Complex.steenLog`) and
principal-branch coordinates $w \in \mathbb{C}$ (`Complex.steenV`), proved under standard Lean
axioms.

## Main declarations

* `Complex.steenCutoff`, `Complex.zero_lt_steenCutoff`, `Complex.neg_re_lt_steenCutoff`
* `Complex.steenLog`, `Complex.steenLog_zero`, `Complex.exists_norm_prod_Gamma_le_exp_neg_mul`,
  `Complex.verticalIntegrable_prod_Gamma`, `Complex.verticalIntegrable_steenIntegrand`
* `Complex.verticalLineIntegral_steenIntegrand_eq`, `Complex.steenLog_eq_verticalLineIntegral`,
  `Complex.analyticOnNhd_steenLog`, `Complex.exists_norm_steenLog_le_exp_neg_mul`
* `Complex.steenLog_map_add`, `Complex.steenLog_add_map_add_half`
* `Complex.steenV`, `Complex.steenV_eq_holomorphicMellinInv`, `Complex.analyticOnNhd_steenV`,
  `Complex.steenV_ofReal_eq_mellinInv`, `Complex.hasMellin_steenV`, `Complex.mellin_steenV`
* `Complex.steenLog_singleton_zero`, `Complex.steenV_singleton_zero`,
  `Complex.steenLog_pair_zero_half`

## References

* S. W. P. Steen, *Divisors of numbers*, Proc. London Math. Soc. (2) **31** (1930), 47–80.
* F. W. J. Olver et al. (Eds.), *NIST Handbook of Mathematical Functions*, 2010, §16.17.
* S. Kanemitsu and H. Tsukada, *Contributions to the Theory of Zeta-Functions*, 2015, p. 63.
* Diksha Rani Bansal, Bibekananda Maji, *An extension of Ramanujan-Guinand identity for the
  Dedekind zeta function and a new formula for $ζ_\mathbb{F}(2)$ and $ζ_\mathbb{F}(2m+1)$*,
  arXiv:2608.07094 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Canonical pole-free abscissa -/

private lemma nonneg_fold_max_zero (r : Multiset ℝ) : 0 ≤ Multiset.fold max 0 r := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simpa only [Multiset.fold_cons_left] using ih.trans (le_max_right x _)

private lemma le_fold_max_of_mem {b : ℝ} {r : Multiset ℝ} {x : ℝ} (hx : x ∈ r) :
    x ≤ Multiset.fold max b r := by
  induction r using Multiset.induction_on with
  | empty => simp at hx
  | cons y s ih =>
    rw [Multiset.mem_cons] at hx; rw [Multiset.fold_cons_left]
    exact hx.elim (fun h ↦ h ▸ le_max_left _ _) fun h ↦ (ih h).trans (le_max_right _ _)

private lemma exists_abscissa_lt {a : Multiset ℂ} {r : ℝ} (hr : ∀ z ∈ a, -z.re < r) :
    ∃ α : ℝ, α < r ∧ ∀ z ∈ a, -z.re < α := by
  let m : ℝ := Multiset.fold max (r - 1) (a.map fun z : ℂ ↦ -z.re)
  have hm : m < r := by
    induction a using Multiset.induction_on with
    | empty => dsimp only [m]; simp
    | cons z s ih =>
      dsimp only [m] at ih ⊢; rw [Multiset.map_cons, Multiset.fold_cons_left]
      exact max_lt (hr z (Multiset.mem_cons_self z s))
        (ih fun w hw ↦ hr w (Multiset.mem_cons_of_mem hw))
  refine ⟨(m + r) / 2, by linarith, fun z hz ↦ ?_⟩
  have := le_fold_max_of_mem (b := r - 1) (Multiset.mem_map_of_mem (fun w : ℂ ↦ -w.re) hz)
  linarith

/-- Canonical vertical-line abscissa `1 + max (0, max_{z ∈ a} (-z.re))` for Steen's integral. -/
noncomputable def steenCutoff (a : Multiset ℂ) : ℝ :=
  1 + Multiset.fold max 0 (a.map fun z : ℂ ↦ -z.re)

/-- Unfolding equation for `Complex.steenCutoff`. -/
theorem steenCutoff_def (a : Multiset ℂ) :
    steenCutoff a = 1 + Multiset.fold max 0 (a.map fun z : ℂ ↦ -z.re) := by rfl

/-- At the empty parameter multiset, `steenCutoff 0 = 1`. -/
@[simp]
theorem steenCutoff_zero : steenCutoff 0 = 1 := by simp [steenCutoff_def]

/-- `steenCutoff a` is always at least `1`. -/
theorem one_le_steenCutoff (a : Multiset ℂ) : 1 ≤ steenCutoff a := by
  have := nonneg_fold_max_zero (a.map fun z : ℂ ↦ -z.re); rw [steenCutoff_def]; linarith

/-- `steenCutoff a` is strictly positive for every parameter multiset `a`. -/
theorem zero_lt_steenCutoff (a : Multiset ℂ) : 0 < steenCutoff a :=
  zero_lt_one.trans_le (one_le_steenCutoff a)

/-- Every parameter `z ∈ a` satisfies `-z.re < steenCutoff a`. -/
theorem neg_re_lt_steenCutoff {a : Multiset ℂ} {z : ℂ} (hz : z ∈ a) :
    -z.re < steenCutoff a := by
  have := le_fold_max_of_mem (b := 0) (Multiset.mem_map_of_mem (fun w : ℂ ↦ -w.re) hz)
  rw [steenCutoff_def]; linarith

/-! ### Logarithmic-chart Steen function -/

/-- Logarithmic-chart Steen Mellin–Barnes function on the universal cover `u = log w ∈ ℂ`. -/
noncomputable def steenLog (a : Multiset ℂ) (u : ℂ) : ℂ :=
  verticalLineIntegral (steenCutoff a)
    (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u))

/-- Function-level unfolding equation for `Complex.steenLog`. -/
theorem steenLog_def (a : Multiset ℂ) :
    steenLog a = fun u ↦ verticalLineIntegral (steenCutoff a)
      (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)) := by rfl

/-- Pointwise evaluation equation for `Complex.steenLog`. -/
theorem steenLog_apply (a : Multiset ℂ) (u : ℂ) :
    steenLog a u = verticalLineIntegral (steenCutoff a)
      (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)) := by rfl

private lemma not_integrable_exp_mul_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ¬ Integrable (fun t : ℝ ↦ Real.exp (b * t)) volume := fun hint ↦ by
  have hIoi : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) volume :=
    hint.integrableOn.mono' measurable_const.aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg zero_le_one]
      exact Real.one_le_exp (mul_nonneg hb (mem_Ioi.mp ht).le)
  rw [integrableOn_const_iff, Real.volume_Ioi] at hIoi
  exact hIoi.elim (by simp) (lt_irrefl ⊤)

private lemma not_integrable_exp_mul (b : ℝ) :
    ¬ Integrable (fun t : ℝ ↦ Real.exp (b * t)) volume := by
  rcases le_or_gt 0 b with hb | hb
  · exact not_integrable_exp_mul_nonneg hb
  · exact fun hint ↦ not_integrable_exp_mul_nonneg (neg_nonneg.mpr hb.le)
      (by simpa only [mul_neg, neg_mul] using hint.comp_neg)

/-- At `a = 0`, `t ↦ exp(-(1 + t i) u)` is non-integrable on `ℝ`, so `steenLog 0 u = 0`. -/
@[simp]
theorem steenLog_zero (u : ℂ) : steenLog 0 u = 0 := by
  rw [steenLog_apply, steenCutoff_zero, verticalLineIntegral_def]
  simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, ofReal_one]
  have hnot : ¬ Integrable (fun y : ℝ ↦ exp (-((1 : ℂ) + (y : ℂ) * I) * u)) volume := by
    intro hint
    have hfn : (fun y : ℝ ↦ Real.exp u.re * ‖exp (-((1 : ℂ) + (y : ℂ) * I) * u)‖) =
        fun y : ℝ ↦ Real.exp (u.im * y) := by
      ext y
      have hre : (-((1 : ℂ) + (y : ℂ) * I) * u).re = -u.re + u.im * y := by simp [mul_comm]
      rw [norm_exp, hre, Real.exp_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul]
    exact not_integrable_exp_mul u.im (hfn ▸ hint.norm.const_mul (Real.exp u.re))
  rw [integral_undef hnot, mul_zero]

/-! ### Vertical-strip Gamma-product bounds, contour shifting, holomorphy, and rapid decay -/

private lemma pow_mul_exp_neg_le (N : ℕ) {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) :
    x ^ (N + 1) * Real.exp (-η * x) ≤ ((η / (N + 1 : ℝ))⁻¹) ^ (N + 1) := by
  let r : ℝ := η / (N + 1 : ℝ)
  have hr : 0 < r := div_pos hη (by positivity)
  have hpow : (r * x) ^ (N + 1) ≤ Real.exp (η * x) := calc
    (r * x) ^ (N + 1) ≤ (Real.exp (r * x)) ^ (N + 1) := pow_le_pow_left₀ (mul_nonneg hr.le hx)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
    _ = Real.exp ((N + 1 : ℕ) * (r * x)) := (Real.exp_natCast_mul _ _).symm
    _ = Real.exp (η * x) := by congr 1; dsimp only [r]; push_cast; field_simp
  have hxp : x ^ (N + 1) = r⁻¹ ^ (N + 1) * (r * x) ^ (N + 1) := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  calc x ^ (N + 1) * Real.exp (-η * x)
      = r⁻¹ ^ (N + 1) * ((r * x) ^ (N + 1) * Real.exp (-η * x)) := by rw [hxp, mul_assoc]
    _ ≤ r⁻¹ ^ (N + 1) * (Real.exp (η * x) * Real.exp (-η * x)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
    _ = r⁻¹ ^ (N + 1) := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hη 0).congr_fun
    (fun _ ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun _ ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi)

private lemma differentiableAt_prod_Gamma {a : Multiset ℂ} {s : ℂ}
    (hs : ∀ z ∈ a, -z.re < s.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (a.map fun z ↦ Gamma (w + z)).prod) s := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a' ih =>
    have hz := hs z (Multiset.mem_cons_self z a')
    have hg : DifferentiableAt ℂ (fun w : ℂ ↦ Gamma (w + z)) s :=
      (differentiableAt_Gamma (s + z) fun m hm ↦ by
        have hre : (s + z).re = -(m : ℝ) := by simpa using congrArg re hm
        linarith [show 0 < (s + z).re by simp; linarith, Nat.cast_nonneg (α := ℝ) m]).comp s
        (differentiableAt_id.add (differentiableAt_const z))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using
      hg.fun_mul (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))

private lemma continuous_prod_Gamma_vertical {a : Multiset ℂ} {c : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) :
    Continuous fun t : ℝ ↦ (a.map fun z ↦ Gamma ((c : ℂ) + (t : ℂ) * I + z)).prod :=
  continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.comp
    (g := fun w : ℂ ↦ (a.map fun z ↦ Gamma (w + z)).prod)
    (f := fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I)
    (differentiableAt_prod_Gamma fun z hz ↦ by simpa using hc z hz).continuousAt
    (by fun_prop : Continuous fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I).continuousAt

private lemma exists_norm_single_Gamma_le_exp_neg_mul (z : ℂ) {c₁ c₂ δ : ℝ}
    (hc₁ : -z.re < c₁) (hc : c₁ ≤ c₂) (hδ : δ < Real.pi / 2) :
    ∃ M > 0, ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖Gamma ((σ : ℂ) + (t : ℂ) * I + z)‖ ≤ M * Real.exp (-δ * |t|) := by
  let a₀ : ℝ := c₁ + z.re
  let a₁ : ℝ := c₂ + z.re
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; linarith
  have ha₀₁ : a₀ ≤ a₁ := by dsimp only [a₀, a₁]; linarith
  obtain ⟨_, C₂, _, hC₂_pos, hstirl⟩ := exists_vertical_strip_Gamma_bounds a₀ a₁
  have hG_cont : ContinuousOn Real.Gamma (Icc a₀ a₁) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m hm ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha₀₁) hG_cont
  let B₀ : ℝ := Real.Gamma x_max + 1
  have hB₀_pos : 0 < B₀ := add_pos_of_nonneg_of_pos ((norm_nonneg (Gamma (a₀ : ℂ))).trans
    ((norm_Gamma_le_Gamma_re (by simpa using ha₀)).trans (hx_max (left_mem_Icc.mpr ha₀₁))))
    zero_lt_one
  let η : ℝ := Real.pi / 2 - δ
  let N : ℕ := ⌈max 0 (a₁ - 1 / 2)⌉₊
  let C₃ : ℝ := max (B₀ * Real.exp |δ|) (C₂ * (((η / (N + 1 : ℝ))⁻¹) ^ (N + 1)))
  refine ⟨C₃ * Real.exp (|δ| * |z.im|), mul_pos (lt_max_of_lt_left (by positivity))
    (Real.exp_pos _), fun σ hσ t ↦ ?_⟩
  let α : ℝ := σ + z.re
  let β : ℝ := t + z.im
  have hα : α ∈ Icc a₀ a₁ := ⟨by dsimp only [α, a₀]; linarith [hσ.1],
    by dsimp only [α, a₁]; linarith [hσ.2]⟩
  rw [show (σ : ℂ) + (t : ℂ) * I + z = (α : ℂ) + (β : ℂ) * I by
    dsimp only [α, β]; apply Complex.ext <;> simp]
  have hβ_bd : ‖Gamma ((α : ℂ) + (β : ℂ) * I)‖ ≤ C₃ * Real.exp (-δ * |β|) := by
    rcases lt_or_ge (|β|) 1 with hβ1 | hβ1
    · have hnorm_le : ‖Gamma ((α : ℂ) + (β : ℂ) * I)‖ ≤ B₀ := by
        have hre_α : ((α : ℂ) + (β : ℂ) * I).re = α := by simp
        exact (norm_Gamma_le_Gamma_re (by rw [hre_α]; linarith [hα.1])).trans
          (by rw [hre_α]; exact (hx_max hα).trans (lt_add_one _).le)
      have hexp : 1 ≤ Real.exp |δ| * Real.exp (-δ * |β|) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp
          (by nlinarith [neg_abs_le (-δ), abs_nonneg β, abs_neg δ, abs_nonneg δ])
      refine (hnorm_le.trans (le_mul_of_one_le_right hB₀_pos.le hexp)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hrpow : |β| ^ (α - 1 / 2) ≤ |β| ^ (N + 1) := by
        rw [← Real.rpow_natCast |β| (N + 1)]
        refine Real.rpow_le_rpow_of_exponent_le hβ1 ?_
        have hN : a₁ - 1 / 2 ≤ (N : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
        push_cast; linarith [hα.2]
      have hexp_split :
          Real.exp (-Real.pi * |β| / 2) = Real.exp (-η * |β|) * Real.exp (-δ * |β|) := by
        rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
      calc ‖Gamma ((α : ℂ) + (β : ℂ) * I)‖
          ≤ C₂ * |β| ^ (N + 1) * Real.exp (-Real.pi * |β| / 2) :=
            ((hstirl α hα β hβ1).2).trans <| mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow hC₂_pos.le) (Real.exp_pos _).le
        _ = C₂ * (|β| ^ (N + 1) * Real.exp (-η * |β|)) * Real.exp (-δ * |β|) := by
            rw [hexp_split]; ring
        _ ≤ C₃ * Real.exp (-δ * |β|) := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left
              (pow_mul_exp_neg_le N (sub_pos.mpr hδ) (abs_nonneg β)) hC₂_pos.le).trans
                (le_max_right _ _)) (Real.exp_pos _).le
  have hshift : -δ * |β| ≤ |δ| * |z.im| + (-δ * |t|) := by
    have hdiff : (-δ) * (|β| - |t|) ≤ |-δ| * |(|β| - |t|)| := by
      rw [← abs_mul]; exact le_abs_self _
    have habs : |(|β| - |t|)| ≤ |z.im| := by
      simpa [β] using abs_abs_sub_abs_le_abs_sub (t + z.im) t
    have hmul : |-δ| * |(|β| - |t|)| ≤ |δ| * |z.im| := by
      rw [abs_neg]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg δ)
    linarith
  exact hβ_bd.trans <| by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hshift)
      (lt_max_of_lt_left (by positivity)).le

/-- **Uniform vertical-strip exponential decay for finite Gamma products**: for `a ≠ 0`, any
`[c₁, c₂]` with `∀ z ∈ a, -z.re < c₁`, and any `δ < π * a.card / 2`, there exists `M > 0` such
that `‖∏_{z ∈ a} Γ(σ + t i + z)‖ ≤ M * exp(-δ * |t|)` for all `σ ∈ [c₁, c₂]` and `t ∈ ℝ`. -/
theorem exists_norm_prod_Gamma_le_exp_neg_mul {a : Multiset ℂ} (ha : a ≠ 0) {c₁ c₂ δ : ℝ}
    (hc₁ : ∀ z ∈ a, -z.re < c₁) (hc : c₁ ≤ c₂) (hδ : δ < Real.pi * (a.card : ℝ) / 2) :
    ∃ M > 0, ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖(a.map fun z ↦ Gamma ((σ : ℂ) + (t : ℂ) * I + z)).prod‖ ≤ M * Real.exp (-δ * |t|) := by
  induction a using Multiset.induction_on generalizing δ with
  | empty => exact absurd rfl ha
  | cons z a' ih =>
    by_cases ha' : a' = 0
    · subst ha'
      simp only [Multiset.card_cons, Multiset.card_zero, zero_add, Nat.cast_one, mul_one] at hδ
      obtain ⟨M, hM_pos, hM⟩ :=
        exists_norm_single_Gamma_le_exp_neg_mul z (hc₁ z (Multiset.mem_cons_self z 0)) hc hδ
      exact ⟨M, hM_pos, fun σ hσ t ↦ by simpa using hM σ hσ t⟩
    · simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hδ
      let ε : ℝ := (Real.pi * ((a'.card : ℝ) + 1) / 2 - δ) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_norm_single_Gamma_le_exp_neg_mul z
        (hc₁ z (Multiset.mem_cons_self z a')) hc (sub_lt_self _ hε)
      obtain ⟨M₂, hM₂_pos, hM₂⟩ := ih ha'
        (fun w hw ↦ hc₁ w (Multiset.mem_cons_of_mem hw)) (sub_lt_self _ hε)
      refine ⟨M₁ * M₂, mul_pos hM₁_pos hM₂_pos, fun σ hσ t ↦ ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact (mul_le_mul (hM₁ σ hσ t) (hM₂ σ hσ t) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; dsimp only [ε]; ring)

/-- Vertical Bochner integrability of `s ↦ ∏_{z ∈ a} Γ(s + z)` along `Re(s) = c` (`a ≠ 0`). -/
theorem verticalIntegrable_prod_Gamma {a : Multiset ℂ} (ha : a ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) :
    VerticalIntegrable (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod) c := by
  have hcard : (0 : ℝ) < a.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr ha)
  let δ : ℝ := Real.pi * (a.card : ℝ) / 4
  obtain ⟨M, _, hM⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha hc le_rfl
    (by dsimp only [δ]; nlinarith [Real.pi_pos])
  exact ((integrable_exp_neg_mul_abs (by dsimp only [δ]; positivity)).const_mul M).mono'
    (continuous_prod_Gamma_vertical hc).aestronglyMeasurable
    (.of_forall fun t ↦ hM c (left_mem_Icc.mpr le_rfl) t)

private lemma norm_exp_neg_vertical_mul (σ t : ℝ) (u : ℂ) :
    ‖exp (-((σ : ℂ) + (t : ℂ) * I) * u)‖ = Real.exp (-σ * u.re + t * u.im) := by
  rw [norm_exp]; congr 1; simp

private lemma norm_mul_exp_neg_vertical_le {Φ : ℂ} {M δ σ t B R : ℝ} {u : ℂ} (hM : 0 ≤ M)
    (hΦ : ‖Φ‖ ≤ M * Real.exp (-δ * |t|)) (hu_re : -σ * u.re ≤ R) (hu_im : |u.im| ≤ B) :
    ‖Φ * exp (-((σ : ℂ) + (t : ℂ) * I) * u)‖ ≤
      M * Real.exp R * Real.exp (-(δ - B) * |t|) := by
  have him : t * u.im ≤ B * |t| := (le_abs_self _).trans <| by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu_im (abs_nonneg t)
  rw [norm_mul, norm_exp_neg_vertical_mul, Real.exp_add]
  refine (mul_le_mul hΦ (mul_le_mul (Real.exp_le_exp.mpr hu_re) (Real.exp_le_exp.mpr him)
    (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity) (by positivity)).trans_eq ?_
  rw [show M * Real.exp (-δ * |t|) * (Real.exp R * Real.exp (B * |t|)) =
      M * Real.exp R * (Real.exp (-δ * |t|) * Real.exp (B * |t|)) by ring, ← Real.exp_add]
  congr 2; ring

private lemma exists_tail_le_of_exp_decay {C η ε : ℝ} (hC : 0 < C) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → C * Real.exp (-η * |t|) ≤ ε := by
  refine ⟨-Real.log (ε / C) / η, fun t ht ↦ ?_⟩
  have hlog : -η * |t| ≤ Real.log (ε / C) := by have := (div_le_iff₀ hη).mp ht; linarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hC.le).trans_eq
    (by rw [Real.exp_log (div_pos hε hC), mul_div_cancel₀ _ hC.ne'])

/-- Vertical Bochner integrability of `s ↦ (∏_{z ∈ a} Γ(s + z)) * exp(-s * u)` along `Re(s) = c`
for `a ≠ 0`, `∀ z ∈ a, -z.re < c`, and `|u.im| < π * a.card / 2`. -/
theorem verticalIntegrable_steenIntegrand {a : Multiset ℂ} (ha : a ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) {u : ℂ} (hu : |u.im| < Real.pi * (a.card : ℝ) / 2) :
    VerticalIntegrable
      (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)) c := by
  let δ : ℝ := (|u.im| + Real.pi * (a.card : ℝ) / 2) / 2
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha hc le_rfl
    (by dsimp only [δ]; linarith)
  refine ((integrable_exp_neg_mul_abs (by dsimp only [δ]; linarith)).const_mul
    (M * Real.exp (-c * u.re))).mono'
    ((continuous_prod_Gamma_vertical hc).mul (by fun_prop)).aestronglyMeasurable
    (.of_forall fun t ↦ norm_mul_exp_neg_vertical_le hM_pos.le
      (hM c (left_mem_Icc.mpr le_rfl) t) le_rfl le_rfl)

/-- **Cauchy contour-shift invariance for Steen's vertical integral**: any two pole-free
abscissae `c₁, c₂` give the same `verticalLineIntegral` when `a ≠ 0` and
`|u.im| < π * a.card / 2`. -/
theorem verticalLineIntegral_steenIntegrand_eq {a : Multiset ℂ} (ha : a ≠ 0) {c₁ c₂ : ℝ}
    (hc₁ : ∀ z ∈ a, -z.re < c₁) (hc₂ : ∀ z ∈ a, -z.re < c₂) {u : ℂ}
    (hu : |u.im| < Real.pi * (a.card : ℝ) / 2) :
    verticalLineIntegral c₁
        (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)) =
      verticalLineIntegral c₂
        (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)) := by
  let F : ℂ → ℂ := fun s ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)
  obtain ⟨α, hα_min, hα_z⟩ := exists_abscissa_lt fun z hz ↦ lt_min (hc₁ z hz) (hc₂ z hz)
  have h1 : ∀ σ : ℝ, mellinInv σ F 1 = verticalLineIntegral σ F := fun σ ↦ by
    rw [mellinInv_eq_verticalLineIntegral]; exact verticalLineIntegral_congr fun _ ↦ by simp
  rw [← h1 c₁, ← h1 c₂]
  let δ : ℝ := (|u.im| + Real.pi * (a.card : ℝ) / 2) / 2
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha
    (fun z hz ↦ lt_min (hc₁ z hz) (hc₂ z hz)) min_le_max (by dsimp only [δ]; linarith)
  let R_u : ℝ := max (-min c₁ c₂ * u.re) (-max c₁ c₂ * u.re)
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip (b := max c₁ c₂ + 1)
    ⟨hα_min.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt (lt_add_one _)⟩
    ⟨hα_min.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
    zero_lt_one
    (fun s hs ↦ ((differentiableAt_prod_Gamma fun z hz ↦ (hα_z z hz).trans hs.1).fun_mul
      ((differentiableAt_id.neg.mul (differentiableAt_const u)).cexp)).differentiableWithinAt)
    (verticalIntegrable_steenIntegrand ha hc₁ hu)
    (verticalIntegrable_steenIntegrand ha hc₂ hu) fun ε hε ↦ ?_
  obtain ⟨T₀, hT₀⟩ := exists_tail_le_of_exp_decay (mul_pos hM_pos (Real.exp_pos R_u))
    (show 0 < δ - |u.im| by dsimp only [δ]; linarith) hε
  refine ⟨T₀, fun t ht σ hσ ↦ ?_⟩
  have hlin : -σ * u.re ≤ R_u := by
    rcases le_total 0 u.re with hure | hure
    · exact (by nlinarith [hσ.1] : -σ * u.re ≤ -min c₁ c₂ * u.re).trans (le_max_left _ _)
    · exact (by nlinarith [hσ.2] : -σ * u.re ≤ -max c₁ c₂ * u.re).trans (le_max_right _ _)
  exact (norm_mul_exp_neg_vertical_le hM_pos.le (hM σ hσ t) hlin le_rfl).trans (hT₀ t ht)

/-- **Contour-shift independence of `steenLog`**: `steenLog a u` agrees with the vertical line
integral at any `c > max_{z ∈ a}(-z.re)` when `a ≠ 0` and `|u.im| < π * a.card / 2`. -/
theorem steenLog_eq_verticalLineIntegral {a : Multiset ℂ} (ha : a ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) {u : ℂ} (hu : |u.im| < Real.pi * (a.card : ℝ) / 2) :
    steenLog a u = verticalLineIntegral c
      (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u)) :=
  verticalLineIntegral_steenIntegrand_eq ha (fun _ hz ↦ neg_re_lt_steenCutoff hz) hc hu

/-- **Holomorphy of `steenLog`**: for `a ≠ 0`, `steenLog a` is complex-analytic on the open
horizontal strip `{u : ℂ | |u.im| < π * a.card / 2}`. -/
theorem analyticOnNhd_steenLog {a : Multiset ℂ} (ha : a ≠ 0) :
    AnalyticOnNhd ℂ (steenLog a) {u : ℂ | |u.im| < Real.pi * (a.card : ℝ) / 2} := by
  let c₀ : ℝ := steenCutoff a
  intro u₀ hu₀
  have hu₀_lt : |u₀.im| < Real.pi * (a.card : ℝ) / 2 := hu₀
  let δ : ℝ := (|u₀.im| + Real.pi * (a.card : ℝ) / 2) / 2
  let η : ℝ := δ - |u₀.im|
  have hη : 0 < η := by dsimp only [η, δ]; linarith
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha
    (fun _ hz ↦ neg_re_lt_steenCutoff hz) le_rfl (by dsimp only [δ]; linarith)
  let φ : ℂ → ℂ := fun s ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * u₀)
  have hG := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay
    (c := c₀) (M := M * Real.exp (-c₀ * u₀.re)) (θ₀ := η) (φ := φ)
    (((continuous_prod_Gamma_vertical fun _ hz ↦ neg_re_lt_steenCutoff hz).mul
      (by fun_prop)).aestronglyMeasurable)
    fun t ↦ norm_mul_exp_neg_vertical_le hM_pos.le
      (hM c₀ (left_mem_Icc.mpr le_rfl) t) le_rfl le_rfl
  have hG_at : AnalyticAt ℂ (MeasureTheory.holomorphicMellinInv c₀ φ) (exp (u₀ - u₀)) := by
    rw [sub_self, exp_zero]; exact hG 1 ⟨Complex.one_mem_slitPlane, by simpa using hη⟩
  have hE : AnalyticAt ℂ (fun u : ℂ ↦ exp (u - u₀)) u₀ :=
    (analyticAt_id.sub analyticAt_const).cexp
  refine (AnalyticAt.comp (f := fun u : ℂ ↦ exp (u - u₀)) hG_at hE).congr ?_
  filter_upwards [Metric.ball_mem_nhds u₀ (half_pos Real.pi_pos)] with u hu_b
  rw [Metric.mem_ball, dist_eq_norm] at hu_b
  have him := (Complex.abs_im_le_norm (u - u₀)).trans_lt hu_b
  have hlog : Complex.log (exp (u - u₀)) = u - u₀ :=
    log_exp (by linarith [abs_lt.mp him, Real.pi_pos]) (by linarith [abs_lt.mp him, Real.pi_pos])
  dsimp only [Function.comp_apply]
  rw [MeasureTheory.holomorphicMellinInv_apply, hlog, steenLog_apply, verticalLineIntegral_def,
    one_div, smul_eq_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun t ↦ ?_))
  dsimp only [φ, smul_eq_mul, c₀]
  rw [mul_left_comm, ← exp_add]; congr 1; ring_nf

/-- **Arbitrary-order rapid decay of `steenLog` as `Re(u) → +∞`**: for `a ≠ 0`, any
`c > max_{z ∈ a}(-z.re)`, and any `θ < π * a.card / 2`, there exists `M > 0` such that
`‖steenLog a u‖ ≤ M * exp(-c * u.re)` whenever `|u.im| ≤ θ`. -/
theorem exists_norm_steenLog_le_exp_neg_mul {a : Multiset ℂ} (ha : a ≠ 0) {c θ : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) (hθ : θ < Real.pi * (a.card : ℝ) / 2) :
    ∃ M > 0, ∀ u : ℂ, |u.im| ≤ θ → ‖steenLog a u‖ ≤ M * Real.exp (-c * u.re) := by
  have hcard : (0 : ℝ) < a.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr ha)
  let θ' : ℝ := max θ 0
  have hθ'_lt : θ' < Real.pi * (a.card : ℝ) / 2 := max_lt hθ (by positivity)
  let δ : ℝ := (θ' + Real.pi * (a.card : ℝ) / 2) / 2
  let η : ℝ := δ - θ'
  have hη : 0 < η := by dsimp only [η, δ]; linarith
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha hc le_rfl
    (by dsimp only [δ]; linarith)
  let I_η : ℝ := ∫ t : ℝ, Real.exp (-η * |t|)
  have hI_nn : 0 ≤ I_η := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨(2 * Real.pi)⁻¹ * M₀ * I_η + 1, by positivity, fun u hu ↦ ?_⟩
  have hu_θ' : |u.im| ≤ θ' := hu.trans (le_max_left _ _)
  have hu_lt : |u.im| < Real.pi * (a.card : ℝ) / 2 := hu_θ'.trans_lt hθ'_lt
  have hpi_norm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [steenLog_eq_verticalLineIntegral ha hc hu_lt, verticalLineIntegral_def, norm_mul, hpi_norm]
  have hint_le : (∫ t : ℝ,
      ‖(a.map fun z ↦ Gamma ((c : ℂ) + (t : ℂ) * I + z)).prod *
        exp (-((c : ℂ) + (t : ℂ) * I) * u)‖) ≤ M₀ * Real.exp (-c * u.re) * I_η := by
    rw [← integral_const_mul]
    exact integral_mono (verticalIntegrable_steenIntegrand ha hc hu_lt).norm
      ((integrable_exp_neg_mul_abs hη).const_mul _) fun t ↦
      norm_mul_exp_neg_vertical_le hM₀_pos.le (hM₀ c (left_mem_Icc.mpr le_rfl) t) le_rfl hu_θ'
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_le)
    (by positivity)).trans (by have := Real.exp_pos (-c * u.re); nlinarith)

/-! ### Functional identities: parameter shift and Legendre duplication -/

/-- **Complex parameter-shift equivariance of `steenLog`**: shifting every parameter in `a ≠ 0`
by `δ ∈ ℂ` multiplies `steenLog` by `exp (δ * u)` on `{u : ℂ | |u.im| < π * a.card / 2}`. -/
theorem steenLog_map_add {a : Multiset ℂ} (ha : a ≠ 0) (δ : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (a.card : ℝ) / 2) :
    steenLog (a.map (· + δ)) u = exp (δ * u) * steenLog a u := by
  let a' : Multiset ℂ := a.map (· + δ)
  let c : ℝ := steenCutoff a'
  let c₁ : ℝ := c + δ.re
  have hc₁ : ∀ z ∈ a, -z.re < c₁ := fun z hz ↦ by
    have hlt := neg_re_lt_steenCutoff (Multiset.mem_map_of_mem (· + δ) hz)
    simp only [add_re] at hlt; dsimp only [c₁, c]; linarith
  let g : ℝ → ℂ := fun t' ↦
    (a.map fun z ↦ Gamma ((c₁ : ℂ) + (t' : ℂ) * I + z)).prod *
      exp (-((c₁ : ℂ) + (t' : ℂ) * I) * u)
  have hcongr : ∀ y : ℝ,
      (a'.map fun z ↦ Gamma ((c : ℂ) + (y : ℂ) * I + z)).prod *
        exp (-((c : ℂ) + (y : ℂ) * I) * u) = exp (δ * u) * g (y + δ.im) := fun y ↦ by
    have hshift : (c : ℂ) + (y : ℂ) * I + δ = (c₁ : ℂ) + ((y + δ.im : ℝ) : ℂ) * I := by
      dsimp only [c₁]; apply Complex.ext <;> simp
    have hmap : (a'.map fun z ↦ Gamma ((c : ℂ) + (y : ℂ) * I + z)) =
        a.map fun z ↦ Gamma ((c₁ : ℂ) + ((y + δ.im : ℝ) : ℂ) * I + z) := by
      dsimp only [a']; rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ ↦ by
        dsimp only [Function.comp_apply]; rw [← hshift]; ring_nf
    have hexp : exp (-((c : ℂ) + (y : ℂ) * I) * u) =
        exp (δ * u) * exp (-((c₁ : ℂ) + ((y + δ.im : ℝ) : ℂ) * I) * u) := by
      rw [← exp_add, ← hshift]; congr 1; ring
    dsimp only [g]; rw [hmap, hexp]; ring
  rw [steenLog_apply, verticalLineIntegral_def, steenLog_eq_verticalLineIntegral ha hc₁ hu,
    verticalLineIntegral_def]
  change (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ,
      (a'.map fun z ↦ Gamma ((c : ℂ) + (y : ℂ) * I + z)).prod *
        exp (-((c : ℂ) + (y : ℂ) * I) * u)) =
    exp (δ * u) * ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, g y)
  rw [integral_congr_ae (.of_forall hcongr), integral_const_mul,
    integral_add_right_eq_self g δ.im]
  ring

private lemma prod_Gamma_add_map_add_half (b : Multiset ℂ) (s : ℂ) :
    ((b + b.map (· + 1 / 2)).map fun z ↦ Gamma (s + z)).prod =
      (2 * (Real.sqrt Real.pi : ℂ)) ^ b.card * (2 : ℂ) ^ (-2 * b.sum) *
        exp (-(2 * s) * ((b.card : ℂ) * (Real.log 2 : ℂ))) *
        ((b.map (2 * ·)).map fun z ↦ Gamma (2 * s + z)).prod := by
  have hlog2 : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 :=
    Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)
  induction b using Multiset.induction_on with
  | empty => simp
  | cons z b' ih =>
    rw [Multiset.map_add, Multiset.prod_add] at ih ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
    have hs_pow : (2 : ℂ) ^ (-(2 * s)) = exp (-(2 * s) * (Real.log 2 : ℂ)) := by
      rw [cpow_def_of_ne_zero two_ne_zero, hlog2, mul_comm]
    have hleg : Gamma (s + z) * Gamma (s + (z + 1 / 2)) =
        (2 * (Real.sqrt Real.pi : ℂ)) * (2 : ℂ) ^ (-2 * z) *
          exp (-(2 * s) * (Real.log 2 : ℂ)) * Gamma (2 * s + 2 * z) := by
      rw [← add_assoc s z (1 / 2), Gamma_mul_Gamma_add_half (s + z),
        show (1 : ℂ) - 2 * (s + z) = (1 : ℂ) + (-2 * z) + (-(2 * s)) by ring,
        cpow_add _ _ two_ne_zero, cpow_add _ _ two_ne_zero, cpow_one, hs_pow,
        show 2 * (s + z) = 2 * s + 2 * z by ring]
      ring
    have hsum_pow : (2 : ℂ) ^ (-2 * (z + b'.sum)) =
        (2 : ℂ) ^ (-2 * z) * (2 : ℂ) ^ (-2 * b'.sum) := by
      rw [show -2 * (z + b'.sum) = -2 * z + (-2 * b'.sum) by ring, cpow_add _ _ two_ne_zero]
    have hexp_card : exp (-(2 * s) * (((b'.card + 1 : ℕ) : ℂ) * (Real.log 2 : ℂ))) =
        exp (-(2 * s) * (Real.log 2 : ℂ)) *
          exp (-(2 * s) * ((b'.card : ℂ) * (Real.log 2 : ℂ))) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [mul_mul_mul_comm, hleg, ih, pow_succ, hsum_pow, hexp_card]; ring

/-- **Legendre duplication reduction for `steenLog`**: for `b ≠ 0` and
`|u.im| < π * b.card / 2`, `steenLog (b + b.map (· + 1/2)) (2 * u)` reduces to
`steenLog (b.map (2 * ·)) (u + b.card * log 2)`. -/
theorem steenLog_add_map_add_half {b : Multiset ℂ} (hb : b ≠ 0) {u : ℂ}
    (hu : |u.im| < Real.pi * (b.card : ℝ) / 2) :
    steenLog (b + b.map (· + 1 / 2)) (2 * u) =
      (2 : ℂ)⁻¹ * (2 * (Real.sqrt Real.pi : ℂ)) ^ b.card * (2 : ℂ) ^ (-2 * b.sum) *
        steenLog (b.map (2 * ·)) (u + (b.card : ℂ) * (Real.log 2 : ℂ)) := by
  let a : Multiset ℂ := b + b.map (· + 1 / 2)
  let b₂ : Multiset ℂ := b.map (2 * ·)
  have hb_pos : 0 < b.card := Multiset.card_pos.mpr hb
  have ha_card : a.card = 2 * b.card := by
    dsimp only [a]; rw [Multiset.card_add, Multiset.card_map, two_mul]
  have ha : a ≠ 0 := Multiset.card_pos.mp (by omega)
  have hb₂ : b₂ ≠ 0 :=
    Multiset.card_pos.mp (by dsimp only [b₂]; rw [Multiset.card_map]; exact hb_pos)
  let c : ℝ := steenCutoff b
  have hc_a : ∀ w ∈ a, -w.re < c := fun w hw ↦ by
    rcases Multiset.mem_add.mp hw with hwb | hw_half
    · exact neg_re_lt_steenCutoff hwb
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw_half
      have := neg_re_lt_steenCutoff hz; have : (z + 1 / 2).re = z.re + 1 / 2 := by simp
      linarith
  have hc_b₂ : ∀ w ∈ b₂, -w.re < 2 * c := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    have := neg_re_lt_steenCutoff hz; have : (2 * z).re = 2 * z.re := by simp
    linarith
  have hu2 : |(2 * u).im| < Real.pi * (a.card : ℝ) / 2 := by
    rw [show (2 * u).im = 2 * u.im by simp, abs_mul, abs_of_pos two_pos, ha_card,
      Nat.cast_mul, Nat.cast_ofNat]; linarith
  let u' : ℂ := u + (b.card : ℂ) * (Real.log 2 : ℂ)
  have hu' : |u'.im| < Real.pi * (b₂.card : ℝ) / 2 := by
    have him : u'.im = u.im := by
      dsimp only [u']; rw [add_im, ← ofReal_natCast, ← ofReal_mul, ofReal_im, add_zero]
    dsimp only [b₂]; rw [him, Multiset.card_map]; exact hu
  let C : ℂ := (2 * (Real.sqrt Real.pi : ℂ)) ^ b.card * (2 : ℂ) ^ (-2 * b.sum)
  let G : ℂ → ℂ := fun w ↦ (b₂.map fun z ↦ Gamma (w + z)).prod * exp (-w * u')
  have hint_eq : (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod * exp (-s * (2 * u))) =
      fun s : ℂ ↦ C * G (2 * s) := by
    ext s; dsimp only [a, b₂, C, G, u']
    have hexp : exp (-(2 * s) * ((b.card : ℂ) * (Real.log 2 : ℂ))) * exp (-s * (2 * u)) =
        exp (-(2 * s) * (u + (b.card : ℂ) * (Real.log 2 : ℂ))) := by
      rw [← exp_add]; congr 1; ring
    rw [prod_Gamma_add_map_add_half b s, ← hexp]; ring
  rw [steenLog_eq_verticalLineIntegral ha hc_a hu2, hint_eq, verticalLineIntegral_const_mul,
    show (fun z : ℂ ↦ G (2 * z)) = fun z : ℂ ↦ G ((2 : ℝ) * z) by simp,
    verticalLineIntegral_scale two_pos G, ← steenLog_eq_verticalLineIntegral hb₂ hc_b₂ hu']
  push_cast; ring

/-! ### Principal-branch Steen function, Mellin inversion, and closed-form evaluations -/

/-- Principal-branch Steen Mellin–Barnes function on `ℂ`, totalized to `0` at `w = 0`. -/
noncomputable def steenV (a : Multiset ℂ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else steenLog a (Complex.log w)

/-- Function-level unfolding equation for `Complex.steenV`. -/
theorem steenV_def (a : Multiset ℂ) :
    steenV a = fun w ↦ if w = 0 then 0 else steenLog a (Complex.log w) := by rfl

/-- Pointwise evaluation equation for `Complex.steenV`. -/
theorem steenV_apply (a : Multiset ℂ) (w : ℂ) :
    steenV a w = if w = 0 then 0 else steenLog a (Complex.log w) := by rfl

/-- `steenV` vanishes at `w = 0`. -/
@[simp]
theorem steenV_zero_right (a : Multiset ℂ) : steenV a 0 = 0 := by simp [steenV_apply]

/-- `steenV` vanishes identically at `a = 0`. -/
@[simp]
theorem steenV_zero_left (w : ℂ) : steenV 0 w = 0 := by
  by_cases hw : w = 0 <;> simp [steenV_apply, hw]

/-- For `w ≠ 0`, `steenV a w = steenLog a (Complex.log w)`. -/
theorem steenV_of_ne_zero (a : Multiset ℂ) {w : ℂ} (hw : w ≠ 0) :
    steenV a w = steenLog a (Complex.log w) := by simp [steenV_apply, hw]

/-- On the fundamental strip `-π < u.im ≤ π`, `steenV a (exp u) = steenLog a u`. -/
theorem steenV_exp (a : Multiset ℂ) {u : ℂ} (hu : -Real.pi < u.im ∧ u.im ≤ Real.pi) :
    steenV a (exp u) = steenLog a u := by
  rw [steenV_of_ne_zero a (exp_ne_zero u), log_exp hu.1 hu.2]

/-- Bridge identifying `steenV a w` with `MeasureTheory.holomorphicMellinInv` along `Re(s) = c`
for `a ≠ 0`, `∀ z ∈ a, -z.re < c`, `w ≠ 0`, and `|w.arg| < π * a.card / 2`. -/
theorem steenV_eq_holomorphicMellinInv {a : Multiset ℂ} (ha : a ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) {w : ℂ} (hw0 : w ≠ 0)
    (hw : |w.arg| < Real.pi * (a.card : ℝ) / 2) :
    steenV a w = MeasureTheory.holomorphicMellinInv c
      (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod) w := by
  rw [steenV_of_ne_zero a hw0,
    steenLog_eq_verticalLineIntegral ha hc (by simpa only [log_im] using hw),
    verticalLineIntegral_def, MeasureTheory.holomorphicMellinInv_apply, one_div, smul_eq_mul]
  exact congrArg _ (integral_congr_ae (.of_forall fun _ ↦ by dsimp only [smul_eq_mul]; ring))

/-- Sectorial complex analyticity of `steenV a` (`a ≠ 0`) on
`{w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < π * a.card / 2}`. -/
theorem analyticOnNhd_steenV {a : Multiset ℂ} (ha : a ≠ 0) :
    AnalyticOnNhd ℂ (steenV a)
      {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < Real.pi * (a.card : ℝ) / 2} := by
  let c₀ : ℝ := steenCutoff a
  let θ₀ : ℝ := Real.pi * (a.card : ℝ) / 2
  have hopen : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ₀} :=
    Metric.isOpen_iff.mpr fun w₀ ⟨hw₀_s, hw₀_arg⟩ ↦ Metric.mem_nhds_iff.mp <|
      (Filter.eventually_mem_set.mpr (Complex.isOpen_slitPlane.mem_nhds hw₀_s)).and
        ((Complex.continuousAt_arg hw₀_s).abs.eventually (Iio_mem_nhds hw₀_arg))
  intro w₀ ⟨hw₀_s, hw₀_arg⟩
  have hw₀_raw : |w₀.arg| < Real.pi * (a.card : ℝ) / 2 := hw₀_arg
  let δ : ℝ := (|w₀.arg| + θ₀) / 2
  obtain ⟨M, _, hM⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha
    (fun _ hz ↦ neg_re_lt_steenCutoff hz) le_rfl (by dsimp only [δ, θ₀]; linarith)
  have hholo := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay
    (c := c₀) (M := M) (θ₀ := δ) (φ := fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod)
    (continuous_prod_Gamma_vertical fun _ hz ↦ neg_re_lt_steenCutoff hz).aestronglyMeasurable
    (fun t ↦ hM c₀ (left_mem_Icc.mpr le_rfl) t)
  refine (hholo w₀ ⟨hw₀_s, by dsimp only [δ, θ₀]; linarith⟩).congr ?_
  filter_upwards [hopen.mem_nhds ⟨hw₀_s, hw₀_arg⟩] with w ⟨hw_s, hw_arg⟩
  exact (steenV_eq_holomorphicMellinInv ha (fun _ hz ↦ neg_re_lt_steenCutoff hz)
    (Complex.slitPlane_ne_zero hw_s) hw_arg).symm

/-- On `x > 0`, `steenV a (x : ℂ)` agrees with `mellinInv c (fun s ↦ ∏_{z ∈ a} Γ(s + z)) x`. -/
theorem steenV_ofReal_eq_mellinInv {a : Multiset ℂ} (ha : a ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ a, -z.re < c) {x : ℝ} (hx : 0 < x) :
    steenV a (x : ℂ) = mellinInv c (fun s : ℂ ↦ (a.map fun z ↦ Gamma (s + z)).prod) x := by
  have hcard : (0 : ℝ) < a.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr ha)
  have harg : |(x : ℂ).arg| < Real.pi * (a.card : ℝ) / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  rw [steenV_eq_holomorphicMellinInv ha hc (ofReal_ne_zero.mpr hx.ne') harg,
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c _ hx]

/-- **Forward Mellin transform of `steenV` (`HasMellin`)**: for `a ≠ 0` and
`∀ z ∈ a, -z.re < s.re`, `x ↦ steenV a (x : ℂ)` has Mellin transform `∏_{z ∈ a} Γ(s + z)`. -/
theorem hasMellin_steenV {a : Multiset ℂ} (ha : a ≠ 0) {s : ℂ}
    (hs : ∀ z ∈ a, -z.re < s.re) :
    HasMellin (fun x : ℝ ↦ steenV a (x : ℂ)) s ((a.map fun z ↦ Gamma (s + z)).prod) := by
  obtain ⟨α, hα_s, hα_z⟩ := exists_abscissa_lt hs
  have hc_mem : s.re ∈ Ioo α (s.re + 1) := ⟨hα_s, lt_add_one _⟩
  let φ : ℂ → ℂ := fun w ↦ (a.map fun z ↦ Gamma (w + z)).prod
  have hcard : (0 : ℝ) < a.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr ha)
  let δ : ℝ := Real.pi * (a.card : ℝ) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hmellin : HasMellin (mellinInv s.re φ) s (φ s) := by
    refine MeasureTheory.hasMellin_mellinInv_of_strip hc_mem hc_mem.1 hc_mem.2
      (fun w hw ↦
        (differentiableAt_prod_Gamma fun z hz ↦ (hα_z z hz).trans hw.1).differentiableWithinAt)
      (fun σ hσ ↦ verticalIntegrable_prod_Gamma ha fun z hz ↦ (hα_z z hz).trans hσ.1)
      fun σ₁ σ₂ hσ₁ _ ε hε ↦ ?_
    rcases le_or_gt σ₁ σ₂ with hle | hgt
    · obtain ⟨M, hM_pos, hM⟩ := exists_norm_prod_Gamma_le_exp_neg_mul (δ := δ) ha
        (fun z hz ↦ (hα_z z hz).trans hσ₁) hle (by dsimp only [δ]; nlinarith [Real.pi_pos])
      obtain ⟨T₀, hT₀⟩ := exists_tail_le_of_exp_decay hM_pos hδ_pos hε
      exact ⟨T₀, fun t ht σ hσ ↦ (hM σ hσ t).trans (hT₀ t ht)⟩
    · exact ⟨0, fun _ _ σ hσ ↦ absurd (hσ.1.trans hσ.2) hgt.not_ge⟩
  have heq_Ioi : EqOn (mellinInv s.re φ) (fun x : ℝ ↦ steenV a (x : ℂ)) (Ioi 0) :=
    fun _ hx ↦ (steenV_ofReal_eq_mellinInv ha hs hx).symm
  refine ⟨hmellin.1.congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact congrArg _ (heq_Ioi hx)
  · change mellin (fun x : ℝ ↦ steenV a (x : ℂ)) s = φ s
    rw [← hmellin.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ congrArg _ (heq_Ioi hx).symm

/-- **Mellin transform evaluation for `steenV`**: for `a ≠ 0` and `∀ z ∈ a, -z.re < s.re`,
`mellin (fun x : ℝ ↦ steenV a (x : ℂ)) s = ∏_{z ∈ a} Γ(s + z)`. -/
theorem mellin_steenV {a : Multiset ℂ} (ha : a ≠ 0) {s : ℂ}
    (hs : ∀ z ∈ a, -z.re < s.re) :
    mellin (fun x : ℝ ↦ steenV a (x : ℂ)) s = (a.map fun z ↦ Gamma (s + z)).prod :=
  (hasMellin_steenV ha hs).2

/-- Cahen–Mellin singleton evaluation: `steenLog {0} u = exp (-exp u)` for `|u.im| < π / 2`. -/
theorem steenLog_singleton_zero {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    steenLog {0} u = exp (-exp u) := by
  let U : Set ℂ := {w : ℂ | |w.im| < Real.pi / 2}
  have hreal : ∀ x : ℝ, steenLog {0} (x : ℂ) = exp (-exp (x : ℂ)) := fun x ↦ by
    have him : -Real.pi < (x : ℂ).im ∧ (x : ℂ).im ≤ Real.pi := by
      simp [neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le]
    rw [← steenV_exp {0} him, (ofReal_exp x).symm,
      steenV_ofReal_eq_mellinInv (Multiset.singleton_ne_zero 0)
        (c := 1) (fun z hz ↦ by simp [Multiset.mem_singleton.mp hz]) (Real.exp_pos x),
      show (fun s : ℂ ↦ (({0} : Multiset ℂ).map fun z ↦ Gamma (s + z)).prod) = Gamma by ext; simp,
      mellinInv_Gamma zero_lt_one (Real.exp_pos x), ← ofReal_neg, ofReal_exp]
  have hf : AnalyticOnNhd ℂ (steenLog {0}) U := by
    simpa [U] using analyticOnNhd_steenLog (Multiset.singleton_ne_zero (0 : ℂ))
  have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ exp (-exp w)) U := fun _ _ ↦
    ((analyticAt_id.cexp).neg).cexp
  have hconn : IsPreconnected U := by
    rw [show U = Complex.imCLM ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) by ext; simp [U, abs_lt]]
    exact ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), steenLog {0} w = exp (-exp w) := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun _ ↦ ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))⟩
    intro h_not
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually h_not)
    exact hN N le_rfl (hreal _)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconn
    (by simp [U, div_pos Real.pi_pos two_pos]) hfreq hu

/-- Closed-form evaluation of `steenV` for `a = {0}` on `0 < w.re`: `steenV {0} w = exp (-w)`. -/
theorem steenV_singleton_zero {w : ℂ} (hw : 0 < w.re) :
    steenV {0} w = exp (-w) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [steenV_of_ne_zero {0} hw0, steenLog_singleton_zero (by simpa only [log_im] using harg),
    exp_log hw0]

/-- Duplicated singleton evaluation: `steenLog {0, 1 / 2} u = √π * exp (-2 * exp (u / 2))` for
`|u.im| < π`. -/
theorem steenLog_pair_zero_half {u : ℂ} (hu : |u.im| < Real.pi) :
    steenLog ({0, 1 / 2} : Multiset ℂ) u =
      (Real.sqrt Real.pi : ℂ) * exp (-2 * exp (u / 2)) := by
  have hpair : ({0, 1 / 2} : Multiset ℂ) =
      ({0} : Multiset ℂ) + ({0} : Multiset ℂ).map (· + 1 / 2) := by simp
  have hu2 : |(u / 2).im| < Real.pi * ((({0} : Multiset ℂ).card : ℝ)) / 2 := by
    simp only [div_ofNat_im, abs_div, Nat.abs_ofNat, Multiset.card_singleton, Nat.cast_one,
      mul_one]; linarith
  rw [hpair, show u = 2 * (u / 2) by ring,
    steenLog_add_map_add_half (Multiset.singleton_ne_zero 0) hu2]
  simp only [Multiset.card_singleton, pow_one, Multiset.sum_singleton, mul_zero, cpow_zero,
    mul_one, Multiset.map_singleton, Nat.cast_one, one_mul]
  have hshift_im : |(u / 2 + (Real.log 2 : ℂ)).im| < Real.pi / 2 := by
    rw [add_im, ofReal_im, add_zero, div_ofNat_im, abs_div, Nat.abs_ofNat]; linarith
  rw [steenLog_singleton_zero hshift_im, exp_add,
    show exp ((Real.log 2 : ℝ) : ℂ) = 2 by rw [← ofReal_exp, Real.exp_log two_pos, ofReal_ofNat]]
  ring_nf

end Complex
