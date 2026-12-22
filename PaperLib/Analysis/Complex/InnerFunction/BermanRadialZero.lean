module

public import PaperLib.Analysis.Complex.InnerFunction.BoundaryExtension
public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Blaschke Products with Prescribed Radial Zero Sets from Atomic Poisson Potentials

This module proves the Blaschke product construction underlying Berman's characterization of
radial zero sets of inner functions under standard Lean axioms.

Given a subset $E \subseteq \mathbb{S}^1$ expressed simultaneously as a countable union
$E = \bigcup_{n} F_n$ of closed sets and a decreasing intersection $E = \bigcap_{n} U_n$
with positive separation $\delta_n > 0$ between $F_n$ and $U_n^c$, together with an atomic
sub-probability measure on each nonempty $F_n$ whose Poisson potential blows up uniformly on
$F_n$ as $r \to 1^-$, we construct a Blaschke element $B_0 \in H^\infty_b(B(0, 1))$ that
extends analytically across $\mathbb{S}^1 \setminus \overline{E}$ and has finite radial limit
$0$ at $\zeta \in \mathbb{S}^1$ if and only if $\zeta \in E$.

## Main declarations

- `PaperLib.Complex.exists_blaschke_radial_zero_of_atomic_potentials`: existence of a Blaschke
  element with prescribed radial zero set $E$ and analytic continuation across
  $\mathbb{S}^1 \setminus \overline{E}$.
-/

public section

open Filter Function Metric Set Topology Complex
open scoped ComplexConjugate

namespace PaperLib.Complex

/-! ### Elementary disk-geometry and exponential bounds -/

private lemma hasSum_half_pow_succ : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have h0 := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := h0.mul_right (1 / 2 : ℝ)
  convert h1 using 1
  · ext k; ring
  · norm_num

private lemma norm_circle_sub_le_two_mul (ζ ξ : Circle) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(ζ : ℂ) - (ξ : ℂ)‖ ≤ 2 * ‖(ζ : ℂ) - (t : ℂ) * (ξ : ℂ)‖ := by
  have h1 : 1 - t ≤ ‖(ζ : ℂ) - (t : ℂ) * (ξ : ℂ)‖ := by
    have h := norm_sub_norm_le (ζ : ℂ) ((t : ℂ) * (ξ : ℂ))
    simp only [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, mul_one] at h
    exact h
  have h2 : ‖(t : ℂ) * (ξ : ℂ) - (ξ : ℂ)‖ = 1 - t := by
    have hEq : (t : ℂ) * (ξ : ℂ) - (ξ : ℂ) = ((t - 1 : ℝ) : ℂ) * (ξ : ℂ) := by
      push_cast; ring
    rw [hEq, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub]
  calc ‖(ζ : ℂ) - (ξ : ℂ)‖
      ≤ ‖(ζ : ℂ) - (t : ℂ) * (ξ : ℂ)‖ + ‖(t : ℂ) * (ξ : ℂ) - (ξ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(ζ : ℂ) - (t : ℂ) * (ξ : ℂ)‖ + (1 - t) := by rw [h2]
    _ ≤ 2 * ‖(ζ : ℂ) - (t : ℂ) * (ξ : ℂ)‖ := by linarith

private lemma norm_one_sub_conj_mul_circle (ξ ζ : Circle) (s r : ℝ) :
    ‖1 - starRingEnd ℂ ((s : ℂ) * (ξ : ℂ)) * ((r : ℂ) * (ζ : ℂ))‖ =
      ‖(ξ : ℂ) - ((s * r : ℝ) : ℂ) * (ζ : ℂ)‖ := by
  have hξ : (ξ : ℂ) * starRingEnd ℂ (ξ : ℂ) = 1 := by
    rw [mul_comm, Complex.conj_mul', Circle.norm_coe]
    norm_num
  have hEq : (ξ : ℂ) * (1 - starRingEnd ℂ ((s : ℂ) * (ξ : ℂ)) * ((r : ℂ) * (ζ : ℂ))) =
      (ξ : ℂ) - ((s * r : ℝ) : ℂ) * (ζ : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, mul_sub, mul_one]
    have : (ξ : ℂ) * ((s : ℂ) * starRingEnd ℂ (ξ : ℂ) * ((r : ℂ) * (ζ : ℂ))) =
        ((s : ℂ) * (r : ℂ)) * ((ξ : ℂ) * starRingEnd ℂ (ξ : ℂ)) * (ζ : ℂ) := by ring
    rw [this, hξ, mul_one]
    push_cast
    ring
  calc ‖1 - starRingEnd ℂ ((s : ℂ) * (ξ : ℂ)) * ((r : ℂ) * (ζ : ℂ))‖
      = ‖(ξ : ℂ)‖ * ‖1 - starRingEnd ℂ ((s : ℂ) * (ξ : ℂ)) * ((r : ℂ) * (ζ : ℂ))‖ := by
        rw [Circle.norm_coe, one_mul]
    _ = ‖(ξ : ℂ) * (1 - starRingEnd ℂ ((s : ℂ) * (ξ : ℂ)) * ((r : ℂ) * (ζ : ℂ)))‖ := by
        rw [norm_mul]
    _ = ‖(ξ : ℂ) - ((s * r : ℝ) : ℂ) * (ζ : ℂ)‖ := by rw [hEq]

private lemma norm_circle_sub_mul_le_two_mul (ξ ζ : Circle) {r h : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hh0 : 0 ≤ h) (hhr : h ≤ 1 - r) :
    ‖(ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ)‖ ≤ 2 * ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ := by
  have h1 : 1 - r ≤ ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ := by
    have h' := norm_sub_norm_le (ξ : ℂ) ((r : ℂ) * (ζ : ℂ))
    simp only [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_one] at h'
    exact h'
  have hEq : (ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ) =
      ((ξ : ℂ) - (r : ℂ) * (ζ : ℂ)) + ((h * r : ℝ) : ℂ) * (ζ : ℂ) := by
    push_cast; ring
  have h2 : ‖((h * r : ℝ) : ℂ) * (ζ : ℂ)‖ = h * r := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (mul_nonneg hh0 hr0)]
  have hhr' : h * r ≤ 1 - r := by nlinarith
  calc ‖(ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ)‖
      = ‖((ξ : ℂ) - (r : ℂ) * (ζ : ℂ)) + ((h * r : ℝ) : ℂ) * (ζ : ℂ)‖ := by rw [hEq]
    _ ≤ ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ + ‖((h * r : ℝ) : ℂ) * (ζ : ℂ)‖ := norm_add_le _ _
    _ = ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ + h * r := by rw [h2]
    _ ≤ 2 * ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ := by linarith

private lemma le_exp_neg_one_sub_sq_div_two {x : ℝ} :
    x ≤ Real.exp (-(1 - x ^ 2) / 2) := by
  have hsq : x ^ 2 ≤ (Real.exp (-(1 - x ^ 2) / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    have h1 := Real.add_one_le_exp (x ^ 2 - 1)
    have h2 : (2 : ℕ) * (-(1 - x ^ 2) / 2) = x ^ 2 - 1 := by push_cast; ring
    rw [h2]
    linarith
  nlinarith [Real.exp_pos (-(1 - x ^ 2) / 2)]

private lemma one_sub_sq_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ 1 - r ^ 2 := by
  nlinarith

private lemma one_sub_sq_le_two_mul {r : ℝ} (hr1 : r ≤ 1) : 1 - r ^ 2 ≤ 2 * (1 - r) := by
  nlinarith

private lemma half_le_of_one_sub_sq_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx : 1 - x ^ 2 ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ x := by
  nlinarith

private lemma tprod_le_finset_prod_of_mem_Icc {ι : Type*} {f : ι → ℝ} (hm : Multipliable f)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (s : Finset ι) :
    ∏' i : ι, f i ≤ ∏ i ∈ s, f i := by
  classical
  refine le_of_tendsto hm.hasProd ?_
  filter_upwards [Filter.eventually_ge_atTop s] with t hst
  rw [← Finset.prod_sdiff hst]
  have h1 : ∏ i ∈ t \ s, f i ≤ 1 := by
    simpa [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun i _ ↦ hf0 i) (fun i _ ↦ hf1 i)
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i _ ↦ hf0 i)
  nlinarith

private lemma one_sub_pseudoHyperbolicExpr_sq_ge_of_le (ξ ζ : Circle) {r h : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hh0 : 0 < h) (hh2 : h ≤ 1 / 2) (hhr : h ≤ 1 - r) :
    (h / 4) * ((1 - r ^ 2) / ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) ≤
      1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (((1 - h : ℝ) : ℂ) * (ξ : ℂ)) ^ 2 := by
  have hw : ‖(r : ℂ) * (ζ : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
  have ha : ‖((1 - h : ℝ) : ℂ) * (ξ : ℂ)‖ = 1 - h := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
  rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq (by rw [hw]; exact hr1) (by rw [ha]; linarith),
    hw, ha, norm_one_sub_conj_mul_circle]
  have hden_pos' : 0 < ‖(ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ)‖ := by
    have h' := norm_sub_norm_le (ξ : ℂ) ((((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ))
    simp only [Circle.norm_coe, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith : 0 ≤ (1 - h) * r), mul_one] at h'
    nlinarith
  have hden_le : ‖(ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ)‖ ^ 2 ≤
      4 * ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2 := by
    have h2 := norm_circle_sub_mul_le_two_mul ξ ζ hr0 hr1.le hh0.le hhr
    nlinarith [norm_nonneg ((ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ))]
  have hnum_ge : (1 - r ^ 2) * h ≤ (1 - r ^ 2) * (1 - (1 - h) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have hfrac : (h / 4) * ((1 - r ^ 2) / ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) =
      ((1 - r ^ 2) * h) / (4 * ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by ring
  rw [hfrac]
  exact (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans
    (div_le_div_of_nonneg_left (by nlinarith) (pow_pos hden_pos' 2) hden_le)

private lemma one_sub_pseudoHyperbolicExpr_sq_le_of_sep (ξ ζ : Circle) {r h d : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hd0 : 0 < d)
    (hd : d ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖) :
    1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (((1 - h : ℝ) : ℂ) * (ξ : ℂ)) ^ 2 ≤
      8 * (1 - r ^ 2) * (h / d ^ 2) := by
  have hw : ‖(r : ℂ) * (ζ : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
  have ha : ‖((1 - h : ℝ) : ℂ) * (ξ : ℂ)‖ = 1 - h := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
  rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq (by rw [hw]; exact hr1) (by rw [ha]; linarith),
    hw, ha, norm_one_sub_conj_mul_circle]
  have hden_ge : d / 2 ≤ ‖(ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ)‖ := by
    have h2 := norm_circle_sub_le_two_mul ξ ζ (t := (1 - h) * r) (by nlinarith) (by nlinarith)
    linarith
  have hden_sq : d ^ 2 / 4 ≤ ‖(ξ : ℂ) - (((1 - h) * r : ℝ) : ℂ) * (ζ : ℂ)‖ ^ 2 := by nlinarith
  have hnum_le : (1 - r ^ 2) * (1 - (1 - h) ^ 2) ≤ (1 - r ^ 2) * (2 * h) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have hfrac : 8 * (1 - r ^ 2) * (h / d ^ 2) = ((1 - r ^ 2) * (2 * h)) / (d ^ 2 / 4) := by
    field_simp [hd0.ne']
    ring
  rw [hfrac]
  exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by nlinarith) (by positivity) hden_sq)

/-! ### Compactness, separation, layer data, and nested sigma summability -/

private lemma exists_pos_sep_closed_circle {K : Set Circle} (hK : IsClosed K)
    {ζ : Circle} (hζ : ζ ∉ K) :
    ∃ ε > 0, ∀ ξ ∈ K, ε ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖ := by
  have hKC : IsClosed (((↑) : Circle → ℂ) '' K) :=
    (hK.isCompact.image continuous_subtypeVal).isClosed
  have hζC : (ζ : ℂ) ∉ ((↑) : Circle → ℂ) '' K := by
    rintro ⟨ξ, hξ, hEq⟩
    exact hζ (Subtype.ext hEq ▸ hξ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hKC.isOpen_compl (ζ : ℂ) hζC
  refine ⟨ε, hε, fun ξ hξ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt) ⟨ξ, hξ, rfl⟩

private lemma exists_strictMono_radii {F : Set Circle} {ξ : ℕ → Circle} {m : ℕ → ℝ} {c : ℝ}
    (hpot : ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F,
      M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :
    ∃ R : ℕ → ℝ, (∀ k, R k ∈ Ioo (0 : ℝ) 1) ∧ (∀ k, R k < R (k + 1)) ∧
      Tendsto R atTop (𝓝 1) ∧
      ∀ k, ∀ r ∈ Ico (R k) 1, ∀ ζ ∈ F,
        (2 : ℝ) ^ (2 * k + 6) / c ≤
          ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
  let chooseR : ℕ → {r : ℝ // r ∈ Ioo (0 : ℝ) 1} := fun k ↦
    let h := hpot ((2 : ℝ) ^ (2 * k + 6) / c)
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hchooseR_spec : ∀ k, ∀ r ∈ Ico (chooseR k).val 1, ∀ ζ ∈ F,
      (2 : ℝ) ^ (2 * k + 6) / c ≤
        ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := fun k ↦
    (Classical.choose_spec (hpot ((2 : ℝ) ^ (2 * k + 6) / c))).2
  let R : ℕ → ℝ := Nat.rec (chooseR 0).val (fun k prev ↦ max ((1 + prev) / 2) (chooseR (k + 1)).val)
  have hR_mem : ∀ k, R k ∈ Ioo (0 : ℝ) 1 := by
    intro k
    induction k with
    | zero => exact (chooseR 0).property
    | succ k ih =>
      have h1 : (1 + R k) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ih.1], by linarith [ih.2]⟩
      exact ⟨lt_max_of_lt_left h1.1, max_lt h1.2 (chooseR (k + 1)).property.2⟩
  have hR_lt : ∀ k, R k < R (k + 1) := fun k ↦
    lt_of_lt_of_le (by linarith [(hR_mem k).2]) (le_max_left _ _)
  have hR_gap : ∀ k, 1 - R k ≤ (1 / 2 : ℝ) ^ k * (1 - R 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : (1 + R k) / 2 ≤ R (k + 1) := le_max_left _ _
      calc 1 - R (k + 1) ≤ (1 - R k) / 2 := by linarith
        _ ≤ ((1 / 2 : ℝ) ^ k * (1 - R 0)) / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) * (1 - R 0) := by ring
  have hR_tendsto : Tendsto R atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 - R k) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ by linarith [(hR_mem k).2]) hR_gap ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 - R 0)
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub h0
  refine ⟨R, hR_mem, hR_lt, hR_tendsto, fun k r hr ζ hζ ↦ ?_⟩
  cases k with
  | zero => exact hchooseR_spec 0 r hr ζ hζ
  | succ k => exact hchooseR_spec (k + 1) r ⟨(le_max_right _ _).trans hr.1, hr.2⟩ ζ hζ

private lemma exists_finset_range_potential_bound {F : Set Circle} (hF : IsClosed F)
    {ξ : ℕ → Circle} {m : ℕ → ℝ} (hm0 : ∀ j, 0 ≤ m j) (hm_sum : Summable m)
    {a b M : ℝ} (ha0 : 0 < a) (hb1 : b < 1) (hM : 0 < M)
    (hbound : ∀ r ∈ Icc a b, ∀ ζ ∈ F,
      2 * M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :
    ∃ J : ℕ, ∀ r ∈ Icc a b, ∀ ζ ∈ F,
      M ≤ ∑ j ∈ Finset.range J, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
  let S : ℕ → ℝ × Circle → ℝ := fun J p ↦
    ∑ j ∈ Finset.range J, m j * ((1 - p.1 ^ 2) / ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ ^ 2)
  let O : ℕ → Set (ℝ × Circle) := fun J ↦ (Ioo (0 : ℝ) 1 ×ˢ univ) ∩ S J ⁻¹' Ioi M
  have hO_open : ∀ J, IsOpen (O J) := fun J ↦ by
    have hterm : ∀ j, ContinuousOn (fun p : ℝ × Circle ↦
        m j * ((1 - p.1 ^ 2) / ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ ^ 2))
        (Ioo (0 : ℝ) 1 ×ˢ univ) := fun j ↦ by
      refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
      · exact continuousOn_const.sub (continuous_fst.continuousOn.pow 2)
      · exact ((continuousOn_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul
          (continuous_subtypeVal.comp continuous_snd)).continuousOn).norm).pow 2
      · intro p hp
        have hpos : 0 < ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ := by
          have h1 := norm_sub_norm_le (ξ j : ℂ) ((p.1 : ℂ) * (p.2 : ℂ))
          simp only [Circle.norm_coe, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hp.1.1.le, mul_one] at h1
          linarith [hp.1.2]
        exact pow_ne_zero 2 hpos.ne'
    have hcont : ContinuousOn (S J) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
      induction J with
      | zero => simpa [S] using continuousOn_const
      | succ J ih =>
        have hEq : S (J + 1) = fun p ↦ S J p +
            m J * ((1 - p.1 ^ 2) / ‖(ξ J : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ ^ 2) := by
          ext p; simp only [S, Finset.sum_range_succ]
        rw [hEq]
        exact ih.add (hterm J)
    exact hcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) isOpen_Ioi
  have hcover : Icc a b ×ˢ F ⊆ ⋃ J : ℕ, O J := by
    intro p hp
    have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_le hp.1.1, hp.1.2.trans_lt hb1⟩
    have hsum : Summable (fun j ↦
        m j * ((1 - p.1 ^ 2) / ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ ^ 2)) := by
      refine (hm_sum.mul_right (1 / (1 - b) ^ 2)).of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      · exact mul_nonneg (hm0 j)
          (div_nonneg (one_sub_sq_nonneg hp1.1.le hp1.2.le) (sq_nonneg _))
      · have hden : 1 - b ≤ ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ := by
          have h1 := norm_sub_norm_le (ξ j : ℂ) ((p.1 : ℂ) * (p.2 : ℂ))
          simp only [Circle.norm_coe, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hp1.1.le, mul_one] at h1
          linarith [hp.1.2]
        have h1 : (1 - p.1 ^ 2) / ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ ^ 2 ≤ 1 / (1 - b) ^ 2 :=
          (div_le_div_of_nonneg_right (sub_le_self 1 (sq_nonneg p.1)) (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left zero_le_one (pow_pos (by linarith) 2)
              (pow_le_pow_left₀ (by linarith) hden 2))
        exact mul_le_mul_of_nonneg_left h1 (hm0 j)
    have hlt : M < ∑' j, m j * ((1 - p.1 ^ 2) / ‖(ξ j : ℂ) - (p.1 : ℂ) * (p.2 : ℂ)‖ ^ 2) := by
      linarith [hbound p.1 hp.1 p.2 hp.2]
    obtain ⟨J, hJ⟩ := (hsum.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds hlt)).exists
    exact mem_iUnion.mpr ⟨J, ⟨hp1, trivial⟩, hJ⟩
  obtain ⟨s, hs⟩ := (isCompact_Icc.prod hF.isCompact).elim_finite_subcover O hO_open hcover
  refine ⟨s.sup id, fun r hr ζ hζ ↦ ?_⟩
  obtain ⟨J, hJs, hmem⟩ := mem_iUnion₂.mp (hs (show (r, ζ) ∈ Icc a b ×ˢ F from ⟨hr, hζ⟩))
  have hmono : S J (r, ζ) ≤ S (s.sup id) (r, ζ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.le_sup (f := id) hJs))
      fun j _ _ ↦ mul_nonneg (hm0 j)
        (div_nonneg (one_sub_sq_nonneg (ha0.trans_le hr.1).le (hr.2.trans_lt hb1).le)
          (sq_nonneg _))
  exact le_of_lt (lt_of_lt_of_le hmem.2 hmono)

private lemma exists_slice_params {J : ℕ} {m : ℕ → ℝ} (hm0 : ∀ j, 0 ≤ m j)
    {c Rnext : ℝ} (hc : 0 < c) (hR : Rnext < 1) (k : ℕ) :
    ∃ (h : ℝ) (N : Fin J → ℕ),
      0 < h ∧ h ≤ 1 - Rnext ∧ h ≤ 1 / 2 ∧
      ∀ j : Fin J,
        (1 / 2 : ℝ) * c * (1 / 2 : ℝ) ^ (k + 1) * m j.val ≤ (N j : ℝ) * h ∧
        (N j : ℝ) * h ≤ c * (1 / 2 : ℝ) ^ (k + 1) * m j.val := by
  let bound : Fin J → ℝ := fun j ↦
    if 0 < m j.val then c * (1 / 2 : ℝ) ^ (k + 1) * m j.val else 1
  let s : Finset ℝ := insert (1 - Rnext) (insert (1 / 2 : ℝ) (Finset.univ.image bound))
  let h : ℝ := s.inf' (Finset.insert_nonempty _ _) id
  have hh_pos : 0 < h := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨j, rfl⟩
    · dsimp only [id]; linarith
    · dsimp only [id]; positivity
    · dsimp only [id, bound]; split_ifs <;> positivity
  let N : Fin J → ℕ := fun j ↦
    if 0 < m j.val then Nat.floor (c * (1 / 2 : ℝ) ^ (k + 1) * m j.val / h) else 0
  refine ⟨h, N, hh_pos, Finset.inf'_le id (Finset.mem_insert_self _ _),
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), fun j ↦ ?_⟩
  dsimp only [N]
  split_ifs with hmj
  · have hbound_le : h ≤ c * (1 / 2 : ℝ) ^ (k + 1) * m j.val := by
      have hmem : bound j ∈ s :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      simpa [bound, hmj] using Finset.inf'_le id hmem
    set A := c * (1 / 2 : ℝ) ^ (k + 1) * m j.val
    have hq_ge : 1 ≤ (Nat.floor (A / h) : ℝ) := by
      have h1 : 1 ≤ Nat.floor (A / h) :=
        Nat.le_floor (by exact_mod_cast (one_le_div hh_pos).mpr hbound_le)
      exact_mod_cast h1
    have hq_le : (Nat.floor (A / h) : ℝ) ≤ A / h := Nat.floor_le (by positivity)
    have hq_lt : A / h < (Nat.floor (A / h) : ℝ) + 1 := Nat.lt_floor_add_one (A / h)
    exact ⟨by have := (div_le_iff₀ hh_pos).mp (by linarith : A / h ≤ 2 * (Nat.floor (A / h) : ℝ))
              linarith,
      (le_div_iff₀ hh_pos).mp hq_le⟩
  · have hmj0 : m j.val = 0 := le_antisymm (not_lt.mp hmj) (hm0 j.val)
    simp [hmj0]

private structure LayerData (F : Set Circle) (c : ℝ) where
  ξ : ℕ → Circle
  m : ℕ → ℝ
  R : ℕ → ℝ
  J : ℕ → ℕ
  h : ℕ → ℝ
  N : ∀ k, Fin (J k) → ℕ
  hξF : ∀ j, ξ j ∈ F
  hm0 : ∀ j, 0 ≤ m j
  hm_sum : Summable m
  hm_le : ∑' j, m j ≤ 1
  hR_mem : ∀ k, R k ∈ Ioo (0 : ℝ) 1
  hR_lt : ∀ k, R k < R (k + 1)
  hR_tendsto : Tendsto R atTop (𝓝 1)
  hJ_spec : ∀ k, ∀ r ∈ Icc (R k) (R (k + 1)), ∀ ζ ∈ F,
    (2 : ℝ) ^ (2 * k + 5) / c ≤
      ∑ j ∈ Finset.range (J k),
        m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)
  hh_pos : ∀ k, 0 < h k
  hh_R : ∀ k, h k ≤ 1 - R (k + 1)
  hh_half : ∀ k, h k ≤ 1 / 2
  hN_lower : ∀ k (j : Fin (J k)),
    (1 / 2 : ℝ) * c * (1 / 2 : ℝ) ^ (k + 1) * m j.val ≤ (N k j : ℝ) * h k
  hN_upper : ∀ k (j : Fin (J k)),
    (N k j : ℝ) * h k ≤ c * (1 / 2 : ℝ) ^ (k + 1) * m j.val

private lemma nonempty_layerData {F : Set Circle} (hF : IsClosed F) {c : ℝ} (hc : 0 < c)
    (hpot : ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
      (∀ j, ξ j ∈ F) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
      ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F,
        M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :
    Nonempty (LayerData F c) := by
  obtain ⟨ξ, m, hξF, hm0, hm_sum, hm_le, hm_pot⟩ := hpot
  obtain ⟨R, hR_mem, hR_lt, hR_tendsto, hR_pot⟩ := exists_strictMono_radii (c := c) hm_pot
  have hJ : ∀ k, ∃ J : ℕ, ∀ r ∈ Icc (R k) (R (k + 1)), ∀ ζ ∈ F,
      (2 : ℝ) ^ (2 * k + 5) / c ≤
        ∑ j ∈ Finset.range J, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) :=
    fun k ↦ by
      refine exists_finset_range_potential_bound hF hm0 hm_sum
        (hR_mem k).1 (hR_mem (k + 1)).2 (div_pos (by positivity) hc) fun r hr ζ hζ ↦ ?_
      have h2 : 2 * ((2 : ℝ) ^ (2 * k + 5) / c) = (2 : ℝ) ^ (2 * k + 6) / c := by ring
      rw [h2]
      exact hR_pot k r ⟨hr.1, hr.2.trans_lt (hR_mem (k + 1)).2⟩ ζ hζ
  choose J hJ_spec using hJ
  have hslice : ∀ k, ∃ (h : ℝ) (N : Fin (J k) → ℕ),
      0 < h ∧ h ≤ 1 - R (k + 1) ∧ h ≤ 1 / 2 ∧
      ∀ j : Fin (J k),
        (1 / 2 : ℝ) * c * (1 / 2 : ℝ) ^ (k + 1) * m j.val ≤ (N j : ℝ) * h ∧
        (N j : ℝ) * h ≤ c * (1 / 2 : ℝ) ^ (k + 1) * m j.val := fun k ↦
    exists_slice_params hm0 hc (hR_mem (k + 1)).2 k
  choose h N hh_pos hh_R hh_half hN_bounds using hslice
  exact ⟨⟨ξ, m, R, J, h, N, hξF, hm0, hm_sum, hm_le, hR_mem, hR_lt, hR_tendsto, hJ_spec,
    hh_pos, hh_R, hh_half, fun k j ↦ (hN_bounds k j).1, fun k j ↦ (hN_bounds k j).2⟩⟩

private lemma LayerData.sum_slice_h_le {F : Set Circle} {c : ℝ} (hc : 0 < c)
    (D : LayerData F c) (k : ℕ) :
    (∑ _ : Σ j : Fin (D.J k), Fin (D.N k j), D.h k) ≤ c * (1 / 2 : ℝ) ^ (k + 1) := by
  calc ∑ _ : Σ j : Fin (D.J k), Fin (D.N k j), D.h k
      = ∑ j : Fin (D.J k), ∑ _ : Fin (D.N k j), D.h k := Fintype.sum_sigma _
    _ = ∑ j : Fin (D.J k), (D.N k j : ℝ) * D.h k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j : Fin (D.J k), c * (1 / 2 : ℝ) ^ (k + 1) * D.m j.val :=
        Finset.sum_le_sum fun j _ ↦ D.hN_upper k j
    _ = c * (1 / 2 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range (D.J k), D.m j := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    _ ≤ c * (1 / 2 : ℝ) ^ (k + 1) * (∑' j, D.m j) :=
        mul_le_mul_of_nonneg_left
          (D.hm_sum.sum_le_tsum (Finset.range (D.J k)) fun j _ ↦ D.hm0 j) (by positivity)
    _ ≤ c * (1 / 2 : ℝ) ^ (k + 1) := mul_le_of_le_one_right (by positivity) D.hm_le

private lemma summable_tsum_sigma_le {α : Type*} {β : α → ℕ → Type*}
    [∀ a k, Fintype (β a k)] {g : (Σ a : α, Σ k : ℕ, β a k) → ℝ} {w : α → ℝ}
    (hg0 : ∀ p, 0 ≤ g p) (hw_sum : Summable w)
    (hslice : ∀ a k, (∑ x : β a k, g ⟨a, k, x⟩) ≤ w a * (1 / 2 : ℝ) ^ (k + 1)) :
    Summable g ∧ ∑' p, g p ≤ ∑' a, w a := by
  have hgeom := hasSum_half_pow_succ
  have hinner : ∀ a, Summable (fun p : Σ k : ℕ, β a k ↦ g ⟨a, p⟩) ∧
      (∑' p : Σ k : ℕ, β a k, g ⟨a, p⟩) ≤ w a := by
    intro a
    have hsum_k : Summable (fun k : ℕ ↦ ∑' x : β a k, g ⟨a, k, x⟩) := by
      refine (hgeom.summable.mul_left (w a)).of_nonneg_of_le
        (fun k ↦ tsum_nonneg fun x ↦ hg0 ⟨a, k, x⟩) fun k ↦ ?_
      rw [tsum_fintype]; exact hslice a k
    have hsum_p : Summable (fun p : Σ k : ℕ, β a k ↦ g ⟨a, p⟩) :=
      (summable_sigma_of_nonneg (fun p ↦ hg0 ⟨a, p⟩)).mpr
        ⟨fun k ↦ (hasSum_fintype _).summable, hsum_k⟩
    refine ⟨hsum_p, ?_⟩
    rw [hsum_p.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
    calc ∑' k : ℕ, ∑' x : β a k, g ⟨a, k, x⟩
        ≤ ∑' k : ℕ, w a * (1 / 2 : ℝ) ^ (k + 1) :=
          hsum_k.tsum_le_tsum (fun k ↦ by rw [tsum_fintype]; exact hslice a k)
            (hgeom.summable.mul_left (w a))
      _ = w a * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_mul_left
      _ = w a := by rw [hgeom.tsum_eq, mul_one]
  have houter_sum : Summable (fun a : α ↦ ∑' p : Σ k : ℕ, β a k, g ⟨a, p⟩) :=
    hw_sum.of_nonneg_of_le (fun a ↦ tsum_nonneg fun p ↦ hg0 ⟨a, p⟩) (fun a ↦ (hinner a).2)
  have hsum_all : Summable g :=
    (summable_sigma_of_nonneg hg0).mpr ⟨fun a ↦ (hinner a).1, houter_sum⟩
  refine ⟨hsum_all, ?_⟩
  rw [hsum_all.tsum_sigma' (fun a ↦ (hinner a).1)]
  exact houter_sum.tsum_le_tsum (fun a ↦ (hinner a).2) hw_sum

/-! ### Modular proof of the three Blaschke properties from layer data -/

private abbrev LayerZeroIdx {α : Type*} {F : α → Set Circle} {c : α → ℝ}
    (D : ∀ a, LayerData (F a) (c a)) : Type _ :=
  Σ (a : α) (k : ℕ), Σ j : Fin ((D a).J k), Fin ((D a).N k j)

private def layerZero {α : Type*} {F : α → Set Circle} {c : α → ℝ}
    (D : ∀ a, LayerData (F a) (c a)) (p : LayerZeroIdx D) : ℂ :=
  ((1 - (D p.1).h p.2.1 : ℝ) : ℂ) * ((D p.1).ξ p.2.2.1.val : ℂ)

private lemma norm_layerZero {α : Type*} {F : α → Set Circle} {c : α → ℝ}
    (D : ∀ a, LayerData (F a) (c a)) (p : LayerZeroIdx D) :
    ‖layerZero D p‖ = 1 - (D p.1).h p.2.1 := by
  have hh1 := (D p.1).hh_half p.2.1
  rw [layerZero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Circle.norm_coe, mul_one]

private lemma isBlaschkeSeq_layerZero {α : Type*} {F : α → Set Circle} {c : α → ℝ}
    (hc : ∀ a, 0 < c a) (hc_sum : Summable c) (D : ∀ a, LayerData (F a) (c a)) :
    IsBlaschkeSeq (layerZero D) := by
  rw [isBlaschkeSeq_iff]
  refine ⟨fun p ↦ by rw [mem_ball_zero_iff, norm_layerZero]; linarith [(D p.1).hh_pos p.2.1], ?_⟩
  exact (summable_tsum_sigma_le (α := α)
    (β := fun a k ↦ Σ j : Fin ((D a).J k), Fin ((D a).N k j))
    (g := fun p ↦ 1 - ‖layerZero D p‖) (w := c)
    (fun p ↦ by rw [norm_layerZero]; linarith [(D p.1).hh_pos p.2.1]) hc_sum
    (fun a k ↦ by
      convert (D a).sum_slice_h_le (hc a) k using 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [norm_layerZero]; ring)).1

private lemma hasFiniteRadialLimitAt_zero_layerZero {α : Type*} {F : α → Set Circle} {c : α → ℝ}
    (hc : ∀ a, 0 < c a) (D : ∀ a, LayerData (F a) (c a)) (hz : IsBlaschkeSeq (layerZero D))
    (a : α) {ζ : Circle} (hζF : ζ ∈ F a) :
    HasFiniteRadialLimitAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).val) (ζ : ℂ) 0 := by
  rw [hasFiniteRadialLimitAt_iff, Metric.tendsto_nhds]
  intro ε hε
  have hexp_tendsto : Tendsto (fun K : ℕ ↦ Real.exp (-((2 : ℝ) ^ K))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  obtain ⟨K, hK⟩ := (hexp_tendsto.eventually (gt_mem_nhds hε)).exists
  filter_upwards [Ioo_mem_nhdsLT ((D a).hR_mem K).2] with r hr
  have hr0 : 0 < r := ((D a).hR_mem K).1.trans hr.1
  have hrζ_ball : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Circle.norm_coe, mul_one]
    exact hr.2
  have hex_gt : ∃ m : ℕ, r < (D a).R m :=
    ((D a).hR_tendsto.eventually (Ioi_mem_nhds hr.2)).exists
  classical
  let m₁ := Nat.find hex_gt
  have hm₁_gt : r < (D a).R m₁ := Nat.find_spec hex_gt
  have hm₁_gt_K : K < m₁ := by
    by_contra hle
    push Not at hle
    have := (strictMono_nat_of_lt_succ (D a).hR_lt).monotone hle
    linarith [hr.1]
  let k := m₁ - 1
  have hk_ge : K ≤ k := by omega
  have hr_ge : (D a).R k ≤ r := not_lt.mp (Nat.find_min hex_gt (by omega))
  have hr_lt : r < (D a).R (k + 1) := by rwa [show k + 1 = m₁ by omega]
  let emb : (Σ j : Fin ((D a).J k), Fin ((D a).N k j)) ↪ LayerZeroIdx D :=
    ⟨fun x ↦ ⟨a, k, x⟩, fun x y hxy ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)).2⟩
  let s : Finset (LayerZeroIdx D) := Finset.univ.map emb
  have hprod_le : ‖bcfZeroExtend (blaschkeSeqHInfty 1 hz).val ((r : ℂ) * (ζ : ℂ))‖ ≤
      ∏ p ∈ s, TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) := by
    rw [bcfZeroExtend_of_mem _ hrζ_ball, norm_blaschkeSeqHInfty_apply]
    exact tprod_le_finset_prod_of_mem_Icc
      (multipliable_pseudoHyperbolicExpr hz hrζ_ball)
      (fun p ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (fun p ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hrζ_ball) (mem_ball_zero_iff.mp (hz.1 p))).le) s
  have hprod_exp :
      (∏ p ∈ s, TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p)) ≤
        Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ s,
          (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2)) := by
    calc ∏ p ∈ s, TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p)
        ≤ ∏ p ∈ s, Real.exp (-(1 -
            TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2) / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
            (fun _ _ ↦ le_exp_neg_one_sub_sq_div_two)
      _ = Real.exp (∑ p ∈ s,
            -(1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2) / 2) := by
          rw [Real.exp_sum]
      _ = Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ s,
            (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_ge : (2 : ℝ) ^ (k + 1) ≤ ∑ p ∈ s,
      (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2) := by
    rw [Finset.sum_map]
    calc ∑ x : Σ j : Fin ((D a).J k), Fin ((D a).N k j),
            (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D (emb x)) ^ 2)
        = ∑ j : Fin ((D a).J k), ((D a).N k j : ℝ) *
            (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ))
              (((1 - (D a).h k : ℝ) : ℂ) * ((D a).ξ j.val : ℂ)) ^ 2) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ∑ _ : Fin ((D a).N k j),
              (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ))
                (((1 - (D a).h k : ℝ) : ℂ) * ((D a).ξ j.val : ℂ)) ^ 2) = _
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≥ ∑ j : Fin ((D a).J k), ((D a).N k j : ℝ) *
            (((D a).h k / 4) * ((1 - r ^ 2) / ‖((D a).ξ j.val : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (one_sub_pseudoHyperbolicExpr_sq_ge_of_le ((D a).ξ j.val) ζ hr0.le hr.2
              ((D a).hh_pos k) ((D a).hh_half k) (((D a).hh_R k).trans (by linarith)))
            (Nat.cast_nonneg _)
      _ = (1 / 4 : ℝ) * ∑ j : Fin ((D a).J k), (((D a).N k j : ℝ) * (D a).h k) *
            ((1 - r ^ 2) / ‖((D a).ξ j.val : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≥ (1 / 4 : ℝ) * ∑ j : Fin ((D a).J k),
            ((1 / 2 : ℝ) * c a * (1 / 2 : ℝ) ^ (k + 1) * (D a).m j.val) *
              ((1 - r ^ 2) / ‖((D a).ξ j.val : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ((D a).hN_lower k j)
              (div_nonneg (one_sub_sq_nonneg hr0.le hr.2.le) (sq_nonneg _))) (by norm_num)
      _ = (1 / 8 : ℝ) * c a * (1 / 2 : ℝ) ^ (k + 1) *
            ∑ j ∈ Finset.range ((D a).J k),
              (D a).m j * ((1 - r ^ 2) / ‖((D a).ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≥ (1 / 8 : ℝ) * c a * (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k + 5) / c a) :=
          mul_le_mul_of_nonneg_left ((D a).hJ_spec k r ⟨hr_ge, hr_lt.le⟩ ζ hζF)
            (by have := hc a; positivity)
      _ = (2 : ℝ) ^ (k + 1) := by
          have hca : c a ≠ 0 := (hc a).ne'
          have hpow : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k + 5) = 8 * (2 : ℝ) ^ (k + 1) := by
            rw [one_div, inv_pow, show 2 * k + 5 = (k + 1) + (3 + (k + 1)) by omega,
              pow_add, pow_add]
            field_simp; ring
          calc (1 / 8 : ℝ) * c a * (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k + 5) / c a)
              = (1 / 8 : ℝ) * (c a / c a) * ((1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k + 5)) := by
                ring
            _ = (1 / 8 : ℝ) * 1 * (8 * (2 : ℝ) ^ (k + 1)) := by rw [div_self hca, hpow]
            _ = (2 : ℝ) ^ (k + 1) := by ring
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ s,
        (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2)) ≤
      Real.exp (-((2 : ℝ) ^ K)) := by
    refine Real.exp_le_exp.mpr ?_
    have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have hpowK : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge
    linarith
  rw [dist_zero_right]
  exact lt_of_le_of_lt ((hprod_le.trans hprod_exp).trans hexp_le) hK

private lemma not_hasFiniteRadialLimitAt_zero_layerZero {α : Type*} {F : α → Set Circle}
    {c d : α → ℝ} (hc : ∀ a, 0 < c a) (hd : ∀ a, 0 < d a)
    (hcd_sum : Summable (fun a ↦ c a / d a ^ 2))
    (D : ∀ a, LayerData (F a) (c a)) (hz : IsBlaschkeSeq (layerZero D))
    {ζ : Circle} (hsep : ∀ a, ∀ ξ ∈ F a, d a ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖) :
    ¬ HasFiniteRadialLimitAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).val) (ζ : ℂ) 0 := by
  intro hlim0
  let C : ℝ := max 1 (∑' a, c a / d a ^ 2)
  have hC_pos : 0 < C := lt_max_of_lt_left zero_lt_one
  have htsum_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑' p : LayerZeroIdx D,
        (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2)) ≤
        8 * C * (1 - r ^ 2) := by
    intro r hr
    have hr2 : 0 ≤ 1 - r ^ 2 := one_sub_sq_nonneg hr.1.le hr.2.le
    have hrζ_ball : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Circle.norm_coe, mul_one]
      exact hr.2
    have hdom := summable_tsum_sigma_le (α := α)
      (β := fun a k ↦ Σ j : Fin ((D a).J k), Fin ((D a).N k j))
      (g := fun p ↦ 8 * (1 - r ^ 2) * ((D p.1).h p.2.1 / d p.1 ^ 2))
      (w := fun a ↦ 8 * (1 - r ^ 2) * (c a / d a ^ 2))
      (fun p ↦ mul_nonneg (by positivity) (div_nonneg ((D p.1).hh_pos p.2.1).le (sq_nonneg _)))
      (hcd_sum.mul_left (8 * (1 - r ^ 2)))
      (fun a k ↦ by
        calc ∑ _ : Σ j : Fin ((D a).J k), Fin ((D a).N k j),
                8 * (1 - r ^ 2) * ((D a).h k / d a ^ 2)
            = 8 * (1 - r ^ 2) / d a ^ 2 *
                (∑ _ : Σ j : Fin ((D a).J k), Fin ((D a).N k j), (D a).h k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 8 * (1 - r ^ 2) / d a ^ 2 * (c a * (1 / 2 : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left ((D a).sum_slice_h_le (hc a) k) (by positivity)
          _ = 8 * (1 - r ^ 2) * (c a / d a ^ 2) * (1 / 2 : ℝ) ^ (k + 1) := by ring)
    have hterm_le : ∀ p : LayerZeroIdx D,
        1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2 ≤
          8 * (1 - r ^ 2) * ((D p.1).h p.2.1 / d p.1 ^ 2) := fun p ↦
      one_sub_pseudoHyperbolicExpr_sq_le_of_sep ((D p.1).ξ p.2.2.1.val) ζ hr.1.le hr.2
        ((D p.1).hh_pos p.2.1) (by linarith [(D p.1).hh_half p.2.1]) (hd p.1)
        (hsep p.1 _ ((D p.1).hξF p.2.2.1.val))
    calc ∑' p : LayerZeroIdx D,
            (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2)
        ≤ ∑' p : LayerZeroIdx D, 8 * (1 - r ^ 2) * ((D p.1).h p.2.1 / d p.1 ^ 2) :=
          (summable_one_sub_pseudoHyperbolicExpr_sq hz hrζ_ball).tsum_le_tsum hterm_le hdom.1
      _ ≤ ∑' a : α, 8 * (1 - r ^ 2) * (c a / d a ^ 2) := hdom.2
      _ = 8 * (1 - r ^ 2) * ∑' a : α, c a / d a ^ 2 := tsum_mul_left
      _ ≤ 8 * (1 - r ^ 2) * C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = 8 * C * (1 - r ^ 2) := by ring
  let r₀ : ℝ := max (1 / 2) (1 - 1 / (32 * C))
  have hr₀_lt : r₀ < 1 :=
    max_lt (by norm_num) (by linarith [div_pos one_pos (by positivity : 0 < 32 * C)])
  have hlow : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      Real.exp (-1) ≤ ‖bcfZeroExtend (blaschkeSeqHInfty 1 hz).val ((r : ℂ) * (ζ : ℂ))‖ := by
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      ((le_max_left _ _).trans hr.1.le)
    have hrζ_ball : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one]
      exact hr.2
    have htsum_half : (∑' p : LayerZeroIdx D,
        (1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2)) ≤ 1 / 2 := by
      refine (htsum_bound r ⟨hr0, hr.2⟩).trans ?_
      have h1r : 1 - r ≤ 1 / (32 * C) := by
        have := (le_max_right (1 / 2 : ℝ) (1 - 1 / (32 * C))).trans hr.1.le
        linarith
      calc 8 * C * (1 - r ^ 2)
          ≤ 8 * C * (2 * (1 - r)) :=
            mul_le_mul_of_nonneg_left (one_sub_sq_le_two_mul hr.2.le) (by positivity)
        _ ≤ 8 * C * (2 * (1 / (32 * C))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1r (by norm_num)) (by positivity)
        _ = 1 / 2 := by field_simp [hC_pos.ne']; ring
    have hsep_half : ∀ p : LayerZeroIdx D,
        (1 / 2 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) := fun p ↦ by
      have hterm_le :
          1 - TauCeti.pseudoHyperbolicExpr ((r : ℂ) * (ζ : ℂ)) (layerZero D p) ^ 2 ≤ 1 / 2 :=
        ((summable_one_sub_pseudoHyperbolicExpr_sq hz hrζ_ball).le_tsum p fun q _ ↦
          one_sub_sq_nonneg (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
            (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp hrζ_ball) (mem_ball_zero_iff.mp (hz.1 q))).le).trans htsum_half
      exact half_le_of_one_sub_sq_le_half (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hterm_le
    rw [bcfZeroExtend_of_mem _ hrζ_ball]
    have hexp := exp_le_norm_blaschkeSeqHInfty_of_tsum_le 1 hz (w := ⟨(r : ℂ) * (ζ : ℂ), hrζ_ball⟩)
      (r := 1 / 2) (M := 1 / 2) (by norm_num) hsep_half htsum_half
    have hEq : -((1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) ^ 2)) = -1 := by norm_num
    rwa [hEq] at hexp
  have hnorm0 : Tendsto
      (fun r : ℝ ↦ ‖bcfZeroExtend (blaschkeSeqHInfty 1 hz).val ((r : ℂ) * (ζ : ℂ))‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (hasFiniteRadialLimitAt_iff.mp hlim0).norm
  have hle0 : Real.exp (-1) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hnorm0 hlow
  linarith [Real.exp_pos (-1)]

private lemma extendsAnalyticallyAcross_layerZero {α : Type*} [Countable α]
    {E : Set Circle} {F : α → Set Circle} {c : α → ℝ}
    (hFE : ∀ a, F a ⊆ E) (D : ∀ a, LayerData (F a) (c a)) (hz : IsBlaschkeSeq (layerZero D)) :
    ExtendsAnalyticallyAcross (bcfZeroExtend (blaschkeSeqHInfty 1 hz).val)
      (((↑) : Circle → ℂ) '' (closure E)ᶜ) := by
  have hB₀ : IsBlaschkeElement (blaschkeSeqHInfty 1 hz) :=
    isBlaschkeElement_blaschkeSeqHInfty 1 hz
  refine hB₀.extendsAnalyticallyAcross_of_disjoint_closure_zeros ?_ ?_
  · rintro _ ⟨ζ, _, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)
  rw [Set.disjoint_left]
  rintro _ ⟨ζ, hζ_not_cl, rfl⟩ hmem_cl
  rw [blaschkeElementZeros_blaschkeSeqHInfty] at hmem_cl
  obtain ⟨ε, hε, hsep⟩ := exists_pos_sep_closed_circle isClosed_closure hζ_not_cl
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨_, ⟨p, rfl⟩, hdist⟩ := hmem_cl (ε / 2) (by linarith)
  have hξ_cl : (D p.1).ξ p.2.2.1.val ∈ closure E :=
    subset_closure (hFE p.1 ((D p.1).hξF p.2.2.1.val))
  have h1 : ε ≤ ‖(ζ : ℂ) - ((D p.1).ξ p.2.2.1.val : ℂ)‖ := by
    rw [norm_sub_rev]; exact hsep _ hξ_cl
  have h2 := norm_circle_sub_le_two_mul ζ ((D p.1).ξ p.2.2.1.val)
    (t := 1 - (D p.1).h p.2.1) (by linarith [(D p.1).hh_half p.2.1])
    (by linarith [(D p.1).hh_pos p.2.1])
  rw [dist_eq_norm] at hdist
  dsimp only [layerZero] at hdist
  linarith

/-! ### Main theorem -/

/-- Given a subset $E \subseteq \mathbb{S}^1$ written simultaneously as a countable union
$E = \bigcup_n F_n$ of closed sets and a decreasing intersection $E = \bigcap_n U_n$ with
positive separation $\delta_n > 0$ between $F_n$ and $U_n^c$, together with an atomic
sub-probability measure on each nonempty $F_n$ whose Poisson potential tends uniformly to
$+\infty$ on $F_n$, there exists a Blaschke element $B_0 \in H^\infty_b(B(0, 1))$ that extends
analytically across $\mathbb{S}^1 \setminus \overline{E}$ and has finite radial limit $0$ at
$\zeta \in \mathbb{S}^1$ if and only if $\zeta \in E$. -/
theorem exists_blaschke_radial_zero_of_atomic_potentials {E : Set Circle}
    {F U : ℕ → Set Circle} {δ : ℕ → ℝ}
    (hF_closed : ∀ n, IsClosed (F n)) (hE_eq_iUnion : E = ⋃ n, F n)
    (hU_anti : Antitone U) (hE_eq_iInter : E = ⋂ n, U n)
    (hδ_pos : ∀ n, 0 < δ n)
    (hδ_sep : ∀ n, ∀ ξ ∈ F n, ∀ ζ ∉ U n, δ n ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖)
    (hpot : ∀ n, (F n).Nonempty →
      ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
        (∀ j, ξ j ∈ F n) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
        ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F n,
          M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)) :
    ∃ B₀ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧
      ExtendsAnalyticallyAcross (bcfZeroExtend B₀.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 ↔ ζ ∈ E := by
  by_cases hE_empty : E = ∅
  · refine ⟨1, isInterpolatingBlaschkeElement_one.isBlaschkeElement, ?_, fun ζ ↦ ?_⟩
    · exact (ExtendsAnalyticallyAcross.const 1 _).congr_ball
        (fun z hz ↦ (bcfZeroExtend_one_of_mem hz).symm)
    · rw [hE_empty, mem_empty_iff_false, iff_false]
      intro hlim0
      have hlim1 : HasFiniteRadialLimitAt
          (bcfZeroExtend (1 : HInftyBanachAlg (ball (0 : ℂ) 1)).val) (ζ : ℂ) 1 :=
        (HasFiniteRadialLimitAt.const (ζ : ℂ) 1).congr_ball
          (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ))
          (fun z hz ↦ (bcfZeroExtend_one_of_mem hz).symm)
      exact one_ne_zero (hlim1.unique hlim0)
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * min 1 (δ n ^ 2)
  have hc_pos : ∀ n, 0 < c n := fun n ↦
    mul_pos (by positivity) (lt_min zero_lt_one (pow_pos (hδ_pos n) 2))
  have hc_le : ∀ n, c n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hc_div_δ : ∀ n, c n / δ n ^ 2 ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
    (div_le_iff₀ (pow_pos (hδ_pos n) 2)).mpr
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hc_sum : Summable c :=
    hasSum_half_pow_succ.summable.of_nonneg_of_le (fun n ↦ (hc_pos n).le) hc_le
  let ι₀ := {n : ℕ // (F n).Nonempty}
  let F' : ι₀ → Set Circle := fun n ↦ F n.val
  let c' : ι₀ → ℝ := fun n ↦ c n.val
  have hD_nonempty : Nonempty (∀ n : ι₀, LayerData (F' n) (c' n)) :=
    ⟨fun n ↦ Classical.choice (nonempty_layerData (hF_closed n.val) (hc_pos n.val)
        (hpot n.val n.property))⟩
  obtain ⟨D⟩ := hD_nonempty
  have hz : IsBlaschkeSeq (layerZero D) :=
    isBlaschkeSeq_layerZero (F := F') (c := c') (fun n ↦ hc_pos n.val)
      (hc_sum.comp_injective Subtype.val_injective) D
  refine ⟨blaschkeSeqHInfty 1 hz, isBlaschkeElement_blaschkeSeqHInfty 1 hz, ?_,
    fun ζ ↦ ⟨?_, ?_⟩⟩
  · exact extendsAnalyticallyAcross_layerZero (F := F') (c := c')
      (fun n ξ hξ ↦ hE_eq_iUnion.symm ▸ mem_iUnion.mpr ⟨n.val, hξ⟩) D hz
  · intro hlim0
    by_contra hζ_notE
    have hζ_notInter : ζ ∉ ⋂ n, U n := hE_eq_iInter ▸ hζ_notE
    rw [mem_iInter] at hζ_notInter
    push Not at hζ_notInter
    obtain ⟨m₀, hm₀⟩ := hζ_notInter
    have hF_not : ∀ n, ζ ∉ F n := fun n hmem ↦
      hζ_notE (hE_eq_iUnion.symm ▸ mem_iUnion.mpr ⟨n, hmem⟩)
    choose η hη_pos hη_sep using fun n ↦ exists_pos_sep_closed_circle (hF_closed n) (hF_not n)
    let η₀ : ℝ := (insert 1 ((Finset.range m₀).image η)).inf' (Finset.insert_nonempty _ _) id
    have hη₀_pos : 0 < η₀ := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with rfl | ⟨n, _, rfl⟩
      · exact zero_lt_one
      · exact hη_pos n
    let d : ℕ → ℝ := fun n ↦ if n < m₀ then η₀ else δ n
    have hd_pos : ∀ n, 0 < d n := fun n ↦ by
      dsimp only [d]; split_ifs <;> [exact hη₀_pos; exact hδ_pos n]
    have hd_sep : ∀ n, ∀ ξ' ∈ F n, d n ≤ ‖(ξ' : ℂ) - (ζ : ℂ)‖ := fun n ξ' hξ' ↦ by
      dsimp only [d]
      split_ifs with hlt
      · exact (Finset.inf'_le id (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩))).trans (hη_sep n ξ' hξ')
      · exact hδ_sep n ξ' hξ' ζ (fun hmem ↦ hm₀ (hU_anti (not_lt.mp hlt) hmem))
    let d' : ι₀ → ℝ := fun n ↦ d n.val
    have hcd_sum : Summable (fun n : ι₀ ↦ c' n / d' n ^ 2) := by
      refine ((hasSum_half_pow_succ.summable.mul_left (max 1 (1 / η₀ ^ 2))).comp_injective
        Subtype.val_injective).of_nonneg_of_le
        (fun n ↦ div_nonneg (hc_pos n.val).le (sq_nonneg _)) fun n ↦ ?_
      dsimp only [c', d', d]
      split_ifs with hlt
      · calc c n.val / η₀ ^ 2 ≤ (1 / 2 : ℝ) ^ (n.val + 1) / η₀ ^ 2 :=
              div_le_div_of_nonneg_right (hc_le n.val) (sq_nonneg η₀)
          _ = (1 / η₀ ^ 2) * (1 / 2 : ℝ) ^ (n.val + 1) := by ring
          _ ≤ max 1 (1 / η₀ ^ 2) * (1 / 2 : ℝ) ^ (n.val + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · exact (hc_div_δ n.val).trans
          (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    exact not_hasFiniteRadialLimitAt_zero_layerZero (F := F') (c := c') (d := d')
      (fun n ↦ hc_pos n.val) (fun n ↦ hd_pos n.val) hcd_sum D hz
      (fun n ξ' hξ' ↦ hd_sep n.val ξ' hξ') hlim0
  · intro hζE
    obtain ⟨n₀, hζF⟩ := mem_iUnion.mp (hE_eq_iUnion ▸ hζE)
    exact hasFiniteRadialLimitAt_zero_layerZero (F := F') (c := c')
      (fun n ↦ hc_pos n.val) D hz ⟨n₀, ⟨ζ, hζF⟩⟩ hζF

end PaperLib.Complex
