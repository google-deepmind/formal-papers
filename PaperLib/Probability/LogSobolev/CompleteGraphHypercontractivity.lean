module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import PaperLib.Probability.LogSobolev.CompleteGraph

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gross Hypercontractivity and Product Tensorization on Complete Graphs

We prove Gross's single-site and $N$-fold product hypercontractivity inequalities for the
complete-graph depolarizing (Potts) semigroup `ProbabilityTheory.depolarizingOp` and
`ProbabilityTheory.prodDepolarizingOp` defined in
`PaperLib.Probability.LogSobolev.CompleteGraph`:

1. **Scalar Stroock–Varopoulos inequality**:
   $4(r - 1)(x^{r/2} - y^{r/2})^2 \le r^2 (x - y)(x^{r-1} - y^{r-1})$ for $r > 1$ and $x, y > 0$,
   proved via hyperbolic monotonicity of $\sinh(u)/u$.
2. **Single-site hypercontractivity**: `ProbabilityTheory.depolarizingOp_hypercontractive`,
   proving $\|T_\rho g\|_{L^{q_{\mathrm{exp}}}(\pi)} \le \|g\|_{L^p(\pi)}$ for
   $1 < p \le q_{\mathrm{exp}}$ and
   $0 \le \rho \le
   \bigl((p - 1)/(q_{\mathrm{exp}} - 1)\bigr)^{q / (4(q - 1)\alpha_{\mathrm{LSI}}(q))}$
   by differentiating $\Phi(s) = \frac{1}{r(s)}\log \mathbb{E}[u(s)^{r(s)}]$ along the semigroup
   $u(s) = T_{e^{-s}} f$ and combining `ProbabilityTheory.completeGraph_logSobolev` with the
   Stroock–Varopoulos bound.
3. **Product tensorization, nonconstant equality, and threshold sharpness**:
   `ProbabilityTheory.prodDepolarizingOp_hypercontractive`, obtained by induction on the coordinate
   count using coordinate-wise commutativity and Minkowski's mixed-norm inequality, together with
   constant and nonconstant equality witnesses
   `ProbabilityTheory.exists_completeGraph_hypercontractivity_equality`,
   `ProbabilityTheory.exists_completeGraph_hypercontractivity_nontrivial_equality`, and the
   threshold counterexample
   `ProbabilityTheory.exists_completeGraph_hypercontractivity_threshold_counterexample`.

## Main declarations

* `ProbabilityTheory.depolarizingOp_hypercontractive`: Gross hypercontractivity for the
  single-site complete-graph depolarizing operator.
* `ProbabilityTheory.prodDepolarizingOp_hypercontractive`: tensorized product hypercontractivity
  for `ProbabilityTheory.prodDepolarizingOp` on `(ι → α) → ℂ`.
* `ProbabilityTheory.exists_completeGraph_hypercontractivity_equality`: constant equality witness
  under the hypercontractivity parameter constraints.
* `ProbabilityTheory.exists_completeGraph_hypercontractivity_nontrivial_equality`: nonconstant
  equality witness on `Fin 1 → Fin 2` at `p = q_exp = 2`, `ρ = 1`.
* `ProbabilityTheory.exists_completeGraph_hypercontractivity_threshold_counterexample`:
  counterexample violating the $L^2 \to L^4$ inequality when `ρ` exceeds the sharp threshold.

## References

* Daniel M. Pellegrino, Anselmo Raposo Junior, *Subexponential Bohnenblust-Hille Inequalities on
  Finite Cyclic Groups*, arXiv:2608.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Real Set
open scoped BigOperators

namespace ProbabilityTheory

section Hypercontractivity

private lemma uniformExpect_apply {α : Type*} [Fintype α] (f : α → ℝ) :
    uniformExpect f = (∑ a : α, f a) / (Fintype.card α : ℝ) := by rw [uniformExpect_def]

private lemma uniformEnt_apply {α : Type*} [Fintype α] (g : α → ℝ) :
    uniformEnt g = uniformExpect (fun a ↦ g a * Real.log (g a)) -
      uniformExpect g * Real.log (uniformExpect g) := by rw [uniformEnt_def]

private lemma uniformLpNorm_apply {α : Type*} [Fintype α] (p : ℝ) (f : α → ℂ) :
    uniformLpNorm p f = (uniformExpect (fun a ↦ ‖f a‖ ^ p)) ^ (1 / p) := by rw [uniformLpNorm_def]

private lemma completeGraphDirichlet_apply {α : Type*} [Fintype α] (f g : α → ℝ) :
    completeGraphDirichlet f g = ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
      (uniformExpect (fun a ↦ f a * g a) - uniformExpect f * uniformExpect g) := by
  rw [completeGraphDirichlet_def]

private lemma holder_sum_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    ∑ i ∈ s, f i ^ α * g i ^ β ≤ (∑ i ∈ s, f i) ^ α * (∑ i ∈ s, g i) ^ β := by
  have hpq : Real.HolderConjugate (1 / α) (1 / β) := by
    rw [Real.holderConjugate_iff]; exact ⟨one_lt_one_div hα (by linarith), by simp [hαβ]⟩
  have hnorm {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) {c : ℝ} (hc : 0 < c) :
      (∑ i ∈ s, (u i ^ c) ^ (1 / c)) ^ (1 / (1 / c)) = (∑ i ∈ s, u i) ^ c := by
    rw [one_div_one_div]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hu i hi), mul_one_div_cancel hc.ne', Real.rpow_one]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i ↦ f i ^ α) (g := fun i ↦ g i ^ β)
    hpq (fun i hi ↦ Real.rpow_nonneg (hf i hi) _) (fun i hi ↦ Real.rpow_nonneg (hg i hi) _)
  rwa [hnorm hf hα, hnorm hg hβ] at h

private lemma uniformLpNorm_mono_exp {α : Type*} [Fintype α]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : α → ℂ) :
    uniformLpNorm p f ≤ uniformLpNorm q f := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact le_rfl
  rcases isEmpty_or_nonempty α with hempty | hne
  · simp [uniformLpNorm_apply, uniformExpect_apply,
      Real.zero_rpow (inv_ne_zero hp.ne'), Real.zero_rpow (inv_ne_zero hq.ne')]
  · have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hhold := holder_sum_nonneg (Finset.univ : Finset α)
      (f := fun a ↦ ‖f a‖ ^ q) (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ _ ↦ zero_le_one)
      (div_pos hp hq) (sub_pos.mpr ((div_lt_one hq).mpr hpq_lt)) (by ring)
    have hlhs : ∑ a : α, (‖f a‖ ^ q) ^ (p / q) * (1 : ℝ) ^ (1 - p / q) = ∑ a : α, ‖f a‖ ^ p :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [Real.one_rpow, mul_one, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq.ne']
    simp only [hlhs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hhold
    have hexp_le :
        uniformExpect (fun a ↦ ‖f a‖ ^ p) ≤ (uniformExpect (fun a ↦ ‖f a‖ ^ q)) ^ (p / q) := by
      rw [uniformExpect_apply, uniformExpect_apply,
        Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hcard_pos.le, div_le_div_iff₀ hcard_pos (Real.rpow_pos_of_pos hcard_pos _)]
      have hcard_pow : (Fintype.card α : ℝ) ^ (1 - p / q) * (Fintype.card α : ℝ) ^ (p / q) =
          (Fintype.card α : ℝ) := by rw [← Real.rpow_add hcard_pos, sub_add_cancel, Real.rpow_one]
      calc (∑ a : α, ‖f a‖ ^ p) * (Fintype.card α : ℝ) ^ (p / q)
          ≤ ((∑ a : α, ‖f a‖ ^ q) ^ (p / q) * (Fintype.card α : ℝ) ^ (1 - p / q)) *
              (Fintype.card α : ℝ) ^ (p / q) :=
            mul_le_mul_of_nonneg_right hhold (Real.rpow_nonneg hcard_pos.le _)
        _ = (∑ a : α, ‖f a‖ ^ q) ^ (p / q) * (Fintype.card α : ℝ) := by rw [mul_assoc, hcard_pow]
    calc uniformLpNorm p f
        = (uniformExpect (fun a ↦ ‖f a‖ ^ p)) ^ (1 / p) := uniformLpNorm_apply p f
      _ ≤ ((uniformExpect (fun a ↦ ‖f a‖ ^ q)) ^ (p / q)) ^ (1 / p) :=
          Real.rpow_le_rpow (uniformExpect_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hexp_le (by positivity)
      _ = uniformLpNorm q f := by
          rw [uniformLpNorm_apply, ← Real.rpow_mul
            (uniformExpect_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          congr 1; field_simp [hp.ne', hq.ne']

private lemma sinh_div_le_sinh_div {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * Real.sinh a ≤ a * Real.sinh b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    let g : ℝ → ℝ := fun x ↦ Real.sinh x / x
    have hg_d : ∀ {x : ℝ}, 0 < x → HasDerivAt g ((x * Real.cosh x - Real.sinh x) / x ^ 2) x :=
      fun {x} hx ↦ ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').congr_deriv
        (by field_simp [hx.ne'])
    have hnum_nn : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ x * Real.cosh x - Real.sinh x := by
      let h : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
      have hh_mono : MonotoneOn h (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
          (fun x _ ↦ (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
            (Real.hasDerivAt_sinh x)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [interior_Ici] at hx
        have hd : HasDerivAt h (x * Real.sinh x) x :=
          (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
            (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
        rw [hd.deriv]; exact mul_nonneg hx.le (Real.sinh_pos_iff.mpr hx).le
      intro x hx; have := hh_mono self_mem_Ici hx hx; dsimp [h] at this; simpa using this
    have hg_mono : MonotoneOn g (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (Real.continuous_sinh.continuousOn.div continuousOn_id fun x hx ↦ ne_of_gt hx)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx
          exact (hg_d (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Ioi] at hx; rw [(hg_d (Set.mem_Ioi.mp hx)).deriv]
          exact div_nonneg (hnum_nn (Set.mem_Ioi.mp hx).le) (sq_nonneg x)
    have hle := hg_mono ha_pos hb_pos hab; dsimp [g] at hle
    rwa [div_le_div_iff₀ ha_pos hb_pos, mul_comm (Real.sinh a), mul_comm (Real.sinh b)] at hle

private lemma stroock_varopoulos_scalar {r x y : ℝ} (hr : 1 < r) (hx : 0 < x) (hy : 0 < y) :
    4 * (r - 1) * (x ^ (r / 2) - y ^ (r / 2)) ^ 2 ≤
      r ^ 2 * (x - y) * (x ^ (r - 1) - y ^ (r - 1)) := by
  suffices h1 : ∀ t : ℝ, 0 < t →
      4 * (r - 1) * (t ^ r - 1) ^ 2 ≤ r ^ 2 * (t ^ 2 - 1) * (t ^ (2 * r - 2) - 1) by
    set t : ℝ := Real.sqrt (x / y)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hx hy)
    have ht2 : t ^ 2 = x / y := Real.sq_sqrt (div_nonneg hx.le hy.le)
    have ht_two : t ^ (2 : ℝ) = x / y := by rw [Real.rpow_two, ht2]
    have htr : t ^ r = (x / y) ^ (r / 2) := by rw [← ht_two, ← Real.rpow_mul ht.le]; congr 1; ring
    have ht2r : t ^ (2 * r - 2) = (x / y) ^ (r - 1) := by
      rw [← ht_two, ← Real.rpow_mul ht.le]; congr 1; ring
    have hinst := h1 t ht
    rw [ht2, htr, ht2r, Real.div_rpow hx.le hy.le, Real.div_rpow hx.le hy.le] at hinst
    have hmul := mul_le_mul_of_nonneg_left hinst (Real.rpow_pos_of_pos hy r).le
    have hyr2 : y ^ r = (y ^ (r / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (y ^ (r / 2)) 2, ← Real.rpow_mul hy.le]; congr 1; ring
    have hyr1 : y ^ r = y * y ^ (r - 1) := by
      simpa [add_sub_cancel] using Real.rpow_one_add' hy.le (by linarith : 1 + (r - 1) ≠ 0)
    have hL : y ^ r * (4 * (r - 1) * (x ^ (r / 2) / y ^ (r / 2) - 1) ^ 2) =
        4 * (r - 1) * (x ^ (r / 2) - y ^ (r / 2)) ^ 2 := by
      rw [hyr2]; field_simp [(Real.rpow_pos_of_pos hy (r / 2)).ne']
    have hR : y ^ r * (r ^ 2 * (x / y - 1) * (x ^ (r - 1) / y ^ (r - 1) - 1)) =
        r ^ 2 * (x - y) * (x ^ (r - 1) - y ^ (r - 1)) := by
      rw [hyr1]; field_simp [hy.ne', (Real.rpow_pos_of_pos hy (r - 1)).ne']
    linarith
  suffices h0 : ∀ z : ℝ, 0 ≤ z →
      4 * (r - 1) * (Real.exp (r * z) - 1) ^ 2 ≤
        r ^ 2 * (Real.exp (2 * z) - 1) * (Real.exp ((2 * r - 2) * z) - 1) by
    intro t ht
    have hexp_r (c : ℝ) : Real.exp (c * Real.log t) = t ^ c := by
      rw [Real.rpow_def_of_pos ht, mul_comm]
    have hexp_2 : Real.exp (2 * Real.log t) = t ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log ht]; norm_num
    rcases le_or_gt 1 t with ht1 | ht1
    · have h := h0 (Real.log t) (Real.log_nonneg ht1)
      rwa [hexp_r r, hexp_2, hexp_r (2 * r - 2)] at h
    · have h := h0 (Real.log t⁻¹) (Real.log_nonneg ((one_le_inv₀ ht).mpr ht1.le))
      have hinv_r (c : ℝ) : Real.exp (c * Real.log t⁻¹) = (t ^ c)⁻¹ := by
        rw [Real.log_inv, mul_neg, Real.exp_neg, hexp_r c]
      have hinv_2 : Real.exp (2 * Real.log t⁻¹) = (t ^ 2)⁻¹ := by
        rw [Real.log_inv, mul_neg, Real.exp_neg, hexp_2]
      rw [hinv_r r, hinv_2, hinv_r (2 * r - 2)] at h
      have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (t ^ r))
      have hpow_eq : (t ^ r) ^ 2 = t ^ 2 * t ^ (2 * r - 2) := by
        rw [← Real.rpow_natCast (t ^ r) 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 2,
          ← Real.rpow_add ht]; congr 1; push_cast; ring
      have hL : (t ^ r) ^ 2 * (4 * (r - 1) * ((t ^ r)⁻¹ - 1) ^ 2) =
          4 * (r - 1) * (t ^ r - 1) ^ 2 := by field_simp [(Real.rpow_pos_of_pos ht r).ne']; ring
      have hR : (t ^ r) ^ 2 * (r ^ 2 * ((t ^ 2)⁻¹ - 1) * ((t ^ (2 * r - 2))⁻¹ - 1)) =
          r ^ 2 * (t ^ 2 - 1) * (t ^ (2 * r - 2) - 1) := by
        rw [hpow_eq]; field_simp [(sq_pos_of_pos ht).ne', (Real.rpow_pos_of_pos ht _).ne']; ring
      linarith
  intro z hz
  let φ : ℝ → ℝ := fun u ↦
    r ^ 2 * (Real.cosh (r * u) - Real.cosh ((r - 2) * u)) - 4 * (r - 1) * (Real.cosh (r * u) - 1)
  have hφ_d : ∀ u : ℝ,
      HasDerivAt φ (r ^ 2 * (r * Real.sinh (r * u) - (r - 2) * Real.sinh ((r - 2) * u)) -
        4 * (r - 1) * (r * Real.sinh (r * u))) u := by
    intro u
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.cosh (r * x)) (r * Real.sinh (r * u)) u :=
      ((Real.hasDerivAt_cosh (r * u)).comp u
        (by simpa using (hasDerivAt_id' u).const_mul r)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.cosh ((r - 2) * x))
        ((r - 2) * Real.sinh ((r - 2) * u)) u :=
      ((Real.hasDerivAt_cosh ((r - 2) * u)).comp u
        (by simpa using (hasDerivAt_id' u).const_mul (r - 2))).congr_deriv (by ring)
    exact ((hd1.sub hd2).const_mul (r ^ 2)).sub ((hd1.sub_const 1).const_mul (4 * (r - 1)))
  have hφ_mono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [φ]; fun_prop)
      (fun u _ ↦ (hφ_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu; rw [(hφ_d u).deriv]
    have hfac : r ^ 2 * (r * Real.sinh (r * u) - (r - 2) * Real.sinh ((r - 2) * u)) -
        4 * (r - 1) * (r * Real.sinh (r * u)) =
        r * (r - 2) * ((r - 2) * Real.sinh (r * u) - r * Real.sinh ((r - 2) * u)) := by ring
    rw [hfac]
    rcases le_or_gt 2 r with hr2 | hr2
    · have hs := sinh_div_le_sinh_div (a := (r - 2) * u) (b := r * u)
        (mul_nonneg (by linarith) hu.le) (mul_le_mul_of_nonneg_right (by linarith) hu.le)
      have hdiff : 0 ≤ (r - 2) * Real.sinh (r * u) - r * Real.sinh ((r - 2) * u) := by
        nlinarith [show (0 : ℝ) < u from hu,
          show (r * u) * Real.sinh ((r - 2) * u) = u * (r * Real.sinh ((r - 2) * u)) by ring,
          show ((r - 2) * u) * Real.sinh (r * u) = u * ((r - 2) * Real.sinh (r * u)) by ring]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hdiff
    · have hs := sinh_div_le_sinh_div (a := (2 - r) * u) (b := r * u)
        (mul_nonneg (by linarith) hu.le) (mul_le_mul_of_nonneg_right (by linarith) hu.le)
      rw [show (2 - r) * u = -((r - 2) * u) by ring, Real.sinh_neg] at hs
      have hdiff : (r - 2) * Real.sinh (r * u) - r * Real.sinh ((r - 2) * u) ≤ 0 := by
        nlinarith [show (0 : ℝ) < u from hu,
          show (r * u) * (-Real.sinh ((r - 2) * u)) = u * (-r * Real.sinh ((r - 2) * u)) by ring,
          show ((2 - r) * u) * Real.sinh (r * u) = u * ((2 - r) * Real.sinh (r * u)) by ring]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hdiff
  have hφz := hφ_mono self_mem_Ici hz hz
  have hφ0 : φ 0 = 0 := by dsimp [φ]; simp
  rw [hφ0] at hφz
  have he (a b : ℝ) : Real.exp a * Real.exp b = Real.exp (a + b) := (Real.exp_add a b).symm
  have h_id : 2 * Real.exp (r * z) * φ z =
      r ^ 2 * (Real.exp (2 * z) - 1) * (Real.exp ((2 * r - 2) * z) - 1) -
        4 * (r - 1) * (Real.exp (r * z) - 1) ^ 2 := by
    dsimp [φ]; rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', (Real.exp_pos _).ne']
    have he2 : Real.exp (2 * z * (r - 1)) = Real.exp (r * z) * Real.exp (r * z - z * 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (r * z) = Real.exp (z * 2) * Real.exp (r * z - z * 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he2, he3]; ring
  have hnonneg : 0 ≤ 2 * Real.exp (r * z) * φ z := mul_nonneg (by positivity) hφz
  linarith

private lemma depolarizingOp_hypercontractive_pos {α : Type*} [Fintype α] [Nonempty α]
    (hq : 2 ≤ Fintype.card α) {p : ℝ} (hp1 : 1 < p) {t : ℝ} (ht0 : 0 ≤ t)
    {f : α → ℝ} (hf_pos : ∀ a, 0 < f a) :
    let γ := completeGraphHyperExp (Fintype.card α)
    let r_t := 1 + (p - 1) * Real.exp (t / γ)
    uniformLpNorm r_t
      (fun a ↦ ((depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re : ℂ)) ≤
      uniformLpNorm p (fun a ↦ (f a : ℂ)) := by
  intro γ r_t
  have hγ_pos : 0 < γ := completeGraphHyperExp_pos hq
  have hq_real : (2 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hq
  have hq0 : (Fintype.card α : ℝ) ≠ 0 := by linarith
  have hq1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by linarith
  have hlsi_pos : 0 < completeGraphLSI (Fintype.card α) := completeGraphLSI_pos hq
  let m : ℝ := uniformExpect f
  have hm_pos : 0 < m := by
    dsimp [m]; rw [uniformExpect_apply]
    exact div_pos (Finset.sum_pos (fun a _ ↦ hf_pos a) Finset.univ_nonempty) (by linarith)
  let u : ℝ → α → ℝ := fun s a ↦ (1 - Real.exp (-s)) * m + Real.exp (-s) * f a
  have hu_pos : ∀ {s : ℝ}, 0 ≤ s → ∀ a, 0 < u s a := by
    intro s hs a; dsimp [u]
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [mul_nonneg (show 0 ≤ 1 - Real.exp (-s) by linarith) hm_pos.le,
      mul_pos (Real.exp_pos (-s)) (hf_pos a)]
  have hu_exp : ∀ s : ℝ, uniformExpect (u s) = m := fun s ↦ by
    dsimp [u]; rw [uniformExpect_add, uniformExpect_const, uniformExpect_const_mul]
    change (1 - Real.exp (-s)) * m + Real.exp (-s) * m = m; ring
  have hu_deriv : ∀ s : ℝ, ∀ a : α, HasDerivAt (fun x : ℝ ↦ u x a) (m - u s a) s := by
    intro s a
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    exact (((hd_exp.const_sub 1).mul_const m).add (hd_exp.mul_const (f a))).congr_deriv
      (by dsimp [u]; ring)
  let r : ℝ → ℝ := fun s ↦ 1 + (p - 1) * Real.exp (s / γ)
  let r' : ℝ → ℝ := fun s ↦ ((p - 1) / γ) * Real.exp (s / γ)
  have hr_gt1 : ∀ {s : ℝ}, 0 ≤ s → 1 < r s := fun {s} hs ↦ by
    dsimp [r]; linarith [mul_pos (sub_pos.mpr hp1) (Real.exp_pos (s / γ))]
  have hr'_pos : ∀ s : ℝ, 0 < r' s := fun s ↦ by dsimp [r']; positivity
  have hr'_rel : ∀ s : ℝ, r' s = (r s - 1) / γ := fun s ↦ by
    dsimp [r, r']; field_simp [hγ_pos.ne']; ring
  have hr_d : ∀ s : ℝ, HasDerivAt r (r' s) s := fun s ↦
    ((((Real.hasDerivAt_exp (s / γ)).comp s ((hasDerivAt_id' s).div_const γ)).const_mul
      (p - 1)).const_add 1).congr_deriv (by dsimp [r']; field_simp [hγ_pos.ne'])
  let M : ℝ → ℝ := fun s ↦ uniformExpect (fun a ↦ u s a ^ r s)
  have hM_pos : ∀ {s : ℝ}, 0 ≤ s → 0 < M s := fun hs ↦ by
    dsimp [M]; rw [uniformExpect_apply]
    exact div_pos (Finset.sum_pos (fun a _ ↦ Real.rpow_pos_of_pos (hu_pos hs a) _)
      Finset.univ_nonempty) (by linarith)
  let M' : ℝ → ℝ := fun s ↦
    uniformExpect (fun a ↦
      (m - u s a) * r s * u s a ^ (r s - 1) + r' s * u s a ^ r s * Real.log (u s a))
  have hM_d : ∀ {s : ℝ}, 0 ≤ s → HasDerivAt M (M' s) s := by
    intro s hs
    have hM_eq : M = fun x : ℝ ↦ (∑ a : α, u x a ^ r x) / (Fintype.card α : ℝ) := by
      ext x; dsimp [M]; rw [uniformExpect_apply]
    rw [hM_eq]
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ a : α, u x a ^ r x)
        (∑ a : α, ((m - u s a) * r s * u s a ^ (r s - 1) +
          r' s * u s a ^ r s * Real.log (u s a))) s :=
      (HasDerivAt.sum (u := Finset.univ) fun a _ ↦
        (hu_deriv s a).rpow (hr_d s) (hu_pos hs a)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦
            (Finset.sum_apply x Finset.univ fun a y ↦ u y a ^ r y).symm)
    have hdiv := hsum.div_const (Fintype.card α : ℝ)
    dsimp [M']; rw [uniformExpect_apply]; exact hdiv
  let Φ : ℝ → ℝ := fun s ↦ (1 / r s) * Real.log (M s)
  let Φ' : ℝ → ℝ := fun s ↦ (-r' s / r s ^ 2) * Real.log (M s) + (1 / (r s * M s)) * M' s
  have hΦ_d : ∀ {s : ℝ}, 0 ≤ s → HasDerivAt Φ (Φ' s) s := by
    intro s hs
    have hrs : 0 < r s := lt_trans zero_lt_one (hr_gt1 hs)
    have hMs : 0 < M s := hM_pos hs
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 / r x) (-r' s / r s ^ 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).div (hr_d s) hrs.ne').congr_deriv (by ring)
    exact (hd1.mul ((hM_d hs).log hMs.ne')).congr_deriv
      (by dsimp [Φ']; field_simp [hrs.ne', hMs.ne'])
  have hΦ'_nonpos : ∀ {s : ℝ}, 0 ≤ s → Φ' s ≤ 0 := by
    intro s hs
    have hrs : 1 < r s := hr_gt1 hs
    have hrs_pos : 0 < r s := lt_trans zero_lt_one hrs
    have hMs : 0 < M s := hM_pos hs
    let h : α → ℝ := fun a ↦ u s a ^ (r s / 2)
    have hh_sq : ∀ a : α, h a ^ 2 = u s a ^ r s := fun a ↦ by
      dsimp [h]; rw [← Real.rpow_natCast (u s a ^ (r s / 2)) 2,
        ← Real.rpow_mul (hu_pos hs a).le]; congr 1; ring
    have hEnt_eq : uniformEnt (fun a ↦ h a ^ 2) =
        r s * uniformExpect (fun a ↦ u s a ^ r s * Real.log (u s a)) - M s * Real.log (M s) := by
      simp_rw [hh_sq]; rw [uniformEnt_apply,
        show (fun a : α ↦ u s a ^ r s * Real.log (u s a ^ r s)) =
          fun a ↦ r s * (u s a ^ r s * Real.log (u s a)) by
            ext a; rw [Real.log_rpow (hu_pos hs a)]; ring,
        uniformExpect_const_mul]
    have hLSI := completeGraph_logSobolev hq h
    have hLSI_bound : r' s * uniformEnt (fun a ↦ h a ^ 2) ≤ 4 * (r s - 1) * uniformVar h := by
      have hconst : (1 / completeGraphLSI (Fintype.card α)) *
          ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) = 4 * γ := by
        dsimp [γ]; rw [completeGraphHyperExp_def]; field_simp [hlsi_pos.ne', hq1]
      calc r' s * uniformEnt (fun a ↦ h a ^ 2)
          ≤ r' s * ((1 / completeGraphLSI (Fintype.card α)) * completeGraphDirichlet h h) :=
              mul_le_mul_of_nonneg_left hLSI (hr'_pos s).le
        _ = ((r s - 1) / γ) * (((1 / completeGraphLSI (Fintype.card α)) *
              ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1))) * uniformVar h) := by
              rw [hr'_rel s, completeGraphDirichlet_self_eq]; ring
        _ = 4 * (r s - 1) * uniformVar h := by rw [hconst]; field_simp [hγ_pos.ne']
    have hdir_rescale (A B : ℝ)
        (hdir : ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) * A =
          (1 / (2 * (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))) * B) :
        A = (1 / (2 * (Fintype.card α : ℝ) ^ 2)) * B := by
      have h2 := congrArg (fun x : ℝ ↦ (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) * x) hdir
      have hL : (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) *
          (((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) * A) = A := by field_simp [hq0, hq1]
      have hR : (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) *
          ((1 / (2 * (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))) * B) =
          (1 / (2 * (Fintype.card α : ℝ) ^ 2)) * B := by field_simp [hq0, hq1]
      linarith
    have hSV_symm : uniformExpect (fun a ↦ (u s a - m) * u s a ^ (r s - 1)) =
        (1 / (2 * (Fintype.card α : ℝ) ^ 2)) *
          ∑ a : α, ∑ b : α, (u s a - u s b) * (u s a ^ (r s - 1) - u s b ^ (r s - 1)) := by
      have hdir := completeGraphDirichlet_eq_sum_sq hq (u s) (fun a ↦ u s a ^ (r s - 1))
      rw [completeGraphDirichlet_apply, hu_exp s] at hdir
      rw [show (fun a : α ↦ (u s a - m) * u s a ^ (r s - 1)) =
          fun a ↦ u s a * u s a ^ (r s - 1) - m * u s a ^ (r s - 1) by ext a; ring,
        uniformExpect_sub, uniformExpect_const_mul]
      exact hdir_rescale _ _ hdir
    have hSV_bound : 4 * (r s - 1) * uniformVar h ≤
        r s ^ 2 * uniformExpect (fun a ↦ (u s a - m) * u s a ^ (r s - 1)) := by
      have hvar_eq : uniformVar h =
          (1 / (2 * (Fintype.card α : ℝ) ^ 2)) * ∑ a : α, ∑ b : α, (h a - h b) ^ 2 := by
        have hdir := completeGraphDirichlet_eq_sum_sq hq h h
        rw [completeGraphDirichlet_self_eq] at hdir; simp_rw [← sq] at hdir
        exact hdir_rescale _ _ hdir
      rw [hvar_eq, hSV_symm]
      have hsum_le : ∑ a : α, ∑ b : α, 4 * (r s - 1) * (h a - h b) ^ 2 ≤
          ∑ a : α, ∑ b : α, r s ^ 2 * (u s a - u s b) * (u s a ^ (r s - 1) - u s b ^ (r s - 1)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          stroock_varopoulos_scalar hrs (hu_pos hs a) (hu_pos hs b)
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (Fintype.card α : ℝ) ^ 2))
      have hL4 : 4 * (r s - 1) *
          (1 / (2 * (Fintype.card α : ℝ) ^ 2) * ∑ a : α, ∑ b : α, (h a - h b) ^ 2) =
          (1 / (2 * (Fintype.card α : ℝ) ^ 2)) *
            ∑ a : α, ∑ b : α, 4 * (r s - 1) * (h a - h b) ^ 2 := by simp_rw [← Finset.mul_sum]; ring
      have hR4 : r s ^ 2 *
          (1 / (2 * (Fintype.card α : ℝ) ^ 2) *
            ∑ a : α, ∑ b : α, (u s a - u s b) * (u s a ^ (r s - 1) - u s b ^ (r s - 1))) =
          (1 / (2 * (Fintype.card α : ℝ) ^ 2)) *
            ∑ a : α, ∑ b : α,
              r s ^ 2 * (u s a - u s b) * (u s a ^ (r s - 1) - u s b ^ (r s - 1)) := by
        simp_rw [mul_assoc (r s ^ 2), ← Finset.mul_sum]; ring
      rw [hL4, hR4]; exact hmul
    have hM'_split : M' s = r' s * uniformExpect (fun a ↦ u s a ^ r s * Real.log (u s a)) -
        r s * uniformExpect (fun a ↦ (u s a - m) * u s a ^ (r s - 1)) := by
      dsimp [M']
      rw [show (fun a : α ↦ (m - u s a) * r s * u s a ^ (r s - 1) +
            r' s * u s a ^ r s * Real.log (u s a)) =
          fun a ↦ r' s * (u s a ^ r s * Real.log (u s a)) -
            r s * ((u s a - m) * u s a ^ (r s - 1)) by ext a; ring,
        uniformExpect_sub, uniformExpect_const_mul, uniformExpect_const_mul]
    have hΦ'_id : (r s ^ 2 * M s) * Φ' s = r' s * uniformEnt (fun a ↦ h a ^ 2) -
        r s ^ 2 * uniformExpect (fun a ↦ (u s a - m) * u s a ^ (r s - 1)) := by
      dsimp [Φ']; rw [hM'_split, hEnt_eq]; field_simp [hrs_pos.ne', hMs.ne']; ring
    have hmul_le : (r s ^ 2 * M s) * Φ' s ≤ 0 := by linarith [hΦ'_id, hLSI_bound, hSV_bound]
    exact nonpos_of_mul_nonpos_right hmul_le (by positivity)
  have hΦ_anti : AntitoneOn Φ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs ↦ (hΦ_d hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; exact (hΦ_d hs.le).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hΦ_d hs.le).deriv]; exact hΦ'_nonpos hs.le)
  have hN0 : uniformLpNorm p (fun a ↦ (f a : ℂ)) = Real.exp (Φ 0) := by
    have hr0 : r 0 = p := by dsimp [r]; simp
    have hM0 : M 0 = uniformExpect (fun a ↦ ‖(f a : ℂ)‖ ^ p) := by
      dsimp [M]; refine (uniformExpect_mono fun a ↦ ?_).antisymm (uniformExpect_mono fun a ↦ ?_)
      all_goals dsimp [u]; simp [hr0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hf_pos a)]
    dsimp [Φ]; rw [hr0, hM0, uniformLpNorm_apply, Real.rpow_def_of_pos (by
      have := hM_pos le_rfl; rwa [hM0] at this), mul_comm]
  have hNt : uniformLpNorm r_t (fun a ↦ ((depolarizingOp (Real.exp (-t))
      (fun b ↦ (f b : ℂ)) a).re : ℂ)) = Real.exp (Φ t) := by
    have hMt : M t = uniformExpect (fun a ↦
        ‖((depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re : ℂ)‖ ^ r_t) := by
      dsimp [M]; congr 1; ext a
      have hre : (depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re = u t a := by
        simp [depolarizingOp_apply, u, m, uniformExpect_apply, div_eq_mul_inv, mul_comm,
          -Complex.ofReal_exp]; ring
      rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu_pos ht0 a)]
    dsimp [Φ]; rw [hMt, uniformLpNorm_apply, Real.rpow_def_of_pos (by
      have := hM_pos ht0; rwa [hMt] at this), mul_comm]
  rw [hNt, hN0]; exact Real.exp_le_exp.mpr (hΦ_anti self_mem_Ici ht0 ht0)

/-- **Gross hypercontractivity for the single-site complete-graph depolarizing operator**:
for $1 < p \le q_{\mathrm{exp}}$ and
$0 \le \rho \le
\bigl((p - 1)/(q_{\mathrm{exp}} - 1)\bigr)^{q / (4(q - 1)\alpha_{\mathrm{LSI}}(q))}$,
$\|T_\rho g\|_{L^{q_{\mathrm{exp}}}(\pi)} \le \|g\|_{L^p(\pi)}$. -/
public theorem depolarizingOp_hypercontractive {α : Type*} [Fintype α] [Nonempty α]
    {p q_exp ρ : ℝ} (hp1 : 1 < p) (hpq : p ≤ q_exp)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ ((p - 1) / (q_exp - 1)) ^ completeGraphHyperExp (Fintype.card α))
    (g : α → ℂ) :
    uniformLpNorm q_exp (depolarizingOp ρ g) ≤ uniformLpNorm p g := by
  have hq_exp_pos : 0 < q_exp := by linarith
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := α))) with hcard1 | hq
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let a₀ : α := Classical.arbitrary α
    have hdep_eq : depolarizingOp ρ g = g := by
      ext a; have ha : a = a₀ := Subsingleton.elim a a₀; subst ha
      rw [depolarizingOp_apply, Finset.sum_eq_single a₀
        (fun b _ hb ↦ (hb (Subsingleton.elim b a₀)).elim) (fun h ↦ (h (Finset.mem_univ a₀)).elim),
        show (Fintype.card α : ℂ) = 1 by exact_mod_cast hcard1.symm]
      simp only [div_one, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hlp_eval (r : ℝ) (hr : 0 < r) (h : α → ℂ) : uniformLpNorm r h = ‖h a₀‖ := by
      rw [uniformLpNorm_apply, uniformExpect_apply,
        show (Fintype.card α : ℝ) = 1 by exact_mod_cast hcard1.symm, div_one,
        Finset.sum_eq_single a₀ (fun b _ hb ↦ (hb (Subsingleton.elim b a₀)).elim)
          (fun h ↦ (h (Finset.mem_univ a₀)).elim),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
    rw [hdep_eq, hlp_eval q_exp hq_exp_pos, hlp_eval p (by linarith)]
  · have hγ_pos : 0 < completeGraphHyperExp (Fintype.card α) := completeGraphHyperExp_pos hq
    have hρ_le_one : ρ ≤ 1 := hρ1.trans (Real.rpow_le_one (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith)) hγ_pos.le)
    let f : α → ℝ := fun a ↦ ‖g a‖
    have hpt_norm : ∀ a : α,
        ‖depolarizingOp ρ g a‖ ≤ (depolarizingOp ρ (fun b ↦ (f b : ℂ)) a).re := by
      intro a
      rw [show (depolarizingOp ρ (fun b ↦ (f b : ℂ)) a).re = ρ * f a + (1 - ρ) * uniformExpect f by
            simp [depolarizingOp_apply, uniformExpect_apply, div_eq_mul_inv, mul_comm],
        depolarizingOp_apply]
      calc ‖(ρ : ℂ) * g a + ((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ))‖
          ≤ ‖(ρ : ℂ) * g a‖ + ‖((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ))‖ :=
              norm_add_le _ _
        _ ≤ ρ * f a + (1 - ρ) * uniformExpect f := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg hρ0, abs_of_nonneg (by linarith), norm_div,
                Complex.norm_natCast, uniformExpect_apply]
              gcongr; exact norm_sum_le Finset.univ g
    have hnorm_le : uniformLpNorm q_exp (depolarizingOp ρ g) ≤
        uniformLpNorm q_exp (fun a ↦ ((depolarizingOp ρ (fun b ↦ (f b : ℂ)) a).re : ℂ)) := by
      rw [uniformLpNorm_apply, uniformLpNorm_apply]
      refine Real.rpow_le_rpow (uniformExpect_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (uniformExpect_mono fun a ↦ ?_) (by positivity)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((norm_nonneg _).trans (hpt_norm a))]
      exact Real.rpow_le_rpow (norm_nonneg _) (hpt_norm a) hq_exp_pos.le
    have hf_norm_eq : uniformLpNorm p (fun a ↦ (f a : ℂ)) = uniformLpNorm p g := by
      rw [uniformLpNorm_apply, uniformLpNorm_apply]; congr 1
      refine (uniformExpect_mono fun a ↦ ?_).antisymm (uniformExpect_mono fun a ↦ ?_)
      all_goals simp [f, Complex.norm_real]
    suffices hreal : uniformLpNorm q_exp
        (fun a ↦ ((depolarizingOp ρ (fun b ↦ (f b : ℂ)) a).re : ℂ)) ≤
        uniformLpNorm p (fun a ↦ (f a : ℂ)) by exact hnorm_le.trans (hreal.trans_eq hf_norm_eq)
    rcases hρ0.eq_or_lt with rfl | hρ_pos
    · have hconst : (fun a : α ↦ ((depolarizingOp 0 (fun b ↦ (f b : ℂ)) a).re : ℂ)) =
          fun _ ↦ ((uniformExpect f : ℝ) : ℂ) := by
        ext a; simp [depolarizingOp_apply, uniformExpect_apply, div_eq_mul_inv, mul_comm]
      have hpt1 : uniformLpNorm 1 (fun _ : α ↦ ((uniformExpect f : ℝ) : ℂ)) ≤
          uniformLpNorm 1 (fun a ↦ (f a : ℂ)) := by
        rw [uniformLpNorm_const zero_lt_one, uniformLpNorm_apply, one_div_one, Real.rpow_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (uniformExpect_nonneg fun _ ↦ norm_nonneg _)]
        refine le_of_eq ?_; congr 1; ext a; simp [f, Complex.norm_real]
      rw [hconst, uniformLpNorm_const hq_exp_pos,
        ← uniformLpNorm_const (α := α) zero_lt_one ((uniformExpect f : ℝ) : ℂ)]
      exact hpt1.trans (uniformLpNorm_mono_exp zero_lt_one (show (1 : ℝ) ≤ p by linarith) _)
    · set t : ℝ := -Real.log ρ
      have ht0 : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hρ0 hρ_le_one)
      have hexp_neg_t : Real.exp (-t) = ρ := by dsimp [t]; rw [neg_neg, Real.exp_log hρ_pos]
      set γ : ℝ := completeGraphHyperExp (Fintype.card α)
      have hq_le_rt : q_exp ≤ 1 + (p - 1) * Real.exp (t / γ) := by
        have hpow : ρ ^ (1 / γ) ≤ (p - 1) / (q_exp - 1) := by
          calc ρ ^ (1 / γ) ≤ (((p - 1) / (q_exp - 1)) ^ γ) ^ (1 / γ) :=
                  Real.rpow_le_rpow hρ0 hρ1 (by positivity)
            _ = (p - 1) / (q_exp - 1) := by
                  rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)),
                    mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
        rw [show ρ ^ (1 / γ) = (Real.exp (t / γ))⁻¹ by
              rw [← hexp_neg_t, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring, ← one_div] at hpow
        have hmul :=
          (div_le_div_iff₀ (Real.exp_pos (t / γ)) (show (0 : ℝ) < q_exp - 1 by linarith)).mp hpow
        linarith
      have hmono := uniformLpNorm_mono_exp hq_exp_pos hq_le_rt
        (fun a ↦ ((depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re : ℂ))
      rw [hexp_neg_t] at hmono; refine hmono.trans ?_; rw [← hexp_neg_t]
      let L : ℝ := uniformLpNorm (1 + (p - 1) * Real.exp (t / γ))
        (fun a ↦ ((depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re : ℂ))
      let R : ℝ := uniformLpNorm p (fun a ↦ (f a : ℂ))
      suffices h_eps : ∀ ε : ℝ, 0 < ε → L ≤ R + ε by
        by_contra hlt; push Not at hlt
        have heps := h_eps ((L - R) / 2) (by dsimp [L, R]; linarith); linarith
      intro ε hε
      let fε : α → ℝ := fun a ↦ f a + ε
      have hstep := depolarizingOp_hypercontractive_pos hq hp1 ht0 (f := fε) (fun _ ↦ by positivity)
      have hL_le : L ≤ uniformLpNorm (1 + (p - 1) * Real.exp (t / γ))
          (fun a ↦ ((depolarizingOp (Real.exp (-t)) (fun b ↦ (fε b : ℂ)) a).re : ℂ)) := by
        dsimp [L]; rw [uniformLpNorm_apply, uniformLpNorm_apply]
        refine Real.rpow_le_rpow (uniformExpect_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (uniformExpect_mono fun a ↦ ?_) (by positivity)
        have h1 : 0 ≤ (depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re := by
          rw [depolarizingOp_ofReal, Complex.ofReal_re]
          have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            (mul_nonneg (by linarith) (uniformExpect_nonneg fun _ ↦ norm_nonneg _))
        have h2 : (depolarizingOp (Real.exp (-t)) (fun b ↦ (f b : ℂ)) a).re ≤
            (depolarizingOp (Real.exp (-t)) (fun b ↦ (fε b : ℂ)) a).re := by
          rw [depolarizingOp_ofReal, Complex.ofReal_re, depolarizingOp_ofReal, Complex.ofReal_re]
          have hmono_e : uniformExpect f ≤ uniformExpect fε :=
            uniformExpect_mono fun b ↦ le_add_of_nonneg_right hε.le
          have hfe_a : f a ≤ fε a := le_add_of_nonneg_right hε.le
          have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [Real.exp_pos (-t)]
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
        exact Real.rpow_le_rpow h1 h2 (by positivity)
      have hR_le : uniformLpNorm p (fun a ↦ (fε a : ℂ)) ≤ R + ε := by
        have htri : (∑ a : α, ‖(fε a : ℂ)‖ ^ p) ^ (1 / p) ≤
            (∑ a : α, ‖(f a : ℂ)‖ ^ p) ^ (1 / p) + (∑ _a : α, ‖(ε : ℂ)‖ ^ p) ^ (1 / p) := by
          have h := Real.Lp_add_le Finset.univ (f := fun a : α ↦ ‖(f a : ℂ)‖)
            (g := fun _ : α ↦ ‖(ε : ℂ)‖) hp1.le
          simp only [abs_of_nonneg (norm_nonneg _)] at h
          have hlhs_eq : (∑ a : α, |‖(f a : ℂ)‖ + ‖(ε : ℂ)‖| ^ p) ^ (1 / p) =
              (∑ a : α, ‖(fε a : ℂ)‖ ^ p) ^ (1 / p) := by
            congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
            dsimp [fε, f]
            rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_pos hε,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖g a‖ + ε)]
          rwa [hlhs_eq] at h
        have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
        have hdiv := div_le_div_of_nonneg_right htri (Real.rpow_nonneg hcard_pos.le (1 / p))
        have hconv (h0 : α → ℂ) :
            (∑ a : α, ‖h0 a‖ ^ p) ^ (1 / p) / (Fintype.card α : ℝ) ^ (1 / p) =
              uniformLpNorm p h0 := by
          rw [uniformLpNorm_apply, uniformExpect_apply,
            Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hcard_pos.le]
        rw [hconv, add_div, hconv] at hdiv
        have hconst_eps :
            (∑ _a : α, ‖(ε : ℂ)‖ ^ p) ^ (1 / p) / (Fintype.card α : ℝ) ^ (1 / p) = ε := by
          rw [hconv, uniformLpNorm_const (by linarith), Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hε]
        linarith
      exact hL_le.trans (hstep.trans hR_le)

private lemma minkowski_sum_rpow {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {a : ι → κ → ℝ} (ha : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, (∑ j ∈ t, a i j) ^ r) ^ (1 / r) ≤ ∑ j ∈ t, (∑ i ∈ s, a i j ^ r) ^ (1 / r) := by
  have hr_pos : 0 < r := by linarith
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · rw [one_div_one]; simp_rw [Real.rpow_one]; exact Finset.sum_comm.le
  set S : ι → ℝ := fun i ↦ ∑ j ∈ t, a i j
  have hS : ∀ i ∈ s, 0 ≤ S i := fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ha i hi j hj
  set L : ℝ := ∑ i ∈ s, S i ^ r
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hS i hi) _
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
  · rw [← hL0, Real.zero_rpow (by positivity : 1 / r ≠ 0)]
    exact Finset.sum_nonneg fun j hj ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi j hj) _) _
  have hL_decomp : L = ∑ j ∈ t, ∑ i ∈ s, a i j * S i ^ (r - 1) := by
    calc L = ∑ i ∈ s, S i * S i ^ (r - 1) := Finset.sum_congr rfl fun i hi ↦ by
          conv_lhs => rw [show r = 1 + (r - 1) by ring,
            Real.rpow_add_of_nonneg (hS i hi) zero_le_one (by linarith), Real.rpow_one]
      _ = ∑ i ∈ s, ∑ j ∈ t, a i j * S i ^ (r - 1) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [S]; rw [Finset.sum_mul]
      _ = ∑ j ∈ t, ∑ i ∈ s, a i j * S i ^ (r - 1) := Finset.sum_comm
  have hL_le : L ≤ (∑ j ∈ t, (∑ i ∈ s, a i j ^ r) ^ (1 / r)) * L ^ ((r - 1) / r) := by
    conv_lhs => rw [hL_decomp]
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hexp_sum : 1 / r + (r - 1) / r = 1 := by field_simp [hr_pos.ne']; ring
    have hstep := holder_sum_nonneg s (f := fun i ↦ a i j ^ r) (g := fun i ↦ S i ^ r)
      (fun i hi ↦ Real.rpow_nonneg (ha i hi j hj) _) (fun i hi ↦ Real.rpow_nonneg (hS i hi) _)
      (by positivity) (div_pos (by linarith) hr_pos) hexp_sum
    change ∑ i ∈ s, (a i j ^ r) ^ (1 / r) * (S i ^ r) ^ ((r - 1) / r) ≤
      (∑ i ∈ s, a i j ^ r) ^ (1 / r) * L ^ ((r - 1) / r) at hstep
    have heq : ∑ i ∈ s, (a i j ^ r) ^ (1 / r) * (S i ^ r) ^ ((r - 1) / r) =
        ∑ i ∈ s, a i j * S i ^ (r - 1) := Finset.sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (ha i hi j hj), ← Real.rpow_mul (hS i hi),
        mul_one_div_cancel hr_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hr_pos.ne']
    rwa [heq] at hstep
  calc L ^ (1 / r) = L ^ (1 : ℝ) * L ^ (-((r - 1) / r)) := by
        rw [← Real.rpow_add hL_pos]; congr 1; field_simp [hr_pos.ne']; ring
    _ = L / L ^ ((r - 1) / r) := by
        rw [Real.rpow_one, Real.rpow_neg hL_nonneg]; exact (div_eq_mul_inv L _).symm
    _ ≤ ∑ j ∈ t, (∑ i ∈ s, a i j ^ r) ^ (1 / r) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)).mpr hL_le

private lemma lq_lp_le_lp_lq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {b : ι → κ → ℝ} (hb : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ b i j) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, (∑ j ∈ t, b i j ^ p) ^ (q / p)) ^ (1 / q) ≤
      (∑ j ∈ t, (∑ i ∈ s, b i j ^ q) ^ (p / q)) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hnn (i : ι) (hi : i ∈ s) : 0 ≤ ∑ j ∈ t, b i j ^ p :=
    Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hb i hi j hj) _
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hnn i hi) _) _)
    (minkowski_sum_rpow s t (a := fun i j ↦ b i j ^ p)
      (fun i hi j hj ↦ Real.rpow_nonneg (hb i hi j hj) _) ((one_le_div hp).mpr hpq))
    (by positivity : (0 : ℝ) ≤ 1 / p)
  have hlhs : ((∑ i ∈ s, (∑ j ∈ t, b i j ^ p) ^ (q / p)) ^ (1 / (q / p))) ^ (1 / p) =
      (∑ i ∈ s, (∑ j ∈ t, b i j ^ p) ^ (q / p)) ^ (1 / q) := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hnn i hi) _)]
    congr 1; field_simp [hp.ne', hq.ne']
  have hrhs : (∑ j ∈ t, (∑ i ∈ s, (b i j ^ p) ^ (q / p)) ^ (1 / (q / p))) ^ (1 / p) =
      (∑ j ∈ t, (∑ i ∈ s, b i j ^ q) ^ (p / q)) ^ (1 / p) := by
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [one_div_div]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (hb i hi j hj), mul_div_cancel₀ _ hp.ne']
  rwa [hlhs, hrhs] at hpow

private lemma prodDepolarizingOp_fin_succ {n : ℕ} {α : Type*} [Fintype α]
    (ρ : ℝ) (f : (Fin (n + 1) → α) → ℂ) (a : α) (y : Fin n → α) :
    prodDepolarizingOp ρ f (Fin.cons a y) =
      depolarizingOp ρ (fun a' ↦ prodDepolarizingOp ρ (fun y' ↦ f (Fin.cons a' y')) y) a := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
    ext i; cases i using Fin.cases <;> simp
  have hsub (s : Finset (Fin n)) (a₀ : α) (y₀ : Fin n → α) :
      finsetDepolarizingOp (s.image Fin.succ) ρ f (Fin.cons a₀ y₀) =
        finsetDepolarizingOp s ρ (fun y' ↦ f (Fin.cons a₀ y')) y₀ := by
    induction s using Finset.induction_on generalizing y₀ with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.image_insert, finsetDepolarizingOp_insert (by simp [hk]),
        finsetDepolarizingOp_insert hk, coordDepolarizingOp_apply, coordDepolarizingOp_apply]
      have hupd (b : α) : Function.update (Fin.cons a₀ y₀ : Fin (n + 1) → α) k.succ b =
          Fin.cons a₀ (Function.update y₀ k b) := by
        ext i; cases i using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        | succ j => simp [Function.update_apply]
      simp_rw [hupd, ih]
  rw [prodDepolarizingOp_def]; dsimp only
  rw [huniv, finsetDepolarizingOp_insert (by simp), coordDepolarizingOp_apply, depolarizingOp_apply]
  have hupd0 (a' : α) : Function.update (Fin.cons a y : Fin (n + 1) → α) 0 a' = Fin.cons a' y := by
    ext i; cases i using Fin.cases <;> simp
  simp_rw [hupd0, hsub Finset.univ, prodDepolarizingOp_def]

private lemma prodDepolarizingOp_hypercontractive_fin {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    {p q_exp ρ : ℝ} (hp1 : 1 < p) (hpq : p ≤ q_exp)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ ((p - 1) / (q_exp - 1)) ^ completeGraphHyperExp (Fintype.card α))
    (f : (Fin n → α) → ℂ) :
    uniformLpNorm q_exp (prodDepolarizingOp ρ f) ≤ uniformLpNorm p f := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q_exp := by linarith
  induction n with
  | zero =>
    have hprod0 : prodDepolarizingOp ρ f = f := by
      ext x; rw [prodDepolarizingOp_def]; dsimp only
      rw [(Finset.univ_eq_empty : (Finset.univ : Finset (Fin 0)) = ∅), finsetDepolarizingOp_empty]
    let x₀ : Fin 0 → α := Fin.elim0
    have hlp_eval (r : ℝ) (hr : 0 < r) (h : (Fin 0 → α) → ℂ) : uniformLpNorm r h = ‖h x₀‖ := by
      rw [uniformLpNorm_apply, uniformExpect_apply, show (Fintype.card (Fin 0 → α) : ℝ) = 1 by simp,
        div_one, Finset.sum_eq_single x₀ (fun x _ hx ↦ (hx (funext fun i ↦ Fin.elim0 i)).elim)
          (fun h ↦ (h (Finset.mem_univ x₀)).elim),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
    rw [hprod0, hlp_eval q_exp hq_pos, hlp_eval p hp_pos]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)
    let T_n : α → (Fin n → α) → ℂ := fun a ↦ prodDepolarizingOp ρ (fun y ↦ f (Fin.cons a y))
    have hsplit (r : ℝ) (hr : 0 < r) (G : (Fin (n + 1) → α) → ℂ) :
        uniformLpNorm r G =
          (uniformExpect (fun y : Fin n → α ↦
            uniformLpNorm r (fun a : α ↦ G (Fin.cons a y)) ^ r)) ^ (1 / r) := by
      rw [uniformLpNorm_apply, uniformExpect_apply,
        ← Fintype.sum_equiv e (fun p0 ↦ ‖G (e p0)‖ ^ r) (fun x ↦ ‖G x‖ ^ r) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.sum_comm,
        show (Fintype.card (Fin (n + 1) → α) : ℝ) =
          (Fintype.card (Fin n → α) : ℝ) * (Fintype.card α : ℝ) by simp [pow_succ, mul_comm],
        uniformExpect_apply]
      congr 1; rw [div_eq_mul_inv]; symm; rw [div_eq_mul_inv]; symm
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [uniformLpNorm_apply, ← Real.rpow_mul (uniformExpect_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hr.ne', Real.rpow_one,
        uniformExpect_apply, div_eq_mul_inv, mul_inv]; dsimp [e]; ring
    have hstep1 : uniformLpNorm q_exp (prodDepolarizingOp ρ f) ≤
        (uniformExpect (fun y : Fin n → α ↦
          uniformLpNorm p (fun a : α ↦ T_n a y) ^ q_exp)) ^ (1 / q_exp) := by
      rw [hsplit q_exp hq_pos]
      refine Real.rpow_le_rpow (uniformExpect_nonneg fun _ ↦
        Real.rpow_nonneg (uniformLpNorm_nonneg _ _) _) (uniformExpect_mono fun y ↦ ?_)
        (by positivity)
      refine Real.rpow_le_rpow (uniformLpNorm_nonneg _ _) ?_ hq_pos.le
      rw [show (fun a : α ↦ prodDepolarizingOp ρ f (Fin.cons a y)) =
          depolarizingOp ρ (fun a' : α ↦ T_n a' y) by ext a; exact prodDepolarizingOp_fin_succ ..]
      exact depolarizingOp_hypercontractive hp1 hpq hρ0 hρ1 (fun a' : α ↦ T_n a' y)
    have hstep2 :
        (uniformExpect (fun y : Fin n → α ↦
          uniformLpNorm p (fun a : α ↦ T_n a y) ^ q_exp)) ^ (1 / q_exp) ≤
        (uniformExpect (fun a : α ↦
          uniformLpNorm q_exp (fun y : Fin n → α ↦ T_n a y) ^ p)) ^ (1 / p) := by
      have hcard_a : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
      have hcard_y : (0 : ℝ) < Fintype.card (Fin n → α) := Nat.cast_pos.mpr Fintype.card_pos
      have hscale := mul_le_mul_of_nonneg_right
        (lq_lp_le_lp_lq Finset.univ Finset.univ
          (b := fun y a ↦ ‖T_n a y‖) (fun _ _ _ _ ↦ norm_nonneg _) hp_pos hpq)
        (mul_nonneg (Real.rpow_nonneg hcard_y.le (-(1 / q_exp)))
          (Real.rpow_nonneg hcard_a.le (-(1 / p))))
      have hfactor (ι κ : Type _) [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
          {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ι → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
          (∑ i : ι, (∑ j : κ, w i j ^ a) ^ (b / a)) ^ (1 / b) *
            ((Fintype.card ι : ℝ) ^ (-(1 / b)) * (Fintype.card κ : ℝ) ^ (-(1 / a))) =
            (uniformExpect (fun i : ι ↦
              (uniformExpect (fun j : κ ↦ w i j ^ a)) ^ (b / a))) ^ (1 / b) := by
        have hcard_ι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
        have hcard_κ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
        symm
        have hterm (i : ι) : (uniformExpect (fun j : κ ↦ w i j ^ a)) ^ (b / a) =
            (∑ j : κ, w i j ^ a) ^ (b / a) * (Fintype.card κ : ℝ) ^ (-(b / a)) := by
          rw [uniformExpect_apply,
            Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hw _ _) _) hcard_κ.le,
            Real.rpow_neg hcard_κ.le, div_eq_mul_inv]
        simp_rw [hterm]
        rw [uniformExpect_apply, ← Finset.sum_mul, div_eq_mul_inv, mul_assoc,
          Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hw _ _) _) _)
            (mul_nonneg (Real.rpow_nonneg hcard_κ.le _) (inv_nonneg.mpr hcard_ι.le)),
          Real.mul_rpow (Real.rpow_nonneg hcard_κ.le _) (inv_nonneg.mpr hcard_ι.le),
          ← Real.rpow_mul hcard_κ.le, Real.inv_rpow hcard_ι.le, ← Real.rpow_neg hcard_ι.le,
          mul_comm ((Fintype.card κ : ℝ) ^ _)]
        congr 2; congr 1; field_simp [ha.ne', hb.ne']
      have hL := hfactor (Fin n → α) α hp_pos hq_pos (fun y a ↦ ‖T_n a y‖) (fun _ _ ↦ norm_nonneg _)
      have hR := hfactor α (Fin n → α) hq_pos hp_pos (fun a y ↦ ‖T_n a y‖) (fun _ _ ↦ norm_nonneg _)
      simp_rw [uniformLpNorm_apply, ← Real.rpow_mul (uniformExpect_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_eq_div]
      rw [mul_comm ((Fintype.card α : ℝ) ^ _)] at hR; rwa [hL, hR] at hscale
    have hstep3 :
        (uniformExpect (fun a : α ↦
          uniformLpNorm q_exp (fun y : Fin n → α ↦ T_n a y) ^ p)) ^ (1 / p) ≤
        uniformLpNorm p f := by
      have hback : uniformLpNorm p f =
          (uniformExpect (fun a : α ↦
            uniformLpNorm p (fun y : Fin n → α ↦ f (Fin.cons a y)) ^ p)) ^ (1 / p) := by
        rw [uniformLpNorm_apply, uniformExpect_apply,
          ← Fintype.sum_equiv e (fun p0 ↦ ‖f (e p0)‖ ^ p) (fun x ↦ ‖f x‖ ^ p) (fun _ ↦ rfl),
          Fintype.sum_prod_type,
          show (Fintype.card (Fin (n + 1) → α) : ℝ) =
            (Fintype.card α : ℝ) * (Fintype.card (Fin n → α) : ℝ) by simp [pow_succ, mul_comm],
          uniformExpect_apply]
        congr 1; rw [div_eq_mul_inv]; symm; rw [div_eq_mul_inv]; symm
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [uniformLpNorm_apply, ← Real.rpow_mul (uniformExpect_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
          uniformExpect_apply, div_eq_mul_inv, mul_inv]; dsimp [e]; ring
      rw [hback]
      refine Real.rpow_le_rpow (uniformExpect_nonneg fun _ ↦
        Real.rpow_nonneg (uniformLpNorm_nonneg _ _) _) (uniformExpect_mono fun a ↦ ?_)
        (by positivity)
      exact Real.rpow_le_rpow (uniformLpNorm_nonneg _ _)
        (ih (fun y ↦ f (Fin.cons a y))) hp_pos.le
    exact hstep1.trans (hstep2.trans hstep3)

/-- **Product hypercontractivity for the complete-graph depolarizing semigroup**:
for every finite index type `ι`, nonempty finite alphabet `α`, $1 < p \le q_{\mathrm{exp}}$, and
$0 \le \rho \le
\bigl((p - 1)/(q_{\mathrm{exp}} - 1)\bigr)^{q / (4(q - 1)\alpha_{\mathrm{LSI}}(q))}$,
$\|T_\rho^{\otimes |\iota|} f\|_{L^{q_{\mathrm{exp}}}(\pi^{\otimes |\iota|})} \le
\|f\|_{L^p(\pi^{\otimes |\iota|})}$. -/
public theorem prodDepolarizingOp_hypercontractive {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {p q_exp ρ : ℝ} (hp1 : 1 < p) (hpq : p ≤ q_exp)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ ((p - 1) / (q_exp - 1)) ^ completeGraphHyperExp (Fintype.card α))
    (f : (ι → α) → ℂ) :
    uniformLpNorm q_exp (prodDepolarizingOp ρ f) ≤ uniformLpNorm p f := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.piCongrLeft' (fun _ ↦ α) eι
  have hcomm_finset (s : Finset (Fin (Fintype.card ι))) (z : Fin (Fintype.card ι) → α) :
      finsetDepolarizingOp (s.map eι.toEmbedding) ρ f (ePi z) =
        finsetDepolarizingOp s ρ (fun z' ↦ f (ePi z')) z := by
    induction s using Finset.induction_on generalizing z with
    | empty => simp
    | @insert k s hk ih =>
      have hk_map : eι.toEmbedding k ∉ s.map eι.toEmbedding :=
        Finset.mem_map.not.mpr (by rintro ⟨j, hj, hjeq⟩; exact hk (eι.injective hjeq ▸ hj))
      rw [Finset.map_insert, finsetDepolarizingOp_insert hk_map, finsetDepolarizingOp_insert hk,
        coordDepolarizingOp_apply, coordDepolarizingOp_apply]
      have hupd (b : α) : Function.update (ePi z) (eι k) b = ePi (Function.update z k b) := by
        ext i; rw [← eι.apply_symm_apply i]; dsimp [ePi]
        simp only [Equiv.piCongrLeft'_apply, Function.update_apply, eι.injective.eq_iff,
          Equiv.symm_apply_apply]
      simp only [Equiv.coe_toEmbedding, hupd, ih]
  have hlp_equiv (r : ℝ) (G : (ι → α) → ℂ) :
      uniformLpNorm r G = uniformLpNorm r (fun z ↦ G (ePi z)) := by
    rw [uniformLpNorm_apply, uniformLpNorm_apply, uniformExpect_apply, uniformExpect_apply,
      Fintype.card_congr ePi,
      Fintype.sum_equiv ePi (fun z ↦ ‖G (ePi z)‖ ^ r) (fun x ↦ ‖G x‖ ^ r) (fun _ ↦ rfl)]
  rw [hlp_equiv q_exp, hlp_equiv p,
    show (fun z ↦ prodDepolarizingOp ρ f (ePi z)) = prodDepolarizingOp ρ (fun z' ↦ f (ePi z')) by
      ext z; rw [prodDepolarizingOp_def, prodDepolarizingOp_def,
        ← show (Finset.univ : Finset (Fin (Fintype.card ι))).map eι.toEmbedding = Finset.univ from
          Finset.eq_univ_of_forall fun i ↦ Finset.mem_map.mpr
            ⟨eι.symm i, Finset.mem_univ _, eι.apply_symm_apply i⟩]
      exact hcomm_finset Finset.univ z]
  exact prodDepolarizingOp_hypercontractive_fin hp1 hpq hρ0 hρ1 (fun z' ↦ f (ePi z'))

/-- **Sharpness witness for complete-graph product hypercontractivity**: on `Fin 1 → Fin 2`,
for any valid parameters `1 < p ≤ q_exp` and `0 ≤ ρ ≤ ((p - 1)/(q_exp - 1)) ^ γ(2)`, the constant
function `1` is nonzero and achieves exact equality in `prodDepolarizingOp_hypercontractive`. -/
public theorem exists_completeGraph_hypercontractivity_equality {p q_exp ρ : ℝ}
    (hp1 : 1 < p) (hpq : p ≤ q_exp) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ ((p - 1) / (q_exp - 1)) ^ completeGraphHyperExp (Fintype.card (Fin 2))) :
    ∃ f : (Fin 1 → Fin 2) → ℂ, f ≠ 0 ∧
      uniformLpNorm q_exp (prodDepolarizingOp ρ f) = uniformLpNorm p f := by
  refine ⟨fun _ ↦ 1, fun h0 ↦ by simpa using congr_fun h0 (fun _ ↦ 0), ?_⟩
  refine le_antisymm (prodDepolarizingOp_hypercontractive hp1 hpq hρ0 hρ1 _) ?_
  rw [show prodDepolarizingOp ρ (fun _ : Fin 1 → Fin 2 ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) by
        ext x; exact prodDepolarizingOp_const ρ 1 x,
    uniformLpNorm_const (by linarith : 0 < q_exp), uniformLpNorm_const (by linarith : 0 < p)]

/-- **Nonconstant equality witness for complete-graph product hypercontractivity**: on
`Fin 1 → Fin 2` at the endpoint `p = 2`, `q_exp = 2`, and `ρ = 1`, the nonconstant sign function
`f x = if x 0 = 0 then 1 else -1` has strictly positive `L^2` norm and satisfies exact
hypercontractivity equality. -/
public theorem exists_completeGraph_hypercontractivity_nontrivial_equality :
    ∃ f : (Fin 1 → Fin 2) → ℂ, (∃ x y : Fin 1 → Fin 2, f x ≠ f y) ∧
      0 < uniformLpNorm 2 f ∧
      (1 : ℝ) = ((2 - 1) / (2 - 1)) ^ completeGraphHyperExp (Fintype.card (Fin 2)) ∧
      uniformLpNorm 2 (prodDepolarizingOp 1 f) = uniformLpNorm 2 f := by
  let f : (Fin 1 → Fin 2) → ℂ := fun x ↦ if x 0 = 0 then 1 else -1
  have hprod1 : prodDepolarizingOp 1 f = f := by
    ext x
    rw [prodDepolarizingOp_def]
    dsimp only
    rw [show (Finset.univ : Finset (Fin 1)) = insert (0 : Fin 1) ∅ by decide,
      finsetDepolarizingOp_insert (by decide), finsetDepolarizingOp_empty,
      coordDepolarizingOp_apply]
    simp
  have hnorm2 : uniformLpNorm 2 f = 1 := by
    rw [uniformLpNorm_def]
    have hpt : ∀ x : Fin 1 → Fin 2, ‖f x‖ ^ (2 : ℝ) = 1 := fun x ↦ by
      dsimp [f]
      split_ifs <;> simp
    simp only [hpt, uniformExpect_const, Real.one_rpow]
  refine ⟨f, ⟨fun _ ↦ 0, fun _ ↦ 1, by dsimp [f]; norm_num⟩, ?_, ?_, ?_⟩
  · rw [hnorm2]; norm_num
  · norm_num
  · rw [hprod1]

/-- **Sharpness counterexample above the hypercontractive threshold**: on `Fin 1 → Fin 2` with
`p = 2`, `q_exp = 4`, and `ρ = 2 / 3`, the threshold `((2 - 1) / (4 - 1)) ^ γ(2)` is strictly
less than `2 / 3`, and `f x = if x 0 = 0 then 3 / 2 else 1 / 2` violates the $L^2 \to L^4$
hypercontractive inequality (`uniformLpNorm 2 f < uniformLpNorm 4 (prodDepolarizingOp (2 / 3) f)`).
-/
public theorem exists_completeGraph_hypercontractivity_threshold_counterexample :
    ∃ f : (Fin 1 → Fin 2) → ℂ,
      (((2 : ℝ) - 1) / ((4 : ℝ) - 1)) ^ completeGraphHyperExp (Fintype.card (Fin 2)) <
        (2 / 3 : ℝ) ∧
      uniformLpNorm 2 f < uniformLpNorm 4 (prodDepolarizingOp (2 / 3) f) := by
  let f : (Fin 1 → Fin 2) → ℂ := fun x ↦ if x 0 = 0 then (3 / 2 : ℂ) else (1 / 2 : ℂ)
  have hthresh :
      (((2 : ℝ) - 1) / ((4 : ℝ) - 1)) ^ completeGraphHyperExp (Fintype.card (Fin 2)) <
        (2 / 3 : ℝ) := by
    rw [Fintype.card_fin, completeGraphHyperExp_two]
    have hsq : ((((2 : ℝ) - 1) / ((4 : ℝ) - 1)) ^ (1 / 2 : ℝ)) ^ 2 < (2 / 3 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hcoord : prodDepolarizingOp (2 / 3) f =
      fun x : Fin 1 → Fin 2 ↦ if x 0 = 0 then (4 / 3 : ℂ) else (2 / 3 : ℂ) := by
    ext x
    rw [prodDepolarizingOp_def]
    dsimp only
    rw [show (Finset.univ : Finset (Fin 1)) = insert (0 : Fin 1) ∅ by decide,
      finsetDepolarizingOp_insert (by decide), finsetDepolarizingOp_empty,
      coordDepolarizingOp_apply, Fin.sum_univ_two, Fintype.card_fin]
    by_cases hx0 : x 0 = 0
    · simp [f, hx0]; norm_num
    · simp [f, hx0]; norm_num
  let e1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun a _ ↦ a
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl }
  have hl2_pow4 : uniformLpNorm 2 f ^ 4 = 25 / 16 := by
    have hexp : uniformExpect (fun x : Fin 1 → Fin 2 ↦ ‖f x‖ ^ (2 : ℝ)) = 5 / 4 := by
      rw [uniformExpect_def]; dsimp only
      rw [← Fintype.sum_equiv e1 _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      have hf0 : ‖f (e1 0)‖ = 3 / 2 := by
        dsimp [f, e1]; norm_num
      have hf1 : ‖f (e1 1)‖ = 1 / 2 := by
        dsimp [f, e1]; norm_num
      rw [hf0, hf1]
      simp [Fintype.card_pi, Fintype.card_fin]
      norm_num
    rw [uniformLpNorm_def]; dsimp only
    rw [hexp, ← Real.rpow_natCast ((5 / 4 : ℝ) ^ (1 / 2 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hl4_pow4 : uniformLpNorm 4 (prodDepolarizingOp (2 / 3) f) ^ 4 = 136 / 81 := by
    have hexp : uniformExpect (fun x : Fin 1 → Fin 2 ↦ ‖prodDepolarizingOp (2 / 3) f x‖ ^ (4 : ℝ)) =
        136 / 81 := by
      rw [hcoord, uniformExpect_def]; dsimp only
      rw [← Fintype.sum_equiv e1 _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      have hg0 : ‖if e1 0 0 = (0 : Fin 2) then (4 / 3 : ℂ) else (2 / 3 : ℂ)‖ = 4 / 3 := by
        dsimp [e1]; norm_num
      have hg1 : ‖if e1 1 0 = (0 : Fin 2) then (4 / 3 : ℂ) else (2 / 3 : ℂ)‖ = 2 / 3 := by
        dsimp [e1]; norm_num
      rw [hg0, hg1]
      simp [Fintype.card_pi, Fintype.card_fin]
      norm_num
    rw [uniformLpNorm_def]; dsimp only
    rw [hexp, ← Real.rpow_natCast ((136 / 81 : ℝ) ^ (1 / 4)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt_pow4 : uniformLpNorm 2 f ^ 4 < uniformLpNorm 4 (prodDepolarizingOp (2 / 3) f) ^ 4 := by
    rw [hl2_pow4, hl4_pow4]
    norm_num
  exact ⟨f, hthresh,
    lt_of_pow_lt_pow_left₀ 4 (uniformLpNorm_nonneg _ _) hlt_pow4⟩

end Hypercontractivity

end ProbabilityTheory
