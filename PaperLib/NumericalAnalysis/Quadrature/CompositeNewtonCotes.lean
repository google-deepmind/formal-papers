module

public import PaperLib.NumericalAnalysis.Quadrature.SteffensenKernel

import PaperLib.NumericalAnalysis.Quadrature.TwoPointHermite
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Error Formula for Even-Order Composite Closed Newton–Cotes Quadrature

Steffensen's exact remainder formula, uniform derivative error bound, and Simpson specialization
for even-order (`Q ≥ 2`, `Even Q`) closed Newton–Cotes quadrature on `[0, Q]` and composite
intervals `[a, b]`:

1. **Single-panel error formula `Quadrature.exists_integral_sub_closedNewtonCotes_unit_eq`**:
   for even `Q ≥ 2` and `g ∈ C^{Q + 2}([0, Q])`, proves there exists `η ∈ (0, Q)` such that
   $$\int_0^Q g(x)\,dx - \sum_{j = 0}^Q W_j^Q g(j)
     = -\frac{g^{(Q + 2)}(\eta)}{(Q + 2)!} \int_0^Q G_Q(y)\,dy$$
   via removable-quotient $C^1$ regularity at the nodes, integration by parts against the
   strictly positive Steffensen kernel $G_Q$, the strict weighted mean value theorem, and
   generalized Rolle multiplicity reduction.
2. **Composite error formula and bounds**:
   - `Quadrature.exists_integral_sub_compositeNewtonCotes_eq`: for even `Q ≥ 2`, `N ≥ 1`,
     `a < b`, and `f ∈ C^{Q + 2}([a, b])`, there exists `η ∈ (a, b)` such that
     $$\int_a^b f(x)\,dx - \mathrm{CNC}_{Q, N}(f; a, b)
       = -\frac{h^{Q + 3} N f^{(Q + 2)}(\eta)}{(Q + 2)!} \int_0^Q G_Q(y)\,dy$$
     where $h = (b - a) / (Q N)$.
   - `Quadrature.abs_integral_sub_compositeNewtonCotes_le`: uniform $L^\infty$ derivative bound.
   - `Quadrature.compositeNewtonCotes_two_error`: $Q = 2$ Simpson specialization
     $-h^5 N f^{(4)}(\eta) / 90$.

## Main declarations

* `Quadrature.exists_integral_sub_closedNewtonCotes_unit_eq`: exact Steffensen remainder on
  `[0, Q]` for even `Q ≥ 2`.
* `Quadrature.exists_integral_sub_compositeNewtonCotes_eq`: exact composite remainder on `[a, b]`
  for even `Q ≥ 2` and `N ≥ 1`.
* `Quadrature.abs_integral_sub_compositeNewtonCotes_le`: uniform derivative bound on `[a, b]`.
* `Quadrature.compositeNewtonCotes_two_error`: composite Simpson `Q = 2` specialization.

## References

* A. H. Nzokem, *Enhanced Fractional Fourier Transform (FRFT) scheme based on closed
  Newton-Cotes rules*, arXiv:2311.16379 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Quadrature

/-! ### 1. Removable-Quotient Regularity, Weighted MVT, and Generalized Rolle -/

private lemma poly_eval_cont (p : ℝ[X]) : Continuous (fun t : ℝ ↦ p.eval t) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (p.contDiff_aeval (𝕜 := ℝ) 0).continuous

private lemma poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ p.eval t) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private lemma cauchy_mvt_diff_quotient {φ : ℝ → ℝ} {a b k : ℝ}
    (hk : k ∈ Set.Icc a b) (hφ0 : φ k = 0) (hcont1 : ContinuousOn φ (Set.Icc a b))
    (hcont2 : ContinuousOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b))
    (hderiv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (derivWithin φ (Set.Icc a b) x) x)
    (hderiv2 : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (derivWithin φ (Set.Icc a b))
        (iteratedDerivWithin 2 φ (Set.Icc a b) x) x)
    {y : ℝ} (hy : y ∈ Set.Icc a b) (hyk : y ≠ k) :
    ∃ c ∈ Set.Ioo (min k y) (max k y),
      ((y - k) * derivWithin φ (Set.Icc a b) y - φ y) / (y - k) ^ 2 =
        (1 / 2 : ℝ) * iteratedDerivWithin 2 φ (Set.Icc a b) c := by
  set φ' := derivWithin φ (Set.Icc a b)
  set φ'' := iteratedDerivWithin 2 φ (Set.Icc a b)
  let f₁ : ℝ → ℝ := fun t ↦ (t - k) * φ' t - φ t
  let v : ℝ → ℝ := fun t ↦ (t - k) ^ 2
  have hf₁_cont : ContinuousOn f₁ (Set.Icc a b) :=
    ((continuous_id.sub continuous_const).continuousOn.mul hcont2).sub hcont1
  have hv_cont : ContinuousOn v (Set.Icc a b) := by fun_prop
  have hf₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f₁ ((t - k) * φ'' t) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id' t).sub_const k).mul (hderiv2 t ht)
    convert h1.sub (hderiv1 t ht) using 1
    ring
  have hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (2 * (t - k)) t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).sub_const k).pow 2 using 1
    ring
  have hfk : f₁ k = 0 := by simp [f₁, hφ0]
  have hvk : v k = 0 := by simp [v]
  have hyk2 : (y - k) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hyk)
  rcases lt_or_gt_of_ne hyk with hyk' | hky
  · have hsub_Icc : Set.Icc y k ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hk.2
    have hsub_Ioo : Set.Ioo y k ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hk.2⟩
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f₁ (fun t ↦ (t - k) * φ'' t)
      hyk' (hf₁_cont.mono hsub_Icc) (fun t ht ↦ hf₁_deriv t (hsub_Ioo ht)) v (fun t ↦ 2 * (t - k))
      (hv_cont.mono hsub_Icc) (fun t ht ↦ hv_deriv t (hsub_Ioo ht))
    have hck : c - k ≠ 0 := by linarith [hc.2]
    rw [hfk, zero_sub, hvk, zero_sub] at hratio
    have hmul0 : (v y * φ'' c - f₁ y * 2) * (c - k) = 0 := by
      linear_combination -hratio
    have hrel : v y * φ'' c - f₁ y * 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right hck
    refine ⟨c, by simpa [min_eq_right hyk'.le, max_eq_left hyk'.le] using hc, ?_⟩
    dsimp only [v, f₁] at hrel
    field_simp [hyk2]
    linarith
  · have hsub_Icc : Set.Icc k y ⊆ Set.Icc a b := Set.Icc_subset_Icc hk.1 hy.2
    have hsub_Ioo : Set.Ioo k y ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_le_of_lt hk.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f₁ (fun t ↦ (t - k) * φ'' t)
      hky (hf₁_cont.mono hsub_Icc) (fun t ht ↦ hf₁_deriv t (hsub_Ioo ht)) v (fun t ↦ 2 * (t - k))
      (hv_cont.mono hsub_Icc) (fun t ht ↦ hv_deriv t (hsub_Ioo ht))
    have hck : c - k ≠ 0 := by linarith [hc.1]
    rw [hfk, sub_zero, hvk, sub_zero] at hratio
    have hmul0 : (v y * φ'' c - f₁ y * 2) * (c - k) = 0 := by
      linear_combination hratio
    have hrel : v y * φ'' c - f₁ y * 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right hck
    refine ⟨c, by simpa [min_eq_left hky.le, max_eq_right hky.le] using hc, ?_⟩
    dsimp only [v, f₁] at hrel
    field_simp [hyk2]
    linarith

private lemma mvt_quotient {φ : ℝ → ℝ} {a b k : ℝ} (hk : k ∈ Set.Icc a b) (hφ0 : φ k = 0)
    (hcont1 : ContinuousOn φ (Set.Icc a b))
    (hderiv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (derivWithin φ (Set.Icc a b) x) x)
    {y : ℝ} (hy : y ∈ Set.Icc a b) (hyk : y ≠ k) :
    ∃ c ∈ Set.Ioo (min k y) (max k y),
      φ y / (y - k) = derivWithin φ (Set.Icc a b) c := by
  set φ' := derivWithin φ (Set.Icc a b)
  rcases lt_or_gt_of_ne hyk with hyk' | hky
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hyk'
      (hcont1.mono (Set.Icc_subset_Icc hy.1 hk.2))
      (fun t ht ↦ hderiv1 t ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hk.2⟩)
    rw [hφ0] at hslope
    have hneg : (0 - φ y) / (k - y) = φ y / (y - k) := by
      have h1 : k - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyk)
      have h2 : y - k ≠ 0 := sub_ne_zero.mpr hyk
      field_simp [h1, h2]
      ring
    exact ⟨c, by simpa [min_eq_right hyk'.le, max_eq_left hyk'.le] using hc,
      (hslope.trans hneg).symm⟩
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hky
      (hcont1.mono (Set.Icc_subset_Icc hk.1 hy.2))
      (fun t ht ↦ hderiv1 t ⟨lt_of_le_of_lt hk.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
    rw [hφ0, sub_zero] at hslope
    exact ⟨c, by simpa [min_eq_left hky.le, max_eq_right hky.le] using hc, hslope.symm⟩

private lemma contDiffOn_iteratedDerivWithin_hasDerivAt {m : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ m f (Set.Icc a b)) {j : ℕ} (hj : j < m) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (iteratedDerivWithin j f (Set.Icc a b))
      (iteratedDerivWithin (j + 1) f (Set.Icc a b) x) x := by
  have hd := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)
  rw [iteratedDerivWithin_succ]
  have hmem : Set.Icc a b ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  exact ((hd.differentiableAt hmem).hasDerivAt).congr_deriv (derivWithin_of_mem_nhds hmem).symm

private lemma exists_node_of_mem_Icc_near {Q k : ℕ} {y : ℝ}
    (hy : |y - (k : ℝ)| < 1 / 2) :
    (newtonCotesPoly Q k).eval y ≠ 0 ∧ ∀ j ≤ Q, j ≠ k → y ≠ (j : ℝ) := by
  have hne : ∀ j : ℕ, j ≠ k → y ≠ (j : ℝ) := fun j hjk heq ↦ by
    subst heq
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)] at hy
      linarith
    · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)] at hy
      linarith
  refine ⟨?_, fun j _ hjk ↦ hne j hjk⟩
  rw [newtonCotesPoly_eval]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hne j (Finset.mem_erase.mp hj).1)

private lemma nodePoly_deriv_eq_at_node {Q k : ℕ} (hk : k ≤ Q) :
    (newtonCotesNodePoly Q).derivative.eval (k : ℝ) = (newtonCotesPoly Q k).eval (k : ℝ) ∧
      (Polynomial.derivative^[2] (newtonCotesNodePoly Q)).eval (k : ℝ) =
        2 * (newtonCotesPoly Q k).derivative.eval (k : ℝ) := by
  have h1 := congrArg Polynomial.derivative (newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly_poly hk)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at h1
  have h2 := congrArg Polynomial.derivative h1
  rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at h2
  have hev1 := congrArg (Polynomial.eval (k : ℝ)) h1
  have hev2 := congrArg (Polynomial.eval (k : ℝ)) h2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev1 hev2
  refine ⟨hev1, ?_⟩
  change (newtonCotesNodePoly Q).derivative.derivative.eval (k : ℝ) = _
  linarith

private lemma newtonCotesPoly_eval_self_ne_zero {Q k : ℕ} (hk : k ≤ Q) :
    (newtonCotesPoly Q k).eval (k : ℝ) ≠ 0 := by
  rw [newtonCotesPoly_eval_self hk]
  have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hf2 : ((Q - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hpow : (-1 : ℝ) ^ (Q - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  positivity

private lemma deriv_quot_eq_near_node {Q k : ℕ} (hk : k ≤ Q) (φ φ' : ℝ → ℝ) {x : ℝ}
    (hx : x ≠ (k : ℝ)) (hωk : (newtonCotesPoly Q k).eval x ≠ 0) :
    let ω := fun t ↦ (newtonCotesNodePoly Q).eval t
    let ω' := fun t ↦ (newtonCotesNodePoly Q).derivative.eval t
    let ωk := fun t ↦ (newtonCotesPoly Q k).eval t
    let ωk' := fun t ↦ (newtonCotesPoly Q k).derivative.eval t
    (φ' x * ω x - φ x * ω' x) / (ω x) ^ 2 =
      (((x - (k : ℝ)) * φ' x - φ x) / (x - (k : ℝ)) ^ 2) / ωk x -
        (φ x / (x - (k : ℝ))) * ωk' x / (ωk x) ^ 2 := by
  intro ω ω' ωk ωk'
  have hωx : ω x = (x - (k : ℝ)) * ωk x := newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly hk x
  have h1 := congrArg Polynomial.derivative (newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly_poly hk)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at h1
  have hω'x : ω' x = ωk x + (x - (k : ℝ)) * ωk' x := by
    simpa [ω', ωk, ωk', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using congrArg (Polynomial.eval x) h1
  have hxk : x - (k : ℝ) ≠ 0 := sub_ne_zero.mpr hx
  have hωk' : ωk x ≠ 0 := hωk
  rw [hωx, hω'x]
  field_simp [hxk, hωk']
  ring

private lemma mem_Icc_and_dist_lt_of_mem_Ioo {a b k y c δ : ℝ} (hk : k ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hyk : y ≠ k) (hyδ : dist y k < δ)
    (hc : c ∈ Set.Ioo (min k y) (max k y)) :
    c ∈ Set.Icc a b ∧ dist c k < δ := by
  refine ⟨⟨le_trans (le_min hk.1 hy.1) hc.1.le, le_trans hc.2.le (max_le hk.2 hy.2)⟩, ?_⟩
  rw [Real.dist_eq] at hyδ ⊢
  rcases lt_or_gt_of_ne hyk with hlt | hgt
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc
    rw [abs_of_neg (sub_neg.mpr hc.2)]
    rw [abs_of_neg (sub_neg.mpr hlt)] at hyδ
    linarith [hc.1]
  · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hc
    rw [abs_of_pos (sub_pos.mpr hc.1)]
    rw [abs_of_pos (sub_pos.mpr hgt)] at hyδ
    linarith [hc.2]

private lemma continuousWithinAt_of_mvt_quotient {φ : ℝ → ℝ} {a b k : ℝ} (hk : k ∈ Set.Icc a b)
    (hφ0 : φ k = 0) (hcont1 : ContinuousOn φ (Set.Icc a b))
    (hcont2 : ContinuousOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b))
    (hderiv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (derivWithin φ (Set.Icc a b) x) x) :
    ContinuousWithinAt
      (fun t ↦ if t = k then derivWithin φ (Set.Icc a b) k else φ t / (t - k))
      (Set.Icc a b) k := by
  set φ' := derivWithin φ (Set.Icc a b)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont2 k hk) ε hε
  refine ⟨δ, hδ, fun y hy hyδ ↦ ?_⟩
  by_cases hyk : y = k
  · simp [hyk, hε]
  · simp only [hyk, ↓reduceIte]
    obtain ⟨c, hc, hslope⟩ := mvt_quotient hk hφ0 hcont1 hderiv1 hy hyk
    obtain ⟨hc_mem, hc_dist⟩ := mem_Icc_and_dist_lt_of_mem_Ioo hk hy hyk hyδ hc
    rw [hslope]
    exact hball hc_mem hc_dist

private lemma continuousWithinAt_of_cauchy_mvt {φ : ℝ → ℝ} {a b k : ℝ}
    (hk : k ∈ Set.Icc a b) (hφ0 : φ k = 0) (hcont1 : ContinuousOn φ (Set.Icc a b))
    (hcont2 : ContinuousOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b))
    (hcont3 : ContinuousOn (iteratedDerivWithin 2 φ (Set.Icc a b)) (Set.Icc a b))
    (hderiv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (derivWithin φ (Set.Icc a b) x) x)
    (hderiv2 : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (derivWithin φ (Set.Icc a b))
        (iteratedDerivWithin 2 φ (Set.Icc a b) x) x) :
    ContinuousWithinAt
      (fun t ↦ if t = k then (1 / 2 : ℝ) * iteratedDerivWithin 2 φ (Set.Icc a b) k
        else ((t - k) * derivWithin φ (Set.Icc a b) t - φ t) / (t - k) ^ 2)
      (Set.Icc a b) k := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousOn_const.mul hcont3) k hk) ε hε
  refine ⟨δ, hδ, fun y hy hyδ ↦ ?_⟩
  by_cases hyk : y = k
  · simp [hyk, hε]
  · simp only [hyk, ↓reduceIte]
    obtain ⟨c, hc, hslope⟩ :=
      cauchy_mvt_diff_quotient hk hφ0 hcont1 hcont2 hderiv1 hderiv2 hy hyk
    obtain ⟨hc_mem, hc_dist⟩ := mem_Icc_and_dist_lt_of_mem_Ioo hk hy hyk hyδ hc
    rw [hslope]
    exact hball hc_mem hc_dist

private lemma iteratedDerivWithin_polynomial {a b : ℝ} (hab : a < b) (n : ℕ) (p : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin n (fun t ↦ p.eval t) (Set.Icc a b) c =
      (Polynomial.derivative^[n] p).eval c := by
  induction n generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ']
    have hcongr : Set.EqOn (derivWithin (fun t ↦ p.eval t) (Set.Icc a b))
        (fun t ↦ p.derivative.eval t) (Set.Icc a b) := fun t ht ↦
      ((Polynomial.hasDerivAt p t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)
    rw [iteratedDerivWithin_congr hcongr hc, ih p.derivative, Function.iterate_succ_apply]

private lemma iteratedDeriv_comp_affine_Ioo {n : ℕ} {f : ℝ → ℝ} {a b x₀ h : ℝ}
    (hf : ContDiffOn ℝ n f (Set.Ioo a b)) :
    ∀ k ≤ n, ∀ y : ℝ, x₀ + h * y ∈ Set.Ioo a b →
      iteratedDeriv k (fun z ↦ f (x₀ + h * z)) y = h ^ k * iteratedDeriv k f (x₀ + h * y)
  | 0, _, y, _ => by simp
  | k + 1, hk, y, hy => by
    have hinv : Continuous (fun z : ℝ ↦ x₀ + h * z) := by fun_prop
    have hopen : IsOpen {z : ℝ | x₀ + h * z ∈ Set.Ioo a b} := isOpen_Ioo.preimage hinv
    have hev : iteratedDeriv k (fun z ↦ f (x₀ + h * z)) =ᶠ[nhds y]
        fun z ↦ h ^ k * iteratedDeriv k f (x₀ + h * z) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : ℝ | x₀ + h * z ∈ Set.Ioo a b}, hopen.mem_nhds hy, fun z hz ↦
          iteratedDeriv_comp_affine_Ioo hf k (by omega) z hz⟩
    have hd_f : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (x₀ + h * y))
        (x₀ + h * y) := by
      have hd := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : k < n))
        isOpen_Ioo.uniqueDiffOn
      have heq : iteratedDerivWithin k f (Set.Ioo a b) =ᶠ[nhds (x₀ + h * y)] iteratedDeriv k f :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hy, fun w hw ↦
            iteratedDerivWithin_of_isOpen isOpen_Ioo hw⟩
      rw [iteratedDeriv_succ]
      exact ((hd.differentiableAt (isOpen_Ioo.mem_nhds hy)).congr_of_eventuallyEq
        heq.symm).hasDerivAt
    have hlin : HasDerivAt (fun z : ℝ ↦ x₀ + h * z) h y := by
      simpa using ((hasDerivAt_id' y).const_mul h).const_add x₀
    have hcomp : HasDerivAt (fun z : ℝ ↦ h ^ k * iteratedDeriv k f (x₀ + h * z))
        (h ^ k * (iteratedDeriv (k + 1) f (x₀ + h * y) * h)) y :=
      (hd_f.comp y hlin).const_mul (h ^ k)
    rw [iteratedDeriv_succ, (hcomp.congr_of_eventuallyEq hev).deriv]
    ring

private lemma exists_near_Ioo_of_mem_Icc {a b y₀ δ : ℝ} (hab : a < b) (hy₀ : y₀ ∈ Set.Icc a b)
    (hδ : 0 < δ) : ∃ z ∈ Set.Ioo a b, |z - y₀| < δ := by
  rcases eq_or_lt_of_le hy₀.1 with hya | hy_gt
  · rw [hya] at hab
    refine ⟨min ((y₀ + b) / 2) (y₀ + δ / 2), ⟨lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (le_min (by linarith) (by linarith)))]
    exact (sub_le_sub_right (min_le_right _ _) y₀).trans_lt (by linarith)
  · refine ⟨max ((a + y₀) / 2) (y₀ - δ / 2), ⟨lt_max_iff.mpr (Or.inl (by linarith)),
      max_lt (by linarith [hy₀.2]) (by linarith [hy₀.2])⟩, ?_⟩
    rw [abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith)))]
    have hge : y₀ - δ / 2 ≤ max ((a + y₀) / 2) (y₀ - δ / 2) := le_max_right _ _
    linarith

private lemma strict_weighted_mvt_Icc {a b : ℝ} (hab : a < b) {q' G : ℝ → ℝ}
    (hq' : ContinuousOn q' (Set.Icc a b)) (hG_cont : ContinuousOn G (Set.Icc a b))
    (hG_nonneg : ∀ y ∈ Set.Icc a b, 0 ≤ G y) (hG_pos : ∀ y ∈ Set.Ioo a b, 0 < G y) :
    (∀ y ∈ Set.Icc a b, q' y = q' a) ∨
      (∃ m M : ℝ, (∀ y ∈ Set.Icc a b, m ≤ q' y ∧ q' y ≤ M) ∧
        (∃ y₁ ∈ Set.Icc a b, q' y₁ = m) ∧ (∃ y₂ ∈ Set.Icc a b, q' y₂ = M) ∧
        m < (∫ y in a..b, q' y * G y) / (∫ y in a..b, G y) ∧
        (∫ y in a..b, q' y * G y) / (∫ y in a..b, G y) < M) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := isCompact_Icc.exists_isMinOn hne hq'
  obtain ⟨y₂, hy₂_mem, hy₂_max⟩ := isCompact_Icc.exists_isMaxOn hne hq'
  set m := q' y₁
  set M := q' y₂
  by_cases hconst : m = M
  · refine Or.inl fun y hy ↦ ?_
    have h1 : m ≤ q' y := hy₁_min hy
    have h2 : q' y ≤ M := hy₂_max hy
    have ha1 : m ≤ q' a := hy₁_min (Set.left_mem_Icc.mpr hab.le)
    have ha2 : q' a ≤ M := hy₂_max (Set.left_mem_Icc.mpr hab.le)
    linarith
  · have hmM : m < M := lt_of_le_of_ne (hy₁_min hy₂_mem) hconst
    have hI_G : 0 < ∫ y in a..b, G y :=
      intervalIntegral.integral_pos hab hG_cont (fun y hy ↦ hG_nonneg y ⟨hy.1.le, hy.2⟩)
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hG_pos _ ⟨by linarith, by linarith⟩⟩
    have hqG_int : IntervalIntegrable (fun y ↦ q' y * G y) MeasureTheory.volume a b :=
      ((hq'.mul hG_cont).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    have hG_int : IntervalIntegrable G MeasureTheory.volume a b :=
      (hG_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    have hlow_pos : 0 < ∫ y in a..b, (q' y - m) * G y := by
      have hc : ContinuousOn (fun y ↦ (q' y - m) * G y) (Set.Icc a b) :=
        (hq'.sub continuousOn_const).mul hG_cont
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hq' y₂ hy₂_mem)
        ((M - m) / 2) (by linarith)
      obtain ⟨z, hz_Ioo, hz_dist⟩ := exists_near_Ioo_of_mem_Icc hab hy₂_mem hδ
      have hz_Icc : z ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hz_Ioo
      have hqz : (M - m) / 2 < q' z - m := by
        have hbd := hball hz_Icc (by simpa [Real.dist_eq] using hz_dist)
        rw [Real.dist_eq, abs_lt] at hbd
        change -((M - m) / 2) < q' z - q' y₂ ∧ q' z - q' y₂ < (M - m) / 2 at hbd
        change (M - m) / 2 < q' z - q' y₁
        linarith
      refine intervalIntegral.integral_pos hab hc (fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (hy₁_min ⟨hy.1.le, hy.2⟩)) (hG_nonneg y ⟨hy.1.le, hy.2⟩))
        ⟨z, hz_Icc, mul_pos (by linarith) (hG_pos z hz_Ioo)⟩
    have hhigh_pos : 0 < ∫ y in a..b, (M - q' y) * G y := by
      have hc : ContinuousOn (fun y ↦ (M - q' y) * G y) (Set.Icc a b) :=
        (continuousOn_const.sub hq').mul hG_cont
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hq' y₁ hy₁_mem)
        ((M - m) / 2) (by linarith)
      obtain ⟨z, hz_Ioo, hz_dist⟩ := exists_near_Ioo_of_mem_Icc hab hy₁_mem hδ
      have hz_Icc : z ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hz_Ioo
      have hqz : (M - m) / 2 < M - q' z := by
        have hbd := hball hz_Icc (by simpa [Real.dist_eq] using hz_dist)
        rw [Real.dist_eq, abs_lt] at hbd
        change -((M - m) / 2) < q' z - q' y₁ ∧ q' z - q' y₁ < (M - m) / 2 at hbd
        change (M - m) / 2 < q' y₂ - q' z
        linarith
      refine intervalIntegral.integral_pos hab hc (fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (hy₂_max ⟨hy.1.le, hy.2⟩)) (hG_nonneg y ⟨hy.1.le, hy.2⟩))
        ⟨z, hz_Icc, mul_pos (by linarith) (hG_pos z hz_Ioo)⟩
    have hlow_eq : ∫ y in a..b, (q' y - m) * G y =
        (∫ y in a..b, q' y * G y) - m * ∫ y in a..b, G y := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub hqG_int (hG_int.const_mul m),
        intervalIntegral.integral_const_mul]
    have hhigh_eq : ∫ y in a..b, (M - q' y) * G y =
        M * (∫ y in a..b, G y) - ∫ y in a..b, q' y * G y := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (hG_int.const_mul M) hqG_int,
        intervalIntegral.integral_const_mul]
    rw [hlow_eq] at hlow_pos
    rw [hhigh_eq] at hhigh_pos
    refine Or.inr ⟨m, M, fun y hy ↦ ⟨hy₁_min hy, hy₂_max hy⟩, ⟨y₁, hy₁_mem, rfl⟩,
      ⟨y₂, hy₂_mem, rfl⟩, ?_, ?_⟩
    · exact (lt_div_iff₀ hI_G).mpr (by linarith)
    · exact (div_lt_iff₀ hI_G).mpr (by linarith)

private lemma iterate_derivative_add_poly (k : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k generalizing p q with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply, Polynomial.derivative_add, ih]

private lemma iterate_derivative_lin_mul_nodePoly (Q : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ Q)
    (a b : ℝ) :
    Polynomial.derivative^[Q + 2]
        (P + (Polynomial.C a + Polynomial.C b * Polynomial.X) * newtonCotesNodePoly Q) =
      Polynomial.C (((Q + 2).factorial : ℝ) * b) := by
  let R₁ : ℝ[X] := Polynomial.C b * (Polynomial.X * newtonCotesNodePoly Q)
  let R₂ : ℝ[X] := P + Polynomial.C a * newtonCotesNodePoly Q
  have hsplit :
      P + (Polynomial.C a + Polynomial.C b * Polynomial.X) * newtonCotesNodePoly Q = R₁ + R₂ := by
    dsimp only [R₁, R₂]
    ring
  have hR2_deg : R₂.natDegree < Q + 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
      (by rw [natDegree_newtonCotesNodePoly]; omega)
  have hmon : (Polynomial.X * newtonCotesNodePoly Q).Monic :=
    Polynomial.monic_X.mul (monic_newtonCotesNodePoly Q)
  have hdeg : (Polynomial.X * newtonCotesNodePoly Q).natDegree = Q + 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (monic_newtonCotesNodePoly Q).ne_zero,
      Polynomial.natDegree_X, natDegree_newtonCotesNodePoly]
    ring
  have hd0 :
      (Polynomial.derivative^[Q + 2] (Polynomial.X * newtonCotesNodePoly Q)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative _ (Q + 2)).trans (by omega))
  have hbase : Polynomial.derivative^[Q + 2] (Polynomial.X * newtonCotesNodePoly Q) =
      Polynomial.C ((Q + 2).factorial : ℝ) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, nsmul_eq_mul,
      mul_one]
  rw [hsplit, iterate_derivative_add_poly, Polynomial.iterate_derivative_eq_zero hR2_deg, add_zero]
  dsimp only [R₁]
  rw [Polynomial.iterate_derivative_C_mul, hbase, ← Polynomial.C_mul, mul_comm b]

private lemma sum_map_const_one {α : Type*} (l : List α) :
    (l.map fun _ ↦ (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => simp
  | cons _ _ _ => simp [Nat.add_comm]

private lemma generalized_rolle_on_quotient {Q : ℕ} (hQ2 : 2 ≤ Q) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 Q))
    {y : ℝ} (hy0 : 0 < y) (hyQ : y < Q)
    (hω_ne : (newtonCotesNodePoly Q).eval y ≠ 0) :
    let P : ℝ[X] := Lagrange.interpolate Finset.univ (fun j : Fin (Q + 1) ↦ (j : ℝ))
      (fun j ↦ g (j : ℝ))
    let φ : ℝ → ℝ := fun x ↦ g x - P.eval x
    let ω : ℝ → ℝ := fun x ↦ (newtonCotesNodePoly Q).eval x
    let ω' : ℝ → ℝ := fun x ↦ (newtonCotesNodePoly Q).derivative.eval x
    let q'y : ℝ := (derivWithin φ (Set.Icc 0 Q) y * ω y - φ y * ω' y) / (ω y) ^ 2
    ∃ ξ ∈ Set.Icc (0 : ℝ) Q,
      iteratedDerivWithin (Q + 2) g (Set.Icc 0 Q) ξ = ((Q + 2).factorial : ℝ) * q'y := by
  intro P φ ω ω' q'y
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Q) := uniqueDiffOn_Icc hQ_pos
  have hnodes_inj : Function.Injective (fun j : Fin (Q + 1) ↦ (j : ℝ)) := fun i j h ↦
    Fin.ext (Nat.cast_injective h)
  have hφ_cd : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) φ (Set.Icc 0 Q) :=
    hg.sub (poly_eval_contDiff P _).contDiffOn
  have hφ_node : ∀ i ≤ Q, φ (i : ℝ) = 0 := fun i hi ↦ by
    have hev := Lagrange.eval_interpolate_at_node (fun j : Fin (Q + 1) ↦ g (j : ℝ))
      hnodes_inj.injOn (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)
    change P.eval ((⟨i, Nat.lt_succ_of_le hi⟩ : Fin (Q + 1)) : ℝ) = g (i : ℝ) at hev
    simp only [φ, hev, sub_self]
  let qy : ℝ := φ y / ω y
  let R : ℝ[X] := (Polynomial.C qy + Polynomial.C q'y * (Polynomial.X - Polynomial.C y)) *
    newtonCotesNodePoly Q
  let H : ℝ → ℝ := fun x ↦ φ x - R.eval x
  have hH_cd : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) H (Set.Icc 0 Q) :=
    hφ_cd.sub (poly_eval_contDiff R _).contDiffOn
  let k : ℕ := Nat.floor y
  have hk_le : (k : ℝ) ≤ y := Nat.floor_le hy0.le
  have hy_lt : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have hk_ne_y : y ≠ (k : ℝ) := fun heq ↦
    hω_ne (newtonCotesNodePoly_eval_eq_zero_iff.mpr ⟨k, by
      have : (k : ℝ) ≤ (Q : ℝ) := hk_le.trans hyQ.le
      exact_mod_cast this, heq⟩)
  have hk_lt_y : (k : ℝ) < y := lt_of_le_of_ne hk_le (Ne.symm hk_ne_y)
  have hk_lt_Q : k < Q := by
    have : (k : ℝ) < (Q : ℝ) := hk_lt_y.trans hyQ
    exact_mod_cast this
  let leftRoots : List (ℝ × ℕ) := (List.range (k + 1)).map fun i : ℕ ↦ ((i : ℝ), (1 : ℕ))
  let rightRoots : List (ℝ × ℕ) :=
    (List.range' (k + 1) (Q - k)).map fun i : ℕ ↦ ((i : ℝ), (1 : ℕ))
  let roots : List (ℝ × ℕ) := leftRoots ++ [(y, 2)] ++ rightRoots
  have hpair : roots.Pairwise (fun p q ↦ p.1 < q.1) := by
    have hL : leftRoots.Pairwise (fun p q ↦ p.1 < q.1) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h ↦ by dsimp only; exact_mod_cast h
    have hR : rightRoots.Pairwise (fun p q ↦ p.1 < q.1) := by
      rw [List.pairwise_map]
      have hnat : (List.range' (k + 1) (Q - k)).Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
          simpa [List.getElem_range'] using hij
      exact hnat.imp fun h ↦ by dsimp only; exact_mod_cast h
    have hLy : (leftRoots ++ [(y, 2)]).Pairwise (fun p q : ℝ × ℕ ↦ p.1 < q.1) := by
      refine List.pairwise_append.mpr ⟨hL, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      simp only [leftRoots, List.mem_map, List.mem_range] at ha
      simp only [List.mem_singleton] at hb
      rcases ha with ⟨i, hi, rfl⟩
      subst hb
      have hir : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hi
      linarith
    refine List.pairwise_append.mpr ⟨hLy, hR, fun a ha b hb ↦ ?_⟩
    simp only [rightRoots, List.mem_map, List.mem_range'] at hb
    rcases hb with ⟨j, hj, rfl⟩
    have hj_ge : k + 1 ≤ j := by rcases hj with ⟨m, _, rfl⟩; omega
    have hjr : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_ge
    simp only [List.mem_append, leftRoots, List.mem_map, List.mem_range, List.mem_singleton] at ha
    rcases ha with ⟨i, hi, rfl⟩ | rfl
    · have hir : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hi
      linarith
    · exact hy_lt.trans_le hjr
  have hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc (0 : ℝ) Q ∧ 1 ≤ p.2 ∧
      ∀ j < p.2, iteratedDerivWithin j H (Set.Icc 0 Q) p.1 = 0 := by
    intro p hp
    simp only [roots, List.mem_append, leftRoots, rightRoots, List.mem_map, List.mem_range,
      List.mem_range', List.mem_singleton] at hp
    rcases hp with (⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
    · dsimp only
      refine ⟨⟨Nat.cast_nonneg i, by exact_mod_cast (by omega : i ≤ Q)⟩, le_rfl, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      rw [iteratedDerivWithin_zero]
      simp only [H, R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, hφ_node i (by omega),
        newtonCotesNodePoly_eval_node (Q := Q) (i := i) (by omega), mul_zero, sub_self]
    · refine ⟨⟨hy0.le, hyQ.le⟩, by omega, fun j hj ↦ ?_⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [iteratedDerivWithin_zero]
        simp only [H, R, qy, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, add_zero]
        change φ y - (φ y / ω y) * ω y = 0
        rw [div_mul_cancel₀ _ hω_ne, sub_self]
      · rw [iteratedDerivWithin_one]
        have hy_nhds : Set.Icc (0 : ℝ) Q ∈ nhds y := Icc_mem_nhds hy0 hyQ
        have hderiv_φ : HasDerivAt φ (derivWithin φ (Set.Icc 0 Q) y) y := by
          have hd := hφ_cd.differentiableOn (by simp)
          exact ((hd.differentiableAt hy_nhds).hasDerivAt).congr_deriv
            ((hd.differentiableAt hy_nhds).hasDerivAt.hasDerivWithinAt.derivWithin (hu y
              ⟨hy0.le, hyQ.le⟩)).symm
        have hderiv_R : HasDerivAt (fun x ↦ R.eval x) (q'y * ω y + qy * ω' y) y := by
          have h1 : HasDerivAt (fun x : ℝ ↦ qy + q'y * (x - y)) q'y y := by
            convert (((hasDerivAt_id' y).sub_const y).const_mul q'y).const_add qy using 1
            ring
          have h2 : HasDerivAt ω (ω' y) y := Polynomial.hasDerivAt (newtonCotesNodePoly Q) y
          have hmul := h1.mul h2
          simp only [sub_self, mul_zero, add_zero] at hmul
          convert hmul using 1
          ext x
          simp [R, ω]
        have hderiv_H : HasDerivAt H (derivWithin φ (Set.Icc 0 Q) y - (q'y * ω y + qy * ω' y)) y :=
          hderiv_φ.sub hderiv_R
        rw [hderiv_H.hasDerivWithinAt.derivWithin (hu y ⟨hy0.le, hyQ.le⟩)]
        have hωy_ne : ω y ≠ 0 := hω_ne
        dsimp only [q'y, qy]
        field_simp [hωy_ne]
        ring
    · dsimp only
      refine ⟨⟨Nat.cast_nonneg i, by exact_mod_cast (by omega : i ≤ Q)⟩, le_rfl, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      rw [iteratedDerivWithin_zero]
      simp only [H, R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, hφ_node i (by omega),
        newtonCotesNodePoly_eval_node (Q := Q) (i := i) (by omega), mul_zero, sub_self]
  have hmult : (Q + 2) + 1 ≤ (roots.map Prod.snd).sum := by
    simp only [roots, leftRoots, rightRoots, List.map_append, List.map_map, Function.comp_def,
      List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil, sum_map_const_one,
      List.length_range, List.length_range']
    omega
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
    exists_iteratedDerivWithin_eq_zero_of_multiplicity hQ_pos hH_cd roots hpair hmem hmult
  have hp_deg : P.natDegree ≤ Q := by
    have hlt : P.degree < (Finset.univ : Finset (Fin (Q + 1))).card :=
      Lagrange.degree_interpolate_lt _ hnodes_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rcases eq_or_ne P 0 with hP0 | hP0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hP_zero : iteratedDerivWithin (Q + 2) (fun t ↦ P.eval t) (Set.Icc 0 Q) ξ = 0 := by
    rw [iteratedDerivWithin_polynomial hQ_pos (Q + 2) P hξ_mem,
      Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.eval_zero]
  have hR_val : iteratedDerivWithin (Q + 2) (fun t ↦ R.eval t) (Set.Icc 0 Q) ξ =
      ((Q + 2).factorial : ℝ) * q'y := by
    rw [iteratedDerivWithin_polynomial hQ_pos (Q + 2) R hξ_mem]
    have hR_eq : R = 0 + (Polynomial.C (qy - q'y * y) + Polynomial.C q'y * Polynomial.X) *
        newtonCotesNodePoly Q := by
      dsimp only [R]
      simp only [map_sub, map_mul]
      ring
    rw [hR_eq, iterate_derivative_lin_mul_nodePoly Q 0 (by simp), Polynomial.eval_C]
  have hH_sub1 : iteratedDerivWithin (Q + 2) H (Set.Icc 0 Q) ξ =
      iteratedDerivWithin (Q + 2) φ (Set.Icc 0 Q) ξ -
        iteratedDerivWithin (Q + 2) (fun t ↦ R.eval t) (Set.Icc 0 Q) ξ :=
    iteratedDerivWithin_sub hξ_mem hu (hφ_cd ξ hξ_mem)
      (poly_eval_contDiff R _).contDiffWithinAt
  have hφ_sub : iteratedDerivWithin (Q + 2) φ (Set.Icc 0 Q) ξ =
      iteratedDerivWithin (Q + 2) g (Set.Icc 0 Q) ξ -
        iteratedDerivWithin (Q + 2) (fun t ↦ P.eval t) (Set.Icc 0 Q) ξ :=
    iteratedDerivWithin_sub hξ_mem hu (hg ξ hξ_mem)
      (poly_eval_contDiff P _).contDiffWithinAt
  rw [hH_sub1, hφ_sub, hP_zero, sub_zero, hR_val, sub_eq_zero] at hξ_zero
  exact ⟨ξ, hξ_mem, hξ_zero⟩

/-! ### 2. Single-Panel and Composite Error Formulas, Uniform Bound, and Simpson Bridge -/

/-- **Single-panel even-order Newton–Cotes error formula on `[0, Q]`**: for `Even Q`, `2 ≤ Q`,
and `g ∈ C^{Q + 2}([0, Q])`, there exists `η ∈ (0, Q)` such that
`∫ x in 0..Q, g x - ∑ j ≤ Q, W_j^Q g(j) = -(g^{(Q + 2)}(η) / (Q + 2)!) * ∫ y in 0..Q, G_Q(y)`. -/
theorem exists_integral_sub_closedNewtonCotes_unit_eq {Q : ℕ} (hQeven : Even Q) (hQ2 : 2 ≤ Q)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 Q)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) Q,
      (∫ x in (0 : ℝ)..Q, g x) - ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j * g j =
        -((iteratedDeriv (Q + 2) g η / ((Q + 2).factorial : ℝ)) *
          ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) := by
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Q) := uniqueDiffOn_Icc hQ_pos
  have hnodes_inj : Function.Injective (fun j : Fin (Q + 1) ↦ (j : ℝ)) := fun i j h ↦
    Fin.ext (Nat.cast_injective h)
  let P : ℝ[X] := Lagrange.interpolate Finset.univ (fun j : Fin (Q + 1) ↦ (j : ℝ))
    (fun j ↦ g (j : ℝ))
  let φ : ℝ → ℝ := fun x ↦ g x - P.eval x
  have hP_deg : P.natDegree ≤ Q := by
    have hlt : P.degree < (Finset.univ : Finset (Fin (Q + 1))).card :=
      Lagrange.degree_interpolate_lt _ hnodes_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rcases eq_or_ne P 0 with hP0 | hP0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hP_nodes : ∀ j ∈ Finset.range (Q + 1), P.eval (j : ℝ) = g (j : ℝ) := fun j hj ↦
    Lagrange.eval_interpolate_at_node (fun i : Fin (Q + 1) ↦ g (i : ℝ)) hnodes_inj.injOn
      (Finset.mem_univ ⟨j, Finset.mem_range.mp hj⟩)
  have hφ_cd : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) φ (Set.Icc 0 Q) :=
    hg.sub (poly_eval_contDiff P _).contDiffOn
  have hφ_cont : ContinuousOn φ (Set.Icc 0 Q) := hφ_cd.continuousOn
  have hg_cont : ContinuousOn g (Set.Icc 0 Q) := hg.continuousOn
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 Q :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hQ_pos.le])).intervalIntegrable
  have hdiff_int : (∫ x in (0 : ℝ)..Q, g x) -
      ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j * g j = ∫ x in (0 : ℝ)..Q, φ x := by
    have hP_eq : ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j * g j =
        ∫ x in (0 : ℝ)..Q, P.eval x := by
      rw [← newtonCotesWeight_eval_poly hQ1 hP_deg]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hP_nodes j hj]
    rw [hP_eq, intervalIntegral.integral_sub hg_int ((poly_eval_cont _).intervalIntegrable 0 Q)]
  rw [hdiff_int]
  set φ' := derivWithin φ (Set.Icc 0 Q)
  set φ'' := iteratedDerivWithin 2 φ (Set.Icc 0 Q)
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 Q) := by
    simpa [φ', iteratedDerivWithin_one] using
      hφ_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_cast; omega) hu
  have hφ''_cont : ContinuousOn φ'' (Set.Icc 0 Q) :=
    hφ_cd.continuousOn_iteratedDerivWithin (m := 2) (by norm_cast; omega) hu
  have hφ_deriv1 : ∀ x ∈ Set.Ioo (0 : ℝ) Q, HasDerivAt φ (φ' x) x := fun x hx ↦ by
    simpa [φ', iteratedDerivWithin_zero] using
      contDiffOn_iteratedDerivWithin_hasDerivAt hQ_pos hφ_cd (j := 0) (by omega) hx
  have hφ_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) Q, HasDerivAt φ' (φ'' x) x := fun x hx ↦ by
    simpa [φ', φ'', iteratedDerivWithin_one] using
      contDiffOn_iteratedDerivWithin_hasDerivAt hQ_pos hφ_cd (j := 1) (by omega) hx
  let ω := fun t ↦ (newtonCotesNodePoly Q).eval t
  let ω' := fun t ↦ (newtonCotesNodePoly Q).derivative.eval t
  let ω'' := fun t ↦ (Polynomial.derivative^[2] (newtonCotesNodePoly Q)).eval t
  let q : ℝ → ℝ := fun t ↦ if ω t = 0 then φ' t / ω' t else φ t / ω t
  let q' : ℝ → ℝ := fun t ↦
    if ω t = 0 then (φ'' t * ω' t - φ' t * ω'' t) / (2 * (ω' t) ^ 2)
    else (φ' t * ω t - φ t * ω' t) / (ω t) ^ 2
  have hφ_node : ∀ k ≤ Q, φ (k : ℝ) = 0 := fun k hk ↦ by
    have hev := hP_nodes k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    dsimp only [φ]
    linarith
  have hq_cont : ContinuousOn q (Set.Icc 0 Q) := by
    intro x hx
    by_cases hωx : ω x = 0
    · obtain ⟨k, hk, rfl⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp hωx
      have hω'k : ω' (k : ℝ) = (newtonCotesPoly Q k).eval (k : ℝ) :=
        (nodePoly_deriv_eq_at_node hk).1
      have hωk_ne : (newtonCotesPoly Q k).eval (k : ℝ) ≠ 0 := newtonCotesPoly_eval_self_ne_zero hk
      let num : ℝ → ℝ := fun t ↦ if t = (k : ℝ) then φ' (k : ℝ) else φ t / (t - (k : ℝ))
      let f : ℝ → ℝ := fun t ↦ num t / (newtonCotesPoly Q k).eval t
      have hnum_cont : ContinuousWithinAt num (Set.Icc 0 Q) (k : ℝ) :=
        continuousWithinAt_of_mvt_quotient hx (hφ_node k hk) hφ_cont hφ'_cont hφ_deriv1
      have hf_cont : ContinuousWithinAt f (Set.Icc 0 Q) (k : ℝ) :=
        hnum_cont.div (poly_eval_cont _).continuousAt.continuousWithinAt hωk_ne
      have hev : q =ᶠ[nhdsWithin (k : ℝ) (Set.Icc 0 Q)] f := by
        have hball : Metric.ball (k : ℝ) (1 / 2) ∈ nhdsWithin (k : ℝ) (Set.Icc 0 Q) :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
        filter_upwards [hball] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        obtain ⟨hωkt_ne, hne_other⟩ := exists_node_of_mem_Icc_near ht
        by_cases htk : t = (k : ℝ)
        · subst htk
          simp only [q, hωx, ↓reduceIte, f, num, hω'k]
        · have hωt_ne : ω t ≠ 0 := fun h0 ↦ by
            obtain ⟨j, hj, htj⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp h0
            by_cases hjk : j = k
            · exact htk (htj.trans (congrArg Nat.cast hjk))
            · exact hne_other j hj hjk htj
          have hq_eq : q t = φ t / ω t := by
            dsimp only [q]
            exact ite_eq_right hωt_ne
          have hf_eq : f t = (φ t / (t - (k : ℝ))) / (newtonCotesPoly Q k).eval t := by
            dsimp only [f, num]
            rw [ite_eq_right htk]
          rw [hq_eq, hf_eq, div_div]
          dsimp only [ω]
          rw [newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly hk t]
      exact hf_cont.congr_of_eventuallyEq hev (by
        simp only [q, hωx, ↓reduceIte, f, num, hω'k])
    · have hcont_r : ContinuousWithinAt (fun t ↦ φ t / ω t) (Set.Icc 0 Q) x :=
        (hφ_cont x hx).div (poly_eval_cont _).continuousAt.continuousWithinAt hωx
      have hne_nhds : {t : ℝ | ω t ≠ 0} ∈ nhdsWithin x (Set.Icc 0 Q) :=
        nhdsWithin_le_nhds ((isOpen_ne_fun (poly_eval_cont _) continuous_const).mem_nhds hωx)
      exact hcont_r.congr_of_eventuallyEq
        (Filter.eventually_of_mem hne_nhds fun t (ht : ω t ≠ 0) ↦ by simp [q, ht])
        (by simp [q, hωx])
  have hq'_cont : ContinuousOn q' (Set.Icc 0 Q) := by
    intro x hx
    by_cases hωx : ω x = 0
    · obtain ⟨k, hk, rfl⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp hωx
      obtain ⟨hω'k, hω''k⟩ := nodePoly_deriv_eq_at_node hk
      have hωk_ne : (newtonCotesPoly Q k).eval (k : ℝ) ≠ 0 := newtonCotesPoly_eval_self_ne_zero hk
      let num1 : ℝ → ℝ := fun t ↦
        if t = (k : ℝ) then (1 / 2 : ℝ) * φ'' (k : ℝ)
        else ((t - (k : ℝ)) * φ' t - φ t) / (t - (k : ℝ)) ^ 2
      let num2 : ℝ → ℝ := fun t ↦ if t = (k : ℝ) then φ' (k : ℝ) else φ t / (t - (k : ℝ))
      let f : ℝ → ℝ := fun t ↦
        num1 t / (newtonCotesPoly Q k).eval t -
          num2 t * (newtonCotesPoly Q k).derivative.eval t / ((newtonCotesPoly Q k).eval t) ^ 2
      have hnum1_cont : ContinuousWithinAt num1 (Set.Icc 0 Q) (k : ℝ) :=
        continuousWithinAt_of_cauchy_mvt hx (hφ_node k hk) hφ_cont hφ'_cont hφ''_cont
          hφ_deriv1 hφ_deriv2
      have hnum2_cont : ContinuousWithinAt num2 (Set.Icc 0 Q) (k : ℝ) :=
        continuousWithinAt_of_mvt_quotient hx (hφ_node k hk) hφ_cont hφ'_cont hφ_deriv1
      have hf_cont : ContinuousWithinAt f (Set.Icc 0 Q) (k : ℝ) :=
        (hnum1_cont.div (poly_eval_cont _).continuousAt.continuousWithinAt hωk_ne).sub
          ((hnum2_cont.mul (poly_eval_cont _).continuousAt.continuousWithinAt).div
            ((poly_eval_cont _).continuousAt.continuousWithinAt.pow 2) (pow_ne_zero 2 hωk_ne))
      have hev : q' =ᶠ[nhdsWithin (k : ℝ) (Set.Icc 0 Q)] f := by
        have hball : Metric.ball (k : ℝ) (1 / 2) ∈ nhdsWithin (k : ℝ) (Set.Icc 0 Q) :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
        filter_upwards [hball] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        obtain ⟨hωkt_ne, hne_other⟩ := exists_node_of_mem_Icc_near ht
        by_cases htk : t = (k : ℝ)
        · subst htk
          simp only [q', hωx, ↓reduceIte, f, num1, num2]
          dsimp only [ω', ω'']
          rw [hω'k, hω''k]
          field_simp [hωk_ne]
        · have hωt_ne : ω t ≠ 0 := fun h0 ↦ by
            obtain ⟨j, hj, htj⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp h0
            by_cases hjk : j = k
            · exact htk (htj.trans (congrArg Nat.cast hjk))
            · exact hne_other j hj hjk htj
          simp only [q', hωt_ne, ↓reduceIte, f, num1, num2, htk]
          exact deriv_quot_eq_near_node hk φ φ' htk hωkt_ne
      have hf_at : f (k : ℝ) = q' (k : ℝ) := by
        simp only [q', hωx, ↓reduceIte, f, num1, num2]
        dsimp only [ω', ω'']
        rw [hω'k, hω''k]
        field_simp [hωk_ne]
      exact hf_cont.congr_of_eventuallyEq hev hf_at.symm
    · have hcont_r : ContinuousWithinAt (fun t ↦ (φ' t * ω t - φ t * ω' t) / (ω t) ^ 2)
          (Set.Icc 0 Q) x :=
        (((hφ'_cont x hx).mul (poly_eval_cont _).continuousAt.continuousWithinAt).sub
          ((hφ_cont x hx).mul (poly_eval_cont _).continuousAt.continuousWithinAt)).div
          ((poly_eval_cont _).continuousAt.continuousWithinAt.pow 2) (pow_ne_zero 2 hωx)
      have hne_nhds : {t : ℝ | ω t ≠ 0} ∈ nhdsWithin x (Set.Icc 0 Q) :=
        nhdsWithin_le_nhds ((isOpen_ne_fun (poly_eval_cont _) continuous_const).mem_nhds hωx)
      exact hcont_r.congr_of_eventuallyEq
        (Filter.eventually_of_mem hne_nhds fun t (ht : ω t ≠ 0) ↦ by simp [q', ht])
        (by simp [q', hωx])
  have hω_Ioo : ∀ i < Q, ∀ t ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1), ω t ≠ 0 := fun i _ t ht h0 ↦ by
    obtain ⟨j, _, rfl⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp h0
    have hlt1 : (i : ℝ) < (j : ℝ) := ht.1
    have hlt2 : (j : ℝ) < (i : ℝ) + 1 := ht.2
    have h1 : i < j := by exact_mod_cast hlt1
    have h2 : j < i + 1 := by exact_mod_cast hlt2
    omega
  have hq_deriv : ∀ i < Q, ∀ t ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1), HasDerivAt q (q' t) t :=
    fun i hi t ht ↦ by
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) Q :=
        ⟨lt_of_le_of_lt (Nat.cast_nonneg i) ht.1,
         lt_of_lt_of_le ht.2 (by exact_mod_cast (by omega : i + 1 ≤ Q))⟩
      have hωt : ω t ≠ 0 := hω_Ioo i hi t ht
      have h1 : HasDerivAt φ (φ' t) t := hφ_deriv1 t ht_Ioo
      have h2 : HasDerivAt ω (ω' t) t := Polynomial.hasDerivAt (newtonCotesNodePoly Q) t
      have hev : q =ᶠ[nhds t] fun s ↦ φ s / ω s := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        simp [q, hω_Ioo i hi s hs]
      have hdiv' : HasDerivAt (fun s ↦ φ s / ω s) (q' t) t := by
        have hdiv := HasDerivAt.div h1 h2 hωt
        rwa [← (by dsimp only [q']; exact ite_eq_right hωt :
          q' t = (φ' t * ω t - φ t * ω' t) / (ω t) ^ 2)] at hdiv
      exact hdiv'.congr_of_eventuallyEq hev
  have hφ_eq_qω : ∀ t ∈ Set.Icc (0 : ℝ) Q, φ t = q t * ω t := fun t _ ↦ by
    by_cases hωt : ω t = 0
    · rw [hωt, mul_zero]
      obtain ⟨k, hk, rfl⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp hωt
      exact hφ_node k hk
    · simp [q, hωt, div_mul_cancel₀ _ hωt]
  have hG_cont : Continuous (newtonCotesErrorKernel Q) := continuous_newtonCotesErrorKernel Q
  have hIBP_panel : ∀ i < Q,
      (∫ t in (i : ℝ)..((i : ℝ) + 1), q' t * newtonCotesErrorKernel Q t) +
        (∫ t in (i : ℝ)..((i : ℝ) + 1), φ t) =
      q ((i : ℝ) + 1) * newtonCotesErrorKernel Q ((i : ℝ) + 1) -
        q (i : ℝ) * newtonCotesErrorKernel Q (i : ℝ) := fun i hi ↦ by
    have hsub_Icc : Set.Icc (i : ℝ) ((i : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) Q :=
      Set.Icc_subset_Icc (Nat.cast_nonneg i) (by exact_mod_cast (by omega : i + 1 ≤ Q))
    have hprod_cont : ContinuousOn (fun t ↦ q t * newtonCotesErrorKernel Q t)
        (Set.Icc (i : ℝ) ((i : ℝ) + 1)) :=
      (hq_cont.mono hsub_Icc).mul hG_cont.continuousOn
    have hderiv_int : IntervalIntegrable
        (fun t ↦ q' t * newtonCotesErrorKernel Q t + φ t) MeasureTheory.volume
        (i : ℝ) ((i : ℝ) + 1) := by
      have hc : ContinuousOn (fun t ↦ q' t * newtonCotesErrorKernel Q t + φ t)
          (Set.Icc (i : ℝ) ((i : ℝ) + 1)) :=
        ((hq'_cont.mono hsub_Icc).mul hG_cont.continuousOn).add (hφ_cont.mono hsub_Icc)
      rw [← Set.uIcc_of_le (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)] at hc
      exact hc.intervalIntegrable
    have hint1 : IntervalIntegrable (fun t ↦ q' t * newtonCotesErrorKernel Q t)
        MeasureTheory.volume (i : ℝ) ((i : ℝ) + 1) := by
      have hc : ContinuousOn (fun t ↦ q' t * newtonCotesErrorKernel Q t)
          (Set.Icc (i : ℝ) ((i : ℝ) + 1)) :=
        (hq'_cont.mono hsub_Icc).mul hG_cont.continuousOn
      rw [← Set.uIcc_of_le (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)] at hc
      exact hc.intervalIntegrable
    have hint2 : IntervalIntegrable φ MeasureTheory.volume (i : ℝ) ((i : ℝ) + 1) := by
      have hc := hφ_cont.mono hsub_Icc
      rw [← Set.uIcc_of_le (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)] at hc
      exact hc.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by linarith : (i : ℝ) ≤ (i : ℝ) + 1) hprod_cont (fun t ht ↦ by
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) Q := hsub_Icc (Set.Ioo_subset_Icc_self ht)
        convert (hq_deriv i hi t ht).mul (hasDerivAt_newtonCotesErrorKernel Q t) using 1
        change q' t * newtonCotesErrorKernel Q t + φ t =
          q' t * newtonCotesErrorKernel Q t + q t * ω t
        rw [hφ_eq_qω t ht_Icc]) hderiv_int
    rwa [intervalIntegral.integral_add hint1 hint2] at hftc
  have hIBP : ∫ t in (0 : ℝ)..Q, φ t =
      -(∫ t in (0 : ℝ)..Q, q' t * newtonCotesErrorKernel Q t) := by
    have hint_φ : ∀ i < Q, IntervalIntegrable φ MeasureTheory.volume (i : ℝ) ((i + 1 : ℕ) : ℝ) :=
      fun i hi ↦ by
        have hsub : Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ) ⊆ Set.Icc (0 : ℝ) Q :=
          Set.Icc_subset_Icc (Nat.cast_nonneg i) (by exact_mod_cast (by omega : i + 1 ≤ Q))
        have hc := hφ_cont.mono hsub
        rw [← Set.uIcc_of_le (by exact_mod_cast Nat.le_succ i)] at hc
        exact hc.intervalIntegrable
    have hint_qG : ∀ i < Q, IntervalIntegrable (fun t ↦ q' t * newtonCotesErrorKernel Q t)
        MeasureTheory.volume (i : ℝ) ((i + 1 : ℕ) : ℝ) := fun i hi ↦ by
      have hsub : Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ) ⊆ Set.Icc (0 : ℝ) Q :=
        Set.Icc_subset_Icc (Nat.cast_nonneg i) (by exact_mod_cast (by omega : i + 1 ≤ Q))
      have hc : ContinuousOn (fun t ↦ q' t * newtonCotesErrorKernel Q t)
          (Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) :=
        (hq'_cont.mono hsub).mul hG_cont.continuousOn
      rw [← Set.uIcc_of_le (by exact_mod_cast Nat.le_succ i)] at hc
      exact hc.intervalIntegrable
    have hsum_φ := intervalIntegral.sum_integral_adjacent_intervals hint_φ
    have hsum_qG := intervalIntegral.sum_integral_adjacent_intervals hint_qG
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum_φ hsum_qG
    have hsum_eq : ∑ i ∈ Finset.range Q,
        ((∫ t in (i : ℝ)..((i : ℝ) + 1), q' t * newtonCotesErrorKernel Q t) +
          ∫ t in (i : ℝ)..((i : ℝ) + 1), φ t) =
        ∑ i ∈ Finset.range Q,
          (q ((i + 1 : ℕ) : ℝ) * newtonCotesErrorKernel Q ((i + 1 : ℕ) : ℝ) -
            q (i : ℝ) * newtonCotesErrorKernel Q (i : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simpa [Nat.cast_add, Nat.cast_one] using hIBP_panel i (Finset.mem_range.mp hi)
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i ↦
      q (i : ℝ) * newtonCotesErrorKernel Q (i : ℝ)) Q] at hsum_eq
    simp only [Nat.cast_zero, newtonCotesErrorKernel_zero, mul_zero,
      newtonCotesErrorKernel_end hQeven, sub_self] at hsum_eq
    rw [hsum_φ, hsum_qG] at hsum_eq
    linarith
  rw [hIBP]
  have hG_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) Q, 0 ≤ newtonCotesErrorKernel Q y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    · rcases eq_or_lt_of_le hy.2 with rfl | hyQ
      · rw [newtonCotesErrorKernel_end hQeven]
      · exact (newtonCotesErrorKernel_pos hQeven hQ2 hy0 hyQ).le
  have hG_pos : ∀ y ∈ Set.Ioo (0 : ℝ) Q, 0 < newtonCotesErrorKernel Q y := fun y hy ↦
    newtonCotesErrorKernel_pos hQeven hQ2 hy.1 hy.2
  have hI_G_pos : 0 < ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y :=
    integral_newtonCotesErrorKernel_pos hQeven hQ2
  rcases strict_weighted_mvt_Icc hQ_pos hq'_cont hG_cont.continuousOn hG_nonneg hG_pos with
    hq'_const | ⟨m, M, _, ⟨y₁, hy₁_mem, hy₁_eq⟩, ⟨y₂, hy₂_mem, hy₂_eq⟩, hc_lo, hc_hi⟩
  · set c : ℝ := q' 0
    have hint_c : ∫ t in (0 : ℝ)..Q, q' t * newtonCotesErrorKernel Q t =
        c * ∫ t in (0 : ℝ)..Q, newtonCotesErrorKernel Q t := by
      have hcongr : Set.EqOn (fun t ↦ q' t * newtonCotesErrorKernel Q t)
          (fun t ↦ c * newtonCotesErrorKernel Q t) (Set.uIcc 0 Q) := by
        intro t ht
        rw [Set.uIcc_of_le hQ_pos.le] at ht
        dsimp only
        rw [hq'_const t ht]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hq_aff : ∀ x ∈ Set.Icc (0 : ℝ) Q, q x = q 0 + c * x := fun x hx ↦ by
      let k : ℕ := Nat.floor x
      have hk_x : (k : ℝ) ≤ x := Nat.floor_le hx.1
      have hstep : ∀ j ≤ Q, q (j : ℝ) = q 0 + c * (j : ℝ) := fun j hj ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          have hjQ : j < Q := by omega
          have hsub_Icc : Set.Icc (j : ℝ) ((j : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) Q :=
            Set.Icc_subset_Icc (Nat.cast_nonneg j) (by exact_mod_cast (by omega : j + 1 ≤ Q))
          have hmvt := exists_hasDerivAt_eq_slope q (fun _ ↦ c)
            (by linarith : (j : ℝ) < (j : ℝ) + 1)
            (hq_cont.mono hsub_Icc) (fun t ht ↦ by
              have hdt := hq_deriv j hjQ t ht
              have ht_Icc : t ∈ Set.Icc (0 : ℝ) Q := hsub_Icc (Set.Ioo_subset_Icc_self ht)
              rwa [hq'_const t ht_Icc] at hdt)
          obtain ⟨_, _, hslope⟩ := hmvt
          have hq_succ : q ((j : ℝ) + 1) = q (j : ℝ) + c := by
            rw [add_sub_cancel_left, div_one] at hslope
            linarith
          have ih' := ih (by omega)
          push_cast
          linarith
      by_cases hxk : x = (k : ℝ)
      · rw [hxk]
        exact hstep k (by exact_mod_cast (hxk ▸ hx.2 : (k : ℝ) ≤ Q))
      · have hk_lt_x : (k : ℝ) < x := lt_of_le_of_ne hk_x (Ne.symm hxk)
        have hkQ : k < Q := by
          have : (k : ℝ) < (Q : ℝ) := hk_lt_x.trans_le hx.2
          exact_mod_cast this
        have hsub_Icc : Set.Icc (k : ℝ) x ⊆ Set.Icc (0 : ℝ) Q :=
          Set.Icc_subset_Icc (Nat.cast_nonneg k) hx.2
        have hmvt := exists_hasDerivAt_eq_slope q (fun _ ↦ c) hk_lt_x
          (hq_cont.mono hsub_Icc) (fun t ht ↦ by
            have ht' : t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) :=
              ⟨ht.1, ht.2.trans_le (Nat.lt_floor_add_one x).le⟩
            have hdt := hq_deriv k hkQ t ht'
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) Q := hsub_Icc (Set.Ioo_subset_Icc_self ht)
            rwa [hq'_const t ht_Icc] at hdt)
        obtain ⟨_, _, hslope⟩ := hmvt
        have hkx_ne : x - (k : ℝ) ≠ 0 := sub_ne_zero.mpr hxk
        have hq_step : q x = q (k : ℝ) + c * (x - (k : ℝ)) := by
          rw [eq_div_iff hkx_ne] at hslope
          linarith
        rw [hq_step, hstep k hkQ.le]
        ring
    let R_poly : ℝ[X] := P + (Polynomial.C (q 0) + Polynomial.C c * Polynomial.X) *
      newtonCotesNodePoly Q
    have hg_eqOn : Set.EqOn g (fun x ↦ R_poly.eval x) (Set.Ioo (0 : ℝ) Q) := fun x hx ↦ by
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) Q := Set.Ioo_subset_Icc_self hx
      have h1 : g x = P.eval x + φ x := by dsimp [φ]; ring
      rw [h1, hφ_eq_qω x hx_Icc, hq_aff x hx_Icc]
      simp [R_poly, ω]
    have hmid : ((Q : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) Q := ⟨by linarith, by linarith⟩
    have hderiv_mid : iteratedDeriv (Q + 2) g ((Q : ℝ) / 2) =
        ((Q + 2).factorial : ℝ) * c := by
      have hev : g =ᶠ[nhds ((Q : ℝ) / 2)] fun x ↦ R_poly.eval x :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 Q, isOpen_Ioo.mem_nhds hmid, hg_eqOn⟩
      rw [hev.iteratedDeriv_eq (Q + 2)]
      have hpoly_deriv : iteratedDeriv (Q + 2) (fun x ↦ R_poly.eval x) ((Q : ℝ) / 2) =
          (Polynomial.derivative^[Q + 2] R_poly).eval ((Q : ℝ) / 2) :=
        (iteratedDerivWithin_eq_iteratedDeriv hu
          ((poly_eval_contDiff R_poly _).contDiffAt)
          (Set.Ioo_subset_Icc_self hmid)).symm.trans
          (iteratedDerivWithin_polynomial hQ_pos (Q + 2) R_poly (Set.Ioo_subset_Icc_self hmid))
      rw [hpoly_deriv, iterate_derivative_lin_mul_nodePoly Q P hP_deg (q 0) c, Polynomial.eval_C]
    refine ⟨(Q : ℝ) / 2, hmid, ?_⟩
    rw [hint_c, hderiv_mid]
    have hfac : ((Q + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    field_simp [hfac]
  · set c_bar : ℝ := (∫ y in (0 : ℝ)..Q, q' y * newtonCotesErrorKernel Q y) /
      ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y
    set gderiv : ℝ → ℝ := iteratedDerivWithin (Q + 2) g (Set.Icc 0 Q)
    have hgderiv_cont : ContinuousOn gderiv (Set.Icc 0 Q) :=
      hg.continuousOn_iteratedDerivWithin (le_refl _) hu
    have hne : (Set.Icc (0 : ℝ) Q).Nonempty := ⟨0, Set.left_mem_Icc.mpr hQ_pos.le⟩
    obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := isCompact_Icc.exists_isMinOn hne hgderiv_cont
    obtain ⟨x₂, hx₂_mem, hx₂_max⟩ := isCompact_Icc.exists_isMaxOn hne hgderiv_cont
    set m_g := gderiv x₁
    set M_g := gderiv x₂
    have hrolle_bd : ∀ y ∈ Set.Ioo (0 : ℝ) Q, ω y ≠ 0 →
        m_g ≤ ((Q + 2).factorial : ℝ) * q' y ∧ ((Q + 2).factorial : ℝ) * q' y ≤ M_g := by
      intro y hy hωy
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := generalized_rolle_on_quotient hQ2 hg hy.1 hy.2 hωy
      have hq'y_eq : q' y =
          (derivWithin φ (Set.Icc 0 Q) y * ω y - φ y * ω' y) / (ω y) ^ 2 := by
        dsimp only [q']
        rw [ite_eq_right hωy]
      change _ = ((Q + 2).factorial : ℝ) *
          ((derivWithin φ (Set.Icc 0 Q) y * ω y - φ y * ω' y) / (ω y) ^ 2) at hξ_eq
      rw [← hq'y_eq] at hξ_eq
      rw [← hξ_eq]
      exact ⟨hx₁_min hξ_mem, hx₂_max hξ_mem⟩
    have hbd_at_Icc : ∀ y ∈ Set.Icc (0 : ℝ) Q,
        m_g ≤ ((Q + 2).factorial : ℝ) * q' y ∧ ((Q + 2).factorial : ℝ) * q' y ≤ M_g := by
      intro y hy
      let seq : ℕ → ℝ := fun n ↦
        if y < Q then y + ((Nat.floor y + 1 : ℕ) - y) / ((n + 2 : ℕ) : ℝ)
        else (Q : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)
      have hseq_Ioo : ∀ n : ℕ, seq n ∈ Set.Ioo (0 : ℝ) Q := fun n ↦ by
        dsimp only [seq]
        split_ifs with hyQ
        · have hfl_gt : y < ((Nat.floor y + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one y
          have hfl_le_Q : (Nat.floor y + 1 : ℕ) ≤ Q := by
            have : (Nat.floor y : ℝ) < (Q : ℝ) := (Nat.floor_le hy.1).trans_lt hyQ
            have hnat : Nat.floor y < Q := by exact_mod_cast this
            omega
          have hfl_r_le : ((Nat.floor y + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hfl_le_Q
          have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
          have hfrac_pos : 0 < ((Nat.floor y + 1 : ℕ) - y) / ((n + 2 : ℕ) : ℝ) := by positivity
          have hfrac_lt : ((Nat.floor y + 1 : ℕ) - y) / ((n + 2 : ℕ) : ℝ) <
              (Nat.floor y + 1 : ℕ) - y := div_lt_self (sub_pos.mpr hfl_gt) (by linarith)
          exact ⟨by linarith [hy.1], by linarith⟩
        · have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
          have hQr1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
          have hinv_pos : 0 < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
          have hinv_lt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact ⟨by linarith, by linarith⟩
      have hseq_ne : ∀ n : ℕ, ω (seq n) ≠ 0 := fun n h0 ↦ by
        obtain ⟨j, _, hjt⟩ := newtonCotesNodePoly_eval_eq_zero_iff.mp h0
        dsimp only [seq] at hjt
        split_ifs at hjt with hyQ
        · have hfl_le : ((Nat.floor y : ℕ) : ℝ) ≤ y := Nat.floor_le hy.1
          have hfl_gt : y < ((Nat.floor y + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one y
          have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
          have hfrac_pos : 0 < ((Nat.floor y + 1 : ℕ) - y) / ((n + 2 : ℕ) : ℝ) := by positivity
          have hfrac_lt : ((Nat.floor y + 1 : ℕ) - y) / ((n + 2 : ℕ) : ℝ) <
              (Nat.floor y + 1 : ℕ) - y := div_lt_self (sub_pos.mpr hfl_gt) (by linarith)
          have h1 : Nat.floor y < j := by exact_mod_cast (by linarith : (Nat.floor y : ℝ) < j)
          have h2 : j < Nat.floor y + 1 := by
            exact_mod_cast (by linarith : (j : ℝ) < (Nat.floor y + 1 : ℕ))
          omega
        · have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
          have hinv_pos : 0 < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
          have hinv_lt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have h1 : Q - 1 < j := by
            have hq1 : ((Q - 1 : ℕ) : ℝ) < (j : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
              linarith
            exact_mod_cast hq1
          have h2 : j < Q := by exact_mod_cast (by linarith : (j : ℝ) < Q)
          omega
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhdsWithin y (Set.Icc 0 Q)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦
          Set.Ioo_subset_Icc_self (hseq_Ioo n)⟩
        dsimp only [seq]
        split_ifs with hyQ
        · have htend : Filter.Tendsto
              (fun n : ℕ ↦ ((Nat.floor y + 1 : ℕ) - y) / ((n : ℝ) + 2))
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa [Nat.cast_add, Nat.cast_ofNat] using tendsto_const_nhds.add htend
        · have hy_eq : y = Q := le_antisymm hy.2 (not_lt.mp hyQ)
          rw [hy_eq]
          have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa [Nat.cast_add, Nat.cast_ofNat] using tendsto_const_nhds.sub htend
      have hq'_tendsto : Filter.Tendsto (fun n ↦ ((Q + 2).factorial : ℝ) * q' (seq n))
          Filter.atTop (nhds (((Q + 2).factorial : ℝ) * q' y)) :=
        ((tendsto_const_nhds.mul ((hq'_cont y hy).tendsto)).comp hseq_tendsto)
      exact ⟨ge_of_tendsto hq'_tendsto (Filter.Eventually.of_forall fun n ↦
          (hrolle_bd _ (hseq_Ioo n) (hseq_ne n)).1),
        le_of_tendsto hq'_tendsto (Filter.Eventually.of_forall fun n ↦
          (hrolle_bd _ (hseq_Ioo n) (hseq_ne n)).2)⟩
    have hfac_pos : (0 : ℝ) < ((Q + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm_le : m_g ≤ ((Q + 2).factorial : ℝ) * m := by
      rw [← hy₁_eq]; exact (hbd_at_Icc y₁ hy₁_mem).1
    have hM_ge : ((Q + 2).factorial : ℝ) * M ≤ M_g := by
      rw [← hy₂_eq]; exact (hbd_at_Icc y₂ hy₂_mem).2
    set target : ℝ := ((Q + 2).factorial : ℝ) * c_bar
    have hlo : m_g < target := lt_of_le_of_lt hm_le (mul_lt_mul_of_pos_left hc_lo hfac_pos)
    have hhi : target < M_g := lt_of_lt_of_le (mul_lt_mul_of_pos_left hc_hi hfac_pos) hM_ge
    obtain ⟨η, hη_sub, hη_eq⟩ : ∃ η ∈ Set.Icc (min x₁ x₂) (max x₁ x₂), gderiv η = target := by
      rcases le_total x₁ x₂ with hx12 | hx12
      · obtain ⟨η, hη_mem, hη_val⟩ := intermediate_value_Icc hx12
          (hgderiv_cont.mono (Set.Icc_subset_Icc hx₁_mem.1 hx₂_mem.2)) ⟨hlo.le, hhi.le⟩
        exact ⟨η, Set.Icc_subset_Icc (min_le_left _ _) (le_max_right _ _) hη_mem, hη_val⟩
      · obtain ⟨η, hη_mem, hη_val⟩ := intermediate_value_Icc' hx12
          (hgderiv_cont.mono (Set.Icc_subset_Icc hx₂_mem.1 hx₁_mem.2)) ⟨hlo.le, hhi.le⟩
        exact ⟨η, Set.Icc_subset_Icc (min_le_right _ _) (le_max_left _ _) hη_mem, hη_val⟩
    have hη_ne₁ : η ≠ x₁ := fun h ↦ by
      rw [h] at hη_eq
      change m_g = target at hη_eq
      exact hlo.ne hη_eq
    have hη_ne₂ : η ≠ x₂ := fun h ↦ by
      rw [h] at hη_eq
      change M_g = target at hη_eq
      exact hhi.ne hη_eq.symm
    have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) Q := by
      have hmin_lt : min x₁ x₂ < η := lt_of_le_of_ne hη_sub.1 (by
        rcases min_choice x₁ x₂ with h | h <;> rw [h] <;> exact Ne.symm (by assumption))
      have hlt_max : η < max x₁ x₂ := lt_of_le_of_ne hη_sub.2 (by
        rcases max_choice x₁ x₂ with h | h <;> rw [h] <;> assumption)
      exact ⟨(le_min hx₁_mem.1 hx₂_mem.1).trans_lt hmin_lt,
        hlt_max.trans_le (max_le hx₁_mem.2 hx₂_mem.2)⟩
    have hgderiv_eq : gderiv η = iteratedDeriv (Q + 2) g η :=
      iteratedDerivWithin_eq_iteratedDeriv hu
        ((hg.contDiffAt (Icc_mem_nhds hη_Ioo.1 hη_Ioo.2)).of_le le_rfl)
        (Set.Ioo_subset_Icc_self hη_Ioo)
    have hI_eq : ∫ y in (0 : ℝ)..Q, q' y * newtonCotesErrorKernel Q y =
        (target / ((Q + 2).factorial : ℝ)) * ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y := by
      dsimp only [target, c_bar]
      field_simp [hfac_pos.ne', hI_G_pos.ne']
    refine ⟨η, hη_Ioo, ?_⟩
    rw [hI_eq, ← hη_eq, hgderiv_eq]

/-- **Composite even-order closed Newton–Cotes error formula (Steffensen remainder)**:
for even `Q ≥ 2`, `N ≥ 1`, `a < b`, and `f ∈ C^{Q + 2}([a, b])`, setting `h = (b - a) / (Q * N)`,
there exists `η ∈ (a, b)` such that
`∫ x in a..b, f x - compositeNewtonCotes Q N f a b =
  -(h ^ (Q + 3) * N * f^{(Q + 2)}(η) / (Q + 2)!) * ∫ y in 0..Q, G_Q(y)`. -/
theorem exists_integral_sub_compositeNewtonCotes_eq {Q N : ℕ} (hQeven : Even Q) (hQ2 : 2 ≤ Q)
    (hN : 1 ≤ N) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc a b)) :
    ∃ η ∈ Set.Ioo a b,
      (∫ x in a..b, f x) - compositeNewtonCotes Q N f a b =
        -((((b - a) / ((Q * N : ℕ) : ℝ)) ^ (Q + 3) * (N : ℝ) *
          iteratedDeriv (Q + 2) f η / ((Q + 2).factorial : ℝ)) *
          ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) := by
  have hQ0 : Q ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hQN0 : Q * N ≠ 0 := Nat.mul_ne_zero hQ0 hN0
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set h : ℝ := (b - a) / ((Q * N : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQN0))
  let x : ℕ → ℝ := fun p ↦ a + ((Q * p : ℕ) : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by
    simp only [x, h]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hQN0), add_sub_cancel]
  have hx_mem : ∀ p ≤ N, x p ∈ Set.Icc a b := fun p hp ↦ by
    have hp_le : ((Q * p : ℕ) : ℝ) * h ≤ ((Q * N : ℕ) : ℝ) * h := by
      gcongr
    have hQN_h : ((Q * N : ℕ) : ℝ) * h = b - a := by
      dsimp only [h]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hQN0)]
    have hnn : 0 ≤ ((Q * p : ℕ) : ℝ) * h := by positivity
    refine ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  have hpanel_err : ∀ p < N, ∃ ηp ∈ Set.Ioo (x p) (x (p + 1)),
      (∫ t in x p..x (p + 1), f t) -
        h * ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j * f (a + ((Q * p + j : ℕ) : ℝ) * h) =
        -((h ^ (Q + 3) * iteratedDeriv (Q + 2) f ηp / ((Q + 2).factorial : ℝ)) *
          ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) := by
    intro p hp
    let g : ℝ → ℝ := fun y ↦ f (x p + h * y)
    have hmap_Icc : ∀ y ∈ Set.Icc (0 : ℝ) Q, x p + h * y ∈ Set.Icc a b := fun y hy ↦ by
      have hx1 : x p ∈ Set.Icc a b := hx_mem p hp.le
      have hx2 : x (p + 1) ∈ Set.Icc a b := hx_mem (p + 1) hp
      have hx_succ : x p + h * (Q : ℝ) = x (p + 1) := by
        dsimp only [x]; push_cast; ring
      exact ⟨by nlinarith [hy.1, hx1.1], by nlinarith [hy.2, hx2.2, hx_succ]⟩
    have hg_cd : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 Q) :=
      hf.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) hmap_Icc
    obtain ⟨ηu, hηu, hunit⟩ := exists_integral_sub_closedNewtonCotes_unit_eq hQeven hQ2 hg_cd
    have hη_in : x p + h * ηu ∈ Set.Ioo (x p) (x (p + 1)) := by
      have hx_succ : x p + h * (Q : ℝ) = x (p + 1) := by
        dsimp only [x]; push_cast; ring
      exact ⟨by nlinarith [hηu.1], by nlinarith [hηu.2, hx_succ]⟩
    have hf_Ioo : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Ioo a b) :=
      hf.mono Set.Ioo_subset_Icc_self
    have hη_Ioo_ab : x p + h * ηu ∈ Set.Ioo a b :=
      Set.Ioo_subset_Ioo (hx_mem p hp.le).1 (hx_mem (p + 1) hp).2 hη_in
    have hderiv_scale : iteratedDeriv (Q + 2) g ηu =
        h ^ (Q + 2) * iteratedDeriv (Q + 2) f (x p + h * ηu) :=
      iteratedDeriv_comp_affine_Ioo hf_Ioo (Q + 2) (le_refl _) ηu hη_Ioo_ab
    have hint_ch : h * ∫ y in (0 : ℝ)..Q, g y = ∫ t in x p..x (p + 1), f t := by
      have hcomp := intervalIntegral.integral_comp_mul_add (f := f) (a := (0 : ℝ)) (b := Q)
        hh_pos.ne' (x p)
      simp only [mul_zero, zero_add, smul_eq_mul] at hcomp
      have hx_succ : h * (Q : ℝ) + x p = x (p + 1) := by
        dsimp only [x]; push_cast; ring
      rw [hx_succ] at hcomp
      have hcongr : ∫ y in (0 : ℝ)..Q, f (h * y + x p) = ∫ y in (0 : ℝ)..Q, g y :=
        intervalIntegral.integral_congr fun y _ ↦ by dsimp [g]; rw [add_comm (x p)]
      rw [← hcongr, hcomp]
      field_simp [hh_pos.ne']
    have hnodes_eq : ∀ j ∈ Finset.range (Q + 1),
        g (j : ℝ) = f (a + ((Q * p + j : ℕ) : ℝ) * h) := fun j _ ↦ by
      dsimp only [g, x]
      push_cast
      ring_nf
    refine ⟨x p + h * ηu, hη_in, ?_⟩
    have hmul := congrArg (h * ·) hunit
    rw [mul_sub, hint_ch, Finset.mul_sum] at hmul
    have hsum_eq : ∑ j ∈ Finset.range (Q + 1),
        h * (newtonCotesWeight Q j * g (j : ℝ)) =
        h * ∑ j ∈ Finset.range (Q + 1),
          newtonCotesWeight Q j * f (a + ((Q * p + j : ℕ) : ℝ) * h) := by
      rw [← Finset.mul_sum]
      exact congrArg (h * ·) (Finset.sum_congr rfl fun j hj ↦ by rw [hnodes_eq j hj])
    rw [hsum_eq, hderiv_scale] at hmul
    convert hmul using 1
    rw [pow_succ']
    ring
  choose c hc_in hc_eq using fun p : ℕ ↦ fun hp : p < N ↦ hpanel_err p hp
  have hint_f : ∀ p < N, IntervalIntegrable f MeasureTheory.volume (x p) (x (p + 1)) :=
    fun p hp ↦ by
      have hsub : Set.Icc (x p) (x (p + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hx_mem p hp.le).1 (hx_mem (p + 1) hp).2
      have hc := hf.continuousOn.mono hsub
      have hx_le : x p ≤ x (p + 1) := by dsimp [x]; push_cast; nlinarith [hh_pos]
      rw [← Set.uIcc_of_le hx_le] at hc
      exact hc.intervalIntegrable
  have hsum_int := intervalIntegral.sum_integral_adjacent_intervals hint_f
  rw [hx0, hxN] at hsum_int
  have hsum_err : (∫ t in a..b, f t) - compositeNewtonCotes Q N f a b =
      -((h ^ (Q + 3) * (∑ p : Fin N, iteratedDeriv (Q + 2) f (c p.val p.isLt)) /
        ((Q + 2).factorial : ℝ)) * ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) := by
    rw [← hsum_int, compositeNewtonCotes_apply]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    have hrange_eq : ∑ p ∈ Finset.range N,
        ((∫ t in x p..x (p + 1), f t) -
          ∑ j ∈ Finset.range (Q + 1),
            h * (newtonCotesWeight Q j * f (a + ((Q * p + j : ℕ) : ℝ) * h))) =
        ∑ p : Fin N,
          ((∫ t in x p.val..x (p.val + 1), f t) -
            h * ∑ j ∈ Finset.range (Q + 1),
              newtonCotesWeight Q j * f (a + ((Q * p.val + j : ℕ) : ℝ) * h)) := by
      rw [← Fin.sum_univ_eq_sum_range _ N]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.mul_sum]
    change ∑ p ∈ Finset.range N, ((∫ t in x p..x (p + 1), f t) -
        ∑ j ∈ Finset.range (Q + 1),
          h * (newtonCotesWeight Q j * f (a + ((Q * p + j : ℕ) : ℝ) * h))) = _
    rw [hrange_eq]
    have hterm : ∑ p : Fin N,
        ((∫ t in x p.val..x (p.val + 1), f t) -
          h * ∑ j ∈ Finset.range (Q + 1),
            newtonCotesWeight Q j * f (a + ((Q * p.val + j : ℕ) : ℝ) * h)) =
        ∑ p : Fin N,
          -((h ^ (Q + 3) * iteratedDeriv (Q + 2) f (c p.val p.isLt) / ((Q + 2).factorial : ℝ)) *
            ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) :=
      Finset.sum_congr rfl fun p _ ↦ hc_eq p.val p.isLt
    have hpull : ∑ p : Fin N,
        (h ^ (Q + 3) * iteratedDeriv (Q + 2) f (c p.val p.isLt) / ((Q + 2).factorial : ℝ)) =
        h ^ (Q + 3) * (∑ p : Fin N, iteratedDeriv (Q + 2) f (c p.val p.isLt)) /
          ((Q + 2).factorial : ℝ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, hpull, ← Finset.mul_sum]
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let vals : Fin N → ℝ := fun p ↦ iteratedDeriv (Q + 2) f (c p.val p.isLt)
  obtain ⟨pmin, _, hpmin⟩ := Finset.exists_min_image Finset.univ vals Finset.univ_nonempty
  obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image Finset.univ vals Finset.univ_nonempty
  set avg : ℝ := (∑ p : Fin N, vals p) / (N : ℝ)
  have havg_lo : vals pmin ≤ avg := by
    rw [le_div_iff₀ hNr, mul_comm (vals pmin) (N : ℝ)]
    have hc : (N : ℝ) * vals pmin = ∑ _p : Fin N, vals pmin := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hc]
    exact Finset.sum_le_sum fun p _ ↦ hpmin p (Finset.mem_univ p)
  have havg_hi : avg ≤ vals pmax := by
    rw [div_le_iff₀ hNr, mul_comm (vals pmax) (N : ℝ)]
    have hc : (N : ℝ) * vals pmax = ∑ _p : Fin N, vals pmax := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hc]
    exact Finset.sum_le_sum fun p _ ↦ hpmax p (Finset.mem_univ p)
  have hc_Ioo : ∀ p : Fin N, c p.val p.isLt ∈ Set.Ioo a b := fun p ↦
    Set.Ioo_subset_Ioo (hx_mem p.val p.isLt.le).1 (hx_mem (p.val + 1) p.isLt).2 (hc_in p.val p.isLt)
  have hu_ab : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hcont_fderiv : ContinuousOn (iteratedDeriv (Q + 2) f) (Set.Ioo a b) := by
    have hc_within := hf.continuousOn_iteratedDerivWithin (le_refl _) hu_ab
    refine (hc_within.mono Set.Ioo_subset_Icc_self).congr fun z hz ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv hu_ab
      ((hf.contDiffAt (Icc_mem_nhds hz.1 hz.2)).of_le le_rfl)
      (Set.Ioo_subset_Icc_self hz)).symm
  let cmin := c pmin.val pmin.isLt
  let cmax := c pmax.val pmax.isLt
  have hcmin_Ioo : cmin ∈ Set.Ioo a b := hc_Ioo pmin
  have hcmax_Ioo : cmax ∈ Set.Ioo a b := hc_Ioo pmax
  have hsub_ab : Set.Icc (min cmin cmax) (max cmin cmax) ⊆ Set.Ioo a b :=
    Set.Icc_subset_Ioo (lt_min hcmin_Ioo.1 hcmax_Ioo.1) (max_lt hcmin_Ioo.2 hcmax_Ioo.2)
  obtain ⟨η, hη_sub, hη_eq⟩ :
      ∃ η ∈ Set.Icc (min cmin cmax) (max cmin cmax), iteratedDeriv (Q + 2) f η = avg := by
    rcases le_total cmin cmax with hcm | hcm
    · obtain ⟨η, hη_mem, hη_val⟩ := intermediate_value_Icc hcm
        (hcont_fderiv.mono (Set.Icc_subset_Ioo hcmin_Ioo.1 hcmax_Ioo.2)) ⟨havg_lo, havg_hi⟩
      exact ⟨η, Set.Icc_subset_Icc (min_le_left _ _) (le_max_right _ _) hη_mem, hη_val⟩
    · obtain ⟨η, hη_mem, hη_val⟩ := intermediate_value_Icc' hcm
        (hcont_fderiv.mono (Set.Icc_subset_Ioo hcmax_Ioo.1 hcmin_Ioo.2)) ⟨havg_lo, havg_hi⟩
      exact ⟨η, Set.Icc_subset_Icc (min_le_right _ _) (le_max_left _ _) hη_mem, hη_val⟩
  have hsum_eq : ∑ p : Fin N, vals p = (N : ℝ) * iteratedDeriv (Q + 2) f η := by
    rw [hη_eq]
    dsimp only [avg]
    field_simp [hNr.ne']
  refine ⟨η, hsub_ab hη_sub, ?_⟩
  rw [hsum_err]
  change -((h ^ (Q + 3) * (∑ p : Fin N, vals p) / ((Q + 2).factorial : ℝ)) *
      ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) =
    -((h ^ (Q + 3) * (N : ℝ) * iteratedDeriv (Q + 2) f η / ((Q + 2).factorial : ℝ)) *
      ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y)
  rw [hsum_eq]
  ring

/-- **Uniform derivative error bound for even-order composite closed Newton–Cotes quadrature**:
if `|f^{(Q + 2)}(x)| ≤ M` on `(a, b)`, then
`|∫_a^b f(x) dx - CNC_{Q,N}(f; a, b)| ≤ (h^{Q+3} N M / (Q+2)!) ∫_0^Q G_Q(y) dy`. -/
theorem abs_integral_sub_compositeNewtonCotes_le {Q N : ℕ} (hQeven : Even Q) (hQ2 : 2 ≤ Q)
    (hN : 1 ≤ N) {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Ioo a b, |iteratedDeriv (Q + 2) f x| ≤ M) :
    |(∫ x in a..b, f x) - compositeNewtonCotes Q N f a b| ≤
      ((((b - a) / ((Q * N : ℕ) : ℝ)) ^ (Q + 3) * (N : ℝ) * M / ((Q + 2).factorial : ℝ)) *
        ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y) := by
  obtain ⟨η, hη, heq⟩ := exists_integral_sub_compositeNewtonCotes_eq hQeven hQ2 hN hab hf
  have hpos_int : 0 < ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y :=
    integral_newtonCotesErrorKernel_pos hQeven hQ2
  have hh_nn : 0 ≤ (b - a) / ((Q * N : ℕ) : ℝ) := by positivity
  rw [heq, abs_neg, abs_mul, abs_of_nonneg hpos_int.le, abs_div,
    abs_of_nonneg (a := ((Q + 2).factorial : ℝ)) (Nat.cast_nonneg _), abs_mul, abs_mul,
    abs_of_nonneg (a := ((b - a) / ((Q * N : ℕ) : ℝ)) ^ (Q + 3)) (pow_nonneg hh_nn _),
    abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
  have hbd : |iteratedDeriv (Q + 2) f η| ≤ M := hM η hη
  gcongr

/-- **Simpson `Q = 2` specialization** of `exists_integral_sub_compositeNewtonCotes_eq`:
for `N ≥ 1`, `a < b`, and `f ∈ C^4([a, b])`, there exists `η ∈ (a, b)` such that
`∫ x in a..b, f x - compositeNewtonCotes 2 N f a b =
  -(h ^ 5 * N * f^{(4)}(η) / 90)` where `h = (b - a) / (2 * N)`. -/
theorem compositeNewtonCotes_two_error {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (4 : ℕ) f (Set.Icc a b)) :
    ∃ η ∈ Set.Ioo a b,
      (∫ x in a..b, f x) - compositeNewtonCotes 2 N f a b =
        -((b - a) / ((2 * N : ℕ) : ℝ)) ^ 5 * (N : ℝ) * iteratedDeriv 4 f η / 90 := by
  obtain ⟨η, hη, heq⟩ :=
    exists_integral_sub_compositeNewtonCotes_eq even_two (le_refl 2) hN hab hf
  rw [show ((2 : ℕ) : ℝ) = 2 by rfl, integral_newtonCotesErrorKernel_two,
    show (2 + 2 : ℕ) = 4 by rfl, show (2 + 3 : ℕ) = 5 by rfl,
    show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at heq
  refine ⟨η, hη, ?_⟩
  linarith

end Quadrature

end
