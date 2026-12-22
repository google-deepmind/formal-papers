module

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
import PaperLib.NumericalAnalysis.FiniteVolume.GeneralizedMinmod

/-!
# Three-Argument Minmod Extensions, Generalized MUSCL Bounds, and Finite-Cell Conservation

Reusable one-dimensional finite-volume extensions built directly on the canonical carriers
`minmod3`, `genMinmodSlope`, `genMusclLeftPlus`, and `genMusclRightMinus` from
`PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind` (and the shared `minmod3` algebraic lemmas
from `PaperLib.NumericalAnalysis.FiniteVolume.GeneralizedMinmod`), together with finite-cell
discrete conservation on `Fin M` (`finCellFluxDiff`):

1. **Additional `minmod3` algebraic and ordering lemmas**: middle-argument one-sided bounds
   (`minmod3_le_mid_of_nonneg`, `mid_le_minmod3_of_nonpos`), collinear amplification
   (`minmod3_mul_self_of_one_le`), and compatibility aliases for right-associated composition,
   outer transposition, and pairwise opposite-sign vanishing.
2. **Additional generalized $\theta$-MUSCL properties**: mesh-width slope equivalences
   (`genMusclRightMinus_eq_of_genMinmodSlope`, `genMusclLeftPlus_eq_of_genMinmodSlope`),
   stencil-swap reflection duality (`genMusclLeftPlus_eq_genMusclRightMinus_swap`,
   `genMusclRightMinus_eq_genMusclLeftPlus_swap`), positive-scaling and translation equivariance
   (`genMusclRightMinus_const_mul`, `genMusclLeftPlus_const_mul`, `genMusclRightMinus_add_const`,
   `genMusclLeftPlus_add_const`), unrestricted-$\theta$ extremum clipping, `[lo, hi]` box
   invariance (`genMusclRightMinus_mem_Icc_box`, `genMusclLeftPlus_mem_Icc_box`), and
   componentwise vector-sum bounds on `ι → ℝ` (`sum_genMusclRightMinus_nonneg`,
   `sum_genMusclLeftPlus_nonneg`, `sum_genMusclRightMinus_le_add`,
   `sum_genMusclLeftPlus_le_add`).
3. **Finite-cell conservative flux differences and summation by parts on `Fin M`**:
   `finCellFluxDiff`, full grid telescoping (`sum_finCellFluxDiff`), zero-boundary conservation
   (`sum_finCellFluxDiff_eq_zero`), contiguous cluster telescoping (`sum_Icc_finCellFluxDiff`),
   and scalar and `dotProduct` discrete summation by parts with boundary terms and under no-flux
   boundary conditions (`sum_mul_finCellFluxDiff_eq_neg_sum`,
   `sum_dotProduct_finCellFluxDiff_eq_neg_sum`).
4. **Sharpness counterexamples and multicomponent overshoot witnesses**: loss of second-order
   affine exactness when $\theta < 1$ (`genMusclRightMinus_affine_lt_of_lt_one`), universal
   unit-interval overshoot when $\theta > 2$
   (`exists_genMusclRightMinus_gt_one_mem_Icc_of_two_lt`), and two-species unit-simplex sum
   overshoot under independent componentwise reconstruction
   (`exists_sum_genMusclRightMinus_gt_one_fin_two`).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `minmod3_eq_minmod_minmod`, `minmod3_comm_outer`,
  `minmod3_eq_zero_of_mul_nonpos_left`, `minmod3_eq_zero_of_mul_nonpos_right`,
  `minmod3_eq_zero_of_mul_nonpos_outer`, `minmod3_le_mid_of_nonneg`, `mid_le_minmod3_of_nonpos`,
  `minmod3_mul_self_of_one_le`, `genMusclRightMinus_eq_of_genMinmodSlope`,
  `genMusclLeftPlus_eq_of_genMinmodSlope`, `genMusclLeftPlus_eq_genMusclRightMinus_swap`,
  `genMusclRightMinus_eq_genMusclLeftPlus_swap`, `genMusclRightMinus_const_mul`,
  `genMusclLeftPlus_const_mul`, `genMusclRightMinus_add_const`, `genMusclLeftPlus_add_const`,
  `genMinmodSlope_eq_zero_of_extremum_unrestricted`,
  `genMusclLeftPlus_eq_of_extremum_unrestricted`, `genMusclRightMinus_eq_of_extremum_unrestricted`,
  `genMusclRightMinus_mem_Icc_box`, `genMusclLeftPlus_mem_Icc_box`,
  `sum_genMusclRightMinus_nonneg`, `sum_genMusclLeftPlus_nonneg`, `sum_genMusclRightMinus_le_add`,
  `sum_genMusclLeftPlus_le_add`, `finCellFluxDiff`, `sum_finCellFluxDiff`,
  `sum_finCellFluxDiff_eq_zero`, `sum_Icc_finCellFluxDiff`, `sum_mul_finCellFluxDiff`,
  `sum_mul_finCellFluxDiff_eq_neg_sum`, `sum_dotProduct_finCellFluxDiff`,
  `sum_dotProduct_finCellFluxDiff_eq_neg_sum`, `genMusclRightMinus_affine_lt_of_lt_one`,
  `one_lt_genMusclRightMinus_of_two_lt`, `exists_genMusclRightMinus_gt_one_mem_Icc_of_two_lt`,
  `exists_sum_genMusclRightMinus_gt_one_fin_two`.

## References

* Rafael Bailo, José A. Carrillo, Jingwei Hu, *Bound-Preserving Finite-Volume Schemes for
  Systems of Continuity Equations with Saturation*, arXiv:2110.08186 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Additional `minmod3` Algebraic and Ordering Properties -/

section Minmod3Extensions

/-- Right-associated composition identity: $\mathrm{minmod}_3(a, b, c) =
\mathrm{minmod}(a, \mathrm{minmod}(b, c))$. -/
theorem minmod3_eq_minmod_minmod (a b c : ℝ) :
    minmod3 a b c = minmod a (minmod b c) :=
  minmod3_eq_minmod_right a b c

/-- Transposition symmetry in the outer arguments of `minmod3`. -/
theorem minmod3_comm_outer (a b c : ℝ) : minmod3 a b c = minmod3 c b a :=
  minmod3_comm_13 a b c

/-- Vanishing of `minmod3` when the first two arguments have nonpositive product ($a b \le 0$). -/
theorem minmod3_eq_zero_of_mul_nonpos_left {a b c : ℝ} (h : a * b ≤ 0) :
    minmod3 a b c = 0 :=
  minmod3_eq_zero_of_mul_nonpos_12 h

/-- Vanishing of `minmod3` when the last two arguments have nonpositive product ($b c \le 0$). -/
theorem minmod3_eq_zero_of_mul_nonpos_right {a b c : ℝ} (h : b * c ≤ 0) :
    minmod3 a b c = 0 :=
  minmod3_eq_zero_of_mul_nonpos_23 h

/-- Vanishing of `minmod3` when the outer two arguments have nonpositive product ($a c \le 0$). -/
theorem minmod3_eq_zero_of_mul_nonpos_outer {a b c : ℝ} (h : a * c ≤ 0) :
    minmod3 a b c = 0 :=
  minmod3_eq_zero_of_mul_nonpos_13 h

/-- Upper bound by a nonnegative middle argument:
$0 \le b \implies \mathrm{minmod}_3(a, b, c) \le b$. -/
theorem minmod3_le_mid_of_nonneg {a b c : ℝ} (hb : 0 ≤ b) : minmod3 a b c ≤ b := by
  rw [minmod3_comm_left]
  exact minmod3_le_left_of_nonneg hb

/-- Lower bound by a nonpositive middle argument:
$b \le 0 \implies b \le \mathrm{minmod}_3(a, b, c)$. -/
theorem mid_le_minmod3_of_nonpos {a b c : ℝ} (hb : b ≤ 0) : b ≤ minmod3 a b c := by
  rw [minmod3_comm_left]
  exact left_le_minmod3_of_nonpos hb

/-- Scaling identity on collinear slopes: $\mathrm{minmod}_3(\theta s, s, \theta s) = s$ whenever
$\theta \ge 1$. -/
theorem minmod3_mul_self_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (s : ℝ) :
    minmod3 (θ * s) s (θ * s) = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hθs : θ * s ≤ s := by nlinarith
    have hneg : θ * s < 0 := hθs.trans_lt hs
    have hp : ¬ (0 < θ * s ∧ 0 < s ∧ 0 < θ * s) := fun h ↦ not_lt_of_gt h.2.1 hs
    have hn : θ * s < 0 ∧ s < 0 ∧ θ * s < 0 := ⟨hneg, hs, hneg⟩
    rw [minmod3_eq_ite]
    simp only [hp, ↓reduceIte, hn, and_self, max_eq_left hθs, max_eq_right hθs]
  · simp
  · have hθs : s ≤ θ * s := by nlinarith
    have hpos : 0 < θ * s := hs.trans_le hθs
    have hp : 0 < θ * s ∧ 0 < s ∧ 0 < θ * s := ⟨hpos, hs, hpos⟩
    rw [minmod3_eq_ite]
    simp only [hp, and_self, ↓reduceIte, min_eq_left hθs, min_eq_right hθs]

end Minmod3Extensions

/-! ### 2. Additional Generalized $\theta$-MUSCL Properties -/

section GenMusclExtensions

/-- Equivalence of `genMusclRightMinus` with $u_C + (\Delta x / 2)\,\sigma_\theta$ for
$\Delta x > 0$. -/
theorem genMusclRightMinus_eq_of_genMinmodSlope {dx : ℝ} (hdx : 0 < dx) (θ uL uC uR : ℝ) :
    genMusclRightMinus θ uL uC uR = uC + (dx / 2) * genMinmodSlope θ dx uL uC uR := by
  rw [genMusclRightMinus_def, ← dx_mul_genMinmodSlope hdx]
  ring

/-- Equivalence of `genMusclLeftPlus` with $u_C - (\Delta x / 2)\,\sigma_\theta$ for
$\Delta x > 0$. -/
theorem genMusclLeftPlus_eq_of_genMinmodSlope {dx : ℝ} (hdx : 0 < dx) (θ uL uC uR : ℝ) :
    genMusclLeftPlus θ uL uC uR = uC - (dx / 2) * genMinmodSlope θ dx uL uC uR := by
  rw [genMusclLeftPlus_def, ← dx_mul_genMinmodSlope hdx]
  ring

/-- Stencil reflection duality: swapping $u_L$ and $u_R$ maps `genMusclLeftPlus` to
`genMusclRightMinus`. -/
theorem genMusclLeftPlus_eq_genMusclRightMinus_swap (θ uL uC uR : ℝ) :
    genMusclLeftPlus θ uL uC uR = genMusclRightMinus θ uR uC uL := by
  rw [genMusclLeftPlus_def, genMusclRightMinus_def,
    show θ * (uC - uL) = -(θ * (uL - uC)) by ring,
    show (uR - uL) / 2 = -((uL - uR) / 2) by ring,
    show θ * (uR - uC) = -(θ * (uC - uR)) by ring,
    minmod3_neg, minmod3_comm_13]
  ring

/-- Stencil reflection duality: swapping $u_L$ and $u_R$ maps `genMusclRightMinus` to
`genMusclLeftPlus`. -/
theorem genMusclRightMinus_eq_genMusclLeftPlus_swap (θ uL uC uR : ℝ) :
    genMusclRightMinus θ uL uC uR = genMusclLeftPlus θ uR uC uL :=
  (genMusclLeftPlus_eq_genMusclRightMinus_swap θ uR uC uL).symm

/-- Positive-scaling equivariance of `genMusclRightMinus` for $c \ge 0$. -/
theorem genMusclRightMinus_const_mul {c : ℝ} (hc : 0 ≤ c) (θ uL uC uR : ℝ) :
    genMusclRightMinus θ (c * uL) (c * uC) (c * uR) = c * genMusclRightMinus θ uL uC uR := by
  rw [genMusclRightMinus_def, genMusclRightMinus_def,
    show θ * (c * uC - c * uL) = c * (θ * (uC - uL)) by ring,
    show (c * uR - c * uL) / 2 = c * ((uR - uL) / 2) by ring,
    show θ * (c * uR - c * uC) = c * (θ * (uR - uC)) by ring,
    minmod3_mul_of_nonneg hc]
  ring

/-- Positive-scaling equivariance of `genMusclLeftPlus` for $c \ge 0$. -/
theorem genMusclLeftPlus_const_mul {c : ℝ} (hc : 0 ≤ c) (θ uL uC uR : ℝ) :
    genMusclLeftPlus θ (c * uL) (c * uC) (c * uR) = c * genMusclLeftPlus θ uL uC uR := by
  rw [genMusclLeftPlus_eq_genMusclRightMinus_swap, genMusclRightMinus_const_mul hc,
    ← genMusclLeftPlus_eq_genMusclRightMinus_swap]

/-- Translation equivariance of `genMusclRightMinus`. -/
theorem genMusclRightMinus_add_const (θ uL uC uR c : ℝ) :
    genMusclRightMinus θ (uL + c) (uC + c) (uR + c) = genMusclRightMinus θ uL uC uR + c := by
  rw [genMusclRightMinus_def, genMusclRightMinus_def]
  simp only [add_sub_add_right_eq_sub]
  ring

/-- Translation equivariance of `genMusclLeftPlus`. -/
theorem genMusclLeftPlus_add_const (θ uL uC uR c : ℝ) :
    genMusclLeftPlus θ (uL + c) (uC + c) (uR + c) = genMusclLeftPlus θ uL uC uR + c := by
  rw [genMusclLeftPlus_eq_genMusclRightMinus_swap, genMusclRightMinus_add_const,
    ← genMusclLeftPlus_eq_genMusclRightMinus_swap]

/-- Extremum clipping for `genMinmodSlope` without assuming $\theta \ge 0$: whenever
$(u_C - u_L)(u_R - u_C) \le 0$, the limited slope vanishes. -/
theorem genMinmodSlope_eq_zero_of_extremum_unrestricted (θ dx : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) :
    genMinmodSlope θ dx uL uC uR = 0 := by
  rw [genMinmodSlope_def]
  apply minmod3_eq_zero_of_mul_nonpos_13
  have hprod :
      (θ * ((uC - uL) / dx)) * (θ * ((uR - uC) / dx)) =
        ((uC - uL) * (uR - uC)) * (θ / dx) ^ 2 := by ring
  rw [hprod]
  exact mul_nonpos_of_nonpos_of_nonneg hext (sq_nonneg _)

/-- Extremum clipping for `genMusclLeftPlus` without assuming $\theta \ge 0$. -/
theorem genMusclLeftPlus_eq_of_extremum_unrestricted (θ : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) :
    genMusclLeftPlus θ uL uC uR = uC := by
  have hprod : (θ * (uC - uL)) * (θ * (uR - uC)) ≤ 0 := by
    rw [show (θ * (uC - uL)) * (θ * (uR - uC)) = ((uC - uL) * (uR - uC)) * θ ^ 2 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hext (sq_nonneg θ)
  rw [genMusclLeftPlus_def, minmod3_eq_zero_of_mul_nonpos_13 hprod, mul_zero, sub_zero]

/-- Extremum clipping for `genMusclRightMinus` without assuming $\theta \ge 0$. -/
theorem genMusclRightMinus_eq_of_extremum_unrestricted (θ : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) :
    genMusclRightMinus θ uL uC uR = uC := by
  rw [genMusclRightMinus_eq_genMusclLeftPlus_swap]
  exact genMusclLeftPlus_eq_of_extremum_unrestricted θ (by linarith : (uC - uR) * (uL - uC) ≤ 0)

/-- Interval box invariance for `genMusclRightMinus` when $\theta \in [0, 2]$ and
$u_C, u_R \in [\mathrm{lo}, \mathrm{hi}]$. -/
theorem genMusclRightMinus_mem_Icc_box {θ lo hi uC uR : ℝ} (hθ₀ : 0 ≤ θ) (hθ₂ : θ ≤ 2) (uL : ℝ)
    (huC : uC ∈ Set.Icc lo hi) (huR : uR ∈ Set.Icc lo hi) :
    genMusclRightMinus θ uL uC uR ∈ Set.Icc lo hi := by
  obtain ⟨hmin, hmax⟩ := genMusclRightMinus_mem_Icc hθ₀ hθ₂ uL uC uR
  exact ⟨(le_min huC.1 huR.1).trans hmin, hmax.trans (max_le huC.2 huR.2)⟩

/-- Interval box invariance for `genMusclLeftPlus` when $\theta \in [0, 2]$ and
$u_L, u_C \in [\mathrm{lo}, \mathrm{hi}]$. -/
theorem genMusclLeftPlus_mem_Icc_box {θ lo hi uL uC : ℝ} (hθ₀ : 0 ≤ θ) (hθ₂ : θ ≤ 2)
    (huL : uL ∈ Set.Icc lo hi) (huC : uC ∈ Set.Icc lo hi) (uR : ℝ) :
    genMusclLeftPlus θ uL uC uR ∈ Set.Icc lo hi := by
  obtain ⟨hmin, hmax⟩ := genMusclLeftPlus_mem_Icc hθ₀ hθ₂ uL uC uR
  exact ⟨(le_min huL.1 huC.1).trans hmin, hmax.trans (max_le huL.2 huC.2)⟩

/-- Nonnegativity of componentwise `genMusclRightMinus` sums for $\theta \in [0, 2]$ and nonnegative
adjacent state vectors $v_C, v_E$. -/
theorem sum_genMusclRightMinus_nonneg {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₂ : θ ≤ 2)
    (vW : ι → ℝ) {vC vE : ι → ℝ} (hvC : ∀ p, 0 ≤ vC p) (hvE : ∀ p, 0 ≤ vE p) :
    0 ≤ ∑ p : ι, genMusclRightMinus θ (vW p) (vC p) (vE p) :=
  Finset.sum_nonneg fun p _ ↦
    genMusclRightMinus_nonneg hθ₀ hθ₂ (vW p) (hvC p) (hvE p)

/-- Nonnegativity of componentwise `genMusclLeftPlus` sums for $\theta \in [0, 2]$ and nonnegative
adjacent state vectors $v_W, v_C$. -/
theorem sum_genMusclLeftPlus_nonneg {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₂ : θ ≤ 2)
    {vW vC : ι → ℝ} (hvW : ∀ p, 0 ≤ vW p) (hvC : ∀ p, 0 ≤ vC p) (vE : ι → ℝ) :
    0 ≤ ∑ p : ι, genMusclLeftPlus θ (vW p) (vC p) (vE p) :=
  Finset.sum_nonneg fun p _ ↦
    genMusclLeftPlus_nonneg hθ₀ hθ₂ (hvW p) (hvC p) (vE p)

/-- Componentwise vector-sum upper bound for `genMusclRightMinus`: when $\theta \in [0, 2]$ and
$v_C, v_E \ge 0$, the reconstructed component sum is bounded by
$\sum_p v_{C,p} + \sum_p v_{E,p}$. -/
theorem sum_genMusclRightMinus_le_add {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₂ : θ ≤ 2) (vW : ι → ℝ) {vC vE : ι → ℝ} (hvC : ∀ p, 0 ≤ vC p) (hvE : ∀ p, 0 ≤ vE p) :
    ∑ p : ι, genMusclRightMinus θ (vW p) (vC p) (vE p) ≤ (∑ p : ι, vC p) + ∑ p : ι, vE p := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hmax := (genMusclRightMinus_mem_Icc hθ₀ hθ₂ (vW p) (vC p) (vE p)).2
  exact hmax.trans (max_le (by linarith [hvE p]) (by linarith [hvC p]))

/-- Componentwise vector-sum upper bound for `genMusclLeftPlus`: when $\theta \in [0, 2]$ and
$v_W, v_C \ge 0$, the reconstructed component sum is bounded by
$\sum_p v_{W,p} + \sum_p v_{C,p}$. -/
theorem sum_genMusclLeftPlus_le_add {ι : Type*} [Fintype ι] {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₂ : θ ≤ 2) {vW vC : ι → ℝ} (hvW : ∀ p, 0 ≤ vW p) (hvC : ∀ p, 0 ≤ vC p) (vE : ι → ℝ) :
    ∑ p : ι, genMusclLeftPlus θ (vW p) (vC p) (vE p) ≤ (∑ p : ι, vW p) + ∑ p : ι, vC p := by
  simp_rw [genMusclLeftPlus_eq_genMusclRightMinus_swap]
  rw [add_comm]
  exact sum_genMusclRightMinus_le_add hθ₀ hθ₂ vE hvC hvW

end GenMusclExtensions

/-! ### 3. Finite-Cell Conservative Flux Differences and Summation by Parts on `Fin M` -/

section FinConservation

/-- Discrete cell flux difference $F_{i+1} - F_i$ across cell $i \in \mathrm{Fin}\,M$ for an
interface flux array $F : \mathrm{Fin}\,(M + 1) \to E$. -/
@[expose] def finCellFluxDiff {M : ℕ} {E : Type*} [Sub E] (F : Fin (M + 1) → E) (i : Fin M) : E :=
  F i.succ - F i.castSucc

theorem finCellFluxDiff_def {M : ℕ} {E : Type*} [Sub E] (F : Fin (M + 1) → E) :
    finCellFluxDiff F = fun i ↦ F i.succ - F i.castSucc := rfl

@[simp, grind =]
theorem finCellFluxDiff_apply {M : ℕ} {E : Type*} [Sub E] (F : Fin (M + 1) → E) (i : Fin M) :
    finCellFluxDiff F i = F i.succ - F i.castSucc := rfl

private lemma sum_Iio_fin_succ_sub_castSucc {M : ℕ} {E : Type*} [AddCommGroup E]
    (f : Fin (M + 1) → E) (k : Fin (M + 1)) :
    (∑ i : Fin M with i.val < k.val, (f i.succ - f i.castSucc)) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun i : Fin M ↦ i.val < j.succ.val) =
        insert j (Finset.univ.filter (fun i : Fin M ↦ i.val < j.castSucc.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin M ↦ i.val < j.castSucc.val) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih]
    abel

private lemma sum_fin_succ_sub_castSucc {M : ℕ} {E : Type*} [AddCommGroup E]
    (f : Fin (M + 1) → E) :
    (∑ i : Fin M, (f i.succ - f i.castSucc)) = f (Fin.last M) - f 0 := by
  have h := sum_Iio_fin_succ_sub_castSucc f (Fin.last M)
  rwa [show Finset.univ.filter (fun i : Fin M ↦ i.val < (Fin.last M).val) = Finset.univ by
    ext i; simp] at h

/-- Full discrete telescoping of `finCellFluxDiff` across all $M$ cells:
$\sum_{i=0}^{M-1} (F_{i+1} - F_i) = F_M - F_0$. -/
theorem sum_finCellFluxDiff {M : ℕ} {E : Type*} [AddCommGroup E] (F : Fin (M + 1) → E) :
    ∑ i : Fin M, finCellFluxDiff F i = F (Fin.last M) - F 0 :=
  sum_fin_succ_sub_castSucc F

/-- Exact discrete conservation under homogeneous (no-flux) exterior boundary conditions
$F_0 = 0$ and $F_M = 0$. -/
theorem sum_finCellFluxDiff_eq_zero {M : ℕ} {E : Type*} [AddCommGroup E]
    {F : Fin (M + 1) → E} (h0 : F 0 = 0) (hM : F (Fin.last M) = 0) :
    ∑ i : Fin M, finCellFluxDiff F i = 0 := by
  rw [sum_finCellFluxDiff, hM, h0, sub_zero]

/-- Contiguous-cluster telescoping on `Fin M`: for $j \le k$, summing `finCellFluxDiff F` over
$i \in [j, k]$ yields $F_{k+1} - F_j$. -/
theorem sum_Icc_finCellFluxDiff {M : ℕ} {E : Type*} [AddCommGroup E]
    (F : Fin (M + 1) → E) {j k : Fin M} (hjk : j ≤ k) :
    ∑ i ∈ Finset.Icc j k, finCellFluxDiff F i = F k.succ - F j.castSucc := by
  let S_lo := Finset.univ.filter (fun i : Fin M ↦ i.val < j.castSucc.val)
  let S_hi := Finset.univ.filter (fun i : Fin M ↦ i.val < k.succ.val)
  have hdisj : Disjoint S_lo (Finset.Icc j k) := by
    rw [Finset.disjoint_left]
    intro i hlo hmem
    simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hlo
    simp only [Finset.mem_Icc, Fin.le_def] at hmem
    omega
  have hunion : S_lo ∪ Finset.Icc j k = S_hi := by
    ext i
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc, Fin.val_castSucc, Fin.val_succ, Fin.le_def]
    have hjk' : j.val ≤ k.val := Fin.le_def.mp hjk
    omega
  have hsum : (∑ i ∈ S_lo, finCellFluxDiff F i) + ∑ i ∈ Finset.Icc j k, finCellFluxDiff F i =
      ∑ i ∈ S_hi, finCellFluxDiff F i := by
    rw [← Finset.sum_union hdisj, hunion]
  have hlo_eq : ∑ i ∈ S_lo, finCellFluxDiff F i = F j.castSucc - F 0 :=
    sum_Iio_fin_succ_sub_castSucc F j.castSucc
  have hhi_eq : ∑ i ∈ S_hi, finCellFluxDiff F i = F k.succ - F 0 :=
    sum_Iio_fin_succ_sub_castSucc F k.succ
  calc ∑ i ∈ Finset.Icc j k, finCellFluxDiff F i
      = ((∑ i ∈ S_lo, finCellFluxDiff F i) + ∑ i ∈ Finset.Icc j k, finCellFluxDiff F i) -
          ∑ i ∈ S_lo, finCellFluxDiff F i := by abel
    _ = (F k.succ - F 0) - (F j.castSucc - F 0) := by rw [hsum, hhi_eq, hlo_eq]
    _ = F k.succ - F j.castSucc := by abel

/-- Discrete summation by parts on $M + 1$ cells with general boundary fluxes:
$\sum_{i=0}^M \xi_i (F_{i+1} - F_i) = \xi_M F_{M+1} - \xi_0 F_0 -
\sum_{r=0}^{M-1} (\xi_{r+1} - \xi_r) F_{r+1}$. -/
theorem sum_mul_finCellFluxDiff {M : ℕ} {R : Type*} [Ring R]
    (ξ : Fin (M + 1) → R) (F : Fin (M + 2) → R) :
    ∑ i : Fin (M + 1), ξ i * finCellFluxDiff F i =
      ξ (Fin.last M) * F (Fin.last (M + 1)) - ξ 0 * F 0 -
        ∑ r : Fin M, (ξ r.succ - ξ r.castSucc) * F r.succ.castSucc := by
  simp_rw [finCellFluxDiff_apply, mul_sub]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i : Fin (M + 1) ↦ ξ i * F i.castSucc)]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, sub_mul, Finset.sum_sub_distrib]
  abel

/-- Scalar discrete summation by parts on $M + 1$ cells under no-flux boundary conditions
$F_0 = 0$ and $F_{M+1} = 0$. -/
theorem sum_mul_finCellFluxDiff_eq_neg_sum {M : ℕ} {R : Type*} [Ring R]
    (ξ : Fin (M + 1) → R) {F : Fin (M + 2) → R}
    (h0 : F 0 = 0) (hlast : F (Fin.last (M + 1)) = 0) :
    ∑ i : Fin (M + 1), ξ i * finCellFluxDiff F i =
      -∑ r : Fin M, (ξ r.succ - ξ r.castSucc) * F r.succ.castSucc := by
  rw [sum_mul_finCellFluxDiff, h0, hlast, mul_zero, mul_zero, sub_zero, zero_sub]

/-- Vector `dotProduct` discrete summation by parts on $M + 1$ cells with general boundary
fluxes. -/
theorem sum_dotProduct_finCellFluxDiff {M : ℕ} {ι R : Type*} [Fintype ι] [Ring R]
    (ξ : Fin (M + 1) → ι → R) (F : Fin (M + 2) → ι → R) :
    ∑ i : Fin (M + 1), dotProduct (ξ i) (finCellFluxDiff F i) =
      dotProduct (ξ (Fin.last M)) (F (Fin.last (M + 1))) - dotProduct (ξ 0) (F 0) -
        ∑ r : Fin M, dotProduct (ξ r.succ - ξ r.castSucc) (F r.succ.castSucc) := by
  simp only [dotProduct, finCellFluxDiff_apply, Pi.sub_apply]
  rw [Finset.sum_comm]
  have hcomp : ∀ p : ι,
      ∑ i : Fin (M + 1), ξ i p * (F i.succ p - F i.castSucc p) =
        ξ (Fin.last M) p * F (Fin.last (M + 1)) p - ξ 0 p * F 0 p -
          ∑ r : Fin M, (ξ r.succ p - ξ r.castSucc p) * F r.succ.castSucc p :=
    fun p ↦ sum_mul_finCellFluxDiff (fun i ↦ ξ i p) (fun j ↦ F j p)
  simp_rw [hcomp, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

/-- Vector `dotProduct` discrete summation by parts on $M + 1$ cells under no-flux boundary
conditions $F_0 = 0$ and $F_{M+1} = 0$. -/
theorem sum_dotProduct_finCellFluxDiff_eq_neg_sum {M : ℕ} {ι R : Type*} [Fintype ι] [Ring R]
    (ξ : Fin (M + 1) → ι → R) {F : Fin (M + 2) → ι → R}
    (h0 : F 0 = 0) (hlast : F (Fin.last (M + 1)) = 0) :
    ∑ i : Fin (M + 1), dotProduct (ξ i) (finCellFluxDiff F i) =
      -∑ r : Fin M, dotProduct (ξ r.succ - ξ r.castSucc) (F r.succ.castSucc) := by
  rw [sum_dotProduct_finCellFluxDiff, h0, hlast, dotProduct_zero, dotProduct_zero,
    sub_zero, zero_sub]

end FinConservation

/-! ### 4. Domain-Authentic Sharpness Counterexamples and Multicomponent Witnesses -/

section Witnesses

/-- Sharpness of $\theta \ge 1$ for second-order affine exactness: for every $\theta < 1$, the East
reconstruction on the unit-slope affine stencil $(0, 1, 2)$ strictly underpredicts the exact
interface value $3 / 2$. -/
theorem genMusclRightMinus_affine_lt_of_lt_one {θ : ℝ} (hθ : θ < 1) :
    genMusclRightMinus θ 0 1 2 < 3 / 2 := by
  rw [genMusclRightMinus_def,
    show θ * ((1 : ℝ) - 0) = θ by ring,
    show ((2 : ℝ) - 0) / 2 = 1 by ring,
    show θ * ((2 : ℝ) - 1) = θ by ring]
  have hm : minmod3 θ 1 θ < 1 := by
    by_cases hpos : 0 < θ
    · have hp : 0 < θ ∧ 0 < (1 : ℝ) ∧ 0 < θ := ⟨hpos, one_pos, hpos⟩
      rw [minmod3_eq_ite]
      simp only [hp, and_self, ↓reduceIte, min_eq_right hθ.le, min_self]
      exact hθ
    · have hp : ¬ (0 < θ ∧ 0 < (1 : ℝ) ∧ 0 < θ) := fun h ↦ hpos h.1
      have hn : ¬ (θ < 0 ∧ (1 : ℝ) < 0 ∧ θ < 0) := fun h ↦ not_lt_of_gt one_pos h.2.1
      rw [minmod3_eq_ite]
      simp only [hp, ↓reduceIte, hn]
      exact one_pos
  linarith

/-- Explicit overshoot witness: for every $\theta > 2$, the monotone unit-interval stencil
$(0, 4/5, 1)$ produces an East MUSCL reconstruction strictly exceeding $1$. -/
theorem one_lt_genMusclRightMinus_of_two_lt {θ : ℝ} (hθ : 2 < θ) :
    1 < genMusclRightMinus θ 0 (4 / 5) 1 := by
  rw [genMusclRightMinus_def,
    show θ * ((4 / 5 : ℝ) - 0) = 4 * θ / 5 by ring,
    show ((1 : ℝ) - 0) / 2 = 1 / 2 by ring,
    show θ * ((1 : ℝ) - 4 / 5) = θ / 5 by ring]
  have hp : 0 < 4 * θ / 5 ∧ 0 < (1 / 2 : ℝ) ∧ 0 < θ / 5 :=
    ⟨by linarith, by norm_num, by linarith⟩
  rw [minmod3_eq_ite]
  simp only [hp, and_self, ↓reduceIte]
  have hgt : 2 / 5 < min (4 * θ / 5) (min (1 / 2) (θ / 5)) :=
    lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  linarith

/-- Universal overshoot counterexample for $\theta > 2$: for every $\theta > 2$, there exist cell
averages $u_W, u_C, u_E \in [0, 1]$ such that `genMusclRightMinus θ uW uC uE > 1`. -/
theorem exists_genMusclRightMinus_gt_one_mem_Icc_of_two_lt {θ : ℝ} (hθ : 2 < θ) :
    ∃ uW ∈ Set.Icc (0 : ℝ) 1, ∃ uC ∈ Set.Icc (0 : ℝ) 1, ∃ uE ∈ Set.Icc (0 : ℝ) 1,
      1 < genMusclRightMinus θ uW uC uE :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, 4 / 5, ⟨by norm_num, by norm_num⟩, 1, ⟨zero_le_one, le_rfl⟩,
    one_lt_genMusclRightMinus_of_two_lt hθ⟩

/-- Concrete two-species unit-simplex sum-overshoot witness: on `Fin 2 → ℝ`, independent
componentwise reconstruction with $\theta = 2$ on nonnegative states satisfying
$\sum_p v_{W,p}, \sum_p v_{C,p}, \sum_p v_{E,p} \le 1$ can produce a reconstructed sum strictly
exceeding $1$ ($3/4 + 1/2 = 5/4 > 1$). -/
theorem exists_sum_genMusclRightMinus_gt_one_fin_two :
    ∃ vW vC vE : Fin 2 → ℝ,
      (∀ p, 0 ≤ vW p) ∧ (∀ p, 0 ≤ vC p) ∧ (∀ p, 0 ≤ vE p) ∧
      ∑ p, vW p ≤ 1 ∧ ∑ p, vC p ≤ 1 ∧ ∑ p, vE p ≤ 1 ∧
      1 < ∑ p, genMusclRightMinus 2 (vW p) (vC p) (vE p) := by
  refine ⟨![0, 0], ![1 / 2, 1 / 2], ![1, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p <;> norm_num
  · intro p; fin_cases p <;> norm_num
  · intro p; fin_cases p <;> norm_num
  · simp [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two]
    have h0 : genMusclRightMinus 2 0 (1 / 2) 1 = 3 / 4 := by
      have hp : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 := by norm_num
      rw [genMusclRightMinus_def,
        show (2 : ℝ) * (1 / 2 - 0) = 1 by norm_num,
        show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num,
        show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num,
        minmod3_eq_ite]
      simp only [hp, and_self, ↓reduceIte]
      norm_num
    have h1 : genMusclRightMinus 2 0 (1 / 2) 0 = 1 / 2 :=
      genMusclRightMinus_eq_of_extremum (by norm_num) (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

end Witnesses

end NumericalAnalysis.FiniteVolume
