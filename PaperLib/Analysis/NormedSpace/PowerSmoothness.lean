module

public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $q$-Smooth Normed Spaces, Xu's Bregman Inequality, and Duality Map Regularity

This module develops $q$-smooth real seminormed and normed spaces (`NormedSpace.IsQSmoothWith` and
`NormedSpace.IsQSmooth`), Xu's power-type norm and Bregman upper bounds (`1 < q ≤ 2`), the
dimensional upper bound `q ≤ 2` whenever `2 ≤ Module.rank ℝ E`, weak*-closedness of $p$-duality
sets, bidual inversion of `NormedSpace.dualityMapP` under Hölder conjugate exponents, uniform
continuity of `NormedSpace.dualityMapP` on bounded subsets of uniformly smooth spaces, and
Hilbert-space specializations.

## Main declarations

* `NormedSpace.IsQSmoothWith`, `NormedSpace.IsQSmooth`,
  `NormedSpace.IsQSmoothWith.isUniformlySmooth`, `NormedSpace.IsQSmoothWith.isSmoothNorm`,
  `NormedSpace.monotoneOn_modulusOfSmoothness_div`, `NormedSpace.isQSmoothWith_of_subsingleton`,
  `LinearIsometry.isQSmoothWith`, `LinearIsometry.isQSmooth`, `LinearIsometryEquiv.isQSmooth_iff`.
* `NormedSpace.IsQSmoothBregmanWith`, `NormedSpace.IsQSmoothBregmanWith.norm_add_rpow_le`,
  `NormedSpace.IsQSmoothWith.exists_isQSmoothBregmanWith`,
  `NormedSpace.IsQSmooth.exists_isQSmoothBregmanWith`.
* `NormedSpace.IsQSmoothWith.le_two_of_rank_ge_two`,
  `NormedSpace.IsQSmooth.le_two_of_rank_ge_two`.
* `NormedSpace.isClosed_toWeakDual_dualitySetP`,
  `NormedSpace.inclusionInDoubleDual_mem_dualitySetP_dualityMapP`,
  `NormedSpace.dualityMapP_strongDual_dualityMapP`,
  `NormedSpace.bregmanDist_strongDual_dualityMapP`, `NormedSpace.uniformContinuousOn_dualityMapP`.
* `InnerProductSpace.isQSmoothWith_two`, `InnerProductSpace.isQSmooth_two`,
  `NormedSpace.isQSmoothWith_real_two`, `NormedSpace.isQSmoothBregmanWith_real_two_one`,
  `NormedSpace.isQSmoothWith_real`, `NormedSpace.not_isQSmooth_pi_fin_two`,
  `NormedSpace.not_isQSmooth_euclidean_fin_two_of_two_lt`.

## References

* B. Jin, Z. Kereta, *On the Convergence of Stochastic Gradient Descent for Linear Inverse
  Problems in Banach Spaces*, arXiv:2302.05197 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped InnerProductSpace Topology

namespace NormedSpace

/-! ### $q$-Smoothness definitions and basic properties -/

section QSmoothDefs

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` is **$q$-smooth with constant `K`** if `1 < q`, `0 < K`, and
`modulusOfSmoothness E τ ≤ K * τ ^ q` for all `τ > 0`. -/
def IsQSmoothWith (q K : ℝ) : Prop :=
  1 < q ∧ 0 < K ∧ ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ q

/-- A real seminormed space `E` is **$q$-smooth** if it is $q$-smooth with some constant `K > 0`. -/
def IsQSmooth (q : ℝ) : Prop := ∃ K, IsQSmoothWith E q K

/-- Definitional equality for `NormedSpace.IsQSmoothWith`. -/
theorem isQSmoothWith_def (q K : ℝ) : IsQSmoothWith E q K =
    (1 < q ∧ 0 < K ∧ ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ q) := rfl

/-- Definitional equality for `NormedSpace.IsQSmooth`. -/
theorem isQSmooth_def (q : ℝ) : IsQSmooth E q = ∃ K, IsQSmoothWith E q K := rfl

/-- The secant slope `τ ↦ modulusOfSmoothness E τ / τ` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_modulusOfSmoothness_div :
    MonotoneOn (fun τ : ℝ ↦ modulusOfSmoothness E τ / τ) (Set.Ioi 0) := by
  intro s hs t ht hst
  simpa [modulusOfSmoothness_zero] using (convexOn_modulusOfSmoothness E).secant_mono
    (mem_univ (0 : ℝ)) (mem_univ s) (mem_univ t) (ne_of_gt hs) (ne_of_gt ht) hst

/-- Every subsingleton real seminormed space is $q$-smooth for any `1 < q` and `0 < K`. -/
theorem isQSmoothWith_of_subsingleton [Subsingleton E] {q K : ℝ} (hq : 1 < q) (hK : 0 < K) :
    IsQSmoothWith E q K := by
  refine ⟨hq, hK, fun τ hτ ↦ ?_⟩
  rw [modulusOfSmoothness_eq_zero_of_subsingleton]
  exact mul_nonneg hK.le (Real.rpow_nonneg hτ.le q)

variable {E}

/-- Characterization of `NormedSpace.IsQSmoothWith`. -/
theorem isQSmoothWith_iff {q K : ℝ} : IsQSmoothWith E q K ↔
    1 < q ∧ 0 < K ∧ ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ q := Iff.rfl

/-- Characterization of `NormedSpace.IsQSmooth`. -/
theorem isQSmooth_iff {q : ℝ} : IsQSmooth E q ↔ ∃ K, IsQSmoothWith E q K := Iff.rfl

/-- Quantitative $q$-smoothness implies $q$-smoothness. -/
theorem IsQSmoothWith.isQSmooth {q K : ℝ} (h : IsQSmoothWith E q K) : IsQSmooth E q := ⟨K, h⟩

/-- The smoothness exponent `q` of `IsQSmoothWith E q K` satisfies `1 < q`. -/
theorem IsQSmoothWith.one_lt {q K : ℝ} (h : IsQSmoothWith E q K) : 1 < q := h.1

/-- The smoothness constant `K` of `IsQSmoothWith E q K` satisfies `0 < K`. -/
theorem IsQSmoothWith.const_pos {q K : ℝ} (h : IsQSmoothWith E q K) : 0 < K := h.2.1

/-- The smoothness exponent `q` of `IsQSmooth E q` satisfies `1 < q`. -/
theorem IsQSmooth.one_lt {q : ℝ} (h : IsQSmooth E q) : 1 < q := h.choose_spec.one_lt

/-- Quantitative $q$-smoothness bound `modulusOfSmoothness E τ ≤ K * τ ^ q` for all `0 ≤ τ`. -/
theorem IsQSmoothWith.modulusOfSmoothness_le {q K : ℝ} (h : IsQSmoothWith E q K)
    {τ : ℝ} (hτ : 0 ≤ τ) : modulusOfSmoothness E τ ≤ K * τ ^ q := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp [Real.zero_rpow (by linarith [h.one_lt] : q ≠ 0)]
  · exact h.2.2 τ hτ_pos

/-- Every $q$-smooth real seminormed space (with constant `K`) is uniformly smooth. -/
theorem IsQSmoothWith.isUniformlySmooth {q K : ℝ} (h : IsQSmoothWith E q K) :
    IsUniformlySmooth E := by
  refine ⟨squeeze_zero' (g := fun τ : ℝ ↦ K * τ ^ (q - 1)) ?_ ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact div_nonneg (modulusOfSmoothness_nonneg E τ) hτ.le
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hdiv := div_le_div_of_nonneg_right (h.2.2 τ hτ) hτ.le
    rw [show τ ^ q = τ ^ (q - 1) * τ by
      nth_rw 3 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; ring_nf] at hdiv
    exact hdiv.trans_eq (by field_simp [hτ.ne'])
  · have hq1 : 0 < q - 1 := by linarith [h.one_lt]
    have hcont : Continuous (fun τ : ℝ ↦ K * τ ^ (q - 1)) := continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hq1.le)
    simpa [Real.zero_rpow hq1.ne'] using ((hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)

/-- Every $q$-smooth real seminormed space is uniformly smooth. -/
theorem IsQSmooth.isUniformlySmooth {q : ℝ} (h : IsQSmooth E q) : IsUniformlySmooth E :=
  h.choose_spec.isUniformlySmooth

end QSmoothDefs

section QSmoothNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Every $q$-smooth real normed space (with constant `K`) has a smooth norm. -/
theorem IsQSmoothWith.isSmoothNorm {q K : ℝ} (h : IsQSmoothWith E q K) : IsSmoothNorm E :=
  @IsUniformlySmooth.toIsSmoothNorm E _ _ h.isUniformlySmooth

/-- Every $q$-smooth real normed space has a smooth norm. -/
theorem IsQSmooth.isSmoothNorm {q : ℝ} (h : IsQSmooth E q) : IsSmoothNorm E :=
  h.choose_spec.isSmoothNorm
end QSmoothNormed

end NormedSpace

namespace LinearIsometry
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
/-- Linear isometric embeddings pull back `IsQSmoothWith F q K` to `IsQSmoothWith E q K`. -/
theorem isQSmoothWith {q K : ℝ} (f : E →ₗᵢ[ℝ] F) (h : NormedSpace.IsQSmoothWith F q K) :
    NormedSpace.IsQSmoothWith E q K :=
  ⟨h.one_lt, h.const_pos, fun τ hτ ↦ (f.modulusOfSmoothness_le τ).trans (h.2.2 τ hτ)⟩

/-- Linear isometric embeddings pull back `IsQSmooth F q` to `IsQSmooth E q`. -/
theorem isQSmooth {q : ℝ} (f : E →ₗᵢ[ℝ] F) (h : NormedSpace.IsQSmooth F q) :
    NormedSpace.IsQSmooth E q := ⟨h.choose, f.isQSmoothWith h.choose_spec⟩
end LinearIsometry

namespace LinearIsometryEquiv
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
/-- Linear isometric equivalences preserve and reflect `IsQSmoothWith`. -/
theorem isQSmoothWith_iff (f : E ≃ₗᵢ[ℝ] F) (q K : ℝ) :
    NormedSpace.IsQSmoothWith E q K ↔ NormedSpace.IsQSmoothWith F q K :=
  ⟨fun h ↦ f.symm.toLinearIsometry.isQSmoothWith h, fun h ↦ f.toLinearIsometry.isQSmoothWith h⟩

/-- Linear isometric equivalences preserve and reflect `IsQSmooth`. -/
theorem isQSmooth_iff (f : E ≃ₗᵢ[ℝ] F) (q : ℝ) :
    NormedSpace.IsQSmooth E q ↔ NormedSpace.IsQSmooth F q :=
  ⟨fun h ↦ f.symm.toLinearIsometry.isQSmooth h, fun h ↦ f.toLinearIsometry.isQSmooth h⟩
end LinearIsometryEquiv

namespace Submodule
variable {R E : Type*} [SMul ℝ R] [Ring R] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Module R E] [IsScalarTower ℝ R E]
/-- Every submodule of a $q$-smooth space with constant `K` is $q$-smooth with constant `K`. -/
theorem isQSmoothWith (s : Submodule R E) {q K : ℝ} (h : NormedSpace.IsQSmoothWith E q K) :
    NormedSpace.IsQSmoothWith s q K := (s.restrictScalars ℝ).subtypeₗᵢ.isQSmoothWith h

/-- Every submodule of a $q$-smooth space is $q$-smooth. -/
theorem isQSmooth (s : Submodule R E) {q : ℝ} (h : NormedSpace.IsQSmooth E q) :
    NormedSpace.IsQSmooth s q := (s.restrictScalars ℝ).subtypeₗᵢ.isQSmooth h
end Submodule

/-! ### Xu's $q$-smoothness norm and Bregman upper bound (`1 < q ≤ 2`) -/

namespace NormedSpace

section XuBregmanAux

private lemma abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {a b M : ℝ}
    (hcont : ContinuousOn f (uIcc a b))
    (hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo (min a b) (max a b), |f' t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [uIcc_of_le hab.le] at hcont; rw [min_eq_left hab.le, max_eq_right hab.le] at hderiv hbound
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont hderiv
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
    rw [show f b - f a = f' c * (b - a) by linarith, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c hc) (abs_nonneg _)
  · simp
  · rw [uIcc_of_ge hba.le] at hcont; rw [min_eq_right hba.le, max_eq_left hba.le] at hderiv hbound
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hba hcont hderiv
    rw [eq_div_iff (sub_ne_zero.mpr hba.ne')] at hslope
    rw [show |f b - f a| = |f' c| * |b - a| by
      rw [show f b - f a = -f' c * (a - b) by linarith, abs_mul, abs_neg, abs_sub_comm a b]]
    exact mul_le_mul_of_nonneg_right (hbound c hc) (abs_nonneg _)

private lemma rpow_add_sub_le_of_le_one {q a b : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 3 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a + b) ^ q - a ^ q ≤ 5 / 2 * q * b := by
  have hab : a ≤ a + b := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (uIcc a (a + b)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])
  have hderiv : ∀ t ∈ Ioo (min a (a + b)) (max a (a + b)),
      HasDerivAt (fun x : ℝ ↦ x ^ q) (q * t ^ (q - 1)) t := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun t ht ↦ Real.hasDerivAt_rpow_const (p := q) (Or.inl (by linarith [ht.1]))
  have hbound : ∀ t ∈ Ioo (min a (a + b)) (max a (a + b)), |q * t ^ (q - 1)| ≤ 5 / 2 * q := by
    rw [min_eq_left hab, max_eq_right hab]; intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hpow1 : t ^ (q - 1) ≤ (5 / 2 : ℝ) ^ (q - 1) :=
      Real.rpow_le_rpow ht_pos.le (by linarith [ht.2]) (by linarith)
    have hpow2 : (5 / 2 : ℝ) ^ (q - 1) ≤ 5 / 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 2)
        (by linarith : q - 1 ≤ 1)
    rw [abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ q) (Real.rpow_nonneg ht_pos.le _))]
    nlinarith [hpow1.trans hpow2]
  have hmvt := abs_sub_le_of_hasDerivAt_bound hcont hderiv hbound
  rw [show |(a + b) - a| = b by rw [add_sub_cancel_left, abs_of_nonneg hb0]] at hmvt
  exact (le_abs_self _).trans hmvt

private lemma one_add_rpow_le_quadratic {q s : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hs : |s| ≤ 1 / 2) :
    (1 + s) ^ q ≤ 1 + q * s + 2 * q * (q - 1) * s ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hsub : ∀ t : ℝ, |t| ≤ 1 / 2 → |(1 + t) ^ (q - 1) - 1| ≤ 2 * (q - 1) * |t| := fun t ht ↦ by
    have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (q - 1)) (uIcc 1 (1 + t)) :=
      continuousOn_id.rpow_const fun r hr ↦
        Or.inl (by rcases mem_uIcc.mp hr with h | h <;> dsimp <;> linarith)
    have hderiv : ∀ r ∈ Ioo (min 1 (1 + t)) (max 1 (1 + t)),
        HasDerivAt (fun x : ℝ ↦ x ^ (q - 1)) ((q - 1) * r ^ (q - 2)) r := fun r hr ↦ by
      have hr_pos : 0 < r := by linarith [le_min (by norm_num : (1 / 2 : ℝ) ≤ 1) h1t, hr.1]
      convert Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hr_pos.ne') using 1; ring_nf
    have hbound : ∀ r ∈ Ioo (min 1 (1 + t)) (max 1 (1 + t)),
        |(q - 1) * r ^ (q - 2)| ≤ 2 * (q - 1) := fun r hr ↦ by
      have hr_ge : 1 / 2 ≤ r := by linarith [le_min (by norm_num : (1 / 2 : ℝ) ≤ 1) h1t, hr.1]
      have hpow1 : r ^ (q - 2) ≤ (1 / 2 : ℝ) ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hr_ge (by linarith)
      have hpow2 : (1 / 2 : ℝ) ^ (q - 2) = (2 : ℝ) ^ (2 - q) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      have hpow3 : (2 : ℝ) ^ (2 - q) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 2 - q ≤ 1)
      rw [abs_of_nonneg (mul_nonneg hq1_pos.le (Real.rpow_nonneg (by linarith : 0 ≤ r) _))]
      nlinarith [hpow1.trans (hpow2.trans_le hpow3)]
    simpa [Real.one_rpow] using abs_sub_le_of_hasDerivAt_bound hcont hderiv hbound
  let g : ℝ → ℝ := fun x ↦ (1 + x) ^ q - 1 - q * x
  let g' : ℝ → ℝ := fun x ↦ q * ((1 + x) ^ (q - 1) - 1)
  have huIcc_abs : ∀ t ∈ uIcc 0 s, |t| ≤ |s| := fun t ht ↦ by
    rcases mem_uIcc.mp ht with h | h
    · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self s)
    · rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs s)
  have hcont : ContinuousOn g (uIcc 0 s) :=
    (((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [(abs_le.mp ((huIcc_abs t ht).trans hs)).1])).sub
      continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  have hderiv : ∀ t ∈ Ioo (min 0 s) (max 0 s), HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by
      linarith [(abs_le.mp ((huIcc_abs t (Ioo_subset_Icc_self ht)).trans hs)).1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have ha : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ q) (q * (1 + t) ^ (q - 1)) t := by
      convert h1.rpow_const (p := q) (Or.inl h1t.ne') using 1; ring
    have hb : HasDerivAt (fun x : ℝ ↦ q * x) q t := by simpa using (hasDerivAt_id t).const_mul q
    convert (ha.sub_const 1).sub hb using 1; dsimp only [g']; ring
  have hbound : ∀ t ∈ Ioo (min 0 s) (max 0 s), |g' t| ≤ 2 * q * (q - 1) * |s| := fun t ht ↦ by
    have ht_le := huIcc_abs t (Ioo_subset_Icc_self ht)
    dsimp only [g']; rw [abs_mul, abs_of_pos hq_pos]
    have h1 := mul_le_mul_of_nonneg_left (hsub t (ht_le.trans hs)) hq_pos.le
    have h2 := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 2 * q * (q - 1))
    linarith
  have hmvt := abs_sub_le_of_hasDerivAt_bound hcont hderiv hbound
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at hmvt
  have hle : g s ≤ 2 * q * (q - 1) * s ^ 2 :=
    (le_abs_self (g s)).trans (hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs]))
  dsimp only [g] at hle; linarith

private noncomputable def xuBregmanConst (q K : ℝ) : ℝ := max 1 (max (3 ^ q + q * 2 ^ (q - 1))
  (max ((4 * K) ^ q + 2 * q * K) (5 * q * K + 2 * q * (q - 1))))

end XuBregmanAux

section XuBregman

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- A smooth real seminormed space `E` satisfies `IsQSmoothBregmanWith E q G` if `0 < G` and
`bregmanDist q x y ≤ G / q * ‖x - y‖ ^ q` for all `x, y : E`. -/
def IsQSmoothBregmanWith (q G : ℝ) : Prop :=
  0 < G ∧ ∀ x y : E, bregmanDist q x y ≤ G / q * ‖x - y‖ ^ q

/-- Definitional equality for `NormedSpace.IsQSmoothBregmanWith`. -/
theorem isQSmoothBregmanWith_def (q G : ℝ) : IsQSmoothBregmanWith E q G =
    (0 < G ∧ ∀ x y : E, bregmanDist q x y ≤ G / q * ‖x - y‖ ^ q) := rfl

variable {E}

/-- Characterization of `NormedSpace.IsQSmoothBregmanWith`. -/
theorem isQSmoothBregmanWith_iff {q G : ℝ} : IsQSmoothBregmanWith E q G ↔
    0 < G ∧ ∀ x y : E, bregmanDist q x y ≤ G / q * ‖x - y‖ ^ q := Iff.rfl

/-- **Xu's $q$-smoothness norm inequality**: if `IsQSmoothBregmanWith E q G`, then
`‖x + y‖ ^ q / q ≤ ‖x‖ ^ q / q + dualityMapP q x y + G / q * ‖y‖ ^ q` for all `x, y : E`. -/
theorem IsQSmoothBregmanWith.norm_add_rpow_le {q G : ℝ} (h : IsQSmoothBregmanWith E q G)
    (x y : E) : ‖x + y‖ ^ q / q ≤ ‖x‖ ^ q / q + dualityMapP q x y + G / q * ‖y‖ ^ q := by
  have hbd := h.2 (x + y) x
  rw [bregmanDist_def, add_sub_cancel_left] at hbd; linarith

private lemma xu_unit_sphere_bound {q K : ℝ} (hq2 : q ≤ 2) (h : IsQSmoothWith E q K)
    {u : E} (hu : ‖u‖ = 1) (w : E) :
    ‖u + w‖ ^ q ≤ 1 + q * dualityMap ℝ u w + xuBregmanConst q K * ‖w‖ ^ q := by
  set G : ℝ := xuBregmanConst q K
  have hq1 : 1 < q := h.one_lt
  have hK : 0 < K := h.const_pos
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  set j : StrongDual ℝ E := dualityMap ℝ u
  have hj_norm : ‖j‖ = 1 := by simp [j, hu]
  have hj_u : j u = 1 := by simp [j, hu]
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · have hw_eq : ‖w‖ = 0 := hw0.symm
    have hpow := (Real.rpow_le_rpow (norm_nonneg _)
      ((norm_add_le u w).trans (by rw [hu, hw_eq, add_zero])) hq_pos.le).trans_eq (Real.one_rpow q)
    have hjw : j w = 0 := abs_nonpos_iff.mp (by simpa [hj_norm, hw_eq] using j.le_opNorm w)
    rw [hw_eq, Real.zero_rpow hq_pos.ne', hjw, mul_zero, add_zero, mul_zero, add_zero]; exact hpow
  · by_cases hw_half : 1 / 2 ≤ ‖w‖
    · have hpow1 : ‖u + w‖ ^ q ≤ 3 ^ q * ‖w‖ ^ q := (Real.rpow_le_rpow (norm_nonneg _)
        (by have := norm_add_le u w; linarith : ‖u + w‖ ≤ 3 * ‖w‖) hq_pos.le).trans_eq
        (Real.mul_rpow (by norm_num) (norm_nonneg w))
      have h2w_pow : 1 ≤ 2 ^ (q - 1) * ‖w‖ ^ (q - 1) := by
        have hp := Real.rpow_le_rpow zero_le_one (by linarith : 1 ≤ 2 * ‖w‖) hq1_pos.le
        rwa [Real.one_rpow, Real.mul_rpow (by norm_num) (norm_nonneg w)] at hp
      have h4 : ‖w‖ ^ (q - 1) * ‖w‖ = ‖w‖ ^ q := by
        nth_rw 2 [← Real.rpow_one ‖w‖]; rw [← Real.rpow_add hw_pos]; ring_nf
      have hjw_neg : -q * j w ≤ q * 2 ^ (q - 1) * ‖w‖ ^ q := by
        have h1 : -j w ≤ ‖w‖ := (neg_le_abs (j w)).trans (by simpa [hj_norm] using j.le_opNorm w)
        have h2 : -q * j w ≤ q * ‖w‖ := by nlinarith
        have h3 := mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left h2w_pow hq_pos.le :
            q ≤ q * (2 ^ (q - 1) * ‖w‖ ^ (q - 1))) (norm_nonneg w)
        linarith [show q * (2 ^ (q - 1) * ‖w‖ ^ (q - 1)) * ‖w‖ = q * 2 ^ (q - 1) * ‖w‖ ^ q by
          rw [← h4]; ring]
      have hG_mul := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _) :
        3 ^ q + q * 2 ^ (q - 1) ≤ G) (Real.rpow_nonneg (norm_nonneg w) q)
      linarith
    · push Not at hw_half
      set τ : ℝ := ‖w‖
      have hv_norm : ‖τ⁻¹ • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have h1 := le_modulusOfSmoothness E (τ := τ) hu.le hv_norm.le
      rw [show τ • (τ⁻¹ • w) = w by rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]] at h1
      have hrho : (‖u + w‖ + ‖u - w‖) / 2 - 1 ≤ K * τ ^ q := h1.trans (h.2.2 τ hw_pos)
      have hsub_ge : 1 - j w ≤ ‖u - w‖ :=
        (by rw [map_sub, hj_u] : 1 - j w = j (u - w)) ▸
          (le_abs_self _).trans (by simpa [hj_norm] using j.le_opNorm (u - w))
      have huw_le : ‖u + w‖ ≤ 1 + j w + 2 * K * τ ^ q := by linarith
      set s : ℝ := j w
      have hs_abs : |s| ≤ τ := by simpa [s, hj_norm] using j.le_opNorm w
      have hs_half : |s| ≤ 1 / 2 := hs_abs.trans hw_half.le
      have hτ_lt_one : τ < 1 := by linarith
      by_cases hbig : 1 < 2 * K * τ ^ q
      · have hp := Real.rpow_le_rpow (norm_nonneg _)
          (by have := norm_add_le u w; linarith : ‖u + w‖ ≤ 4 * K * τ ^ q) hq_pos.le
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hw_pos.le q),
          ← Real.rpow_mul hw_pos.le] at hp
        have huw_pow : ‖u + w‖ ^ q ≤ (4 * K) ^ q * τ ^ q := hp.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hw_pos hτ_lt_one.le (by nlinarith : q ≤ q * q))
          (Real.rpow_nonneg (by positivity) q))
        have hqs_neg : -q * s ≤ 2 * q * K * τ ^ q := by
          have h1 : -s ≤ τ := (neg_le_abs s).trans hs_abs
          have h2 : -q * s ≤ q * 1 := by nlinarith
          nlinarith
        have hG_mul := mul_le_mul_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
            (4 * K) ^ q + 2 * q * K ≤ G) (Real.rpow_nonneg hw_pos.le q)
        linarith
      · push Not at hbig
        have huw_pow := Real.rpow_le_rpow (norm_nonneg _) huw_le hq_pos.le
        have hmvt := rpow_add_sub_le_of_le_one hq1 hq2 (a := 1 + s) (b := 2 * K * τ ^ q)
          (by linarith [(abs_le.mp hs_half).1]) (by linarith [(abs_le.mp hs_half).2])
          (by positivity) hbig
        have hquad := one_add_rpow_le_quadratic hq1 hq2 hs_half
        have hs2_tau2 : s ^ 2 ≤ τ ^ 2 := by
          rw [← sq_abs s]; exact sq_le_sq' (by linarith [abs_nonneg s]) hs_abs
        have hs2_le : s ^ 2 ≤ τ ^ q := hs2_tau2.trans (by
          rw [← Real.rpow_two τ]; exact Real.rpow_le_rpow_of_exponent_ge hw_pos hτ_lt_one.le hq2)
        have hquad_tau := mul_le_mul_of_nonneg_left hs2_le
          (show 0 ≤ 2 * q * (q - 1) by positivity)
        have h5 : 5 / 2 * q * (2 * K * τ ^ q) = 5 * q * K * τ ^ q := by ring
        have hG_mul := mul_le_mul_of_nonneg_right
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
            5 * q * K + 2 * q * (q - 1) ≤ G) (Real.rpow_nonneg hw_pos.le q)
        linarith

private lemma norm_add_rpow_le_xu {q K : ℝ} (hq2 : q ≤ 2) (h : IsQSmoothWith E q K) (x y : E) :
    ‖x + y‖ ^ q ≤ ‖x‖ ^ q + q * dualityMapP q x y + xuBregmanConst q K * ‖y‖ ^ q := by
  set G : ℝ := xuBregmanConst q K
  have hq1 : 1 < q := h.one_lt
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hx_eq : ‖x‖ = 0 := hx0.symm
    have hxy_pow := Real.rpow_le_rpow (norm_nonneg _)
      ((norm_add_le x y).trans (by rw [hx_eq, zero_add])) hq_pos.le
    have hJ0 : dualityMapP q x y = 0 := abs_nonpos_iff.mp (by
      simpa [norm_dualityMapP hq1, hx_eq, Real.zero_rpow hq1_pos.ne'] using
        (dualityMapP q x).le_opNorm y)
    have hG_mul := le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg y) q)
      (le_max_left 1 _ : 1 ≤ G)
    rw [hx_eq, Real.zero_rpow hq_pos.ne', hJ0, mul_zero, add_zero, zero_add]
    exact hxy_pow.trans hG_mul
  · set u : E := ‖x‖⁻¹ • x
    set w : E := ‖x‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (xu_unit_sphere_bound hq2 h hu_norm w)
      (Real.rpow_pos_of_pos hx_pos q).le
    have hlhs : ‖x‖ ^ q * ‖u + w‖ ^ q = ‖x + y‖ ^ q := by
      rw [show x + y = ‖x‖ • (u + w) by
        dsimp only [u, w]; simp only [smul_add, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul],
        norm_smul, Real.norm_of_nonneg hx_pos.le, Real.mul_rpow hx_pos.le (norm_nonneg _)]
    have hy_pow : ‖x‖ ^ q * ‖w‖ ^ q = ‖y‖ ^ q := by
      rw [show ‖w‖ = ‖x‖⁻¹ * ‖y‖ by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)],
        Real.mul_rpow (inv_nonneg.mpr hx_pos.le) (norm_nonneg y), ← mul_assoc,
        ← Real.mul_rpow hx_pos.le (inv_nonneg.mpr hx_pos.le), mul_inv_cancel₀ hx_pos.ne',
        Real.one_rpow, one_mul]
    have hJ_term : ‖x‖ ^ q * dualityMap ℝ u w = dualityMapP q x y := by
      rw [show dualityMap ℝ u = ‖x‖⁻¹ • dualityMap ℝ x by
        dsimp only [u]; rw [dualityMap_smul, star_trivial]]
      simp only [w, smul_apply, map_smul, smul_eq_mul, dualityMapP_def]
      rw [← mul_assoc, ← mul_assoc, show ‖x‖ ^ q * ‖x‖⁻¹ * ‖x‖⁻¹ = ‖x‖ ^ (q - 2) by
        rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; ring_nf]
    rw [hlhs, mul_add, mul_add, mul_one, ← mul_assoc, mul_comm (‖x‖ ^ q) q, mul_assoc,
      hJ_term, ← mul_assoc, mul_comm (‖x‖ ^ q) G, mul_assoc, hy_pow] at hmul
    exact hmul

/-- **Xu's $q$-smoothness Bregman upper bound**: every $q$-smooth smooth real seminormed space
with `q ≤ 2` satisfies `IsQSmoothBregmanWith E q G` for some `G > 0`. -/
theorem IsQSmoothWith.exists_isQSmoothBregmanWith {q K : ℝ} (hq2 : q ≤ 2)
    (h : IsQSmoothWith E q K) : ∃ G, IsQSmoothBregmanWith E q G := by
  set G : ℝ := xuBregmanConst q K
  have hq_pos : 0 < q := by linarith [h.one_lt]
  refine ⟨G, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a b ↦ ?_⟩
  have hspec := norm_add_rpow_le_xu hq2 h b (a - b); rw [add_sub_cancel] at hspec
  have hdiv := div_le_div_of_nonneg_right hspec hq_pos.le
  rw [show (‖b‖ ^ q + q * dualityMapP q b (a - b) + G * ‖a - b‖ ^ q) / q =
      ‖b‖ ^ q / q + dualityMapP q b (a - b) + G / q * ‖a - b‖ ^ q by
    field_simp [hq_pos.ne']] at hdiv
  rw [bregmanDist_def]; linarith

/-- Existential version of Xu's $q$-smoothness Bregman upper bound: for `1 < q ≤ 2`, every
$q$-smooth smooth real seminormed space satisfies `IsQSmoothBregmanWith E q G` for some `G > 0`. -/
theorem IsQSmooth.exists_isQSmoothBregmanWith {q : ℝ} :
    1 < q → q ≤ 2 → IsQSmooth E q → ∃ G, IsQSmoothBregmanWith E q G :=
  fun _ hq2 ⟨_, hK⟩ ↦ hK.exists_isQSmoothBregmanWith hq2

end XuBregman

/-! ### Rank `≥ 2` upper bound `q ≤ 2` -/

section RankUpperBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_linearIndependent_pair_of_two_le_rank (hrank : 2 ≤ Module.rank ℝ E) :
    ∃ e₁ e₂ : E, e₂ ≠ 0 ∧ ∀ a c : ℝ, a • e₁ + c • e₂ = 0 → a = 0 ∧ c = 0 := by
  have hnontriv : Nontrivial E := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    have hr0 : Module.rank ℝ E = 0 := rank_subsingleton' ℝ E; rw [hr0] at hrank; norm_num at hrank
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : E)
  have hnot_top : Submodule.span ℝ {e₁} ≠ ⊤ := by
    intro htop
    have hr1 : Module.rank ℝ (Submodule.span ℝ {e₁}) ≤ 1 := by
      simpa using rank_span_le ({e₁} : Set E)
    have hrE : Module.rank ℝ E ≤ 1 := by rw [← rank_top ℝ E, ← htop]; exact hr1
    exact absurd (hrank.trans hrE) (by norm_num)
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : E, e₂ ∉ Submodule.span ℝ {e₁} := by
    by_contra! hall; exact hnot_top (eq_top_iff.mpr fun x _ ↦ hall x)
  refine ⟨e₁, e₂, fun h0 ↦ he₂ (h0 ▸ Submodule.zero_mem _), fun a c hac ↦ ?_⟩
  have hc : c = 0 := by
    by_contra hc0
    have heq : e₂ = (-c⁻¹ * a) • e₁ := by
      have h1 : c • e₂ = (-a) • e₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hac
      rw [← inv_smul_smul₀ hc0 e₂, h1, smul_smul]; ring_nf
    exact he₂ (heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e₁)))
  subst hc; rw [zero_smul, add_zero] at hac
  exact ⟨(smul_eq_zero.mp hac).resolve_right he₁, rfl⟩

private lemma exists_unit_pair_norm_add_smul_ge_one (hrank : 2 ≤ Module.rank ℝ E) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ∀ R : ℝ, 1 ≤ ‖u + R • v‖ := by
  obtain ⟨e₁, e₂, he₂_ne, hlin⟩ := exists_linearIndependent_pair_of_two_le_rank hrank
  have he₂_pos : 0 < ‖e₂‖ := norm_pos_iff.mpr he₂_ne
  set M : ℝ := (2 * ‖e₁‖ + 1) / ‖e₂‖
  have hM_pos : 0 < M := by positivity
  let ψ : ℝ → ℝ := fun t ↦ ‖e₁ + t • e₂‖
  have hψ_cont : Continuous ψ := (continuous_const.add (continuous_id.smul continuous_const)).norm
  obtain ⟨t₀, _, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : -M ≤ M)) hψ_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, by linarith⟩
  have hψ_global : ∀ t : ℝ, ψ t₀ ≤ ψ t := fun t ↦ by
    by_cases ht : t ∈ Icc (-M) M
    · exact ht₀_min ht
    · have hMt : M < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact ht
      have htri : |t| * ‖e₂‖ - ‖e₁‖ ≤ ψ t := by
        simpa [add_comm, norm_smul, Real.norm_eq_abs] using norm_sub_norm_le (t • e₂) (-e₁)
      have hM_mul : M * ‖e₂‖ = 2 * ‖e₁‖ + 1 := div_mul_cancel₀ _ he₂_pos.ne'
      have ht₀_le : ψ t₀ ≤ ‖e₁‖ := by simpa [ψ] using ht₀_min h0_mem
      nlinarith
  set m : ℝ := ψ t₀
  have hm_pos : 0 < m := norm_pos_iff.mpr fun h0 ↦ one_ne_zero (hlin 1 t₀ (by simpa using h0)).1
  refine ⟨m⁻¹ • (e₁ + t₀ • e₂), ‖e₂‖⁻¹ • e₂, ?_, ?_, fun R ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne']
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he₂_pos.le), inv_mul_cancel₀ he₂_pos.ne']
  · have heq : m⁻¹ • (e₁ + t₀ • e₂) + R • (‖e₂‖⁻¹ • e₂) =
        m⁻¹ • (e₁ + (t₀ + R * m * ‖e₂‖⁻¹) • e₂) := by
      calc
        m⁻¹ • (e₁ + t₀ • e₂) + R • (‖e₂‖⁻¹ • e₂) =
            m⁻¹ • e₁ + ((m⁻¹ * t₀ + R * ‖e₂‖⁻¹) • e₂) := by
          rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]
        _ = m⁻¹ • e₁ + (m⁻¹ * (t₀ + R * m * ‖e₂‖⁻¹)) • e₂ := by
          congr 2; field_simp [hm_pos.ne', he₂_pos.ne']
        _ = m⁻¹ • (e₁ + (t₀ + R * m * ‖e₂‖⁻¹) • e₂) := by rw [smul_add, ← smul_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left (hψ_global (t₀ + R * m * ‖e₂‖⁻¹))
      (inv_nonneg.mpr hm_pos.le)
    rwa [inv_mul_cancel₀ hm_pos.ne'] at hmul

private lemma second_diff_le_of_isQSmoothWith {u v : E} (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (hmin : ∀ R : ℝ, 1 ≤ ‖u + R • v‖) {q K : ℝ} (h : IsQSmoothWith E q K)
    {R hstep : ℝ} (hR : R ∈ Icc (0 : ℝ) 3) (hh_pos : 0 < hstep) :
    ‖u + (R + hstep) • v‖ - 2 * ‖u + R • v‖ + ‖u + (R - hstep) • v‖ ≤ 8 * K * hstep ^ q := by
  let φ : ℝ → ℝ := fun r ↦ ‖u + r • v‖
  change φ (R + hstep) - 2 * φ R + φ (R - hstep) ≤ 8 * K * hstep ^ q
  have hφR_ge : 1 ≤ φ R := hmin R
  have hφR_pos : 0 < φ R := by linarith
  have hφR_le : φ R ≤ 4 := by
    have htri := norm_add_le u (R • v)
    rw [hu_norm, norm_smul, Real.norm_of_nonneg hR.1, hv_norm, mul_one] at htri; linarith [hR.2]
  set x : E := (φ R)⁻¹ • (u + R • v)
  set τ : ℝ := hstep / φ R
  have hx_norm : ‖x‖ ≤ 1 := by dsimp only [x]; rw [norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hφR_pos.le), inv_mul_cancel₀ hφR_pos.ne']
  have hτ_pos : 0 < τ := div_pos hh_pos hφR_pos
  have hpm_norm : ∀ σ : ℝ, φ R * ‖x + (σ / φ R) • v‖ = φ (R + σ) := fun σ ↦ by
    have heq : φ R • (x + (σ / φ R) • v) = u + (R + σ) • v := by
      dsimp only [x]
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hφR_pos.ne', one_smul,
        mul_comm (φ R), div_mul_cancel₀ σ hφR_pos.ne', add_assoc, ← add_smul]
    dsimp only [φ]; rw [← heq, norm_smul, Real.norm_of_nonneg hφR_pos.le]
  have hadd_norm : φ R * ‖x + τ • v‖ = φ (R + hstep) := hpm_norm hstep
  have hsub_norm : φ R * ‖x - τ • v‖ = φ (R - hstep) := by
    have hneg := hpm_norm (-hstep)
    rwa [show (-hstep / φ R) • v = -(τ • v) by rw [neg_div, neg_smul],
      ← sub_eq_add_neg, ← sub_eq_add_neg] at hneg
  have hmul := mul_le_mul_of_nonneg_left ((le_modulusOfSmoothness E (τ := τ) hx_norm
    hv_norm.le).trans (h.2.2 τ hτ_pos)) (by positivity : 0 ≤ 2 * φ R)
  have hlhs : 2 * φ R * ((‖x + τ • v‖ + ‖x - τ • v‖) / 2 - 1) =
      φ (R + hstep) + φ (R - hstep) - 2 * φ R := by linarith
  have hq_pos : 0 < q := by linarith [h.one_lt]
  have hrhs : 2 * φ R * (K * τ ^ q) ≤ 8 * K * hstep ^ q := by
    have htau_pow := Real.rpow_le_rpow hτ_pos.le (div_le_self hh_pos.le hφR_ge) hq_pos.le
    have hK_nn : 0 ≤ K := h.const_pos.le
    exact (by gcongr : 2 * φ R * (K * τ ^ q) ≤ 2 * 4 * (K * hstep ^ q)).trans_eq (by ring)
  linarith

/-- **Dimensional upper bound on the smoothness exponent**: any real normed space `E` with
`2 ≤ Module.rank ℝ E` that is $q$-smooth with constant `K` satisfies `q ≤ 2`. -/
theorem IsQSmoothWith.le_two_of_rank_ge_two (hrank : 2 ≤ Module.rank ℝ E) {q K : ℝ}
    (h : IsQSmoothWith E q K) : q ≤ 2 := by
  by_contra hq2; push Not at hq2
  obtain ⟨u, v, hu_norm, hv_norm, hmin⟩ := exists_unit_pair_norm_add_smul_ge_one hrank
  let φ : ℝ → ℝ := fun R ↦ ‖u + R • v‖
  have hφ_zero : φ 0 = 1 := by simp [φ, hu_norm]
  have hφ_three : 2 ≤ φ 3 := by
    have h1 : ‖(3 : ℝ) • v‖ - ‖u‖ ≤ ‖u + (3 : ℝ) • v‖ := by
      simpa [add_comm] using norm_sub_norm_le ((3 : ℝ) • v) (-u)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu_norm, hv_norm] at h1; linarith
  have hmain : ∀ n : ℕ, 1 ≤ 8 * K * 3 ^ q * ((n : ℝ) + 1) ^ (2 - q) := by
    intro n
    set N : ℝ := (n : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    set hstep : ℝ := 3 / N
    have hh_pos : 0 < hstep := by positivity
    let Δ : ℕ → ℝ := fun k ↦ φ (((k + 1 : ℕ) : ℝ) * hstep) - φ ((k : ℝ) * hstep)
    have hΔ0 : Δ 0 ≤ 8 * K * hstep ^ q := by
      have hs0 := second_diff_le_of_isQSmoothWith hu_norm hv_norm hmin h
        ⟨le_rfl, by norm_num⟩ hh_pos
      have hneg : 1 ≤ φ (-hstep) := hmin (-hstep)
      change φ (0 + hstep) - 2 * φ 0 + φ (0 - hstep) ≤ 8 * K * hstep ^ q at hs0
      rw [zero_add, zero_sub, hφ_zero] at hs0
      dsimp only [Δ]; simp only [Nat.cast_zero, zero_add, zero_mul, hφ_zero]
      change φ (↑(1 : ℕ) * hstep) - 1 ≤ 8 * K * hstep ^ q
      simp only [Nat.cast_one, one_mul]; linarith
    have hΔ_bound : ∀ k : ℕ, k ≤ n → Δ k ≤ ((k + 1 : ℕ) : ℝ) * (8 * K * hstep ^ q) := by
      intro k hk
      induction k with
      | zero => simpa using hΔ0
      | succ j ih =>
        have ihj := ih (Nat.le_of_succ_le hk)
        set R : ℝ := ((j + 1 : ℕ) : ℝ) * hstep
        have hR_mem : R ∈ Icc (0 : ℝ) 3 := ⟨by positivity, (mul_le_mul_of_nonneg_right
          (by dsimp only [N]; exact_mod_cast Nat.le_succ_of_le hk)
          (by positivity : 0 ≤ 3 / N)).trans_eq (mul_div_cancel₀ 3 hN_pos.ne')⟩
        have hsR := second_diff_le_of_isQSmoothWith hu_norm hv_norm hmin h hR_mem hh_pos
        have hstep_diff : Δ (j + 1) - Δ j = φ (R + hstep) - 2 * φ R + φ (R - hstep) := by
          dsimp only [Δ, R]; push_cast; ring_nf
        rw [show ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        change φ (R + hstep) - 2 * φ R + φ (R - hstep) ≤ 8 * K * hstep ^ q at hsR
        linarith
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), Δ k = φ 3 - 1 := by
      simpa [Δ, show ((n : ℝ) + 1) * hstep = 3 by
        dsimp only [hstep, N]; exact mul_div_cancel₀ 3 hN_pos.ne', hφ_zero] using
        Finset.sum_range_sub (fun k : ℕ ↦ φ ((k : ℝ) * hstep)) (n + 1)
    have hsum_le : ∑ k ∈ Finset.range (n + 1), Δ k ≤ N * (N * (8 * K * hstep ^ q)) := by
      simpa [Finset.card_range, nsmul_eq_mul, N] using
        Finset.sum_le_card_nsmul (Finset.range (n + 1)) Δ (N * (8 * K * hstep ^ q)) fun k hk ↦
          (hΔ_bound k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
            (mul_le_mul_of_nonneg_right (by
              dsimp only [N]; exact_mod_cast Nat.succ_le_succ
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
              (by have := h.const_pos.le; positivity))
    have hrpow : N * (N / N ^ q) = N ^ (2 - q) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
      nth_rw 1 [← Real.rpow_one N]; nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
    have hpow_eq : N * (N * (8 * K * hstep ^ q)) = 8 * K * 3 ^ q * N ^ (2 - q) := by
      dsimp only [hstep]; rw [Real.div_rpow (by norm_num) hN_pos.le]
      rw [show N * (N * (8 * K * (3 ^ q / N ^ q))) = 8 * K * 3 ^ q * (N * (N / N ^ q)) by ring,
        hrpow]
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ 8 * K * 3 ^ q * ((n : ℝ) + 1) ^ (2 - q)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (2 - q)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (by linarith : 0 < -(2 - q))
      rwa [show -(-(2 - q)) = 2 - q by ring] at h
    simpa using (hrpow.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (8 * K * 3 ^ q)
  linarith [ge_of_tendsto hlim (Eventually.of_forall hmain)]

/-- Any $q$-smooth real normed space with `2 ≤ Module.rank ℝ E` satisfies `q ≤ 2`. -/
theorem IsQSmooth.le_two_of_rank_ge_two (hrank : 2 ≤ Module.rank ℝ E) {q : ℝ}
    (h : IsQSmooth E q) : q ≤ 2 := h.choose_spec.le_two_of_rank_ge_two hrank

end RankUpperBound

/-! ### Weak*-closedness, bidual inversion, and uniform continuity of `dualityMapP` -/

section WeakDualAndBidual

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `1 < p` and any `x : E`, the image of `dualitySetP p x` in `WeakDual ℝ E` is
weak*-closed. -/
theorem isClosed_toWeakDual_dualitySetP {p : ℝ} (hp : 1 < p) (x : E) :
    IsClosed (StrongDual.toWeakDual '' dualitySetP p x) := by
  have heq : StrongDual.toWeakDual '' dualitySetP p x =
      {g : WeakDual ℝ E | g x = ‖x‖ ^ p} ∩
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (‖x‖ ^ (p - 1))) := by
    ext g; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact (mem_dualitySetP_iff_norm_le_of_one_lt hp).mp hf
    · rintro ⟨hgx, hgn⟩; exact ⟨WeakDual.toStrongDual g,
        (mem_dualitySetP_iff_norm_le_of_one_lt hp).mpr ⟨hgx, hgn⟩, rfl⟩
  rw [heq]
  exact (isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id x)).inter
    (WeakDual.isClosed_closedBall (0 : StrongDual ℝ E) (‖x‖ ^ (p - 1)))

variable [IsSmoothNorm E]

/-- For Hölder conjugate exponents `p.HolderConjugate q` on a smooth real seminormed space `E`,
the canonical bidual image `inclusionInDoubleDual ℝ E x` lies in
`dualitySetP q (dualityMapP p x)`. -/
theorem inclusionInDoubleDual_mem_dualitySetP_dualityMapP {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : E) :
    inclusionInDoubleDual ℝ E x ∈ dualitySetP q (dualityMapP p x) := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hconj := hpq.inv_add_inv_eq_one
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hexp : (p - 1) * q = p := by field_simp at hconj; linarith
  rw [mem_dualitySetP_iff_norm_le_of_one_lt hq1]
  refine ⟨?_, ?_⟩
  · change dualityMapP p x x = ‖dualityMapP p x‖ ^ q
    rw [dualityMapP_apply_self hp1 x, norm_dualityMapP hp1 x, ← Real.rpow_mul (norm_nonneg x), hexp]
  · have hnorm_le : ‖inclusionInDoubleDual ℝ E x‖ ≤ ‖x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun f ↦ by
        change ‖f x‖ ≤ ‖x‖ * ‖f‖; rw [mul_comm]; exact f.le_opNorm x
    have hrhs : ‖dualityMapP p x‖ ^ (q - 1) = ‖x‖ := by
      rw [norm_dualityMapP hp1 x, ← Real.rpow_mul (norm_nonneg x),
        show (p - 1) * (q - 1) = 1 by linarith, Real.rpow_one]
    exact hnorm_le.trans_eq hrhs.symm

end WeakDualAndBidual

section BidualInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- **Bidual duality inversion**: if `E` and `StrongDual ℝ E` both have smooth norms and
`p.HolderConjugate q`, then `dualityMapP q (dualityMapP p x) = inclusionInDoubleDual ℝ E x`. -/
theorem dualityMapP_strongDual_dualityMapP [IsSmoothNorm (StrongDual ℝ E)] {p q : ℝ}
    (hpq : p.HolderConjugate q) (x : E) :
    dualityMapP q (dualityMapP p x) = inclusionInDoubleDual ℝ E x :=
  (eq_dualityMapP_of_mem_dualitySetP hpq.symm.lt
    (inclusionInDoubleDual_mem_dualitySetP_dualityMapP hpq x)).symm

/-- **Conjugate Bregman duality identity**: if `E` and `StrongDual ℝ E` both have smooth norms and
`p.HolderConjugate q`, then
`bregmanDist q (dualityMapP p w) (dualityMapP p z) = bregmanDist p z w`. -/
theorem bregmanDist_strongDual_dualityMapP [IsSmoothNorm (StrongDual ℝ E)] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w z : E) :
    bregmanDist q (dualityMapP p w) (dualityMapP p z) = bregmanDist p z w := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  rw [bregmanDist_eq_add_sub hq1, bregmanDist_eq_add_sub hp1,
    dualityMapP_strongDual_dualityMapP hpq z]
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hconj := hpq.inv_add_inv_eq_one
  have hexp : (p - 1) * q = p := by field_simp at hconj; linarith
  have hnorm_w : ‖dualityMapP p w‖ ^ q = ‖w‖ ^ p := by
    rw [norm_dualityMapP hp1 w, ← Real.rpow_mul (norm_nonneg w), hexp]
  have hnorm_z : ‖dualityMapP p z‖ ^ q = ‖z‖ ^ p := by
    rw [norm_dualityMapP hp1 z, ← Real.rpow_mul (norm_nonneg z), hexp]
  have hc1 : 1 / q = (p - 1) / p := by field_simp [hp0, hq0]; linarith
  have hc2 : (q - 1) / q = 1 / p := by field_simp [hp0, hq0]; linarith
  rw [hnorm_w, hnorm_z, show (inclusionInDoubleDual ℝ E z) (dualityMapP p w) = dualityMapP p w z
    from rfl, show ‖w‖ ^ p / q = (1 / q) * ‖w‖ ^ p by ring, hc1, hc2]; ring

end BidualInversion

section UniformContinuityDualityMapP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_dualityMap_sub_le [IsSmoothNorm E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    ‖dualityMap ℝ u - dualityMap ℝ v‖ ≤ 2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t := by
  set f : StrongDual ℝ E := dualityMap ℝ u
  set g : StrongDual ℝ E := dualityMap ℝ v
  have hf_norm : ‖f‖ = 1 := by simp [f, hu]
  have hg_norm : ‖g‖ = 1 := by simp [g, hv]
  have hf_u : f u = 1 := by simp [f, hu]
  have hg_v : g v = 1 := by simp [g, hv]
  have hunit : ∀ w : E, ‖w‖ = 1 →
      (f - g) w ≤ 2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t := fun w hw ↦ by
    have hid : 2 + t * (f - g) w = f (u + t • w) + g (u - t • w) + g (v - u) := by
      simp only [sub_apply, map_add, map_sub, map_smul, smul_eq_mul, hf_u, hg_v]; ring
    have h1 : f (u + t • w) ≤ ‖u + t • w‖ := by
      simpa [hf_norm] using (le_abs_self _).trans (f.le_opNorm (u + t • w))
    have h2 : g (u - t • w) ≤ ‖u - t • w‖ := by
      simpa [hg_norm] using (le_abs_self _).trans (g.le_opNorm (u - t • w))
    have h3 : g (v - u) ≤ ‖u - v‖ := by
      simpa [hg_norm, norm_sub_rev] using (le_abs_self _).trans (g.le_opNorm (v - u))
    have hrho := le_modulusOfSmoothness E (τ := t) hu.le hw.le
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : t * (f - g) w ≤ 2 * modulusOfSmoothness E t + ‖u - v‖) ht.le
    rwa [mul_div_cancel_left₀ _ ht.ne', add_div, mul_div_assoc] at hdiv
  have hrhs_nn : 0 ≤ 2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t := by
    have := modulusOfSmoothness_nonneg E t; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set w₀ : E := ‖w‖⁻¹ • w
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hneg : -(f - g) w₀ ≤ 2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t := by
      simpa [map_neg] using hunit (-w₀) (by simpa using hw₀_norm)
    have habs : |(f - g) w₀| ≤ 2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t :=
      abs_le.mpr ⟨by linarith, hunit w₀ hw₀_norm⟩
    have hw_eq : w = ‖w‖ • w₀ := by
      dsimp only [w₀]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    calc
      ‖(f - g) w‖ = |(f - g) (‖w‖ • w₀)| := by rw [← hw_eq, Real.norm_eq_abs]
      _ = ‖w‖ * |(f - g) w₀| := by rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hw_pos.le]
      _ ≤ ‖w‖ * (2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t) :=
        mul_le_mul_of_nonneg_left habs hw_pos.le
      _ = (2 * (modulusOfSmoothness E t / t) + ‖u - v‖ / t) * ‖w‖ := mul_comm _ _

private lemma uniformContinuousOn_dualityMap_sphere [IsUniformlySmooth E] :
    UniformContinuousOn (dualityMap ℝ : E → StrongDual ℝ E) (Metric.sphere (0 : E) 1) := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨t₀, ht₀, hrho⟩ := (isUniformlySmooth_iff E).1 inferInstance (ε / 4) (by linarith)
  set t : ℝ := t₀ / 2
  have ht_pos : 0 < t := half_pos ht₀
  have hrho_t : modulusOfSmoothness E t / t ≤ ε / 4 :=
    (div_le_iff₀ ht_pos).mpr (hrho t ht_pos (half_lt_self ht₀))
  refine ⟨(ε / 2) * t, by positivity, fun u hu v hv huv ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm] at hu hv; rw [dist_eq_norm] at huv ⊢
  have hle := norm_dualityMap_sub_le hu hv ht_pos
  have huv_t : ‖u - v‖ / t < ε / 2 := (div_lt_iff₀ ht_pos).mpr huv
  linarith

private lemma norm_normalize_sub_le {r R : ℝ} (hr : 0 < r) {x y : E}
    (hx1 : r / 2 ≤ ‖x‖) (hy1 : r / 2 ≤ ‖y‖) (hy2 : ‖y‖ ≤ R) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2 / r + 4 * R / r ^ 2) * ‖x - y‖ := by
  have hx_pos : 0 < ‖x‖ := by linarith
  have hy_pos : 0 < ‖y‖ := by linarith
  have htri : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
    rw [show ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y by
      rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), Real.norm_eq_abs]
  have h1 : ‖x‖⁻¹ * ‖x - y‖ ≤ (2 / r) * ‖x - y‖ := mul_le_mul_of_nonneg_right
    (by rw [inv_eq_one_div, div_le_div_iff₀ hx_pos hr]; linarith) (norm_nonneg _)
  have h2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ ≤ (4 * R / r ^ 2) * ‖x - y‖ := by
    have hdiff : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp [hx_pos.ne', hy_pos.ne']
    have habs : |‖x‖⁻¹ - ‖y‖⁻¹| ≤ ‖x - y‖ / (r / 2 * (r / 2)) := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos hx_pos hy_pos)]
      exact div_le_div₀ (norm_nonneg _) (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y)
        (by positivity) (mul_le_mul hx1 hy1 (by positivity) hx_pos.le)
    have heq : ‖x - y‖ / (r / 2 * (r / 2)) * ‖y‖ = (4 * ‖y‖ / r ^ 2) * ‖x - y‖ := by
      field_simp [hr.ne']; ring
    exact ((mul_le_mul_of_nonneg_right habs hy_pos.le).trans_eq heq).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))
  linarith

omit [NormedSpace ℝ E] in
private lemma mem_annulus_of_not_both_le {r R : ℝ} (hr : 0 < r) {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) R)
    (hnot : ¬ (‖x‖ ≤ r ∧ ‖y‖ ≤ r)) (hxy : ‖x - y‖ < r / 2) :
    r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  refine ⟨?_, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩
  by_cases hx_le : ‖x‖ ≤ r
  · have hy_gt : r < ‖y‖ := by by_contra hy_le; exact hnot ⟨hx_le, not_lt.mp hy_le⟩
    have h1 := norm_sub_norm_le y x; rw [norm_sub_rev] at h1; linarith
  · linarith [not_le.mp hx_le]

private lemma dualityMapP_eq_rpow_smul_normalize [IsSmoothNorm E] {p : ℝ} {z : E} (hz : 0 < ‖z‖) :
    dualityMapP p z = ‖z‖ ^ (p - 1) • dualityMap ℝ (‖z‖⁻¹ • z) := by
  have hdz : dualityMap ℝ z = ‖z‖ • dualityMap ℝ (‖z‖⁻¹ • z) := by
    have hz_eq : z = ‖z‖ • (‖z‖⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
    nth_rw 1 [hz_eq]; rw [dualityMap_smul, star_trivial]
  rw [dualityMapP_def, hdz, smul_smul]
  congr 1; nth_rw 2 [← Real.rpow_one ‖z‖]; rw [← Real.rpow_add hz]; ring_nf

private lemma uniformContinuousOn_dualityMapP_closedBall [IsUniformlySmooth E]
    {p : ℝ} (hp : 1 < p) {R : ℝ} (hR : 0 < R) :
    UniformContinuousOn (dualityMapP (E := E) p) (Metric.closedBall (0 : E) R) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1_pos.le
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  have hnhds : {t : ℝ | t ^ (p - 1) < ε / 4} ∈ 𝓝[≥] (0 : ℝ) := by
    have h0 : ((0 : ℝ) ^ (p - 1)) < ε / 4 := by rw [Real.zero_rpow hp1_pos.ne']; linarith
    exact (hrpow_cont (0 : ℝ) self_mem_Ici) (Iio_mem_nhds h0)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := (nhdsGE_basis_Icc (a := (0 : ℝ))).mem_iff.mp hnhds
  set r : ℝ := min r₀ R
  have hr_pos : 0 < r := lt_min hr₀_pos hR
  have hr_small : ∀ x : E, ‖x‖ ≤ r → ‖dualityMapP p x‖ < ε / 4 := fun x hx ↦ by
    rw [norm_dualityMapP hp]; exact hr₀_sub ⟨norm_nonneg x, hx.trans (min_le_left r₀ R)⟩
  set A : Set E := {x : E | r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hrpow_uc : UniformContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Icc (r / 2) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hrpow_uc (ε / 2) (half_pos hε)
  set C_R : ℝ := R ^ (p - 1) + 1
  have hCR_pos : 0 < C_R := by positivity
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_dualityMap_sphere (E := E)) (ε / (2 * C_R)) (by positivity)
  set L : ℝ := 2 / r + 4 * R / r ^ 2
  have hL_pos : 0 < L := by positivity
  set δ : ℝ := min (r / 2) (min δ₁ (δ₂ / L))
  refine ⟨δ, lt_min (half_pos hr_pos) (lt_min hδ₁ (div_pos hδ₂ hL_pos)), fun x hx y hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  by_cases hboth : ‖x‖ ≤ r ∧ ‖y‖ ≤ r
  · exact (norm_sub_le _ _).trans_lt (by linarith [hr_small x hboth.1, hr_small y hboth.2])
  · have hxy_r2 : ‖x - y‖ < r / 2 := hxy.trans_le (min_le_left _ _)
    have hx_mem : x ∈ A := mem_annulus_of_not_both_le hr_pos hx hboth hxy_r2
    have hy_mem : y ∈ A := mem_annulus_of_not_both_le hr_pos hy (fun h ↦ hboth ⟨h.2, h.1⟩)
      (by simpa [norm_sub_rev] using hxy_r2)
    have hx_pos : 0 < ‖x‖ := by linarith [hx_mem.1]
    have hy_pos : 0 < ‖y‖ := by linarith [hy_mem.1]
    set ux : E := ‖x‖⁻¹ • x
    set uy : E := ‖y‖⁻¹ • y
    have hunit : ∀ {z : E}, 0 < ‖z‖ → ‖‖z‖⁻¹ • z‖ = 1 := fun {z} hz ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
    have hux_norm : ‖ux‖ = 1 := hunit hx_pos
    have huy_norm : ‖uy‖ = 1 := hunit hy_pos
    have hux_uy : dist ux uy < δ₂ := by
      rw [dist_eq_norm]
      have hL_lt : L * ‖x - y‖ < δ₂ := by
        rw [mul_comm]
        exact (lt_div_iff₀ hL_pos).mp (hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      exact (norm_normalize_sub_le hr_pos hx_mem.1 hy_mem.1 hy_mem.2).trans_lt hL_lt
    have hrpow_diff : |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| < ε / 2 := by
      simpa [Real.dist_eq] using huc₁ ‖x‖ hx_mem ‖y‖ hy_mem (by
        rw [Real.dist_eq]; exact (abs_norm_sub_norm_le x y).trans_lt
          (hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hJ_diff : ‖dualityMap ℝ ux - dualityMap ℝ uy‖ < ε / (2 * C_R) := by
      simpa [dist_eq_norm] using huc₂ ux (mem_sphere_zero_iff_norm.mpr hux_norm)
        uy (mem_sphere_zero_iff_norm.mpr huy_norm) hux_uy
    rw [dualityMapP_eq_rpow_smul_normalize hx_pos, dualityMapP_eq_rpow_smul_normalize hy_pos]
    have htri : ‖‖x‖ ^ (p - 1) • dualityMap ℝ ux - ‖y‖ ^ (p - 1) • dualityMap ℝ uy‖ ≤
        |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * 1 + C_R * ‖dualityMap ℝ ux - dualityMap ℝ uy‖ := by
      rw [show ‖x‖ ^ (p - 1) • dualityMap ℝ ux - ‖y‖ ^ (p - 1) • dualityMap ℝ uy =
        (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) • dualityMap ℝ ux +
          ‖y‖ ^ (p - 1) • (dualityMap ℝ ux - dualityMap ℝ uy) by rw [sub_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _),
        show ‖dualityMap ℝ ux‖ = 1 by simp [hux_norm]]
      gcongr; exact (Real.rpow_le_rpow hy_pos.le hy_mem.2 hp1_pos.le).trans (by linarith)
    have hterm2 : C_R * ‖dualityMap ℝ ux - dualityMap ℝ uy‖ < ε / 2 :=
      (mul_lt_mul_of_pos_left hJ_diff hCR_pos).trans_eq (by field_simp [hCR_pos.ne'])
    linarith

/-- **Uniform continuity of `dualityMapP` on bounded sets**: on a uniformly smooth real normed
space `E`, for `1 < p`, `dualityMapP p` is uniformly continuous on every bounded subset `s`. -/
theorem uniformContinuousOn_dualityMapP [IsUniformlySmooth E] {p : ℝ} (hp : 1 < p)
    {s : Set E} (hs : Bornology.IsBounded s) :
    UniformContinuousOn (dualityMapP (E := E) p) s := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hs
  have hmax_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  exact (uniformContinuousOn_dualityMapP_closedBall hp hmax_pos).mono
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)))

end UniformContinuityDualityMapP

end NormedSpace

/-! ### Inner product space specializations -/

namespace InnerProductSpace
section Seminormed
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Every real inner product space is $2$-smooth with constant `1 / 2`. -/
theorem isQSmoothWith_two : NormedSpace.IsQSmoothWith H 2 (1 / 2) := by
  refine ⟨one_lt_two, by norm_num, fun τ _ ↦ ?_⟩
  have hsqrt : √(1 + τ ^ 2) ≤ 1 + τ ^ 2 / 2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg τ])
  have hle := modulusOfSmoothness_le ℝ (H := H) τ
  rw [Real.rpow_two]; linarith

/-- Every real inner product space is $2$-smooth. -/
theorem isQSmooth_two : NormedSpace.IsQSmooth H 2 := isQSmoothWith_two.isQSmooth
end Seminormed
end InnerProductSpace

/-! ### Non-vacuity and sharpness witnesses -/

namespace NormedSpace

/-- `ℝ` is $2$-smooth with constant `1 / 2`. -/
theorem isQSmoothWith_real_two : IsQSmoothWith ℝ 2 (1 / 2) := InnerProductSpace.isQSmoothWith_two

/-- `ℝ` is $2$-smooth. -/
theorem isQSmooth_real_two : IsQSmooth ℝ 2 := InnerProductSpace.isQSmooth_two

/-- `ℝ` satisfies Xu's Bregman upper bound `IsQSmoothBregmanWith ℝ 2 1`. -/
theorem isQSmoothBregmanWith_real_two_one : IsQSmoothBregmanWith ℝ 2 1 := by
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  rw [bregmanDist_real_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]; ring_nf; rfl

/-- Rank-one sharpness witness: `ℝ` (rank `1`) is $q$-smooth with constant `1` for any `1 < q`. -/
theorem isQSmoothWith_real {q : ℝ} (hq : 1 < q) : IsQSmoothWith ℝ q 1 := by
  refine ⟨hq, zero_lt_one, fun τ hτ ↦ ?_⟩
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hrho : modulusOfSmoothness ℝ τ ≤ 0 := by
      rw [modulusOfSmoothness_le_iff]; refine ⟨le_rfl, fun x y hx hy ↦ ?_⟩
      simp only [Real.norm_eq_abs, smul_eq_mul] at hx hy ⊢
      have hle1 : x + τ * y + (x - τ * y) ≤ 2 := by linarith [(abs_le.mp hx).2]
      have hle2 : x + τ * y - (x - τ * y) ≤ 2 := by nlinarith [(abs_le.mp hy).1, (abs_le.mp hy).2]
      have hle3 : -(x + τ * y) + (x - τ * y) ≤ 2 := by
        nlinarith [(abs_le.mp hy).1, (abs_le.mp hy).2]
      have hle4 : -(x + τ * y) - (x - τ * y) ≤ 2 := by linarith [(abs_le.mp hx).1]
      rcases abs_choice (x + τ * y) with h | h <;>
        rcases abs_choice (x - τ * y) with h' | h' <;> linarith
    exact hrho.trans (by positivity)
  · have h1 : modulusOfSmoothness ℝ τ ≤ τ := by
      simpa [abs_of_pos hτ] using modulusOfSmoothness_le_abs ℝ τ
    have h2 : τ ≤ 1 * τ ^ q := by
      rw [one_mul]; simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hτ1.le hq.le
    exact h1.trans h2

/-- Negative witness: `Fin 2 → ℝ` with the supremum norm is not $q$-smooth for any `q : ℝ`. -/
theorem not_isQSmooth_pi_fin_two (q : ℝ) : ¬ IsQSmooth (Fin 2 → ℝ) q :=
  fun h ↦ not_isUniformlySmooth_pi_fin_two h.isUniformlySmooth

/-- Rank `≥ 2` sharpness witness: `EuclideanSpace ℝ (Fin 2)` is not $q$-smooth for `2 < q`. -/
theorem not_isQSmooth_euclidean_fin_two_of_two_lt {q : ℝ} (hq : 2 < q) :
    ¬ IsQSmooth (EuclideanSpace ℝ (Fin 2)) q := by
  intro h
  have hrank : 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  linarith [h.le_two_of_rank_ge_two hrank]

end NormedSpace
