module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCurve
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness and Higher Derivatives of Clamped Uniform B-Spline Curves

This module develops continuity, exact first- and higher-order derivatives, $C^{d-1}$ regularity,
endpoint derivative interpolation, and derivative convex-hull inclusion for vector-valued clamped
uniform B-spline curves in an arbitrary real normed vector space `E`.

## Main declarations

* `BSpline.continuousOn_clampedBasis_clampedUniform`, `BSpline.continuousOn_clampedUniformCurve`
* `BSpline.hasDerivWithinAt_clampedBasis_clampedUniform`,
  `BSpline.hasDerivWithinAt_clampedUniformCurve`, `BSpline.derivWithin_clampedUniformCurve`
* `BSpline.iteratedDerivWithin_clampedUniformCurve`, `BSpline.contDiffOn_clampedUniformCurve`
* `BSpline.iteratedDerivWithin_clampedUniformCurve_left`,
  `BSpline.iteratedDerivWithin_clampedUniformCurve_right`
* `BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex`,
  `BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex_local`
* `BSpline.exists_quartic_planar_clampedUniformCurve_witness`

## References

* Victor Freire, Xiangru Xu, *Optimal Control for Kinematic Bicycle Model with Continuous-time
  Safety Guarantees: A Sequential Second-order Cone Programming Approach*, arXiv:2204.08980
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace BSpline

/-! ### 4. Continuity and Higher Differentiability on Clamped Uniform Knots -/

private theorem clampedBasis_deg1_eq_closed_form {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b)
    (i : ℕ) (hi : i ≤ N) :
    let k := clampedUniformKnot N 1 a b
    (i = 0 → ∀ x ∈ Set.Icc a b,
        clampedBasis k 1 N i x = max 0 ((k 2 - x) / (k 2 - a))) ∧
    (0 < i → i < N → ∀ x ∈ Set.Icc a b,
        clampedBasis k 1 N i x =
          max 0 (min ((x - k i) / (k (i + 1) - k i))
            ((k (i + 2) - x) / (k (i + 2) - k (i + 1))))) ∧
    (i = N → ∀ x ∈ Set.Icc a b,
        clampedBasis k 1 N i x = max 0 ((x - k N) / (b - k N))) := by
  intro k
  have hk_mono : Monotone k := monotone_clampedUniformKnot N 1 hab.le
  have hk0 : k 0 = a := clampedUniformKnot_of_le N 1 a b (by omega)
  have hk1 : k 1 = a := clampedUniformKnot_of_le N 1 a b le_rfl
  have hkN1 : k (N + 1) = b := clampedUniformKnot_of_ge hN a b le_rfl
  have hkN2 : k (N + 2) = b := clampedUniformKnot_of_ge hN a b (by omega)
  have hk_lt : ∀ j, 1 ≤ j → j ≤ N → k j < k (j + 1) :=
    fun j hj1 hj2 ↦ clampedUniformKnot_lt_succ hab hj1 hj2
  refine ⟨?_, ?_, ?_⟩
  · intro hi0 x hx
    rw [hi0]
    have hk12 : a < k 2 := by simpa [hk1] using hk_lt 1 le_rfl hN
    have hden : 0 < k 2 - a := sub_pos.mpr hk12
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxb
    · rw [hx_eq, ← hkN1, clampedBasis_right (by rw [hk1, hkN1]; exact hab),
        ite_eq_right (by omega : (0 : ℕ) ≠ N), hkN1]
      have hk2le : k 2 ≤ b := by rw [← hkN1]; exact hk_mono (by omega)
      symm; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk2le) hden.le)
    · rw [clampedBasis_eq_basis_of_lt k 1 N 0 (by rw [hkN1]; exact hxb), basis_succ_apply,
        ite_eq_left (by rw [hk0, hk1]), zero_add,
        ite_eq_right (by rw [hk1]; exact ne_of_gt hk12), hk1, basis_zero_apply, hk1]
      by_cases hx2 : x < k 2
      · rw [ite_eq_left ⟨hx.1, hx2⟩, mul_one]
        symm; exact max_eq_right (div_nonneg (sub_nonneg.mpr hx2.le) hden.le)
      · rw [ite_eq_right (fun h ↦ hx2 h.2), mul_zero]
        symm; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hx2))
          hden.le)
  · intro hi0 hiN x hx
    have hlt1 : k i < k (i + 1) := hk_lt i hi0 hi
    have hlt2 : k (i + 1) < k (i + 2) := hk_lt (i + 1) (by omega) (by omega)
    have hd1 : 0 < k (i + 1) - k i := sub_pos.mpr hlt1
    have hd2 : 0 < k (i + 2) - k (i + 1) := sub_pos.mpr hlt2
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxb
    · rw [hx_eq, ← hkN1, clampedBasis_right (by rw [hk1, hkN1]; exact hab),
        ite_eq_right (by omega : i ≠ N), hkN1]
      have hle : k (i + 2) ≤ b := by rw [← hkN1]; exact hk_mono (by omega)
      have h2le : (k (i + 2) - b) / (k (i + 2) - k (i + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hd2.le
      symm; exact max_eq_left (min_le_of_right_le h2le)
    · rw [clampedBasis_eq_basis_of_lt k 1 N i (by rw [hkN1]; exact hxb), basis_succ_apply,
        ite_eq_right (ne_of_gt hlt1), ite_eq_right (ne_of_gt hlt2), basis_zero_apply,
        basis_zero_apply]
      by_cases h1 : x < k i
      · rw [ite_eq_right (fun h ↦ not_le_of_gt h1 h.1),
          ite_eq_right (fun h ↦ not_le_of_gt (h1.trans hlt1) h.1), mul_zero, mul_zero, add_zero]
        have hneg : (x - k i) / (k (i + 1) - k i) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1.le) hd1.le
        symm; exact max_eq_left (min_le_of_left_le hneg)
      · push Not at h1
        by_cases h2 : x < k (i + 1)
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right (fun h ↦ not_le_of_gt h2 h.1),
            mul_one, mul_zero, add_zero]
          have hge0 : 0 ≤ (x - k i) / (k (i + 1) - k i) :=
            div_nonneg (sub_nonneg.mpr h1) hd1.le
          have hle1 : (x - k i) / (k (i + 1) - k i) ≤ 1 :=
            (div_le_one hd1).mpr (sub_le_sub_right h2.le _)
          have hge1 : 1 ≤ (k (i + 2) - x) / (k (i + 2) - k (i + 1)) :=
            (one_le_div hd2).mpr (sub_le_sub_left h2.le _)
          rw [min_eq_left (hle1.trans hge1), max_eq_right hge0]
        · push Not at h2
          by_cases h3 : x < k (i + 2)
          · rw [ite_eq_right (fun h ↦ not_lt_of_ge h2 h.2), ite_eq_left ⟨h2, h3⟩,
              mul_zero, zero_add, mul_one]
            have hge0 : 0 ≤ (k (i + 2) - x) / (k (i + 2) - k (i + 1)) :=
              div_nonneg (sub_nonneg.mpr h3.le) hd2.le
            have hle1 : (k (i + 2) - x) / (k (i + 2) - k (i + 1)) ≤ 1 :=
              (div_le_one hd2).mpr (sub_le_sub_left h2 _)
            have hge1 : 1 ≤ (x - k i) / (k (i + 1) - k i) :=
              (one_le_div hd1).mpr (sub_le_sub_right h2 _)
            rw [min_eq_right (hle1.trans hge1), max_eq_right hge0]
          · push Not at h3
            rw [ite_eq_right (fun h ↦ not_lt_of_ge h2 h.2),
              ite_eq_right (fun h ↦ not_lt_of_ge h3 h.2), mul_zero, mul_zero, add_zero]
            have hneg : (k (i + 2) - x) / (k (i + 2) - k (i + 1)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h3) hd2.le
            symm; exact max_eq_left (min_le_of_right_le hneg)
  · intro hiN x hx
    rw [hiN]
    have hltN : k N < b := by simpa [hkN1] using hk_lt N hN le_rfl
    have hden : 0 < b - k N := sub_pos.mpr hltN
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxb
    · rw [hx_eq, ← hkN1, clampedBasis_right (by rw [hk1, hkN1]; exact hab),
        ite_eq_left rfl, hkN1, div_self (ne_of_gt hden)]
      symm; exact max_eq_right zero_le_one
    · rw [clampedBasis_eq_basis_of_lt k 1 N N (by rw [hkN1]; exact hxb), basis_succ_apply,
        hkN1, hkN2, ite_eq_right (ne_of_gt hltN), ite_eq_left rfl, add_zero, basis_zero_apply, hkN1]
      by_cases h1 : k N ≤ x
      · rw [ite_eq_left ⟨h1, hxb⟩, mul_one]
        symm; exact max_eq_right (div_nonneg (sub_nonneg.mpr h1) hden.le)
      · rw [ite_eq_right (fun h ↦ h1 h.1), mul_zero]
        symm; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp h1).le)
          hden.le)

/-- Cox–de Boor recurrence for `BSpline.clampedBasis` on the full closed interval `[a, b]`
for clamped uniform knots of degree `d + 1` (`1 ≤ d`, `d + 1 ≤ N`). -/
private theorem clampedBasis_clampedUniform_succ {d N : ℕ} (hd : 1 ≤ d) (hdN : d + 1 ≤ N)
    {a b : ℝ} (hab : a < b) (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    let k := clampedUniformKnot N (d + 1) a b
    let k' := clampedUniformKnot (N - 1) d a b
    clampedBasis k (d + 1) N i x =
      (if i = 0 then 0 else
        if k (i + d + 1) = k i then 0 else
          ((x - k i) / (k (i + d + 1) - k i)) * clampedBasis k' d (N - 1) (i - 1) x) +
      (if i = N then 0 else
        if k (i + d + 2) = k (i + 1) then 0 else
          ((k (i + d + 2) - x) / (k (i + d + 2) - k (i + 1))) * clampedBasis k' d (N - 1) i x) := by
  intro k k'
  have hkd1 : k (d + 1) = a := clampedUniformKnot_of_le N (d + 1) a b le_rfl
  have hkN1 : k (N + 1) = b := clampedUniformKnot_of_ge hdN a b le_rfl
  have hkd' : k' d = a := clampedUniformKnot_of_le (N - 1) d a b le_rfl
  have hkN' : k' (N - 1 + 1) = b := clampedUniformKnot_of_ge (by omega) a b le_rfl
  have hfun : k' = fun j ↦ k (j + 1) :=
    funext fun j ↦ (clampedUniformKnot_shift_one (by omega) hdN a b j).symm
  rcases eq_or_lt_of_le hx.2 with hx_eq | hxb
  · rw [hx_eq, ← hkN1, clampedBasis_right (by rw [hkd1, hkN1]; exact hab), hkN1]
    have hcr : ∀ m, clampedBasis k' d (N - 1) m b = if m = N - 1 then 1 else 0 := fun m ↦ by
      rw [← hkN', clampedBasis_right (by rw [hkd', hkN']; exact hab)]
    rcases eq_or_ne i N with hi_eq | hiN
    · rw [hi_eq]
      have hi0 : N ≠ 0 := by omega
      have hlt : k N < b := by
        have h := clampedUniformKnot_lt_succ (N := N) (d := d + 1) hab hdN le_rfl
        change k N < k (N + 1) at h
        rwa [hkN1] at h
      have hkeq : k (N + d + 1) = b := clampedUniformKnot_of_ge hdN a b (by omega)
      rw [ite_eq_left rfl, ite_eq_right hi0, ite_eq_left rfl, add_zero, hkeq,
        ite_eq_right (ne_of_gt hlt), hcr (N - 1), ite_eq_left rfl, mul_one,
        div_self (sub_ne_zero.mpr (ne_of_gt hlt))]
    · rw [ite_eq_right hiN, ite_eq_right hiN]
      have hterm1 :
          (if i = 0 then 0 else
            if k (i + d + 1) = k i then 0 else
              ((b - k i) / (k (i + d + 1) - k i)) * clampedBasis k' d (N - 1) (i - 1) b) = 0 := by
        split_ifs with h0 heq
        · rfl
        · rfl
        · rw [hcr (i - 1), ite_eq_right (by omega : i - 1 ≠ N - 1), mul_zero]
      have hterm2 :
          (if k (i + d + 2) = k (i + 1) then 0 else
            ((k (i + d + 2) - b) / (k (i + d + 2) - k (i + 1))) *
              clampedBasis k' d (N - 1) i b) = 0 := by
        split_ifs with heq
        · rfl
        · rcases eq_or_ne i (N - 1) with hiN1_eq | hiN1
          · rw [hiN1_eq]
            have hk2 : k (N - 1 + d + 2) = b := clampedUniformKnot_of_ge hdN a b (by omega)
            rw [hk2, sub_self, zero_div, zero_mul]
          · rw [hcr i, ite_eq_right hiN1, mul_zero]
      rw [hterm1, hterm2, add_zero]
  · rw [clampedBasis_eq_basis_of_lt k (d + 1) N i (by rw [hkN1]; exact hxb), basis_succ_apply]
    congr 1
    · rcases eq_or_ne i 0 with hi0 | hi0
      · rw [hi0, ite_eq_left rfl]
        have h0 : k (0 + d + 1) = k 0 := by
          dsimp only [k]
          rw [clampedUniformKnot_of_le N (d + 1) a b (by omega),
            clampedUniformKnot_of_le N (d + 1) a b (by omega)]
        rw [ite_eq_left h0]
      · rw [ite_eq_right hi0, clampedBasis_eq_basis_of_lt k' d (N - 1) (i - 1)
          (by rw [hkN']; exact hxb), hfun, basis_shift, show i - 1 + 1 = i by omega]
    · rcases eq_or_ne i N with hiN | hiN
      · rw [hiN, ite_eq_left rfl]
        have hN : k (N + d + 2) = k (N + 1) := by
          dsimp only [k]
          rw [clampedUniformKnot_of_ge hdN a b (by omega),
            clampedUniformKnot_of_ge hdN a b le_rfl]
        rw [ite_eq_left hN]
      · rw [ite_eq_right hiN, clampedBasis_eq_basis_of_lt k' d (N - 1) i
          (by rw [hkN']; exact hxb), hfun, basis_shift]

/-- **Continuity of clamped uniform B-spline basis functions**: for `1 ≤ d ≤ N` and `a < b`,
each `BSpline.clampedBasis (clampedUniformKnot N d a b) d N i` (`i ≤ N`) is continuous on
`Set.Icc a b`. -/
theorem continuousOn_clampedBasis_clampedUniform {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) {i : ℕ} (hi : i ≤ N) :
    ContinuousOn (clampedBasis (clampedUniformKnot N d a b) d N i) (Set.Icc a b) := by
  induction d generalizing N i with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain ⟨h0, hmid, hlast⟩ := clampedBasis_deg1_eq_closed_form hdN hab i hi
      rcases eq_or_ne i 0 with hi0 | hi0
      · exact (by fun_prop : Continuous fun x ↦ max 0 ((clampedUniformKnot N 1 a b 2 - x) /
            (clampedUniformKnot N 1 a b 2 - a))).continuousOn.congr (h0 hi0)
      · rcases eq_or_ne i N with hiN | hiN
        · exact (by fun_prop : Continuous fun x ↦ max 0 ((x - clampedUniformKnot N 1 a b N) /
              (b - clampedUniformKnot N 1 a b N))).continuousOn.congr (hlast hiN)
        · exact (by fun_prop : Continuous fun x ↦
              max 0 (min ((x - clampedUniformKnot N 1 a b i) /
                (clampedUniformKnot N 1 a b (i + 1) - clampedUniformKnot N 1 a b i))
                ((clampedUniformKnot N 1 a b (i + 2) - x) /
                  (clampedUniformKnot N 1 a b (i + 2) -
                    clampedUniformKnot N 1 a b (i + 1))))).continuousOn.congr
            (hmid (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hi hiN))
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hcont : ContinuousOn (fun x ↦
          (if i = 0 then 0 else
            if clampedUniformKnot N (d + 1) a b (i + d + 1) =
                clampedUniformKnot N (d + 1) a b i then 0 else
              ((x - clampedUniformKnot N (d + 1) a b i) /
                (clampedUniformKnot N (d + 1) a b (i + d + 1) -
                  clampedUniformKnot N (d + 1) a b i)) *
                clampedBasis (clampedUniformKnot (N - 1) d a b) d (N - 1) (i - 1) x) +
          (if i = N then 0 else
            if clampedUniformKnot N (d + 1) a b (i + d + 2) =
                clampedUniformKnot N (d + 1) a b (i + 1) then 0 else
              ((clampedUniformKnot N (d + 1) a b (i + d + 2) - x) /
                (clampedUniformKnot N (d + 1) a b (i + d + 2) -
                  clampedUniformKnot N (d + 1) a b (i + 1))) *
                clampedBasis (clampedUniformKnot (N - 1) d a b) d (N - 1) i x)) (Set.Icc a b) := by
        refine ContinuousOn.add ?_ ?_
        · split_ifs with h0 heq
          · exact continuousOn_const
          · exact continuousOn_const
          · exact ((continuousOn_id.sub continuousOn_const).div_const _).mul
              (ih hd1 (by omega) (by omega))
        · split_ifs with hN heq
          · exact continuousOn_const
          · exact continuousOn_const
          · exact ((continuousOn_const.sub continuousOn_id).div_const _).mul
              (ih hd1 (by omega) (by omega))
      exact hcont.congr fun x hx ↦ clampedBasis_clampedUniform_succ hd1 hdN hab i hx

/-- Continuity of `BSpline.clampedUniformCurve` on `Set.Icc a b` for `1 ≤ d ≤ N` and `a < b` in any
real normed space `E`. -/
theorem continuousOn_clampedUniformCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) :
    ContinuousOn (clampedUniformCurve d N a b p) (Set.Icc a b) := by
  rw [clampedUniformCurve_def, clampedCurve_def]
  have hterm : ∀ i : Fin (N + 1), ContinuousOn
      (fun t ↦ clampedBasis (clampedUniformKnot N d a b) d N i.val t • p i) (Set.Icc a b) :=
    fun i ↦ (continuousOn_clampedBasis_clampedUniform hd hdN hab
      (Nat.lt_succ_iff.mp i.isLt)).smul continuousOn_const
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin (N + 1))) ?_ ?_
  · simp [continuousOn_const]
  · intro i s hi ih
    have hfun : (fun t ↦ ∑ j ∈ insert i s,
        clampedBasis (clampedUniformKnot N d a b) d N j.val t • p j) =
      fun t ↦ clampedBasis (clampedUniformKnot N d a b) d N i.val t • p i +
        ∑ j ∈ s, clampedBasis (clampedUniformKnot N d a b) d N j.val t • p j :=
      funext fun t ↦ Finset.sum_insert hi
    rw [hfun]
    exact (hterm i).add ih

/-- FTC gluing across a finite partition: if `f` and `g` are continuous on `[a, b]` and
`HasDerivAt f (g t) t` on every open subinterval `(node m, node (m + 1))` of a monotone grid
with `node 0 = a` and `node M = b`, then `HasDerivWithinAt f (g t) (Set.Icc a b) t` everywhere on
`[a, b]`. -/
private theorem hasDerivWithinAt_Icc_of_piecewise {M : ℕ} {node : ℕ → ℝ} {a b : ℝ}
    (hnode_mono : Monotone node) (hnode0 : node 0 = a) (hnodeM : node M = b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ m < M, ∀ t ∈ Set.Ioo (node m) (node (m + 1)), HasDerivAt f (g t) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt f (g t) (Set.Icc a b) t := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : ∀ m ≤ M, node m ∈ Set.Icc a b := fun m hm ↦
    ⟨hnode0 ▸ hnode_mono (Nat.zero_le m), hnodeM ▸ hnode_mono hm⟩
  have hspan_int : ∀ m < M, ∀ u v, u ∈ Set.Icc (node m) (node (m + 1)) →
      v ∈ Set.Icc (node m) (node (m + 1)) → u ≤ v →
      ∫ y in u..v, g y = f v - f u := by
    intro m hm u v hu hv huv
    have huv_sub : Set.Icc u v ⊆ Set.Icc a b := fun y hy ↦
      ⟨(hsub m (by omega)).1.trans (hu.1.trans hy.1),
        (hy.2.trans hv.2).trans (hsub (m + 1) (by omega)).2⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hf.mono huv_sub)
      (fun y hy ↦ hderiv m hm y ⟨hu.1.trans_lt hy.1, hy.2.trans_le hv.2⟩)
      ((hg.mono huv_sub).intervalIntegrable_of_Icc huv)
  have hnode_int : ∀ k ≤ M, ∫ y in a..node k, g y = f (node k) - f a := by
    intro k hk
    induction k with
    | zero => simp [hnode0]
    | succ k ih =>
      have hk1 : k ≤ M := by omega
      have hInt1 : IntervalIntegrable g MeasureTheory.volume a (node k) :=
        (hg.mono (Set.Icc_subset_Icc le_rfl (hsub k hk1).2)).intervalIntegrable_of_Icc
          (hsub k hk1).1
      have hInt2 : IntervalIntegrable g MeasureTheory.volume (node k) (node (k + 1)) :=
        (hg.mono (Set.Icc_subset_Icc (hsub k hk1).1 (hsub (k + 1) hk).2)).intervalIntegrable_of_Icc
          (hnode_mono (Nat.le_succ k))
      rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, ih hk1,
        hspan_int k (by omega) (node k) (node (k + 1)) ⟨le_rfl, hnode_mono (Nat.le_succ k)⟩
          ⟨hnode_mono (Nat.le_succ k), le_rfl⟩ (hnode_mono (Nat.le_succ k))]
      ring
  have hftc : ∀ v ∈ Set.Icc a b, f v = f a + ∫ y in a..v, g y := by
    intro v hv
    have hex : ∃ m ≤ M, node m ≤ v ∧ (m < M → v ≤ node (m + 1)) := by
      have hS : (Finset.filter (fun m ↦ node m ≤ v) (Finset.range (M + 1))).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), hnode0 ▸ hv.1⟩⟩
      let m := (Finset.filter (fun m ↦ node m ≤ v) (Finset.range (M + 1))).max' hS
      have hm_mem := Finset.max'_mem _ hS
      rw [Finset.mem_filter, Finset.mem_range] at hm_mem
      refine ⟨m, by omega, hm_mem.2, fun hlt ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hmem1 : m + 1 ∈ Finset.filter (fun j ↦ node j ≤ v) (Finset.range (M + 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot.le⟩
      have hle := Finset.le_max' _ (m + 1) hmem1
      omega
    obtain ⟨m, hmM, hlo, hhi⟩ := hex
    rcases eq_or_lt_of_le hmM with hm_eq | hlt
    · have hveq : v = node M := le_antisymm (hnodeM ▸ hv.2) (hm_eq ▸ hlo)
      rw [hveq, hnode_int M le_rfl]; ring
    · have hv_mem : v ∈ Set.Icc (node m) (node (m + 1)) := ⟨hlo, hhi hlt⟩
      have hInt1 : IntervalIntegrable g MeasureTheory.volume a (node m) :=
        (hg.mono (Set.Icc_subset_Icc le_rfl (hsub m hmM).2)).intervalIntegrable_of_Icc
          (hsub m hmM).1
      have hInt2 : IntervalIntegrable g MeasureTheory.volume (node m) v :=
        (hg.mono (Set.Icc_subset_Icc (hsub m hmM).1 hv.2)).intervalIntegrable_of_Icc hlo
      rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hnode_int m hmM,
        hspan_int m hlt (node m) v ⟨le_rfl, hnode_mono (Nat.le_succ m)⟩ hv_mem hlo]
      ring
  let gExt : ℝ → ℝ := fun x ↦ g (max a (min b x))
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun x ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hgExt_eq : ∀ y ∈ Set.Icc a b, gExt y = g y := fun y hy ↦ by
    dsimp [gExt]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hftc_ext : ∀ v ∈ Set.Icc a b, f v = f a + ∫ y in a..v, gExt y := by
    intro v hv
    rw [hftc v hv]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ (hgExt_eq y ?_).symm
    rw [Set.uIcc_of_le hv.1] at hy
    exact ⟨hy.1, hy.2.trans hv.2⟩
  have hint_deriv : HasDerivAt (fun v ↦ f a + ∫ y in a..v, gExt y) (gExt t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable a t)
      (hgExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hgExt_cont.continuousAt
    exact h1.const_add (f a)
  rw [hgExt_eq t ht] at hint_deriv
  exact hint_deriv.hasDerivWithinAt.congr hftc_ext (hftc_ext t ht)

/-- **Scalar basis derivative on clamped uniform knots**: for `2 ≤ d ≤ N`, `a < b`, and `i ≤ N`,
`BSpline.clampedBasis (clampedUniformKnot N d a b) d N i` is differentiable within `Set.Icc a b`
with exact Cox–de Boor derivative expressed in terms of `d - 1` clamped uniform basis functions. -/
theorem hasDerivWithinAt_clampedBasis_clampedUniform {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) {i : ℕ} (hi : i ≤ N) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    let k := clampedUniformKnot N d a b
    let k' := clampedUniformKnot (N - 1) (d - 1) a b
    HasDerivWithinAt (clampedBasis k d N i)
      ((if i = 0 then 0 else
          ((d : ℝ) / (k (i + d) - k i)) * clampedBasis k' (d - 1) (N - 1) (i - 1) t) -
        (if i = N then 0 else
          ((d : ℝ) / (k (i + d + 1) - k (i + 1))) * clampedBasis k' (d - 1) (N - 1) i t))
      (Set.Icc a b) t := by
  intro k k'
  let g : ℝ → ℝ := fun x ↦
    (if i = 0 then 0 else
        ((d : ℝ) / (k (i + d) - k i)) * clampedBasis k' (d - 1) (N - 1) (i - 1) x) -
      (if i = N then 0 else
        ((d : ℝ) / (k (i + d + 1) - k (i + 1))) * clampedBasis k' (d - 1) (N - 1) i x)
  have hf_cont : ContinuousOn (clampedBasis k d N i) (Set.Icc a b) :=
    continuousOn_clampedBasis_clampedUniform (by omega) hdN hab hi
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine ContinuousOn.sub ?_ ?_
    · split_ifs with h0
      · exact continuousOn_const
      · exact continuousOn_const.mul
          (continuousOn_clampedBasis_clampedUniform (by omega) (by omega) hab (by omega))
    · split_ifs with hN
      · exact continuousOn_const
      · exact continuousOn_const.mul
          (continuousOn_clampedBasis_clampedUniform (by omega) (by omega) hab (by omega))
  let M : ℕ := N - d + 1
  let node : ℕ → ℝ := fun m ↦ k (d + m)
  have hnode_mono : Monotone node := fun u v huv ↦
    monotone_clampedUniformKnot N d hab.le (Nat.add_le_add_left huv d)
  have hnode0 : node 0 = a := clampedUniformKnot_of_le N d a b le_rfl
  have hnodeM : node M = b := by
    dsimp [node, M]; rw [show d + (N - d + 1) = N + 1 by omega]
    exact clampedUniformKnot_of_ge hdN a b le_rfl
  have hfun : k' = fun j ↦ k (j + 1) :=
    funext fun j ↦ (clampedUniformKnot_shift_one (by omega) hdN a b j).symm
  have hkn1 : k (N + 1) = b := clampedUniformKnot_of_ge hdN a b le_rfl
  have hk'n : k' (N - 1 + 1) = b := clampedUniformKnot_of_ge (by omega) a b le_rfl
  refine hasDerivWithinAt_Icc_of_piecewise hnode_mono hnode0 hnodeM hf_cont hg_cont ?_ ht
  intro m hm x hx
  have hx_lt_b : x < b := hx.2.trans_le (hnodeM ▸ hnode_mono (by omega : m + 1 ≤ M))
  let tz : ℤ → ℝ := fun z ↦ if z < 0 then a else k z.toNat
  have htz_mono : Monotone tz := by
    intro u v huv
    dsimp [tz]
    split_ifs with hu hv hv
    · exact le_rfl
    · exact (clampedUniformKnot_mem_Icc N d hab.le v.toNat).1
    · omega
    · exact monotone_clampedUniformKnot N d hab.le (Int.toNat_le_toNat huv)
  have htz_eq : ∀ n : ℕ, tz (n : ℤ) = k n := fun n ↦ by simp [tz]
  have hz_bridge : ∀ (p n : ℕ) (y : ℝ), zBasis tz p (1 + (n : ℤ)) y = basis k p n y :=
    fun p n y ↦ by
      rw [zBasis_eq_basis_shift tz 1 p n y]
      congr 1; ext j
      rw [show (1 : ℤ) + (j : ℤ) - 1 = (j : ℤ) by omega, htz_eq j]
  have hx_z : x ∈ Set.Ioo (tz (((d + m + 1 : ℕ) : ℤ) - 1)) (tz ((d + m + 1 : ℕ) : ℤ)) := by
    rw [show (((d + m + 1 : ℕ) : ℤ) - 1) = ((d + m : ℕ) : ℤ) by omega, htz_eq, htz_eq]
    simpa [node, Nat.add_assoc] using hx
  have hzd := hasDerivAt_zBasis_succ htz_mono (d - 1) (1 + (i : ℤ)) hx_z
  rw [show d - 1 + 1 = d by omega] at hzd
  have hzd_basis : HasDerivAt (basis k d i) (zBasisDeriv tz (d - 1) (1 + (i : ℤ)) x) x :=
    hzd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (hz_bridge d i y).symm)
  have hcb_eq : clampedBasis k d N i =ᶠ[nhds x] basis k d i := by
    filter_upwards [Iio_mem_nhds hx_lt_b] with y hy
    exact clampedBasis_eq_basis_of_lt k d N i (by rw [hkn1]; exact hy)
  have hderiv_cb : HasDerivAt (clampedBasis k d N i) (zBasisDeriv tz (d - 1) (1 + (i : ℤ)) x) x :=
    hzd_basis.congr_of_eventuallyEq hcb_eq
  convert hderiv_cb using 1
  rw [zBasisDeriv_apply]
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
  have hidx3 : (1 : ℤ) + (i : ℤ) + ((d - 1 : ℕ) : ℤ) + 1 = ((i + d + 1 : ℕ) : ℤ) := by omega
  have hidx1 : (1 : ℤ) + (i : ℤ) + ((d - 1 : ℕ) : ℤ) = ((i + d : ℕ) : ℤ) := by omega
  have hidx2 : (1 : ℤ) + (i : ℤ) - 1 = (i : ℤ) := by omega
  have hidx4 : (1 : ℤ) + (i : ℤ) = ((i + 1 : ℕ) : ℤ) := by omega
  have hidx5 : (1 : ℤ) + (i : ℤ) + 1 = 1 + ((i + 1 : ℕ) : ℤ) := by omega
  rw [hd_cast, hidx3, hidx1, hidx2, hidx5, hz_bridge, hz_bridge, hidx4, htz_eq, htz_eq, htz_eq,
    htz_eq]
  dsimp [g]
  congr 1
  · rcases eq_or_ne i 0 with hi0 | hi0
    · rw [hi0, ite_eq_left rfl]
      have h0 : k (0 + d) = k 0 := by
        dsimp only [k]
        rw [clampedUniformKnot_of_le N d a b (by omega),
          clampedUniformKnot_of_le N d a b (Nat.zero_le _)]
      rw [h0, sub_self, div_zero, zero_mul]
    · rw [ite_eq_right hi0, clampedBasis_eq_basis_of_lt k' (d - 1) (N - 1) (i - 1)
        (by rw [hk'n]; exact hx_lt_b), hfun, basis_shift, show i - 1 + 1 = i by omega]
  · rcases eq_or_ne i N with hiN | hiN
    · rw [hiN, ite_eq_left rfl]
      have hN : k (N + d + 1) = k (N + 1) := by
        dsimp only [k]
        rw [clampedUniformKnot_of_ge hdN a b (by omega), clampedUniformKnot_of_ge hdN a b le_rfl]
      rw [hN, sub_self, div_zero, zero_mul]
    · rw [ite_eq_right hiN, clampedBasis_eq_basis_of_lt k' (d - 1) (N - 1) i
        (by rw [hk'n]; exact hx_lt_b), hfun, basis_shift]

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First derivative of a clamped uniform B-spline curve**: for `2 ≤ d ≤ N`, `a < b`, and any
`t ∈ Set.Icc a b`, `clampedUniformCurve d N a b p` has derivative within `Set.Icc a b` equal to
`clampedUniformCurve (d - 1) (N - 1) a b` evaluated on the active first-order VCPs. -/
theorem hasDerivWithinAt_clampedUniformCurve {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (clampedUniformCurve d N a b p)
      (clampedUniformCurve (d - 1) (N - 1) a b
        (fun j : Fin (N - 1 + 1) ↦ activeVcp1 (clampedUniformKnot N d a b) d N p ⟨j.val, by omega⟩)
        t)
      (Set.Icc a b) t := by
  let k := clampedUniformKnot N d a b
  let k' := clampedUniformKnot (N - 1) (d - 1) a b
  have hsum : HasDerivWithinAt (fun x ↦ ∑ i : Fin (N + 1), clampedBasis k d N i.val x • p i)
      (∑ i : Fin (N + 1),
        ((if i.val = 0 then 0 else
            ((d : ℝ) / (k (i.val + d) - k i.val)) * clampedBasis k' (d - 1) (N - 1) (i.val - 1) t) -
          (if i.val = N then 0 else
            ((d : ℝ) / (k (i.val + d + 1) - k (i.val + 1))) *
              clampedBasis k' (d - 1) (N - 1) i.val t)) • p i)
      (Set.Icc a b) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_clampedBasis_clampedUniform hd hdN hab
        (Nat.lt_succ_iff.mp i.isLt) ht).smul_const (p i)
  have hcurve_eq : clampedUniformCurve d N a b p =
      fun x ↦ ∑ i : Fin (N + 1), clampedBasis k d N i.val x • p i :=
    funext fun x ↦ clampedUniformCurve_apply d N a b p x
  rw [hcurve_eq]
  convert hsum using 1
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib]
  let c : ℕ → ℝ := fun j ↦ ((d : ℝ) / (k (j + 1 + d) - k (j + 1))) *
    clampedBasis k' (d - 1) (N - 1) j t
  have h1 :
      ∑ i : Fin (N + 1),
        (if i.val = 0 then 0 else
          ((d : ℝ) / (k (i.val + d) - k i.val)) *
            clampedBasis k' (d - 1) (N - 1) (i.val - 1) t) • p i =
      ∑ j : Fin (N - 1 + 1), c j.val • p ⟨j.val + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_smul, zero_add]
    let hcast : Fin (N - 1 + 1) ≃ Fin N := finCongr (by omega)
    rw [← Equiv.sum_comp hcast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : (hcast j).val = j.val := rfl
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, c, hv]
    congr 2
  have h2 :
      ∑ i : Fin (N + 1),
        (if i.val = N then 0 else
          ((d : ℝ) / (k (i.val + d + 1) - k (i.val + 1))) *
            clampedBasis k' (d - 1) (N - 1) i.val t) • p i =
      ∑ j : Fin (N - 1 + 1), c j.val • p ⟨j.val, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, zero_smul, add_zero]
    let hcast : Fin (N - 1 + 1) ≃ Fin N := finCongr (by omega)
    rw [← Equiv.sum_comp hcast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : (hcast j).val = j.val := rfl
    have hne : j.val ≠ N := by have := j.isLt; omega
    simp only [Fin.val_castSucc, c, hv]
    rw [ite_eq_right hne, show j.val + d + 1 = j.val + 1 + d by omega]
    congr 2
  rw [h1, h2, ← Finset.sum_sub_distrib, clampedUniformCurve_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [activeVcp1_apply, smul_smul, mul_comm, ← smul_sub]

/-- `derivWithin` formula for `BSpline.clampedUniformCurve` on `Set.Icc a b`. -/
theorem derivWithin_clampedUniformCurve {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (clampedUniformCurve d N a b p) (Set.Icc a b) t =
      clampedUniformCurve (d - 1) (N - 1) a b
        (fun j : Fin (N - 1 + 1) ↦ activeVcp1 (clampedUniformKnot N d a b) d N p ⟨j.val, by omega⟩)
        t :=
  (hasDerivWithinAt_clampedUniformCurve hd hdN hab p ht).derivWithin
    (uniqueDiffOn_Icc hab t ht)

/-- **Exact $r$-th derivative formula for clamped uniform B-spline curves**: for all `r < d`,
`d ≤ N`, `a < b`, and `t ∈ Set.Icc a b`, the $r$-th iterated derivative within `Set.Icc a b`
equals `BSpline.clampedVcpCurve (clampedUniformKnot N d a b) d N p r t`. -/
theorem iteratedDerivWithin_clampedUniformCurve {d N r : ℕ} (hrd : r < d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin r (clampedUniformCurve d N a b p) (Set.Icc a b) t =
      clampedVcpCurve (clampedUniformKnot N d a b) d N p r t := by
  induction r generalizing d N p t with
  | zero =>
    rw [iteratedDerivWithin_zero, clampedVcpCurve_def, clampedUniformCurve_def]
    simp [clampedCurve_apply]
  | succ r ih =>
    rw [iteratedDerivWithin_succ']
    have hcongr : Set.EqOn
        (derivWithin (clampedUniformCurve d N a b p) (Set.Icc a b))
        (clampedUniformCurve (d - 1) (N - 1) a b
          (fun j : Fin (N - 1 + 1) ↦
            activeVcp1 (clampedUniformKnot N d a b) d N p ⟨j.val, by omega⟩))
        (Set.Icc a b) :=
      fun x hx ↦ derivWithin_clampedUniformCurve (by omega) hdN hab p hx
    rw [iteratedDerivWithin_congr hcongr ht, ih (by omega) (by omega) _ ht]
    rw [clampedVcpCurve_def, clampedVcpCurve_def, clampedCurve_apply, clampedCurve_apply]
    let e : Fin (N - 1 - r + 1) ≃ Fin (N - (r + 1) + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.val < N - (r + 1) + 1 := j.isLt
    have he_val : (e.symm j).val = j.val := by simp [e]
    have hk_eq : (fun m ↦ clampedUniformKnot (N - 1) (d - 1) a b (m + r)) =
        (fun m ↦ clampedUniformKnot N d a b (m + (r + 1))) := by
      ext m
      exact (clampedUniformKnot_shift_one (by omega) hdN a b (m + r)).symm
    have hshift := vcp_activeVcp1_shift (clampedUniformKnot N d a b) (d := d) (N := N)
      (by omega) (by omega) p r ⟨j.val + r, by omega⟩
    have hk1 : (fun m ↦ clampedUniformKnot N d a b (m + 1)) =
        clampedUniformKnot (N - 1) (d - 1) a b :=
      funext fun m ↦ clampedUniformKnot_shift_one (by omega) hdN a b m
    rw [hk1] at hshift
    have hd_sub : d - 1 - r = d - (r + 1) := by omega
    have hN_sub : N - 1 - r = N - (r + 1) := by omega
    have hv1 :
        vcp (clampedUniformKnot (N - 1) (d - 1) a b) (d - 1) (N - 1)
          (fun m ↦ activeVcp1 (clampedUniformKnot N d a b) d N p ⟨m.val, by omega⟩) r
          ⟨(e.symm j).val + r, by omega⟩ =
        vcp (clampedUniformKnot (N - 1) (d - 1) a b) (d - 1) (N - 1)
          (fun m ↦ activeVcp1 (clampedUniformKnot N d a b) d N p ⟨m.val, by omega⟩) r
          ⟨j.val + r, by omega⟩ :=
      congrArg _ (Fin.ext (by dsimp; omega))
    have hv2 :
        vcp (clampedUniformKnot N d a b) d N p (r + 1) ⟨j.val + r + 1, by omega⟩ =
        vcp (clampedUniformKnot N d a b) d N p (r + 1) ⟨j.val + (r + 1), by omega⟩ :=
      congrArg _ (Fin.ext (by dsimp; omega))
    rw [hv1, hshift, hv2, hk_eq, hd_sub, he_val, hN_sub]

/-- **`C^{d-1}` smoothness of clamped uniform B-spline curves**: for `1 ≤ d ≤ N` and `a < b`,
`BSpline.clampedUniformCurve d N a b p` is `(d - 1)`-times continuously differentiable on
`Set.Icc a b`. -/
theorem contDiffOn_clampedUniformCurve {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) :
    ContDiffOn ℝ (d - 1 : ℕ) (clampedUniformCurve d N a b p) (Set.Icc a b) := by
  have hgen : ∀ k d N : ℕ, k + 1 ≤ d → d ≤ N → ∀ p : Fin (N + 1) → E,
      ContDiffOn ℝ (k : ℕ) (clampedUniformCurve d N a b p) (Set.Icc a b) := by
    intro k
    induction k with
    | zero =>
      intro d N hkd hdN p
      simpa using (contDiffOn_zero (𝕜 := ℝ)).mpr (continuousOn_clampedUniformCurve hkd hdN hab p)
    | succ k ih =>
      intro d N hkd hdN p
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun x hx ↦
        (hasDerivWithinAt_clampedUniformCurve (by omega) hdN hab p hx).differentiableWithinAt,
        by simp, ?_⟩
      have hcongr : Set.EqOn
          (derivWithin (clampedUniformCurve d N a b p) (Set.Icc a b))
          (clampedUniformCurve (d - 1) (N - 1) a b
            (fun j : Fin (N - 1 + 1) ↦
              activeVcp1 (clampedUniformKnot N d a b) d N p ⟨j.val, by omega⟩))
          (Set.Icc a b) :=
        fun x hx ↦ derivWithin_clampedUniformCurve (by omega) hdN hab p hx
      exact (ih (d - 1) (N - 1) (by omega) (by omega) _).congr hcongr
  exact hgen (d - 1) d N (by omega) hdN p

/-- Left-endpoint $r$-th derivative interpolation for clamped uniform B-spline curves:
`iteratedDerivWithin r s (Set.Icc a b) a = vcp k d N p r ⟨r, _⟩` for `r < d ≤ N`. -/
theorem iteratedDerivWithin_clampedUniformCurve_left {d N r : ℕ} (hrd : r < d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) :
    iteratedDerivWithin r (clampedUniformCurve d N a b p) (Set.Icc a b) a =
      vcp (clampedUniformKnot N d a b) d N p r ⟨r, by omega⟩ := by
  rw [iteratedDerivWithin_clampedUniformCurve hrd hdN hab p ⟨le_rfl, hab.le⟩]
  have hgt : a < clampedUniformKnot N d a b (d + 1) := by
    have h := clampedUniformKnot_lt_succ (N := N) (d := d) hab le_rfl hdN
    rwa [clampedUniformKnot_of_le N d a b le_rfl] at h
  exact clampedVcpCurve_left (monotone_clampedUniformKnot N d hab.le) hrd.le hdN
    (fun j hj ↦ clampedUniformKnot_of_le N d a b hj) hgt p

/-- Right-endpoint $r$-th derivative interpolation for clamped uniform B-spline curves:
`iteratedDerivWithin r s (Set.Icc a b) b = vcp k d N p r ⟨N, _⟩` for `r < d ≤ N`. -/
theorem iteratedDerivWithin_clampedUniformCurve_right {d N r : ℕ} (hrd : r < d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) :
    iteratedDerivWithin r (clampedUniformCurve d N a b p) (Set.Icc a b) b =
      vcp (clampedUniformKnot N d a b) d N p r ⟨N, by omega⟩ := by
  rw [iteratedDerivWithin_clampedUniformCurve hrd hdN hab p ⟨hab.le, le_rfl⟩]
  have hkd : clampedUniformKnot N d a b d = a := clampedUniformKnot_of_le N d a b le_rfl
  have hkN : clampedUniformKnot N d a b (N + 1) = b := clampedUniformKnot_of_ge hdN a b le_rfl
  simpa [hkN] using clampedVcpCurve_right (k := clampedUniformKnot N d a b) hrd.le hdN
    (by rw [hkd, hkN]; exact hab) p

/-- Global convex-hull inclusion for the $r$-th derivative of a clamped uniform B-spline curve
across the full closed interval `Set.Icc a b`. -/
theorem iteratedDerivWithin_clampedUniformCurve_mem_of_convex {d N r : ℕ} (hrd : r < d)
    (hdN : d ≤ N) {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E) {S : Set E} (hS : Convex ℝ S)
    (hp : ∀ j : Fin (N + r + 1), r ≤ j.val → j.val ≤ N →
      vcp (clampedUniformKnot N d a b) d N p r j ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin r (clampedUniformCurve d N a b p) (Set.Icc a b) t ∈ S := by
  rw [iteratedDerivWithin_clampedUniformCurve hrd hdN hab p ht]
  have hkd : clampedUniformKnot N d a b d = a := clampedUniformKnot_of_le N d a b le_rfl
  have hkN : clampedUniformKnot N d a b (N + 1) = b := clampedUniformKnot_of_ge hdN a b le_rfl
  exact clampedVcpCurve_mem_of_convex (monotone_clampedUniformKnot N d hab.le) hrd.le hdN
    (by rw [hkd, hkN]; exact hab) p hS hp (by rw [hkd, hkN]; exact ht)

/-- Local spanwise convex-hull inclusion for the $r$-th derivative of a clamped uniform B-spline
curve on `[τ_i, τ_{i+1})` (`d ≤ i ≤ N`). -/
theorem iteratedDerivWithin_clampedUniformCurve_mem_of_convex_local {d N r i : ℕ} (hrd : r < d)
    (hdi : d ≤ i) (hiN : i ≤ N) {a b : ℝ} (hab : a < b) (p : Fin (N + 1) → E)
    {S : Set E} (hS : Convex ℝ S)
    (hp : ∀ j : Fin (N + r + 1), i - d + r ≤ j.val → j.val ≤ i →
      vcp (clampedUniformKnot N d a b) d N p r j ∈ S)
    {t : ℝ} (ht : t ∈ Set.Ico (clampedUniformKnot N d a b i)
      (clampedUniformKnot N d a b (i + 1))) :
    iteratedDerivWithin r (clampedUniformCurve d N a b p) (Set.Icc a b) t ∈ S := by
  have hk_mono := monotone_clampedUniformKnot N d hab.le
  have ht_Icc : t ∈ Set.Icc a b := by
    have ha : a ≤ clampedUniformKnot N d a b i := by
      simpa [clampedUniformKnot_of_le N d a b le_rfl] using hk_mono hdi
    have hb : clampedUniformKnot N d a b (i + 1) ≤ b := by
      simpa [clampedUniformKnot_of_ge (hdi.trans hiN) a b le_rfl] using
        hk_mono (by omega : i + 1 ≤ N + 1)
    exact ⟨ha.trans ht.1, ht.2.le.trans hb⟩
  rw [iteratedDerivWithin_clampedUniformCurve hrd (hdi.trans hiN) hab p ht_Icc]
  exact clampedVcpCurve_mem_of_convex_local hk_mono hrd.le hdi hiN p hS hp ht

end NormedSpace

/-! ### 5. Non-Vacuity Witness -/

/-- **Quartic planar clamped uniform B-spline witness**: a degree-`4` clamped uniform B-spline curve
in `EuclideanSpace ℝ (Fin 2)` on `[0, 1]` with `N = 4` is `C^3` (hence `C^2`), interpolates its
endpoints and first-order VCPs, and has its trajectory contained in the convex strip
`{w | 0 ≤ w 0 ∧ w 0 ≤ 4}`. -/
theorem exists_quartic_planar_clampedUniformCurve_witness :
    ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ (3 : ℕ) (clampedUniformCurve 4 4 0 1 p) (Set.Icc 0 1) ∧
      clampedUniformCurve 4 4 0 1 p 0 = !₂[0, 0] ∧
      clampedUniformCurve 4 4 0 1 p 1 = !₂[4, 0] ∧
      derivWithin (clampedUniformCurve 4 4 0 1 p) (Set.Icc 0 1) 0 = !₂[4, 0] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ clampedUniformCurve 4 4 0 1 p t 0 ∧ clampedUniformCurve 4 4 0 1 p t 0 ≤ 4) := by
  let p : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ !₂[(i.val : ℝ), 0]
  refine ⟨p, contDiffOn_clampedUniformCurve (by decide) le_rfl zero_lt_one p,
    ?_, ?_, ?_, ?_⟩
  · rw [clampedUniformCurve_left le_rfl zero_lt_one p]; ext j; fin_cases j <;> simp [p]
  · rw [clampedUniformCurve_right le_rfl zero_lt_one p]; ext j; fin_cases j <;> simp [p]
  · have h1 := iteratedDerivWithin_clampedUniformCurve_left (d := 4) (N := 4) (r := 1)
      (by decide) le_rfl zero_lt_one p
    rw [iteratedDerivWithin_one] at h1
    rw [h1, vcp_succ_of_mem (clampedUniformKnot 4 4 0 1) 4 4 p 0 (by decide) (by decide)]
    have hk5 : clampedUniformKnot 4 4 0 1 5 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 le_rfl
    have hk1 : clampedUniformKnot 4 4 0 1 1 = 0 := clampedUniformKnot_of_le 4 4 0 1 (by decide)
    ext j; fin_cases j <;> simp [p]
  · intro t ht
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 ≤ w 0 ∧ w 0 ≤ 4}
    have hS : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · change 0 ≤ a * x 0 + b * y 0; nlinarith [hx.1, hy.1]
      · change a * x 0 + b * y 0 ≤ 4; nlinarith [hx.2, hy.2]
    have hmem := iteratedDerivWithin_clampedUniformCurve_mem_of_convex (d := 4) (N := 4) (r := 0)
      (by decide) le_rfl zero_lt_one p hS (fun j _ _ ↦ by
        refine ⟨?_, ?_⟩
        · simp only [Fin.isValue, vcp_zero, p, PiLp.toLp_apply, Matrix.cons_val_zero,
            Nat.cast_nonneg]
        · simp only [Fin.isValue, vcp_zero, p, PiLp.toLp_apply, Matrix.cons_val_zero]
          exact_mod_cast (by have := j.isLt; omega : j.val ≤ 4)) ht
    simpa [iteratedDerivWithin_zero, S] using hmem

end BSpline
