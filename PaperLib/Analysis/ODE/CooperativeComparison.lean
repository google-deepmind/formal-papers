module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.Compartmental

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Box Invariance, Kamke--Müller Cooperative Comparison, and Nonnegative Symmetric Spectral Bounds

This module develops three general finite-dimensional ODE and matrix analysis tools on canonical
`EuclideanSpace ℝ ι` and `Matrix ι ι ℝ` carriers:

1. **Box forward invariance and global `[0, ∞)` existence (`ODE.mem_boxCube_of_inward`,
   `ODE.existsUnique_boxCube_sol_on_Icc`, `ODE.existsUnique_boxCube_globalForward`)**: extending
   `ODE.mem_nonnegOrthant_of_inward` to arbitrary closed hypercubes `ODE.boxCube ι l u` (`l ≤ u`)
   for cube-Lipschitz vector fields pointing inward on every boundary face `y i = l` and
   `y i = u`, together with global forward existence and uniqueness via `ODE.clampCube`.
2. **Kamke--Müller cooperative ODE system comparison (`ODE.IsEuclideanQuasimonotoneOn`,
   `ODE.kamkeComparison_le_of_le`, `ODE.kamkeComparison_le_on_Ici`)**: for a finite system
   `u'(t) ≤ v(t, u(t))` and `v(t, y(t)) ≤ y'(t)` on `[a, b]` (or `[t₀, ∞)`) with `u a ≤ y a`,
   where `v t` is Lipschitz on a domain and quasimonotone (cooperative: nondecreasing in
   off-diagonal coordinates `j ≠ i`), we prove coordinatewise comparison `u t i ≤ y t i` throughout
   `[a, b]`.
3. **Entrywise symmetric spectral upper bound (`Matrix.IsSymm.maxEigenvalue_le_of_abs_le`)**:
   if `A, B : Matrix ι ι ℝ` are real symmetric (`[Nonempty ι]`) with `|A i j| ≤ B i j` for all
   `i, j`, then `hA.maxEigenvalue ≤ hB.maxEigenvalue`, proved directly from Rayleigh quotients and
   the triangle inequality.
4. **Sharpness counterexamples (`ODE.exists_noncooperative_forward_counterexample`,
   `ODE.exists_cooperative_backward_counterexample`)**: verifying that dropping quasimonotonicity
   breaks forward comparison even for linear autonomous systems, and that backward `t < t₀`
   comparison fails even for smooth linear cooperative systems.

## Main declarations

- `ODE.mem_boxCube_of_inward`
- `ODE.existsUnique_boxCube_sol_on_Icc`
- `ODE.existsUnique_boxCube_globalForward`
- `ODE.IsEuclideanQuasimonotoneOn`, `ODE.isEuclideanQuasimonotoneOn_def`,
  `ODE.isEuclideanQuasimonotoneOn_iff`
- `ODE.kamkeComparison_le_of_le`, `ODE.kamkeComparison_le_on_Ici`
- `Matrix.IsSymm.maxEigenvalue_le_of_abs_le`
- `ODE.exists_noncooperative_forward_counterexample`,
  `ODE.exists_cooperative_backward_counterexample`

## References

* Desmond J. Higham, Henry-Louis de Kergorlay, *Mean Field Analysis of Hypergraph Contagion
  Models*, arXiv:2108.05451 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Entrywise absolute domination for symmetric largest eigenvalues**: if `A` and `B` are real
symmetric matrices on a nonempty finite index type `ι` satisfying `|A i j| ≤ B i j` for all
`i, j`, then `hA.maxEigenvalue ≤ hB.maxEigenvalue`. -/
theorem IsSymm.maxEigenvalue_le_of_abs_le {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hle : ∀ i j, |A i j| ≤ B i j) :
    (isHermitian_iff_isSymm.mpr hA).maxEigenvalue ≤
      (isHermitian_iff_isSymm.mpr hB).maxEigenvalue := by
  set hAH := isHermitian_iff_isSymm.mpr hA
  set hBH := isHermitian_iff_isSymm.mpr hB
  obtain ⟨u, hu_eq⟩ := hAH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : ι → ℝ := (hAH.eigenvectorBasis u).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hn := hAH.eigenvectorBasis.norm_eq_one u
    have hsq : ‖hAH.eigenvectorBasis u‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa only [v, dotProduct, ← sq] using hsq
  have hv_eig : A *ᵥ v = hAH.eigenvalues u • v := by
    have hm := hAH.mulVec_eigenvectorBasis u
    simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hm
  have hmaxA : hAH.maxEigenvalue = v ⬝ᵥ (A *ᵥ v) := by
    rw [← hu_eq, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  let w : ι → ℝ := fun i ↦ |v i|
  have hw_norm : w ⬝ᵥ w = 1 := by
    simpa [w, dotProduct, sq_abs] using hv_norm
  have hquad : v ⬝ᵥ (A *ᵥ v) ≤ w ⬝ᵥ (B *ᵥ w) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc v i * (A i j * v j)
        ≤ |v i * (A i j * v j)| := le_abs_self _
      _ = |v i| * (|A i j| * |v j|) := by rw [abs_mul, abs_mul]
      _ ≤ |v i| * (B i j * |v j|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hle i j) (abs_nonneg _)) (abs_nonneg _)
  have hrayB := hBH.dotProduct_le_maxEigenvalue_mul w
  rw [hw_norm, mul_one] at hrayB
  exact (hmaxA.trans_le hquad).trans hrayB

end Matrix

namespace ODE

section BoxInvariance

private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private theorem hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  have heq : (fun s : ℝ ↦ (max s 0) ^ 2) = fun s ↦ (min (-s) 0) ^ 2 := by
    ext s
    rcases le_total s 0 with h | h
    · simp [max_eq_right h, min_eq_right (neg_nonneg.mpr h)]
    · simp [max_eq_left h, min_eq_left (neg_nonpos.mpr h)]
  have hd := (hasDerivAt_sq_min_zero (-r)).comp r (hasDerivAt_neg r)
  have hval : 2 * min (-r) 0 * (-1) = 2 * max r 0 := by
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, min_eq_right (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, min_eq_left (neg_nonpos.mpr h)]; ring
  simpa [heq, Function.comp_def, hval] using hd

variable {ι : Type*} [Fintype ι]

/-- **Forward invariance of closed hypercubes**: if `x : ℝ → EuclideanSpace ℝ ι` is continuous on
`Icc a b`, starts in `boxCube ι l u` at `a`, and solves `x' = v t (x t)` on `Ioo a b`, where
`v t` is `L`-Lipschitz on `EuclideanSpace ℝ ι` and points inward on every boundary face
(`y ∈ boxCube ι l u → y i = l → 0 ≤ v t y i` and `y i = u → v t y i ≤ 0`), then
`x t ∈ boxCube ι l u` for all `t ∈ Icc a b`. -/
theorem mem_boxCube_of_inward {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L a b l u : ℝ} (hlu : l ≤ u) {x : ℝ → EuclideanSpace ℝ ι}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t)
    (hxa : x a ∈ boxCube ι l u)
    (hv_lip : ∀ t ∈ Ioo a b, ∀ y z, ‖v t y - v t z‖ ≤ L * ‖y - z‖)
    (hv_lower : ∀ t ∈ Ioo a b, ∀ y ∈ boxCube ι l u, ∀ i, y i = l → 0 ≤ v t y i)
    (hv_upper : ∀ t ∈ Ioo a b, ∀ y ∈ boxCube ι l u, ∀ i, y i = u → v t y i ≤ 0) :
    ∀ t ∈ Icc a b, x t ∈ boxCube ι l u := by
  let E : ℝ → ℝ := fun t ↦ ∑ i, (min (x t i - l) 0) ^ 2 + ∑ i, (max (x t i - u) 0) ^ 2
  have hcoord (i : ι) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont
  have hE_cont : ContinuousOn E (Icc a b) := by
    have h1 (i : ι) : ContinuousOn (fun t ↦ (min (x t i - l) 0) ^ 2) (Icc a b) := by
      have hi := hcoord i; fun_prop
    have h2 (i : ι) : ContinuousOn (fun t ↦ (max (x t i - u) 0) ^ 2) (Icc a b) := by
      have hi := hcoord i; fun_prop
    change ContinuousOn (fun t ↦ ∑ i : ι, (min (x t i - l) 0) ^ 2 +
      ∑ i : ι, (max (x t i - u) 0) ^ 2) (Icc a b)
    fun_prop
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E
      (2 * (∑ i, min (x t i - l) 0 * v t (x t) i + ∑ i, max (x t i - u) 0 * v t (x t) i)) t := by
    intro t ht
    have hx_i (i : ι) : HasDerivAt (fun s ↦ x s i) (v t (x t) i) t := by
      change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i (v t (x t))) t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
    have h1i (i : ι) : HasDerivAt (fun s ↦ (min (x s i - l) 0) ^ 2)
        (2 * min (x t i - l) 0 * v t (x t) i) t := by
      change HasDerivAt ((fun r : ℝ ↦ (min r 0) ^ 2) ∘ (fun s ↦ x s i - l)) _ t
      exact (hasDerivAt_sq_min_zero (x t i - l)).comp t ((hx_i i).sub_const l)
    have h2i (i : ι) : HasDerivAt (fun s ↦ (max (x s i - u) 0) ^ 2)
        (2 * max (x t i - u) 0 * v t (x t) i) t := by
      change HasDerivAt ((fun r : ℝ ↦ (max r 0) ^ 2) ∘ (fun s ↦ x s i - u)) _ t
      exact (hasDerivAt_sq_max_zero (x t i - u)).comp t ((hx_i i).sub_const u)
    have h1 : HasDerivAt (fun s ↦ ∑ i, (min (x s i - l) 0) ^ 2)
        (∑ i, 2 * min (x t i - l) 0 * v t (x t) i) t :=
      HasDerivAt.fun_sum fun i _ ↦ h1i i
    have h2 : HasDerivAt (fun s ↦ ∑ i, (max (x s i - u) 0) ^ 2)
        (∑ i, 2 * max (x t i - u) 0 * v t (x t) i) t :=
      HasDerivAt.fun_sum fun i _ ↦ h2i i
    refine (h1.add h2).congr_deriv ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hE_a : E a = 0 := by
    dsimp [E]
    have hs1 : ∑ i : ι, (min (x a i - l) 0) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [min_eq_right (sub_nonneg.mpr (hxa i).1), zero_pow two_ne_zero]
    have hs2 : ∑ i : ι, (max (x a i - u) 0) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [max_eq_right (sub_nonpos.mpr (hxa i).2), zero_pow two_ne_zero]
    rw [hs1, hs2, add_zero]
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * L) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let yClamp : EuclideanSpace ℝ ι := clampCube hlu (x t)
    have hdiff_apply (i : ι) : x t i - yClamp i = min (x t i - l) 0 + max (x t i - u) 0 := by
      change x t i - (Set.projIcc l u hlu (x t i) : ℝ) = _
      rcases le_total (x t i) l with hl | hl
      · rw [Set.projIcc_of_le_left hlu hl, min_eq_left (sub_nonpos.mpr hl),
          max_eq_right (sub_nonpos.mpr (hl.trans hlu)), add_zero]
      · rcases le_total (x t i) u with hu | hu
        · rw [Set.projIcc_of_mem hlu ⟨hl, hu⟩, min_eq_right (sub_nonneg.mpr hl),
            max_eq_right (sub_nonpos.mpr hu), sub_self, add_zero]
        · rw [Set.projIcc_of_right_le hlu hu, min_eq_right (sub_nonneg.mpr (hlu.trans hu)),
            max_eq_left (sub_nonneg.mpr hu), zero_add]
    have hdisj_mul (i : ι) : min (x t i - l) 0 * max (x t i - u) 0 = 0 := by
      rcases le_total (x t i) l with hl | hl
      · rw [max_eq_right (sub_nonpos.mpr (hl.trans hlu)), mul_zero]
      · rw [min_eq_right (sub_nonneg.mpr hl), zero_mul]
    have hnorm_sq : ‖x t - yClamp‖ ^ 2 = E t := by
      rw [EuclideanSpace.real_norm_sq_eq]
      dsimp [E]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (x t i - yClamp i) ^ 2 = _
      rw [hdiff_apply i, add_sq, mul_assoc 2, hdisj_mul i]; ring
    have hbd : ∑ i, min (x t i - l) 0 * v t (x t) i + ∑ i, max (x t i - u) 0 * v t (x t) i ≤
        ⟪x t - yClamp, v t (x t) - v t yClamp⟫ := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i, (min (x t i - l) 0 * v t (x t) i + max (x t i - u) 0 * v t (x t) i)
        _ = ∑ i, (x t i - yClamp i) * v t (x t) i := Finset.sum_congr rfl fun i _ ↦ by
            rw [hdiff_apply i]; ring
        _ ≤ ∑ i, (x t i - yClamp i) * (v t (x t) i - v t yClamp i) := Finset.sum_le_sum fun i _ ↦ by
            have hterm : (x t i - yClamp i) * v t yClamp i ≤ 0 := by
              rw [hdiff_apply i]
              rcases lt_or_ge (x t i) l with hlt | hge
              · rw [min_eq_left (sub_nonpos.mpr hlt.le),
                  max_eq_right (sub_nonpos.mpr (hlt.le.trans hlu)), add_zero]
                exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le)
                  (hv_lower t ht yClamp (clampCube_mem_boxCube hlu _) i
                    (clampCube_apply_eq_left_of_le hlu hlt.le))
              · rcases le_or_gt (x t i) u with hle | hgt
                · rw [min_eq_right (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hle),
                    add_zero, zero_mul]
                · rw [min_eq_right (sub_nonneg.mpr hge), max_eq_left (sub_nonneg.mpr hgt.le),
                    zero_add]
                  have hcu : yClamp i = u := by
                    change (Set.projIcc l u hlu (x t i) : ℝ) = u
                    rw [Set.projIcc_of_right_le hlu hgt.le]
                  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le)
                    (hv_upper t ht yClamp (clampCube_mem_boxCube hlu _) i hcu)
            linarith
        _ = ⟪x t - yClamp, v t (x t) - v t yClamp⟫ := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial]
              change (x t i - yClamp i) * (v t (x t) i - v t yClamp i) =
                (v t (x t) i - v t yClamp i) * (x t i - yClamp i)
              ring
    have hcs : ⟪x t - yClamp, v t (x t) - v t yClamp⟫ ≤ L * E t := calc
      ⟪x t - yClamp, v t (x t) - v t yClamp⟫ ≤ ‖x t - yClamp‖ * ‖v t (x t) - v t yClamp‖ :=
        real_inner_le_norm _ _
      _ ≤ ‖x t - yClamp‖ * (L * ‖x t - yClamp‖) :=
        mul_le_mul_of_nonneg_left (hv_lip t ht (x t) yClamp) (norm_nonneg _)
      _ = L * E t := by rw [← hnorm_sq]; ring
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hE_ineq
  intro t ht i
  have hsum0 := hE_zero ht
  have hs1 : ∑ j : ι, (min (x t j - l) 0) ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.mp hsum0).1
  have hs2 : ∑ j : ι, (max (x t j - u) 0) ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.mp hsum0).2
  have h1 : x t i - l ≥ 0 :=
    min_eq_right_iff.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs1 i (Finset.mem_univ i)))
  have h2 : x t i - u ≤ 0 :=
    max_eq_right_iff.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs2 i (Finset.mem_univ i)))
  exact ⟨sub_nonneg.mp h1, sub_nonpos.mp h2⟩

/-- **Global box-invariant well-posedness on `[a, b]`**: if `v` is continuous in time on `[a, b]`,
`L`-Lipschitz in space on `boxCube ι l u`, and points inward on every boundary face of
`boxCube ι l u`, then for any `x₀ ∈ boxCube ι l u` there exists a unique solution on `[a, b]`
staying inside `boxCube ι l u`. -/
theorem existsUnique_boxCube_sol_on_Icc
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a b l u : ℝ} (hab : a ≤ b) (hlu : l ≤ u)
    {L : ℝ≥0} {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ boxCube ι l u)
    (hv_cont : ∀ x ∈ boxCube ι l u, ContinuousOn (fun t ↦ v t x) (Icc a b))
    (hv_lip : ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (boxCube ι l u))
    (hv_lower : ∀ t ∈ Ioo a b, ∀ y ∈ boxCube ι l u, ∀ i, y i = l → 0 ≤ v t y i)
    (hv_upper : ∀ t ∈ Ioo a b, ∀ y ∈ boxCube ι l u, ∀ i, y i = u → v t y i ≤ 0) :
    ∃ x : ℝ → EuclideanSpace ℝ ι, ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, x t ∈ boxCube ι l u) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ ι, ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Icc a b, y t ∈ boxCube ι l u) →
        (∀ t ∈ Ioo a b, HasDerivAt y (v t (y t)) t) → EqOn y x (Icc a b)) := by
  let w : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t y ↦ v t (clampCube hlu y)
  have hw_cont : ∀ y, ContinuousOn (fun t ↦ w t y) (Icc a b) :=
    fun y ↦ hv_cont _ (clampCube_mem_boxCube hlu y)
  have hw_lip : ∀ t ∈ Icc a b, LipschitzWith L (w t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun y z ↦
      ((hv_lip t ht).dist_le_mul _ (clampCube_mem_boxCube hlu y) _
        (clampCube_mem_boxCube hlu z)).trans <| mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (lipschitzWith_one_clampCube hlu).dist_le_mul y z) L.val_nonneg
  obtain ⟨x, hx_cont, hxa, -, hx_deriv, -, huniq⟩ :=
    existsUnique_sol_on_Icc_of_lipschitz hab hw_cont hw_lip x₀
  have hx_box : ∀ t ∈ Icc a b, x t ∈ boxCube ι l u := by
    refine mem_boxCube_of_inward hlu hx_cont hx_deriv (hxa ▸ hx₀)
      (fun t ht y z ↦ (hw_lip t (Ioo_subset_Icc_self ht)).norm_sub_le y z) ?_ ?_
    · intro t ht y hy i hyi
      simpa only [w, clampCube_eq_self hlu hy] using hv_lower t ht y hy i hyi
    · intro t ht y hy i hyi
      simpa only [w, clampCube_eq_self hlu hy] using hv_upper t ht y hy i hyi
  refine ⟨x, hx_cont, hxa, hx_box, fun t ht ↦ ?_, fun y hy_cont hya hy_box hy_deriv ↦ ?_⟩
  · have hdt := hx_deriv t ht
    rwa [show w t (x t) = v t (x t) by
      simp only [w, clampCube_eq_self hlu (hx_box t (Ioo_subset_Icc_self ht))]] at hdt
  · refine huniq y hy_cont hya fun t ht ↦ ?_
    have hdt := hy_deriv t ht
    rwa [show w t (y t) = v t (y t) by
      simp only [w, clampCube_eq_self hlu (hy_box t (Ioo_subset_Icc_self ht))]]

/-- **Global box-invariant forward existence and uniqueness on `[0, ∞)`** for an autonomous
vector field `v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` that is `L`-Lipschitz on
`boxCube ι l u` and inward-pointing on every boundary face. -/
theorem existsUnique_boxCube_globalForward
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {l u : ℝ} (hlu : l ≤ u) {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι l u))
    (hv_lower : ∀ y ∈ boxCube ι l u, ∀ i, y i = l → 0 ≤ v y i)
    (hv_upper : ∀ y ∈ boxCube ι l u, ∀ i, y i = u → v y i ≤ 0)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ boxCube ι l u) :
    ∃ x : ℝ → EuclideanSpace ℝ ι, ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
      (∀ t ≥ 0, x t ∈ boxCube ι l u) ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Ici 0) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ ι, ContinuousOn y (Ici 0) → y 0 = x₀ →
        (∀ t ≥ 0, y t ∈ boxCube ι l u) →
        (∀ t ≥ 0, HasDerivWithinAt y (v (y t)) (Ici 0) t) → EqOn y x (Ici 0)) := by
  let w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ v (clampCube hlu y)
  have hw_lip : LipschitzWith L w := LipschitzWith.of_dist_le_mul fun y z ↦
    (hv_lip.dist_le_mul _ (clampCube_mem_boxCube hlu y) _
      (clampCube_mem_boxCube hlu z)).trans <| mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using
          (lipschitzWith_one_clampCube hlu).dist_le_mul y z) L.val_nonneg
  let x : ℝ → EuclideanSpace ℝ ι := ODE.globalSolution w hw_lip x₀
  have hx_deriv_univ : ∀ t : ℝ, HasDerivAt x (w (x t)) t :=
    fun t ↦ ODE.hasDerivAt_globalSolution w hw_lip x₀ t
  have hx_cont : ContinuousOn x (Ici 0) :=
    (ODE.continuous_globalSolution_apply w hw_lip x₀).continuousOn
  have hx0 : x 0 = x₀ := ODE.globalSolution_zero w hw_lip x₀
  have hx_box : ∀ t ≥ 0, x t ∈ boxCube ι l u := fun t ht ↦
    mem_boxCube_of_inward (v := fun _ ↦ w) hlu
      (hx_cont.mono Icc_subset_Ici_self)
      (fun s _ ↦ hx_deriv_univ s) (hx0 ▸ hx₀)
      (fun _ _ y z ↦ hw_lip.norm_sub_le y z)
      (fun _ _ y hy i hyi ↦ by simpa [w, clampCube_eq_self hlu hy] using hv_lower y hy i hyi)
      (fun _ _ y hy i hyi ↦ by simpa [w, clampCube_eq_self hlu hy] using hv_upper y hy i hyi)
      t ⟨ht, le_rfl⟩
  refine ⟨x, hx_cont, hx0, hx_box, fun t ht ↦ ?_, fun y hy_cont hy0 hy_box hy_deriv t ht ↦ ?_⟩
  · have hd := (hx_deriv_univ t).hasDerivWithinAt (s := Ici 0)
    rwa [show w (x t) = v (x t) by simp only [w, clampCube_eq_self hlu (hx_box t ht)]] at hd
  · have hy_deriv_Ioo : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt y (w (y s)) s := fun s hs ↦ by
      have hd := (hy_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      rwa [show w (y s) = v (y s) by simp only [w, clampCube_eq_self hlu (hy_box s hs.1.le)]]
    have hx_deriv_Ioo : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt x (w (x s)) s :=
      fun s _ ↦ hx_deriv_univ s
    have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := fun _ ↦ w) (v₂ := fun _ ↦ w)
      (s := fun _ ↦ univ) (a := 0) (b := t) (L := L) (δ := 0)
      (hy_cont.mono Icc_subset_Ici_self) hy_deriv_Ioo (fun _ _ ↦ mem_univ _)
      (hx_cont.mono Icc_subset_Ici_self) hx_deriv_Ioo (fun _ _ ↦ mem_univ _)
      (fun _ _ y₁ _ y₂ _ ↦ hw_lip.norm_sub_le y₁ y₂)
      (fun _ _ ↦ by rw [sub_self, norm_zero])
    have h0 := hgr t ⟨ht, le_rfl⟩
    rw [hy0, hx0, sub_self, norm_zero, gronwallBound_ε0_δ0] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end BoxInvariance

section KamkeMuller

section QuasimonotoneDef

variable {ι : Type*}

/-- A vector field `v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is **quasimonotone** (cooperative)
on a domain `D` if increasing any coordinate `j ≠ i` within `D` never decreases `v · i`. -/
def IsEuclideanQuasimonotoneOn (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (D : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i : ι, x i = y i → (∀ j, x j ≤ y j) → v x i ≤ v y i

/-- Definitional expansion of `ODE.IsEuclideanQuasimonotoneOn`. -/
theorem isEuclideanQuasimonotoneOn_def (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (D : Set (EuclideanSpace ℝ ι)) :
    IsEuclideanQuasimonotoneOn v D =
      (∀ x ∈ D, ∀ y ∈ D, ∀ i : ι, x i = y i → (∀ j, x j ≤ y j) → v x i ≤ v y i) := by
  rfl

/-- Characterization of `ODE.IsEuclideanQuasimonotoneOn`. -/
@[simp, grind =]
theorem isEuclideanQuasimonotoneOn_iff {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : Set (EuclideanSpace ℝ ι)} :
    IsEuclideanQuasimonotoneOn v D ↔
      ∀ x ∈ D, ∀ y ∈ D, ∀ i : ι, x i = y i → (∀ j, x j ≤ y j) → v x i ≤ v y i := Iff.rfl

end QuasimonotoneDef

variable {ι : Type*} [Fintype ι]

/-- **Kamke--Müller cooperative ODE system comparison on `[a, b]`**: if `u, y` are continuous on
`[a, b]`, stay in a coordinatewise-lattice-invariant domain `D` (`x, z ∈ D → max x z ∈ D`) where
`v t` is uniformly `L`-Lipschitz and quasimonotone, and satisfy `u'(t) ≤ v(t, u(t))` and
`v(t, y(t)) ≤ y'(t)` coordinatewise on `(a, b)` with `u a i ≤ y a i` for all `i`, then
`u t i ≤ y t i` for all `t ∈ [a, b]` and all `i`. -/
theorem kamkeComparison_le_of_le
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {D : Set (EuclideanSpace ℝ ι)}
    {a b L : ℝ} {u y u' y' : ℝ → EuclideanSpace ℝ ι}
    (hD_sup : ∀ x ∈ D, ∀ z ∈ D, (WithLp.toLp 2 (fun i ↦ max (x i) (z i))) ∈ D)
    (hu_cont : ContinuousOn u (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hu_mem : ∀ t ∈ Ioo a b, u t ∈ D) (hy_mem : ∀ t ∈ Ioo a b, y t ∈ D)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hv_lip : ∀ t ∈ Ioo a b, ∀ x ∈ D, ∀ z ∈ D, ‖v t x - v t z‖ ≤ L * ‖x - z‖)
    (hv_quasi : ∀ t ∈ Ioo a b, IsEuclideanQuasimonotoneOn (v t) D)
    (hu_le : ∀ t ∈ Ioo a b, ∀ i, u' t i ≤ v t (u t) i)
    (hy_ge : ∀ t ∈ Ioo a b, ∀ i, v t (y t) i ≤ y' t i)
    (hinit : ∀ i, u a i ≤ y a i) :
    ∀ t ∈ Icc a b, ∀ i, u t i ≤ y t i := by
  let E : ℝ → ℝ := fun t ↦ ∑ i, (max (u t i - y t i) 0) ^ 2
  have hu_coord (i : ι) : ContinuousOn (fun t ↦ u t i) (Icc a b) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hu_cont
  have hy_coord (i : ι) : ContinuousOn (fun t ↦ y t i) (Icc a b) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hy_cont
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hterm (i : ι) : ContinuousOn (fun t ↦ (max (u t i - y t i) 0) ^ 2) (Icc a b) := by
      have h1 := hu_coord i; have h2 := hy_coord i; fun_prop
    change ContinuousOn (fun t ↦ ∑ i : ι, (max (u t i - y t i) 0) ^ 2) (Icc a b)
    fun_prop
  have hE_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt E (2 * ∑ i, max (u t i - y t i) 0 * (u' t i - y' t i)) t := by
    intro t ht
    have hterm (i : ι) : HasDerivAt (fun s ↦ (max (u s i - y s i) 0) ^ 2)
        (2 * max (u t i - y t i) 0 * (u' t i - y' t i)) t := by
      have hui : HasDerivAt (fun s ↦ u s i) (u' t i) t := by
        change HasDerivAt (EuclideanSpace.proj i ∘ u) (EuclideanSpace.proj i (u' t)) t
        exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)
      have hyi : HasDerivAt (fun s ↦ y s i) (y' t i) t := by
        change HasDerivAt (EuclideanSpace.proj i ∘ y) (EuclideanSpace.proj i (y' t)) t
        exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht)
      change HasDerivAt ((fun r : ℝ ↦ (max r 0) ^ 2) ∘ (fun s ↦ u s i - y s i)) _ t
      exact (hasDerivAt_sq_max_zero (u t i - y t i)).comp t (hui.sub hyi)
    have hs : HasDerivAt E (∑ i, 2 * max (u t i - y t i) 0 * (u' t i - y' t i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ hterm i
    refine hs.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hE_a : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [max_eq_right (sub_nonpos.mpr (hinit i)), zero_pow two_ne_zero]
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * L) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ max (u t i) (y t i))
    have hz_mem : z ∈ D := hD_sup (u t) (hu_mem t ht) (y t) (hy_mem t ht)
    have hdiff_apply (i : ι) : z i - y t i = max (u t i - y t i) 0 := by
      change max (u t i) (y t i) - y t i = max (u t i - y t i) 0
      rcases le_total (u t i) (y t i) with h | h
      · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    have hnorm_sq : ‖z - y t‖ ^ 2 = E t := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, hdiff_apply i]
    have hsum_le : ∑ i, max (u t i - y t i) 0 * (u' t i - y' t i) ≤
        ⟪z - y t, v t z - v t (y t)⟫ := by
      calc ∑ i, max (u t i - y t i) 0 * (u' t i - y' t i)
        _ ≤ ∑ i, max (u t i - y t i) 0 * (v t z i - v t (y t) i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases le_or_gt (u t i) (y t i) with hle | hgt
            · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, zero_mul]
            · have hz_eq : u t i = z i := by
                change u t i = max (u t i) (y t i); exact (max_eq_left hgt.le).symm
              have hz_ge : ∀ j, u t j ≤ z j := fun j ↦ le_max_left _ _
              have hquasi : v t (u t) i ≤ v t z i :=
                hv_quasi t ht (u t) (hu_mem t ht) z hz_mem i hz_eq hz_ge
              exact mul_le_mul_of_nonneg_left
                (by linarith [hu_le t ht i, hy_ge t ht i, hquasi]) (le_max_right _ _)
        _ = ⟪z - y t, v t z - v t (y t)⟫ := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.sub_apply,
                hdiff_apply i, mul_comm]
    have hcs : ⟪z - y t, v t z - v t (y t)⟫ ≤ L * E t := calc
      ⟪z - y t, v t z - v t (y t)⟫ ≤ ‖z - y t‖ * ‖v t z - v t (y t)‖ := real_inner_le_norm _ _
      _ ≤ ‖z - y t‖ * (L * ‖z - y t‖) :=
        mul_le_mul_of_nonneg_left (hv_lip t ht z hz_mem (y t) (hy_mem t ht)) (norm_nonneg _)
      _ = L * E t := by rw [← hnorm_sq]; ring
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht i
  have hsq0 : (max (u t i - y t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hE_zero ht) i (Finset.mem_univ i)
  exact sub_nonpos.mp (max_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0))

/-- **Autonomous Kamke--Müller comparison on `[0, ∞)`** on a coordinatewise-supremum-closed domain
`D` (such as `boxCube ι 0 1` or `univ`). -/
theorem kamkeComparison_le_on_Ici
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {D : Set (EuclideanSpace ℝ ι)} {L : ℝ}
    {u y : ℝ → EuclideanSpace ℝ ι}
    (hD_sup : ∀ x ∈ D, ∀ z ∈ D, (WithLp.toLp 2 (fun i ↦ max (x i) (z i))) ∈ D)
    (hu_cont : ContinuousOn u (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hu_mem : ∀ t ≥ 0, u t ∈ D) (hy_mem : ∀ t ≥ 0, y t ∈ D)
    (hu_deriv : ∀ t ≥ 0, ∃ u' : EuclideanSpace ℝ ι,
      HasDerivWithinAt u u' (Ici 0) t ∧ ∀ i, u' i ≤ v (u t) i)
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (v (y t)) (Ici 0) t)
    (hv_lip : ∀ x ∈ D, ∀ z ∈ D, ‖v x - v z‖ ≤ L * ‖x - z‖)
    (hv_quasi : IsEuclideanQuasimonotoneOn v D)
    (hinit : ∀ i, u 0 i ≤ y 0 i) :
    ∀ t ≥ 0, ∀ i, u t i ≤ y t i := by
  intro t ht i
  let u' : ℝ → EuclideanSpace ℝ ι := fun s ↦
    if hs : 0 ≤ s then Classical.choose (hu_deriv s hs) else 0
  have hu'_spec : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt u (u' s) s ∧ ∀ j, u' s j ≤ v (u s) j := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1.le
    obtain ⟨hd, hle⟩ := Classical.choose_spec (hu_deriv s hs0)
    have hspec : u' s = Classical.choose (hu_deriv s hs0) := by
      dsimp only [u']; split_ifs; rfl
    rw [hspec]
    exact ⟨hd.hasDerivAt (Ici_mem_nhds hs.1), hle⟩
  exact kamkeComparison_le_of_le (v := fun _ ↦ v) (u' := u') (y' := fun s ↦ v (y s))
    hD_sup (hu_cont.mono Icc_subset_Ici_self) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hu_mem s hs.1.le) (fun s hs ↦ hy_mem s hs.1.le)
    (fun s hs ↦ (hu'_spec s hs).1)
    (fun s hs ↦ (hy_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (fun _ _ ↦ hv_lip) (fun _ _ ↦ hv_quasi)
    (fun s hs ↦ (hu'_spec s hs).2) (fun _ _ _ ↦ le_rfl) hinit t ⟨ht, le_rfl⟩ i

end KamkeMuller

section Witnesses

/-- **Sharpness counterexample 1**: dropping quasimonotonicity (`ODE.IsEuclideanQuasimonotoneOn`)
breaks forward ODE system comparison even for linear autonomous systems `v(x₀, x₁) = (-x₁, 0)` on
`ℝ²` with `u(t) = (t² / 2, -t)` and `y(t) = (0, 0)`. -/
theorem exists_noncooperative_forward_counterexample :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, 0]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t ^ 2 / 2, -t]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ t : ℝ, HasDerivAt u (WithLp.toLp 2 ![t, -1]) t) ∧
    (∀ t : ℝ, ∀ i, (WithLp.toLp 2 ![t, -1]) i ≤ v (u t) i) ∧
    (∀ t : ℝ, HasDerivAt y (v (y t)) t) ∧
    (∀ i, u 0 i ≤ y 0 i) ∧
    (¬ IsEuclideanQuasimonotoneOn v Set.univ) ∧
    u 1 0 > y 1 0 := by
  dsimp only
  refine ⟨fun t ↦ ?_, fun t i ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, ?_, by norm_num⟩
  · have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![s ^ 2 / 2, -s] : EuclideanSpace ℝ (Fin 2))) =
        fun s ↦ (s ^ 2 / 2) • (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
          (-s) • (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
      funext s; ext j; fin_cases j <;> simp
    rw [heq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert hp using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
    have hsum := (hd1.smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).add
      (hd2.smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]))
    convert hsum using 1
    ext i; fin_cases i <;> simp
  · fin_cases i <;> simp
  · convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
    ext i; fin_cases i <;> simp
  · fin_cases i <;> simp
  · intro hq
    have hle := hq 0 (Set.mem_univ _) (WithLp.toLp 2 ![0, 1]) (Set.mem_univ _) 0 (by simp)
      (fun j ↦ by fin_cases j <;> simp)
    norm_num at hle

/-- **Sharpness counterexample 2**: even for the smooth linear **quasimonotone** system
`v(x₀, x₁) = (x₁, 0)` on `ℝ²`, backward (`t < 0`) comparison fails: `u(t) = (-t² / 2, -t)` and
`y(t) = (0, 0)` satisfy `u' ≤ v(u)`, `y' = v(y)`, `u(0) = y(0)`, yet `u(-1)₀ = -1/2 < 0 = y(-1)₀`.
-/
theorem exists_cooperative_backward_counterexample :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 1, 0]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-(t ^ 2) / 2, -t]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsEuclideanQuasimonotoneOn v Set.univ ∧
    (∀ t : ℝ, HasDerivAt u (WithLp.toLp 2 ![-t, -1]) t) ∧
    (∀ t : ℝ, ∀ i, (WithLp.toLp 2 ![-t, -1]) i ≤ v (u t) i) ∧
    (∀ t : ℝ, HasDerivAt y (v (y t)) t) ∧
    (∀ i, u 0 i = y 0 i) ∧
    u (-1) 0 < y (-1) 0 := by
  dsimp only
  refine ⟨fun x _ z _ i hi hle ↦ ?_, fun t ↦ ?_, fun t i ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, by norm_num⟩
  · fin_cases i
    · simpa using hle 1
    · simp
  · have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![-(s ^ 2) / 2, -s] : EuclideanSpace ℝ (Fin 2))) =
        fun s ↦ (-(s ^ 2) / 2) • (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
          (-s) • (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
      funext s; ext i; fin_cases i <;> simp
    rw [heq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t := by
      have hp := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
      convert hp using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
    have hsum := (hd1.smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).add
      (hd2.smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]))
    convert hsum using 1
    ext i; fin_cases i <;> simp
  · fin_cases i <;> simp
  · convert hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)) using 2
    ext i; fin_cases i <;> simp
  · fin_cases i <;> simp

end Witnesses

end ODE

end
