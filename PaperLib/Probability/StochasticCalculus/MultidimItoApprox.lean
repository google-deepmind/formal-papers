module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticCalculus.LandauKernel
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Simultaneous $C^2([-M, M]^d)$ Multivariate Polynomial Approximation and Smooth Exhaustions

Supporting analytic approximation tools for multidimensional Euclidean `C²` Itô formulas:

1. `ProbabilityTheory.exists_mvPolynomial_approx_contDiff_two_euclidean`: approximates any global
   `C²` function `F : EuclideanSpace ℝ (Fin d) → ℝ` together with all first and second partial
   derivatives uniformly on compact boxes `[-M, M]^d` by explicit Landau polynomial convolutions.
2. `ProbabilityTheory.exists_contDiff_clamp`: constructs a globally bounded `C²` scalar clamp
   `ψ : ℝ → ℝ` agreeing with the identity (with `deriv ψ = 1` and `deriv (deriv ψ) = 0`) on
   `[-M, M]`.
3. `ProbabilityTheory.exists_exhaustion_contDiff_bdd_eqOn_euclidean`: exhausts any open domain
   `U ⊆ EuclideanSpace ℝ (Fin d)` by monotone open sets `O n` and globally `C²` functions `Fn n`
   with globally bounded values and first/second partial derivatives agreeing with `F` up to order
   `2` on `O n`.

## Main declarations

* `ProbabilityTheory.exists_mvPolynomial_approx_contDiff_two_euclidean`,
  `ProbabilityTheory.exists_contDiff_clamp`,
  `ProbabilityTheory.exists_exhaustion_contDiff_bdd_eqOn_euclidean`.

## References

* Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei Lin, *FESSNC: Fast Exponentially Stable and Safe
  Neural Controller*, arXiv:2405.11406 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Simultaneous `C²([-M, M]^d)` multivariate polynomial approximation -/

section MultidimPolyApprox

private lemma contDiff_finsetProd {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) :
    ContDiff ℝ 2 (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Simultaneous `C²([-M, M]^d)` multivariate polynomial approximation**: for any global `C²`
function `F : EuclideanSpace ℝ (Fin d) → ℝ` and box radius `M > 0`, there exists a sequence of
multivariate polynomials `Pn : ℕ → MvPolynomial (Fin d) ℝ` whose evaluations, first partial
derivatives, and second partial derivatives converge uniformly on `{x | ∀ k, |x k| ≤ M}` to `F`,
`fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1)`, and
`fun x ↦ fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)`. -/
theorem exists_mvPolynomial_approx_contDiff_two_euclidean {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : 0 < M) :
    ∃ Pn : ℕ → MvPolynomial (Fin d) ℝ,
      Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ k, |x k| ≤ M},
        |F ((WithLp.equiv 2 (Fin d → ℝ)).symm x.val) - MvPolynomial.eval x.val (Pn n)|)
        atTop (𝓝 0) ∧
      (∀ i : Fin d, Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ k, |x k| ≤ M},
        |fderiv ℝ F ((WithLp.equiv 2 (Fin d → ℝ)).symm x.val) (EuclideanSpace.single i 1) -
          MvPolynomial.eval x.val (MvPolynomial.pderiv i (Pn n))|) atTop (𝓝 0)) ∧
      (∀ i j : Fin d, Tendsto (fun n ↦ ⨆ x : {x : Fin d → ℝ // ∀ k, |x k| ≤ M},
        |fderiv ℝ (fderiv ℝ F) ((WithLp.equiv 2 (Fin d → ℝ)).symm x.val)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          MvPolynomial.eval x.val (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n)))|)
        atTop (𝓝 0)) := by
  classical
  obtain ⟨χ, hχ_cd, -, hχ_zero, hχ_one⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
      (isClosed_le continuous_const continuous_abs)
      (isClosed_le continuous_abs (continuous_const (y := M + 1 / 2)))
      (disjoint_left.mpr fun u (hu1 : M + 3 / 4 ≤ |u|) (hu2 : |u| ≤ M + 1 / 2) ↦ by linarith)
  let eL : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm
  let Ftil : (Fin d → ℝ) → ℝ := fun x ↦ (∏ k : Fin d, χ (x k)) * F (eL x)
  have hFtil_cd : ContDiff ℝ 2 Ftil :=
    (contDiff_finsetProd Finset.univ (fun k (x : Fin d → ℝ) ↦ χ (x k)) fun k _ ↦
      hχ_cd.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k)).mul (hF.comp eL.contDiff)
  have hFtil_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → Ftil y = 0 := fun y ⟨k, hk⟩ ↦ by
    have hχ0 : χ (y k) = 0 := (hχ_zero (y k)).mp (by change M + 3 / 4 ≤ |y k|; linarith)
    dsimp only [Ftil]; rw [Finset.prod_eq_zero (Finset.mem_univ k) hχ0, zero_mul]
  have hFtil_eq : ∀ y : Fin d → ℝ, (∀ k, |y k| ≤ M + 1 / 2) → Ftil y = F (eL y) := fun y hy ↦ by
    dsimp only [Ftil]; rw [Finset.prod_eq_one fun k _ ↦ (hχ_one (y k)).mp (hy k), one_mul]
  have heL_single (i : Fin d) : eL (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
    ext k; rfl
  have hfderiv_Ftil {x : Fin d → ℝ} (hx : ∀ k, |x k| ≤ M + 1 / 4) (i : Fin d) :
      fderiv ℝ Ftil x (Pi.single i 1) = fderiv ℝ F (eL x) (EuclideanSpace.single i 1) := by
    have hopen : IsOpen {z : Fin d → ℝ | ∀ k, |z k| < M + 1 / 2} := by
      rw [show {z : Fin d → ℝ | ∀ k, |z k| < M + 1 / 2} =
          ⋂ k : Fin d, {z : Fin d → ℝ | |z k| < M + 1 / 2} by ext z; simp]
      exact isOpen_iInter_of_finite fun k ↦
        isOpen_lt (continuous_abs.comp (continuous_apply k)) continuous_const
    have hev : Ftil =ᶠ[𝓝 x] fun z ↦ F (eL z) :=
      Filter.eventually_of_mem (hopen.mem_nhds fun k ↦ by linarith [hx k])
        fun z hz ↦ hFtil_eq z fun k ↦ (hz k).le
    have hcomp : HasFDerivAt (fun z ↦ F (eL z))
        ((fderiv ℝ F (eL x)).comp (eL : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))) x :=
      ((hF.differentiable (by norm_num) (eL x)).hasFDerivAt).comp x eL.hasFDerivAt
    rw [hev.fderiv_eq, hcomp.fderiv]; simp [heL_single]
  have hfderiv2_Ftil {x : Fin d → ℝ} (hx : ∀ k, |x k| ≤ M) (i j : Fin d) :
      fderiv ℝ (fun y ↦ fderiv ℝ Ftil y (Pi.single j 1)) x (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ F) (eL x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hopen : IsOpen {z : Fin d → ℝ | ∀ k, |z k| < M + 1 / 4} := by
      rw [show {z : Fin d → ℝ | ∀ k, |z k| < M + 1 / 4} =
          ⋂ k : Fin d, {z : Fin d → ℝ | |z k| < M + 1 / 4} by ext z; simp]
      exact isOpen_iInter_of_finite fun k ↦
        isOpen_lt (continuous_abs.comp (continuous_apply k)) continuous_const
    have hev : (fun y ↦ fderiv ℝ Ftil y (Pi.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ F (eL y) (EuclideanSpace.single j 1) :=
      Filter.eventually_of_mem (hopen.mem_nhds fun k ↦ by linarith [hx k])
        fun y hy ↦ hfderiv_Ftil (fun k ↦ (hy k).le) j
    let A : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (fderiv ℝ (fderiv ℝ F) (eL x)).comp eL.toContinuousLinearMap
    have hd_clm : HasFDerivAt (fun y ↦ fderiv ℝ F (eL y)) A x :=
      ((hF.fderiv_right (m := 1) le_rfl).differentiable (by norm_num) (eL x)).hasFDerivAt.comp
        x eL.hasFDerivAt
    have hd_ev : HasFDerivAt (fun y ↦ fderiv ℝ F (eL y) (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp A) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x hd_clm
    rw [hev.fderiv_eq, hd_ev.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, A,
      ContinuousLinearEquiv.coe_coe, heL_single]
  let R : ℝ := 2 * (M + 1) + 1
  have hR : 0 < R := by positivity
  let Pn (n : ℕ) : MvPolynomial (Fin d) ℝ := multidimLandauPoly n R Ftil
  refine ⟨Pn, ?_, ?_, ?_⟩
  · refine (tendsto_iSup_multidimLandauConv hM hFtil_cd.continuous hFtil_supp).congr fun n ↦ ?_
    congr 1 with x
    rw [eval_multidimLandauPoly hM.le hR n hFtil_cd.continuous hFtil_supp x.val,
      hFtil_eq x.val fun k ↦ by linarith [x.property k]]; rfl
  · intro i
    let Gi : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ Ftil y (Pi.single i 1)
    have hGi_cd : ContDiff ℝ 1 Gi :=
      (hFtil_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hGi_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → Gi y = 0 := fun y ⟨k, hk⟩ ↦ by
      have hev : Ftil =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isOpen_lt continuous_const (continuous_abs.comp (continuous_apply k))).mem_nhds hk)
        fun z hz ↦ hFtil_supp z ⟨k, hz⟩
      simp [Gi, hev.fderiv_eq]
    refine (tendsto_iSup_multidimLandauConv hM hGi_cd.continuous hGi_supp).congr fun n ↦ ?_
    congr 1 with x
    have hev_p1 : MvPolynomial.eval x.val (MvPolynomial.pderiv i (Pn n)) =
        multidimLandauConv n R Gi x.val :=
      eval_pderiv_eq_multidimLandauConv hM hR (hFtil_cd.of_le one_le_two) hFtil_supp n
        (r := 0) (by norm_num)
        (fun z _ ↦ eval_multidimLandauPoly hM.le hR n hFtil_cd.continuous hFtil_supp z)
        i (fun k ↦ (x.property k).trans_eq (add_zero M).symm)
    have hGi_eq : Gi x.val =
        fderiv ℝ F ((WithLp.equiv 2 (Fin d → ℝ)).symm x.val) (EuclideanSpace.single i 1) :=
      hfderiv_Ftil (fun k ↦ by linarith [x.property k]) i
    rw [hev_p1, hGi_eq]
  · intro i j
    let Gj : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ Ftil y (Pi.single j 1)
    let Gij : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ Gj y (Pi.single i 1)
    have hGj_cd : ContDiff ℝ 1 Gj :=
      (hFtil_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hGij_cont : Continuous Gij :=
      (hGj_cd.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const
    have hGj_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → Gj y = 0 := fun y ⟨k, hk⟩ ↦ by
      have hev : Ftil =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isOpen_lt continuous_const (continuous_abs.comp (continuous_apply k))).mem_nhds hk)
        fun z hz ↦ hFtil_supp z ⟨k, hz⟩
      simp [Gj, hev.fderiv_eq]
    have hGij_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → Gij y = 0 := fun y ⟨k, hk⟩ ↦ by
      have hev : Gj =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isOpen_lt continuous_const (continuous_abs.comp (continuous_apply k))).mem_nhds hk)
        fun z hz ↦ hGj_supp z ⟨k, hz⟩
      simp [Gij, hev.fderiv_eq]
    refine (tendsto_iSup_multidimLandauConv hM hGij_cont hGij_supp).congr fun n ↦ ?_
    congr 1 with x
    have hQ1 : ∀ z : Fin d → ℝ, (∀ k, |z k| ≤ M + 0 + 1 / 4) →
        MvPolynomial.eval z (MvPolynomial.pderiv j (Pn n)) = multidimLandauConv n R Gj z :=
      fun z hz ↦ eval_pderiv_eq_multidimLandauConv hM hR (hFtil_cd.of_le one_le_two) hFtil_supp n
        (r := 1 / 4) le_rfl
        (fun w _ ↦ eval_multidimLandauPoly hM.le hR n hFtil_cd.continuous hFtil_supp w)
        j (fun k ↦ by linarith [hz k])
    have hev_p2 : MvPolynomial.eval x.val (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n))) =
        multidimLandauConv n R Gij x.val :=
      eval_pderiv_eq_multidimLandauConv hM hR hGj_cd hGj_supp n (r := 0) (by norm_num) hQ1 i
        (fun k ↦ (x.property k).trans_eq (add_zero M).symm)
    have hGij_eq : Gij x.val = fderiv ℝ (fderiv ℝ F) ((WithLp.equiv 2 (Fin d → ℝ)).symm x.val)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      hfderiv2_Ftil x.property i j
    rw [hev_p2, hGij_eq]

end MultidimPolyApprox

/-! ### 2. Smooth bounded-derivative exhaustion of open Euclidean domains -/

section SmoothOpenExhaustion

/-- **Smooth bounded scalar clamp on `[-M, M]`**: for any `M : ℝ`, there exist `ψ : ℝ → ℝ` and
`L > 0` such that `ψ` is globally `C²`, `|ψ u| ≤ L` everywhere, and `ψ u = u`, `deriv ψ u = 1`,
`deriv (deriv ψ) u = 0` for all `|u| ≤ M`. -/
theorem exists_contDiff_clamp (M : ℝ) :
    ∃ (ψ : ℝ → ℝ) (L : ℝ), 0 < L ∧ ContDiff ℝ 2 ψ ∧ (∀ u : ℝ, |ψ u| ≤ L) ∧
      ∀ u : ℝ, |u| ≤ M → ψ u = u ∧ deriv ψ u = 1 ∧ deriv (deriv ψ) u = 0 := by
  classical
  let R0 : ℝ := max M 0
  obtain ⟨χ, hχ_cd, -, hχ_zero, hχ_one⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
      (isClosed_le (continuous_const (y := R0 + 2)) continuous_abs)
      (isClosed_le continuous_abs (continuous_const (y := R0 + 1)))
      (disjoint_left.mpr fun u (hu1 : R0 + 2 ≤ |u|) (hu2 : |u| ≤ R0 + 1) ↦ by linarith)
  let ψ : ℝ → ℝ := fun u ↦ χ u * u
  have hψ_cd : ContDiff ℝ 2 ψ := hχ_cd.mul contDiff_id
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(R0 + 2)) (b := R0 + 2))
    |>.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  refine ⟨ψ, max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left 1 B), hψ_cd, fun u ↦ ?_,
    fun u hu ↦ ?_⟩
  · by_cases hu2 : |u| ≤ R0 + 2
    · simpa only [Real.norm_eq_abs] using (hB u (abs_le.mp hu2)).trans (le_max_right 1 B)
    · have h0 : χ u = 0 := (hχ_zero u).mp (le_of_not_ge hu2)
      simp only [ψ, h0, zero_mul, abs_zero]; exact zero_le_one.trans (le_max_left 1 B)
  · have hopen : IsOpen {v : ℝ | |v| < R0 + 1} := isOpen_lt continuous_abs continuous_const
    have hev_id : ∀ w : ℝ, |w| < R0 + 1 → ψ =ᶠ[𝓝 w] id := fun w hw ↦
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz ↦ by
        change χ z * z = z; rw [(hχ_one z).mp (le_of_lt hz), one_mul]
    have hu_lt : |u| < R0 + 1 := lt_of_le_of_lt (hu.trans (le_max_left M 0)) (by linarith)
    have hev_d1 : deriv ψ =ᶠ[𝓝 u] fun _ : ℝ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hu_lt) fun w hw ↦ by
        rw [(hev_id w hw).deriv_eq, deriv_id]
    exact ⟨(hev_id u hu_lt).self_of_nhds, hev_d1.self_of_nhds,
      by rw [hev_d1.deriv_eq, deriv_const]⟩

/-- **Smooth bounded-derivative open exhaustion on `EuclideanSpace ℝ (Fin d)`**: for any open set
`U` and any `F` that is `C²` on `U`, there exist a monotone sequence of open sets `O n` covering
`U`, globally `C²` functions `Fn n`, and nonnegative bounds `Mn n` bounding `|Fn n|`, all first
partial derivatives, and all second partial derivatives everywhere while agreeing with `F`,
`fderiv ℝ F`, and `fderiv ℝ (fderiv ℝ F)` on `O n`. -/
theorem exists_exhaustion_contDiff_bdd_eqOn_euclidean {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    ∃ (O : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (Fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (Mn : ℕ → ℝ),
      (∀ n, IsOpen (O n)) ∧ Monotone O ∧ (∀ x ∈ U, ∃ n, x ∈ O n) ∧
      ∀ n, 0 ≤ Mn n ∧ ContDiff ℝ 2 (Fn n) ∧
        (∀ x, |Fn n x| ≤ Mn n ∧
          (∀ i, |fderiv ℝ (Fn n) x (EuclideanSpace.single i 1)| ≤ Mn n) ∧
          (∀ i j, |fderiv ℝ (fderiv ℝ (Fn n)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mn n)) ∧
        ∀ x ∈ O n, Fn n x = F x ∧ fderiv ℝ (Fn n) x = fderiv ℝ F x ∧
          fderiv ℝ (fderiv ℝ (Fn n)) x = fderiv ℝ (fderiv ℝ F) x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let O : ℕ → Set E := openExhaustion U
  have hbuild (n : ℕ) : ∃ (g : E → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 2 g ∧
      (∀ x, |g x| ≤ M ∧ (∀ i, |fderiv ℝ g x (EuclideanSpace.single i 1)| ≤ M) ∧
        (∀ i j, |fderiv ℝ (fderiv ℝ g) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M)) ∧
      ∀ x ∈ O n, g x = F x ∧ fderiv ℝ g x = fderiv ℝ F x ∧
        fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ F) x := by
    obtain ⟨W, hW_open, hKW, hW_cl, hW_cpct⟩ := exists_open_between_and_isCompact_closure
      (isCompact_closure_openExhaustion U n) hU (closure_openExhaustion_subset hU n)
    obtain ⟨V, hV_open, hWV, hV_cl, hV_cpct⟩ :=
      exists_open_between_and_isCompact_closure hW_cpct hU hW_cl
    obtain ⟨χ, hχ_smooth, -, hχ0, hχ1⟩ :=
      exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2) hV_open.isClosed_compl
        isClosed_closure (disjoint_compl_left_iff_subset.mpr hWV)
    let g : E → ℝ := fun x ↦ if x ∈ U then χ x * F x else 0
    have hg_z : ∀ x ∉ closure V, g =ᶠ[𝓝 x] 0 := fun x hx ↦
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦ by
        have h0 : χ y = 0 := (hχ0 y).mp fun hyV ↦ hy (subset_closure hyV)
        by_cases hyU : y ∈ U <;> simp [g, hyU, h0]
    have hg_c2 : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hxU : x ∈ U
      · exact ((hχ_smooth.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hxU)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ ite_eq_left_iff.mpr fun h ↦
            absurd hy h)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (hg_z x fun hxV ↦ hxU (hV_cl hxV))
    let Bfn : E → ℝ := fun x ↦
      |g x| + (∑ i : Fin d, |fderiv ℝ g x (EuclideanSpace.single i 1)|) +
        ∑ i : Fin d, ∑ j : Fin d,
          |fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
    have hBfn_cont : Continuous Bfn :=
      ((continuous_abs.comp hg_c2.continuous).add
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_abs.comp
          (((hg_c2.fderiv_right (m := 1) le_rfl).continuous).clm_apply continuous_const))).add
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
          continuous_abs.comp (((((hg_c2.fderiv_right (m := 1) le_rfl).fderiv_right
            (m := 0) le_rfl).continuous).clm_apply continuous_const).clm_apply continuous_const))
    obtain ⟨B, hB⟩ := hV_cpct.exists_bound_of_continuousOn hBfn_cont.continuousOn
    refine ⟨g, max 0 B, le_max_left _ _, hg_c2, fun x ↦ ?_, fun x hxO ↦ ?_⟩
    · by_cases hxV : x ∈ closure V
      · have hBM : Bfn x ≤ max 0 B := (le_abs_self _).trans
          ((by simpa only [Real.norm_eq_abs] using hB x hxV : |Bfn x| ≤ B).trans
            (le_max_right 0 B))
        have hs1_nn : 0 ≤ ∑ i : Fin d, |fderiv ℝ g x (EuclideanSpace.single i 1)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hs2_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
            |fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        refine ⟨by dsimp [Bfn] at hBM; linarith, fun i ↦ ?_, fun i j ↦ ?_⟩
        · have hi := Finset.single_le_sum (fun k _ ↦ abs_nonneg (fderiv ℝ g x
            (EuclideanSpace.single k 1))) (Finset.mem_univ i)
          dsimp [Bfn] at hBM; linarith [abs_nonneg (g x)]
        · have h1 := Finset.single_le_sum (f := fun j' : Fin d ↦
            |fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j' 1)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          have h2 := Finset.single_le_sum (f := fun i' : Fin d ↦ ∑ j' : Fin d,
            |fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i' 1) (EuclideanSpace.single j' 1)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          have hij := h1.trans h2
          dsimp [Bfn] at hBM; linarith [abs_nonneg (g x)]
      · have hfg_z : fderiv ℝ g =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxV) fun y hy ↦ by
            simpa using (hg_z y hy).fderiv_eq
        have hg0 : g x = 0 := (hg_z x hxV).self_of_nhds
        have hg1 : fderiv ℝ g x = 0 := by simpa using (hg_z x hxV).fderiv_eq
        have hg2 : fderiv ℝ (fderiv ℝ g) x = 0 := by simpa using hfg_z.fderiv_eq
        simp [hg0, hg1, hg2]
    · have hevW : ∀ y ∈ W, g =ᶠ[𝓝 y] F := fun y hyW ↦
        Filter.eventually_of_mem (hW_open.mem_nhds hyW) fun z hzW ↦ by
          simp [g, hW_cl (subset_closure hzW), (hχ1 z).mp (subset_closure hzW)]
      have hxW : x ∈ W := hKW (subset_closure hxO)
      have hev1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ F :=
        Filter.eventually_of_mem (hW_open.mem_nhds hxW) fun y hyW ↦ (hevW y hyW).fderiv_eq
      exact ⟨(hevW x hxW).self_of_nhds, (hevW x hxW).fderiv_eq, hev1.fderiv_eq⟩
  choose Fn Mn hMn using hbuild
  exact ⟨O, Fn, Mn, isOpen_openExhaustion U, monotone_openExhaustion U,
    fun x hx ↦ mem_openExhaustion_eventually hU hx, hMn⟩

end SmoothOpenExhaustion

end ProbabilityTheory

end
end
