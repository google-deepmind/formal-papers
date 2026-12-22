module

public import PaperLib.Analysis.ParabolicViscosity.Semijet
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Semijet Calculus for Elliptic and One-Sided Parabolic Viscosity Solutions

Second-order semijet calculus rules for `TauCeti.PDE.ellipticSuperjet`,
`TauCeti.PDE.ellipticSubjet`, `TauCeti.PDE.parabolicSuperjet1`, `TauCeti.PDE.parabolicSubjet1`,
and their sequential closures, reusing `TauCeti.PDE.spatialHessianMatrix` for coordinate Hessians:

1. **Test-function and `C²` Taylor characterizations** for elliptic and single-time parabolic
   superjets and subjets, plus the quadratic-polynomial converse.
2. **Positive scalar multiplication** (`c > 0`) on elliptic and single-time parabolic superjets,
   subjets, and their closures.
3. **Smooth spatial and space-time shift rules** (`u + h`, `u - h`, `u + φ`, `u - φ`) on elliptic
   and single-time parabolic semijets and their closures.
4. **Time-weight product and quotient/inverse rules** (`g(t) * u(x, t)` and `u(x, t) / g(t)`) on
   single-time parabolic semijets and their closures.
5. **Non-vacuity witness** on `ℝ²` (`Fin 2`) exercising the time-weight product and scaling rules.

See `PaperLib.Analysis.ParabolicViscosity.SemijetChainRule` for the monotone `C²` scalar chain
rule and its `Fin 2` non-vacuity witness.

## Main declarations

* `TauCeti.PDE.mem_ellipticSuperjet_of_contDiffAt_isLocalMaxOn_sub`,
  `TauCeti.PDE.mem_parabolicSuperjet1_of_contDiffAt_isLocalMaxOn_sub`.
* `TauCeti.PDE.mem_parabolicSuperjet1_smul_iff`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_smul_iff`.
* `TauCeti.PDE.mem_parabolicSuperjet1_add_iff`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_add_spatial_iff`,
  `TauCeti.PDE.mem_parabolicSubjet1Closure_add_spatial_iff`.
* `TauCeti.PDE.mem_parabolicSuperjet1_mul_time_of_nonneg`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_mul_time_of_nonneg`,
  `TauCeti.PDE.mem_parabolicSubjet1Closure_mul_time_of_nonneg`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_mul_time_iff`,
  `TauCeti.PDE.mem_parabolicSuperjet1_of_mul_time_pos`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_of_mul_time_pos`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_div_time_iff`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped Gradient RealInnerProductSpace Topology

/-! ### Internal helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

private lemma inner_toLp_mulVec (X : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (X *ᵥ v.ofLp), v⟫ = v.ofLp ⬝ᵥ (X *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_eq_dotProduct (p v : EuclideanSpace ℝ ι) : ⟪p, v⟫ = p.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma abs_quad_le (X : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    |v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)| ≤ (∑ i, ∑ j, |X i j|) * ‖v‖ ^ 2 := by
  have hc : ∀ i : ι, |v.ofLp i| ≤ ‖v‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  calc |v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)|
      = |∑ i, ∑ j, X i j * (v.ofLp i * v.ofLp j)| := by
        congr 1; simp only [dotProduct, Matrix.mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i, ∑ j, |X i j * (v.ofLp i * v.ofLp j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |X i j| * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hc i) (hc j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ i, ∑ j, |X i j|) * ‖v‖ ^ 2 := by simp only [← Finset.sum_mul]

omit [Fintype ι] in
private lemma isSymm_smul_iff_of_pos {c : ℝ} (hc : 0 < c) {X : Matrix ι ι ℝ} :
    (c • X).IsSymm ↔ X.IsSymm :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h.smul c⁻¹, fun h ↦ h.smul c⟩

private lemma grad_neg_eq (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ -f y) x = -∇ f x := by
  change ∇ (-f) x = _; simp only [gradient, fderiv_neg, map_neg]

omit [Fintype ι] in
private lemma spatialHessianMatrix_neg_eq [Finite ι] [DecidableEq ι]
    (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    spatialHessianMatrix (fun s y ↦ -φ s y) t x = -spatialHessianMatrix φ t x := by
  have : Fintype ι := Fintype.ofFinite ι
  have hf1 : fderiv ℝ (fun y ↦ -φ t y) = -fderiv ℝ (φ t) := by
    ext z v; exact congrArg (· v) (fderiv_neg (𝕜 := ℝ) (f := φ t) (x := z))
  ext i j; simp only [spatialHessianMatrix_apply, Matrix.neg_apply, hf1, fderiv_neg]; simp

private lemma fderiv_fderiv_eq_quad [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (x₀ v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ f) x₀ v v =
      v.ofLp ⬝ᵥ (spatialHessianMatrix (fun _ ↦ f) 0 x₀ *ᵥ v.ofLp) := by
  have hv : v = ∑ i, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, spatialHessianMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mem_parabolicSuperjet1_iff_nhds {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔ X.IsSymm ∧ ∀ ε > 0,
      ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀),
        u q.1 q.2 ≤ u x₀ t₀ + a * (q.2 - t₀) + ⟪p, q.1 - x₀⟫ +
          (1 / 2 : ℝ) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) +
          ε * (t₀ - q.2 + ‖q.1 - x₀‖ ^ 2) := by
  rw [mem_parabolicSuperjet1_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun q ⟨hqb, hx, ht, htle⟩ ↦ ?_⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx t ht htle hdx hdt ↦ h (a := (x, t)) ⟨?_, hx, ht, htle⟩⟩⟩
  · rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr htle), neg_sub, max_lt_iff] at hqb
    exact h q.1 hx q.2 ht htle hqb.1 hqb.2
  · rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr htle), neg_sub]
    exact max_lt hdx hdt

private lemma mem_ellipticSuperjet_iff_parabolicSuperjet1_const {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      (0, p, X) ∈ parabolicSuperjet1 Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSuperjet_iff, mem_parabolicSuperjet1_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ⟨fun h x hx t ht _ hdx _ ↦ ?_, fun h x hx hdx ↦ ?_⟩
  · rcases ht with rfl; simpa using h x hx hdx
  · simpa using h x hx 0 rfl le_rfl hdx (by linarith)

private lemma mem_ellipticSubjet_iff_parabolicSubjet1_const {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔
      (0, p, X) ∈ parabolicSubjet1 Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSubjet_iff_neg, mem_parabolicSubjet1_iff_neg]
  simpa using mem_ellipticSuperjet_iff_parabolicSuperjet1_const (Ω := Ω) (u := -u) (x₀ := x₀)
    (p := -p) (X := -X)

private lemma mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      (0, p, X) ∈ parabolicSuperjet1Closure Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSuperjetClosure_iff, mem_parabolicSuperjet1Closure_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xSeq, pSeq, XSeq, hxΩ, hjet, hx, hv, hp, hX⟩
    exact ⟨xSeq, fun _ ↦ 0, fun _ ↦ 0, pSeq, XSeq, hxΩ, fun _ ↦ rfl, fun _ ↦ le_rfl,
      fun n ↦ mem_ellipticSuperjet_iff_parabolicSuperjet1_const.mp (hjet n),
      hx, tendsto_const_nhds, hv, tendsto_const_nhds, hp, hX⟩
  · rintro ⟨xSeq, _, _, pSeq, XSeq, hxΩ, ht0, _, hjet, hx, _, hv, _, hp, hX⟩
    exact ⟨xSeq, pSeq, XSeq, hxΩ,
      fun n ↦ mem_ellipticSuperjet_of_mem_parabolicSuperjet1 (ht0 n) (hjet n), hx, hv, hp, hX⟩

private lemma mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      (0, p, X) ∈ parabolicSubjet1Closure Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSubjetClosure_iff_neg, mem_parabolicSubjet1Closure_iff_neg]
  simpa using mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const (Ω := Ω) (u := -u)
    (x₀ := x₀) (p := -p) (X := -X)

private lemma contDiffAt_two_taylor_eps [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ ι, ‖x - x₀‖ < δ →
      |f x - (f x₀ + ⟪∇ f x₀, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (spatialHessianMatrix (fun _ ↦ f) 0 x₀ *ᵥ (x - x₀).ofLp)))|
        ≤ ε * ‖x - x₀‖ ^ 2 := by
  intro ε hε
  have hcont2 : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ f) z) x₀ :=
    (hf.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
  obtain ⟨r, hr, hr_all⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by simp)).and (Metric.tendsto_nhds.mp hcont2.tendsto (2 * ε) (by positivity)))
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  set v := x - x₀; let g : ℝ → ℝ := fun s ↦ f (x₀ + s • v)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, dist (x₀ + s • v) x₀ < r := fun s hs ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt (by rwa [one_mul])
  have hg_cd : ∀ s ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 g s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    exact (hr_all (hseg s hs)).1.comp s (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  obtain ⟨τ, hτ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := (1 : ℝ))
    (x₀ := (0 : ℝ)) (n := 1) zero_ne_one (fun s hs ↦ (hg_cd s hs).contDiffWithinAt)
  rw [uIoo_of_le zero_le_one] at hτ
  have hderiv0 : deriv g 0 = ⟪∇ f x₀, v⟫ := by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have hf0 : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • v) := by
      simpa using (hf.differentiableAt two_ne_zero).hasFDerivAt
    have hd : deriv (f ∘ fun s : ℝ ↦ x₀ + s • v) 0 = fderiv ℝ f x₀ v :=
      (hf0.comp_hasDerivAt 0 hline).deriv
    change deriv (f ∘ fun s : ℝ ↦ x₀ + s • v) 0 = _
    rw [hd, gradient, InnerProductSpace.toDual_symm_apply]
  have htaylor1 : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = f x₀ + ⟪∇ f x₀, v⟫ := by
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ zero_ne_one
      ((hg_cd 0 (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)).of_le
        (by norm_num))]
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, smul_eq_mul, g, hderiv0]
  have hderiv2 : iteratedDeriv 2 g τ = fderiv ℝ (fderiv ℝ f) (x₀ + τ • v) v v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcdτ : ContDiffAt ℝ 2 f (x₀ + τ • v) := (hr_all (hseg τ (Ioo_subset_Icc_self hτ))).1
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add x₀
    have hev : (fun s ↦ fderiv ℝ f (x₀ + s • v) v) =ᶠ[𝓝 τ] deriv g := by
      filter_upwards [hline.continuousAt.tendsto.eventually (hcdτ.eventually (by simp))] with s hs
      have hls : HasDerivAt (fun r : ℝ ↦ x₀ + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x₀
      exact (((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s hls).deriv).symm
    have hf' := ((hcdτ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    simpa using ((hf'.comp_hasDerivAt τ hline).clm_apply
      (hasDerivAt_const τ v)).congr_of_eventuallyEq hev.symm |>.deriv
  have hg1 : g 1 = f x := by simp [g, v]
  rw [hg1, htaylor1, hderiv2] at hrem; norm_num [Nat.factorial] at hrem
  have hdiff2 : f x - (f x₀ + ⟪∇ f x₀, v⟫ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x₀ v v) =
      (1 / 2 : ℝ) * ((fderiv ℝ (fderiv ℝ f) (x₀ + τ • v) - fderiv ℝ (fderiv ℝ f) x₀) v v) := by
    simp only [sub_apply, gradient, InnerProductSpace.toDual_symm_apply] at hrem ⊢; linarith
  have hnorm_sub : ‖fderiv ℝ (fderiv ℝ f) (x₀ + τ • v) - fderiv ℝ (fderiv ℝ f) x₀‖ < 2 * ε := by
    simpa [dist_eq_norm] using (hr_all (hseg τ (Ioo_subset_Icc_self hτ))).2
  rw [← fderiv_fderiv_eq_quad f x₀ v, hdiff2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hbound : |((fderiv ℝ (fderiv ℝ f) (x₀ + τ • v) - fderiv ℝ (fderiv ℝ f) x₀) v) v| ≤
      ‖fderiv ℝ (fderiv ℝ f) (x₀ + τ • v) - fderiv ℝ (fderiv ℝ f) x₀‖ * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq
        (by ring))
  nlinarith [sq_nonneg ‖v‖]

private lemma parabolic_c2_taylor_eps [DecidableEq ι] {φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {t₀ : ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ x t, ‖x - x₀‖ < δ → |t - t₀| < δ →
      |φ x t - (φ x₀ t₀ + deriv (fun s ↦ φ x₀ s) t₀ * (t - t₀) +
        ⟪∇ (fun y ↦ φ y t₀) x₀, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ
          (spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀ *ᵥ (x - x₀).ofLp)))| ≤
        ε * (|t - t₀| + ‖x - x₀‖ ^ 2) := by
  intro ε hε
  obtain ⟨δx, hδx, hxt⟩ := contDiffAt_two_taylor_eps hφ_x ε hε
  obtain ⟨r, hr, hr_all⟩ := Metric.eventually_nhds_iff.mp
    (hφ_t.and (Metric.tendsto_nhds.mp hφ_t_cont.tendsto ε hε))
  refine ⟨min δx r, lt_min hδx hr, fun x t hdx hdt ↦ ?_⟩
  have htime : |φ x t - (φ x t₀ + deriv (fun s ↦ φ x₀ s) t₀ * (t - t₀))| ≤ ε * |t - t₀| := by
    let a := deriv (fun s ↦ φ x₀ s) t₀
    have hp : ∀ s ∈ uIcc t₀ t, dist (x, s) (x₀, t₀) < r := fun s hs ↦ by
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
      exact max_lt (hdx.trans_le (min_le_right _ _))
        ((abs_sub_left_of_mem_uIcc hs).trans_lt (hdt.trans_le (min_le_right _ _)))
    simpa [Real.norm_eq_abs, sub_sub, add_comm] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ φ x s - a * (s - t₀))
        (fun s hs ↦ ((hr_all (hp s hs)).1.hasDerivAt.sub
          (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul a)).hasDerivWithinAt)
        (fun s hs ↦ by simpa [Real.dist_eq, Real.norm_eq_abs] using (hr_all (hp s hs)).2.le)
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
  have hhess : spatialHessianMatrix (fun _ x ↦ φ x t₀) 0 x₀ =
      spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀ := by
    ext i j; simp [spatialHessianMatrix_apply]
  have hsp : |φ x t₀ - (φ x₀ t₀ + ⟪∇ (fun y ↦ φ y t₀) x₀, x - x₀⟫ +
      (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ
        (spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀ *ᵥ (x - x₀).ofLp)))| ≤ ε * ‖x - x₀‖ ^ 2 := by
    simpa only [hhess] using hxt x (hdx.trans_le (min_le_left _ _))
  set Q := φ x₀ t₀ + ⟪∇ (fun y ↦ φ y t₀) x₀, x - x₀⟫ +
    (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ
      (spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀ *ᵥ (x - x₀).ofLp))
  have hsplit : φ x t - (φ x₀ t₀ + deriv (fun s ↦ φ x₀ s) t₀ * (t - t₀) +
      ⟪∇ (fun y ↦ φ y t₀) x₀, x - x₀⟫ +
      (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ
        (spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀ *ᵥ (x - x₀).ofLp))) =
      (φ x t - (φ x t₀ + deriv (fun s ↦ φ x₀ s) t₀ * (t - t₀))) + (φ x t₀ - Q) := by
    dsimp only [Q]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add htime hsp).trans_eq (by ring))

end Helpers

/-! ### 1. Smooth test-function and second-order Taylor characterizations -/

section TestFunctionTaylor

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
variable {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}

/-- **Elliptic test-function superjet criterion**. -/
theorem mem_ellipticSuperjet_of_isLocalMaxOn_sub {u φ : EuclideanSpace ℝ ι → ℝ} (hX : X.IsSymm)
    (hTaylor : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - x₀‖ < δ →
      |φ x - (φ x₀ + ⟪p, x - x₀⟫ +
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (X *ᵥ (x - x₀).ofLp), x - x₀⟫)| ≤ ε * ‖x - x₀‖ ^ 2)
    (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀) :
    (p, X) ∈ ellipticSuperjet Ω u x₀ := by
  rw [mem_ellipticSuperjet_iff]
  refine ⟨hX, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hT⟩ := hTaylor ε hε
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdx ↦ ?_⟩
  have hle_max : u x - φ x ≤ u x₀ - φ x₀ :=
    hloc ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hdx.trans_le (min_le_right _ _), hx⟩
  have hT' := (abs_le.mp (hT x (hdx.trans_le (min_le_left _ _)))).2
  rw [inner_toLp_mulVec] at hT'; linarith

/-- **Elliptic test-function subjet criterion**. -/
theorem mem_ellipticSubjet_of_isLocalMinOn_sub {u φ : EuclideanSpace ℝ ι → ℝ} (hX : X.IsSymm)
    (hTaylor : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - x₀‖ < δ →
      |φ x - (φ x₀ + ⟪p, x - x₀⟫ +
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (X *ᵥ (x - x₀).ofLp), x - x₀⟫)| ≤ ε * ‖x - x₀‖ ^ 2)
    (hmin : IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀) :
    (p, X) ∈ ellipticSubjet Ω u x₀ := by
  rw [mem_ellipticSubjet_iff_neg]
  refine mem_ellipticSuperjet_of_isLocalMaxOn_sub (φ := fun x ↦ -φ x) hX.neg (fun ε hε ↦ ?_) (by
    have h' : (fun x ↦ (-u) x - -φ x) = fun x ↦ -(u x - φ x) := by ext x; simp; ring
    rw [h']; exact IsLocalMinOn.neg hmin)
  obtain ⟨δ, hδ, hT⟩ := hTaylor ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hT' := hT x hx; rw [inner_toLp_mulVec] at hT' ⊢
  simp only [inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
  rw [show -φ x - (-φ x₀ + -⟪p, x - x₀⟫ + (1 / 2 : ℝ) * -((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp))) =
    -(φ x - (φ x₀ + ⟪p, x - x₀⟫ + (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)))) by ring,
    abs_neg]
  exact hT'

/-- **Elliptic `C²` test-function superjet criterion**. -/
theorem mem_ellipticSuperjet_of_contDiffAt_isLocalMaxOn_sub [DecidableEq ι]
    {u φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀) :
    (∇ φ x₀, spatialHessianMatrix (fun _ ↦ φ) 0 x₀) ∈ ellipticSuperjet Ω u x₀ :=
  mem_ellipticSuperjet_of_isLocalMaxOn_sub (spatialHessianMatrix_isSymm (t := 0) hφ)
    (fun ε hε ↦ by
      obtain ⟨δ, hδ, hT⟩ := contDiffAt_two_taylor_eps hφ ε hε
      exact ⟨δ, hδ, fun x hx ↦ by rw [inner_toLp_mulVec]; exact hT x hx⟩) hmax

/-- **Elliptic `C²` test-function subjet criterion**. -/
theorem mem_ellipticSubjet_of_contDiffAt_isLocalMinOn_sub [DecidableEq ι]
    {u φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmin : IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀) :
    (∇ φ x₀, spatialHessianMatrix (fun _ ↦ φ) 0 x₀) ∈ ellipticSubjet Ω u x₀ :=
  mem_ellipticSubjet_of_isLocalMinOn_sub (spatialHessianMatrix_isSymm (t := 0) hφ)
    (fun ε hε ↦ by
      obtain ⟨δ, hδ, hT⟩ := contDiffAt_two_taylor_eps hφ ε hε
      exact ⟨δ, hδ, fun x hx ↦ by rw [inner_toLp_mulVec]; exact hT x hx⟩) hmin

/-- **Quadratic-polynomial converse for elliptic superjets**. -/
theorem exists_quad_ge_of_mem_ellipticSuperjet [DecidableEq ι] {u : EuclideanSpace ℝ ι → ℝ}
    (h : (p, X) ∈ ellipticSuperjet Ω u x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
      u x ≤ u x₀ + ⟪p, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ ((X + (2 * ε) • (1 : Matrix ι ι ℝ)) *ᵥ (x - x₀).ofLp)) := by
  obtain ⟨δ, hδ, hle⟩ := (mem_ellipticSuperjet_iff.mp h).2 ε hε
  refine ⟨δ, hδ, fun x hx hdx ↦ ?_⟩
  have h1 := hle x hx hdx
  have hdiag : (x - x₀).ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ (x - x₀).ofLp) = ‖x - x₀‖ ^ 2 := by
    rw [Matrix.one_mulVec, ← inner_eq_dotProduct, real_inner_self_eq_norm_sq]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hdiag]
  linarith

/-- **Parabolic test-function superjet criterion**. -/
theorem mem_parabolicSuperjet1_of_isLocalMaxOn_sub {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hX : X.IsSymm)
    (hTaylor : ∀ ε > 0, ∃ δ > 0, ∀ x t, ‖x - x₀‖ < δ → |t - t₀| < δ →
      |φ x t - (φ x₀ t₀ + a * (t - t₀) + ⟪p, x - x₀⟫ +
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (X *ᵥ (x - x₀).ofLp), x - x₀⟫)| ≤
        ε * (|t - t₀| + ‖x - x₀‖ ^ 2))
    (hmax : IsLocalMaxOn (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀)) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ := by
  rw [mem_parabolicSuperjet1_iff]
  refine ⟨hX, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hT⟩ := hTaylor ε hε
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx t ht htle hdx hdt ↦ ?_⟩
  have habs : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (sub_nonpos.mpr htle), neg_sub]
  have hmem : (x, t) ∈ Metric.ball (x₀, t₀) δ₂ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq, habs]
    exact max_lt (hdx.trans_le (min_le_right _ _)) (hdt.trans_le (min_le_right _ _))
  have hle_max : u x t - φ x t ≤ u x₀ t₀ - φ x₀ t₀ := hloc ⟨hmem, hx, ht, htle⟩
  have hT' := (abs_le.mp (hT x t (hdx.trans_le (min_le_left _ _))
    (habs ▸ hdt.trans_le (min_le_left _ _)))).2
  rw [inner_toLp_mulVec, habs] at hT'; linarith

/-- **Parabolic test-function subjet criterion**. -/
theorem mem_parabolicSubjet1_of_isLocalMinOn_sub {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hX : X.IsSymm)
    (hTaylor : ∀ ε > 0, ∃ δ > 0, ∀ x t, ‖x - x₀‖ < δ → |t - t₀| < δ →
      |φ x t - (φ x₀ t₀ + a * (t - t₀) + ⟪p, x - x₀⟫ +
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (X *ᵥ (x - x₀).ofLp), x - x₀⟫)| ≤
        ε * (|t - t₀| + ‖x - x₀‖ ^ 2))
    (hmin : IsLocalMinOn (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀)) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ := by
  rw [mem_parabolicSubjet1_iff_neg]
  refine mem_parabolicSuperjet1_of_isLocalMaxOn_sub (φ := fun x t ↦ -φ x t) hX.neg (fun ε hε ↦ ?_)
    (by
      have h' : (fun q : EuclideanSpace ℝ ι × ℝ ↦ -u q.1 q.2 - -φ q.1 q.2) =
          fun q ↦ -(u q.1 q.2 - φ q.1 q.2) := by ext q; ring
      rw [h']; exact IsLocalMinOn.neg hmin)
  obtain ⟨δ, hδ, hT⟩ := hTaylor ε hε
  refine ⟨δ, hδ, fun x t hdx hdt ↦ ?_⟩
  have hT' := hT x t hdx hdt; rw [inner_toLp_mulVec] at hT' ⊢
  simp only [neg_mul, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
  rw [show -φ x t - (-φ x₀ t₀ + -(a * (t - t₀)) + -⟪p, x - x₀⟫ +
      (1 / 2 : ℝ) * -((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp))) =
    -(φ x t - (φ x₀ t₀ + a * (t - t₀) + ⟪p, x - x₀⟫ +
      (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)))) by ring, abs_neg]
  exact hT'

/-- **Parabolic `C²` test-function superjet criterion**. -/
theorem mem_parabolicSuperjet1_of_contDiffAt_isLocalMaxOn_sub [DecidableEq ι]
    {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀)
    (hmax : IsLocalMaxOn (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀)) :
    (deriv (fun s ↦ φ x₀ s) t₀, ∇ (fun y ↦ φ y t₀) x₀,
      spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈ parabolicSuperjet1 Ω I u x₀ t₀ :=
  mem_parabolicSuperjet1_of_isLocalMaxOn_sub (spatialHessianMatrix_isSymm hφ_x) (fun ε hε ↦ by
    obtain ⟨δ, hδ, hT⟩ := parabolic_c2_taylor_eps hφ_t hφ_t_cont hφ_x ε hε
    exact ⟨δ, hδ, fun x t hdx hdt ↦ by rw [inner_toLp_mulVec]; exact hT x t hdx hdt⟩) hmax

/-- **Parabolic `C²` test-function subjet criterion**. -/
theorem mem_parabolicSubjet1_of_contDiffAt_isLocalMinOn_sub [DecidableEq ι]
    {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀)
    (hmin : IsLocalMinOn (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀)) :
    (deriv (fun s ↦ φ x₀ s) t₀, ∇ (fun y ↦ φ y t₀) x₀,
      spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈ parabolicSubjet1 Ω I u x₀ t₀ :=
  mem_parabolicSubjet1_of_isLocalMinOn_sub (spatialHessianMatrix_isSymm hφ_x) (fun ε hε ↦ by
    obtain ⟨δ, hδ, hT⟩ := parabolic_c2_taylor_eps hφ_t hφ_t_cont hφ_x ε hε
    exact ⟨δ, hδ, fun x t hdx hdt ↦ by rw [inner_toLp_mulVec]; exact hT x t hdx hdt⟩) hmin

end TestFunctionTaylor

/-! ### 2. Positive scalar multiplication -/

section PositiveScaling

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
variable {x₀ p : EuclideanSpace ℝ ι} {t₀ a c : ℝ} {X : Matrix ι ι ℝ}

/-- Positive scalar multiplication law for single-time parabolic superjets. -/
theorem mem_parabolicSuperjet1_smul_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ} (hc : 0 < c) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (c * a, c • p, c • X) ∈ parabolicSuperjet1 Ω I (fun x t ↦ c * u x t) x₀ t₀ := by
  rw [mem_parabolicSuperjet1_iff, mem_parabolicSuperjet1_iff]
  refine and_congr (isSymm_smul_iff_of_pos hc).symm ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hle⟩ := h (ε / c) (div_pos hε hc)
    refine ⟨δ, hδ, fun x hx t ht htle hdx hdt ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hle x hx t ht htle hdx hdt) hc.le
    rw [real_inner_smul_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have : c * (ε / c) = ε := mul_div_cancel₀ ε hc.ne'; nlinarith
  · obtain ⟨δ, hδ, hle⟩ := h (c * ε) (mul_pos hc hε)
    refine ⟨δ, hδ, fun x hx t ht htle hdx hdt ↦ ?_⟩
    have hmul := hle x hx t ht htle hdx hdt
    rw [real_inner_smul_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hmul; nlinarith

/-- Positive scalar multiplication law for single-time parabolic subjets. -/
theorem mem_parabolicSubjet1_smul_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ} (hc : 0 < c) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (c * a, c • p, c • X) ∈ parabolicSubjet1 Ω I (fun x t ↦ c * u x t) x₀ t₀ := by
  simpa [mem_parabolicSubjet1_iff_neg, mul_neg, smul_neg,
    show (fun x t ↦ -(c * u x t)) = fun x t ↦ c * (-u x t) by ext x t; ring] using
    mem_parabolicSuperjet1_smul_iff (Ω := Ω) (I := I) (u := fun x t ↦ -u x t)
      (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X) hc

/-- Positive scalar multiplication law for single-time parabolic superjet closures. -/
theorem mem_parabolicSuperjet1Closure_smul_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ} (hc : 0 < c) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      (c * a, c • p, c • X) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ c * u x t) x₀ t₀ := by
  rw [mem_parabolicSuperjet1Closure_iff, mem_parabolicSuperjet1Closure_iff]
  refine and_congr (isSymm_smul_iff_of_pos hc).symm ⟨?_, ?_⟩
  · rintro ⟨x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩
    exact ⟨x, t, fun n ↦ c * aSeq n, fun n ↦ c • pSeq n, fun n ↦ c • XSeq n,
      hxΩ, htI, htle, fun n ↦ (mem_parabolicSuperjet1_smul_iff hc).mp (hjet n),
      hx, ht, hu.const_mul c, ha.const_mul c, hp.const_smul c, hX.const_smul c⟩
  · rintro ⟨x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩
    refine ⟨x, t, fun n ↦ c⁻¹ * aSeq n, fun n ↦ c⁻¹ • pSeq n, fun n ↦ c⁻¹ • XSeq n,
      hxΩ, htI, htle, fun n ↦ ?_, hx, ht,
      by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using hu.const_mul c⁻¹,
      by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using ha.const_mul c⁻¹,
      by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hp.const_smul c⁻¹,
      by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hX.const_smul c⁻¹⟩
    have h' := (mem_parabolicSuperjet1_smul_iff (inv_pos.mpr hc)).mp (hjet n)
    rwa [show (fun y s ↦ c⁻¹ * (c * u y s)) = u by
      ext y s; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]] at h'

/-- Positive scalar multiplication law for single-time parabolic subjet closures. -/
theorem mem_parabolicSubjet1Closure_smul_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ} (hc : 0 < c) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (c * a, c • p, c • X) ∈ parabolicSubjet1Closure Ω I (fun x t ↦ c * u x t) x₀ t₀ := by
  simpa [mem_parabolicSubjet1Closure_iff_neg, mul_neg, smul_neg,
    show (fun x t ↦ -(c * u x t)) = fun x t ↦ c * (-u x t) by ext x t; ring] using
    mem_parabolicSuperjet1Closure_smul_iff (Ω := Ω) (I := I) (u := fun x t ↦ -u x t)
      (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X) hc

/-- Positive scalar multiplication law for elliptic superjets. -/
theorem mem_ellipticSuperjet_smul_iff {u : EuclideanSpace ℝ ι → ℝ} (hc : 0 < c) :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      (c • p, c • X) ∈ ellipticSuperjet Ω (fun x ↦ c * u x) x₀ := by
  rw [mem_ellipticSuperjet_iff_parabolicSuperjet1_const,
    mem_ellipticSuperjet_iff_parabolicSuperjet1_const]
  simpa using mem_parabolicSuperjet1_smul_iff (Ω := Ω) (I := {0}) (u := fun x _ ↦ u x)
    (x₀ := x₀) (t₀ := 0) (a := 0) (p := p) (X := X) hc

/-- Positive scalar multiplication law for elliptic subjets. -/
theorem mem_ellipticSubjet_smul_iff {u : EuclideanSpace ℝ ι → ℝ} (hc : 0 < c) :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔ (c • p, c • X) ∈ ellipticSubjet Ω (fun x ↦ c * u x) x₀ := by
  rw [mem_ellipticSubjet_iff_parabolicSubjet1_const, mem_ellipticSubjet_iff_parabolicSubjet1_const]
  simpa using mem_parabolicSubjet1_smul_iff (Ω := Ω) (I := {0}) (u := fun x _ ↦ u x)
    (x₀ := x₀) (t₀ := 0) (a := 0) (p := p) (X := X) hc

/-- Positive scalar multiplication law for elliptic superjet closures. -/
theorem mem_ellipticSuperjetClosure_smul_iff {u : EuclideanSpace ℝ ι → ℝ} (hc : 0 < c) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      (c • p, c • X) ∈ ellipticSuperjetClosure Ω (fun x ↦ c * u x) x₀ := by
  rw [mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const,
    mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const]
  simpa using mem_parabolicSuperjet1Closure_smul_iff (Ω := Ω) (I := {0}) (u := fun x _ ↦ u x)
    (x₀ := x₀) (t₀ := 0) (a := 0) (p := p) (X := X) hc

/-- Positive scalar multiplication law for elliptic subjet closures. -/
theorem mem_ellipticSubjetClosure_smul_iff {u : EuclideanSpace ℝ ι → ℝ} (hc : 0 < c) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      (c • p, c • X) ∈ ellipticSubjetClosure Ω (fun x ↦ c * u x) x₀ := by
  rw [mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const,
    mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const]
  simpa using mem_parabolicSubjet1Closure_smul_iff (Ω := Ω) (I := {0}) (u := fun x _ ↦ u x)
    (x₀ := x₀) (t₀ := 0) (a := 0) (p := p) (X := X) hc

end PositiveScaling

/-! ### 3. Smooth spatial and space-time shift rules -/

section SmoothShift

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
variable {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}

private lemma mem_parabolicSuperjet1_add_of_taylor {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    {q : EuclideanSpace ℝ ι} {b : ℝ} {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hTaylor : ∀ ε > 0, ∃ δ > 0, ∀ x t, ‖x - x₀‖ < δ → |t - t₀| < δ →
      |φ x t - (φ x₀ t₀ + b * (t - t₀) + ⟪q, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp)))| ≤
        ε * (|t - t₀| + ‖x - x₀‖ ^ 2)) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (a + b, p + q, X + H) ∈ parabolicSuperjet1 Ω I (fun x t ↦ u x t + φ x t) x₀ t₀ := by
  have hsymm : (X + H).IsSymm ↔ X.IsSymm :=
    ⟨fun hXH ↦ by simpa using hXH.sub hH, fun hX ↦ hX.add hH⟩
  rw [mem_parabolicSuperjet1_iff, mem_parabolicSuperjet1_iff]
  refine and_congr hsymm.symm ⟨fun hu ε hε ↦ ?_, fun huφ ε hε ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, hle⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hT⟩ := hTaylor (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx t ht htle hdx hdt ↦ ?_⟩
    have habs : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (sub_nonpos.mpr htle), neg_sub]
    have h1 := hle x hx t ht htle (hdx.trans_le (min_le_left _ _)) (hdt.trans_le (min_le_left _ _))
    have h2 := (abs_le.mp (hT x t (hdx.trans_le (min_le_right _ _))
      (habs ▸ hdt.trans_le (min_le_right _ _)))).2
    rw [habs] at h2; rw [inner_add_left, Matrix.add_mulVec, dotProduct_add]; linarith
  · obtain ⟨δ₁, hδ₁, hle⟩ := huφ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hT⟩ := hTaylor (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx t ht htle hdx hdt ↦ ?_⟩
    have habs : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (sub_nonpos.mpr htle), neg_sub]
    have h1 := hle x hx t ht htle (hdx.trans_le (min_le_left _ _)) (hdt.trans_le (min_le_left _ _))
    have h2 := (abs_le.mp (hT x t (hdx.trans_le (min_le_right _ _))
      (habs ▸ hdt.trans_le (min_le_right _ _)))).1
    rw [habs] at h2; rw [inner_add_left, Matrix.add_mulVec, dotProduct_add] at h1; linarith

omit [Fintype ι] in
private lemma continuousAt_deriv_neg {φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (h : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) (x₀, t₀)) :
    ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ -φ q.1 s) q.2) (x₀, t₀) := by
  rw [show (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ -φ q.1 s) q.2) =
    fun q ↦ -deriv (fun s ↦ φ q.1 s) q.2 by ext q; exact deriv.neg]
  exact h.neg

/-- Smooth space-time shift rule for single-time parabolic superjets (`u + φ`). -/
theorem mem_parabolicSuperjet1_add_iff [DecidableEq ι] {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (a + deriv (fun s ↦ φ x₀ s) t₀, p + ∇ (fun y ↦ φ y t₀) x₀,
        X + spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ u x t + φ x t) x₀ t₀ :=
  mem_parabolicSuperjet1_add_of_taylor (spatialHessianMatrix_isSymm hφ_x)
    (parabolic_c2_taylor_eps hφ_t hφ_t_cont hφ_x)

/-- Smooth space-time shift rule for single-time parabolic subjets (`u + φ`). -/
theorem mem_parabolicSubjet1_add_iff [DecidableEq ι] {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (a + deriv (fun s ↦ φ x₀ s) t₀, p + ∇ (fun y ↦ φ y t₀) x₀,
        X + spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈
        parabolicSubjet1 Ω I (fun x t ↦ u x t + φ x t) x₀ t₀ := by
  have h1 := mem_parabolicSuperjet1_add_iff (Ω := Ω) (I := I) (u := fun x t ↦ -u x t)
    (φ := fun x t ↦ -φ x t) (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X)
    (hφ_t.mono fun _ hq ↦ hq.neg) (continuousAt_deriv_neg hφ_t_cont) hφ_x.neg
  rw [show deriv (fun s ↦ -φ x₀ s) t₀ = -deriv (fun s ↦ φ x₀ s) t₀ from deriv.neg,
    grad_neg_eq, spatialHessianMatrix_neg_eq,
    show (fun x t ↦ -u x t + -φ x t) = fun x t ↦ -(u x t + φ x t) by ext x t; ring] at h1
  simpa [mem_parabolicSubjet1_iff_neg, neg_add_rev, add_comm] using h1

/-- Smooth space-time subtraction rule for single-time parabolic superjets (`u - φ`). -/
theorem mem_parabolicSuperjet1_sub_iff [DecidableEq ι] {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (a - deriv (fun s ↦ φ x₀ s) t₀, p - ∇ (fun y ↦ φ y t₀) x₀,
        X - spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ u x t - φ x t) x₀ t₀ := by
  simpa [show deriv (fun s ↦ -φ x₀ s) t₀ = -deriv (fun s ↦ φ x₀ s) t₀ from deriv.neg,
    grad_neg_eq, spatialHessianMatrix_neg_eq, sub_eq_add_neg] using
    mem_parabolicSuperjet1_add_iff (Ω := Ω) (I := I) (u := u) (φ := fun x t ↦ -φ x t)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X)
      (hφ_t.mono fun _ hq ↦ hq.neg) (continuousAt_deriv_neg hφ_t_cont) hφ_x.neg

/-- Smooth space-time subtraction rule for single-time parabolic subjets (`u - φ`). -/
theorem mem_parabolicSubjet1_sub_iff [DecidableEq ι] {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ_t : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀), DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2)
    (hφ_t_cont : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2)
      (x₀, t₀))
    (hφ_x : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (a - deriv (fun s ↦ φ x₀ s) t₀, p - ∇ (fun y ↦ φ y t₀) x₀,
        X - spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈
        parabolicSubjet1 Ω I (fun x t ↦ u x t - φ x t) x₀ t₀ := by
  simpa [show deriv (fun s ↦ -φ x₀ s) t₀ = -deriv (fun s ↦ φ x₀ s) t₀ from deriv.neg,
    grad_neg_eq, spatialHessianMatrix_neg_eq, sub_eq_add_neg] using
    mem_parabolicSubjet1_add_iff (Ω := Ω) (I := I) (u := u) (φ := fun x t ↦ -φ x t)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X)
      (hφ_t.mono fun _ hq ↦ hq.neg) (continuousAt_deriv_neg hφ_t_cont) hφ_x.neg

private lemma joint_c2_partials [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ ι × ℝ ↦ f q.1 q.2) (x₀, t₀)) :
    (∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝 (x₀, t₀),
      DifferentiableAt ℝ (fun s ↦ f q.1 s) q.2 ∧
      ContinuousAt (fun r : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ f r.1 s) r.2) q ∧
      ContDiffAt ℝ 2 (fun y ↦ f y q.2) q.1) ∧
    ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ f q.1 s) q.2) (x₀, t₀) ∧
    ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ ∇ (fun y ↦ f y q.2) q.1) (x₀, t₀) ∧
    ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ spatialHessianMatrix (fun s y ↦ f y s) q.2 q.1)
      (x₀, t₀) := by
  let F : EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦ f q.1 q.2
  have hF_ev : ∀ᶠ q in 𝓝 (x₀, t₀), ContDiffAt ℝ 2 F q := hf.eventually (by simp)
  have hinl_d : ∀ (y : EuclideanSpace ℝ ι) (t : ℝ),
      HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (z, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ) y :=
    fun y t ↦ (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have hinr_d : ∀ (x : EuclideanSpace ℝ ι) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : EuclideanSpace ℝ ι), (1 : ℝ)) s := fun x s ↦
    hasDerivAt_iff_hasFDerivAt.mpr (by
      have h0 : ContinuousLinearMap.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ ι)
          (ContinuousLinearMap.id ℝ ℝ) =
          ContinuousLinearMap.toSpanSingleton ℝ ((0 : EuclideanSpace ℝ ι), (1 : ℝ)) := by
        ext r <;> simp
      rw [← h0]; exact (hasFDerivAt_const x s).prodMk (hasFDerivAt_id s))
  have hF_d1 : (fun q : EuclideanSpace ℝ ι × ℝ ↦ deriv (fun s ↦ f q.1 s) q.2) =ᶠ[𝓝 (x₀, t₀)]
      fun q ↦ fderiv ℝ F q ((0 : EuclideanSpace ℝ ι), (1 : ℝ)) := by
    filter_upwards [hF_ev] with q hq
    exact ((hq.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt q.2 (hinr_d q.1 q.2)).deriv
  have hF_gx : (fun q : EuclideanSpace ℝ ι × ℝ ↦ ∇ (fun y ↦ f y q.2) q.1) =ᶠ[𝓝 (x₀, t₀)]
      fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ)) := by
    filter_upwards [hF_ev] with q hq
    exact ((hq.differentiableAt two_ne_zero).hasFDerivAt.comp q.1
      (hinl_d q.1 q.2)).hasGradientAt.gradient
  have hF_hx : (fun q : EuclideanSpace ℝ ι × ℝ ↦ spatialHessianMatrix (fun s y ↦ f y s) q.2 q.1)
      =ᶠ[𝓝 (x₀, t₀)] fun q ↦ Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ F) q (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0) := by
    filter_upwards [hF_ev.eventually_nhds] with q hq_nhds
    ext i j; simp only [spatialHessianMatrix_apply, Matrix.of_apply]
    have hslice : (fun y ↦ fderiv ℝ (fun z ↦ f z q.2) y) =ᶠ[𝓝 q.1]
        fun y ↦ (fderiv ℝ F (y, q.2)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hq_nhds]
        with y hy
      exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp y (hinl_d y q.2)).fderiv
    rw [hslice.fderiv_eq]
    have h2 := ((hq_nhds.self_of_nhds.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.comp q.1 (hinl_d q.1 q.2)
    let L := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ)
    have hL : HasFDerivAt (fun y ↦ (fderiv ℝ F (y, q.2)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ))
        (L.comp ((fderiv ℝ (fderiv ℝ F) q).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ))) q.1 :=
      L.hasFDerivAt.comp q.1 h2
    rw [hL.fderiv]; rfl
  let ev01 := ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ ι), (1 : ℝ))
  have hcd1 := (ev01.continuous.continuousAt.comp (hf.continuousAt_fderiv two_ne_zero)).congr
    hF_d1.symm
  have hcgx := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.continuousAt.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ)).continuous.continuousAt.comp
        (hf.continuousAt_fderiv two_ne_zero))).congr hF_gx.symm
  have hchx : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦
      spatialHessianMatrix (fun s y ↦ f y s) q.2 q.1) (x₀, t₀) := by
    have h2 := (hf.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
    exact (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j 1, (0 : ℝ))).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single i 1, (0 : ℝ))).continuous.continuousAt.comp h2)).congr hF_hx.symm
  refine ⟨?_, hcd1, hcgx, hchx⟩
  filter_upwards [hF_ev.eventually_nhds, hF_d1.eventually_nhds] with q hq hq_d1
  have hfq := hq.self_of_nhds
  exact ⟨(hfq.comp q.2 (contDiffAt_const.prodMk contDiffAt_id) :
      ContDiffAt ℝ 2 (fun s ↦ F (q.1, s)) q.2).differentiableAt two_ne_zero,
    (ev01.continuous.continuousAt.comp (hfq.continuousAt_fderiv two_ne_zero)).congr
      (Filter.EventuallyEq.symm hq_d1),
    (hfq.comp q.1 (contDiffAt_id.prodMk contDiffAt_const) :
      ContDiffAt ℝ 2 (fun y ↦ F (y, q.2)) q.1)⟩

/-- Smooth space-time shift rule for single-time parabolic superjet closures when `φ` is jointly
`C²` at `(x₀, t₀)`. -/
theorem mem_parabolicSuperjet1Closure_add_iff [DecidableEq ι] {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ ι × ℝ ↦ φ q.1 q.2) (x₀, t₀)) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      (a + deriv (fun s ↦ φ x₀ s) t₀, p + ∇ (fun y ↦ φ y t₀) x₀,
        X + spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈
        parabolicSuperjet1Closure Ω I (fun x t ↦ u x t + φ x t) x₀ t₀ := by
  have hdir : ∀ (v f : EuclideanSpace ℝ ι → ℝ → ℝ) (b : ℝ) (q : EuclideanSpace ℝ ι)
      (Y : Matrix ι ι ℝ),
      ContDiffAt ℝ 2 (fun r : EuclideanSpace ℝ ι × ℝ ↦ f r.1 r.2) (x₀, t₀) →
      (b, q, Y) ∈ parabolicSuperjet1Closure Ω I v x₀ t₀ →
      (b + deriv (fun s ↦ f x₀ s) t₀, q + ∇ (fun y ↦ f y t₀) x₀,
        Y + spatialHessianMatrix (fun s y ↦ f y s) t₀ x₀) ∈
        parabolicSuperjet1Closure Ω I (fun x t ↦ v x t + f x t) x₀ t₀ := by
    intro v f b q Y hf hmem
    obtain ⟨hpt, hcd1, hcgx, hchx⟩ := joint_c2_partials hf
    obtain ⟨hY, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hv, ha, hp, hX⟩ :=
      mem_parabolicSuperjet1Closure_iff.mp hmem
    have hxt := hx.prodMk_nhds ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hxt.eventually hpt.eventually_nhds)
    let s := tendsto_add_atTop_nat N
    let x' n := xSeq (n + N); let t' n := tSeq (n + N)
    have hfx₀ : ContDiffAt ℝ 2 (fun y ↦ f y t₀) x₀ :=
      hf.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
    refine mem_parabolicSuperjet1Closure_iff.mpr
      ⟨hY.add (spatialHessianMatrix_isSymm hfx₀), x', t',
        fun n ↦ aSeq (n + N) + deriv (fun r ↦ f (x' n) r) (t' n),
        fun n ↦ pSeq (n + N) + ∇ (fun y ↦ f y (t' n)) (x' n),
        fun n ↦ XSeq (n + N) + spatialHessianMatrix (fun r y ↦ f y r) (t' n) (x' n),
        fun n ↦ hxΩ (n + N), fun n ↦ htI (n + N), fun n ↦ htle (n + N), fun n ↦ ?_,
        hx.comp s, ht.comp s, (hv.comp s).add ((hf.continuousAt.tendsto.comp hxt).comp s),
        (ha.comp s).add ((hcd1.tendsto.comp hxt).comp s),
        (hp.comp s).add ((hcgx.tendsto.comp hxt).comp s),
        (hX.comp s).add ((hchx.tendsto.comp hxt).comp s)⟩
    have hnb := hN (n + N) (Nat.le_add_left N n)
    exact (mem_parabolicSuperjet1_add_iff (hnb.mono fun _ h ↦ h.1)
      hnb.self_of_nhds.2.1 hnb.self_of_nhds.2.2).mp (hjet (n + N))
  refine ⟨hdir u φ a p X hφ, fun hmem ↦ ?_⟩
  have hback := hdir (fun x t ↦ u x t + φ x t) (fun x t ↦ -φ x t)
    (a + deriv (fun s ↦ φ x₀ s) t₀) (p + ∇ (fun y ↦ φ y t₀) x₀)
    (X + spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) hφ.neg hmem
  rw [show deriv (fun s ↦ -φ x₀ s) t₀ = -deriv (fun s ↦ φ x₀ s) t₀ from deriv.neg,
    grad_neg_eq, spatialHessianMatrix_neg_eq, add_neg_cancel_right, add_neg_cancel_right,
    add_neg_cancel_right] at hback
  simpa using hback

/-- Smooth space-time shift rule for single-time parabolic subjet closures when `φ` is jointly
`C²` at `(x₀, t₀)`. -/
theorem mem_parabolicSubjet1Closure_add_iff [DecidableEq ι] {u φ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ ι × ℝ ↦ φ q.1 q.2) (x₀, t₀)) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (a + deriv (fun s ↦ φ x₀ s) t₀, p + ∇ (fun y ↦ φ y t₀) x₀,
        X + spatialHessianMatrix (fun s y ↦ φ y s) t₀ x₀) ∈
        parabolicSubjet1Closure Ω I (fun x t ↦ u x t + φ x t) x₀ t₀ := by
  have h1 := mem_parabolicSuperjet1Closure_add_iff (Ω := Ω) (I := I)
    (u := fun x t ↦ -u x t) (φ := fun x t ↦ -φ x t)
    (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X) hφ.neg
  rw [show deriv (fun s ↦ -φ x₀ s) t₀ = -deriv (fun s ↦ φ x₀ s) t₀ from deriv.neg,
    grad_neg_eq, spatialHessianMatrix_neg_eq,
    show (fun x t ↦ -u x t + -φ x t) = fun x t ↦ -(u x t + φ x t) by ext x t; ring] at h1
  simpa [mem_parabolicSubjet1Closure_iff_neg, neg_add_rev, add_comm] using h1

omit [Fintype ι] in
private lemma spatialHessianMatrix_const_time [DecidableEq ι] (h : EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    spatialHessianMatrix (fun _ ↦ h) t x = spatialHessianMatrix (fun _ ↦ h) 0 x := by
  ext i j; simp [spatialHessianMatrix_apply]

/-- Smooth spatial shift rule for single-time parabolic superjets (`u + h`). -/
theorem mem_parabolicSuperjet1_add_spatial_iff [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h x₀) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (a, p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ u x t + h x) x₀ t₀ := by
  simpa [deriv_const, spatialHessianMatrix_const_time] using
    mem_parabolicSuperjet1_add_iff (Ω := Ω) (I := I) (u := u) (φ := fun x _ ↦ h x)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X)
      (Eventually.of_forall fun _ ↦ differentiableAt_const _)
      (by simp only [deriv_const]; exact continuousAt_const) hh

/-- Smooth spatial shift rule for single-time parabolic subjets (`u + h`). -/
theorem mem_parabolicSubjet1_add_spatial_iff [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h x₀) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (a, p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        parabolicSubjet1 Ω I (fun x t ↦ u x t + h x) x₀ t₀ := by
  simpa [deriv_const, spatialHessianMatrix_const_time] using
    mem_parabolicSubjet1_add_iff (Ω := Ω) (I := I) (u := u) (φ := fun x _ ↦ h x)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X)
      (Eventually.of_forall fun _ ↦ differentiableAt_const _)
      (by simp only [deriv_const]; exact continuousAt_const) hh

/-- Smooth spatial subtraction rule for single-time parabolic superjets (`u - h`). -/
theorem mem_parabolicSuperjet1_sub_spatial_iff [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h x₀) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (a, p - ∇ h x₀, X - spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ u x t - h x) x₀ t₀ := by
  simpa [grad_neg_eq, spatialHessianMatrix_neg_eq, sub_eq_add_neg] using
    mem_parabolicSuperjet1_add_spatial_iff (Ω := Ω) (I := I) (u := u) (h := fun x ↦ -h x)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) hh.neg

/-- Smooth spatial subtraction rule for single-time parabolic subjets (`u - h`). -/
theorem mem_parabolicSubjet1_sub_spatial_iff [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h x₀) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (a, p - ∇ h x₀, X - spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        parabolicSubjet1 Ω I (fun x t ↦ u x t - h x) x₀ t₀ := by
  simpa [grad_neg_eq, spatialHessianMatrix_neg_eq, sub_eq_add_neg] using
    mem_parabolicSubjet1_add_spatial_iff (Ω := Ω) (I := I) (u := u) (h := fun x ↦ -h x)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) hh.neg

/-- Smooth spatial shift rule for single-time parabolic superjet closures. -/
theorem mem_parabolicSuperjet1Closure_add_spatial_iff [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h x₀) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      (a, p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        parabolicSuperjet1Closure Ω I (fun x t ↦ u x t + h x) x₀ t₀ := by
  simpa [deriv_const, spatialHessianMatrix_const_time] using
    mem_parabolicSuperjet1Closure_add_iff (Ω := Ω) (I := I) (u := u) (φ := fun x _ ↦ h x)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) (hh.comp (x₀, t₀) contDiffAt_fst)

/-- Smooth spatial shift rule for single-time parabolic subjet closures. -/
theorem mem_parabolicSubjet1Closure_add_spatial_iff [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h x₀) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (a, p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        parabolicSubjet1Closure Ω I (fun x t ↦ u x t + h x) x₀ t₀ := by
  simpa [deriv_const, spatialHessianMatrix_const_time] using
    mem_parabolicSubjet1Closure_add_iff (Ω := Ω) (I := I) (u := u) (φ := fun x _ ↦ h x)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) (hh.comp (x₀, t₀) contDiffAt_fst)

/-- Smooth spatial shift rule for elliptic superjets. -/
theorem mem_ellipticSuperjet_add_iff [DecidableEq ι] {u h : EuclideanSpace ℝ ι → ℝ}
    (hh : ContDiffAt ℝ 2 h x₀) :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      (p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        ellipticSuperjet Ω (fun x ↦ u x + h x) x₀ := by
  rw [mem_ellipticSuperjet_iff_parabolicSuperjet1_const,
    mem_ellipticSuperjet_iff_parabolicSuperjet1_const]
  exact mem_parabolicSuperjet1_add_spatial_iff hh

/-- Smooth spatial shift rule for elliptic subjets. -/
theorem mem_ellipticSubjet_add_iff [DecidableEq ι] {u h : EuclideanSpace ℝ ι → ℝ}
    (hh : ContDiffAt ℝ 2 h x₀) :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔
      (p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        ellipticSubjet Ω (fun x ↦ u x + h x) x₀ := by
  rw [mem_ellipticSubjet_iff_parabolicSubjet1_const, mem_ellipticSubjet_iff_parabolicSubjet1_const]
  exact mem_parabolicSubjet1_add_spatial_iff hh

/-- Smooth spatial shift rule for elliptic superjet closures when `h` is `C²` at `x₀`. -/
theorem mem_ellipticSuperjetClosure_add_iff [DecidableEq ι] {u h : EuclideanSpace ℝ ι → ℝ}
    (hh : ContDiffAt ℝ 2 h x₀) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      (p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        ellipticSuperjetClosure Ω (fun x ↦ u x + h x) x₀ := by
  rw [mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const,
    mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const]
  exact mem_parabolicSuperjet1Closure_add_spatial_iff hh

/-- Smooth spatial shift rule for elliptic subjet closures when `h` is `C²` at `x₀`. -/
theorem mem_ellipticSubjetClosure_add_iff [DecidableEq ι] {u h : EuclideanSpace ℝ ι → ℝ}
    (hh : ContDiffAt ℝ 2 h x₀) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      (p + ∇ h x₀, X + spatialHessianMatrix (fun _ ↦ h) 0 x₀) ∈
        ellipticSubjetClosure Ω (fun x ↦ u x + h x) x₀ := by
  rw [mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const,
    mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const]
  exact mem_parabolicSubjet1Closure_add_spatial_iff hh

end SmoothShift

/-! ### 4. Time-weight product rule and quotient/inverse rule -/

section TimeWeightProduct

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
variable {u : EuclideanSpace ℝ ι → ℝ → ℝ} {g : ℝ → ℝ}
variable {x₀ p : EuclideanSpace ℝ ι} {t₀ a g' : ℝ} {X : Matrix ι ι ℝ}

/-- **Forward time-weight product rule for parabolic superjets**. -/
theorem mem_parabolicSuperjet1_mul_time_of_nonneg
    (hg_nonneg : ∀ᶠ t in 𝓝[I ∩ Iic t₀] t₀, 0 ≤ g t) (hg : HasDerivAt g g' t₀)
    (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) :
    (g t₀ * a + g' * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
      parabolicSuperjet1 Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  rw [mem_parabolicSuperjet1_iff_nhds] at h ⊢
  refine ⟨h.1.smul (g t₀), fun ε hε ↦ ?_⟩
  set M := |g t₀| + 1; set CX := ∑ i, ∑ j, |X i j|; set L := |g'| + 1
  set ε₁ := ε / (5 * M); set ηX := 2 * ε / (5 * (CX + 1)); set ηd := ε / (5 * (|u x₀ t₀| + 1))
  have hCX : 0 ≤ CX := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : 0 < M := by positivity
  have hL : 0 < L := by positivity
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have hsnd : Tendsto Prod.snd (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝[I ∩ Iic t₀] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hq ↦ hq.2)
  have hfst : Tendsto (fun q : EuclideanSpace ℝ ι × ℝ ↦ ‖q.1 - x₀‖)
      (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ ‖q.1 - x₀‖) (x₀, t₀) :=
      ((continuous_fst.sub continuous_const).norm).continuousAt
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω ×ˢ (I ∩ Iic t₀)))
  have hdt0 : Tendsto (fun q : EuclideanSpace ℝ ι × ℝ ↦ t₀ - q.2)
      (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ t₀ - q.2) (x₀, t₀) :=
      (continuous_const.sub continuous_snd).continuousAt
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω ×ˢ (I ∩ Iic t₀)))
  have hg_ev : ∀ᶠ t in 𝓝[I ∩ Iic t₀] t₀,
      0 ≤ g t ∧ g t ≤ M ∧ |g t - g t₀| < ηX ∧
      |g t - g t₀ - (t - t₀) * g'| ≤ ηd * |t - t₀| ∧ |g t - g t₀| ≤ L * |t - t₀| := by
    refine hg_nonneg.and (nhdsWithin_le_nhds ?_)
    filter_upwards [Metric.tendsto_nhds.mp hg.continuousAt.tendsto 1 zero_lt_one,
      Metric.tendsto_nhds.mp hg.continuousAt.tendsto ηX (by positivity),
      hg.isLittleO.bound (c := ηd) (by positivity),
      hg.isLittleO.bound (c := 1) zero_lt_one] with t h1 h2 h3 h4
    simp only [Real.dist_eq, Real.norm_eq_abs, smul_eq_mul] at h1 h2 h3 h4
    refine ⟨by linarith [(abs_lt.mp h1).2, le_abs_self (g t₀)], h2, h3, ?_⟩
    calc |g t - g t₀| = |(g t - g t₀ - (t - t₀) * g') + (t - t₀) * g'| := by ring_nf
      _ ≤ |g t - g t₀ - (t - t₀) * g'| + |(t - t₀) * g'| := abs_add_le _ _
      _ ≤ 1 * |t - t₀| + |t - t₀| * |g'| := by rw [abs_mul]; exact add_le_add h4 le_rfl
      _ = L * |t - t₀| := by ring
  filter_upwards [h.2 ε₁ hε₁, hsnd.eventually hg_ev, self_mem_nhdsWithin,
    hdt0.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (5 * (L * (|a| + 1))) by positivity)),
    hfst.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (5 * (L * (‖p‖ + 1))) by positivity))]
    with q hule ⟨hgt_nn, hgt_M, hg_X, hg_d, hgt_lip⟩ hq hdt_a hdx_p
  have ht_nn : 0 ≤ t₀ - q.2 := sub_nonneg.mpr hq.2.2
  have habs : |q.2 - t₀| = t₀ - q.2 := by rw [abs_of_nonpos (sub_nonpos.mpr hq.2.2), neg_sub]
  rw [habs] at hg_d hgt_lip
  have hmul := mul_le_mul_of_nonneg_left hule hgt_nn
  have ht1 : (g q.2 - g t₀ - g' * (q.2 - t₀)) * u x₀ t₀ ≤ (ε / 5) * (t₀ - q.2) :=
    calc _ ≤ |g q.2 - g t₀ - (q.2 - t₀) * g'| * |u x₀ t₀| := by
          rw [← abs_mul, show (g q.2 - g t₀ - (q.2 - t₀) * g') * u x₀ t₀ =
            (g q.2 - g t₀ - g' * (q.2 - t₀)) * u x₀ t₀ by ring]; exact le_abs_self _
      _ ≤ (ηd * (t₀ - q.2)) * (|u x₀ t₀| + 1) :=
          mul_le_mul hg_d (by linarith) (abs_nonneg _) (by positivity)
      _ = (ε / 5) * (t₀ - q.2) := by
          dsimp only [ηd]; field_simp [show |u x₀ t₀| + 1 ≠ 0 by positivity]
  have ht2 : (g q.2 - g t₀) * (a * (q.2 - t₀)) ≤ (ε / 5) * (t₀ - q.2) :=
    calc _ ≤ |g q.2 - g t₀| * (|a| * (t₀ - q.2)) := by
          rw [← habs, ← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ (L * (t₀ - q.2)) * ((|a| + 1) * (t₀ - q.2)) :=
          mul_le_mul hgt_lip (mul_le_mul_of_nonneg_right (by linarith) ht_nn)
            (by positivity) (by positivity)
      _ = (L * (|a| + 1) * (t₀ - q.2)) * (t₀ - q.2) := by ring
      _ ≤ (L * (|a| + 1) * (ε / (5 * (L * (|a| + 1))))) * (t₀ - q.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_a.le (by positivity)) ht_nn
      _ = (ε / 5) * (t₀ - q.2) := by field_simp [show L * (|a| + 1) ≠ 0 by positivity]
  have ht3 : (g q.2 - g t₀) * ⟪p, q.1 - x₀⟫ ≤ (ε / 5) * (t₀ - q.2) :=
    calc _ ≤ |g q.2 - g t₀| * |⟪p, q.1 - x₀⟫| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (L * (t₀ - q.2)) * ((‖p‖ + 1) * ‖q.1 - x₀‖) :=
          mul_le_mul hgt_lip ((abs_real_inner_le_norm p _).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
            (abs_nonneg _) (by positivity)
      _ = (L * (‖p‖ + 1) * ‖q.1 - x₀‖) * (t₀ - q.2) := by ring
      _ ≤ (L * (‖p‖ + 1) * (ε / (5 * (L * (‖p‖ + 1))))) * (t₀ - q.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_p.le (by positivity)) ht_nn
      _ = (ε / 5) * (t₀ - q.2) := by field_simp [show L * (‖p‖ + 1) ≠ 0 by positivity]
  have ht4 : (1 / 2 : ℝ) * (g q.2 - g t₀) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) ≤
      (ε / 5) * ‖q.1 - x₀‖ ^ 2 :=
    calc _ ≤ |(1 / 2 : ℝ) * (g q.2 - g t₀) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp))| :=
          le_abs_self _
      _ = (1 / 2 : ℝ) * |g q.2 - g t₀| * |(q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * ηX * ((CX + 1) * ‖q.1 - x₀‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_X.le (by norm_num))
            ((abs_quad_le X _).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
            (abs_nonneg _) (by positivity)
      _ = (ε / 5) * ‖q.1 - x₀‖ ^ 2 := by dsimp only [ηX]; field_simp [show CX + 1 ≠ 0 by positivity]
  have ht5 : g q.2 * (ε₁ * (t₀ - q.2 + ‖q.1 - x₀‖ ^ 2)) ≤ (ε / 5) * (t₀ - q.2 + ‖q.1 - x₀‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right hgt_M (mul_nonneg hε₁.le (add_nonneg ht_nn (sq_nonneg _)))).trans_eq
      (by dsimp only [ε₁]; field_simp [hM.ne'])
  rw [real_inner_smul_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsplit : g q.2 * (u x₀ t₀ + a * (q.2 - t₀) + ⟪p, q.1 - x₀⟫ +
      (1 / 2 : ℝ) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) +
      ε₁ * (t₀ - q.2 + ‖q.1 - x₀‖ ^ 2)) =
      g t₀ * u x₀ t₀ + (g t₀ * a + g' * u x₀ t₀) * (q.2 - t₀) + g t₀ * ⟪p, q.1 - x₀⟫ +
      (1 / 2 : ℝ) * (g t₀ * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp))) +
      (g q.2 - g t₀ - g' * (q.2 - t₀)) * u x₀ t₀ + (g q.2 - g t₀) * (a * (q.2 - t₀)) +
      (g q.2 - g t₀) * ⟪p, q.1 - x₀⟫ +
      (1 / 2 : ℝ) * (g q.2 - g t₀) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) +
      g q.2 * (ε₁ * (t₀ - q.2 + ‖q.1 - x₀‖ ^ 2)) := by ring
  have : 0 ≤ (ε / 5) * (t₀ - q.2) + (3 * ε / 5) * ‖q.1 - x₀‖ ^ 2 := by positivity
  linarith

/-- **Forward time-weight product rule for parabolic subjets**. -/
theorem mem_parabolicSubjet1_mul_time_of_nonneg
    (hg_nonneg : ∀ᶠ t in 𝓝[I ∩ Iic t₀] t₀, 0 ≤ g t) (hg : HasDerivAt g g' t₀)
    (h : (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀) :
    (g t₀ * a + g' * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
      parabolicSubjet1 Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  rw [mem_parabolicSubjet1_iff_neg] at h ⊢
  have h1 := mem_parabolicSuperjet1_mul_time_of_nonneg hg_nonneg hg h
  rwa [show (fun x t ↦ g t * (-u x t)) = fun x t ↦ -(g t * u x t) by ext x t; ring,
    show g t₀ * -a + g' * -u x₀ t₀ = -(g t₀ * a + g' * u x₀ t₀) by ring,
    smul_neg, smul_neg] at h1

/-- **Time-weight product rule (`iff`) for single-time parabolic superjets**. -/
theorem mem_parabolicSuperjet1_mul_time_iff (hg_pos : 0 < g t₀) (hg : HasDerivAt g g' t₀) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (g t₀ * a + g' * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  have hg_ev : ∀ᶠ t in 𝓝 t₀, 0 < g t := hg.continuousAt.eventually (Ioi_mem_nhds hg_pos)
  refine ⟨mem_parabolicSuperjet1_mul_time_of_nonneg
    (nhdsWithin_le_nhds (hg_ev.mono fun _ ht ↦ ht.le)) hg, fun h ↦ ?_⟩
  have h1 := mem_parabolicSuperjet1_mul_time_of_nonneg
    (nhdsWithin_le_nhds (hg_ev.mono fun _ ht ↦ (inv_pos.mpr ht).le)) (hg.inv hg_pos.ne') h
  rw [mem_parabolicSuperjet1_iff_nhds] at h1 ⊢
  refine ⟨by simpa [smul_smul, inv_mul_cancel₀ hg_pos.ne'] using h1.1, fun ε hε ↦ ?_⟩
  have hca : (g t₀)⁻¹ * (g t₀ * a + g' * u x₀ t₀) + -g' / g t₀ ^ 2 * (g t₀ * u x₀ t₀) = a := by
    field_simp [hg_pos.ne']; ring
  filter_upwards [h1.2 ε hε,
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hg_ev]
    with q hstep hgt_pos
  rw [← mul_assoc, inv_mul_cancel₀ hgt_pos.ne', one_mul, ← mul_assoc, inv_mul_cancel₀ hg_pos.ne',
    one_mul] at hstep
  simpa only [smul_smul, inv_mul_cancel₀ hg_pos.ne', one_smul, hca] using hstep

/-- **Time-weight product rule (`iff`) for single-time parabolic subjets**. -/
theorem mem_parabolicSubjet1_mul_time_iff (hg_pos : 0 < g t₀) (hg : HasDerivAt g g' t₀) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (g t₀ * a + g' * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
        parabolicSubjet1 Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  have h1 := mem_parabolicSuperjet1_mul_time_iff (Ω := Ω) (I := I) (u := fun x t ↦ -u x t)
    (g := g) (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X) hg_pos hg
  rw [show (fun x t ↦ g t * (-u x t)) = fun x t ↦ -(g t * u x t) by ext x t; ring,
    show g t₀ * -a + g' * -u x₀ t₀ = -(g t₀ * a + g' * u x₀ t₀) by ring,
    smul_neg, smul_neg] at h1
  simpa [mem_parabolicSubjet1_iff_neg] using h1

/-- **Forward time-weight product rule for single-time parabolic superjet closures** (valid even
when `g t₀ = 0`). -/
theorem mem_parabolicSuperjet1Closure_mul_time_of_nonneg
    (hg_nonneg : ∀ᶠ t in 𝓝[I ∩ Iic t₀] t₀, 0 ≤ g t) (hg : ContDiffAt ℝ 1 g t₀)
    (h : (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀) :
    (g t₀ * a + deriv g t₀ * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
      parabolicSuperjet1Closure Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  obtain ⟨hX, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩ :=
    mem_parabolicSuperjet1Closure_iff.mp h
  obtain ⟨r, hr_pos, hr_nn⟩ := Metric.mem_nhdsWithin_iff.mp hg_nonneg
  have hg_ev : ∀ᶠ t in 𝓝 t₀, dist t t₀ < r ∧ ContDiffAt ℝ 1 g t :=
    Eventually.and (Metric.ball_mem_nhds t₀ hr_pos) (hg.eventually (by simp))
  have hdg_cont : ContinuousAt (deriv g) t₀ := (hg.derivWithin (m := 0) (by norm_num)).continuousAt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hg_ev)
  let s := tendsto_add_atTop_nat N
  let x' n := xSeq (n + N); let t' n := tSeq (n + N)
  have hgl := (hg.continuousAt.tendsto.comp ht).comp s
  have hdgl := (hdg_cont.tendsto.comp ht).comp s
  refine mem_parabolicSuperjet1Closure_iff.mpr
    ⟨hX.smul (g t₀), x', t',
      fun n ↦ g (t' n) * aSeq (n + N) + deriv g (t' n) * u (x' n) (t' n),
      fun n ↦ g (t' n) • pSeq (n + N), fun n ↦ g (t' n) • XSeq (n + N),
      fun n ↦ hxΩ (n + N), fun n ↦ htI (n + N), fun n ↦ htle (n + N), fun n ↦ ?_,
      hx.comp s, ht.comp s, hgl.mul (hu.comp s),
      (hgl.mul (ha.comp s)).add (hdgl.mul (hu.comp s)), hgl.smul (hp.comp s),
      hgl.smul (hXlim.comp s)⟩
  have hn := hN (n + N) (Nat.le_add_left N n)
  have hgnn : ∀ᶠ τ in 𝓝[I ∩ Iic (t' n)] (t' n), 0 ≤ g τ := by
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨r - dist (t' n) t₀, sub_pos.mpr hn.1, fun τ ⟨hτb, hτI, hτle⟩ ↦ ?_⟩
    have hτ_ball : τ ∈ Metric.ball t₀ r := by
      rw [Metric.mem_ball] at hτb ⊢
      exact (dist_triangle τ (t' n) t₀).trans_lt (by linarith)
    exact hr_nn ⟨hτ_ball, hτI, hτle.trans (htle (n + N))⟩
  exact mem_parabolicSuperjet1_mul_time_of_nonneg hgnn
    (hn.2.differentiableAt one_ne_zero).hasDerivAt (hjet (n + N))

/-- **Forward time-weight product rule for single-time parabolic subjet closures** (valid even
when `g t₀ = 0`). -/
theorem mem_parabolicSubjet1Closure_mul_time_of_nonneg
    (hg_nonneg : ∀ᶠ t in 𝓝[I ∩ Iic t₀] t₀, 0 ≤ g t) (hg : ContDiffAt ℝ 1 g t₀)
    (h : (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀) :
    (g t₀ * a + deriv g t₀ * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
      parabolicSubjet1Closure Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  rw [mem_parabolicSubjet1Closure_iff_neg] at h ⊢
  have h1 := mem_parabolicSuperjet1Closure_mul_time_of_nonneg hg_nonneg hg h
  rwa [show (fun x t ↦ g t * (-u x t)) = fun x t ↦ -(g t * u x t) by ext x t; ring,
    show g t₀ * -a + deriv g t₀ * -u x₀ t₀ = -(g t₀ * a + deriv g t₀ * u x₀ t₀) by ring,
    smul_neg, smul_neg] at h1

/-- **Time-weight product rule (`iff`) for single-time parabolic superjet closures**. -/
theorem mem_parabolicSuperjet1Closure_mul_time_iff (hg_pos : 0 < g t₀)
    (hg : ContDiffAt ℝ 1 g t₀) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      (g t₀ * a + deriv g t₀ * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
        parabolicSuperjet1Closure Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  have hg_ev : ∀ᶠ t in 𝓝 t₀, 0 < g t ∧ ContDiffAt ℝ 1 g t :=
    (hg.continuousAt.eventually (Ioi_mem_nhds hg_pos)).and (hg.eventually (by simp))
  have hdg_cont : ContinuousAt (deriv g) t₀ := (hg.derivWithin (m := 0) (by norm_num)).continuousAt
  constructor
  · intro hmem
    obtain ⟨hX, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩ :=
      mem_parabolicSuperjet1Closure_iff.mp hmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hg_ev)
    let s := tendsto_add_atTop_nat N
    let x' n := xSeq (n + N); let t' n := tSeq (n + N)
    have hgl := (hg.continuousAt.tendsto.comp ht).comp s
    have hdgl := (hdg_cont.tendsto.comp ht).comp s
    exact mem_parabolicSuperjet1Closure_iff.mpr
      ⟨hX.smul (g t₀), x', t',
        fun n ↦ g (t' n) * aSeq (n + N) + deriv g (t' n) * u (x' n) (t' n),
        fun n ↦ g (t' n) • pSeq (n + N), fun n ↦ g (t' n) • XSeq (n + N),
        fun n ↦ hxΩ (n + N), fun n ↦ htI (n + N), fun n ↦ htle (n + N),
        fun n ↦ (mem_parabolicSuperjet1_mul_time_iff (hN (n + N) (Nat.le_add_left N n)).1
          ((hN (n + N) (Nat.le_add_left N n)).2.differentiableAt one_ne_zero).hasDerivAt).mp
            (hjet (n + N)),
        hx.comp s, ht.comp s, hgl.mul (hu.comp s),
        (hgl.mul (ha.comp s)).add (hdgl.mul (hu.comp s)), hgl.smul (hp.comp s),
        hgl.smul (hXlim.comp s)⟩
  · intro hmem
    obtain ⟨hX, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hgu, ha, hp, hXlim⟩ :=
      mem_parabolicSuperjet1Closure_iff.mp hmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hg_ev)
    let s := tendsto_add_atTop_nat N
    let x' n := xSeq (n + N); let t' n := tSeq (n + N)
    have hgl := (hg.continuousAt.tendsto.comp ht).comp s
    have hginv := hgl.inv₀ hg_pos.ne'
    have hdgl := (hdg_cont.tendsto.comp ht).comp s
    have hu_lim : Tendsto (fun n ↦ u (x' n) (t' n)) atTop (𝓝 (u x₀ t₀)) := by
      have h1 := hginv.mul (hgu.comp s)
      rw [← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul] at h1
      exact h1.congr fun n ↦ by
        simp only [Function.comp_apply, x', t']
        rw [← mul_assoc, inv_mul_cancel₀ (hN (n + N) (Nat.le_add_left N n)).1.ne', one_mul]
    have ha_lim : Tendsto (fun n ↦ (aSeq (n + N) - deriv g (t' n) * u (x' n) (t' n)) / g (t' n))
        atTop (𝓝 a) := by
      have h1 := ((ha.comp s).sub (hdgl.mul hu_lim)).div hgl hg_pos.ne'
      rwa [show (g t₀ * a + deriv g t₀ * u x₀ t₀ - deriv g t₀ * u x₀ t₀) / g t₀ = a by
        field_simp [hg_pos.ne']; ring] at h1
    refine mem_parabolicSuperjet1Closure_iff.mpr
      ⟨(isSymm_smul_iff_of_pos hg_pos).mp hX, x', t',
        fun n ↦ (aSeq (n + N) - deriv g (t' n) * u (x' n) (t' n)) / g (t' n),
        fun n ↦ (g (t' n))⁻¹ • pSeq (n + N), fun n ↦ (g (t' n))⁻¹ • XSeq (n + N),
        fun n ↦ hxΩ (n + N), fun n ↦ htI (n + N), fun n ↦ htle (n + N), fun n ↦ ?_,
        hx.comp s, ht.comp s, hu_lim, ha_lim,
        by simpa [smul_smul, inv_mul_cancel₀ hg_pos.ne'] using hginv.smul (hp.comp s),
        by simpa [smul_smul, inv_mul_cancel₀ hg_pos.ne'] using hginv.smul (hXlim.comp s)⟩
    have hn := hN (n + N) (Nat.le_add_left N n)
    have hgne : g (t' n) ≠ 0 := hn.1.ne'
    rw [mem_parabolicSuperjet1_mul_time_iff hn.1 (hn.2.differentiableAt one_ne_zero).hasDerivAt]
    have ha_eq : g (t' n) * ((aSeq (n + N) - deriv g (t' n) * u (x' n) (t' n)) / g (t' n)) +
        deriv g (t' n) * u (x' n) (t' n) = aSeq (n + N) := by
      field_simp [hgne]; ring
    simpa [x', t', ha_eq, smul_smul, mul_inv_cancel₀ hgne] using hjet (n + N)

/-- **Time-weight product rule (`iff`) for single-time parabolic subjet closures**. -/
theorem mem_parabolicSubjet1Closure_mul_time_iff (hg_pos : 0 < g t₀) (hg : ContDiffAt ℝ 1 g t₀) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (g t₀ * a + deriv g t₀ * u x₀ t₀, g t₀ • p, g t₀ • X) ∈
        parabolicSubjet1Closure Ω I (fun x t ↦ g t * u x t) x₀ t₀ := by
  have h1 := mem_parabolicSuperjet1Closure_mul_time_iff (Ω := Ω) (I := I)
    (u := fun x t ↦ -u x t) (g := g) (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X) hg_pos hg
  rw [show (fun x t ↦ g t * (-u x t)) = fun x t ↦ -(g t * u x t) by ext x t; ring,
    show g t₀ * -a + deriv g t₀ * -u x₀ t₀ = -(g t₀ * a + deriv g t₀ * u x₀ t₀) by ring,
    smul_neg, smul_neg] at h1
  simpa [mem_parabolicSubjet1Closure_iff_neg] using h1

/-- **Positive-weight division recovery for single-time parabolic superjets**. -/
theorem mem_parabolicSuperjet1_of_mul_time_pos (hg_pos : 0 < g t₀) (hg : HasDerivAt g g' t₀)
    (h : (a, p, X) ∈ parabolicSuperjet1 Ω I (fun x t ↦ g t * u x t) x₀ t₀) :
    (a / g t₀ - u x₀ t₀ * (g' / g t₀), (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
      parabolicSuperjet1 Ω I u x₀ t₀ := by
  rw [mem_parabolicSuperjet1_mul_time_iff hg_pos hg]
  have ha_eq : g t₀ * (a / g t₀ - u x₀ t₀ * (g' / g t₀)) + g' * u x₀ t₀ = a := by
    field_simp [hg_pos.ne']; ring
  simpa [ha_eq, smul_smul, mul_inv_cancel₀ hg_pos.ne'] using h

/-- **Positive-weight division recovery for single-time parabolic subjets**. -/
theorem mem_parabolicSubjet1_of_mul_time_pos (hg_pos : 0 < g t₀) (hg : HasDerivAt g g' t₀)
    (h : (a, p, X) ∈ parabolicSubjet1 Ω I (fun x t ↦ g t * u x t) x₀ t₀) :
    (a / g t₀ - u x₀ t₀ * (g' / g t₀), (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
      parabolicSubjet1 Ω I u x₀ t₀ := by
  rw [mem_parabolicSubjet1_mul_time_iff hg_pos hg]
  have ha_eq : g t₀ * (a / g t₀ - u x₀ t₀ * (g' / g t₀)) + g' * u x₀ t₀ = a := by
    field_simp [hg_pos.ne']; ring
  simpa [ha_eq, smul_smul, mul_inv_cancel₀ hg_pos.ne'] using h

/-- **Positive-weight division recovery for single-time parabolic superjet closures**. -/
theorem mem_parabolicSuperjet1Closure_of_mul_time_pos (hg_pos : 0 < g t₀)
    (hg : ContDiffAt ℝ 1 g t₀)
    (h : (a, p, X) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ g t * u x t) x₀ t₀) :
    (a / g t₀ - u x₀ t₀ * (deriv g t₀ / g t₀), (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
      parabolicSuperjet1Closure Ω I u x₀ t₀ := by
  rw [mem_parabolicSuperjet1Closure_mul_time_iff hg_pos hg]
  have ha_eq : g t₀ * (a / g t₀ - u x₀ t₀ * (deriv g t₀ / g t₀)) + deriv g t₀ * u x₀ t₀ = a := by
    field_simp [hg_pos.ne']; ring
  simpa [ha_eq, smul_smul, mul_inv_cancel₀ hg_pos.ne'] using h

/-- **Positive-weight division recovery for single-time parabolic subjet closures**. -/
theorem mem_parabolicSubjet1Closure_of_mul_time_pos (hg_pos : 0 < g t₀)
    (hg : ContDiffAt ℝ 1 g t₀)
    (h : (a, p, X) ∈ parabolicSubjet1Closure Ω I (fun x t ↦ g t * u x t) x₀ t₀) :
    (a / g t₀ - u x₀ t₀ * (deriv g t₀ / g t₀), (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
      parabolicSubjet1Closure Ω I u x₀ t₀ := by
  rw [mem_parabolicSubjet1Closure_mul_time_iff hg_pos hg]
  have ha_eq : g t₀ * (a / g t₀ - u x₀ t₀ * (deriv g t₀ / g t₀)) + deriv g t₀ * u x₀ t₀ = a := by
    field_simp [hg_pos.ne']; ring
  simpa [ha_eq, smul_smul, mul_inv_cancel₀ hg_pos.ne'] using h

/-- **Time-weight quotient/inverse rule (`iff`) for single-time parabolic superjets**. -/
theorem mem_parabolicSuperjet1_div_time_iff (hg_pos : 0 < g t₀) (hg : HasDerivAt g g' t₀) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      ((a * g t₀ - g' * u x₀ t₀) / g t₀ ^ 2, (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ u x t / g t) x₀ t₀ := by
  simpa [show (fun x t ↦ (g t)⁻¹ * u x t) = fun x t ↦ u x t / g t by ext x t; rw [div_eq_inv_mul],
    show (g t₀)⁻¹ * a + -g' / g t₀ ^ 2 * u x₀ t₀ = (a * g t₀ - g' * u x₀ t₀) / g t₀ ^ 2 by
      field_simp [hg_pos.ne']; ring] using
    mem_parabolicSuperjet1_mul_time_iff (Ω := Ω) (I := I) (u := u) (g := fun t ↦ (g t)⁻¹)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) (inv_pos.mpr hg_pos) (hg.inv hg_pos.ne')

/-- **Time-weight quotient/inverse rule (`iff`) for single-time parabolic subjets**. -/
theorem mem_parabolicSubjet1_div_time_iff (hg_pos : 0 < g t₀) (hg : HasDerivAt g g' t₀) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      ((a * g t₀ - g' * u x₀ t₀) / g t₀ ^ 2, (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
        parabolicSubjet1 Ω I (fun x t ↦ u x t / g t) x₀ t₀ := by
  simpa [show (fun x t ↦ (g t)⁻¹ * u x t) = fun x t ↦ u x t / g t by ext x t; rw [div_eq_inv_mul],
    show (g t₀)⁻¹ * a + -g' / g t₀ ^ 2 * u x₀ t₀ = (a * g t₀ - g' * u x₀ t₀) / g t₀ ^ 2 by
      field_simp [hg_pos.ne']; ring] using
    mem_parabolicSubjet1_mul_time_iff (Ω := Ω) (I := I) (u := u) (g := fun t ↦ (g t)⁻¹)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) (inv_pos.mpr hg_pos) (hg.inv hg_pos.ne')

/-- **Time-weight quotient/inverse rule (`iff`) for single-time parabolic superjet closures**. -/
theorem mem_parabolicSuperjet1Closure_div_time_iff (hg_pos : 0 < g t₀) (hg : ContDiffAt ℝ 1 g t₀) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      ((a * g t₀ - deriv g t₀ * u x₀ t₀) / g t₀ ^ 2, (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
        parabolicSuperjet1Closure Ω I (fun x t ↦ u x t / g t) x₀ t₀ := by
  have hd : deriv (fun t ↦ (g t)⁻¹) t₀ = -deriv g t₀ / g t₀ ^ 2 :=
    ((hg.differentiableAt one_ne_zero).hasDerivAt.inv hg_pos.ne').deriv
  simpa [show (fun x t ↦ (g t)⁻¹ * u x t) = fun x t ↦ u x t / g t by ext x t; rw [div_eq_inv_mul],
    hd, show (g t₀)⁻¹ * a + (-deriv g t₀ / g t₀ ^ 2) * u x₀ t₀ =
      (a * g t₀ - deriv g t₀ * u x₀ t₀) / g t₀ ^ 2 by field_simp [hg_pos.ne']; ring] using
    mem_parabolicSuperjet1Closure_mul_time_iff (Ω := Ω) (I := I) (u := u) (g := fun t ↦ (g t)⁻¹)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) (inv_pos.mpr hg_pos) (hg.inv hg_pos.ne')

/-- **Time-weight quotient/inverse rule (`iff`) for single-time parabolic subjet closures**. -/
theorem mem_parabolicSubjet1Closure_div_time_iff (hg_pos : 0 < g t₀) (hg : ContDiffAt ℝ 1 g t₀) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      ((a * g t₀ - deriv g t₀ * u x₀ t₀) / g t₀ ^ 2, (g t₀)⁻¹ • p, (g t₀)⁻¹ • X) ∈
        parabolicSubjet1Closure Ω I (fun x t ↦ u x t / g t) x₀ t₀ := by
  have hd : deriv (fun t ↦ (g t)⁻¹) t₀ = -deriv g t₀ / g t₀ ^ 2 :=
    ((hg.differentiableAt one_ne_zero).hasDerivAt.inv hg_pos.ne').deriv
  simpa [show (fun x t ↦ (g t)⁻¹ * u x t) = fun x t ↦ u x t / g t by ext x t; rw [div_eq_inv_mul],
    hd, show (g t₀)⁻¹ * a + (-deriv g t₀ / g t₀ ^ 2) * u x₀ t₀ =
      (a * g t₀ - deriv g t₀ * u x₀ t₀) / g t₀ ^ 2 by field_simp [hg_pos.ne']; ring] using
    mem_parabolicSubjet1Closure_mul_time_iff (Ω := Ω) (I := I) (u := u) (g := fun t ↦ (g t)⁻¹)
      (x₀ := x₀) (t₀ := t₀) (a := a) (p := p) (X := X) (inv_pos.mpr hg_pos) (hg.inv hg_pos.ne')

end TimeWeightProduct

/-! ### 5. Non-vacuity witnesses on `ℝ²` -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness exercising the time-weight product rule (with
`g(t) = 1 + t`) and positive scaling on `u(x, t) = t + ⟪e₀, x⟫`. -/
theorem semijetCalculus_product_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ t + ⟪e₀, x⟫
    (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet1 Set.univ Set.univ (fun x t ↦ (1 + t) * u x t) 0 0 ∧
    (2, (2 : ℝ) • e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSubjet1 Set.univ Set.univ (fun x t ↦ 2 * u x t) 0 0 := by
  intro e₀ u
  have hsup : (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet1 Set.univ Set.univ u 0 0 := by
    rw [mem_parabolicSuperjet1_iff]
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ⟨1, one_pos, fun x _ t _ ht _ _ ↦ ?_⟩⟩
    have h0 : 0 ≤ ε * ((0 - t) + ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    simpa [u] using add_le_add_left h0 (t + ⟪e₀, x⟫)
  have hsub : (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSubjet1 Set.univ Set.univ u 0 0 := by
    rw [mem_parabolicSubjet1_iff_neg, mem_parabolicSuperjet1_iff]
    refine ⟨by simp [Matrix.IsSymm], fun ε hε ↦ ⟨1, one_pos, fun x _ t _ ht _ _ ↦ ?_⟩⟩
    have h0 : 0 ≤ ε * ((0 - t) + ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    simpa [u, neg_add_rev, add_comm, add_left_comm] using add_le_add_left h0 (-(t + ⟪e₀, x⟫))
  have hg : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hprod := (mem_parabolicSuperjet1_mul_time_iff (g := fun t ↦ 1 + t) (by norm_num) hg).mp hsup
  have hsc := (mem_parabolicSubjet1_smul_iff (c := (2 : ℝ)) (by norm_num)).mp hsub
  have hu0 : u 0 0 = 0 := by simp [u]
  exact ⟨by simpa [hu0] using hprod, by simpa using hsc⟩

/-- Concrete `Fin 2` non-vacuity witness exercising
`mem_parabolicSuperjet1Closure_mul_time_of_nonneg` at a boundary time `t₀ = 0` where the weight
`g(t) = -t` vanishes (`g 0 = 0`, `0 ≤ g t` on `Iic 0`). -/
theorem semijetCalculus_closure_vanishing_weight_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ 1 + t + ⟪e₀, x⟫
    ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet1Closure Set.univ (Set.Iic 0) (fun x t ↦ (-t) * u x t) 0 0 := by
  intro e₀ u
  have hsup : (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet1 Set.univ Set.univ (fun x t ↦ t + ⟪e₀, x⟫) 0 0 := by
    rw [mem_parabolicSuperjet1_iff]
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ⟨1, one_pos, fun x _ t _ ht _ _ ↦ ?_⟩⟩
    have h0 : 0 ≤ ε * ((0 - t) + ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    simpa using add_le_add_left h0 (t + ⟪e₀, x⟫)
  have hsup_u : (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet1 Set.univ (Set.Iic 0) u 0 0 := by
    have hshift : (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        parabolicSuperjet1 Set.univ Set.univ u 0 0 := by
      have hu_eq : u = fun x t ↦ (t + ⟪e₀, x⟫) + 1 := by ext x t; simp [u]; ring
      rw [hu_eq, parabolicSuperjet1_add_const]
      exact hsup
    exact parabolicSuperjet1_mono Subset.rfl (subset_univ _) u 0 0 hshift
  have hcl_u := mem_parabolicSuperjet1Closure_of_mem trivial (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hsup_u
  have hg_nn : ∀ᶠ t in 𝓝[Set.Iic 0 ∩ Set.Iic 0] (0 : ℝ), 0 ≤ -t :=
    eventually_nhdsWithin_of_forall fun t ht ↦ neg_nonneg.mpr ht.2
  have hg_cd : ContDiffAt ℝ 1 (fun t : ℝ ↦ -t) 0 := contDiffAt_id.neg
  have hg_deriv : deriv (fun t : ℝ ↦ -t) 0 = -1 := by
    simp
  have hprod := mem_parabolicSuperjet1Closure_mul_time_of_nonneg hg_nn hg_cd hcl_u
  have hu0 : u 0 0 = 1 := by simp [u]
  simpa [hg_deriv, hu0] using hprod

end Witnesses

end TauCeti.PDE
