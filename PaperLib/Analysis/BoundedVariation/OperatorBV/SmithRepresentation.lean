/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import PaperLib.Analysis.OperatorBV.OperatorSobolev
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.CEllipticIdentity
import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithAveraging
import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithTaylor
import PaperLib.Analysis.BoundedVariation.OperatorBV.StarShapedCover
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Smith Integral Representation and $L^p$ Korn Embedding on Star-Shaped Domains

Establishes the Smith integral representation formula for smooth compactly supported vector fields
under a first-order $\mathbb{C}$-elliptic operator $\mathbb{A}$ on a bounded open set
$U \subset \mathbb{R}^d$ star-shaped with respect to an open ball, derives the smooth a priori
$L^p(U)$ gradient bound ($1 < p < \infty$), and passes to the full space $W^{\mathbb{A}, p}(U)$ by
smooth density and completeness of $W^{1, p}(U)$. All proofs rely only on standard Lean axioms.

## Main declarations

* `PaperLib.OperatorBV.exists_smooth_korn_eLpNorm_le`: smooth a priori $L^p(U)$ partial-derivative
  bound for $v \in C_c^\infty(\mathbb{R}^d; V)$ on a bounded star-shaped open set $U \subset
  \mathbb{R}^d$ when $\mathbb{A}$ is $\mathbb{C}$-elliptic and $1 < p < \infty$.
* `PaperLib.OperatorBV.wap_korn_embedding_starShaped`: Korn-type embedding of $W^{\mathbb{A}, p}(U)$
  into coordinatewise $W^{1, p}(U)$ on bounded star-shaped domains for $1 < p < \infty$.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open OperatorBV

namespace PaperLib.OperatorBV

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Interval LineDeriv NNReal Real
  RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma contDiff_finset_prod_real {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ (1 : ℝ)))
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_lineDeriv_dir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    Continuous (fun x ↦ lineDeriv ℝ f x v) := by
  have heq : (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v :=
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]; exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

section LocalHelpers

private lemma eLpNorm_finset_sum_le {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) (f : ι → α → E) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ by simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

private lemma eLpNorm_lineDeriv_finset_sum_le {ι : Type*} {d : ℕ} {μ : Measure (Euc d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Finset ι) (f : ι → Euc d → ℝ) (e : Euc d) (c : ι → ℝ)
    (R : ℝ≥0∞) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hbd : ∀ i ∈ s, eLpNorm (fun x ↦ lineDeriv ℝ (f i) x e) p μ ≤ ENNReal.ofReal (c i) * R) :
    eLpNorm (fun x ↦ lineDeriv ℝ (fun z ↦ ∑ i ∈ s, f i z) x e) p μ ≤
      ENNReal.ofReal (∑ i ∈ s, c i) * R := by
  have hld : (fun x ↦ lineDeriv ℝ (fun z ↦ ∑ i ∈ s, f i z) x e) =
      fun x ↦ ∑ i ∈ s, lineDeriv ℝ (f i) x e := funext fun x ↦ by
    have hfd : HasFDerivAt (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
      HasFDerivAt.fun_sum fun i hi ↦ ((hf i hi).differentiable (by simp) x).hasFDerivAt
    rw [(hfd.hasLineDerivAt e).lineDeriv, sum_apply]
    exact Finset.sum_congr rfl fun i hi ↦
      ((hf i hi).differentiable (by simp) x).lineDeriv_eq_fderiv.symm
  rw [hld]
  refine (eLpNorm_finset_sum_le Fact.out s _).trans ((Finset.sum_le_sum hbd).trans_eq ?_)
  rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg hc]

private lemma intervalIntegrable_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {μ : Measure ℝ} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) μ a b := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact IntervalIntegrable.zero
  | insert x s hx ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t :=
      funext fun t ↦ Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end LocalHelpers

/-! ### 3. Smith integral representation and smooth a priori $L^p$ estimate -/

section SmoothEstimate

/-- **Smooth a priori $L^p$ Korn estimate on bounded star-shaped domains.**
For a $\mathbb{C}$-elliptic first-order operator `A` on $\mathbb{R}^d$ ($d > 0$), a bounded open
set $U \subset \mathbb{R}^d$ star-shaped with respect to an open ball, and $1 < p < \infty$, every
coordinate partial derivative of $v \in C_c^\infty(\mathbb{R}^d; V)$ is controlled in $L^p(U)$ by
$\|v\|_{L^p(U)} + \|\mathbb{A} v\|_{L^p(U)}$. -/
theorem exists_smooth_korn_eLpNorm_le {d : ℕ} (hd : 0 < d) {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ v → HasCompactSupport v →
        ∀ (k : Fin (Module.finrank ℝ V)) (j : Fin d),
          eLpNorm (fun x ↦ lineDeriv ℝ (fun z ↦ ⟪stdOrthonormalBasis ℝ V k, v z⟫_ℝ) x
            (EuclideanSpace.single j (1 : ℝ))) p
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
            ENNReal.ofReal C *
              (eLpNorm v p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) +
                eLpNorm (firstOrderApply A v) p
                  (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) := by
  classical
  set d' := Module.finrank ℝ (Euc d); set bE := stdOrthonormalBasis ℝ (Euc d)
  set bV := stdOrthonormalBasis ℝ V; set bW := stdOrthonormalBasis ℝ W
  obtain ⟨L, C_ell, hL1, hC_ell⟩ := IsCEllipticSymbol.exists_homogeneous_deriv_identity hA
  have hr₀ : 0 < r₀ := hstar.pos
  let bump : ContDiffBump x₀ := ⟨r₀ / 3, 2 * r₀ / 3, by linarith, by linarith⟩
  let φ : Euc d → ℝ := bump.normed volume
  have hφ_cd : ContDiff ℝ ∞ φ := bump.contDiff_normed
  have hφ_cs : HasCompactSupport φ := bump.hasCompactSupport_normed
  have hφ_supp : tsupport φ ⊆ Metric.ball x₀ r₀ := by
    have h1 : tsupport φ ⊆ Metric.closedBall x₀ (2 * r₀ / 3) := by
      rw [tsupport, bump.support_normed_eq]
      exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    exact h1.trans (Metric.closedBall_subset_ball (by linarith))
  have hφ_int : ∫ y : Euc d, φ y = 1 := bump.integral_normed
  choose c_rad hc_rad using fun m : ℕ ↦ exists_radial_iteratedDeriv_coeffs (E := Euc d) (F := V) m
  choose K q r hq_cd hr_cd hqr using fun α : Fin d' → ℕ ↦ exists_poly_decomp (E := Euc d) α
  let η : ∀ (α β : Fin d' → ℕ), Fin (K α) → Euc d → ℝ :=
    fun α β κ ↦ iteratedCoordDerivFun β (fun y ↦ φ y * r α κ y)
  have hη_cd (α β : Fin d' → ℕ) (κ : Fin (K α)) : ContDiff ℝ ∞ (η α β κ) :=
    contDiff_iteratedCoordDerivFun β (hφ_cd.mul (hr_cd α κ))
  have hη_cs (α β : Fin d' → ℕ) (κ : Fin (K α)) : HasCompactSupport (η α β κ) :=
    hasCompactSupport_iteratedCoordDerivFun β (hφ_cd.mul (hr_cd α κ)) hφ_cs.mul_right
  have hη_supp (α β : Fin d' → ℕ) (κ : Fin (K α)) : tsupport (η α β κ) ⊆ Metric.ball x₀ r₀ :=
    (tsupport_iteratedCoordDerivFun_subset β (hφ_cd.mul (hr_cd α κ))).trans
      ((tsupport_mul_subset_left (f := φ) (g := r α κ)).trans hφ_supp)
  have hη_U (α β : Fin d' → ℕ) (κ : Fin (K α)) : tsupport (η α β κ) ⊆ (U : Set (Euc d)) :=
    (hη_supp α β κ).trans hstar.ball_subset
  let cp (m : ℕ) (α : Fin d' → ℕ) : ℝ :=
    (-1 : ℝ) ^ m / (m.factorial : ℝ) * c_rad m α * (-1 : ℝ) ^ (∑ i, α i)
  let csm (α : Fin d' → ℕ) : ℝ :=
    (-1 : ℝ) ^ L / ((L - 1).factorial : ℝ) * c_rad L α * (-1 : ℝ) ^ L
  let csg (k : Fin (Module.finrank ℝ V)) (α β : Fin d' → ℕ) (rw_i : Fin (Module.finrank ℝ W)) :
      ℝ :=
    (-1 : ℝ) ^ L / ((L - 1).factorial : ℝ) * c_rad L α * (-1 : ℝ) ^ (L - 1) *
      ⟪bV k, C_ell α β (bW rw_i)⟫_ℝ
  choose CP hCP_nn hCP using fun (m : ℕ) (α : Fin d' → ℕ) (κ : Fin (K α)) ↦
    exists_eLpNorm_lineDeriv_polyTerm_le (V := V) hUb hptop
      ((hq_cd α κ).const_smul (cp m α)) (hη_cd α α κ) (hη_cs α α κ) (hη_U α α κ)
  choose CSm hCSm_nn hCSm using fun (α : Fin d' → ℕ) (κ : Fin (K α)) ↦
    exists_eLpNorm_lineDeriv_smithTailTerm_le (V := V) hUb hstar hptop
      ((hq_cd α κ).const_smul (csm α)) (hη_cd α α κ) (hη_cs α α κ) (hη_supp α α κ)
  choose CSg hCSg_nn hCSg using fun (k : Fin (Module.finrank ℝ V)) (α β : Fin d' → ℕ)
      (κ : Fin (K α)) (rw_i : Fin (Module.finrank ℝ W)) ↦
    exists_eLpNorm_lineDeriv_singTerm_le (A := A) hd hUb hstar hp1 hptop
      ((hq_cd α κ).const_smul (csg k α β rw_i)) (hη_cd α β κ) (hη_cs α β κ) (hη_supp α β κ) rw_i
  let C_poly : ℝ := ∑ m ∈ Finset.range L, ∑ α ∈ multiIndicesEq d' m, ∑ κ : Fin (K α), CP m α κ
  let C_smooth : ℝ := ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α), CSm α κ
  let C_sing_k (k : Fin (Module.finrank ℝ V)) : ℝ :=
    ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
      ∑ β ∈ multiIndicesEq d' (L - 1), ∑ rw_i : Fin (Module.finrank ℝ W), CSg k α β κ rw_i
  let C_sing : ℝ := ∑ k : Fin (Module.finrank ℝ V), C_sing_k k
  have hCp_nn : 0 ≤ C_poly := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCP_nn _ _ _
  have hCsm_nn : 0 ≤ C_smooth := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hCSm_nn _ _
  have hCsgk_nn (k : Fin (Module.finrank ℝ V)) : 0 ≤ C_sing_k k := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hCSg_nn _ _ _ _ _
  have hCsg_nn : 0 ≤ C_sing := Finset.sum_nonneg fun k _ ↦ hCsgk_nn k
  let C : ℝ := C_poly + C_smooth + C_sing + 1
  refine ⟨C, by linarith, fun v hv hvc k j ↦ ?_⟩
  let P_fn (x : Euc d) : ℝ :=
    ∑ m ∈ Finset.range L, ∑ α ∈ multiIndicesEq d' m, ∑ κ : Fin (K α),
      ⟪bV k, (cp m α • q α κ x) • ∫ y : Euc d, η α α κ y • v y⟫_ℝ
  let Rsm_fn (x : Euc d) : ℝ :=
    ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
      ⟪bV k, (csm α • q α κ x) • smithTailOp smithInvCutoff (η α α κ) v x⟫_ℝ
  let Rsg_fn (x : Euc d) : ℝ :=
    ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
      ∑ β ∈ multiIndicesEq d' (L - 1), ∑ rw_i : Fin (Module.finrank ℝ W),
        (csg k α β rw_i • q α κ x) *
          smithAvgOp (η α β κ) (fun z ↦ ⟪bW rw_i, firstOrderApply A v z⟫_ℝ) x
  have hrep : (fun x ↦ ⟪bV k, v x⟫_ℝ) = fun x ↦ P_fn x + Rsm_fn x + Rsg_fn x := by
    funext x
    have hvx : v x = ∫ y : Euc d, φ y • v x := by rw [integral_smul_const, hφ_int, one_smul]
    have htaylor (y : Euc d) :
        v x = (∑ m ∈ Finset.range L, ((-1 : ℝ) ^ m / (m.factorial : ℝ)) •
            iteratedDeriv m (fun s : ℝ ↦ v ((1 - s) • x + s • y)) 1) +
          ((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
            ∫ t in (0 : ℝ)..1, t ^ (L - 1) •
              iteratedDeriv L (fun s : ℝ ↦ v ((1 - s) • x + s • y)) t := by
      have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ v ((1 - s) • x + s • y)) :=
        hv.comp (((contDiff_const.sub contDiff_id).smul contDiff_const).add
          (contDiff_id.smul contDiff_const))
      simpa using taylor_integral_remainder_at_one hg L hL1
    have hmon_cd (α : Fin d' → ℕ) :
        ContDiff ℝ ∞ (fun y : Euc d ↦ ∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) :=
      contDiff_finset_prod_real Finset.univ fun i _ ↦
        ((innerSL ℝ (bE i)).contDiff.comp (contDiff_id.sub contDiff_const)).pow _
    have hP_int : ∫ y : Euc d, φ y •
        (∑ m ∈ Finset.range L, ((-1 : ℝ) ^ m / (m.factorial : ℝ)) •
          iteratedDeriv m (fun s : ℝ ↦ v ((1 - s) • x + s • y)) 1) =
        ∑ m ∈ Finset.range L, ∑ α ∈ multiIndicesEq d' m, ∑ κ : Fin (K α),
          (cp m α • q α κ x) • ∫ y : Euc d, η α α κ y • v y := by
      have hint_m (m : ℕ) : Integrable (fun y : Euc d ↦ φ y •
          (((-1 : ℝ) ^ m / (m.factorial : ℝ)) •
            iteratedDeriv m (fun s : ℝ ↦ v ((1 - s) • x + s • y)) 1)) volume := by
        simp_rw [hc_rad m v hv x _ 1]
        exact (hφ_cd.continuous.smul (continuous_const.smul (continuous_finsetSum _ fun α _ ↦
          continuous_const.smul ((hmon_cd α).continuous.smul
            ((contDiff_iteratedCoordDerivFun α hv).continuous.comp (by fun_prop)))))
          ).integrable_of_hasCompactSupport hφ_cs.smul_right
      simp_rw [Finset.smul_sum]; rw [integral_finsetSum _ fun m _ ↦ hint_m m]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [hc_rad m v hv x _ 1, smul_comm (φ _), integral_smul, Finset.smul_sum]
      rw [integral_finsetSum (f := fun α y ↦ φ y • (c_rad m α •
          (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
            iteratedCoordDerivFun α v ((1 - (1 : ℝ)) • x + (1 : ℝ) • y))) _ fun α _ ↦
        (hφ_cd.continuous.smul (continuous_const.smul ((hmon_cd α).continuous.smul
          ((contDiff_iteratedCoordDerivFun α hv).continuous.comp (by fun_prop))))
        ).integrable_of_hasCompactSupport hφ_cs.smul_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [smul_comm (φ _), integral_smul]
      have hsimp' : (fun y : Euc d ↦ (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
          φ y • iteratedCoordDerivFun α v ((1 - (1 : ℝ)) • x + (1 : ℝ) • y)) =
          fun y ↦ ∑ κ : Fin (K α), q α κ x • ((φ y * r α κ y) • iteratedCoordDerivFun α v y) := by
        funext y
        rw [hqr α x y, Finset.sum_smul]
        exact Finset.sum_congr rfl fun κ _ ↦ by
          simp only [sub_self, zero_smul, one_smul, zero_add, smul_smul]; congr 1; ring
      rw [hsimp']
      rw [integral_finsetSum (f := fun κ y ↦ q α κ x • ((φ y * r α κ y) •
          iteratedCoordDerivFun α v y)) _ fun κ _ ↦
        (continuous_const.smul ((hφ_cd.continuous.mul (hr_cd α κ).continuous).smul
          (contDiff_iteratedCoordDerivFun α hv).continuous)).integrable_of_hasCompactSupport
          hφ_cs.mul_right.smul_right.smul_left, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [integral_smul, integral_smul_iteratedCoordDerivFun_eq volume α
        (hφ_cd.mul (hr_cd α κ)) hφ_cs.mul_right hv, smul_smul, smul_smul, smul_smul]
      congr 1; dsimp only [cp]; rw [smul_eq_mul]; ring
    let F_rem : ℝ × Euc d → V := fun pt ↦
      pt.1 ^ (L - 1) • iteratedDeriv L (fun s : ℝ ↦ v ((1 - s) • x + s • pt.2)) pt.1
    have hF_rem_cd : ContDiff ℝ ∞ F_rem := by
      have heq : F_rem = fun pt : ℝ × Euc d ↦ pt.1 ^ (L - 1) • ∑ α ∈ multiIndicesEq d' L,
          c_rad L α • (∏ i : Fin d', ⟪bE i, pt.2 - x⟫_ℝ ^ α i) •
            iteratedCoordDerivFun α v ((1 - pt.1) • x + pt.1 • pt.2) :=
        funext fun pt ↦ by dsimp only [F_rem]; rw [hc_rad L v hv x pt.2 pt.1]
      rw [heq]
      refine (contDiff_fst.pow _).smul (ContDiff.sum fun α _ ↦ contDiff_const.smul ?_)
      exact ((hmon_cd α).comp contDiff_snd).smul ((contDiff_iteratedCoordDerivFun α hv).comp
        (((contDiff_const.sub contDiff_fst).smul contDiff_const).add
          (contDiff_fst.smul contDiff_snd)))
    have hF_rem_cont : Continuous F_rem := hF_rem_cd.continuous
    have hrem_split :
        ∫ y : Euc d, φ y • (((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
          ∫ t in (0 : ℝ)..1, F_rem (t, y)) =
        ((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
          ((∫ t in (1 / 2 : ℝ)..1, ∫ y : Euc d, φ y • F_rem (t, y)) +
           (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ∫ y : Euc d, φ y • F_rem (t, y))) := by
      simp_rw [smul_comm (φ _), integral_smul]; congr 1
      have hsplit_y (y : Euc d) : ∫ t in (0 : ℝ)..1, F_rem (t, y) =
          (∫ t in (1 / 2 : ℝ)..1, F_rem (t, y)) + (∫ t in (0 : ℝ)..(1 / 2 : ℝ), F_rem (t, y)) := by
        rw [add_comm]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hF_rem_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (1 / 2))
          ((hF_rem_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
            (1 / 2) 1)).symm
      simp_rw [hsplit_y, smul_add]
      have hint_ab (a b : ℝ) : Integrable (fun y : Euc d ↦ φ y • ∫ t in a..b, F_rem (t, y)) volume
          := (hφ_cd.continuous.smul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun y t ↦ F_rem (t, y)) (hF_rem_cont.comp continuous_swap) a b)
        ).integrable_of_hasCompactSupport hφ_cs.smul_right
      rw [integral_add (hint_ab (1 / 2) 1) (hint_ab 0 (1 / 2)),
        integral_intervalIntegral_swap_compact (by norm_num) hφ_cd.continuous hφ_cs hF_rem_cont,
        integral_intervalIntegral_swap_compact (by norm_num) hφ_cd.continuous hφ_cs hF_rem_cont]
    have hRsm_eq :
        ((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
          (∫ t in (1 / 2 : ℝ)..1, ∫ y : Euc d, φ y • F_rem (t, y)) =
        ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
          (csm α • q α κ x) • smithTailOp smithInvCutoff (η α α κ) v x := by
      have hslice_sm (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
          ∫ y : Euc d, φ y • F_rem (t, y) =
            ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
              (c_rad L α * (-1 : ℝ) ^ L * q α κ x) •
                (smithInvCutoff t • ∫ y : Euc d, η α α κ y • v ((1 - t) • x + t • y)) := by
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hv_aff : ContDiff ℝ ∞ (fun z : Euc d ↦ v ((1 - t) • x + t • z)) :=
          hv.comp (contDiff_const.add (contDiff_id.const_smul t))
        have hF_exp (y : Euc d) :
            φ y • F_rem (t, y) = ∑ α ∈ multiIndicesEq d' L, (c_rad L α * t⁻¹) •
              (φ y • (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
                iteratedCoordDerivFun α (fun z ↦ v ((1 - t) • x + t • z)) y) := by
          simp only [F_rem, hc_rad L v hv x y t, Finset.smul_sum]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [iteratedCoordDerivFun_comp_affine α hv x y t, mem_multiIndicesEq.mp hα]
          simp only [smul_smul]; congr 1
          have hpow : t⁻¹ * t ^ L = t ^ (L - 1) := by
            cases L with | zero => omega | succ n => simp [pow_succ', ht0]
          calc φ y * (t ^ (L - 1) * (c_rad L α * ∏ i, ⟪bE i, y - x⟫_ℝ ^ α i))
              = c_rad L α * (t⁻¹ * t ^ L) * (φ y * ∏ i, ⟪bE i, y - x⟫_ℝ ^ α i) := by
                rw [hpow]; ring
            _ = c_rad L α * t⁻¹ * (φ y * ((∏ i, ⟪bE i, y - x⟫_ℝ ^ α i) * t ^ L)) := by ring
        simp_rw [hF_exp]
        rw [integral_finsetSum (f := fun α y ↦ (c_rad L α * t⁻¹) •
          (φ y • (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
            iteratedCoordDerivFun α (fun z ↦ v ((1 - t) • x + t • z)) y)) _ fun α _ ↦
          (continuous_const.smul (hφ_cd.continuous.smul ((hmon_cd α).continuous.smul
            (contDiff_iteratedCoordDerivFun α hv_aff).continuous))).integrable_of_hasCompactSupport
            hφ_cs.smul_right.smul_left]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [integral_smul]
        have hsplit_κ (y : Euc d) : φ y • (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
            iteratedCoordDerivFun α (fun z ↦ v ((1 - t) • x + t • z)) y =
            ∑ κ : Fin (K α), q α κ x • ((φ y * r α κ y) •
              iteratedCoordDerivFun α (fun z ↦ v ((1 - t) • x + t • z)) y) := by
          rw [hqr α x y, Finset.sum_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun κ _ ↦ by simp only [smul_smul]; congr 1; ring
        simp_rw [hsplit_κ]
        rw [integral_finsetSum (f := fun κ y ↦ q α κ x • ((φ y * r α κ y) •
            iteratedCoordDerivFun α (fun z ↦ v ((1 - t) • x + t • z)) y)) _ fun κ _ ↦
          (continuous_const.smul ((hφ_cd.continuous.mul (hr_cd α κ).continuous).smul
            (contDiff_iteratedCoordDerivFun α hv_aff).continuous)).integrable_of_hasCompactSupport
            hφ_cs.mul_right.smul_right.smul_left, Finset.smul_sum]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [integral_smul, integral_smul_iteratedCoordDerivFun_eq volume α
          (hφ_cd.mul (hr_cd α κ)) hφ_cs.mul_right hv_aff, mem_multiIndicesEq.mp hα,
          smithInvCutoff_eq_inv ht]
        simp only [smul_smul]; congr 1; ring
      have hcongr_t : ∫ t in (1 / 2 : ℝ)..1, ∫ y : Euc d, φ y • F_rem (t, y) =
          ∫ t in (1 / 2 : ℝ)..1, ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
            (c_rad L α * (-1 : ℝ) ^ L * q α κ x) •
              (smithInvCutoff t • ∫ y : Euc d, η α α κ y • v ((1 - t) • x + t • y)) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht; exact hslice_sm t ht
      have hint_ακ (α : Fin d' → ℕ) (κ : Fin (K α)) :
          IntervalIntegrable (fun t : ℝ ↦ (c_rad L α * (-1 : ℝ) ^ L * q α κ x) •
            (smithInvCutoff t • ∫ y : Euc d, η α α κ y • v ((1 - t) • x + t • y)))
            volume (1 / 2) 1 :=
        (continuous_const.smul (contDiff_smithInvCutoff.continuous.smul
          (TauCeti.PDE.contDiff_integral_compact_smul (μ := (volume : Measure (Euc d)))
            (hη_cd α α κ).continuous (hη_cs α α κ)
            (hv.comp (((contDiff_const.sub contDiff_fst).smul contDiff_const).add
              (contDiff_fst.smul contDiff_snd)))).continuous)).intervalIntegrable _ _
      rw [hcongr_t, intervalIntegral.integral_finsetSum (f := fun α t ↦ ∑ κ : Fin (K α),
        (c_rad L α * (-1 : ℝ) ^ L * q α κ x) •
          (smithInvCutoff t • ∫ y : Euc d, η α α κ y • v ((1 - t) • x + t • y)))
        (fun α _ ↦ intervalIntegrable_finset_sum_fun _ _ fun κ _ ↦ hint_ακ α κ), Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (f := fun κ t ↦ (c_rad L α * (-1 : ℝ) ^ L * q α κ x) •
        (smithInvCutoff t • ∫ y : Euc d, η α α κ y • v ((1 - t) • x + t • y)))
        (fun κ _ ↦ hint_ακ α κ), Finset.smul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [intervalIntegral.integral_smul, smul_smul, smithTailOp_apply]
      congr 1; dsimp only [csm]; rw [smul_eq_mul]; ring
    have hRsg_eq :
        ⟪bV k, ((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
          (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ∫ y : Euc d, φ y • F_rem (t, y))⟫_ℝ = Rsg_fn x := by
      have hslice_sg (t : ℝ) :
          ⟪bV k, ∫ y : Euc d, φ y • F_rem (t, y)⟫_ℝ =
            ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
              ∑ β ∈ multiIndicesEq d' (L - 1), ∑ rw_i : Fin (Module.finrank ℝ W),
                (c_rad L α * (-1 : ℝ) ^ (L - 1) * ⟪bV k, C_ell α β (bW rw_i)⟫_ℝ * q α κ x) *
                  ∫ y : Euc d, η α β κ y *
                    ⟪bW rw_i, firstOrderApply A v ((1 - t) • x + t • y)⟫_ℝ := by
        have hAv_aff : ContDiff ℝ ∞ (fun z : Euc d ↦ firstOrderApply A v ((1 - t) • x + t • z)) :=
          (contDiff_firstOrderApply A hv).comp (contDiff_const.add (contDiff_id.const_smul t))
        have hF_exp (y : Euc d) :
            φ y • F_rem (t, y) = ∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
              ∑ β ∈ multiIndicesEq d' (L - 1),
                (c_rad L α * q α κ x) • C_ell α β ((φ y * r α κ y) •
                  iteratedCoordDerivFun β
                    (fun z ↦ firstOrderApply A v ((1 - t) • x + t • z)) y) := by
          simp only [F_rem, hc_rad L v hv x y t, Finset.smul_sum]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [hC_ell v hv α (mem_multiIndicesEq.mp hα) ((1 - t) • x + t • y), hqr α x y,
            Finset.sum_smul, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          rw [iteratedCoordDerivFun_comp_affine β (contDiff_firstOrderApply A hv) x y t,
            mem_multiIndicesEq.mp hβ]
          simp only [map_smul, smul_smul]; congr 1; ring
        simp_rw [hF_exp]
        have hint_ακβ (α β : Fin d' → ℕ) (κ : Fin (K α)) :
            Integrable (fun y : Euc d ↦ (c_rad L α * q α κ x) • C_ell α β ((φ y * r α κ y) •
              iteratedCoordDerivFun β (fun z ↦ firstOrderApply A v ((1 - t) • x + t • z)) y))
              volume :=
          (continuous_const.smul ((C_ell α β).continuous.comp
            ((hφ_cd.continuous.mul (hr_cd α κ).continuous).smul
              (contDiff_iteratedCoordDerivFun β hAv_aff).continuous))
            ).integrable_of_hasCompactSupport
            ((hφ_cs.mul_right.smul_right.comp_left (map_zero _)).smul_left)
        rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun κ _ ↦
          integrable_finsetSum _ fun β _ ↦ hint_ακβ α β κ, inner_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [integral_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun β _ ↦ hint_ακβ α β κ,
          inner_sum]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [integral_finsetSum _ fun β _ ↦ hint_ακβ α β κ, inner_sum]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hint_in : Integrable (fun y : Euc d ↦ (φ y * r α κ y) •
            iteratedCoordDerivFun β (fun z ↦ firstOrderApply A v ((1 - t) • x + t • z)) y) volume :=
          ((hφ_cd.continuous.mul (hr_cd α κ).continuous).smul
            (contDiff_iteratedCoordDerivFun β hAv_aff).continuous).integrable_of_hasCompactSupport
            hφ_cs.mul_right.smul_right
        rw [integral_smul, (C_ell α β).integral_comp_comm hint_in,
          integral_smul_iteratedCoordDerivFun_eq volume β (hφ_cd.mul (hr_cd α κ))
            hφ_cs.mul_right hAv_aff, mem_multiIndicesEq.mp hβ]
        have hcomm : ∫ y : Euc d,
            ⟪bV k, C_ell α β (η α β κ y • firstOrderApply A v ((1 - t) • x + t • y))⟫_ℝ =
            ⟪bV k, C_ell α β (∫ y : Euc d,
              η α β κ y • firstOrderApply A v ((1 - t) • x + t • y))⟫_ℝ :=
          ((innerSL ℝ (bV k)).comp (C_ell α β)).integral_comp_comm
            (((hη_cd α β κ).continuous.smul hAv_aff.continuous).integrable_of_hasCompactSupport
              (μ := volume) (hη_cs α β κ).smul_right)
        simp only [real_inner_smul_right, map_smul]
        change c_rad L α * q α κ x * ((-1 : ℝ) ^ (L - 1) *
          ⟪bV k, C_ell α β (∫ y : Euc d, η α β κ y • firstOrderApply A v ((1 - t) • x + t • y))⟫_ℝ)
          = _
        rw [← hcomm]
        have hexp (y : Euc d) :
            ⟪bV k, C_ell α β (η α β κ y • firstOrderApply A v ((1 - t) • x + t • y))⟫_ℝ =
            ∑ rw_i : Fin (Module.finrank ℝ W), ⟪bV k, C_ell α β (bW rw_i)⟫_ℝ *
              (η α β κ y * ⟪bW rw_i, firstOrderApply A v ((1 - t) • x + t • y)⟫_ℝ) := by
          conv_lhs => rw [← bW.sum_repr' (firstOrderApply A v ((1 - t) • x + t • y))]
          simp only [Finset.smul_sum, map_sum, map_smul, inner_sum, real_inner_smul_right]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hexp]
        rw [integral_finsetSum (f := fun rw_i y ↦ ⟪bV k, C_ell α β (bW rw_i)⟫_ℝ *
            (η α β κ y * ⟪bW rw_i, firstOrderApply A v ((1 - t) • x + t • y)⟫_ℝ)) _ fun rw_i _ ↦
          (continuous_const.mul ((hη_cd α β κ).continuous.mul
            ((innerSL ℝ (bW rw_i)).continuous.comp hAv_aff.continuous))
            ).integrable_of_hasCompactSupport
            ((hη_cs α β κ).mul_right.mul_left), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rw_i _ ↦ ?_; rw [integral_const_mul]; ring
      have hcont_t : Continuous (fun t : ℝ ↦ ∫ y : Euc d, φ y • F_rem (t, y)) :=
        (TauCeti.PDE.contDiff_integral_compact_smul (μ := (volume : Measure (Euc d)))
          hφ_cd.continuous hφ_cs hF_rem_cd).continuous
      have hinner_t := ((innerSL ℝ (bV k)).intervalIntegral_comp_comm
        (hcont_t.intervalIntegrable (μ := volume) 0 (1 / 2))).symm
      simp only [innerSL_apply_apply] at hinner_t
      rw [real_inner_smul_right, hinner_t]; simp_rw [hslice_sg]
      let g_sg (α β : Fin d' → ℕ) (κ : Fin (K α)) (rw_i : Fin (Module.finrank ℝ W)) (t : ℝ) : ℝ :=
        (c_rad L α * (-1 : ℝ) ^ (L - 1) * ⟪bV k, C_ell α β (bW rw_i)⟫_ℝ * q α κ x) *
          ∫ y : Euc d, η α β κ y * ⟪bW rw_i, firstOrderApply A v ((1 - t) • x + t • y)⟫_ℝ
      have hint_sg (α β : Fin d' → ℕ) (κ : Fin (K α)) (rw_i : Fin (Module.finrank ℝ W)) :
          IntervalIntegrable (g_sg α β κ rw_i) volume 0 (1 / 2) :=
        (continuous_const.mul (continuous_smithAvgOp_slice (hη_cd α β κ).continuous
          (hη_cs α β κ) ((innerSL ℝ (bW rw_i)).continuous.comp
            (contDiff_firstOrderApply A hv).continuous) x)).intervalIntegrable 0 (1 / 2)
      rw [intervalIntegral.integral_finsetSum
        (f := fun α t ↦ ∑ κ : Fin (K α), ∑ β ∈ multiIndicesEq d' (L - 1),
          ∑ rw_i : Fin (Module.finrank ℝ W), g_sg α β κ rw_i t)
        (fun α _ ↦ intervalIntegrable_finset_sum_fun _ _ fun κ _ ↦
          intervalIntegrable_finset_sum_fun _ _ fun β _ ↦
            intervalIntegrable_finset_sum_fun _ _ fun rw_i _ ↦ hint_sg α β κ rw_i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun κ t ↦ ∑ β ∈ multiIndicesEq d' (L - 1),
          ∑ rw_i : Fin (Module.finrank ℝ W), g_sg α β κ rw_i t)
        (fun κ _ ↦ intervalIntegrable_finset_sum_fun _ _ fun β _ ↦
          intervalIntegrable_finset_sum_fun _ _ fun rw_i _ ↦ hint_sg α β κ rw_i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun β t ↦ ∑ rw_i : Fin (Module.finrank ℝ W), g_sg α β κ rw_i t)
        (fun β _ ↦ intervalIntegrable_finset_sum_fun _ _ fun rw_i _ ↦ hint_sg α β κ rw_i),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (f := fun rw_i t ↦ g_sg α β κ rw_i t)
        (fun rw_i _ ↦ hint_sg α β κ rw_i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun rw_i _ ↦ ?_
      dsimp only [g_sg]; rw [intervalIntegral.integral_const_mul, smithAvgOp_apply]
      dsimp only [csg]; rw [smul_eq_mul]; ring
    have hint_P_y : Integrable (fun y : Euc d ↦ φ y • (∑ m ∈ Finset.range L,
        ((-1 : ℝ) ^ m / (m.factorial : ℝ)) •
          iteratedDeriv m (fun s : ℝ ↦ v ((1 - s) • x + s • y)) 1)) volume := by
      simp_rw [Finset.smul_sum]; refine integrable_finsetSum _ fun m _ ↦ ?_
      simp_rw [hc_rad m v hv x _ 1]
      exact (hφ_cd.continuous.smul (continuous_const.smul (continuous_finsetSum _ fun α _ ↦
        continuous_const.smul ((hmon_cd α).continuous.smul
          ((contDiff_iteratedCoordDerivFun α hv).continuous.comp (by fun_prop)))))
        ).integrable_of_hasCompactSupport hφ_cs.smul_right
    have hint_R_y : Integrable (fun y : Euc d ↦ φ y • (((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
        ∫ t in (0 : ℝ)..1, F_rem (t, y))) volume :=
      (hφ_cd.continuous.smul (continuous_const.smul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun y t ↦ F_rem (t, y)) (hF_rem_cont.comp continuous_swap) 0 1))
        ).integrable_of_hasCompactSupport hφ_cs.smul_right
    have hvx2 : v x =
        (∑ m ∈ Finset.range L, ∑ α ∈ multiIndicesEq d' m, ∑ κ : Fin (K α),
          (cp m α • q α κ x) • ∫ y : Euc d, η α α κ y • v y) +
        (∑ α ∈ multiIndicesEq d' L, ∑ κ : Fin (K α),
          (csm α • q α κ x) • smithTailOp smithInvCutoff (η α α κ) v x) +
        ((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
          (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ∫ y : Euc d, φ y • F_rem (t, y)) := by
      conv_lhs => rw [hvx]
      have h1 : (fun y : Euc d ↦ φ y • v x) = fun y ↦
          φ y • (∑ m ∈ Finset.range L, ((-1 : ℝ) ^ m / (m.factorial : ℝ)) •
            iteratedDeriv m (fun s : ℝ ↦ v ((1 - s) • x + s • y)) 1) +
          φ y • (((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) • ∫ t in (0 : ℝ)..1, F_rem (t, y)) :=
        funext fun y ↦ by rw [← smul_add]; congr 1; exact htaylor y
      rw [h1, integral_add hint_P_y hint_R_y, hP_int, hrem_split, smul_add, hRsm_eq, add_assoc]
    rw [hvx2, inner_add_right, inner_add_right, hRsg_eq]; congr 1; congr 1
    · simp only [P_fn, inner_sum]
    · simp only [Rsm_fn, inner_sum]
  set μU := volume.restrict (U : Set (Euc d)); set e_j : Euc d := EuclideanSpace.single j (1 : ℝ)
  have hP_t (m : ℕ) (α : Fin d' → ℕ) (κ : Fin (K α)) : ContDiff ℝ ∞
      (fun z ↦ ⟪bV k, (cp m α • q α κ z) • ∫ y : Euc d, η α α κ y • v y⟫_ℝ) :=
    (innerSL ℝ (bV k)).contDiff.comp (((hq_cd α κ).const_smul (cp m α)).smul contDiff_const)
  have hRsm_t (α : Fin d' → ℕ) (κ : Fin (K α)) : ContDiff ℝ ∞
      (fun z ↦ ⟪bV k, (csm α • q α κ z) • smithTailOp smithInvCutoff (η α α κ) v z⟫_ℝ) :=
    (innerSL ℝ (bV k)).contDiff.comp (((hq_cd α κ).const_smul (csm α)).smul
      (contDiff_smithTailOp contDiff_smithInvCutoff (hη_cd α α κ) (hη_cs α α κ) hv))
  have hRsg_t (α β : Fin d' → ℕ) (κ : Fin (K α)) (rw_i : Fin (Module.finrank ℝ W)) : ContDiff ℝ ∞
      (fun z ↦ (csg k α β rw_i • q α κ z) *
        smithAvgOp (η α β κ) (fun y ↦ ⟪bW rw_i, firstOrderApply A v y⟫_ℝ) z) :=
    ((hq_cd α κ).const_smul (csg k α β rw_i)).mul (contDiff_smithAvgOp (hη_cd α β κ) (hη_cs α β κ)
      ((innerSL ℝ (bW rw_i)).contDiff.comp (contDiff_firstOrderApply A hv)))
  have hP_cd : ContDiff ℝ ∞ P_fn :=
    ContDiff.sum fun m _ ↦ ContDiff.sum fun α _ ↦ ContDiff.sum fun κ _ ↦ hP_t m α κ
  have hRsm_cd : ContDiff ℝ ∞ Rsm_fn :=
    ContDiff.sum fun α _ ↦ ContDiff.sum fun κ _ ↦ hRsm_t α κ
  have hRsg_cd : ContDiff ℝ ∞ Rsg_fn := ContDiff.sum fun α _ ↦ ContDiff.sum fun κ _ ↦
    ContDiff.sum fun β _ ↦ ContDiff.sum fun rw_i _ ↦ hRsg_t α β κ rw_i
  have hld_eq : (fun x ↦ lineDeriv ℝ (fun z ↦ ⟪bV k, v z⟫_ℝ) x e_j) =
      (fun x ↦ lineDeriv ℝ P_fn x e_j) + (fun x ↦ lineDeriv ℝ Rsm_fn x e_j) +
      (fun x ↦ lineDeriv ℝ Rsg_fn x e_j) := funext fun x ↦ by
    rw [hrep]
    have hfd : HasFDerivAt (fun z ↦ P_fn z + Rsm_fn z + Rsg_fn z)
        ((fderiv ℝ P_fn x + fderiv ℝ Rsm_fn x) + fderiv ℝ Rsg_fn x) x :=
      ((hP_cd.differentiable (by simp) x).hasFDerivAt.add
        (hRsm_cd.differentiable (by simp) x).hasFDerivAt).add
        (hRsg_cd.differentiable (by simp) x).hasFDerivAt
    rw [(hfd.hasLineDerivAt e_j).lineDeriv, add_apply, add_apply,
      ← (hP_cd.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← (hRsm_cd.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← (hRsg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]; rfl
  have hP_bd : eLpNorm (fun x ↦ lineDeriv ℝ P_fn x e_j) p μU ≤
      ENNReal.ofReal C_poly * eLpNorm v p μU :=
    eLpNorm_lineDeriv_finset_sum_le (Finset.range L) _ e_j _ _
      (fun m _ ↦ ContDiff.sum fun α _ ↦ ContDiff.sum fun κ _ ↦ hP_t m α κ)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCP_nn _ _ _)
      fun m _ ↦ eLpNorm_lineDeriv_finset_sum_le (multiIndicesEq d' m) _ e_j _ _
        (fun α _ ↦ ContDiff.sum fun κ _ ↦ hP_t m α κ)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCP_nn _ _ _)
        fun α _ ↦ eLpNorm_lineDeriv_finset_sum_le Finset.univ _ e_j _ _
          (fun κ _ ↦ hP_t m α κ) (fun _ _ ↦ hCP_nn _ _ _) fun κ _ ↦ hCP m α κ v hv hvc k j
  have hRsm_bd : eLpNorm (fun x ↦ lineDeriv ℝ Rsm_fn x e_j) p μU ≤
      ENNReal.ofReal C_smooth * eLpNorm v p μU :=
    eLpNorm_lineDeriv_finset_sum_le (multiIndicesEq d' L) _ e_j _ _
      (fun α _ ↦ ContDiff.sum fun κ _ ↦ hRsm_t α κ)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCSm_nn _ _)
      fun α _ ↦ eLpNorm_lineDeriv_finset_sum_le Finset.univ _ e_j _ _
        (fun κ _ ↦ hRsm_t α κ) (fun _ _ ↦ hCSm_nn _ _) fun κ _ ↦ hCSm α κ v hv hvc k j
  have hRsg_bd : eLpNorm (fun x ↦ lineDeriv ℝ Rsg_fn x e_j) p μU ≤
      ENNReal.ofReal C_sing * eLpNorm (firstOrderApply A v) p μU := by
    have hstep : eLpNorm (fun x ↦ lineDeriv ℝ Rsg_fn x e_j) p μU ≤
        ENNReal.ofReal (C_sing_k k) * eLpNorm (firstOrderApply A v) p μU :=
      eLpNorm_lineDeriv_finset_sum_le (multiIndicesEq d' L) _ e_j _ _
        (fun α _ ↦ ContDiff.sum fun κ _ ↦ ContDiff.sum fun β _ ↦ ContDiff.sum fun rw_i _ ↦
          hRsg_t α β κ rw_i)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ hCSg_nn _ _ _ _ _)
        fun α _ ↦ eLpNorm_lineDeriv_finset_sum_le Finset.univ _ e_j _ _
          (fun κ _ ↦ ContDiff.sum fun β _ ↦ ContDiff.sum fun rw_i _ ↦ hRsg_t α β κ rw_i)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCSg_nn _ _ _ _ _)
          fun κ _ ↦ eLpNorm_lineDeriv_finset_sum_le (multiIndicesEq d' (L - 1)) _ e_j _ _
            (fun β _ ↦ ContDiff.sum fun rw_i _ ↦ hRsg_t α β κ rw_i)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCSg_nn _ _ _ _ _)
            fun β _ ↦ eLpNorm_lineDeriv_finset_sum_le Finset.univ _ e_j _ _
              (fun rw_i _ ↦ hRsg_t α β κ rw_i) (fun _ _ ↦ hCSg_nn _ _ _ _ _)
              fun rw_i _ ↦ hCSg k α β κ rw_i v hv hvc j
    exact hstep.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun i _ ↦ hCsgk_nn i) (Finset.mem_univ k))) zero_le)
  rw [hld_eq]
  refine ((eLpNorm_add_le Fact.out).trans (add_le_add (eLpNorm_add_le Fact.out) le_rfl)).trans ?_
  calc eLpNorm (fun x ↦ lineDeriv ℝ P_fn x e_j) p μU +
        eLpNorm (fun x ↦ lineDeriv ℝ Rsm_fn x e_j) p μU +
        eLpNorm (fun x ↦ lineDeriv ℝ Rsg_fn x e_j) p μU
      ≤ ENNReal.ofReal C_poly * eLpNorm v p μU + ENNReal.ofReal C_smooth * eLpNorm v p μU +
        ENNReal.ofReal C_sing * eLpNorm (firstOrderApply A v) p μU :=
        add_le_add (add_le_add hP_bd hRsm_bd) hRsg_bd
    _ = ENNReal.ofReal (C_poly + C_smooth) * eLpNorm v p μU +
        ENNReal.ofReal C_sing * eLpNorm (firstOrderApply A v) p μU := by
        rw [← add_mul, ENNReal.ofReal_add hCp_nn hCsm_nn]
    _ ≤ ENNReal.ofReal C * eLpNorm v p μU + ENNReal.ofReal C * eLpNorm (firstOrderApply A v) p μU :=
        add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)
    _ = ENNReal.ofReal C * (eLpNorm v p μU + eLpNorm (firstOrderApply A v) p μU) := by rw [mul_add]

end SmoothEstimate

/-! ### 4. Density passage to $W^{\mathbb{A}, p}(U) \hookrightarrow W^{1, p}(U; V)$ -/

section DensityEmbedding

private lemma norm_gradient_le_sum_lineDeriv {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Euc d) :
    ‖∇ f x‖ ≤ ∑ j : Fin d, ‖lineDeriv ℝ f x (EuclideanSpace.single j (1 : ℝ))‖ := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hrepr : ∇ f x = ∑ j : Fin d, lineDeriv ℝ f x (EuclideanSpace.single j (1 : ℝ)) •
      EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← b.sum_repr' (∇ f x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply (Fin d) ℝ j]; congr 1
    have hfd := (hf.differentiable (by simp) x).hasGradientAt.hasFDerivAt.fderiv
    rw [(hf.differentiable (by simp) x).lineDeriv_eq_fderiv, hfd,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hrepr]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

private lemma eLpNorm_gradient_le_of_smooth_korn {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : Euc d →L[ℝ] (V →L[ℝ] W)} {U : Opens (Euc d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C₀ : ℝ}
    (hkorn : ∀ (v : Euc d → V), ContDiff ℝ ∞ v → HasCompactSupport v →
      ∀ (k : Fin (Module.finrank ℝ V)) (j : Fin d),
        eLpNorm (fun x ↦ lineDeriv ℝ (fun z ↦ ⟪stdOrthonormalBasis ℝ V k, v z⟫_ℝ) x
          (EuclideanSpace.single j (1 : ℝ))) p (volume.restrict (U : Set (Euc d))) ≤
          ENNReal.ofReal C₀ *
            (eLpNorm v p (volume.restrict (U : Set (Euc d))) +
              eLpNorm (firstOrderApply A v) p (volume.restrict (U : Set (Euc d)))))
    {v : Euc d → V} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (k : Fin (Module.finrank ℝ V)) :
    eLpNorm (∇ (fun z ↦ ⟪stdOrthonormalBasis ℝ V k, v z⟫_ℝ)) p
        (volume.restrict (U : Set (Euc d))) ≤
      ENNReal.ofReal ((d : ℝ) * C₀) *
        (eLpNorm v p (volume.restrict (U : Set (Euc d))) +
          eLpNorm (firstOrderApply A v) p (volume.restrict (U : Set (Euc d)))) := by
  set μU := volume.restrict (U : Set (Euc d))
  set f : Euc d → ℝ := fun z ↦ ⟪stdOrthonormalBasis ℝ V k, v z⟫_ℝ
  have hf : ContDiff ℝ ∞ f := (innerSL ℝ (stdOrthonormalBasis ℝ V k)).contDiff.comp hv
  have hgf_cont : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hmono : eLpNorm (∇ f) p μU ≤
      eLpNorm (fun x ↦ ∑ j : Fin d, ‖lineDeriv ℝ f x (EuclideanSpace.single j (1 : ℝ))‖) p μU :=
    eLpNorm_mono hgf_cont.aestronglyMeasurable fun x ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
      exact norm_gradient_le_sum_lineDeriv hf x
  have hsum_le : eLpNorm (fun x ↦ ∑ j : Fin d,
    ‖lineDeriv ℝ f x (EuclideanSpace.single j (1 : ℝ))‖) p
        μU ≤ ∑ j : Fin d,
          eLpNorm (fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single j (1 : ℝ))) p μU :=
    (eLpNorm_finset_sum_le Fact.out _ _).trans (Finset.sum_le_sum fun j _ ↦
      le_of_eq (eLpNorm_norm _ (continuous_lineDeriv_dir hf _).aestronglyMeasurable))
  refine (hmono.trans hsum_le).trans ((Finset.sum_le_sum fun j _ ↦ hkorn v hv hvc k j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast, mul_assoc]

/-- **Korn-type embedding of $W^{\mathbb{A}, p}(U)$ into coordinatewise $W^{1, p}(U)$ on bounded
star-shaped domains.**
If `A` is a $\mathbb{C}$-elliptic first-order operator on $\mathbb{R}^d$ ($d > 0$), $U \subset
\mathbb{R}^d$ is a bounded open set star-shaped with respect to an open ball, and $1 < p < \infty$,
then there exists $C > 0$ such that every $u \in W^{\mathbb{A}, p}(U)$ has every coordinate
$\langle b_V(j), u \rangle$ belonging to $W^{1, p}(U)$ with norm bounded by $C \|u\|$. -/
theorem wap_korn_embedding_starShaped {d : ℕ} (hd : 0 < d) {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume U p,
      ∃ W_u : Fin (Module.finrank ℝ V) → TauCeti.W1p volume U p,
        (∀ j, (TauCeti.W1p.value (W_u j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖W_u j‖ ≤ C * ‖u‖ := by
  set bV := stdOrthonormalBasis ℝ V; set μU := volume.restrict (U : Set (Euc d))
  obtain ⟨C₀, hC₀_pos, hkorn⟩ := exists_smooth_korn_eLpNorm_le hd hA hUb hstar hp1 hptop
  let C : ℝ := 1 + (d : ℝ) * C₀; have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  obtain ⟨v, hv_cd, hv_cs, hv_u, hv_Au⟩ :=
    exists_smooth_compactSupport_approx_starShaped hUb hstar hptop u
  have hcoord (k : Fin (Module.finrank ℝ V)) :
      ∃ Wk : TauCeti.W1p volume U p,
        ((TauCeti.W1p.value Wk : Euc d → ℝ) =ᵐ[μU] fun x ↦ ⟪bV k, u x⟫_ℝ) ∧ ‖Wk‖ ≤ C * ‖u‖ := by
    have hWn_ex (n : ℕ) : ∃ W_n : TauCeti.W1p volume U p,
        ((TauCeti.W1p.value W_n : Euc d → ℝ) =ᵐ[μU] fun x ↦ ⟪bV k, v n x⟫_ℝ) ∧
        ((TauCeti.W1p.gradient W_n : Euc d → Euc d) =ᵐ[μU] ∇ (fun x ↦ ⟪bV k, v n x⟫_ℝ)) := by
      let f : Euc d → ℝ := fun x ↦ ⟪bV k, v n x⟫_ℝ
      have hf_cd : ContDiff ℝ ∞ f := (innerSL ℝ (bV k)).contDiff.comp (hv_cd n)
      have hf_cs : HasCompactSupport f := (hv_cs n).comp_left (inner_zero_right _)
      have hgf_cont : Continuous (∇ f) :=
        (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
          (hf_cd.continuous_fderiv (by simp))
      exact TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
        (hf_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn
        ((hf_cd.continuous.memLp_of_hasCompactSupport hf_cs).restrict (U : Set (Euc d)))
        ((hgf_cont.memLp_of_hasCompactSupport
          ((hf_cs.fderiv ℝ).comp_left (map_zero _))).restrict (U : Set (Euc d)))
    choose Wn hWn_val hWn_grad using hWn_ex
    have hnorm_w1p {w : Euc d → V} (hw_cd : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
        {Ww : TauCeti.W1p volume U p}
        (hval : (TauCeti.W1p.value Ww : Euc d → ℝ) =ᵐ[μU] fun x ↦ ⟪bV k, w x⟫_ℝ)
        (hgrad : (TauCeti.W1p.gradient Ww : Euc d → Euc d) =ᵐ[μU] ∇ (fun x ↦ ⟪bV k, w x⟫_ℝ)) :
        ‖Ww‖ ≤ C * ((eLpNorm w p μU).toReal + (eLpNorm (firstOrderApply A w) p μU).toReal) := by
      have hw_ne : eLpNorm w p μU ≠ ⊤ :=
        ((hw_cd.continuous.memLp_of_hasCompactSupport hw_cs).restrict
          (U : Set (Euc d))).eLpNorm_ne_top
      have hAw_ne : eLpNorm (firstOrderApply A w) p μU ≠ ⊤ :=
        (((contDiff_firstOrderApply A hw_cd).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_firstOrderApply A hw_cs)).restrict (U : Set (Euc d))).eLpNorm_ne_top
      have hval_le : ‖TauCeti.W1p.value Ww‖ ≤ (eLpNorm w p μU).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hval]
        refine ENNReal.toReal_mono hw_ne
          (eLpNorm_mono ((innerSL ℝ (bV k)).continuous.comp hw_cd.continuous).aestronglyMeasurable
            fun x ↦ by simpa [bV.orthonormal.1 k] using abs_real_inner_le_norm (bV k) (w x))
      have hgrad_le : ‖TauCeti.W1p.gradient Ww‖ ≤
          ((d : ℝ) * C₀) * ((eLpNorm w p μU).toReal + (eLpNorm (firstOrderApply A w) p μU).toReal)
          := by
        rw [Lp.norm_def, eLpNorm_congr_ae hgrad]
        have htop : ENNReal.ofReal ((d : ℝ) * C₀) *
            (eLpNorm w p μU + eLpNorm (firstOrderApply A w) p μU) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hw_ne, hAw_ne⟩)
        refine (ENNReal.toReal_mono htop
          (eLpNorm_gradient_le_of_smooth_korn hkorn hw_cd hw_cs k)).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_add hw_ne hAw_ne]
      have hnn : 0 ≤ (eLpNorm (firstOrderApply A w) p μU).toReal := ENNReal.toReal_nonneg
      have := TauCeti.W1p.norm_le_norm_value_add_norm_gradient Ww
      dsimp only [C]; linarith
    have hWn_cauchy : CauchySeq Wn := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have hε' : 0 < ENNReal.ofReal (ε / (5 * C)) := ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hv_u) (ENNReal.ofReal (ε / (5 * C))) hε'
      obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.mp hv_Au) (ENNReal.ofReal (ε / (5 * C))) hε'
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hsub_val : (TauCeti.W1p.value (Wn m - Wn n) : Euc d → ℝ) =ᵐ[μU]
          fun x ↦ ⟪bV k, (v m - v n) x⟫_ℝ := by
        filter_upwards [TauCeti.W1p.value_sub_ae (Wn m) (Wn n), hWn_val m,
          hWn_val n] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, inner_sub_right]
      have hsub_grad : (TauCeti.W1p.gradient (Wn m - Wn n) : Euc d → Euc d) =ᵐ[μU]
          ∇ (fun x ↦ ⟪bV k, (v m - v n) x⟫_ℝ) := by
        filter_upwards [TauCeti.W1p.gradient_sub_ae (Wn m) (Wn n),
          hWn_grad m, hWn_grad n] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        have heq : (fun z ↦ ⟪bV k, (v m - v n) z⟫_ℝ) =
            fun z ↦ ⟪bV k, v m z⟫_ℝ - ⟪bV k, v n z⟫_ℝ := funext fun z ↦ by simp [inner_sub_right]
        have hfm : DifferentiableAt ℝ (fun z ↦ ⟪bV k, v m z⟫_ℝ) x :=
          ((innerSL ℝ (bV k)).contDiff.comp (hv_cd m)).differentiable (by simp) x
        have hfn : DifferentiableAt ℝ (fun z ↦ ⟪bV k, v n z⟫_ℝ) x :=
          ((innerSL ℝ (bV k)).contDiff.comp (hv_cd n)).differentiable (by simp) x
        have hsub_g : HasGradientAt (fun z ↦ ⟪bV k, v m z⟫_ℝ - ⟪bV k, v n z⟫_ℝ)
            (∇ (fun z ↦ ⟪bV k, v m z⟫_ℝ) x - ∇ (fun z ↦ ⟪bV k, v n z⟫_ℝ) x) x := by
          rw [hasGradientAt_iff_hasFDerivAt, map_sub]
          exact hfm.hasGradientAt.hasFDerivAt.fun_sub hfn.hasGradientAt.hasFDerivAt
        rw [heq, hsub_g.gradient]
      have hdiff_v : eLpNorm (v m - v n) p μU ≤
          ENNReal.ofReal (ε / (5 * C)) + ENNReal.ofReal (ε / (5 * C)) := by
        have hrew : (v m - v n) = (fun x ↦ v m x - u x) + -(fun x ↦ v n x - u x) :=
          funext fun x ↦ by simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; abel
        rw [hrew]
        refine (eLpNorm_add_le Fact.out).trans (add_le_add (hN₁ m (le_of_max_le_left hm)) ?_)
        rw [eLpNorm_neg]; exact hN₁ n (le_of_max_le_left hn)
      have hdiff_Av : eLpNorm (firstOrderApply A (v m - v n)) p μU ≤
          ENNReal.ofReal (ε / (5 * C)) + ENNReal.ofReal (ε / (5 * C)) := by
        have hlin : firstOrderApply A (v m - v n) =
            (fun x ↦ firstOrderApply A (v m) x - u.weakDerivLp x) +
            -(fun x ↦ firstOrderApply A (v n) x - u.weakDerivLp x) := funext fun x ↦ by
          have hadd := firstOrderApply_add A ((hv_cd m).differentiable (by simp) x)
            ((hv_cd n).differentiable (by simp) x).neg
          rw [sub_eq_add_neg, hadd, firstOrderApply_neg]; simp only [Pi.add_apply,
            Pi.neg_apply]; abel
        rw [hlin]
        refine (eLpNorm_add_le Fact.out).trans (add_le_add (hN₂ m (le_of_max_le_right hm)) ?_)
        rw [eLpNorm_neg]; exact hN₂ n (le_of_max_le_right hn)
      have htop : ENNReal.ofReal (ε / (5 * C)) + ENNReal.ofReal (ε / (5 * C)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
      have htoReal_v := (ENNReal.toReal_mono htop hdiff_v).trans_eq (by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)])
      have htoReal_Av := (ENNReal.toReal_mono htop hdiff_Av).trans_eq (by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)])
      have hle := hnorm_w1p ((hv_cd m).sub (hv_cd n)) ((hv_cs m).sub (hv_cs n)) hsub_val hsub_grad
      calc ‖Wn m - Wn n‖
          ≤ C * ((eLpNorm (v m - v n) p μU).toReal +
              (eLpNorm (firstOrderApply A (v m - v n)) p μU).toReal) := hle
        _ ≤ C * ((ε / (5 * C) + ε / (5 * C)) + (ε / (5 * C) + ε / (5 * C))) :=
            mul_le_mul_of_nonneg_left (add_le_add htoReal_v htoReal_Av) hC_pos.le
        _ = (4 / 5 : ℝ) * ε := by field_simp [hC_pos.ne']; ring
        _ < ε := by linarith
    obtain ⟨Wk, hWk_tend⟩ := cauchySeq_tendsto_of_complete hWn_cauchy
    refine ⟨Wk, ?_, ?_⟩
    · have huk_mem : MemLp (fun x ↦ ⟪bV k, u x⟫_ℝ) p μU :=
        u.memLp.continuousLinearMap_comp (innerSL ℝ (bV k))
      have hval_tend1 := (TauCeti.W1p.tendsto_iff_value_gradient.mp hWk_tend).1
      have hval_tend2 : Tendsto (fun n ↦ TauCeti.W1p.value (Wn n)) atTop
          (𝓝 (huk_mem.toLp (fun x ↦ ⟪bV k, u x⟫_ℝ))) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_u (fun _ ↦ zero_le)
          fun n ↦ ?_
        have hae : ((TauCeti.W1p.value (Wn n) : Euc d → ℝ) -
            (huk_mem.toLp (fun x ↦ ⟪bV k, u x⟫_ℝ) : Euc d → ℝ)) =ᵐ[μU]
            fun x ↦ ⟪bV k, v n x - u x⟫_ℝ := by
          filter_upwards [hWn_val n, huk_mem.coeFn_toLp] with x h1 h2
          rw [Pi.sub_apply, h1, h2, inner_sub_right]
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_mono ((innerSL ℝ (bV k)).continuous.comp_aestronglyMeasurable
          ((hv_cd n).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable))
          fun x ↦ by simpa [bV.orthonormal.1 k] using abs_real_inner_le_norm (bV k) (v n x - u x)
      rw [tendsto_nhds_unique hval_tend1 hval_tend2]; exact huk_mem.coeFn_toLp
    · have hvn_mem (n : ℕ) : MemLp (v n) p μU :=
        ((hv_cd n).continuous.memLp_of_hasCompactSupport (hv_cs n)).restrict (U : Set (Euc d))
      have hAvn_mem (n : ℕ) : MemLp (firstOrderApply A (v n)) p μU :=
        ((contDiff_firstOrderApply A (hv_cd n)).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_firstOrderApply A (hv_cs n))).restrict (U : Set (Euc d))
      have hvn_tend : Tendsto (fun n ↦ (eLpNorm (v n) p μU).toReal) atTop (𝓝 ‖u.toLp‖) := by
        have hLp : Tendsto (fun n ↦ (hvn_mem n).toLp (v n)) atTop (𝓝 u.toLp) := by
          rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
          refine hv_u.congr fun n ↦ eLpNorm_congr_ae ?_
          filter_upwards [(hvn_mem n).coeFn_toLp] with x hx; rw [Pi.sub_apply, hx]
        exact hLp.norm.congr fun n ↦ by rw [Lp.norm_def, eLpNorm_congr_ae (hvn_mem n).coeFn_toLp]
      have hAvn_tend : Tendsto (fun n ↦ (eLpNorm (firstOrderApply A (v n)) p μU).toReal)
          atTop (𝓝 ‖u.weakDerivLp‖) := by
        have hLp : Tendsto (fun n ↦ (hAvn_mem n).toLp (firstOrderApply A (v n))) atTop
            (𝓝 u.weakDerivLp) := by
          rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
          refine hv_Au.congr fun n ↦ eLpNorm_congr_ae ?_
          filter_upwards [(hAvn_mem n).coeFn_toLp] with x hx; rw [Pi.sub_apply, hx]
        exact hLp.norm.congr fun n ↦ by rw [Lp.norm_def, eLpNorm_congr_ae (hAvn_mem n).coeFn_toLp]
      have hRHS_tend : Tendsto (fun n ↦ C * ((eLpNorm (v n) p μU).toReal +
          (eLpNorm (firstOrderApply A (v n)) p μU).toReal)) atTop (𝓝 (C * ‖u‖)) := by
        rw [WAp.norm_def u]; exact (hvn_tend.add hAvn_tend).const_mul C
      exact le_of_tendsto_of_tendsto hWk_tend.norm hRHS_tend
        (Eventually.of_forall fun n ↦ hnorm_w1p (hv_cd n) (hv_cs n) (hWn_val n) (hWn_grad n))
  choose W_u hW_val hW_norm using hcoord
  exact ⟨W_u, hW_val, hW_norm⟩

end DensityEmbedding

end PaperLib.OperatorBV

end
