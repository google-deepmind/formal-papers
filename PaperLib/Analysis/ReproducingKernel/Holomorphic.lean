/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.PositiveDefinite.KernelOperations
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Combinatorics.Analytic.Pringsheim
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Holomorphic Reproducing Kernels, Restriction Isometries, and Diagonal Convergence Domains

Several-complex-variables theory for reproducing kernel Hilbert spaces and diagonal power-series
kernels on domains in $\mathbb{C}^g$: zero-set avoidance for finite families of holomorphic
functions, locally uniform holomorphic limits, sesqui-holomorphic kernels
`Complex.IsHolomorphicKernelOn`, reproducing-kernel and evaluation-map holomorphy, canonical
restriction isometry and unique contractive multiplier extension across open subdomains, diagonal
kernels `Complex.diagSeriesKernel` on their maximal open convergence domain
`Complex.diagConvDomain`, multivariate Pringsheim's theorem on the unit polydisc, Pringsheim
maximality of `Complex.diagConvDomain`, and explicit Szegő and monomial witnesses on `Fin 1 → ℂ`.

## Main declarations

* `Complex.exists_mem_forall_ne_zero_of_differentiableOn`,
  `Complex.analyticOnNhd_of_tendstoLocallyUniformlyOn`: zero-set avoidance and locally uniform
  holomorphic limits.
* `Complex.IsHolomorphicKernelOn`, `Complex.differentiableOn_of_rkhs_isHolomorphicKernelOn`,
  `Complex.differentiableOn_eval_of_rkhs_isHolomorphicKernelOn`,
  `Complex.restrictEquivOfIsHolomorphicKernelOn`,
  `Complex.differentiableOn_of_posSemidef_multiplier`,
  `Complex.existsUnique_multiplier_extension_of_isHolomorphicKernelOn`: sesqui-holomorphic kernels,
  unitary restriction of reproducing kernel Hilbert spaces, and unique contractive multiplier
  extension.
* `Complex.diagSeriesKernel`, `Complex.diagConvDomain`, `Complex.isOpen_diagConvDomain`,
  `Complex.isCompleteReinhardt_diagConvDomain`, `Complex.isConnected_diagConvDomain`,
  `Complex.summable_diagSeriesKernel_of_mem_diagConvDomain`,
  `Complex.isHolomorphicKernelOn_diagSeriesKernel`: diagonal power-series kernels and their open
  complete Reinhardt convergence domains.
* `Complex.exists_gt_one_summable_of_holomorphic_at_one`,
  `Complex.subset_diagConvDomain_of_eqOn`,
  `Complex.subset_diagConvDomain_of_isHolomorphicKernelOn`: multivariate Pringsheim's theorem and
  maximality of `Complex.diagConvDomain`.
* `Complex.diagConvDomain_const_one_finOne`, `Complex.diagSeriesKernel_const_one_finOne`,
  `Complex.isHolomorphicKernelOn_const_one_finOne`, `Complex.diagConvDomain_two_at_one_finOne`:
  explicit one-variable Szegő and monomial kernel witnesses.

## References

* Scott McCullough, Georgios Tsikalas, *The complete Pick property for pairs of kernels and
  Shimorin's factorization*, arXiv:2405.16319 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal

namespace Complex

/-! ### 1. Zero-Set Avoidance and Holomorphic Limit Infrastructure -/

section ZeroSetAvoidance

/-- **Zero-set avoidance for finitely many nonzero holomorphic functions.** On an open,
preconnected, nonempty subset `Ω` of a complex normed space `E`, any finite family of
complex-differentiable functions `f i : E → ℂ`, none of which vanishes identically on `Ω`, admits
a common point `z ∈ Ω` where every `f i z ≠ 0`. -/
theorem exists_mem_forall_ne_zero_of_differentiableOn
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    {f : ι → E → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) Ω)
    (hnonzero : ∀ i, ∃ z ∈ Ω, f i z ≠ 0) :
    ∃ z ∈ Ω, ∀ i, f i z ≠ 0 := by
  classical
  cases nonempty_fintype ι
  let U : ι → Set E := fun i ↦ {z ∈ Ω | f i z ≠ 0}
  have hU_open (i : ι) : IsOpen (U i) := by
    rw [show U i = Ω ∩ f i ⁻¹' ({0}ᶜ : Set ℂ) from by ext z; simp [U]]
    exact (hf i).continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hU_meet (i : ι) {V : Set E} (hV_open : IsOpen V) (hV_sub : V ⊆ Ω) (hV_ne : V.Nonempty) :
      (V ∩ U i).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; obtain ⟨z₀, hz₀⟩ := hV_ne
    have hev : f i =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hV_open.mem_nhds hz₀] with z hz
      by_contra hfz; have hm : z ∈ V ∩ U i := ⟨hz, hV_sub hz, hfz⟩; rw [hempty] at hm; exact hm
    obtain ⟨w, hwΩ, hfw⟩ := hnonzero i
    exact hfw (forall_eq_of_eventuallyEq_nhds_of_differentiableOn
      hΩ hconn (hf i) (hV_sub hz₀) hev w hwΩ)
  have hfin : ∀ s : Finset ι, IsOpen (Ω ∩ ⋂ i ∈ s, U i) ∧ (Ω ∩ ⋂ i ∈ s, U i).Nonempty := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using ⟨hΩ, hne⟩
    | @insert a s _ ih =>
      have hEq : Ω ∩ ⋂ i ∈ insert a s, U i = (Ω ∩ ⋂ i ∈ s, U i) ∩ U a := by
        ext z; simp only [mem_inter_iff, mem_iInter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i hi ↦ h2 i (Or.inr hi)⟩, h2 a (Or.inl rfl)⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun i hi ↦ hi.elim (fun h ↦ h ▸ h3) (h2 i)⟩⟩
      exact hEq ▸ ⟨ih.1.inter (hU_open a), hU_meet a ih.1 inter_subset_left ih.2⟩
  obtain ⟨z, hzΩ, hzU⟩ := (hfin Finset.univ).2
  exact ⟨z, hzΩ, fun i ↦ (mem_iInter.mp (mem_iInter.mp hzU i) (Finset.mem_univ i)).2⟩

/-- A locally uniform limit of Banach-valued complex-differentiable maps on an open subset of
`Fin g → ℂ` is complex-analytic on that open set. -/
theorem analyticOnNhd_of_tendstoLocallyUniformlyOn {g : ℕ} {V κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {l : Filter κ} [l.NeBot]
    {Ω : Set (Fin g → ℂ)} (hΩ : IsOpen Ω) {F : κ → (Fin g → ℂ) → V} {f : (Fin g → ℂ) → V}
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) Ω) (hconv : TendstoLocallyUniformlyOn F f l Ω) :
    AnalyticOnNhd ℂ f Ω := by
  refine (hconv.continuousOn (hF.mono fun n hn ↦ hn.continuousOn).frequently
    ).analyticOnNhd_of_differentiableAt_update hΩ fun y hy i ↦ ?_
  let φ : ℂ → (Fin g → ℂ) := Function.update y i
  have hφ_cont : Continuous φ := continuous_const.update i continuous_id
  have hyU : y i ∈ φ ⁻¹' Ω := by
    change Function.update y i (y i) ∈ Ω; simpa only [Function.update_eq_self] using hy
  have hFφ : ∀ᶠ n in l, DifferentiableOn ℂ (F n ∘ φ) (φ ⁻¹' Ω) := hF.mono fun n hn x hx ↦ by
    simpa only [φ, Function.comp_def, Function.update_idem, Function.update_self] using
      ((hn.differentiableAt (hΩ.mem_nhds hx)).comp_update i).differentiableWithinAt
  exact ((hconv.comp φ (mapsTo_preimage φ Ω) hφ_cont.continuousOn).differentiableOn
    hFφ (hΩ.preimage hφ_cont)).differentiableAt ((hΩ.preimage hφ_cont).mem_nhds hyU)

end ZeroSetAvoidance

/-! ### 2. Holomorphic Kernels, RKHS Holomorphy, Restriction Isometry, and Multipliers -/

section HolomorphicKernelAPI

variable {g : ℕ} {Ω Ω' : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}

/-- A scalar kernel `k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ` is a *holomorphic kernel on `Ω`* if it is
positive semidefinite on `Ω` and `(z, w) ↦ k z (star w)` is complex differentiable on
`Ω ×ˢ (star '' Ω)`. -/
def IsHolomorphicKernelOn (Ω : Set (Fin g → ℂ)) (k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) : Prop :=
  Matrix.PosSemidef (fun x y : Ω ↦ k x y) ∧
    DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ k p.1 (star p.2)) (Ω ×ˢ (star '' Ω))

/-- Definitional unfolding of `Complex.IsHolomorphicKernelOn`. -/
theorem isHolomorphicKernelOn_def (Ω : Set (Fin g → ℂ)) (k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) :
    IsHolomorphicKernelOn Ω k = (Matrix.PosSemidef (fun x y : Ω ↦ k x y) ∧
      DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ k p.1 (star p.2))
        (Ω ×ˢ (star '' Ω))) := by rw [IsHolomorphicKernelOn]

/-- A holomorphic kernel on `Ω` is positive semidefinite on `Ω`. -/
theorem IsHolomorphicKernelOn.posSemidef (hk : IsHolomorphicKernelOn Ω k) :
    Matrix.PosSemidef (fun x y : Ω ↦ k x y) := hk.1

/-- Fixing `w ∈ Ω`, a holomorphic kernel `k` is complex differentiable in its first variable. -/
theorem IsHolomorphicKernelOn.differentiableOn_left (hk : IsHolomorphicKernelOn Ω k)
    {w : Fin g → ℂ} (hw : w ∈ Ω) : DifferentiableOn ℂ (fun z : Fin g → ℂ ↦ k z w) Ω :=
  (hk.2.comp (differentiable_id.prodMk (differentiable_const (star w))).differentiableOn
    fun z hz ↦ ⟨hz, ⟨w, hw, rfl⟩⟩).congr fun _ _ ↦ by simp

/-- A holomorphic kernel `k` on `Ω` is jointly continuous on `Ω ×ˢ Ω`. -/
theorem IsHolomorphicKernelOn.continuousOn (hk : IsHolomorphicKernelOn Ω k) :
    ContinuousOn (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ k p.1 p.2) (Ω ×ˢ Ω) :=
  (hk.2.continuousOn.comp (continuous_fst.prodMk (continuous_star.comp continuous_snd)).continuousOn
    (show MapsTo (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ (p.1, star p.2)) (Ω ×ˢ Ω) (Ω ×ˢ (star '' Ω))
      from fun p hp ↦ ⟨hp.1, ⟨p.2, hp.2, rfl⟩⟩)).congr fun _ _ ↦ by simp

/-- The diagonal `z ↦ k z z` of a holomorphic kernel `k` on `Ω` is continuous on `Ω`. -/
theorem IsHolomorphicKernelOn.continuousOn_diag (hk : IsHolomorphicKernelOn Ω k) :
    ContinuousOn (fun z : Fin g → ℂ ↦ k z z) Ω :=
  hk.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn fun _ hz ↦ ⟨hz, hz⟩

/-- Restriction of a holomorphic kernel to a subset `Ω' ⊆ Ω`. -/
theorem IsHolomorphicKernelOn.mono (hk : IsHolomorphicKernelOn Ω k) (hsub : Ω' ⊆ Ω) :
    IsHolomorphicKernelOn Ω' k :=
  ⟨hk.1.submatrix fun x : Ω' ↦ ⟨x.val, hsub x.property⟩,
    hk.2.mono (Set.prod_mono hsub (Set.image_mono hsub))⟩

/-- Scaling a holomorphic kernel by a nonnegative real scalar yields a holomorphic kernel. -/
theorem IsHolomorphicKernelOn.smul_of_nonneg (hk : IsHolomorphicKernelOn Ω k) {r : ℝ} (hr : 0 ≤ r) :
    IsHolomorphicKernelOn Ω (fun z w ↦ (r : ℂ) * k z w) :=
  ⟨(show (fun x y : Ω ↦ (r : ℂ) * k x.val y.val) =
      (r : ℂ) • (fun x y : Ω ↦ k x.val y.val) from rfl) ▸
    hk.1.smul (RCLike.ofReal_nonneg (K := ℂ) |>.mpr hr), (differentiableOn_const (r : ℂ)).mul hk.2⟩

end HolomorphicKernelAPI

section RKHSAndRestriction

/-- Tensoring a scalar positive-semidefinite kernel `K : Matrix X X ℂ` with the identity operator on
a complete complex Hilbert space `V` yields a positive-semidefinite operator-valued kernel. -/
theorem posSemidef_smul_id_of_posSemidef {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {K : Matrix X X ℂ} (hK : K.PosSemidef) :
    (Matrix.of fun x y : X ↦ K x y • ContinuousLinearMap.id ℂ V).PosSemidef := by
  classical
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v
    have hsymm : star (K y x) = K x y := hK.isHermitian.apply x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint,
      map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)), ContinuousLinearMap.adjoint_id,
      starRingEnd_apply, hsymm]
  · let W : Submodule ℂ V := Submodule.span ℂ (vv.support.image vv : Set V)
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
    let b := stdOrthonormalBasis ℂ W
    have hinner (x x' : X) (hx : x ∈ vv.support) (hx' : x' ∈ vv.support) : ⟪vv x, vv x'⟫_ℂ =
        ∑ i : Fin (Module.finrank ℂ W), star ⟪(b i : V), vv x⟫_ℂ * ⟪(b i : V), vv x'⟫_ℂ := by
      have h := (b.sum_inner_mul_inner ⟨vv x, Submodule.subset_span (Finset.mem_image_of_mem vv hx)⟩
        ⟨vv x', Submodule.subset_span (Finset.mem_image_of_mem vv hx')⟩).symm
      refine (show ⟪vv x, vv x'⟫_ℂ = _ from h).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      change ⟪vv x, (b i : V)⟫_ℂ * ⟪(b i : V), vv x'⟫_ℂ = _
      rw [← inner_conj_symm, starRingEnd_apply]
    have hsymm (x x' : X) : star (K x' x) = K x x' := hK.isHermitian.apply x x'
    have hsum_eq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
          ⟪(Matrix.of (fun a b : X ↦ K a b • ContinuousLinearMap.id ℂ V) x' x) w, w'⟫_ℂ) =
        ∑ i : Fin (Module.finrank ℂ W), ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
          star ⟪(b i : V), vv x⟫_ℂ * K x x' * ⟪(b i : V), vv x'⟫_ℂ := by
      simp only [Finsupp.sum, Matrix.of_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, inner_smul_left, starRingEnd_apply, hsymm]
      trans ∑ x ∈ vv.support, ∑ x' ∈ vv.support, ∑ i : Fin (Module.finrank ℂ W),
          star ⟪(b i : V), vv x⟫_ℂ * K x x' * ⟪(b i : V), vv x'⟫_ℂ
      · exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun x' hx' ↦ by
          rw [hinner x x' hx hx', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]; conv_lhs => enter [2, x']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsum_eq, map_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
    let c : X →₀ ℂ := vv.mapRange (fun w ↦ ⟪(b i : V), w⟫_ℂ) (inner_zero_right _)
    have hquad : (∑ x ∈ vv.support, ∑ x' ∈ vv.support,
          star ⟪(b i : V), vv x⟫_ℂ * K x x' * ⟪(b i : V), vv x'⟫_ℂ) =
        c.sum fun x z ↦ c.sum fun x' w ↦ star z * K x x' * w := by
      rw [Finsupp.sum_of_support_subset c Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Finsupp.sum_of_support_subset c Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
        exact Finset.sum_congr rfl fun x' _ ↦ by simp [c]
    exact hquad ▸ (RCLike.nonneg_iff.mp (hK.2 c)).1

/-- Every element of a vector-valued reproducing kernel Hilbert space associated with a holomorphic
kernel on an open set `Ω ⊆ Fin g → ℂ` is complex differentiable on `Ω` (expressed via any ambient
extension `F : (Fin g → ℂ) → V` agreeing with `f` on `Ω`). -/
theorem differentiableOn_of_rkhs_isHolomorphicKernelOn
    {g : ℕ} {Ω : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω V]
    (hΩ : IsOpen Ω) (hk : IsHolomorphicKernelOn Ω k)
    (hker : ∀ x y : Ω, RKHS.kernel H x y = k x.val y.val • ContinuousLinearMap.id ℂ V)
    (f : H) {F : (Fin g → ℂ) → V} (hF : ∀ x : Ω, F x.val = f x) :
    DifferentiableOn ℂ F Ω := by
  classical
  let extFun : H → (Fin g → ℂ) → V := fun h z ↦ if hz : z ∈ Ω then h ⟨z, hz⟩ else 0
  let S : Submodule ℂ H := Submodule.span ℂ {RKHS.kerFun H w v | (w : Ω) (v : V)}
  have hS_diff : ∀ h ∈ S, DifferentiableOn ℂ (extFun h) Ω := fun h hh ↦ by
    induction hh using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨w, v, rfl⟩
      exact ((hk.differentiableOn_left w.property).smul_const v).congr fun z hz ↦ by
        simp [extFun, hz, RKHS.kerFun_apply, hker]
    | zero => exact (differentiableOn_const (0 : V)).congr fun z hz ↦ by simp [extFun, hz]
    | add _ _ _ _ hx hy => exact (hx.add hy).congr fun z hz ↦ by simp [extFun, hz]
    | smul a _ _ hx => exact (hx.const_smul a).congr fun z hz ↦ by simp [extFun, hz]
  obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp (show f ∈ closure (S : Set H) from by
    change f ∈ (S.topologicalClosure : Set H); rw [RKHS.kerFun_dense (H := H)]; trivial)
  have hconv : TendstoLocallyUniformlyOn (fun n ↦ extFun (u n)) (extFun f) atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]; intro K hKΩ hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hk.continuousOn_diag.mono hKΩ)
    have hker_bound : ∀ x ∈ (Subtype.val ⁻¹' K : Set Ω), ‖RKHS.kerFun H x‖ ≤ √(max M 0) :=
      fun x hx ↦ by
        rw [RKHS.norm_kerFun_eq_sqrt_norm_kernel, hker x x]; refine Real.sqrt_le_sqrt ?_
        calc ‖k x.val x.val • ContinuousLinearMap.id ℂ V‖
            = ‖k x.val x.val‖ * ‖ContinuousLinearMap.id ℂ V‖ := norm_smul _ _
          _ ≤ ‖k x.val x.val‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
              (norm_nonneg _)
          _ ≤ max M 0 := by rw [mul_one]; exact (hM x.val hx).trans (le_max_left _ _)
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (RKHS.tendstoUniformlyOn_of_norm_kerFun_le hker_bound hu_lim)
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (hunif ε hε).mono fun n hn z hzK ↦ by
      simpa only [extFun, hKΩ hzK, ↓reduceDIte] using hn ⟨z, hKΩ hzK⟩ hzK
  exact (analyticOnNhd_of_tendstoLocallyUniformlyOn hΩ
    (Eventually.of_forall fun n ↦ hS_diff (u n) (huS n)) hconv).differentiableOn.congr
      fun z hz ↦ by simpa only [extFun, hz, ↓reduceDIte] using hF ⟨z, hz⟩

/-- The point-evaluation operator `z ↦ RKHS.eval H z` of a reproducing kernel Hilbert space
associated with a holomorphic kernel on an open set `Ω ⊆ Fin g → ℂ` is complex differentiable on
`Ω` with respect to the operator norm on `H →L[ℂ] V`. -/
theorem differentiableOn_eval_of_rkhs_isHolomorphicKernelOn
    {g : ℕ} {Ω : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω V]
    (hΩ : IsOpen Ω) (hk : IsHolomorphicKernelOn Ω k)
    (hker : ∀ x y : Ω, RKHS.kernel H x y = k x.val y.val • ContinuousLinearMap.id ℂ V)
    {E : (Fin g → ℂ) → (H →L[ℂ] V)} (hE : ∀ x : Ω, E x.val = RKHS.eval H x) :
    DifferentiableOn ℂ E Ω := by
  classical
  have hker_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2) := by
    rw [show (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2) =
        fun p ↦ k p.1.val p.2.val • ContinuousLinearMap.id ℂ V from funext fun p ↦ hker p.1 p.2]
    exact (hk.continuousOn.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) fun p ↦ ⟨p.1.property, p.2.property⟩).smul
          continuous_const
  have hE_cont : ContinuousOn E Ω := by
    rw [continuousOn_iff_continuous_domRestrict,
      show Ω.domRestrict E = fun x : Ω ↦ RKHS.eval H x from funext fun x ↦ hE x]
    exact (RKHS.continuous_kernel_iff_continuous_eval H).mp hker_cont
  refine (hE_cont.analyticOnNhd_of_differentiableAt_update hΩ fun y hy i ↦ ?_).differentiableOn
  let φ : ℂ → (Fin g → ℂ) := Function.update y i
  have hφ_cont : Continuous φ := continuous_const.update i continuous_id
  have hyU : y i ∈ φ ⁻¹' Ω := by
    change Function.update y i (y i) ∈ Ω; simpa only [Function.update_eq_self] using hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hΩ.preimage hφ_cont) (y i) hyU
  set R : ℝ := r / 2; have hR : 0 < R := half_pos hr
  have hclosed_sub : closedBall (y i) R ⊆ φ ⁻¹' Ω :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hci : CircleIntegrable (E ∘ φ) (y i) R :=
    ((hE_cont.comp hφ_cont.continuousOn hclosed_sub).mono
      sphere_subset_closedBall).circleIntegrable hR.le
  let G : ℂ → (H →L[ℂ] V) := fun w ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ ζ in C(y i, R), (ζ - w)⁻¹ • E (φ ζ)
  have hG_diff : DifferentiableAt ℂ G (y i) :=
    ((Complex.hasDerivAt_circleIntegral_sub_inv_smul (w := y i) hci
      (by simp [mem_sphere_iff_norm, abs_of_pos hR, hR.ne])).differentiableAt.const_smul
      (2 * Real.pi * Complex.I : ℂ)⁻¹)
  refine hG_diff.congr_of_eventuallyEq (Filter.EventuallyEq.symm ?_)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw; ext f
  have hcomm : (∮ ζ in C(y i, R), (ζ - w)⁻¹ • E (φ ζ)) f =
      ∮ ζ in C(y i, R), (ζ - w)⁻¹ • (E (φ ζ) f) := by
    let L : (H →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V f
    have hw_not : w ∉ sphere (y i) |R| := fun hws ↦ by
      rw [mem_sphere_iff_norm, abs_of_pos hR] at hws; rw [mem_ball, dist_eq_norm] at hw; linarith
    have hint : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap (y i) R) θ •
        ((circleMap (y i) R θ - w)⁻¹ • E (φ (circleMap (y i) R θ))))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      simpa only [CircleIntegrable, circleIntegral, zpow_neg_one, Function.comp_apply] using
        (hci.sub_zpow_smul (-1 : ℤ) hw_not).out
    change L (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap (y i) R) θ •
      ((circleMap (y i) R θ - w)⁻¹ • E (φ (circleMap (y i) R θ)))) = _
    rw [← L.intervalIntegral_comp_comm hint]; simp [circleIntegral, L]
  have hf_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ E (φ ζ) f) (closedBall (y i) R) := by
    have h1 := differentiableOn_of_rkhs_isHolomorphicKernelOn hΩ hk hker f
      (F := fun z ↦ E z f) fun x ↦ by rw [hE x, RKHS.eval_apply]
    exact fun ζ hζ ↦ by
      simpa only [φ, Function.comp_def, Function.update_idem, Function.update_self] using
        ((h1.differentiableAt (hΩ.mem_nhds (hclosed_sub hζ))).comp_update i).differentiableWithinAt
  simp only [G, FunLike.coe_smul, Pi.smul_apply, hcomm, hf_diff.circleIntegral_sub_inv_smul hw,
    smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]; rfl

section RestrictEquiv

variable {g : ℕ} {Δ Ω : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
  {V HΔ HΩ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup HΔ] [InnerProductSpace ℂ HΔ] [CompleteSpace HΔ] [RKHS ℂ HΔ Δ V]
  [NormedAddCommGroup HΩ] [InnerProductSpace ℂ HΩ] [CompleteSpace HΩ] [RKHS ℂ HΩ Ω V]

private lemma pullbackKer_eq_bot_of_isHolomorphicKernelOn (hΔ_open : IsOpen Δ)
    (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩΔ : Ω ⊆ Δ)
    (hk : IsHolomorphicKernelOn Δ k)
    (hkerΔ : ∀ x y : Δ, RKHS.kernel HΔ x y = k x.val y.val • ContinuousLinearMap.id ℂ V) :
    RKHS.pullbackKer HΔ (fun x : Ω ↦ (⟨x.val, hΩΔ x.property⟩ : Δ)) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  have hfΩ : ∀ x : Ω, f ⟨x.val, hΩΔ x.property⟩ = 0 := RKHS.mem_pullbackKer_iff.mp hf
  let F : (Fin g → ℂ) → V := fun z ↦ if hz : z ∈ Δ then f ⟨z, hz⟩ else 0
  have hF_an : AnalyticOnNhd ℂ F Δ := (differentiableOn_of_rkhs_isHolomorphicKernelOn hΔ_open hk
    hkerΔ f (F := F) fun x ↦ by simp [F, x.property]).analyticOnNhd_of_finiteDimensional hΔ_open
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  have hev : F =ᶠ[𝓝 z₀] (0 : (Fin g → ℂ) → V) := by
    filter_upwards [hΩ_open.mem_nhds hz₀] with z hz
    simp only [F, hΩΔ hz, ↓reduceDIte, hfΩ ⟨z, hz⟩, Pi.zero_apply]
  have hzero := hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΔ_conn (hΩΔ hz₀) hev
  refine RKHS.ext fun x ↦ ?_
  have hx : F x.val = f x := by simp [F, x.property]
  rw [RKHS.coe_zero, Pi.zero_apply, ← hx]; exact hzero x.property

/-- **Holomorphic kernel restriction isometry.** If `Δ ⊆ Fin g → ℂ` is open and
preconnected, `Ω ⊆ Δ` is open and nonempty, and `k` is a holomorphic kernel on `Δ`, then
restriction from `Δ` to `Ω` induces a canonical linear isometric equivalence `HΔ ≃ₗᵢ[ℂ] HΩ`
between the vector-valued reproducing kernel Hilbert spaces over `Δ` and `Ω`. -/
noncomputable def restrictEquivOfIsHolomorphicKernelOn (hΔ_open : IsOpen Δ)
    (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩΔ : Ω ⊆ Δ)
    (hk : IsHolomorphicKernelOn Δ k)
    (hkerΔ : ∀ x y : Δ, RKHS.kernel HΔ x y = k x.val y.val • ContinuousLinearMap.id ℂ V)
    (hkerΩ : ∀ x y : Ω, RKHS.kernel HΩ x y = k x.val y.val • ContinuousLinearMap.id ℂ V) :
    HΔ ≃ₗᵢ[ℂ] HΩ :=
  have hbot := pullbackKer_eq_bot_of_isHolomorphicKernelOn (HΔ := HΔ)
    hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkerΔ
  have hkerP : RKHS.kernel (RKHS.PullbackSpace HΔ (fun x : Ω ↦ (⟨x.val, hΩΔ x.property⟩ : Δ))) =
      RKHS.kernel HΩ := by ext x y v; rw [RKHS.kernel_pullbackSpace, hkerΔ, hkerΩ]
  (RKHS.quotientEquivOfKerEqBot hbot).symm.trans (RKHS.equiv hkerP)

/-- Applying `restrictEquivOfIsHolomorphicKernelOn` restricts functions from `Δ` to `Ω`. -/
@[simp]
theorem restrictEquivOfIsHolomorphicKernelOn_apply (hΔ_open : IsOpen Δ)
    (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩΔ : Ω ⊆ Δ)
    (hk : IsHolomorphicKernelOn Δ k)
    (hkerΔ : ∀ x y : Δ, RKHS.kernel HΔ x y = k x.val y.val • ContinuousLinearMap.id ℂ V)
    (hkerΩ : ∀ x y : Ω, RKHS.kernel HΩ x y = k x.val y.val • ContinuousLinearMap.id ℂ V)
    (f : HΔ) (x : Ω) :
    restrictEquivOfIsHolomorphicKernelOn hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkerΔ hkerΩ f x =
      f ⟨x.val, hΩΔ x.property⟩ := by
  have hbot := pullbackKer_eq_bot_of_isHolomorphicKernelOn (HΔ := HΔ)
    hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkerΔ
  dsimp only [restrictEquivOfIsHolomorphicKernelOn, LinearIsometryEquiv.trans_apply]
  rw [RKHS.coe_equiv, (RKHS.quotientEquivOfKerEqBot hbot).symm_apply_eq.mpr
    (RKHS.quotientEquivOfKerEqBot_mk hbot f).symm, RKHS.pullbackSpace_mk_apply]

end RestrictEquiv

section MultiplierHelpers

variable {X E F Hk Hℓ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk] [RKHS ℂ Hk X E]
  [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ] [RKHS ℂ Hℓ X F]

private lemma re_finsuppSum_multiplier_kernel {k ℓ : X → X → ℂ}
    (hker_k : ∀ x y : X, RKHS.kernel Hk x y = k x y • ContinuousLinearMap.id ℂ E)
    (hker_ℓ : ∀ x y : X, RKHS.kernel Hℓ x y = ℓ x y • ContinuousLinearMap.id ℂ F)
    (Φ : X → (E →L[ℂ] F)) (vv : X →₀ F) :
    RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪(Matrix.of fun z w : X ↦ ℓ z w • ContinuousLinearMap.id ℂ F -
          k z w • (Φ z ∘L (Φ w).adjoint)) x' x w, w'⟫_ℂ) =
      ‖vv.sum fun x w ↦ RKHS.kerFun Hℓ x w‖ ^ 2 -
        ‖vv.sum fun x w ↦ RKHS.kerFun Hk x ((Φ x).adjoint w)‖ ^ 2 := by
  have hentry (x x' : X) (w w' : F) :
      ⟪(ℓ x' x • ContinuousLinearMap.id ℂ F - k x' x • (Φ x' ∘L (Φ x).adjoint)) w, w'⟫_ℂ =
        ⟪RKHS.kernel Hℓ x' x w, w'⟫_ℂ -
          ⟪RKHS.kernel Hk x' x ((Φ x).adjoint w), (Φ x').adjoint w'⟫_ℂ := by
    rw [hker_ℓ, hker_k]; simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
      inner_smul_left, ContinuousLinearMap.adjoint_inner_right, map_smul]
  have hsplit : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪(Matrix.of fun z w : X ↦ ℓ z w • ContinuousLinearMap.id ℂ F -
          k z w • (Φ z ∘L (Φ w).adjoint)) x' x w, w'⟫_ℂ) =
      (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪RKHS.kernel Hℓ x' x w, w'⟫_ℂ) -
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦
          ⟪RKHS.kernel Hk x' x ((Φ x).adjoint w), (Φ x').adjoint w'⟫_ℂ) := by
    simp_rw [Matrix.of_apply, hentry, Finsupp.sum, Finset.sum_sub_distrib]
  rw [hsplit, map_sub, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  congr 2 <;>
    (simp only [Finsupp.sum, sum_inner, inner_sum, RKHS.kernel_inner]; exact Finset.sum_comm)

private lemma exists_multiplier_clm_of_posSemidef {k ℓ : X → X → ℂ}
    (hker_k : ∀ x y : X, RKHS.kernel Hk x y = k x y • ContinuousLinearMap.id ℂ E)
    (hker_ℓ : ∀ x y : X, RKHS.kernel Hℓ x y = ℓ x y • ContinuousLinearMap.id ℂ F)
    {Φ : X → (E →L[ℂ] F)}
    (hΦ : (Matrix.of fun z w : X ↦ ℓ z w • ContinuousLinearMap.id ℂ F -
      k z w • (Φ z ∘L (Φ w).adjoint)).PosSemidef) :
    ∃ M : Hk →L[ℂ] Hℓ, ‖M‖ ≤ 1 ∧ ∀ (f : Hk) (x : X), M f x = Φ x (f x) := by
  let Eℓ : (X →₀ F) →ₗ[ℂ] Hℓ := Finsupp.lsum ℂ fun x ↦ (RKHS.kerFun Hℓ x).toLinearMap
  let EkΦ : (X →₀ F) →ₗ[ℂ] Hk :=
    Finsupp.lsum ℂ fun x ↦ (RKHS.kerFun Hk x ∘L (Φ x).adjoint).toLinearMap
  have hdense : DenseRange Eℓ := by
    change Dense (Eℓ.range : Set Hℓ); rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact top_unique ((RKHS.kerFun_dense Hℓ).symm ▸ Submodule.topologicalClosure_mono
      (Submodule.span_le.mpr fun _ ⟨x, v, h⟩ ↦ ⟨Finsupp.single x v, by simpa [Eℓ] using h⟩))
  have hbound (vv : X →₀ F) : ‖EkΦ vv‖ ≤ 1 * ‖Eℓ vv‖ := by
    have hre := hΦ.re_sum_kernel' vv
    rw [re_finsuppSum_multiplier_kernel hker_k hker_ℓ Φ vv, sub_nonneg] at hre
    change ‖vv.sum fun x w ↦ RKHS.kerFun Hk x ((Φ x).adjoint w)‖ ≤
      1 * ‖vv.sum fun x w ↦ RKHS.kerFun Hℓ x w‖
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
  let S : Hℓ →L[ℂ] Hk := EkΦ.extendOfNorm Eℓ
  have hS_norm : ‖S‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound
  have hS_ker (x : X) (v : F) : S (RKHS.kerFun Hℓ x v) = RKHS.kerFun Hk x ((Φ x).adjoint v) := by
    simpa [S, Eℓ, EkΦ] using LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ (Finsupp.single x v)
  refine ⟨S.adjoint, by rwa [ContinuousLinearMap.adjoint.norm_map], fun f x ↦
    ext_inner_left ℂ fun v ↦ by
      rw [← RKHS.kerFun_inner, ContinuousLinearMap.adjoint_inner_right, hS_ker, RKHS.kerFun_inner,
        ContinuousLinearMap.adjoint_inner_left]⟩

private lemma posSemidef_multiplier_of_clm {k ℓ : X → X → ℂ}
    (hk_herm : (Matrix.of k).IsHermitian) (hℓ_herm : (Matrix.of ℓ).IsHermitian)
    (hker_k : ∀ x y : X, RKHS.kernel Hk x y = k x y • ContinuousLinearMap.id ℂ E)
    (hker_ℓ : ∀ x y : X, RKHS.kernel Hℓ x y = ℓ x y • ContinuousLinearMap.id ℂ F)
    {Φ : X → (E →L[ℂ] F)} {M : Hk →L[ℂ] Hℓ}
    (hM_norm : ‖M‖ ≤ 1) (hM_apply : ∀ (f : Hk) (x : X), M f x = Φ x (f x)) :
    (Matrix.of fun z w : X ↦ ℓ z w • ContinuousLinearMap.id ℂ F -
      k z w • (Φ z ∘L (Φ w).adjoint)).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v
    have hk_symm : star (k y x) = k x y := hk_herm.apply x y
    have hℓ_symm : star (ℓ y x) = ℓ x y := hℓ_herm.apply x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint,
      map_sub, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)), ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, starRingEnd_apply,
      hk_symm, hℓ_symm]
  · rw [re_finsuppSum_multiplier_kernel hker_k hker_ℓ Φ vv, sub_nonneg]
    have hadj_ker (x : X) (v : F) :
        M.adjoint (RKHS.kerFun Hℓ x v) = RKHS.kerFun Hk x ((Φ x).adjoint v) :=
      ext_inner_right ℂ fun f ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, RKHS.kerFun_inner, RKHS.kerFun_inner, hM_apply,
          ContinuousLinearMap.adjoint_inner_left]
    have hmap : M.adjoint (vv.sum fun x v ↦ RKHS.kerFun Hℓ x v) =
        vv.sum fun x v ↦ RKHS.kerFun Hk x ((Φ x).adjoint v) := by simp [map_finsuppSum, hadj_ker]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [← hmap]
    exact (M.adjoint.le_opNorm _).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _))

end MultiplierHelpers
private abbrev smulIdKernel {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (k : X → X → ℂ) : Matrix X X (V →L[ℂ] V) :=
  Matrix.of fun x y ↦ k x y • ContinuousLinearMap.id ℂ V

private lemma kernel_ofKernel_smulId {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (k : X → X → ℂ) [Fact (smulIdKernel (V := V) k).PosSemidef] (x y : X) :
    RKHS.kernel (RKHS.OfKernel (smulIdKernel (V := V) k)) x y =
      k x y • ContinuousLinearMap.id ℂ V := by rw [RKHS.OfKernel.kernel_ofKernel]; rfl

/-- Every contractive operator-valued multiplier between two holomorphic kernels on an open set
`Δ ⊆ Fin g → ℂ` (with `k z z ≠ 0` on `Δ`) is automatically complex differentiable on `Δ` with
respect to the operator norm (expressed via any ambient extension `Ψ` agreeing with `Φ` on `Δ`). -/
theorem differentiableOn_of_posSemidef_multiplier
    {g : ℕ} {Δ : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hΔ_open : IsOpen Δ) (hk : IsHolomorphicKernelOn Δ k) (hk_diag : ∀ z ∈ Δ, k z z ≠ 0)
    (hℓ : IsHolomorphicKernelOn Δ ℓ) {Φ : Δ → (E →L[ℂ] F)}
    (hΦ : (Matrix.of fun z w : Δ ↦ ℓ z.val w.val • ContinuousLinearMap.id ℂ F -
      k z.val w.val • (Φ z ∘L (Φ w).adjoint)).PosSemidef)
    {Ψ : (Fin g → ℂ) → (E →L[ℂ] F)} (hΨ : ∀ x : Δ, Ψ x.val = Φ x) :
    DifferentiableOn ℂ Ψ Δ := by
  classical
  let Kk := smulIdKernel (V := E) (fun x y : Δ ↦ k x.val y.val)
  let Kℓ := smulIdKernel (V := F) (fun x y : Δ ↦ ℓ x.val y.val)
  let : Fact Kk.PosSemidef := ⟨posSemidef_smul_id_of_posSemidef hk.posSemidef⟩
  let : Fact Kℓ.PosSemidef := ⟨posSemidef_smul_id_of_posSemidef hℓ.posSemidef⟩
  have hker_k := kernel_ofKernel_smulId (V := E) (fun x y : Δ ↦ k x.val y.val)
  have hker_ℓ := kernel_ofKernel_smulId (V := F) (fun x y : Δ ↦ ℓ x.val y.val)
  obtain ⟨M, _, hM_apply⟩ := exists_multiplier_clm_of_posSemidef hker_k hker_ℓ hΦ
  let Eℓ : (Fin g → ℂ) → (RKHS.OfKernel Kℓ →L[ℂ] F) :=
    fun z ↦ if hz : z ∈ Δ then RKHS.eval (RKHS.OfKernel Kℓ) ⟨z, hz⟩ else 0
  have hEℓ_diff := differentiableOn_eval_of_rkhs_isHolomorphicKernelOn
    hΔ_open hℓ hker_ℓ (E := Eℓ) fun x ↦ by simp [Eℓ, x.property]
  intro z₀ hz₀
  let Rcomp : (RKHS.OfKernel Kℓ →L[ℂ] F) →L[ℂ] (E →L[ℂ] F) :=
    (ContinuousLinearMap.compL ℂ E (RKHS.OfKernel Kℓ) F).flip
      (M.comp (RKHS.kerFun (RKHS.OfKernel Kk) ⟨z₀, hz₀⟩))
  have hk_diff := (hk.differentiableOn_left hz₀).differentiableAt (hΔ_open.mem_nhds hz₀)
  have hprod : DifferentiableAt ℂ (fun z ↦ (k z z₀)⁻¹ • Rcomp (Eℓ z)) z₀ :=
    (hk_diff.inv (hk_diag z₀ hz₀)).smul
      (Rcomp.differentiableAt.comp z₀ (hEℓ_diff.differentiableAt (hΔ_open.mem_nhds hz₀)))
  refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hΔ_open.mem_nhds hz₀, hk_diff.continuousAt.eventually_ne (hk_diag z₀ hz₀)]
    with z hzΔ hkz; ext u
  have h1 : Rcomp (Eℓ z) u = k z z₀ • Φ ⟨z, hzΔ⟩ u := by
    change (Eℓ z) (M (RKHS.kerFun (RKHS.OfKernel Kk) ⟨z₀, hz₀⟩ u)) = _
    simp only [Eℓ, hzΔ, ↓reduceDIte, RKHS.eval_apply]
    rw [hM_apply, RKHS.kerFun_apply, hker_k]; simp [map_smul]
  rw [hΨ ⟨z, hzΔ⟩]
  simp only [FunLike.coe_smul, Pi.smul_apply, h1, smul_smul, inv_mul_cancel₀ hkz, one_smul]

/-- **Unique multiplier extension across open subsets of a domain.** Let `Δ ⊆ Fin g → ℂ` be open
and preconnected, `Ω ⊆ Δ` open and nonempty, and `k, ℓ` holomorphic kernels on `Δ` with
`k z z ≠ 0` for all `z ∈ Δ`. Any contractive operator-valued multiplier `Φ : Ω → (E →L[ℂ] F)` from
`k` to `ℓ` on `Ω` extends uniquely to a contractive multiplier `ΦExt : Δ → (E →L[ℂ] F)` on `Δ`. -/
theorem existsUnique_multiplier_extension_of_isHolomorphicKernelOn
    {g : ℕ} {Δ Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsPreconnected Δ) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩΔ : Ω ⊆ Δ) (hk : IsHolomorphicKernelOn Δ k)
    (hk_diag : ∀ z ∈ Δ, k z z ≠ 0) (hℓ : IsHolomorphicKernelOn Δ ℓ) {Φ : Ω → (E →L[ℂ] F)}
    (hΦ : (Matrix.of fun z w : Ω ↦ ℓ z.val w.val • ContinuousLinearMap.id ℂ F -
      k z.val w.val • (Φ z ∘L (Φ w).adjoint)).PosSemidef) :
    ∃! ΦExt : Δ → (E →L[ℂ] F), (∀ x : Ω, ΦExt ⟨x.val, hΩΔ x.property⟩ = Φ x) ∧
      (Matrix.of fun z w : Δ ↦ ℓ z.val w.val • ContinuousLinearMap.id ℂ F -
        k z.val w.val • (ΦExt z ∘L (ΦExt w).adjoint)).PosSemidef := by
  classical
  let KkΔ := smulIdKernel (V := E) (fun x y : Δ ↦ k x.val y.val)
  let KℓΔ := smulIdKernel (V := F) (fun x y : Δ ↦ ℓ x.val y.val)
  let KkΩ := smulIdKernel (V := E) (fun x y : Ω ↦ k x.val y.val)
  let KℓΩ := smulIdKernel (V := F) (fun x y : Ω ↦ ℓ x.val y.val)
  let : Fact KkΔ.PosSemidef := ⟨posSemidef_smul_id_of_posSemidef hk.posSemidef⟩
  let : Fact KℓΔ.PosSemidef := ⟨posSemidef_smul_id_of_posSemidef hℓ.posSemidef⟩
  let : Fact KkΩ.PosSemidef := ⟨posSemidef_smul_id_of_posSemidef (hk.mono hΩΔ).posSemidef⟩
  let : Fact KℓΩ.PosSemidef := ⟨posSemidef_smul_id_of_posSemidef (hℓ.mono hΩΔ).posSemidef⟩
  have hkΔ := kernel_ofKernel_smulId (V := E) (fun x y : Δ ↦ k x.val y.val)
  have hℓΔ := kernel_ofKernel_smulId (V := F) (fun x y : Δ ↦ ℓ x.val y.val)
  have hkΩ := kernel_ofKernel_smulId (V := E) (fun x y : Ω ↦ k x.val y.val)
  have hℓΩ := kernel_ofKernel_smulId (V := F) (fun x y : Ω ↦ ℓ x.val y.val)
  let ιk := restrictEquivOfIsHolomorphicKernelOn hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkΔ hkΩ
  let ιℓ := restrictEquivOfIsHolomorphicKernelOn hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hℓ hℓΔ hℓΩ
  obtain ⟨MΩ, hMΩ_norm, hMΩ_apply⟩ := exists_multiplier_clm_of_posSemidef hkΩ hℓΩ hΦ
  let MΔ : RKHS.OfKernel KkΔ →L[ℂ] RKHS.OfKernel KℓΔ :=
    ιℓ.symm.toLinearIsometry.toContinuousLinearMap.comp
      (MΩ.comp ιk.toLinearIsometry.toContinuousLinearMap)
  have hMΔ_norm : ‖MΔ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simp only [MΔ, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map, one_mul]
    exact (MΩ.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hMΩ_norm (norm_nonneg _)).trans
      (by rw [one_mul, ιk.norm_map]))
  have hMΔ_on_Ω (f : RKHS.OfKernel KkΔ) (x : Ω) : MΔ f ⟨x.val, hΩΔ x.property⟩ =
      Φ x (f ⟨x.val, hΩΔ x.property⟩) := by
    rw [← restrictEquivOfIsHolomorphicKernelOn_apply
      hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hℓ hℓΔ hℓΩ (MΔ f) x,
      show ιℓ (MΔ f) = MΩ (ιk f) by simp [MΔ, ιℓ], hMΩ_apply]
    exact congrArg (Φ x) (restrictEquivOfIsHolomorphicKernelOn_apply
      hΔ_open hΔ_conn hΩ_open hΩ_ne hΩΔ hk hkΔ hkΩ f x)
  let Eℓ : (Fin g → ℂ) → (RKHS.OfKernel KℓΔ →L[ℂ] F) :=
    fun z ↦ if hz : z ∈ Δ then RKHS.eval (RKHS.OfKernel KℓΔ) ⟨z, hz⟩ else 0
  have hEℓ_diff := differentiableOn_eval_of_rkhs_isHolomorphicKernelOn
    hΔ_open hℓ hℓΔ (E := Eℓ) fun x ↦ by simp [Eℓ, x.property]
  let A (w : Δ) : (Fin g → ℂ) → (E →L[ℂ] F) :=
    fun z ↦ (Eℓ z).comp (MΔ.comp (RKHS.kerFun (RKHS.OfKernel KkΔ) w))
  have hA_an (w : Δ) : AnalyticOnNhd ℂ (A w) Δ :=
    (show DifferentiableOn ℂ (A w) Δ from fun z hz ↦
      (((ContinuousLinearMap.compL ℂ E (RKHS.OfKernel KℓΔ) F).flip
        (MΔ.comp (RKHS.kerFun (RKHS.OfKernel KkΔ) w))).differentiableAt.comp z
        (hEℓ_diff.differentiableAt (hΔ_open.mem_nhds hz))).differentiableWithinAt
      ).analyticOnNhd_of_finiteDimensional hΔ_open
  have hA_on_Ω (w : Δ) {z : Fin g → ℂ} (hz : z ∈ Ω) : A w z = k z w.val • Φ ⟨z, hz⟩ := by
    ext u; simp only [A, Eℓ, hΩΔ hz, ↓reduceDIte, ContinuousLinearMap.comp_apply, RKHS.eval_apply,
      FunLike.coe_smul, Pi.smul_apply]
    rw [hMΔ_on_Ω (RKHS.kerFun (RKHS.OfKernel KkΔ) w u) ⟨z, hz⟩, RKHS.kerFun_apply, hkΔ]
    simp [map_smul]
  have hA_cross (w₁ w₂ : Δ) {z : Fin g → ℂ} (hz : z ∈ Δ) :
      k z w₂.val • A w₁ z = k z w₁.val • A w₂ z := by
    obtain ⟨z₀, hz₀⟩ := hΩ_ne
    have hev : (fun x ↦ k x w₂.val • A w₁ x) =ᶠ[𝓝 z₀] fun x ↦ k x w₁.val • A w₂ x := by
      filter_upwards [hΩ_open.mem_nhds hz₀] with x hx
      rw [hA_on_Ω w₁ hx, hA_on_Ω w₂ hx, smul_smul, smul_smul, mul_comm]
    exact (((hk.differentiableOn_left w₂.property).analyticOnNhd_of_finiteDimensional hΔ_open).smul
      (hA_an w₁)).eqOn_of_preconnected_of_eventuallyEq
      (((hk.differentiableOn_left w₁.property).analyticOnNhd_of_finiteDimensional hΔ_open).smul
          (hA_an w₂))
      hΔ_conn (hΩΔ hz₀) hev hz
  let ΦExt : Δ → (E →L[ℂ] F) := fun z ↦ (k z.val z.val)⁻¹ • A z z.val
  have hΦExt_ker (z w : Δ) : k z.val w.val • ΦExt z = A w z.val := by
    calc k z.val w.val • ΦExt z = (k z.val z.val)⁻¹ • (k z.val w.val • A z z.val) := by
          simp only [ΦExt, smul_smul, mul_comm]
      _ = (k z.val z.val)⁻¹ • (k z.val z.val • A w z.val) := by rw [hA_cross z w z.property]
      _ = A w z.val := by rw [smul_smul, inv_mul_cancel₀ (hk_diag z.val z.property), one_smul]
  have hΦExt_agree (x : Ω) : ΦExt ⟨x.val, hΩΔ x.property⟩ = Φ x := by
    have h := hΦExt_ker ⟨x.val, hΩΔ x.property⟩ ⟨x.val, hΩΔ x.property⟩; rw [hA_on_Ω ⟨x.val, hΩΔ
        x.property⟩ x.property] at h
    simpa only [smul_smul, inv_mul_cancel₀ (hk_diag x.val (hΩΔ x.property)), one_smul] using
      congrArg ((k x.val x.val)⁻¹ • ·) h
  have hMΔ_apply (f : RKHS.OfKernel KkΔ) (z : Δ) : MΔ f z = ΦExt z (f z) := by
    have hEq : (RKHS.eval (RKHS.OfKernel KℓΔ) z).comp MΔ =
        (ΦExt z).comp (RKHS.eval (RKHS.OfKernel KkΔ) z) := by
      refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (RKHS.kerFun_dense (RKHS.OfKernel KkΔ))) fun _ ⟨w, u, h⟩ ↦ ?_
      subst h
      have h1 : ((RKHS.eval (RKHS.OfKernel KℓΔ) z).comp MΔ)
          (RKHS.kerFun (RKHS.OfKernel KkΔ) w u) = A w z.val u := by simp [A, Eℓ, z.property]
      have h2 : ((ΦExt z).comp (RKHS.eval (RKHS.OfKernel KkΔ) z))
          (RKHS.kerFun (RKHS.OfKernel KkΔ) w u) = (k z.val w.val • ΦExt z) u := by
        simp [RKHS.kerFun_apply, hkΔ, map_smul]
      rw [h1, h2, hΦExt_ker]
    simpa only [ContinuousLinearMap.comp_apply, RKHS.eval_apply] using
      congrArg (fun T : RKHS.OfKernel KkΔ →L[ℂ] F ↦ T f) hEq
  refine ⟨ΦExt, ⟨hΦExt_agree, posSemidef_multiplier_of_clm hk.posSemidef.isHermitian
    hℓ.posSemidef.isHermitian hkΔ hℓΔ hMΔ_norm hMΔ_apply⟩, fun Ψ ⟨hΨ_agree, hΨ_psd⟩ ↦ ?_⟩
  obtain ⟨MΨ, _, hMΨ_apply⟩ := exists_multiplier_clm_of_posSemidef hkΔ hℓΔ hΨ_psd
  have hM_eq : MΨ = MΔ := ContinuousLinearMap.ext fun f ↦ ιℓ.injective <| RKHS.ext fun x ↦ by
    rw [restrictEquivOfIsHolomorphicKernelOn_apply,
      restrictEquivOfIsHolomorphicKernelOn_apply, hMΨ_apply, hMΔ_apply, hΨ_agree, hΦExt_agree]
  funext z; ext u
  have h1 := congrArg (fun T : RKHS.OfKernel KkΔ →L[ℂ] RKHS.OfKernel KℓΔ ↦
    T (RKHS.kerFun (RKHS.OfKernel KkΔ) z u) z) hM_eq
  rw [hMΨ_apply, hMΔ_apply, RKHS.kerFun_apply, hkΔ] at h1
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul] at h1
  simpa only [smul_smul, inv_mul_cancel₀ (hk_diag z.val z.property), one_smul] using
    congrArg ((k z.val z.val)⁻¹ • ·) h1
end RKHSAndRestriction

/-! ### 3. Diagonal Power-Series Kernels, Domains, and Multivariate Pringsheim's Theorem -/

section DiagonalKernels

variable {g : ℕ}

/-- The *diagonal power-series kernel*
`k(z, w) = ∑' a : Fin g → ℕ, (c a : ℂ) * ∏ j, (z j * conj (w j)) ^ a j`. -/
noncomputable def diagSeriesKernel (c : (Fin g → ℕ) → ℝ) (z w : Fin g → ℂ) : ℂ :=
  ∑' a : Fin g → ℕ, (c a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j

/-- Definitional unfolding of `Complex.diagSeriesKernel`. -/
theorem diagSeriesKernel_def (c : (Fin g → ℕ) → ℝ) (z w : Fin g → ℂ) : diagSeriesKernel c z w =
    ∑' a : Fin g → ℕ, (c a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j := by
  rw [diagSeriesKernel]

/-- The canonical *open domain of convergence* of the diagonal kernel associated with `c`:
`Ω_c = {x : Fin g → ℂ | (fun j ↦ x j ^ 2) ∈ Complex.monomialConvDomain (fun a ↦ (c a : ℂ))}`. -/
noncomputable def diagConvDomain (c : (Fin g → ℕ) → ℝ) : Set (Fin g → ℂ) :=
  {x | (fun j ↦ x j ^ 2) ∈ monomialConvDomain (fun a : Fin g → ℕ ↦ (c a : ℂ))}

/-- Definitional unfolding of `Complex.diagConvDomain`. -/
theorem diagConvDomain_def (c : (Fin g → ℕ) → ℝ) : diagConvDomain c =
    {x | (fun j ↦ x j ^ 2) ∈ monomialConvDomain (fun a : Fin g → ℕ ↦ (c a : ℂ))} := by
  rw [diagConvDomain]

/-- Membership characterization of `Complex.diagConvDomain`. -/
@[simp, grind =]
theorem mem_diagConvDomain_iff {c : (Fin g → ℕ) → ℝ} {x : Fin g → ℂ} : x ∈ diagConvDomain c ↔
    (fun j ↦ x j ^ 2) ∈ monomialConvDomain (fun a : Fin g → ℕ ↦ (c a : ℂ)) := by
  rw [diagConvDomain]; rfl

private lemma norm_sq_monomial_term (c : (Fin g → ℕ) → ℝ) (x : Fin g → ℂ) (a : Fin g → ℕ) :
    ‖(∏ j : Fin g, (x j ^ 2) ^ a j) • (c a : ℂ)‖ = |c a| * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) := by
  simp only [smul_eq_mul, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul]; ring

private lemma radial_outward_point (x : Fin g → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ ball x ε, ∀ j, ‖w j‖ = ‖x j‖ + ε / 2 := by
  classical
  let w : Fin g → ℂ := fun j ↦
    if x j = 0 then ((ε / 2 : ℝ) : ℂ) else (((‖x j‖ + ε / 2) / ‖x j‖ : ℝ) : ℂ) * x j
  refine ⟨w, (ball_pi x hε).symm ▸ fun j _ ↦ ?_, fun j ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm]; dsimp [w]; split_ifs with hxj
    · rw [hxj, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · have hpos : 0 < ‖x j‖ := norm_pos_iff.mpr hxj
      rw [show (((‖x j‖ + ε / 2) / ‖x j‖ : ℝ) : ℂ) * x j - x j = ((ε / 2 / ‖x j‖ : ℝ) : ℂ) * x j
        by rw [add_div, div_self hpos.ne']; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne']; linarith
  · dsimp [w]; split_ifs with hxj
    · rw [hxj, norm_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_pos_iff.mpr hxj).ne']

/-- `diagConvDomain c` is open in `Fin g → ℂ`. -/
theorem isOpen_diagConvDomain (c : (Fin g → ℕ) → ℝ) : IsOpen (diagConvDomain c) :=
  (isOpen_monomialConvDomain _).preimage (continuous_pi fun j ↦ (continuous_apply j).pow 2)

/-- `diagConvDomain c` is a complete Reinhardt set in `Fin g → ℂ`. -/
theorem isCompleteReinhardt_diagConvDomain (c : (Fin g → ℕ) → ℝ) :
    IsCompleteReinhardt (diagConvDomain c) := by
  rw [isCompleteReinhardt_iff]; intro z w hz hw
  refine mem_diagConvDomain_iff.mpr (isCompleteReinhardt_iff.mp
    (isCompleteReinhardt_monomialConvDomain _) (mem_diagConvDomain_iff.mp hz) fun j ↦ ?_)
  simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hw j) 2

/-- Whenever `0 ∈ diagConvDomain c`, `diagConvDomain c` is connected. -/
theorem isConnected_diagConvDomain {c : (Fin g → ℕ) → ℝ} (h0 : (0 : Fin g → ℂ) ∈ diagConvDomain c) :
    IsConnected (diagConvDomain c) := (isCompleteReinhardt_diagConvDomain c).isConnected ⟨0, h0⟩

/-- `diagConvDomain c` equals the interior of the bounded-term locus
`{x | ∃ M, ∀ a, |c a| * ∏ j, ‖x j‖ ^ (2 * a j) ≤ M}`. -/
theorem diagConvDomain_eq_interior_bounded (c : (Fin g → ℕ) → ℝ) : diagConvDomain c =
    interior {x : Fin g → ℂ | ∃ M : ℝ, ∀ a : Fin g → ℕ, |c a| * ∏ j, ‖x j‖ ^ (2 * a j) ≤ M} := by
  refine Subset.antisymm (interior_maximal (fun x hx ↦ ?_) (isOpen_diagConvDomain c)) fun x hx ↦ ?_
  · rw [mem_diagConvDomain_iff, monomialConvDomain_eq_interior_monomialBoundedSet] at hx
    obtain ⟨M, hM⟩ := mem_monomialBoundedSet_iff.mp (interior_subset hx)
    exact ⟨M, fun a ↦ norm_sq_monomial_term c x a ▸ hM a⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨w, hw_ball, hw_norm⟩ := radial_outward_point x hε
    obtain ⟨M, hM⟩ := interior_subset (hball hw_ball)
    refine mem_diagConvDomain_iff.mpr (pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet
      (mem_monomialBoundedSet_iff.mpr ⟨M, fun a ↦ (norm_sq_monomial_term c w a).symm ▸ hM a⟩)
      fun j _ ↦ ?_)
    rw [mem_ball_zero_iff, norm_pow, norm_pow, hw_norm j]
    exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero

/-- `diagConvDomain c` equals the set of points having an open ball on which the absolute diagonal
series `∑_a |c a| * ∏ j, ‖y j‖ ^ (2 * a j)` converges. -/
theorem diagConvDomain_eq_setOf_exists_ball_summable (c : (Fin g → ℕ) → ℝ) : diagConvDomain c =
    {x : Fin g → ℂ | ∃ r > 0, ∀ y ∈ ball x r,
      Summable fun a : Fin g → ℕ ↦ |c a| * ∏ j, ‖y j‖ ^ (2 * a j)} := by
  ext x; constructor
  · intro hx; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_diagConvDomain c) x hx
    exact ⟨r, hr, fun y hy ↦ (summable_norm_of_mem_monomialConvDomain
      (mem_diagConvDomain_iff.mp (hball hy))).congr fun a ↦ norm_sq_monomial_term c y a⟩
  · rintro ⟨r, hr, hsum⟩; rw [diagConvDomain_eq_interior_bounded]
    refine mem_interior.mpr ⟨ball x r, fun y hy ↦ ?_, isOpen_ball, mem_ball_self hr⟩
    obtain ⟨M, hM⟩ := (hsum y hy).tendsto_cofinite_zero.bddAbove_range_of_cofinite
    exact ⟨M, fun a ↦ hM ⟨a, rfl⟩⟩

private lemma mul_mem_monomialConvDomain_of_mem_diagConvDomain {c : (Fin g → ℕ) → ℝ}
    {z u : Fin g → ℂ} (hz : z ∈ diagConvDomain c) (hu : u ∈ diagConvDomain c) :
    (fun j ↦ z j * u j) ∈ monomialConvDomain (fun a : Fin g → ℕ ↦ (c a : ℂ)) := by
  let d : (Fin g → ℕ) → ℂ := fun a ↦ (c a : ℂ)
  have hpoint (x : Fin g → ℂ) (hx : x ∈ diagConvDomain c) :
      ∃ w ∈ monomialBoundedSet d, ∀ j, ‖x j‖ ^ 2 < ‖w j‖ := by
    rw [mem_diagConvDomain_iff, monomialConvDomain_eq_interior_monomialBoundedSet] at hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hx
    obtain ⟨w, hw_ball, hw_norm⟩ := radial_outward_point (fun j ↦ x j ^ 2) hε
    exact ⟨w, interior_subset (hball hw_ball), fun j ↦ by rw [hw_norm j, norm_pow]; linarith⟩
  obtain ⟨w₁, hw₁_bdd, hzw₁⟩ := hpoint z hz; obtain ⟨w₂, hw₂_bdd, huw₂⟩ := hpoint u hu
  have hw₁_pos (j : Fin g) : 0 < ‖w₁ j‖ := (sq_nonneg ‖z j‖).trans_lt (hzw₁ j)
  have hw₂_pos (j : Fin g) : 0 < ‖w₂ j‖ := (sq_nonneg ‖u j‖).trans_lt (huw₂ j)
  have hlog (w : Fin g → ℂ) (hw : w ∈ monomialBoundedSet d) (hpos : ∀ j, 0 < ‖w j‖) :
      (fun j ↦ Real.log ‖w j‖) ∈ logProfile (monomialBoundedSet d) :=
    mem_logProfile_iff.mpr (isReinhardt_iff.mp
      (isCompleteReinhardt_monomialBoundedSet d).isReinhardt hw fun j ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log (hpos j)])
  have hmid_bdd : (fun j ↦ (Real.exp ((1 / 2 : ℝ) * Real.log ‖w₁ j‖ +
      (1 / 2 : ℝ) * Real.log ‖w₂ j‖) : ℂ)) ∈ monomialBoundedSet d := by
    simpa only [mem_logProfile_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      isLogConvex_iff.mp (isLogConvex_monomialBoundedSet d) (hlog w₁ hw₁_bdd hw₁_pos)
        (hlog w₂ hw₂_bdd hw₂_pos) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hmid_bdd fun j _ ↦ ?_
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul]
  refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log ‖w₁ j‖ + (1 / 2 : ℝ) * Real.log ‖w₂ j‖) =
      Real.log ‖w₁ j‖ + Real.log ‖w₂ j‖ by ring,
    Real.exp_add, Real.exp_log (hw₁_pos j), Real.exp_log (hw₂_pos j), mul_pow]
  exact mul_lt_mul'' (hzw₁ j) (huw₂ j) (sq_nonneg _) (sq_nonneg _)

/-- For every `z, w ∈ diagConvDomain c`, the diagonal kernel series converges absolutely. -/
theorem summable_diagSeriesKernel_of_mem_diagConvDomain {c : (Fin g → ℕ) → ℝ}
    {z w : Fin g → ℂ} (hz : z ∈ diagConvDomain c) (hw : w ∈ diagConvDomain c) :
    Summable fun a : Fin g → ℕ ↦ (c a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j := by
  have hw_star : star w ∈ diagConvDomain c :=
    isReinhardt_iff.mp (isCompleteReinhardt_diagConvDomain c).isReinhardt hw fun j ↦ by simp
  refine Summable.of_norm ((summable_norm_of_mem_monomialConvDomain
    (mul_mem_monomialConvDomain_of_mem_diagConvDomain hz hw_star)).congr fun a ↦ ?_)
  simp only [Pi.star_apply, starRingEnd_apply, smul_eq_mul, mul_comm]

/-- When all coefficients `c a` are nonnegative, `diagSeriesKernel c` is a holomorphic kernel on
`diagConvDomain c`. -/
theorem isHolomorphicKernelOn_diagSeriesKernel {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a) :
    IsHolomorphicKernelOn (diagConvDomain c) (diagSeriesKernel c) := by
  constructor
  · let F : Finset (Fin g → ℕ) → Matrix (diagConvDomain c) (diagConvDomain c) ℂ :=
      fun A x y ↦ ∑ a ∈ A, (c a : ℂ) * ∏ j : Fin g, (x.val j * starRingEnd ℂ (y.val j)) ^ a j
    have hF_psd (A : Finset (Fin g → ℕ)) : (F A).PosSemidef := by
      classical
      induction A using Finset.induction with
      | empty => exact (show F ∅ = 0 by ext; simp [F]) ▸ Matrix.PosSemidef.zero
      | @insert a s ha ih =>
        rw [show F (insert a s) = (Matrix.of fun x y : diagConvDomain c ↦
            (c a : ℂ) * ∏ j : Fin g, (x.val j * starRingEnd ℂ (y.val j)) ^ a j) + F s by
          ext; exact Finset.sum_insert ha]
        refine Matrix.PosSemidef.add ?_ ih
        let g_a : diagConvDomain c → ℂ := fun x ↦ star (∏ j : Fin g, x.val j ^ a j)
        have hterm : (Matrix.of fun x y : diagConvDomain c ↦
            (c a : ℂ) * ∏ j : Fin g, (x.val j * starRingEnd ℂ (y.val j)) ^ a j) =
            (c a : ℂ) • (fun x y : diagConvDomain c ↦ star (g_a x) * g_a y) := by
          ext x y; change (c a : ℂ) * ∏ j : Fin g, (x.val j * starRingEnd ℂ (y.val j)) ^ a j =
            (c a : ℂ) * (star (g_a x) * g_a y)
          simp only [g_a, star_star, star_prod, star_pow, ← Finset.prod_mul_distrib, ← mul_pow,
            starRingEnd_apply]
        exact hterm ▸
          (Matrix.posSemidef_vecMulVec_star_self g_a).smul (RCLike.ofReal_nonneg.mpr (hc a))
    exact Matrix.PosSemidef.of_tendsto (l := atTop) (Eventually.of_forall hF_psd) fun x y ↦
      (summable_diagSeriesKernel_of_mem_diagConvDomain x.property y.property).hasSum
  · let mulMap : (Fin g → ℂ) × (Fin g → ℂ) → (Fin g → ℂ) := fun p j ↦ p.1 j * p.2 j
    have hmaps : MapsTo mulMap (diagConvDomain c ×ˢ (star '' diagConvDomain c))
        (monomialConvDomain (fun a : Fin g → ℕ ↦ (c a : ℂ))) := by
      rintro ⟨z, _⟩ ⟨hz, ⟨w, hw, rfl⟩⟩
      exact mul_mem_monomialConvDomain_of_mem_diagConvDomain hz
        (isReinhardt_iff.mp (isCompleteReinhardt_diagConvDomain c).isReinhardt hw fun j ↦ by simp)
    refine ((differentiableOn_tsum_monomialConvDomain (fun a : Fin g → ℕ ↦ (c a : ℂ))).comp
      (show Differentiable ℂ mulMap by fun_prop).differentiableOn hmaps).congr fun p _ ↦ ?_
    simp only [diagSeriesKernel, Function.comp_apply, mulMap, Pi.star_apply, starRingEnd_apply,
      star_star, smul_eq_mul, mul_comm]

private def degreeFiber (g n : ℕ) : Finset (Fin g → ℕ) :=
  (Fintype.piFinset fun _ : Fin g ↦ Finset.range (n + 1)).filter fun a ↦ ∑ j : Fin g, a j = n

private lemma mem_degreeFiber_iff {n : ℕ} {a : Fin g → ℕ} :
    a ∈ degreeFiber g n ↔ ∑ j : Fin g, a j = n := by
  simp only [degreeFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]; intro hsum j
  have := Finset.single_le_sum (f := fun i : Fin g ↦ a i) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j); omega

private lemma sum_range_degreeFiber_eq (c : (Fin g → ℕ) → ℝ) (r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ a ∈ degreeFiber g n, c a) * r ^ n =
      ∑ a ∈ (Finset.range N).biUnion (degreeFiber g), c a * ∏ j : Fin g, r ^ a j := by
  have hfib (n : ℕ) : (∑ a ∈ degreeFiber g n, c a) * r ^ n =
      ∑ a ∈ degreeFiber g n, c a * ∏ j : Fin g, r ^ a j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦ by
      rw [Finset.prod_pow_eq_pow_sum, mem_degreeFiber_iff.mp ha]
  simp_rw [hfib]; rw [Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ ham han ↦
    hij ((mem_degreeFiber_iff.mp ham).symm.trans (mem_degreeFiber_iff.mp han))]

private lemma sum_finset_le_tsum_degreeFiber {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    {r : ℝ} (hr : 0 ≤ r) (hsum : Summable fun n : ℕ ↦ (∑ a ∈ degreeFiber g n, c a) * r ^ n)
    (S : Finset (Fin g → ℕ)) :
    ∑ a ∈ S, c a * ∏ j : Fin g, r ^ a j ≤ ∑' n : ℕ, (∑ a ∈ degreeFiber g n, c a) * r ^ n := by
  let M : ℕ := S.sup (fun a ↦ ∑ j : Fin g, a j) + 1
  have hS_sub : S ⊆ (Finset.range M).biUnion (degreeFiber g) := fun a ha ↦ Finset.mem_biUnion.mpr
    ⟨∑ j : Fin g, a j, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun a ↦ ∑ j, a j) ha)), mem_degreeFiber_iff.mpr rfl⟩
  calc ∑ a ∈ S, c a * ∏ j : Fin g, r ^ a j
      ≤ ∑ a ∈ (Finset.range M).biUnion (degreeFiber g), c a * ∏ j : Fin g, r ^ a j :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun a _ _ ↦
          mul_nonneg (hc a) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr _)
    _ = ∑ n ∈ Finset.range M, (∑ a ∈ degreeFiber g n, c a) * r ^ n :=
        (sum_range_degreeFiber_eq c r M).symm
    _ ≤ ∑' n : ℕ, (∑ a ∈ degreeFiber g n, c a) * r ^ n := hsum.sum_le_tsum _ fun n _ ↦
        mul_nonneg (Finset.sum_nonneg fun a _ ↦ hc a) (pow_nonneg hr n)

/-- **Multivariate Pringsheim's Theorem.** If `c : (Fin g → ℕ) → ℝ` has
nonnegative entries, the power series `∑' a, (c a : ℂ) * ∏ j, ζ j ^ a j` converges throughout the
open unit polydisc `{ζ | ∀ j, ‖ζ j‖ < 1}`, and it agrees on `N ∩ {ζ | ∀ j, ‖ζ j‖ < 1}` with a
function `h` complex differentiable on an open neighborhood `N` of `(1, ..., 1)`, then there exists
`t > 1` such that `∑_a c a * ∏ j, t ^ a j` converges. -/
theorem exists_gt_one_summable_of_holomorphic_at_one {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hsum : ∀ ζ : Fin g → ℂ, (∀ j, ‖ζ j‖ < 1) →
      Summable fun a : Fin g → ℕ ↦ (c a : ℂ) * ∏ j : Fin g, ζ j ^ a j)
    {N : Set (Fin g → ℂ)} (hN_open : IsOpen N) (h1N : (fun _ : Fin g ↦ (1 : ℂ)) ∈ N)
    {h : (Fin g → ℂ) → ℂ} (hh : DifferentiableOn ℂ h N)
    (heq : ∀ ζ ∈ N ∩ {ζ : Fin g → ℂ | ∀ j, ‖ζ j‖ < 1},
      h ζ = ∑' a : Fin g → ℕ, (c a : ℂ) * ∏ j : Fin g, ζ j ^ a j) :
    ∃ t : ℝ, 1 < t ∧ Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, t ^ a j := by
  classical
  let d : ℕ → ℝ := fun n ↦ ∑ a ∈ degreeFiber g n, c a
  have hd_nonneg (n : ℕ) : 0 ≤ d n := Finset.sum_nonneg fun a _ ↦ hc a
  let f : PowerSeries ℝ := PowerSeries.mk d
  have : PowerSeries.HasNonnegCoeffs f := PowerSeries.hasNonnegCoeffs_mk_iff.mpr hd_nonneg
  have hreal_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun n : ℕ ↦ d n * r ^ n) ∧
      (∑' n : ℕ, d n * r ^ n) = ∑' a : Fin g → ℕ, c a * ∏ j : Fin g, r ^ a j := by
    have hre : Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, r ^ a j :=
      (Complex.reCLM.summable (hsum (fun _ ↦ (r : ℂ)) fun _ ↦ by
        rwa [Complex.norm_real, Real.norm_of_nonneg hr0])).congr fun a ↦ by
          change ((c a : ℂ) * ∏ j : Fin g, (r : ℂ) ^ a j).re = _
          rw [show (c a : ℂ) * ∏ j : Fin g, (r : ℂ) ^ a j =
            ((c a * ∏ j : Fin g, r ^ a j : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hnonneg (a : Fin g → ℕ) : 0 ≤ c a * ∏ j : Fin g, r ^ a j :=
      mul_nonneg (hc a) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr0 _)
    have hsum_nat : Summable fun n : ℕ ↦ d n * r ^ n :=
      summable_of_sum_range_le (c := ∑' a : Fin g → ℕ, c a * ∏ j : Fin g, r ^ a j)
        (fun n ↦ mul_nonneg (hd_nonneg n) (pow_nonneg hr0 n))
        fun M ↦ by rw [sum_range_degreeFiber_eq]; exact hre.sum_le_tsum _ fun a _ ↦ hnonneg a
    exact ⟨hsum_nat, le_antisymm (hsum_nat.tsum_le_of_sum_range_le fun M ↦ by
        rw [sum_range_degreeFiber_eq]; exact hre.sum_le_tsum _ fun a _ ↦ hnonneg a)
      (hre.tsum_le_of_sum_le (sum_finset_le_tsum_degreeFiber hc hr0 hsum_nat))⟩
  have hrad_ge : (1 : ℝ≥0∞) ≤ f.radius := by
    by_contra hlt; push Not at hlt; obtain ⟨r, hfr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    obtain ⟨C, hC⟩ :=
      (hreal_sum r.val_nonneg
          (by exact_mod_cast hr1)).1.tendsto_cofinite_zero.bddAbove_range_of_cofinite
    exact hfr.not_ge (PowerSeries.le_radius_of_bound C fun n ↦ by
      have hle : d n * (r : ℝ) ^ n ≤ C := hC ⟨n, rfl⟩
      simpa only [f, PowerSeries.coeff_mk, Real.norm_of_nonneg (hd_nonneg n)] using hle)
  have hrad_gt : (1 : ℝ≥0∞) < f.radius := by
    refine lt_of_le_of_ne hrad_ge fun hrad_eq ↦ ?_
    have hrad_one : f.radius = ENNReal.ofReal 1 := by simpa using hrad_eq.symm
    let diag : ℂ → (Fin g → ℂ) := fun z _ ↦ z
    have hdiag_diff : Differentiable ℂ diag := differentiable_pi.mpr fun _ ↦ differentiable_id
    let N₁ : Set ℂ := diag ⁻¹' N; let h₁ : ℂ → ℂ := h ∘ diag
    obtain ⟨δ₀, hδ₀, hball_N₁⟩ :=
      Metric.isOpen_iff.mp (hN_open.preimage hdiag_diff.continuous) 1 h1N
    set δ : ℝ := min δ₀ (1 / 2)
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num); have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    let fc : PowerSeries ℂ := f.map (algebraMap ℝ ℂ); let F : ℂ → ℂ := fc.evalAt
    have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := by
      let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n fc
      have hp_rad : p.radius = ENNReal.ofReal 1 := by
        rw [← PowerSeries.radius_eq_radius_ofScalars ℂ fc,
          PowerSeries.radius_map _ Complex.norm_real, hrad_one]
      have hF_sum : F = p.sum := funext fun z ↦ PowerSeries.evalAt_eq_ofScalarsSum fc z
      have hseries : HasFPowerSeriesOnBall F p 0 (ENNReal.ofReal 1) :=
        hF_sum ▸ hp_rad ▸ p.hasFPowerSeriesOnBall (hp_rad ▸ ENNReal.ofReal_pos.mpr zero_lt_one)
      simpa only [Metric.eball_ofReal] using hseries.analyticOnNhd
    have hh₁_an : AnalyticOnNhd ℂ h₁ (ball (1 : ℂ) δ) :=
      ((hh.comp hdiag_diff.differentiableOn (mapsTo_preimage diag N)).mono
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hball_N₁)).analyticOnNhd isOpen_ball
    set x₀ : ℝ := 1 - δ / 2 with hx₀_def
    have hx₀_V : (x₀ : ℂ) ∈ ball (1 : ℂ) δ ∩ ball (0 : ℂ) 1 := ⟨by
      rw [mem_ball, dist_eq_norm, show (x₀ : ℂ) - 1 = (-(δ / 2) : ℝ) by push_cast [x₀]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]; linarith, by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
    have hreal_eq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hxN : (x : ℂ) ∈ N₁) :
        h₁ (x : ℂ) = F (x : ℂ) := by
      have h1 := heq (diag (x : ℂ)) ⟨hxN, fun _ ↦ by
        rwa [Complex.norm_real, Real.norm_of_nonneg hx0]⟩
      have h2 : (∑' a : Fin g → ℕ, (c a : ℂ) * ∏ j : Fin g, (x : ℂ) ^ a j) =
          ((∑' a : Fin g → ℕ, c a * ∏ j : Fin g, x ^ a j : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun a ↦ by push_cast; rfl
      have h3 : F (x : ℂ) = ((∑' n : ℕ, d n * x ^ n : ℝ) : ℂ) := by
        dsimp [F, fc]; rw [PowerSeries.evalAt_map_algebraMap, PowerSeries.evalAt_complex_ofReal,
          PowerSeries.evalAt_def]; congr 1; exact tsum_congr fun n ↦ by simp [f]
      rw [show h₁ (x : ℂ) = h (diag (x : ℂ)) from rfl, h1, h2, h3, (hreal_sum hx0 hx1).2]
    have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), h₁ z = F z := by
      rw [Filter.frequently_iff]; intro W hW; obtain ⟨η, hη, hηW⟩ := Metric.mem_nhdsWithin_iff.mp hW
      set t : ℝ := x₀ + min (η / 2) (δ / 4) with ht_def
      have hmin_pos : 0 < min (η / 2) (δ / 4) := lt_min (half_pos hη) (by positivity)
      have ht_ball : (t : ℂ) ∈ ball (x₀ : ℂ) η := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith [min_le_left (η / 2) (δ / 4)]
      have ht_N₁ : (t : ℂ) ∈ N₁ := hball_N₁ (Metric.ball_subset_ball (min_le_left _ _) <| by
        rw [mem_ball, dist_eq_norm, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith [min_le_right (η / 2) (δ / 4)])]; linarith)
      exact ⟨(t : ℂ), hηW ⟨ht_ball, fun hEq ↦ by have := Complex.ofReal_injective hEq; linarith⟩,
        hreal_eq t (by linarith) (by linarith [min_le_right (η / 2) (δ / 4)]) ht_N₁⟩
    have hV_eq := (hh₁_an.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
      (hF_an.mono inter_subset_right)
      ((convex_ball (1 : ℂ) δ).inter (convex_ball (0 : ℂ) 1)).isPreconnected hx₀_V hfreq
    let G : ℂ → ℂ := fun z ↦ if z ∈ ball (0 : ℂ) 1 then F z else h₁ z
    have hG_an : AnalyticAt ℂ G 1 := (hh₁_an 1 (mem_ball_self hδ)).congr <| by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
      dsimp [G]; split_ifs with hz0; exacts [hV_eq ⟨hz, hz0⟩, rfl]
    refine PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs zero_lt_one hrad_one
      ⟨G, hG_an, fun x hx ↦ ?_⟩
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    simp only [G, hx_ball, ↓reduceIte, F, fc, PowerSeries.evalAt_map_algebraMap,
      PowerSeries.evalAt_complex_ofReal]
  obtain ⟨t_nn, h1t, ht_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrad_gt
  let p := FormalMultilinearSeries.ofScalars ℝ d
  have hp_rad : p.radius = f.radius := by
    simpa only [f, PowerSeries.coeff_mk] using (PowerSeries.radius_eq_radius_ofScalars ℝ f).symm
  have ht_mem : (t_nn : ℝ) ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [hp_rad, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      show ‖(t_nn : ℝ)‖₊ = t_nn by ext; simp]; exact ht_rad
  have hsum_nat : Summable fun n : ℕ ↦ d n * (t_nn : ℝ) ^ n := by
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using p.summable ht_mem
  exact ⟨(t_nn : ℝ), by exact_mod_cast h1t, summable_of_sum_le
    (fun a ↦ mul_nonneg (hc a) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg t_nn.val_nonneg _))
    (sum_finset_le_tsum_degreeFiber hc t_nn.val_nonneg hsum_nat)⟩

private lemma exists_nonzero_frontier_point {D Ω : Set (Fin g → ℂ)}
    (hD_open : IsOpen D) (hD_comp : IsCompleteReinhardt D) (h0D : (0 : Fin g → ℂ) ∈ D)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (h0Ω : (0 : Fin g → ℂ) ∈ Ω)
    (hnot : ¬ Ω ⊆ D) : ∃ y ∈ Ω, y ∉ D ∧ y ∈ closure D ∧ ∀ j : Fin g, y j ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀Ω, hx₀D⟩ := Set.not_subset.mp hnot
  have hfront : ∃ p ∈ Ω, p ∈ closure D ∧ p ∉ D := by
    by_contra hnone; push Not at hnone
    have hsub : Ω ⊆ D ∪ (closure D)ᶜ := fun z hz ↦
      if hcl : z ∈ closure D then Or.inl (hnone z hz hcl) else Or.inr hcl
    obtain ⟨w, _, hwD, hw_compl⟩ := hΩ_conn D (closure D)ᶜ hD_open isClosed_closure.isOpen_compl
      hsub ⟨0, h0Ω, h0D⟩ ⟨x₀, hx₀Ω, fun hcl ↦ hx₀D (hnone x₀ hx₀Ω hcl)⟩
    exact hw_compl (subset_closure hwD)
  obtain ⟨p, hpΩ, hp_cl, hpD⟩ := hfront
  let I : Finset (Fin g) := Finset.univ.filter fun j ↦ p j ≠ 0
  have hI_ne : I.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hpD ((show p = 0 from funext fun j ↦ by_contra fun hne ↦ by
      have hm : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hempty] at hm; exact Finset.notMem_empty j hm) ▸ h0D)
  let η : ℝ := I.inf' hI_ne fun j ↦ ‖p j‖
  have hη_pos : 0 < η :=
    (Finset.lt_inf'_iff hI_ne).mpr fun j hj ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
  have hη_le {j : Fin g} (hj : p j ≠ 0) : η ≤ ‖p j‖ :=
    Finset.inf'_le (f := fun j ↦ ‖p j‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ_open p hpΩ
  set ε : ℝ := min ε₀ (η / 3); have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hε_lt : ε < η / 2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨q₀, hq₀_ball, hq₀D⟩ := mem_closure_iff_nhds.mp hp_cl (ball p ε)
    (isOpen_ball.mem_nhds (mem_ball_self hε))
  obtain ⟨δ, hδ, hq₀_sub⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter hD_open) q₀ ⟨hq₀_ball, hq₀D⟩
  let q : Fin g → ℂ := fun j ↦ if q₀ j = 0 then ((δ / 2 : ℝ) : ℂ) else q₀ j
  have hq_mem : q ∈ ball p ε ∩ D := hq₀_sub ((ball_pi q₀ hδ).symm ▸ fun j _ ↦ by
    rw [mem_ball, dist_eq_norm]; dsimp [q]; split_ifs with hqj
    · rw [hqj, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · simpa using hδ)
  have hq_ne (j : Fin g) : q j ≠ 0 := by
    dsimp [q]; split_ifs with hqj; exacts [Complex.ofReal_ne_zero.mpr (half_pos hδ).ne', hqj]
  have hq_coord (j : Fin g) : q j ∈ ball (p j) ε :=
    (Set.ext_iff.mp (ball_pi p hε) q).mp hq_mem.1 j trivial
  let z : Fin g → ℂ := fun j ↦ if p j = 0 then q j else p j
  have hz_ball : z ∈ ball p ε := (ball_pi p hε).symm ▸ fun j _ ↦ by
    dsimp [z]; split_ifs; exacts [hq_coord j, mem_ball_self hε]
  have hzD : z ∉ D := fun hz_in ↦ hpD <| isCompleteReinhardt_iff.mp hD_comp hz_in fun j ↦ by
    dsimp [z]; split_ifs with hpj; exacts [by rw [hpj, norm_zero]; exact norm_nonneg _, le_rfl]
  let γ : ℝ → (Fin g → ℂ) := fun s ↦ (1 - s : ℝ) • q + s • z
  have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hγ_ne {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : Fin g) : γ s j ≠ 0 := by
    by_cases hpj : p j = 0
    · exact (show γ s j = q j by
        simp only [γ, Pi.add_apply, Pi.smul_apply, show z j = q j by simp [z, hpj],
          Complex.real_smul]; push_cast; ring) ▸ hq_ne j
    · have hqp : ‖q j - p j‖ < ε := by simpa only [mem_ball, dist_eq_norm] using hq_coord j
      have hγj : γ s j = p j + ((1 - s : ℝ) : ℂ) * (q j - p j) := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, show z j = p j by simp [z, hpj],
          Complex.real_smul]; push_cast; ring
      refine norm_pos_iff.mp ?_; rw [hγj]
      have htri : ‖p j‖ ≤ ‖p j + ((1 - s : ℝ) : ℂ) * (q j - p j)‖ +
          ‖((1 - s : ℝ) : ℂ) * (q j - p j)‖ := by
        simpa only [add_sub_cancel_right] using
          norm_sub_le (p j + ((1 - s : ℝ) : ℂ) * (q j - p j)) (((1 - s : ℝ) : ℂ) * (q j - p j))
      have hmul : ‖((1 - s : ℝ) : ℂ) * (q j - p j)‖ ≤ 1 * ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_mul (by linarith [hs.1]) hqp.le (norm_nonneg _) zero_le_one
      linarith [hη_le hpj, hε_lt]
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' Dᶜ; have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let s₀ : ℝ := sInf S
  have hs₀_S : s₀ ∈ S := (isClosed_Icc.inter (hD_open.isClosed_compl.preimage hγ_cont)).csInf_mem
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hzD⟩ hS_bdd
  have hs₀_pos : 0 < s₀ :=
    lt_of_le_of_ne hs₀_S.1.1 fun h0 ↦ hs₀_S.2 (by simpa [γ, ← h0] using hq_mem.2)
  refine ⟨γ s₀, (ball_subset_ball (min_le_left _ _)).trans hball₀
    (convex_ball p ε hq_mem.1 hz_ball (sub_nonneg.mpr hs₀_S.1.2) hs₀_S.1.1 (by ring)),
    hs₀_S.2, ?_, hγ_ne hs₀_S.1⟩
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ γ (s₀ * (1 - 1 / ((n : ℝ) + 2))), fun n ↦ ?_, ?_⟩
  · have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have htn_lt : s₀ * (1 - 1 / ((n : ℝ) + 2)) < s₀ :=
      (mul_lt_iff_lt_one_right hs₀_pos).mpr (by linarith [div_pos one_pos hpos2])
    exact by_contra fun hnotD ↦ htn_lt.not_ge (csInf_le hS_bdd
      ⟨⟨mul_nonneg hs₀_pos.le (sub_nonneg.mpr ((div_lt_one hpos2).mpr (by linarith)).le),
        htn_lt.le.trans hs₀_S.1.2⟩, hnotD⟩)
  · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    exact (hγ_cont.tendsto s₀).comp (by
      simpa using (tendsto_const_nhds (x := s₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1))

/-- **Maximality of `diagConvDomain`.** Let `c : (Fin g → ℕ) → ℝ` have
nonnegative entries with `0 ∈ diagConvDomain c`. If `Ω ⊆ Fin g → ℂ` is open, preconnected, and
contains `0`, and `kExt` is sesqui-holomorphic on `Ω ×ˢ (star '' Ω)` and agrees with
`diagSeriesKernel c` on `(Ω ∩ diagConvDomain c) ×ˢ (Ω ∩ diagConvDomain c)`, then
`Ω ⊆ diagConvDomain c`. -/
theorem subset_diagConvDomain_of_eqOn {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    (h0D : (0 : Fin g → ℂ) ∈ diagConvDomain c) {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) (h0Ω : (0 : Fin g → ℂ) ∈ Ω)
    {kExt : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hkExt : DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ kExt p.1 (star p.2))
      (Ω ×ˢ (star '' Ω)))
    (heq : ∀ z ∈ Ω ∩ diagConvDomain c, ∀ w ∈ Ω ∩ diagConvDomain c,
      kExt z w = diagSeriesKernel c z w) : Ω ⊆ diagConvDomain c := by
  classical
  by_contra hnot
  obtain ⟨y, hyΩ, hyD, hy_cl, hy_ne⟩ := exists_nonzero_frontier_point (isOpen_diagConvDomain c)
    (isCompleteReinhardt_diagConvDomain c) h0D hΩ_open hΩ_conn h0Ω hnot
  have hpoly_D : ∀ w : Fin g → ℂ, (∀ j, ‖w j‖ < ‖y j‖) → w ∈ diagConvDomain c := fun w hwy ↦ by
    by_cases hg : Nonempty (Fin g)
    · have huniv : (Finset.univ : Finset (Fin g)).Nonempty := Finset.univ_nonempty
      let r : ℝ := (Finset.univ : Finset (Fin g)).inf' huniv fun j ↦ ‖y j‖ - ‖w j‖
      have hr : 0 < r := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ sub_pos.mpr (hwy j)
      obtain ⟨y', hy'_ball, hy'D⟩ := mem_closure_iff_nhds.mp hy_cl (ball y r)
        (isOpen_ball.mem_nhds (mem_ball_self hr))
      refine isCompleteReinhardt_iff.mp (isCompleteReinhardt_diagConvDomain c) hy'D fun j ↦ ?_
      have hdist : ‖y' j - y j‖ < r := by
        simpa only [mem_ball, dist_eq_norm] using
          (Set.ext_iff.mp (ball_pi y hr) y').mp hy'_ball j trivial
      have hr_le : r ≤ ‖y j‖ - ‖w j‖ :=
        Finset.inf'_le (f := fun j ↦ ‖y j‖ - ‖w j‖) (Finset.mem_univ j)
      have htri := norm_sub_norm_le (y j) (y' j); rw [norm_sub_rev] at htri; linarith
    · exact (show w = 0 from funext fun j ↦ (hg ⟨j⟩).elim) ▸ h0D
  let twoMul : (Fin g → ℕ) → (Fin g → ℕ) := fun a j ↦ 2 * a j
  have htwoMul_inj : Function.Injective twoMul := fun _ _ h ↦ funext fun j ↦ by
    have := congr_fun h j; dsimp [twoMul] at this; omega
  let b : (Fin g → ℕ) → ℝ :=
    fun β ↦ if ∀ j, 2 ∣ β j then c (fun j ↦ β j / 2) * ∏ j : Fin g, ‖y j‖ ^ β j else 0
  have hb_nonneg (β : Fin g → ℕ) : 0 ≤ b β := by
    dsimp [b]; split_ifs
    · exact mul_nonneg (hc _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    · exact le_rfl
  have hb_twoMul (a : Fin g → ℕ) : b (twoMul a) = c a * ∏ j : Fin g, ‖y j‖ ^ (2 * a j) := by
    have hev : ∀ j, 2 ∣ twoMul a j := fun j ↦ dvd_mul_right 2 (a j); simp [b, hev, twoMul]
  have hb_off (β : Fin g → ℕ) (hβ : β ∉ Set.range twoMul) : b β = 0 := ite_eq_right_iff.mpr
    fun hdvd ↦ (hβ ⟨fun j ↦ β j / 2, funext fun j ↦ Nat.mul_div_cancel' (hdvd j)⟩).elim
  have hterm_comp (ζ : Fin g → ℂ) (a : Fin g → ℕ) :
      (b (twoMul a) : ℂ) * ∏ j : Fin g, ζ j ^ twoMul a j = (c a : ℂ) * ∏ j : Fin g,
        ((ζ j * y j) * starRingEnd ℂ (starRingEnd ℂ (ζ j) * y j)) ^ a j := by
    rw [hb_twoMul]; push_cast; rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
    simp only [twoMul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, pow_mul]
    have hyn : ((‖y j‖ : ℂ) ^ 2) = y j * starRingEnd ℂ (y j) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [← mul_pow]; congr 1; rw [hyn]; ring
  have hscaled_mem {ζ : Fin g → ℂ} (hζ : ∀ j, ‖ζ j‖ < 1) :
      (fun j ↦ ζ j * y j) ∈ diagConvDomain c ∧
        (fun j ↦ starRingEnd ℂ (ζ j) * y j) ∈ diagConvDomain c :=
    ⟨hpoly_D _ fun j ↦ by
        rw [norm_mul]; exact (mul_lt_iff_lt_one_left (norm_pos_iff.mpr (hy_ne j))).mpr (hζ j),
      hpoly_D _ fun j ↦ by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_lt_iff_lt_one_left (norm_pos_iff.mpr (hy_ne j))).mpr (hζ j)⟩
  have hb_sum : ∀ ζ : Fin g → ℂ, (∀ j, ‖ζ j‖ < 1) →
      Summable fun β : Fin g → ℕ ↦ (b β : ℂ) * ∏ j : Fin g, ζ j ^ β j := fun ζ hζ ↦
    (htwoMul_inj.summable_iff fun β hβ ↦ by rw [hb_off β hβ, Complex.ofReal_zero, zero_mul]).mp <|
      (summable_diagSeriesKernel_of_mem_diagConvDomain
        (hscaled_mem hζ).1 (hscaled_mem hζ).2).congr fun a ↦ (hterm_comp ζ a).symm
  let φ : (Fin g → ℂ) → (Fin g → ℂ) × (Fin g → ℂ) :=
    fun ζ ↦ (fun j ↦ ζ j * y j, fun j ↦ ζ j * starRingEnd ℂ (y j))
  have hφ_diff : Differentiable ℂ φ := by fun_prop
  have hstar_open : IsOpen (star '' Ω) := (show star '' Ω = star ⁻¹' Ω from Set.ext fun w ↦
    ⟨fun ⟨_, hz, h⟩ ↦ by simpa [← h] using hz, fun hw ↦ ⟨star w, hw, star_star w⟩⟩) ▸
    hΩ_open.preimage continuous_star
  let N : Set (Fin g → ℂ) := φ ⁻¹' (Ω ×ˢ (star '' Ω))
  have hh_diff : DifferentiableOn ℂ
      (fun ζ ↦ kExt (fun j ↦ ζ j * y j) (fun j ↦ starRingEnd ℂ (ζ j) * y j)) N :=
    (hkExt.comp hφ_diff.differentiableOn (mapsTo_preimage φ _)).congr fun _ _ ↦ by
      simp only [Function.comp_apply, φ]; congr 1; ext j; simp
  have hh_eq : ∀ ζ ∈ N ∩ {ζ : Fin g → ℂ | ∀ j, ‖ζ j‖ < 1},
      kExt (fun j ↦ ζ j * y j) (fun j ↦ starRingEnd ℂ (ζ j) * y j) =
        ∑' β : Fin g → ℕ, (b β : ℂ) * ∏ j : Fin g, ζ j ^ β j := by
    rintro ζ ⟨hζN, hζ1⟩
    have hwΩ : (fun j ↦ starRingEnd ℂ (ζ j) * y j) ∈ Ω := by
      rcases hζN.2 with ⟨w, hw, hw_eq⟩
      exact (show (fun j ↦ starRingEnd ℂ (ζ j) * y j) = w from funext fun j ↦ by
        simpa [φ] using (congrArg (starRingEnd ℂ) (congr_fun hw_eq j)).symm) ▸ hw
    rw [heq _ ⟨hζN.1, (hscaled_mem hζ1).1⟩ _ ⟨hwΩ, (hscaled_mem hζ1).2⟩, diagSeriesKernel]; symm
    exact tsum_eq_tsum_of_ne_zero_bij (i := fun a : Function.support
        (fun a : Fin g → ℕ ↦ (c a : ℂ) * ∏ j : Fin g,
          ((ζ j * y j) * starRingEnd ℂ (starRingEnd ℂ (ζ j) * y j)) ^ a j) ↦ twoMul a.val)
      (fun _ _ ha ↦ Subtype.ext (htwoMul_inj ha))
      (fun β hβ ↦ by
        rcases (by_contra fun hn ↦ hβ (by dsimp only; rw [hb_off β hn, Complex.ofReal_zero,
          zero_mul]) : β ∈ Set.range twoMul) with ⟨a, rfl⟩
        exact ⟨⟨a, fun ha0 ↦ hβ (by dsimp only; rw [hterm_comp]; exact ha0)⟩, rfl⟩)
      (fun a ↦ hterm_comp ζ a.val)
  obtain ⟨t, ht1, ht_sum⟩ := exists_gt_one_summable_of_holomorphic_at_one hb_nonneg hb_sum
    ((hΩ_open.prod hstar_open).preimage hφ_diff.continuous)
    ⟨by simpa [φ] using hyΩ, ⟨y, hyΩ, funext fun j ↦ by simp [φ]⟩⟩ hh_diff hh_eq
  have ht_sum_a : Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, (t * ‖y j‖) ^ (2 * a j) :=
    (ht_sum.comp_injective htwoMul_inj).congr fun a ↦ by
      change b (twoMul a) * ∏ j : Fin g, t ^ twoMul a j = _
      rw [hb_twoMul, mul_assoc, ← Finset.prod_mul_distrib]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by simp only [twoMul, mul_pow, mul_comm])
  obtain ⟨M, hM⟩ := ht_sum_a.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have hty_bdd : (fun j ↦ ((t : ℂ) * y j) ^ 2) ∈
      monomialBoundedSet (fun a : Fin g → ℕ ↦ (c a : ℂ)) :=
    mem_monomialBoundedSet_iff.mpr ⟨M, fun a ↦ by
      rw [norm_sq_monomial_term, abs_of_nonneg (hc a)]
      simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hM ⟨a, rfl⟩⟩
  exact hyD (mem_diagConvDomain_iff.mpr
    (pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hty_bdd fun j _ ↦ by
      rw [mem_ball_zero_iff, norm_pow, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact pow_lt_pow_left₀ (lt_mul_of_one_lt_left (norm_pos_iff.mpr (hy_ne j)) ht1)
        (norm_nonneg _) two_ne_zero))

/-- Corollary of `subset_diagConvDomain_of_eqOn` when `kExt` is a holomorphic kernel on `Ω`. -/
theorem subset_diagConvDomain_of_isHolomorphicKernelOn {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    (h0D : (0 : Fin g → ℂ) ∈ diagConvDomain c) {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) (h0Ω : (0 : Fin g → ℂ) ∈ Ω)
    {kExt : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hkExt : IsHolomorphicKernelOn Ω kExt)
    (heq : ∀ z ∈ Ω ∩ diagConvDomain c, ∀ w ∈ Ω ∩ diagConvDomain c,
      kExt z w = diagSeriesKernel c z w) : Ω ⊆ diagConvDomain c :=
  subset_diagConvDomain_of_eqOn hc h0D hΩ_open hΩ_conn h0Ω hkExt.2 heq
end DiagonalKernels

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma finOne_norm_eq (x : Fin 1 → ℂ) : ‖x‖ = ‖x 0‖ := by
  rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton, coe_nnNorm]; rfl

/-- Non-vacuity witness: for the geometric kernel `c a = 1` on `Fin 1 → ℂ`, `diagConvDomain c` is
the open unit disc `Metric.ball 0 1`. -/
theorem diagConvDomain_const_one_finOne :
    diagConvDomain (fun _ : Fin 1 → ℕ ↦ (1 : ℝ)) = ball (0 : Fin 1 → ℂ) 1 := by
  ext x; rw [mem_ball_zero_iff, finOne_norm_eq]; constructor
  · intro hx; let e : ℕ → (Fin 1 → ℕ) := fun n _ ↦ n
    have hs' : Summable fun n : ℕ ↦ (‖x 0‖ ^ 2) ^ n :=
      ((summable_norm_of_mem_monomialConvDomain (mem_diagConvDomain_iff.mp hx)).comp_injective
        (show Function.Injective e from fun _ _ h ↦ congr_fun h 0)).congr fun n ↦ by simp [e]
    have hlt := summable_geometric_iff_norm_lt_one.mp hs'
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hlt)
  · intro hx
    have h1_bdd : (fun _ : Fin 1 ↦ (1 : ℂ)) ∈ monomialBoundedSet (fun _ : Fin 1 → ℕ ↦ (1 : ℂ)) :=
      mem_monomialBoundedSet_iff.mpr ⟨1, fun _ ↦ by simp⟩
    refine mem_diagConvDomain_iff.mpr
      (pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet h1_bdd fun j _ ↦ ?_)
    fin_cases j; rw [mem_ball_zero_iff, norm_pow, norm_one]
    exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero

private def finOneNatEquiv : ℕ ≃ (Fin 1 → ℕ) :=
  ⟨fun n _ ↦ n, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun j ↦ by fin_cases j; rfl⟩

/-- Non-vacuity witness: on `Metric.ball 0 1 ⊆ Fin 1 → ℂ`, the geometric diagonal kernel evaluates
to the Szegő kernel `(1 - z 0 * conj (w 0))⁻¹`. -/
theorem diagSeriesKernel_const_one_finOne {z w : Fin 1 → ℂ} (hz : z ∈ ball (0 : Fin 1 → ℂ) 1)
    (hw : w ∈ ball (0 : Fin 1 → ℂ) 1) :
    diagSeriesKernel (fun _ : Fin 1 → ℕ ↦ (1 : ℝ)) z w = (1 - z 0 * starRingEnd ℂ (w 0))⁻¹ := by
  rw [diagSeriesKernel, ← finOneNatEquiv.tsum_eq]
  have hz1 : ‖z 0‖ < 1 := by simpa [mem_ball_zero_iff, finOne_norm_eq] using hz
  have hw1 : ‖w 0‖ < 1 := by simpa [mem_ball_zero_iff, finOne_norm_eq] using hw
  have hnorm : ‖z 0 * starRingEnd ℂ (w 0)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hw1.le (norm_nonneg _)).trans_lt (by linarith)
  simpa [finOneNatEquiv] using tsum_geometric_of_norm_lt_one hnorm

/-- Non-vacuity witness: the geometric diagonal kernel `c a = 1` on `Fin 1 → ℂ` is a holomorphic
kernel on `Metric.ball 0 1`. -/
theorem isHolomorphicKernelOn_const_one_finOne : IsHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) 1)
    (diagSeriesKernel (fun _ : Fin 1 → ℕ ↦ (1 : ℝ))) :=
  diagConvDomain_const_one_finOne ▸ isHolomorphicKernelOn_diagSeriesKernel fun _ ↦ zero_le_one

/-- Non-vacuity witness: for `c(1) = 2` (and `0` elsewhere) on `Fin 1 → ℂ`,
`diagConvDomain c = Set.univ`. -/
theorem diagConvDomain_two_at_one_finOne :
    diagConvDomain (fun a : Fin 1 → ℕ ↦ if a 0 = 1 then (2 : ℝ) else 0) = univ := by
  ext x; simp only [mem_univ, iff_true, diagConvDomain_eq_setOf_exists_ball_summable, mem_ofPred_eq]
  refine ⟨1, zero_lt_one, fun _ _ ↦ summable_of_ne_finset_zero (s := {fun _ ↦ 1}) fun a ha ↦ ?_⟩
  have ha1 : a 0 ≠ 1 := fun h ↦
    ha (Finset.mem_singleton.mpr (funext fun j ↦ by fin_cases j; exact h))
  simp [ha1]

end Witnesses
end Complex
