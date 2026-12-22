/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
import PaperLib.Analysis.EllipticBoundarySystems.EpigraphKorn
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Proof of the Clamped First Korn Inequality on Connected Bounded Lipschitz Domains

This module proves `TauCeti.PDE.korn_first_clamped_inequality_proof` under standard Lean axioms,
establishing
that on every connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) and measurable boundary
subset `Γ_D ⊆ ∂Ω` of positive `(d - 1)`-dimensional surface measure, there exists `C > 0` such that
`C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2` for every `u ∈ H¹_{Γ_D}(Ω; ℝ^d)`.

The proof has three self-contained steps:
1. **Killing's Lemma (`exists_rigidMotion_of_sobolevSymmStrainL_eq_zero`)**: if `ε(u) = 0` on a
   connected bounded open domain `Ω ⊆ ℝ^d`, then the weak second derivatives `∂_k ∂_j u_i` vanish
   distributionally via the classical six-step index braid, so each `∂_j u_i` is constant on `Ω`
   and `u(x) = a + B x` a.e. with `B` skew-symmetric.
2. **Clamped Boundary Rigidity (`disjoint_ker_sobolevSymmStrainL_mixedDirichletSubmodule`)**: if a
   rigid motion `a + B x` has vanishing boundary trace on `Γ_D` with `σ_∂(Γ_D) > 0`, then its
   zero locus `Z = {x | a + B x = 0}` has positive `(d - 1)`-dimensional Hausdorff measure; since
   any nonzero skew-symmetric map has rank at least `2` (hence kernel dimension `< d - 1`), `B = 0`
   and consequently `a = 0`.
3. **Peetre--Tartar Compact-Error Estimate**: combining the (under standard Lean axioms) second Korn
   inequality
   (`korn_second_inequality_aux`), Rellich--Kondrachov compactness of `sobolevH1VecValueL`,
   and `ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate` yields the clamped first
   Korn inequality.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Bornology Filter LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal TestFunction

/-! ### Section 1: Killing's Lemma (Kernel of the Symmetric Strain Operator) -/

section KillingLemma

private theorem exists_rigidMotion_of_sobolevSymmStrainL_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : SobolevH1Vec Ω} (hu : sobolevSymmStrainL u = 0) :
    ∃ (a : EuclideanSpace ℝ (Fin d))
      (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ x y : EuclideanSpace ℝ (Fin d), ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ) ∧
      ∀ i : Fin d,
        W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ a i + B x i := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun m ↦ EuclideanSpace.single m (1 : ℝ)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_bdd.measure_lt_top⟩
  have hskew_lp (i j : Fin d) : w1pPartialDerivL j (u i) = -w1pPartialDerivL i (u j) := by
    have h0 : sobolevSymmStrainL u i j = 0 := by
      simpa only [PiLp.zero_apply] using congrArg (fun M ↦ M i j) hu
    rw [sobolevSymmStrainL_apply, smul_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left (h0.resolve_left (by norm_num))
  have hwd (i j : Fin d) :
      HasWeakLineDerivOn volume Ω (W1p.value (u i)) (w1pPartialDerivL j (u i)) (e j) := by
    refine ((W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn (e j)).congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae j (u i)] with x hx
    rw [innerSL_apply_apply, hx]
  -- Distributional vanishing of all second partial derivatives `∂_k (∂_j u_i) = 0`.
  have hsecond (φ : 𝓓(Ω, ℝ)) (i j k : Fin d) :
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (e k) •
        (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    let I : Fin d → Fin d → Fin d → ℝ := fun a b c ↦
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (e c) •
        (w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin d) → ℝ) x
    have hanti (a b c : Fin d) : I a b c = -I b a c := by
      have hae : (w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ -(w1pPartialDerivL a (u b) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        rw [hskew_lp a b]
        exact Lp.coeFn_neg (w1pPartialDerivL a (u b))
      dsimp only [I]
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, smul_neg]
    have hsym (a b c : Fin d) : I a b c = I a c b := by
      have hrep (p q : Fin d) : I a p q =
          -∫ x, lineDeriv ℝ (∂_{e q} φ : 𝓓(Ω, ℝ)) x (e p) • W1p.value (u a) x := by
        have h1 := (hwd a p).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{e q} φ)
        have h2 : (∫ x, (∂_{e q} φ) x •
            (w1pPartialDerivL p (u a) : EuclideanSpace ℝ (Fin d) → ℝ) x) = I a p q := by
          dsimp only [I]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [TestFunction.lineDerivOp_apply]
        linarith
      rw [hrep b c, hrep c b]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TestFunction.lineDeriv_lineDerivOp_comm φ (e c) (e b) x]
    have hbraid : I i j k = -I i j k := calc
      I i j k = -I j i k := hanti i j k
      _ = -I j k i := by rw [hsym j i k]
      _ = I k j i := by rw [hanti j k i, neg_neg]
      _ = I k i j := hsym k j i
      _ = -I i k j := hanti k i j
      _ = -I i j k := by rw [hsym i k j]
    change I i j k = 0
    linarith
  -- Each partial derivative `∂_j u_i` lies in `W^{1,2}(Ω)` with zero gradient, hence is constant.
  have hconst_exists (i j : Fin d) :
      ∃ c : ℝ, (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
    have hloc : LocallyIntegrableOn
        (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      IntegrableOn.locallyIntegrableOn
        ((Lp.memLp (w1pPartialDerivL j (u i))).integrable one_le_two)
    have hline (k : Fin d) :
        HasWeakLineDerivOn volume Ω (w1pPartialDerivL j (u i)) (fun _ ↦ (0 : ℝ)) (e k) := by
      rw [hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hloc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
      simpa using hsecond φ i j k
    have hwf0 : HasWeakFDerivOn volume Ω (w1pPartialDerivL j (u i))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
      refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc fun k ↦ ?_
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        zero_apply] using hline k
    have hwf : HasWeakFDerivOn volume Ω (w1pPartialDerivL j (u i))
        (fun x ↦ innerSL ℝ ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x)) := by
      refine hwf0.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      rw [hx, Pi.zero_apply, map_zero]
    let w : W1p volume Ω 2 := W1p.mk (w1pPartialDerivL j (u i)) 0 hwf
    have hw_grad : W1p.gradient w = 0 := W1p.gradient_mk _ _ hwf
    obtain ⟨c, hc⟩ :=
      W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hw_grad
    refine ⟨c, ?_⟩
    rw [show W1p.value w = w1pPartialDerivL j (u i) from W1p.value_mk _ _ hwf] at hc
    exact hc
  choose b hb using hconst_exists
  -- Anti-symmetry of the constant matrix `b i j = -b j i`.
  have : (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact Ω.isOpen.measure_ne_zero volume hconn.nonempty)
  have hb_skew (i j : Fin d) : b i j = -b j i := by
    have hae_neg : (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ -(w1pPartialDerivL i (u j) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [hskew_lp i j]
      exact Lp.coeFn_neg (w1pPartialDerivL i (u j))
    have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), b i j = -b j i := by
      filter_upwards [hb i j, hb j i, hae_neg] with x h1 h2 h3
      rw [← h1, h3, h2]
    exact hpt.exists.choose_spec
  -- Assemble the skew-symmetric linear operator `B`, `(B x)_i = ∑ j, b i j * x j`.
  let B_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, b i j * x j)
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := B_lin.toContinuousLinearMap
  have hB_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      B x i = ∑ j : Fin d, b i j * x j := by
    simp [B, B_lin]
  have hB_skew (x y : EuclideanSpace ℝ (Fin d)) : ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hB_apply, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_skew j i]
    ring
  -- Subtract the linear field `x ↦ B x i` from `u i`; the difference has vanishing gradient.
  obtain ⟨R, hΩ_sub⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hdiff_const (i : Fin d) :
      ∃ c : ℝ, W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c + B x i := by
    let g_i : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ b i j)
    let f_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ g_i
    have hf_eq (x : EuclideanSpace ℝ (Fin d)) : f_i x = B x i := by
      simp only [f_i, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        g_i, hB_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hf_mem : MemLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine MemLp.mono' (memLp_const (‖f_i‖ * max R 0)) f_i.continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hxR : ‖x‖ ≤ max R 0 := by
        have h1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hΩ_sub hx
        rw [mem_closedBall_zero_iff] at h1
        exact h1.trans (le_max_left R 0)
      exact (f_i.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg f_i))
    let gLp : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_i
    have hwf_v : HasWeakFDerivOn volume Ω (hf_mem.toLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ))
        (fun x ↦ innerSL ℝ (gLp x)) := by
      have hfd : ∀ x : EuclideanSpace ℝ (Fin d),
          fderiv ℝ (f_i : EuclideanSpace ℝ (Fin d) → ℝ) x = f_i := fun x ↦ f_i.hasFDerivAt.fderiv
      have hloc : LocallyIntegrableOn (fderiv ℝ (f_i : EuclideanSpace ℝ (Fin d) → ℝ))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
        rw [show fderiv ℝ (f_i : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ f_i from funext hfd]
        exact locallyIntegrableOn_const f_i
      refine ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
        (fun x _ ↦ f_i.differentiableAt)).congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_i] with x hx
      rw [hfd x, hx]
      rfl
    let v : W1p volume Ω 2 := W1p.mk (hf_mem.toLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ)) gLp hwf_v
    have hv_val : W1p.value v = hf_mem.toLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ) :=
      W1p.value_mk _ _ hwf_v
    have hv_grad : W1p.gradient v = gLp := W1p.gradient_mk _ _ hwf_v
    have hgrad_eq : W1p.gradient (u i - v) = 0 := by
      rw [map_sub, sub_eq_zero, hv_grad]
      refine Lp.ext ?_
      have hcoord : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d, W1p.gradient (u i) x j = g_i j := by
        rw [ae_all_iff]
        intro j
        filter_upwards [w1pPartialDerivL_apply_ae j (u i), hb i j] with x hx1 hx2
        have hx1' : W1p.gradient (u i) x j = w1pPartialDerivL j (u i) x := by
          rw [hx1, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
        rw [hx1', hx2]
      filter_upwards [hcoord, Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_i] with x hx1 hx2
      rw [hx2]
      exact PiLp.ext fun j ↦ hx1 j
    obtain ⟨c, hc⟩ :=
      W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad_eq
    refine ⟨c, ?_⟩
    filter_upwards [hc, W1p.value_sub_ae (u i) v, hf_mem.coeFn_toLp] with x h1 h2 h3
    rw [hv_val, Pi.sub_apply] at h2
    have hsub : W1p.value (u i) x - f_i x = c := by
      rw [← h3, ← h2]
      exact h1
    rw [← hf_eq x]
    linarith
  choose a_coord ha_coord using hdiff_const
  exact ⟨WithLp.toLp 2 a_coord, B, hB_skew, ha_coord⟩

end KillingLemma

/-! ### Section 2: Clamped Boundary Rigidity (Zero Kernel on `H¹_{Γ_D}`) -/

section ClampedRigidity

private theorem hausdorffMeasure_affineSubspace_eq_zero {d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    (hdim : Module.finrank ℝ W < m) (x₀ : EuclideanSpace ℝ (Fin d)) :
    μH[(m : ℝ)] {x : EuclideanSpace ℝ (Fin d) | x - x₀ ∈ W} = 0 := by
  let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' x₀ W
  have hmem : x₀ ∈ s := AffineSubspace.self_mem_mk' x₀ W
  have : Nonempty s := ⟨⟨x₀, hmem⟩⟩
  let q : s := ⟨x₀, hmem⟩
  have hs_eq : (s : Set (EuclideanSpace ℝ (Fin d))) = {x | x - x₀ ∈ W} := by
    ext x
    simp [s, AffineSubspace.mem_mk', vsub_eq_sub]
  have hdir : s.direction = W := AffineSubspace.direction_mk' x₀ W
  have hball (n : ℕ) :
      μH[(m : ℝ)] (closedBall x₀ (n : ℝ) ∩ (s : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    have hpre : (fun v : s.direction ↦ ((v +ᵥ q : s) : EuclideanSpace ℝ (Fin d))) ⁻¹'
        closedBall x₀ (n : ℝ) = closedBall (0 : s.direction) (n : ℝ) := by
      ext v
      change dist ((v : EuclideanSpace ℝ (Fin d)) + x₀) x₀ ≤ (n : ℝ) ↔ dist v 0 ≤ (n : ℝ)
      rw [dist_eq_norm, add_sub_cancel_right, dist_zero_right]
      rfl
    have hvol : μHE[Module.finrank ℝ s.direction]
        (closedBall x₀ (n : ℝ) ∩ (s : Set (EuclideanSpace ℝ (Fin d)))) < ⊤ := by
      rw [← s.volume_preimage_coe_vadd q, hpre]
      exact measure_closedBall_lt_top
    have hfin : μH[(Module.finrank ℝ s.direction : ℝ)]
        (closedBall x₀ (n : ℝ) ∩ (s : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ :=
      (Measure.euclideanHausdorffMeasure_lt_top_iff.mp hvol).ne
    have hlt : (Module.finrank ℝ s.direction : ℝ) < (m : ℝ) := by
      rw [hdir]
      exact_mod_cast hdim
    exact (Measure.hausdorffMeasure_zero_or_top hlt _).resolve_right hfin
  rw [← hs_eq]
  have hunion : (s : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ n : ℕ, closedBall x₀ (n : ℝ) ∩ (s : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Set.iUnion_inter, iUnion_closedBall_nat, univ_inter]
  rw [hunion]
  exact measure_iUnion_null hball

private theorem two_le_finrank_range_of_skew_ne_zero {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hskew : ∀ x y, ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ) (hB : B ≠ 0) :
    2 ≤ Module.finrank ℝ (LinearMap.range B.toLinearMap) := by
  obtain ⟨v, hv⟩ : ∃ v, B v ≠ 0 := by
    by_contra! h
    exact hB (ContinuousLinearMap.ext h)
  have hBv_pos : 0 < ‖B v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hB2v_ne : B (B v) ≠ 0 := by
    intro h0
    have h1 : ⟪B (B v), v⟫_ℝ = -⟪B v, B v⟫_ℝ := hskew (B v) v
    rw [h0, inner_zero_left, real_inner_self_eq_norm_sq] at h1
    linarith
  have hB2v_pos : 0 < ‖B (B v)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB2v_ne)
  have horth : ⟪B (B v), B v⟫_ℝ = 0 := by
    have h1 := hskew (B v) (B v)
    rw [real_inner_comm (B (B v)) (B v)] at h1
    linarith
  let w : Fin 2 → LinearMap.range B.toLinearMap :=
    ![⟨B v, ⟨v, rfl⟩⟩, ⟨B (B v), ⟨B v, rfl⟩⟩]
  have hind : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • B v + c 1 • B (B v) = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] using h1
    have hc0 : c 0 = 0 := by
      have h1 := congrArg (fun z ↦ ⟪z, B v⟫_ℝ) hval
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, horth, mul_zero, add_zero, inner_zero_left] at h1
      exact (mul_eq_zero.mp h1).resolve_right hBv_pos.ne'
    have hc1 : c 1 = 0 := by
      have h1 := congrArg (fun z ↦ ⟪z, B (B v)⟫_ℝ) hval
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, inner_zero_left] at h1
      rw [hc0, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hB2v_pos.ne'
    intro i
    fin_cases i <;> assumption
  simpa only [Fintype.card_fin] using hind.fintype_card_le_finrank

private theorem disjoint_ker_sobolevSymmStrainL_mixedDirichletSubmodule {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    Disjoint (sobolevSymmStrainL (Ω := Ω)).ker (mixedDirichletSubmodule hd hΩ ΓD) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := euclideanSurfaceMeasure (Ω : Set E)
  rw [Submodule.disjoint_def]
  intro u hu_ker hu_dir
  have hu_strain : sobolevSymmStrainL u = 0 := LinearMap.mem_ker.mp hu_ker
  obtain ⟨a, B, hB_skew, hu_rigid⟩ := exists_rigidMotion_of_sobolevSymmStrainL_eq_zero
    (isBoundedLipschitzDomain_iff.mp hΩ).1 hconn hu_strain
  -- Trace of `u` agrees with `a + B x` a.e. on `Γ_D`, and vanishes a.e. on `Γ_D`.
  let Z : Set E := {x : E | a + B x = 0}
  have hae_Z : ∀ᵐ x ∂σ.restrict ΓD, x ∈ Z := by
    have hcomp (i : Fin d) : ∀ᵐ x ∂σ.restrict ΓD, a i + B x i = 0 := by
      have hcont : ContinuousOn (fun x : E ↦ a i + B x i) (closure (Ω : Set E)) :=
        (continuous_const.add ((PiLp.continuous_apply 2 _ i).comp B.continuous)).continuousOn
      have htr : frontierTraceEuclidL hd hΩ (u i) =ᵐ[σ] fun x ↦ a i + B x i :=
        frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hcont (hu_rigid i)
      have htr_res : frontierTraceEuclidL hd hΩ (u i) =ᵐ[σ.restrict ΓD] fun x ↦ a i + B x i :=
        ae_restrict_of_ae htr
      have hpart : partialBoundaryTraceL hd hΩ ΓD (u i) = 0 := by
        have h0 : vecPartialBoundaryTraceL hd hΩ ΓD u = 0 :=
          (mem_mixedDirichletSubmodule_iff hd hΩ ΓD u).mp hu_dir
        simpa only [vecPartialBoundaryTraceL_apply, PiLp.zero_apply] using
          congrArg (fun v ↦ v i) h0
      have hzero : (partialBoundaryTraceL hd hΩ ΓD (u i) : E → ℝ) =ᵐ[σ.restrict ΓD] 0 := by
        rw [hpart]
        exact Lp.coeFn_zero ℝ 2 (σ.restrict ΓD)
      filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ ΓD (u i), htr_res, hzero] with x h1 h2 h3
      rw [← h2, ← h1]
      exact h3
    rw [← ae_all_iff] at hcomp
    filter_upwards [hcomp] with x hx
    exact PiLp.ext fun i ↦ by simpa only [PiLp.add_apply, PiLp.zero_apply] using hx i
  have hdiff_zero : σ (ΓD \ Z) = 0 := by
    have h1 : σ.restrict ΓD Zᶜ = 0 := ae_iff.mp hae_Z
    rw [Measure.restrict_apply' hΓD_meas, inter_comm] at h1
    exact h1
  have hΓD_pos' : 0 < μHE[d - 1] ΓD := by
    rwa [euclideanSurfaceMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet,
      inter_eq_left.mpr hΓD_sub] at hΓD_pos
  have hdiff_HE : μHE[d - 1] (ΓD \ Z) = 0 := by
    have hsub : ΓD \ Z ⊆ frontier (Ω : Set E) := sdiff_subset.trans hΓD_sub
    simpa only [σ, euclideanSurfaceMeasure_def,
      Measure.restrict_apply' isClosed_frontier.measurableSet, inter_eq_left.mpr hsub]
      using hdiff_zero
  have hZ_pos : 0 < μHE[d - 1] Z := by
    by_contra hle
    have hZ0 : μHE[d - 1] Z = 0 := le_antisymm (not_lt.mp hle) zero_le
    have hΓ0 : μHE[d - 1] ΓD = 0 := le_antisymm
      ((measure_mono (show ΓD ⊆ (ΓD \ Z) ∪ Z from fun x hx ↦ by
        by_cases h : x ∈ Z
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩)).trans
        ((measure_union_le _ _).trans (by rw [hdiff_HE, hZ0, add_zero])))
      zero_le
    exact hΓD_pos'.ne' hΓ0
  have hZ_nonempty : Z.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hZ_pos
    exact lt_irrefl 0 hZ_pos
  obtain ⟨x₀, hx₀⟩ := hZ_nonempty
  have hB_zero : B = 0 := by
    by_contra hB_ne
    have hrank : 2 ≤ Module.finrank ℝ (LinearMap.range B.toLinearMap) :=
      two_le_finrank_range_of_skew_ne_zero hB_skew hB_ne
    have hnull := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    rw [finrank_euclideanSpace_fin] at hnull
    have hker_lt : Module.finrank ℝ (LinearMap.ker B.toLinearMap) < d - 1 := by omega
    have hZ_eq : Z = {x : E | x - x₀ ∈ LinearMap.ker B.toLinearMap} := by
      ext x
      have hx₀' : a + B x₀ = 0 := hx₀
      simp only [Z, mem_ofPred_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        sub_eq_zero]
      constructor
      · intro hx
        have h1 : B x = -a := eq_neg_of_add_eq_zero_right hx
        have h2 : B x₀ = -a := eq_neg_of_add_eq_zero_right hx₀'
        rw [h1, h2]
      · intro hx
        rw [hx]
        exact hx₀'
    have hH_zero : μH[((d - 1 : ℕ) : ℝ)] Z = 0 := by
      rw [hZ_eq]
      exact hausdorffMeasure_affineSubspace_eq_zero hker_lt x₀
    have hHE_zero : μHE[d - 1] Z = 0 :=
      Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr hH_zero
    exact hZ_pos.ne' hHE_zero
  have ha_zero : a = 0 := by
    have hx₀' : a + B x₀ = 0 := hx₀
    rwa [hB_zero, zero_apply, add_zero] at hx₀'
  refine PiLp.ext fun i ↦ W1p.ext_value ?_
  have hv0 : W1p.value ((0 : SobolevH1Vec Ω) i) = 0 := by
    rw [PiLp.zero_apply, map_zero]
  rw [hv0]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hu_rigid i] with x hx
  rw [hx, ha_zero, hB_zero]
  simp

end ClampedRigidity

/-! ### Section 3: Rellich Compactness and Peetre--Tartar Assembly -/

section MainTheorem

private theorem isCompactOperator_sobolevH1VecValueL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (sobolevH1VecValueL (Ω := Ω)) := by
  have heq : (sobolevH1VecValueL (Ω := Ω) : SobolevH1Vec Ω → _) =
      (sobolevHkVecCastLEL (Ω := Ω) (Nat.zero_le 1) : SobolevHkVec Ω 1 → SobolevHkVec Ω 0) := by
    funext u
    refine PiLp.ext fun i ↦ ?_
    have h1 := sobolevHkVecCastLEL_apply (Ω := Ω) (Nat.zero_le 1) (u : SobolevHkVec Ω 1) i
    rw [wkpCastLEL_succ (le_refl 0), wkpCastLEL_refl, ContinuousLinearMap.id_comp,
      Wkp.lowerOrderL_apply, Wkp.lowerOrder_zero] at h1
    rw [sobolevH1VecValueL_apply]
    exact h1.symm
  rw [heq]
  exact isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain hd hΩ zero_lt_one

/-- **Clamped First Korn Inequality (pure-proof under standard Lean axioms)**: on every connected
bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`) and measurable clamping subset `Γ_D ⊆ ∂Ω` of positive surface measure, there
exists `C > 0` such that `C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2` for every
`u ∈ H¹_{Γ_D}(Ω; ℝ^d)`. -/
theorem korn_first_clamped_inequality_proof {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : MixedDirichletH1Vec hd hΩ ΓD,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hKorn₂⟩ := korn_second_inequality_aux hd hΩ
  have hK : IsCompactOperator (C₂ • sobolevH1VecValueL (Ω := Ω)) :=
    (isCompactOperator_sobolevH1VecValueL hd hΩ).smul C₂
  have hbound : ∀ u : SobolevH1Vec Ω,
      ‖u‖ ≤ C₂ * ‖sobolevSymmStrainL u‖ + ‖(C₂ • sobolevH1VecValueL (Ω := Ω)) u‖ := fun u ↦ by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hC₂.le, ← mul_add]
    exact hKorn₂ u
  have hdisj : Disjoint (sobolevSymmStrainL (Ω := Ω)).ker (mixedDirichletSubmodule hd hΩ ΓD) :=
    disjoint_ker_sobolevSymmStrainL_mixedDirichletSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  obtain ⟨c, hc, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (sobolevSymmStrainL (Ω := Ω)) hK hbound (isClosed_mixedDirichletSubmodule hd hΩ ΓD) hdisj
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun u ↦ ?_⟩
  have h1 : c * ‖(u : SobolevH1Vec Ω)‖ ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ :=
    hlin (u : SobolevH1Vec Ω) u.property
  have h2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) h1 2
  rw [mul_pow] at h2
  exact h2

end MainTheorem

end TauCeti.PDE
