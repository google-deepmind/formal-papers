/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.BoundaryOscillation
public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.DivRegular
import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryBounds
import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryLower
import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential
import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.HolderContinuity

/-!
# Wiener Criterion for Divergence-Form Uniformly Elliptic Operators

This module establishes the full equivalence between Wiener's dyadic capacity divergence
condition `HasWienerConditionAt mu (Omega : Set _) x₀` and variational boundary regularity
`IsDivRegularBoundaryPoint mu Omega a x₀` for second-order divergence-form operators
`-div(a ∇·)` with measurable, uniformly elliptic, symmetric matrix coefficients `a` on bounded
open subsets `Omega ⊆ ℝ^ι` in dimensions `|ι| ≥ 3`.

## Main declarations

* `TauCeti.PDE.isSymm_extendEllipticMatrix`: symmetry preservation under isotropic extension.
* `TauCeti.PDE.hasWienerConditionAt_imp_isDivRegularBoundaryPoint`: Wiener's condition implies
  divergence-form boundary regularity (via capacitary contraction iteration).
* `TauCeti.PDE.not_hasWienerConditionAt_exists_irregular_solution`: failure of Wiener's condition
  produces a smooth compactly supported boundary datum `0 ≤ g ≤ 1` with `g x₀ = 1` and a weak
  `a`-harmonic solution whose precise representative takes values `< 1 / 2` arbitrarily close to
  `x₀` inside `Omega`.
* `TauCeti.PDE.isDivRegularBoundaryPoint_imp_hasWienerConditionAt`: divergence-form boundary
  regularity implies Wiener's capacity divergence condition.

## References

* W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with
  discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 43--77.
* N. Wiener, *The Dirichlet problem*, J. Math. Phys. 3 (1924), 127--146.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Symmetry Extension -/

section SymmetryExtension

/-- Extending a symmetric matrix field on `S` by the isotropic matrix `lam • 1` outside `S`
produces a globally symmetric matrix field. -/
theorem isSymm_extendEllipticMatrix {ι : Type*} [DecidableEq ι] {X : Type*}
    {S : Set X} {lam : ℝ} {a : X → Matrix ι ι ℝ}
    (hsym : ∀ x ∈ S, (a x).IsSymm) (x : X) :
    (extendEllipticMatrix S lam a x).IsSymm := by
  by_cases hx : x ∈ S
  · rw [extendEllipticMatrix_of_mem hx]; exact hsym x hx
  · rw [extendEllipticMatrix_of_notMem hx]
    ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]

end SymmetryExtension

/-! ### 2. Wiener Condition Implies Divergence-Form Boundary Regularity -/

section Sufficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

omit [DecidableEq ι] in
/-- For smooth test functions `φ ∈ 𝓓(B₄, ℝ)` (`≥ 1` on a neighborhood of `K`) and
`ψ ∈ 𝓓(Omega, ℝ)` (disjoint from `K`), the positive-part infimum
`min(φ₊, (1 - M_r⁻¹ • ψ)₊)` lies in `capAdmissibleSet mu K B₄`. -/
private lemma w1pInf_posPart_mem_capAdmissibleSet
    {Omega B₄ : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B₄ : Set _))]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB₄ : K ⊆ (B₄ : Set _))
    (hK_disj : ∀ x ∈ K, x ∉ (Omega : Set _))
    (φ : 𝓓(B₄, ℝ)) {V : Set (EuclideanSpace ℝ ι)} (hV_open : IsOpen V) (hKV : K ⊆ V)
    (hφ1 : ∀ x ∈ V, 1 ≤ φ x) (ψ : 𝓓(Omega, ℝ)) (M_r : ℝ) :
    let uφ : W1p0 mu B₄ 2 :=
      ⟨W1p.ofTestFunctionₗ mu B₄ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    let Hψ : W1p0 mu Omega 2 :=
      ⟨W1p.ofTestFunctionₗ mu Omega 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    let zψ : W1p mu B₄ 2 := W1p.const 1 - M_r⁻¹ • W1p.restrictL (le_top : B₄ ≤ ⊤)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) Hψ : W1p mu ⊤ 2)
    let y : W1p mu B₄ 2 :=
      w1pInf (W1p.posPart (by norm_num) (uφ : W1p mu B₄ 2)) (W1p.posPart (by norm_num) zψ)
    ∃ hy : y ∈ w1p0Submodule mu B₄ 2,
      (⟨y, hy⟩ : W1p0 mu B₄ 2) ∈ capAdmissibleSet mu K B₄ := by
  intro uφ Hψ zψ y
  have hp1 : ∀ᵐ x ∂mu.restrict B₄,
      W1p.value (W1p.posPart (by norm_num) (uφ : W1p mu B₄ 2)) x =
        max (W1p.value (uφ : W1p mu B₄ 2) x) 0 := by
    rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
  have hp2 : ∀ᵐ x ∂mu.restrict B₄,
      W1p.value (W1p.posPart (by norm_num) zψ) x = max (W1p.value zψ x) 0 := by
    rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
  have hy_w1p0 : y ∈ w1p0Submodule mu B₄ 2 := by
    refine mem_w1p0Submodule_of_nonneg_of_le_mem ?_ ?_
      (W1p.posPart_mem_w1p0Submodule (by norm_num) uφ.property)
    · filter_upwards [value_w1pInf_ae (W1p.posPart (by norm_num) (uφ : W1p mu B₄ 2))
        (W1p.posPart (by norm_num) zψ), hp1, hp2] with x hinf h1 h2
      rw [hinf, h1, h2]; exact le_min (le_max_right _ _) (le_max_right _ _)
    · filter_upwards [value_w1pInf_ae (W1p.posPart (by norm_num) (uφ : W1p mu B₄ 2))
        (W1p.posPart (by norm_num) zψ)] with x hinf
      rw [hinf]; exact min_le_left _ _
  refine ⟨hy_w1p0, ?_⟩
  let U : Set (EuclideanSpace ℝ ι) := V ∩ (tsupport (ψ : EuclideanSpace ℝ ι → ℝ))ᶜ
  have hU_open : IsOpen U := hV_open.inter (isClosed_tsupport _).isOpen_compl
  have hKU : K ⊆ U := fun x hxK ↦ ⟨hKV hxK, fun ht ↦ hK_disj x hxK (ψ.tsupport_subset ht)⟩
  refine mem_capAdmissibleSet_of_ae_ge_one_nhd hK hKB₄ φ.hasCompactSupport φ.tsupport_subset
    hU_open hKU ?_ ?_
  · filter_upwards [value_w1pInf_ae (W1p.posPart (by norm_num) (uφ : W1p mu B₄ 2))
        (W1p.posPart (by norm_num) zψ), hp1, hp2,
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B₄) (p := 2) φ] with x hinf h1p h2p hφx hxF
    rw [hinf, h1p, h2p]
    have hφ0 : W1p.value (uφ : W1p mu B₄ 2) x = 0 := by
      change W1p.value (W1p.ofTestFunctionₗ mu B₄ 2 φ) x = 0
      rw [hφx, image_eq_zero_of_notMem_tsupport hxF]
    rw [hφ0, max_self, min_eq_left (le_max_right _ _)]
  have h1_ae := w1p_value_const_ae (mu := mu) (B := B₄) 1
  have hLext_zero : ∀ᵐ x ∂mu.restrict (U ∩ (B₄ : Set _)),
      W1p.value (W1p.restrictL (le_top : B₄ ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) Hψ : W1p mu ⊤ 2)) x = 0 := by
    have h3 := (ae_restrict_iff' Omega.isOpen.measurableSet).mp
      (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) ψ)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (w1p_value_restrictL_extendByZeroL_ae Omega B₄ Hψ),
      ae_restrict_of_ae (s := U ∩ (B₄ : Set _)) h3,
      ae_restrict_mem (hU_open.inter B₄.isOpen).measurableSet] with x hrx h3x hxU
    rw [hrx]
    by_cases hxO : x ∈ (Omega : Set _)
    · rw [indicator_of_mem hxO]
      change W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ) x = 0
      rw [h3x hxO]
      exact image_eq_zero_of_notMem_tsupport hxU.1.2
    · rw [indicator_of_notMem hxO]
  have hz_eq1 : ∀ᵐ x ∂mu.restrict (U ∩ (B₄ : Set _)), W1p.value zψ x = 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_sub_ae (W1p.const 1 : W1p mu B₄ 2)
          (M_r⁻¹ • W1p.restrictL (le_top : B₄ ≤ ⊤)
            (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) Hψ : W1p mu ⊤ 2))),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right h1_ae,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_smul_ae M_r⁻¹ (W1p.restrictL (le_top : B₄ ≤ ⊤)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) Hψ : W1p mu ⊤ 2))),
      hLext_zero] with x hsub h1c hsmul hL0
    rw [hsub, Pi.sub_apply, h1c, hsmul, Pi.smul_apply, smul_eq_mul, hL0, mul_zero, sub_zero]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (value_w1pInf_ae (W1p.posPart (by norm_num) (uφ : W1p mu B₄ 2))
        (W1p.posPart (by norm_num) zψ)),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hp1,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hp2,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B₄) (p := 2) φ),
    hz_eq1, ae_restrict_mem (hU_open.inter B₄.isOpen).measurableSet]
    with x hinf h1p h2p hφx hz1 hxU
  rw [hinf, h1p, h2p, hz1, max_eq_left zero_le_one]
  change 1 ≤ min (max (W1p.value (W1p.ofTestFunctionₗ mu B₄ 2 φ) x) 0) 1
  rw [hφx]
  exact le_min ((hφ1 x hxU.1.1).trans (le_max_left _ _)) le_rfl

omit [DecidableEq ι] in
/-- Pointwise infimum of a capacitary potential `w` for `K ⊆ B₄ \ Omega` with
`z = 1 - M_r⁻¹ • W₄` (where `W₄` is the zero extension of `H0 ∈ W_0^{1,2}(Omega)` restricted to
`B₄`) lies in `capAdmissibleSet mu K B₄`. -/
private lemma w1pInf_capPotential_sub_mem_capAdmissibleSet
    {Omega B₄ : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B₄ : Set _))]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB₄ : K ⊆ (B₄ : Set _))
    (hK_disj : ∀ x ∈ K, x ∉ (Omega : Set _))
    (w : W1p0 mu B₄ 2) (hw_mem : w ∈ capAdmissibleSet mu K B₄)
    (hw_nn : ∀ᵐ x ∂mu.restrict B₄, 0 ≤ W1p.value (w : W1p mu B₄ 2) x)
    (H0 : W1p0 mu Omega 2) {M_r : ℝ}
    (hz_nn : ∀ᵐ x ∂mu.restrict B₄, 0 ≤ W1p.value (W1p.const 1 - M_r⁻¹ •
      W1p.restrictL (le_top : B₄ ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)) x) :
    let z : W1p mu B₄ 2 := W1p.const 1 - M_r⁻¹ • W1p.restrictL (le_top : B₄ ≤ ⊤)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)
    ∃ hm : w1pInf (w : W1p mu B₄ 2) z ∈ w1p0Submodule mu B₄ 2,
      (⟨w1pInf (w : W1p mu B₄ 2) z, hm⟩ : W1p0 mu B₄ 2) ∈ capAdmissibleSet mu K B₄ := by
  intro z
  have hH0_cl : (H0 : W1p mu Omega 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ mu Omega 2)) := by
    rw [← coe_w1p0Submodule (mu := mu) (Omega := Omega) (p := (2 : ℝ≥0∞))]; exact H0.property
  obtain ⟨u_seq, hu_rng, hu_lim⟩ := mem_closure_iff_seq_limit.mp hH0_cl
  choose ψ hψ using hu_rng
  have hw_cl : w ∈ closure (capSmoothSet mu K B₄) := by rwa [← capAdmissibleSet_def]
  obtain ⟨w_seq, hw_rng, hw_lim⟩ := mem_closure_iff_seq_limit.mp hw_cl
  let L_ext : W1p0 mu Omega 2 →L[ℝ] W1p mu B₄ 2 :=
    (W1p.restrictL (le_top : B₄ ≤ ⊤)).comp
      ((w1p0Submodule mu ⊤ 2).toSubmodule.subtypeL.comp (W1p0.extendByZeroL (le_top : Omega ≤ ⊤)))
  let H_seq : ℕ → W1p0 mu Omega 2 := fun j ↦
    ⟨W1p.ofTestFunctionₗ mu Omega 2 (ψ j), W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ j)⟩
  have hH_lim : Tendsto H_seq atTop (𝓝 H0) := by
    rw [tendsto_subtype_rng]; simpa only [H_seq, hψ] using hu_lim
  let z_seq : ℕ → W1p mu B₄ 2 := fun j ↦ W1p.const 1 - M_r⁻¹ • L_ext (H_seq j)
  have hz_lim : Tendsto z_seq atTop (𝓝 z) :=
    tendsto_const_nhds.sub ((L_ext.continuous.tendsto H0 |>.comp hH_lim).const_smul M_r⁻¹)
  let y_seq : ℕ → W1p mu B₄ 2 := fun j ↦
    w1pInf (W1p.posPart (by norm_num) (w_seq j : W1p mu B₄ 2))
      (W1p.posPart (by norm_num) (z_seq j))
  have hy_both : ∀ j, ∃ hy : y_seq j ∈ w1p0Submodule mu B₄ 2,
      (⟨y_seq j, hy⟩ : W1p0 mu B₄ 2) ∈ capAdmissibleSet mu K B₄ := fun j ↦ by
    obtain ⟨φj, hφj_eq, Vj, hVj_open, hKVj, hφj1⟩ := (capSmoothSet_def mu K B₄ ▸ hw_rng j)
    have hstep := w1pInf_posPart_mem_capAdmissibleSet (mu := mu) hK hKB₄ hK_disj φj hVj_open
      hKVj hφj1 (ψ j) M_r
    have hL_apply : L_ext (H_seq j) = W1p.restrictL (le_top : B₄ ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) (H_seq j) : W1p mu ⊤ 2) := rfl
    simpa only [y_seq, z_seq, hL_apply, H_seq, ← hφj_eq] using hstep
  have hy_w1p0 : ∀ j, y_seq j ∈ w1p0Submodule mu B₄ 2 := fun j ↦ (hy_both j).1
  have hy_cap : ∀ j, (⟨y_seq j, hy_w1p0 j⟩ : W1p0 mu B₄ 2) ∈ capAdmissibleSet mu K B₄ :=
    fun j ↦ (hy_both j).2
  have hy_lim : Tendsto y_seq atTop (𝓝 (w1pInf (w : W1p mu B₄ 2) z)) := by
    have hw_val_lim : Tendsto (fun j ↦ (w_seq j : W1p mu B₄ 2)) atTop (𝓝 (w : W1p mu B₄ 2)) :=
      continuous_subtypeVal.continuousAt.tendsto.comp hw_lim
    have hp_w := ((W1p.continuous_posPart (by norm_num)).tendsto _).comp hw_val_lim
    rw [W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hw_nn] at hp_w
    have hp_z := ((W1p.continuous_posPart (by norm_num)).tendsto _).comp hz_lim
    rw [W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hz_nn] at hp_z
    exact (continuous_w1pInf.tendsto _).comp (hp_w.prodMk_nhds hp_z)
  have hm_w1p0 : w1pInf (w : W1p mu B₄ 2) z ∈ w1p0Submodule mu B₄ 2 :=
    (w1p0Submodule mu B₄ 2).isClosed.mem_of_tendsto hy_lim (Eventually.of_forall hy_w1p0)
  refine ⟨hm_w1p0, ?_⟩
  have hy_sub_lim : Tendsto (fun j ↦ (⟨y_seq j, hy_w1p0 j⟩ : W1p0 mu B₄ 2)) atTop
      (𝓝 ⟨w1pInf (w : W1p mu B₄ 2) z, hm_w1p0⟩) := by
    rw [tendsto_subtype_rng]; exact hy_lim
  exact (isClosed_capAdmissibleSet K B₄).mem_of_tendsto hy_sub_lim (Eventually.of_forall hy_cap)

/-- Single-scale capacitary contraction on abstract open `B₄ ≤ B`. -/
private lemma one_step_capacity_contraction [Nonempty ι]
    {Omega B B₄ : Opens (EuclideanSpace ℝ ι)} (hB₄_fin : mu (B₄ : Set _) ≠ ∞) (hB₄B : B₄ ≤ B)
    {K S₂ : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB₄ : K ⊆ (B₄ : Set _))
    (hK_disj : ∀ x ∈ K, x ∉ (Omega : Set _)) (hS₂B₄ : S₂ ⊆ (B₄ : Set _))
    {M_r α : ℝ} (hMr : 0 < M_r)
    {a_ext : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a_ext lam Lam)
    (ha : AEStronglyMeasurable a_ext (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a_ext x).IsSymm)
    (H0 : W1p0 mu Omega 2)
    (hW_sub : ∀ ζ : W1p0 mu B 2,
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (ζ : W1p mu B 2) x) →
        energyFormH1 a_ext 0 0
          (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
            W1p mu ⊤ 2)) (ζ : W1p mu B 2) ≤ 0)
    (hW_le : ∀ᵐ x ∂mu.restrict B₄,
      W1p.value (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
        W1p mu ⊤ 2)) x ≤ M_r)
    (hlow_est : ∀ᵐ x ∂mu.restrict S₂,
      α ≤ W1p.value (capPotential (mu := mu) (B := B₄) hB₄_fin hK hKB₄
        (hell.mono_set hB₄B) (ha.mono_measure (Measure.restrict_mono hB₄B le_rfl))
        (fun x hx ↦ hsym x (hB₄B hx)) : W1p mu B₄ 2) x) :
    ∀ᵐ x ∂mu.restrict S₂,
      W1p.value (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
        W1p mu ⊤ 2)) x ≤ M_r * (1 - α) := by
  have hell₄ : UniformlyEllipticOn (B₄ : Set _) a_ext lam Lam := hell.mono_set hB₄B
  have ha₄ : AEStronglyMeasurable a_ext (mu.restrict B₄) :=
    ha.mono_measure (Measure.restrict_mono hB₄B le_rfl)
  have hsym₄ : ∀ x ∈ (B₄ : Set _), (a_ext x).IsSymm := fun x hx ↦ hsym x (hB₄B hx)
  set w := capPotential (mu := mu) (B := B₄) hB₄_fin hK hKB₄ hell₄ ha₄ hsym₄
  have _ : IsFiniteMeasure (mu.restrict (B₄ : Set _)) := isFiniteMeasure_restrict.mpr hB₄_fin
  let W_top : W1p mu ⊤ 2 := (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)
  let W_B : W1p mu B 2 := W1p.restrictL (le_top : B ≤ ⊤) W_top
  let W₄ : W1p mu B₄ 2 := W1p.restrictL (le_top : B₄ ≤ ⊤) W_top
  have hW₄_eq : W₄ = W1p.restrictL hB₄B W_B :=
    (W1p.restrictL_restrictL (le_top : B ≤ ⊤) hB₄B W_top).symm
  let z : W1p mu B₄ 2 := W1p.const 1 - M_r⁻¹ • W₄
  have h1_ae := w1p_value_const_ae (mu := mu) (B := B₄) 1
  have hz_super : ∀ v : W1p0 mu B₄ 2,
      (∀ᵐ x ∂mu.restrict B₄, 0 ≤ W1p.value (v : W1p mu B₄ 2) x) →
        0 ≤ energyFormH1 a_ext 0 0 z (v : W1p mu B₄ 2) := by
    intro v hv
    dsimp only [z]
    rw [energyFormH1_const_sub_smul_left, hW₄_eq, energyFormH1_restrictL a_ext 0 0 hB₄B W_B v]
    have hsub := hW_sub (W1p0.extendByZeroL hB₄B v) (w1p0_extendByZeroL_nonneg_ae hB₄B v hv)
    nlinarith [inv_pos.mpr hMr]
  have hz_nn : ∀ᵐ x ∂mu.restrict B₄, 0 ≤ W1p.value z x := by
    have hW₄_le : ∀ᵐ x ∂mu.restrict B₄, W1p.value W₄ x ≤ M_r := by
      rw [hW₄_eq]
      filter_upwards [W1p.value_restrictL_ae hB₄B W_B, hW_le] with x hx1 hx2
      exact hx1.symm ▸ hx2
    filter_upwards [W1p.value_sub_ae (W1p.const 1 : W1p mu B₄ 2) (M_r⁻¹ • W₄), h1_ae,
      W1p.value_smul_ae M_r⁻¹ W₄, hW₄_le] with x hsub h1 hsmul hle
    rw [hsub, Pi.sub_apply, h1, hsmul, Pi.smul_apply, smul_eq_mul]
    have : M_r⁻¹ * W1p.value W₄ x ≤ 1 := by rw [inv_mul_le_iff₀ hMr, mul_one]; exact hle
    linarith
  have hinf_mem := w1pInf_capPotential_sub_mem_capAdmissibleSet hK hKB₄ hK_disj w
    (capPotential_mem hB₄_fin hK hKB₄ hell₄ ha₄ hsym₄)
    (capPotential_nonneg_ae hB₄_fin hK hKB₄ hell₄ ha₄ hsym₄) H0 hz_nn
  have hw_le_z := capPotential_le_of_inf_mem_capAdmissibleSet hB₄_fin hK hKB₄
    hell₄ ha₄ hsym₄ hz_super hinf_mem
  filter_upwards [hlow_est, ae_restrict_of_ae_restrict_of_subset hS₂B₄ hw_le_z,
    ae_restrict_of_ae_restrict_of_subset hS₂B₄
      (W1p.value_sub_ae (W1p.const 1 : W1p mu B₄ 2) (M_r⁻¹ • W₄)),
    ae_restrict_of_ae_restrict_of_subset hS₂B₄ h1_ae,
    ae_restrict_of_ae_restrict_of_subset hS₂B₄ (W1p.value_smul_ae M_r⁻¹ W₄),
    ae_restrict_of_ae_restrict_of_subset hS₂B₄ (W1p.value_restrictL_ae hB₄B W_B)]
    with x hαx hle hsub h1c hsmul hres
  have h1 : α ≤ 1 - M_r⁻¹ * W1p.value W_B x := by
    have h2 : α ≤ W1p.value z x := hαx.trans hle
    rw [hsub, Pi.sub_apply, h1c, hsmul, Pi.smul_apply, smul_eq_mul, hW₄_eq, hres] at h2
    exact h2
  have h3 : M_r⁻¹ * W1p.value W_B x ≤ 1 - α := by linarith
  exact (inv_mul_le_iff₀ hMr).mp h3

/-- Tail of a divergent `ℝ≥0∞` series whose terms are bounded by `1` has unbounded finite real
partial sums. -/
private lemma exists_finset_sum_ge_of_tsum_eq_top {f : ℕ → ℝ≥0∞}
    (hf1 : ∀ k, f k ≤ 1) (htop : ∑' k, f k = ⊤) (k₀ : ℕ) (A : ℝ) :
    ∃ m : ℕ, A ≤ ∑ j ∈ Finset.range m, (f (k₀ + j)).toReal := by
  have htail_top : ∑' j : ℕ, f (k₀ + j) = ⊤ := by
    have hsplit : ∑' k, f k = (∑ k ∈ Finset.range k₀, f k) + ∑' j, f (k₀ + j) := by
      simpa only [add_comm _ k₀] using
        (CompleteLattice.summable.sum_add_tsum_nat_add' (f := f) (k := k₀)).symm
    have hhead_lt : ∑ k ∈ Finset.range k₀, f k < ⊤ :=
      ENNReal.sum_lt_top.mpr fun k _ ↦ (hf1 k).trans_lt ENNReal.one_lt_top
    by_contra hne
    have hlt : ∑' j, f (k₀ + j) < ⊤ := lt_top_iff_ne_top.mpr hne
    have : ∑' k, f k < ⊤ := hsplit ▸ ENNReal.add_lt_top.mpr ⟨hhead_lt, hlt⟩
    exact this.ne htop
  by_contra hnot
  push Not at hnot
  have hle : ∀ s : Finset ℕ, ∑ j ∈ s, f (k₀ + j) ≤ ENNReal.ofReal (max A 0) := by
    intro s
    obtain ⟨m, hm⟩ : ∃ m : ℕ, s ⊆ Finset.range m :=
      ⟨s.sup id + 1, fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
    calc ∑ j ∈ s, f (k₀ + j)
        ≤ ∑ j ∈ Finset.range m, f (k₀ + j) := Finset.sum_le_sum_of_subset hm
      _ = ENNReal.ofReal (∑ j ∈ Finset.range m, (f (k₀ + j)).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (ENNReal.ofReal_toReal ((hf1 (k₀ + j)).trans_lt ENNReal.one_lt_top).ne).symm
      _ ≤ ENNReal.ofReal (max A 0) :=
          ENNReal.ofReal_le_ofReal ((hnot m).le.trans (le_max_left A 0))
  have htsum_le : ∑' j, f (k₀ + j) ≤ ENNReal.ofReal (max A 0) :=
    ENNReal.tsum_le_of_sum_range_le fun m ↦ hle (Finset.range m)
  rw [htail_top] at htsum_le
  exact (ENNReal.ofReal_lt_top.not_ge htsum_le).elim

/-- Maximum principle upper bound for a weak `a`-harmonic solution with bounded continuous trace. -/
private lemma ae_le_bound_of_harmonic_of_trace [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {g : EuclideanSpace ℝ ι → ℝ} {gw u : W1p mu Omega 2}
    (hgw_ae : g =ᵐ[mu.restrict Omega] W1p.value gw)
    (hu_trace : u - gw ∈ w1p0Submodule mu Omega 2)
    (hu_harm : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0)
    {M_g : ℝ} (hMg_nn : 0 ≤ M_g) (hg_le_Mg : ∀ x ∈ (Omega : Set _), g x ≤ M_g) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M_g := by
  have hOm_fin : mu (Omega : Set _) ≠ ∞ := hb.measure_lt_top.ne
  have _ : IsFiniteMeasure (mu.restrict (Omega : Set _)) := isFiniteMeasure_restrict.mpr hOm_fin
  have hbd : W1p.posPartAbove (by norm_num) hMg_nn u ∈ w1p0Submodule mu Omega 2 := by
    refine mem_w1p0Submodule_of_nonneg_of_le_mem ?_ ?_
      (W1p.posPart_mem_w1p0Submodule (by norm_num) hu_trace)
    · filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hMg_nn u] with x hx
      rw [hx]; exact le_max_right _ _
    · have hp : ∀ᵐ x ∂mu.restrict Omega,
          W1p.value (W1p.posPart (by norm_num) (u - gw)) x = max (W1p.value (u - gw) x) 0 := by
        rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
      filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hMg_nn u, hp,
        W1p.value_sub_ae u gw, hgw_ae, ae_restrict_mem Omega.isOpen.measurableSet]
        with x hpa hp1 hsub hgw hxO
      rw [hpa, hp1, hsub, Pi.sub_apply, ← hgw]
      exact max_le_max_right 0 (sub_le_sub_left (hg_le_Mg x hxO) _)
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hOm_fin hell.pos
  exact value_le_of_energyFormH1_nonpos (memLp_energyIntegrand_of_elliptic (B := Omega) hell ha)
    (Eventually.of_forall fun _ ↦ le_rfl) hMg_nn hbd hc₀
    (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v)
    (fun v _ ↦ (hu_harm v).le)

/-- Given `H ∈ W^{1,2}(Omega)` whose positive part lies in `W_0^{1,2}(Omega)` and which is
`a`-subharmonic on `Omega ⊓ B`, its zero-extended positive part on `B` is an `a_ext`-subsolution
bounded by `M` and agreeing with `max (W1p.value H) 0` on `Omega ∩ B`. -/
private lemma subsolution_extendByZero_posPart
    {Omega B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (H : W1p mu Omega 2) (hH_pos : W1p.posPart (by norm_num) H ∈ w1p0Submodule mu Omega 2)
    (hH_harm : ∀ v : W1p0 mu (Omega ⊓ B) 2,
      (∀ᵐ x ∂mu.restrict (Omega ⊓ B : Opens _), 0 ≤ W1p.value (v : W1p mu (Omega ⊓ B) 2) x) →
        energyFormH1 a 0 0 (W1p.restrictL inf_le_left H) (v : W1p mu (Omega ⊓ B) 2) ≤ 0)
    {M : ℝ} (hM_nn : 0 ≤ M) (hH_le_M : ∀ᵐ x ∂mu.restrict Omega, W1p.value H x ≤ M) :
    ∃ H0 : W1p0 mu Omega 2,
      (∀ ζ : W1p0 mu B 2,
        (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (ζ : W1p mu B 2) x) →
          energyFormH1 (extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _) lam a) 0 0
            (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
              W1p mu ⊤ 2)) (ζ : W1p mu B 2) ≤ 0) ∧
      (∀ᵐ x ∂mu.restrict B,
        W1p.value (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
          W1p mu ⊤ 2)) x ≤ M) ∧
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ (B : Set _)),
        W1p.value (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
          W1p mu ⊤ 2)) x = max (W1p.value H x) 0) := by
  have hw₀ : W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) H ∈ w1p0Submodule mu Omega 2 := by
    rwa [W1p.posPartAbove_zero]
  let H0 : W1p0 mu Omega 2 := ⟨W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) H, hw₀⟩
  have hW_sub := energyFormH1_extendByZeroL_posPartAbove_nonpos Omega B (hell.mono_set inf_le_left)
    (ha.mono_measure (Measure.restrict_mono inf_le_left le_rfl)) H le_rfl hw₀ hH_harm
  let W_B : W1p mu B 2 := W1p.restrictL (le_top : B ≤ ⊤)
    (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)
  have hW_val_B : ∀ᵐ x ∂mu.restrict B,
      W1p.value W_B x = (Omega : Set _).indicator (fun y ↦ max (W1p.value H y) 0) x := by
    have h3 := (ae_restrict_iff' Omega.isOpen.measurableSet).mp
      (W1p.value_posPartAbove_ae (by norm_num) (le_refl (0 : ℝ)) H)
    filter_upwards [w1p_value_restrictL_extendByZeroL_ae Omega B H0,
      ae_restrict_of_ae (s := (B : Set _)) h3] with x h1 h3x
    rw [h1]
    by_cases hxO : x ∈ (Omega : Set _)
    · rw [indicator_of_mem hxO, indicator_of_mem hxO]
      change W1p.value (W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) H) x = _
      rw [h3x hxO, sub_zero]
    · rw [indicator_of_notMem hxO, indicator_of_notMem hxO]
  have hW_le_M : ∀ᵐ x ∂mu.restrict B, W1p.value W_B x ≤ M := by
    have hO := (ae_restrict_iff' Omega.isOpen.measurableSet).mp hH_le_M
    filter_upwards [hW_val_B, ae_restrict_of_ae (s := (B : Set _)) hO] with x hWx hOx
    rw [hWx]
    by_cases hxO : x ∈ (Omega : Set _)
    · rw [indicator_of_mem hxO]; exact max_le (hOx hxO) hM_nn
    · rw [indicator_of_notMem hxO]; exact hM_nn
  have hW_eq_OB : ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ (B : Set _)),
      W1p.value W_B x = max (W1p.value H x) 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hW_val_B,
      ae_restrict_mem (Omega.isOpen.inter B.isOpen).measurableSet] with x hWv hx
    rw [hWv, indicator_of_mem hx.1]
  exact ⟨H0, hW_sub, hW_le_M, hW_eq_OB⟩

/-- Local truncated `a`-subsolution `H0 ∈ W_0^{1,2}(Omega)` whose zero extension to `B` is an
`a_ext`-subsolution bounded above by `M` and agrees with `(u - (g x₀ + ε))₊` on `Omega ∩ B`. -/
private lemma exists_local_subsolution_of_harmonic [Nonempty ι]
    {Omega B : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {x₀ : EuclideanSpace ℝ ι} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hB_eq : (B : Set (EuclideanSpace ℝ ι)) = ball x₀ (2 * R₀))
    {g : EuclideanSpace ℝ ι → ℝ} {gw u : W1p mu Omega 2}
    (hg_cont : Continuous g) (hgw_ae : g =ᵐ[mu.restrict Omega] W1p.value gw)
    (hu_trace : u - gw ∈ w1p0Submodule mu Omega 2)
    (hu_harm : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0)
    {ε : ℝ} (hg_local : ∀ x ∈ ball x₀ (4 * R₀), g x ≤ g x₀ + ε) :
    ∃ (H0 : W1p0 mu Omega 2) (M : ℝ), 0 ≤ M ∧
      (∀ ζ : W1p0 mu B 2,
        (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (ζ : W1p mu B 2) x) →
          energyFormH1 (extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _) lam a) 0 0
            (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
              W1p mu ⊤ 2)) (ζ : W1p mu B 2) ≤ 0) ∧
      (∀ᵐ x ∂mu.restrict B,
        W1p.value (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
          W1p mu ⊤ 2)) x ≤ M) ∧
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ (B : Set _)),
        W1p.value (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
          W1p mu ⊤ 2)) x = max (W1p.value u x - (g x₀ + ε)) 0) := by
  have hOm_fin : mu (Omega : Set _) ≠ ∞ := hb.measure_lt_top.ne
  have _ : IsFiniteMeasure (mu.restrict (Omega : Set _)) := isFiniteMeasure_restrict.mpr hOm_fin
  refine (hb.isCompact_closure.exists_bound_of_continuousOn hg_cont.continuousOn).elim
    fun M_g0 hMg0 ↦ ?_
  let M_g : ℝ := max M_g0 0
  have hMg_nn : 0 ≤ M_g := le_max_right _ _
  have hg_le_Mg : ∀ x ∈ (Omega : Set _), g x ≤ M_g := fun x hx ↦
    (le_abs_self (g x)).trans ((hMg0 x (subset_closure hx)).trans (le_max_left _ _))
  have hu_le_Mg : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M_g :=
    ae_le_bound_of_harmonic_of_trace hb hell ha hgw_ae hu_trace hu_harm hMg_nn hg_le_Mg
  let φ_cut : ContDiffBump x₀ := ⟨2 * R₀, 3 * R₀, by positivity, by linarith⟩
  let χ : EuclideanSpace ℝ ι → ℝ := φ_cut
  have hχ_one : ∀ y ∈ closedBall x₀ (2 * R₀), χ y = 1 :=
    fun y hy ↦ φ_cut.one_of_mem_closedBall hy
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := φ_cut.contDiff
  have hχ_tsupp : tsupport χ ⊆ closedBall x₀ (3 * R₀) := φ_cut.tsupport_eq.subset
  refine ((isCompact_closedBall x₀ (3 * R₀)).exists_bound_of_continuousOn
    (hχ_cd.continuous_fderiv (by simp)).continuousOn).elim fun M_f hMf ↦ ?_
  let k₁ : ℝ := g x₀ + ε
  let M_cut : ℝ := max 1 M_f
  have hMcut_nn : 0 ≤ M_cut := le_trans zero_le_one (le_max_left _ _)
  have hχ_bd : ∀ x ∈ (Omega : Set _), |χ x| ≤ M_cut := fun x _ ↦ by
    rw [abs_of_nonneg φ_cut.nonneg]; exact φ_cut.le_one.trans (le_max_left _ _)
  have hχ_gbd : ∀ x ∈ (Omega : Set _), ‖∇ χ x‖ ≤ M_cut := fun x _ ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]
    by_cases hx : x ∈ closedBall x₀ (3 * R₀)
    · exact (hMf x hx).trans (le_max_right _ _)
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hχ_tsupp h)), norm_zero]; exact hMcut_nn
  have h1_const_ae := w1p_value_const_ae (mu := mu) (B := Omega) k₁
  have hH_ex : ∃ H : W1p mu Omega 2,
      ∀ᵐ x ∂mu.restrict Omega, W1p.value H x = χ x * (W1p.value u x - k₁) := by
    refine ⟨W1p.contDiffSMul χ hχ_cd (M := M_cut) hMcut_nn hχ_bd hχ_gbd (u - W1p.const k₁), ?_⟩
    filter_upwards [W1p.value_contDiffSMul_ae hχ_cd hMcut_nn hχ_bd hχ_gbd (u - W1p.const k₁),
      W1p.value_sub_ae u (W1p.const k₁), h1_const_ae] with x hsm hsub hc
    rw [hsm, hsub, Pi.sub_apply, hc, smul_eq_mul]
  refine hH_ex.elim fun H hH_val_ae ↦ ?_
  have hH_pos_mem : W1p.posPart (by norm_num) H ∈ w1p0Submodule mu Omega 2 := by
    have hpH : ∀ᵐ x ∂mu.restrict Omega,
        W1p.value (W1p.posPart (by norm_num) H) x = max (W1p.value H x) 0 := by
      rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
    refine mem_w1p0Submodule_of_nonneg_of_le_mem ?_ ?_
      (W1p.posPart_mem_w1p0Submodule (by norm_num) hu_trace)
    · filter_upwards [hpH] with x hx; rw [hx]; exact le_max_right _ _
    · have hpug : ∀ᵐ x ∂mu.restrict Omega,
          W1p.value (W1p.posPart (by norm_num) (u - gw)) x = max (W1p.value (u - gw) x) 0 := by
        rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
      filter_upwards [hpH, hpug, hH_val_ae, W1p.value_sub_ae u gw, hgw_ae]
        with x h1 h2 hHv hsub hgw
      rw [h1, h2, hHv, hsub, Pi.sub_apply, ← hgw]
      by_cases hxB : x ∈ ball x₀ (4 * R₀)
      · refine max_le ?_ (le_max_right _ _)
        calc χ x * (W1p.value u x - k₁)
            ≤ χ x * max (W1p.value u x - g x) 0 := mul_le_mul_of_nonneg_left
              ((sub_le_sub_left (hg_local x hxB) _).trans (le_max_left _ _)) φ_cut.nonneg
          _ ≤ 1 * max (W1p.value u x - g x) 0 :=
              mul_le_mul_of_nonneg_right φ_cut.le_one (le_max_right _ _)
          _ = max (W1p.value u x - g x) 0 := one_mul _
      · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
          hxB (closedBall_subset_ball (by linarith) (hχ_tsupp ht))
        rw [hχ0, zero_mul, max_self]; exact le_max_right _ _
  have hH_harm : ∀ v : W1p0 mu (Omega ⊓ B) 2,
      (∀ᵐ x ∂mu.restrict (Omega ⊓ B : Opens _), 0 ≤ W1p.value (v : W1p mu (Omega ⊓ B) 2) x) →
        energyFormH1 a 0 0 (W1p.restrictL inf_le_left H) (v : W1p mu (Omega ⊓ B) 2) ≤ 0 := by
    intro v _
    have hHeq : W1p.restrictL (inf_le_left : Omega ⊓ B ≤ Omega) H =
        W1p.restrictL (inf_le_left : Omega ⊓ B ≤ Omega) (u - W1p.const k₁) := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_restrictL_ae (inf_le_left : Omega ⊓ B ≤ Omega) H,
        W1p.value_restrictL_ae (inf_le_left : Omega ⊓ B ≤ Omega) (u - W1p.const k₁),
        ae_restrict_of_ae_restrict_of_subset (inf_le_left : Omega ⊓ B ≤ Omega) hH_val_ae,
        ae_restrict_of_ae_restrict_of_subset (inf_le_left : Omega ⊓ B ≤ Omega)
          (W1p.value_sub_ae u (W1p.const k₁)),
        ae_restrict_of_ae_restrict_of_subset (inf_le_left : Omega ⊓ B ≤ Omega) h1_const_ae,
        ae_restrict_mem (Omega ⊓ B).isOpen.measurableSet] with x h1 h2 h3 h4 h5 hxU
      rw [h1, h2, h3, h4, Pi.sub_apply, h5,
        hχ_one x (ball_subset_closedBall (hB_eq ▸ hxU.2)), one_mul]
    rw [hHeq, energyFormH1_restrictL a 0 0 (inf_le_left : Omega ⊓ B ≤ Omega) (u - W1p.const k₁) v,
      energyFormH1_sub_const_left, hu_harm (W1p0.extendByZeroL (inf_le_left : Omega ⊓ B ≤ Omega) v)]
  let M : ℝ := max (M_g - k₁) 0
  have hH_le_M : ∀ᵐ x ∂mu.restrict Omega, W1p.value H x ≤ M := by
    filter_upwards [hu_le_Mg, hH_val_ae] with x huM hHv
    rw [hHv]
    calc χ x * (W1p.value u x - k₁)
        ≤ χ x * M := mul_le_mul_of_nonneg_left ((sub_le_sub_right huM k₁).trans (le_max_left _ _))
          φ_cut.nonneg
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right φ_cut.le_one (le_max_right _ _)
      _ = M := one_mul M
  refine (subsolution_extendByZero_posPart hell ha H hH_pos_mem hH_harm (le_max_right _ _)
    hH_le_M).elim fun H0 hH0 ↦ ⟨H0, M, le_max_right _ _, hH0.1, hH0.2.1, ?_⟩
  filter_upwards [hH0.2.2, ae_restrict_of_ae_restrict_of_subset inter_subset_left hH_val_ae,
    ae_restrict_mem (Omega.isOpen.inter B.isOpen).measurableSet] with x hWv hHv hx
  rw [hWv, hHv, hχ_one x (ball_subset_closedBall (hB_eq ▸ hx.2)), one_mul]

omit [DecidableEq ι] in
/-- Comparison between the dyadic Wiener term `t_k` and the contraction parameter `α_k` in
`ball x₀ (4 * r_k)`. -/
private lemma wiener_term_toReal_le_alpha [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι) (S : Set (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι)
    {r_k c_low C_dbl : ℝ} (hrk : 0 < r_k) (hc_low : 0 < c_low) (hCdbl : 0 < C_dbl)
    (hdbl : dirichletCapacity mu (S ∩ closedBall x₀ r_k) ⟨ball x₀ (2 * r_k), isOpen_ball⟩ ≤
      ENNReal.ofReal C_dbl *
        dirichletCapacity mu (S ∩ closedBall x₀ r_k) ⟨ball x₀ (4 * r_k), isOpen_ball⟩) :
    (dirichletCapacity mu (S ∩ closedBall x₀ r_k) ⟨ball x₀ (2 * r_k), isOpen_ball⟩ /
      dirichletCapacity mu (closedBall x₀ r_k) ⟨ball x₀ (2 * r_k), isOpen_ball⟩).toReal ≤
      (C_dbl / (c_low *
        (dirichletCapacity mu (closedBall (0 : EuclideanSpace ℝ ι) 1)
          ⟨ball 0 2, isOpen_ball⟩).toReal)) *
        (c_low * (dirichletCapacity mu (S ∩ closedBall x₀ r_k)
          ⟨ball x₀ (4 * r_k), isOpen_ball⟩).toReal / r_k ^ (Fintype.card ι - 2)) := by
  let C_unit : ℝ≥0∞ :=
    dirichletCapacity mu (closedBall (0 : EuclideanSpace ℝ ι) 1) ⟨ball 0 2, isOpen_ball⟩
  change _ ≤ (C_dbl / (c_low * C_unit.toReal)) * _
  have hCu_pos : 0 < C_unit := by
    simpa only [mul_one] using dirichletCapacity_closedBall_pos mu (0 : EuclideanSpace ℝ ι) one_pos
  have hCu_lt : C_unit < ⊤ := by
    simpa only [mul_one] using
      dirichletCapacity_closedBall_lt_top mu (0 : EuclideanSpace ℝ ι) one_pos
  have hCu_real_pos : 0 < C_unit.toReal := ENNReal.toReal_pos hCu_pos.ne' hCu_lt.ne
  have hcap4_lt : dirichletCapacity mu (S ∩ closedBall x₀ r_k)
      ⟨ball x₀ (4 * r_k), isOpen_ball⟩ < ⊤ :=
    (dirichletCapacity_anti_right mu _ (ball_subset_ball (by linarith))).trans_lt
      ((dirichletCapacity_mono_left mu inter_subset_right _).trans_lt
        (dirichletCapacity_closedBall_lt_top mu x₀ hrk))
  have hrpow_eq : r_k ^ ((finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2) =
      r_k ^ (Fintype.card ι - 2) := by
    rw [finrank_euclideanSpace, ← Nat.cast_ofNat (n := 2),
      ← Nat.cast_sub (by omega : 2 ≤ Fintype.card ι), Real.rpow_natCast]
  have hscale' : dirichletCapacity mu (closedBall x₀ r_k) ⟨ball x₀ (2 * r_k), isOpen_ball⟩ =
      ENNReal.ofReal (r_k ^ (Fintype.card ι - 2)) * C_unit := by
    simpa only [hrpow_eq, mul_one, C_unit] using lsw_cap_closedBall_eq_rpow_mul mu x₀ hrk
  have hdiv_le : dirichletCapacity mu (S ∩ closedBall x₀ r_k) ⟨ball x₀ (2 * r_k), isOpen_ball⟩ /
      dirichletCapacity mu (closedBall x₀ r_k) ⟨ball x₀ (2 * r_k), isOpen_ball⟩ ≤
      ENNReal.ofReal C_dbl * dirichletCapacity mu (S ∩ closedBall x₀ r_k)
        ⟨ball x₀ (4 * r_k), isOpen_ball⟩ / (ENNReal.ofReal (r_k ^ (Fintype.card ι - 2)) * C_unit) :=
    hscale' ▸ ENNReal.div_le_div_right hdbl _
  have htoReal := ENNReal.toReal_mono (ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcap4_lt.ne)
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hrk _)).ne' hCu_pos.ne')) hdiv_le
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCdbl.le,
    ENNReal.toReal_ofReal (pow_nonneg hrk.le _)] at htoReal
  rw [ENNReal.toReal_div]
  refine htoReal.trans_eq ?_
  field_simp [hc_low.ne', hCu_real_pos.ne', (pow_pos hrk (Fintype.card ι - 2)).ne']

/-- Iterated dyadic capacity contraction bound for a zero-extended local subsolution `H0`. -/
private lemma capacity_contraction_iterate [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega B : Opens (EuclideanSpace ℝ ι)}
    {a_ext : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell_ext : UniformlyEllipticOn (B : Set _) a_ext lam Lam)
    (ha_ext : AEStronglyMeasurable a_ext (mu.restrict B))
    (hsym_ext : ∀ x ∈ (B : Set _), (a_ext x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι} (H0 : W1p0 mu Omega 2)
    (hW_sub : ∀ ζ : W1p0 mu B 2,
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (ζ : W1p mu B 2) x) →
        energyFormH1 a_ext 0 0
          (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 :
            W1p mu ⊤ 2)) (ζ : W1p mu B 2) ≤ 0)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hW_le_M : ∀ᵐ x ∂mu.restrict B, W1p.value (W1p.restrictL (le_top : B ≤ ⊤)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)) x ≤ M)
    {k₀ : ℕ} (hball_sub_B : ∀ m : ℕ,
      (⟨ball x₀ (4 * ((2 : ℝ)⁻¹ ^ (k₀ + m))), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ B) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ m : ℕ,
      (∀ j < m,
        c_low * (dirichletCapacity mu ((Omega : Set _)ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ (k₀ + j)))
          ⟨ball x₀ (4 * (2 : ℝ)⁻¹ ^ (k₀ + j)), isOpen_ball⟩).toReal /
          ((2 : ℝ)⁻¹ ^ (k₀ + j)) ^ (Fintype.card ι - 2) ≤ 1) ∧
      ∀ᵐ x ∂mu.restrict (ball x₀ (4 * (2 : ℝ)⁻¹ ^ (k₀ + m))),
        W1p.value (W1p.restrictL (le_top : B ≤ ⊤)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)) x ≤
          M * ∏ j ∈ Finset.range m, (1 -
            c_low * (dirichletCapacity mu ((Omega : Set _)ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ (k₀ + j)))
              ⟨ball x₀ (4 * (2 : ℝ)⁻¹ ^ (k₀ + j)), isOpen_ball⟩).toReal /
              ((2 : ℝ)⁻¹ ^ (k₀ + j)) ^ (Fintype.card ι - 2)) := by
  refine (exists_mul_cap_div_le_capPotential_ae (mu := mu) hcard lam Lam hell_ext.pos).elim
    fun c_low hc_low ↦ ⟨c_low, hc_low.1, fun m ↦ ?_⟩
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  let α : ℕ → ℝ := fun k ↦
    c_low * (dirichletCapacity mu ((Omega : Set _)ᶜ ∩ closedBall x₀ (r k))
      ⟨ball x₀ (4 * r k), isOpen_ball⟩).toReal / (r k) ^ (Fintype.card ι - 2)
  change (∀ j < m, α (k₀ + j) ≤ 1) ∧
    ∀ᵐ x ∂mu.restrict (ball x₀ (4 * r (k₀ + m))),
      W1p.value (W1p.restrictL (le_top : B ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)) x ≤
        M * ∏ j ∈ Finset.range m, (1 - α (k₀ + j))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  induction m with
  | zero =>
      refine ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
      rw [Finset.prod_range_zero, mul_one]
      exact ae_restrict_of_ae_restrict_of_subset (hball_sub_B 0) hW_le_M
  | succ m ih =>
      obtain ⟨ih_le1, ih_ae⟩ := ih
      let M_m : ℝ := M * ∏ j ∈ Finset.range m, (1 - α (k₀ + j))
      have hMm_nn : 0 ≤ M_m := mul_nonneg hM_nn (Finset.prod_nonneg fun j hj ↦
        sub_nonneg.mpr (ih_le1 j (Finset.mem_range.mp hj)))
      have hr_step : 2 * r (k₀ + m) = 4 * r (k₀ + (m + 1)) := by
        dsimp only [r]; rw [← add_assoc, pow_succ]; ring
      let B₄ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r (k₀ + m)), isOpen_ball⟩
      let K_m := (Omega : Set _)ᶜ ∩ closedBall x₀ (r (k₀ + m))
      have hKm : IsCompact K_m := (isCompact_closedBall _ _).of_isClosed_subset
        (Omega.isOpen.isClosed_compl.inter isClosed_closedBall) inter_subset_right
      have hKmB : K_m ⊆ (B₄ : Set _) :=
        inter_subset_right.trans (closedBall_subset_ball (by linarith [hr_pos (k₀ + m)]))
      have hlow : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * r (k₀ + m))),
          α (k₀ + m) ≤ W1p.value (capPotential (mu := mu) (B := B₄) measure_ball_lt_top.ne hKm hKmB
            (hell_ext.mono_set (hball_sub_B m))
            (ha_ext.mono_measure (Measure.restrict_mono (hball_sub_B m) le_rfl))
            (fun x hx ↦ hsym_ext x (hball_sub_B m hx)) : W1p mu B₄ 2) x :=
        hc_low.2 (x₀ := x₀) (hr_pos (k₀ + m)) hKm inter_subset_right
          (hell_ext.mono_set (hball_sub_B m))
          (ha_ext.mono_measure (Measure.restrict_mono (hball_sub_B m) le_rfl))
          (fun x hx ↦ hsym_ext x (hball_sub_B m hx))
      have hα_m_le1 : α (k₀ + m) ≤ 1 := by
        have hle1 := ae_restrict_of_ae_restrict_of_subset
          (ball_subset_ball (by linarith [hr_pos (k₀ + m)] : 2 * r (k₀ + m) ≤ 4 * r (k₀ + m)))
          (capPotential_le_one_ae measure_ball_lt_top.ne hKm hKmB
            (hell_ext.mono_set (hball_sub_B m))
            (ha_ext.mono_measure (Measure.restrict_mono (hball_sub_B m) le_rfl))
            (fun x hx ↦ hsym_ext x (hball_sub_B m hx)))
        have _ : (ae (mu.restrict (ball x₀ (2 * r (k₀ + m))))).NeBot :=
          ae_restrict_neBot.mpr (measure_ball_pos mu x₀ (by positivity)).ne'
        obtain ⟨x, hx1, hx2⟩ := (hlow.and hle1).exists
        exact hx1.trans hx2
      refine ⟨fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ih_le1 j)
        (fun h ↦ h ▸ hα_m_le1), ?_⟩
      rw [Finset.prod_range_succ, ← mul_assoc]
      rcases hMm_nn.eq_or_lt with hMm0 | hMm_pos
      · have hzero : M_m * (1 - α (k₀ + m)) = 0 := by rw [← hMm0, zero_mul]
        refine ae_restrict_of_ae_restrict_of_subset (ball_subset_ball ?_)
          (ih_ae.mono fun x hx ↦ hx.trans_eq (hMm0.symm.trans hzero.symm))
        rw [← hr_step]; linarith [hr_pos (k₀ + m)]
      · have h2 := one_step_capacity_contraction (B₄ := B₄) measure_ball_lt_top.ne
          (hball_sub_B m) hKm hKmB (fun _ hx ↦ hx.1)
          (ball_subset_ball (by linarith [hr_pos (k₀ + m)])) hMm_pos
          hell_ext ha_ext hsym_ext H0 hW_sub ih_ae hlow
        exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr_step.ge) h2

/-- One-sided upper boundary estimate at a Wiener point for weak `a`-harmonic solutions. -/
private lemma eventually_ae_value_le_of_hasWienerConditionAt [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι}
    (hW : HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀)
    {g : EuclideanSpace ℝ ι → ℝ} {gw u : W1p mu Omega 2}
    (hg_cont : Continuous g) (hgw_ae : g =ᵐ[mu.restrict Omega] W1p.value gw)
    (hu_trace : u - gw ∈ w1p0Submodule mu Omega 2)
    (hu_harm : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ δ),
        W1p.value u x ≤ g x₀ + 2 * ε := by
  refine (Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x₀)) ε hε).elim
    fun R₀_raw hR₀p ↦ ?_
  let R₀ : ℝ := R₀_raw / 4
  have hR₀ : 0 < R₀ := div_pos hR₀p.1 (by norm_num)
  have hg_local : ∀ x ∈ ball x₀ (4 * R₀), g x ≤ g x₀ + ε := fun x hx ↦ by
    have h1 := hR₀p.2 (by rwa [show 4 * R₀ = R₀_raw by dsimp only [R₀]; ring] at hx)
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (2 * R₀), isOpen_ball⟩
  refine (exists_local_subsolution_of_harmonic hb hell ha hR₀ (B := B) rfl hg_cont hgw_ae
    hu_trace hu_harm hg_local).elim fun H0 hH0 ↦ hH0.elim fun M hM ↦ ?_
  have hM_nn := hM.1; have hW_sub := hM.2.1; have hW_le_M := hM.2.2.1; have hW_eq_OB := hM.2.2.2
  let a_ext := extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _) lam a
  have hell_ext : UniformlyEllipticOn (B : Set _) a_ext lam Lam :=
    (hell.mono_set inf_le_left).extendEllipticMatrix_univ.mono_set (subset_univ _)
  have ha_ext : AEStronglyMeasurable a_ext (mu.restrict B) :=
    ((ha.mono_measure (Measure.restrict_mono inf_le_left le_rfl)).extendEllipticMatrix
      (Omega ⊓ B).isOpen.measurableSet).mono_measure Measure.restrict_le_self
  have hsym_ext : ∀ x ∈ (B : Set _), (a_ext x).IsSymm := fun x _ ↦
    isSymm_extendEllipticMatrix (fun y hy ↦ hsym y ((inf_le_left : Omega ⊓ B ≤ Omega) hy)) x
  refine (exists_dirichletCapacity_ball_two_le_mul_four (mu := mu)).elim fun C_dbl hCdbl ↦ ?_
  have hr_pos : ∀ k : ℕ, (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := fun k ↦ pow_pos (by norm_num) k
  refine (exists_pow_lt_of_lt_one (half_pos hR₀)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).elim fun k₀ hk₀_raw ↦ ?_
  have hk₀ : 4 * (2 : ℝ)⁻¹ ^ k₀ ≤ 2 * R₀ := by linarith
  have hball_sub_B : ∀ m : ℕ,
      (⟨ball x₀ (4 * ((2 : ℝ)⁻¹ ^ (k₀ + m))), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ B :=
    fun m ↦ by
      have hr_le : (2 : ℝ)⁻¹ ^ (k₀ + m) ≤ (2 : ℝ)⁻¹ ^ k₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k₀ m)
      exact ball_subset_ball (by linarith)
  refine (capacity_contraction_iterate (mu := mu) hcard hell_ext ha_ext hsym_ext H0 hW_sub
    hM_nn hW_le_M hball_sub_B).elim fun c_low hc_low ↦ ?_
  have hiter := hc_low.2
  let α : ℕ → ℝ := fun k ↦
    c_low * (dirichletCapacity mu ((Omega : Set _)ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (4 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩).toReal /
      ((2 : ℝ)⁻¹ ^ k) ^ (Fintype.card ι - 2)
  let t : ℕ → ℝ≥0∞ := fun k ↦
    dirichletCapacity mu ((Omega : Set _)ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
    dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
  let C_unit : ℝ≥0∞ := dirichletCapacity mu (closedBall (0 : EuclideanSpace ℝ ι) 1)
    ⟨ball 0 2, isOpen_ball⟩
  have hCu_real_pos : 0 < C_unit.toReal := ENNReal.toReal_pos
    (by simpa only [mul_one, C_unit] using
      (dirichletCapacity_closedBall_pos mu (0 : EuclideanSpace ℝ ι) one_pos).ne')
    (by simpa only [mul_one, C_unit] using
      (dirichletCapacity_closedBall_lt_top mu (0 : EuclideanSpace ℝ ι) one_pos).ne)
  have ht_le_one : ∀ k, t k ≤ 1 := fun k ↦ by
    dsimp only [t]
    rw [ENNReal.div_le_iff (dirichletCapacity_closedBall_pos mu x₀ (hr_pos k)).ne'
      (dirichletCapacity_closedBall_lt_top mu x₀ (hr_pos k)).ne, one_mul]
    exact dirichletCapacity_mono_left mu inter_subset_right _
  have ht_le_alpha : ∀ k, (t k).toReal ≤ (C_dbl / (c_low * C_unit.toReal)) * α k := fun k ↦ by
    have h := wiener_term_toReal_le_alpha (mu := mu) hcard (Omega : Set _)ᶜ x₀ (hr_pos k)
      hc_low.1 hCdbl.1 (hCdbl.2 x₀ (hr_pos k)
        (S := (Omega : Set _)ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k)) inter_subset_right)
    dsimp only [t, α, C_unit]
    exact h
  let A_need : ℝ := max (Real.log ((M + 1) / ε)) 0
  let C_rat : ℝ := C_dbl / (c_low * C_unit.toReal)
  have hCrat_pos : 0 < C_rat := div_pos hCdbl.1 (mul_pos hc_low.1 hCu_real_pos)
  have hWt : ∑' k, t k = ⊤ := (hasWienerConditionAt_iff mu (Omega : Set _) x₀).mp hW
  refine (exists_finset_sum_ge_of_tsum_eq_top ht_le_one hWt k₀ (C_rat * A_need)).elim fun m hm ↦ ?_
  have hsum_α : A_need ≤ ∑ j ∈ Finset.range m, α (k₀ + j) := by
    have h1 : ∑ j ∈ Finset.range m, (t (k₀ + j)).toReal ≤
        C_rat * ∑ j ∈ Finset.range m, α (k₀ + j) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ ht_le_alpha (k₀ + j)
    nlinarith
  have hprod_le : M * ∏ j ∈ Finset.range m, (1 - α (k₀ + j)) ≤ ε := by
    have h1 : ∏ j ∈ Finset.range m, (1 - α (k₀ + j)) ≤
        Real.exp (- ∑ j ∈ Finset.range m, α (k₀ + j)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀
        (fun j hj ↦ sub_nonneg.mpr ((hiter m).1 j (Finset.mem_range.mp hj)))
        (fun j _ ↦ by linarith [Real.add_one_le_exp (- α (k₀ + j))])
    have h2 : Real.exp (- ∑ j ∈ Finset.range m, α (k₀ + j)) ≤ ε / (M + 1) := by
      calc Real.exp (- ∑ j ∈ Finset.range m, α (k₀ + j))
          ≤ Real.exp (- Real.log ((M + 1) / ε)) :=
            Real.exp_le_exp.mpr (neg_le_neg ((le_max_left _ _).trans hsum_α))
        _ = ε / (M + 1) := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hε), inv_div]
    calc M * ∏ j ∈ Finset.range m, (1 - α (k₀ + j))
        ≤ (M + 1) * (ε / (M + 1)) := by
          have : M * (ε / (M + 1)) ≤ (M + 1) * (ε / (M + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
          exact (mul_le_mul_of_nonneg_left (h1.trans h2) hM_nn).trans this
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine ⟨4 * (2 : ℝ)⁻¹ ^ (k₀ + m), mul_pos (by norm_num) (hr_pos _), ?_⟩
  have hsub_OB : (Omega : Set _) ∩ ball x₀ (4 * (2 : ℝ)⁻¹ ^ (k₀ + m)) ⊆
      (Omega : Set _) ∩ (B : Set _) :=
    inter_subset_inter_right (Omega : Set _) (hball_sub_B m)
  have h1 : ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (4 * (2 : ℝ)⁻¹ ^ (k₀ + m))),
      W1p.value (W1p.restrictL (le_top : B ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)) x ≤
        M * ∏ j ∈ Finset.range m, (1 - α (k₀ + j)) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (hiter m).2
  filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hsub_OB hW_eq_OB] with x hWs hWeq
  rw [hWeq] at hWs; linarith [(le_max_left _ _).trans (hWs.trans hprod_le)]

end Sufficiency

/-- **Wiener sufficiency for divergence-form operators**: if `Omega ⊆ ℝ^ι` (`|ι| ≥ 3`) is bounded
and satisfies Wiener's capacity divergence condition at `x₀`, then `x₀` is a divergence-form
regular boundary point for every uniformly elliptic measurable symmetric coefficient field `a`. -/
theorem hasWienerConditionAt_imp_isDivRegularBoundaryPoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι}
    (hW : HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀) :
    IsDivRegularBoundaryPoint mu Omega a x₀ := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have _ : IsFiniteMeasure (mu.restrict (Omega : Set _)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  intro g gw hg_cont hgw_ae u hu_trace hu_harm
  have hu_cont : ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u))
      (Omega : Set _) :=
    continuousOn_preciseRepresentative hell ha hu_harm
  have hu_ae_pr : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative Omega.isOpen
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.value u)).integrable one_le_two))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hup⟩ := eventually_ae_value_le_of_hasWienerConditionAt hcard hb hell ha hsym hW
    hg_cont hgw_ae hu_trace hu_harm (show 0 < ε / 3 by positivity)
  have hngw : (-g) =ᵐ[mu.restrict Omega] W1p.value (-gw) := by
    have hneg : W1p.value (-gw) = -W1p.value gw := map_neg _ _
    filter_upwards [hgw_ae, Lp.coeFn_neg (W1p.value gw)] with x hx hcoe
    rw [hneg, hcoe, Pi.neg_apply, Pi.neg_apply, hx]
  have hntrace : (-u) - (-gw) ∈ w1p0Submodule mu Omega 2 := by
    rw [show -u - -gw = -(u - gw) by abel]
    exact (w1p0Submodule mu Omega 2).neg_mem hu_trace
  have hnharm : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (-u) (v : W1p mu Omega 2) = 0 :=
    fun v ↦ by rw [energyFormH1_neg_left, hu_harm v, neg_zero]
  obtain ⟨δ₂, hδ₂, hlow⟩ := eventually_ae_value_le_of_hasWienerConditionAt hcard hb hell ha hsym hW
    hg_cont.neg hngw hntrace hnharm (show 0 < ε / 3 by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hxO hxdist ↦ ?_⟩
  have hx_in : x ∈ (Omega : Set _) ∩ ball x₀ (min δ₁ δ₂) := ⟨hxO, mem_ball.mpr hxdist⟩
  have hbound_ae : ∀ᵐ y ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (min δ₁ δ₂)),
      |TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) y - g x₀| ≤ 2 * (ε / 3) := by
    have hsub1 : (Omega : Set _) ∩ ball x₀ (min δ₁ δ₂) ⊆ (Omega : Set _) ∩ ball x₀ δ₁ :=
      inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
    have hsub2 : (Omega : Set _) ∩ ball x₀ (min δ₁ δ₂) ⊆ (Omega : Set _) ∩ ball x₀ δ₂ :=
      inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
    have hneg_u : W1p.value (-u) = -W1p.value u := map_neg _ _
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hup,
      ae_restrict_of_ae_restrict_of_subset hsub2 hlow,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hu_ae_pr,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (Lp.coeFn_neg (W1p.value u))]
      with y hy1 hy2 hpr hneg
    rw [hneg_u, hneg, Pi.neg_apply, Pi.neg_apply] at hy2
    rw [← hpr, abs_le]
    constructor <;> linarith
  have hpt : |TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) x - g x₀| ≤
      2 * (ε / 3) := by
    by_contra hgt
    push Not at hgt
    have hopen_set : IsOpen ((Omega : Set _) ∩ ball x₀ (min δ₁ δ₂)) :=
      Omega.isOpen.inter isOpen_ball
    have hcont_at : ContinuousAt
        (fun y ↦ |TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) y - g x₀|) x :=
      ((hu_cont.continuousAt (Omega.isOpen.mem_nhds hxO)).sub continuousAt_const).abs
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hopen_set.mem_nhds hx_in)
        (hcont_at.eventually (lt_mem_nhds hgt)))
    have hball_ae := ae_restrict_of_ae_restrict_of_subset
      (fun y hy ↦ (hρ_sub hy).1) hbound_ae
    have hne : (ae (mu.restrict (ball x ρ))).NeBot :=
      ae_restrict_neBot.mpr (measure_ball_pos mu x hρ).ne'
    obtain ⟨y, hy1, hy2⟩ := (hball_ae.and (ae_restrict_mem isOpen_ball.measurableSet)).exists
    exact ((hρ_sub hy2).2.not_ge hy1).elim
  rw [Real.dist_eq]
  linarith

/-! ### 3. Failure of Wiener Condition Produces an Irregular Weak Solution -/

section Necessity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- Subadditivity of `a`-capacitary potentials over dyadic annulus decompositions:
`w_{E K} ≤ ∑_{j < m} w_{A (K + j)} + w_{E (K + m)}` a.e. on `B_big`. -/
private lemma capPotential_dyadic_decomp_le [Nonempty ι]
    {Omega B_big : Opens (EuclideanSpace ℝ ι)} (hB : mu B_big ≠ ∞)
    {x₀ : EuclideanSpace ℝ ι} (hsub_B : closedBall x₀ 1 ⊆ (B_big : Set _))
    {a_ext : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B_big : Set _) a_ext lam Lam)
    (ha : AEStronglyMeasurable a_ext (mu.restrict B_big))
    (hsym : ∀ x ∈ (B_big : Set _), (a_ext x).IsSymm)
    (K m : ℕ) :
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
    let E : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦ (Omega : Set _)ᶜ ∩ closedBall x₀ (r k)
    let A : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦
      (Omega : Set _)ᶜ ∩ (closedBall x₀ (r k) \ ball x₀ (r (k + 1)))
    have hE_cpt : ∀ k, IsCompact (E k) := fun k ↦
      (isCompact_closedBall _ _).of_isClosed_subset
        (Omega.isOpen.isClosed_compl.inter isClosed_closedBall) inter_subset_right
    have hA_cpt : ∀ k, IsCompact (A k) := fun k ↦
      (isCompact_closedBall _ _).of_isClosed_subset
        (Omega.isOpen.isClosed_compl.inter (isClosed_closedBall.sdiff isOpen_ball))
        (inter_subset_right.trans sdiff_subset)
    have hE_sub : ∀ k, E k ⊆ (B_big : Set _) := fun k ↦
      inter_subset_right.trans ((closedBall_subset_closedBall
        (pow_le_one₀ (by positivity) (by norm_num))).trans hsub_B)
    have hA_sub : ∀ k, A k ⊆ (B_big : Set _) := fun k ↦
      (inter_subset_inter_right _ sdiff_subset).trans (hE_sub k)
    ∀ᵐ x ∂mu.restrict B_big,
      W1p.value (capPotential hB (hE_cpt K) (hE_sub K) hell ha hsym : W1p mu B_big 2) x ≤
        (∑ j ∈ Finset.range m,
          W1p.value (capPotential hB (hA_cpt (K + j)) (hA_sub (K + j)) hell ha hsym :
            W1p mu B_big 2) x) +
        W1p.value (capPotential hB (hE_cpt (K + m)) (hE_sub (K + m)) hell ha hsym :
          W1p mu B_big 2) x := by
  intro r E A hE_cpt hA_cpt hE_sub hA_sub
  induction m with
  | zero =>
      simp only [Finset.sum_range_zero, zero_add, add_zero]
      exact Eventually.of_forall fun _ ↦ le_rfl
  | succ m ih =>
      have hdecomp : E (K + m) ⊆ A (K + m) ∪ E (K + (m + 1)) := by
        intro x hx
        by_cases hxb : x ∈ ball x₀ (r (K + m + 1))
        · exact Or.inr ⟨hx.1, ball_subset_closedBall (by simpa only [add_assoc] using hxb)⟩
        · exact Or.inl ⟨hx.1, hx.2, hxb⟩
      have hstep := capPotential_le_add_of_subset_union hB (hE_cpt (K + m)) (hA_cpt (K + m))
        (hE_cpt (K + (m + 1))) (hE_sub (K + m)) (hA_sub (K + m)) (hE_sub (K + (m + 1)))
        hdecomp hell ha hsym
      filter_upwards [ih, hstep] with x hx1 hx2
      rw [Finset.sum_range_succ]
      linarith

/-- When Wiener's series converges at `x₀`, there is a dyadic scale `K` whose capacitary potential
`w_{E_K}` on `B_big` has ball averages `≤ 1 / 4` on every nested ball `B(x₀, 2^{-(K + m + 2)})`. -/
private lemma exists_small_avg_capPotential_of_not_hasWienerConditionAt [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega B_big : Opens (EuclideanSpace ℝ ι)} (hB_fin : mu (B_big : Set _) ≠ ∞)
    {x₀ : EuclideanSpace ℝ ι} (hball2_B : ball x₀ 2 ⊆ (B_big : Set _))
    {a_ext : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell_ext : UniformlyEllipticOn (B_big : Set _) a_ext lam Lam)
    (ha_ext : AEStronglyMeasurable a_ext (mu.restrict B_big))
    (hsym_ext : ∀ x ∈ (B_big : Set _), (a_ext x).IsSymm)
    (hnW : ¬ HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀) :
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
    let E : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦ (Omega : Set _)ᶜ ∩ closedBall x₀ (r k)
    have hE_cpt : ∀ k, IsCompact (E k) := fun k ↦
      (isCompact_closedBall _ _).of_isClosed_subset
        (Omega.isOpen.isClosed_compl.inter isClosed_closedBall) inter_subset_right
    have hE_sub : ∀ k, E k ⊆ (B_big : Set _) := fun k ↦
      inter_subset_right.trans ((closedBall_subset_closedBall
        (pow_le_one₀ (by positivity) (by norm_num))).trans
        ((closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)).trans hball2_B))
    ∃ K : ℕ, ∀ m : ℕ,
      ⨍ x in ball x₀ (r (K + m + 2)),
        W1p.value (capPotential hB_fin (hE_cpt K) (hE_sub K) hell_ext ha_ext hsym_ext :
          W1p mu B_big 2) x ∂mu ≤ 1 / 4 := by
  intro r E hE_cpt hE_sub
  set n : ℕ := Fintype.card ι
  have hcl1_B : closedBall x₀ 1 ⊆ (B_big : Set _) :=
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)).trans hball2_B
  have _ : IsFiniteMeasure (mu.restrict (B_big : Set _)) := isFiniteMeasure_restrict.mpr hB_fin
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  let A : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦
    (Omega : Set _)ᶜ ∩ (closedBall x₀ (r k) \ ball x₀ (r (k + 1)))
  have hA_cpt : ∀ k, IsCompact (A k) := fun k ↦
    (isCompact_closedBall _ _).of_isClosed_subset
      (Omega.isOpen.isClosed_compl.inter (isClosed_closedBall.sdiff isOpen_ball))
      (inter_subset_right.trans sdiff_subset)
  have hA_sub : ∀ k, A k ⊆ (B_big : Set _) := fun k ↦
    (inter_subset_inter_right _ sdiff_subset).trans (hE_sub k)
  let wE : ∀ k, W1p0 mu B_big 2 := fun k ↦
    capPotential hB_fin (hE_cpt k) (hE_sub k) hell_ext ha_ext hsym_ext
  let wA : ∀ k, W1p0 mu B_big 2 := fun k ↦
    capPotential hB_fin (hA_cpt k) (hA_sub k) hell_ext ha_ext hsym_ext
  let t : ℕ → ℝ≥0∞ := fun k ↦
    dirichletCapacity mu (E k) ⟨ball x₀ (2 * r k), isOpen_ball⟩ /
      dirichletCapacity mu (closedBall x₀ (r k)) ⟨ball x₀ (2 * r k), isOpen_ball⟩
  set C_unit : ℝ≥0∞ := dirichletCapacity mu (closedBall (0 : EuclideanSpace ℝ ι) 1)
    ⟨ball 0 2, isOpen_ball⟩
  have hCu_pos : 0 < C_unit := by
    simpa only [mul_one] using dirichletCapacity_closedBall_pos mu (0 : EuclideanSpace ℝ ι) one_pos
  have hCu_lt : C_unit < ⊤ := by
    simpa only [mul_one] using
      dirichletCapacity_closedBall_lt_top mu (0 : EuclideanSpace ℝ ι) one_pos
  have hCu_real_pos : 0 < C_unit.toReal := ENNReal.toReal_pos hCu_pos.ne' hCu_lt.ne
  have h2rk_B : ∀ k, (⟨ball x₀ (2 * r k), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ B_big := by
    intro k
    have h1 : 2 * r k ≤ 2 := by
      have := pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := k)
      dsimp only [r]; linarith
    exact (ball_subset_ball h1).trans hball2_B
  have hcap_le_t : ∀ k,
      (dirichletCapacity mu (E k) B_big).toReal / (r (k + 2)) ^ (n - 2) ≤
        4 ^ (n - 2) * C_unit.toReal * (t k).toReal := by
    intro k
    have hcap_le : dirichletCapacity mu (E k) B_big ≤
        dirichletCapacity mu (E k) ⟨ball x₀ (2 * r k), isOpen_ball⟩ :=
      dirichletCapacity_anti_right mu (E k) (h2rk_B k)
    have hcap2_lt : dirichletCapacity mu (E k) ⟨ball x₀ (2 * r k), isOpen_ball⟩ < ⊤ :=
      (dirichletCapacity_mono_left mu inter_subset_right _).trans_lt
        (dirichletCapacity_closedBall_lt_top mu x₀ (hr_pos k))
    have hscale := lsw_cap_closedBall_eq_rpow_mul mu x₀ (hr_pos k)
    have hrpow_eq : (r k) ^ ((finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2) =
        (r k) ^ (n - 2) := by
      rw [finrank_euclideanSpace, ← Nat.cast_ofNat (n := 2),
        ← Nat.cast_sub (by omega : 2 ≤ n), Real.rpow_natCast]
    have hscale' : dirichletCapacity mu (closedBall x₀ (r k)) ⟨ball x₀ (2 * r k), isOpen_ball⟩ =
        ENNReal.ofReal ((r k) ^ (n - 2)) * C_unit := by
      simpa only [hrpow_eq, mul_one, C_unit] using hscale
    have ht_real : (t k).toReal =
        (dirichletCapacity mu (E k) ⟨ball x₀ (2 * r k), isOpen_ball⟩).toReal /
          ((r k) ^ (n - 2) * C_unit.toReal) := by
      dsimp only [t]
      rw [hscale', ENNReal.toReal_div, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (hr_pos k).le _)]
    have hrk2 : r (k + 2) = r k / 4 := by dsimp only [r]; rw [pow_add]; norm_num; ring
    have hmono := ENNReal.toReal_mono hcap2_lt.ne hcap_le
    rw [ht_real, hrk2, div_pow]
    have h1 : (dirichletCapacity mu (E k) B_big).toReal / ((r k) ^ (n - 2) / 4 ^ (n - 2)) ≤
        (dirichletCapacity mu (E k) ⟨ball x₀ (2 * r k), isOpen_ball⟩).toReal /
          ((r k) ^ (n - 2) / 4 ^ (n - 2)) :=
      div_le_div_of_nonneg_right hmono (by positivity)
    refine h1.trans_eq ?_
    field_simp [(pow_pos (hr_pos k) (n - 2)).ne', hCu_real_pos.ne']
  obtain ⟨C_up, hCup_pos, hup_all⟩ :=
    exists_capPotential_ae_le_mul_cap_div (mu := mu) hcard lam Lam hell_ext.pos
  set v₀ : ℝ := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  set C₁ : ℝ := ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) / Real.sqrt lam) ^
    (2 * (n : ℝ) / ((n : ℝ) - 2))
  set M_L1 : ℝ := v₀ + C₁ * ((n : ℝ) - 2) / 2
  have hML1_pos : 0 < M_L1 := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hcard
    have h1 : (0 : ℝ) ≤ C₁ := Real.rpow_nonneg
      (div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _)) _
    have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    positivity
  set C_sum : ℝ := C_up * (4 ^ (n - 2) * C_unit.toReal)
  set C_rem : ℝ := (M_L1 / v₀) * max Lam lam * (4 ^ (n - 2) * C_unit.toReal)
  set C_tail : ℝ := max C_sum C_rem
  have hCtail_pos : 0 < C_tail := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have havg_bound : ∀ K m : ℕ,
      ⨍ x in ball x₀ (r (K + m + 2)), W1p.value (wE K : W1p mu B_big 2) x ∂mu ≤
        C_tail * ∑ j ∈ Finset.range (m + 1), (t (K + j)).toReal := by
    intro K m
    set B_m : Set (EuclideanSpace ℝ ι) := ball x₀ (r (K + m + 2))
    have hBm_sub : B_m ⊆ (B_big : Set _) :=
      (ball_subset_ball ((pow_le_one₀ (by positivity) (by norm_num)).trans (by norm_num))).trans
        hball2_B
    have hBm_pos : 0 < mu B_m := measure_ball_pos mu x₀ (hr_pos _)
    have hBm_lt : mu B_m < ⊤ := measure_ball_lt_top
    have _ : IsFiniteMeasure (mu.restrict B_m) := isFiniteMeasure_restrict.mpr hBm_lt.ne
    have hwA_le : ∀ j ∈ Finset.range m,
        ∀ᵐ x ∂mu.restrict B_m,
          W1p.value (wA (K + j) : W1p mu B_big 2) x ≤ C_sum * (t (K + j)).toReal := by
      intro j hj
      have hjlt : j < m := Finset.mem_range.mp hj
      have h2r_eq : 2 * r (K + j + 2) = r (K + j + 1) := by
        dsimp only [r]; rw [pow_succ]; ring
      have h2r_B : ball x₀ (2 * r (K + j + 2)) ⊆ (B_big : Set _) := by
        rw [h2r_eq]
        exact (ball_subset_ball ((pow_le_one₀ (by positivity) (by norm_num)).trans
          (by norm_num))).trans hball2_B
      have hdisj : Disjoint (A (K + j)) (ball x₀ (2 * r (K + j + 2))) := by
        rw [h2r_eq, Set.disjoint_left]
        intro x hxA hxB; exact hxA.2.2 hxB
      have hup := hup_all hB_fin (hA_cpt (K + j)) (hA_sub (K + j)) hell_ext ha_ext hsym_ext
        (hr_pos (K + j + 2)) h2r_B hdisj
      have hBm_sub_j : B_m ⊆ ball x₀ (r (K + j + 2)) :=
        ball_subset_ball (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBm_sub_j hup] with x hx
      refine hx.trans ?_
      have hcapAE : (dirichletCapacity mu (A (K + j)) B_big).toReal ≤
          (dirichletCapacity mu (E (K + j)) B_big).toReal := by
        have hElt : dirichletCapacity mu (E (K + j)) B_big < ⊤ :=
          (dirichletCapacity_anti_right mu _ (h2rk_B (K + j))).trans_lt
            ((dirichletCapacity_mono_left mu inter_subset_right _).trans_lt
              (dirichletCapacity_closedBall_lt_top mu x₀ (hr_pos (K + j))))
        exact ENNReal.toReal_mono hElt.ne
          (dirichletCapacity_mono_left mu (inter_subset_inter_right _ sdiff_subset) B_big)
      calc C_up * (dirichletCapacity mu (A (K + j)) B_big).toReal / (r (K + j + 2)) ^ (n - 2)
          ≤ C_up * ((dirichletCapacity mu (E (K + j)) B_big).toReal /
              (r (K + j + 2)) ^ (n - 2)) := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hcapAE (by positivity)) hCup_pos.le
        _ ≤ C_up * (4 ^ (n - 2) * C_unit.toReal * (t (K + j)).toReal) :=
            mul_le_mul_of_nonneg_left (hcap_le_t (K + j)) hCup_pos.le
        _ = C_sum * (t (K + j)).toReal := by dsimp only [C_sum]; ring
    have hsum_ae : ∀ᵐ x ∂mu.restrict B_m,
        W1p.value (wE K : W1p mu B_big 2) x ≤
          (∑ j ∈ Finset.range m, C_sum * (t (K + j)).toReal) +
            W1p.value (wE (K + m) : W1p mu B_big 2) x := by
      have hdecomp := ae_restrict_of_ae_restrict_of_subset hBm_sub
        (capPotential_dyadic_decomp_le (Omega := Omega) hB_fin hcl1_B hell_ext ha_ext hsym_ext K m)
      have hall_A : ∀ᵐ x ∂mu.restrict B_m, ∀ j ∈ Finset.range m,
          W1p.value (wA (K + j) : W1p mu B_big 2) x ≤ C_sum * (t (K + j)).toReal :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr hwA_le
      filter_upwards [hdecomp, hall_A] with x hdx hAx
      exact hdx.trans (add_le_add (Finset.sum_le_sum fun j hj ↦ hAx j hj) le_rfl)
    have hwEK_int : IntegrableOn (W1p.value (wE K : W1p mu B_big 2)) B_m mu :=
      IntegrableOn.mono_set ((Lp.memLp (W1p.value (wE K : W1p mu B_big 2))).integrable one_le_two)
        hBm_sub
    have hwEm_int : IntegrableOn (W1p.value (wE (K + m) : W1p mu B_big 2)) B_m mu :=
      IntegrableOn.mono_set
        ((Lp.memLp (W1p.value (wE (K + m) : W1p mu B_big 2))).integrable one_le_two) hBm_sub
    have havg_split : ⨍ x in B_m, W1p.value (wE K : W1p mu B_big 2) x ∂mu ≤
        (∑ j ∈ Finset.range m, C_sum * (t (K + j)).toReal) +
          ⨍ x in B_m, W1p.value (wE (K + m) : W1p mu B_big 2) x ∂mu := by
      have hint_rhs : IntegrableOn (fun x ↦ (∑ j ∈ Finset.range m, C_sum * (t (K + j)).toReal) +
          W1p.value (wE (K + m) : W1p mu B_big 2) x) B_m mu :=
        (integrableOn_const hBm_lt.ne).add hwEm_int
      have hmono := integral_mono_ae hwEK_int hint_rhs hsum_ae
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      have hBmr_pos : 0 < mu.real B_m := ENNReal.toReal_pos hBm_pos.ne' hBm_lt.ne
      have h1 := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hBmr_pos.le)
      rw [integral_add (integrableOn_const hBm_lt.ne) hwEm_int, setIntegral_const, smul_eq_mul,
        mul_add, ← mul_assoc, inv_mul_cancel₀ hBmr_pos.ne', one_mul] at h1
      exact h1
    have hrem_avg : ⨍ x in B_m, W1p.value (wE (K + m) : W1p mu B_big 2) x ∂mu ≤
        C_rem * (t (K + m)).toReal := by
      have hL1 := capPotential_setIntegral_ball_le hcard hB_fin (hE_cpt (K + m)) (hE_sub (K + m))
        hell_ext ha_ext hsym_ext (hr_pos (K + m + 2)) hBm_sub
      have hE_le : energyFormH1 a_ext 0 0 (wE (K + m) : W1p mu B_big 2)
            (wE (K + m) : W1p mu B_big 2) ≤
          max Lam lam * (dirichletCapacity mu (E (K + m)) B_big).toReal :=
        (capPotential_energy_comparable_dirichletCapacity hB_fin (hE_cpt (K + m))
          (hE_sub (K + m)) hell_ext ha_ext hsym_ext).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left Lam lam) ENNReal.toReal_nonneg)
      have hBm_meas : mu.real B_m = r (K + m + 2) ^ n * v₀ := by
        dsimp only [B_m, v₀]
        rw [measureReal_def, Measure.addHaar_ball_of_pos mu x₀ (hr_pos _),
          finrank_euclideanSpace, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (hr_pos _).le _), measureReal_def]
      rw [setAverage_eq, smul_eq_mul, hBm_meas]
      calc (r (K + m + 2) ^ n * v₀)⁻¹ *
            ∫ x in B_m, W1p.value (wE (K + m) : W1p mu B_big 2) x ∂mu
          ≤ (r (K + m + 2) ^ n * v₀)⁻¹ *
              (M_L1 * (max Lam lam * (dirichletCapacity mu (E (K + m)) B_big).toReal) *
                r (K + m + 2) ^ 2) := by
            gcongr
            exact hL1.trans (by gcongr)
        _ = (M_L1 / v₀) * max Lam lam *
              ((dirichletCapacity mu (E (K + m)) B_big).toReal / r (K + m + 2) ^ (n - 2)) := by
            have hrn : r (K + m + 2) ^ n = r (K + m + 2) ^ (n - 2) * r (K + m + 2) ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hrn]
            field_simp [hv₀_pos.ne', (pow_pos (hr_pos (K + m + 2)) (n - 2)).ne',
              (hr_pos (K + m + 2)).ne']
        _ ≤ (M_L1 / v₀) * max Lam lam * (4 ^ (n - 2) * C_unit.toReal * (t (K + m)).toReal) :=
            mul_le_mul_of_nonneg_left (hcap_le_t (K + m))
              (mul_nonneg (div_nonneg hML1_pos.le hv₀_pos.le)
                (lt_of_lt_of_le hell_ext.pos (le_max_right _ _)).le)
        _ = C_rem * (t (K + m)).toReal := by dsimp only [C_rem]; ring
    refine havg_split.trans ?_
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun _ _ ↦
        mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
      (hrem_avg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))
  have htsum_lt : ∑' k, t k < ⊤ := lt_top_iff_ne_top.mpr hnW
  have hsummable : Summable (fun k ↦ (t k).toReal) :=
    ENNReal.summable_toReal htsum_lt.ne
  obtain ⟨K, hK_tail⟩ : ∃ K : ℕ,
      ∀ m : ℕ, C_tail * ∑ j ∈ Finset.range (m + 1), (t (K + j)).toReal ≤ 1 / 4 := by
    have htend : Tendsto (fun K ↦ ∑' j : ℕ, (t (K + j)).toReal) atTop (𝓝 0) := by
      have h1 := tendsto_sum_nat_add (fun k ↦ (t k).toReal)
      simpa only [add_comm _] using h1
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (1 / (4 * C_tail)) (by positivity))
    refine ⟨K, fun m ↦ ?_⟩
    have hK0 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at hK0
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (t (K + j)).toReal ≤
        ∑' j : ℕ, (t (K + j)).toReal :=
      (hsummable.comp_injective (add_right_injective K)).sum_le_tsum (Finset.range (m + 1))
        (fun _ _ ↦ ENNReal.toReal_nonneg)
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans hK0.le) hCtail_pos.le
    exact hmul.trans_eq (by field_simp [hCtail_pos.ne'])
  exact ⟨K, fun m ↦ (havg_bound K m).trans (hK_tail m)⟩

end Necessity

/-- Comparison of a weak `a`-harmonic solution `u` on `Omega ≤ B_big` with boundary datum
`0 ≤ g ≤ 1` against the capacitary potential `wEK` of a compact set `E_K ⊆ B_big` containing
`tsupport g \ Omega`. -/
private lemma ae_le_capPotential_of_harmonic_of_cutoff
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega B_big : Opens (EuclideanSpace ℝ ι)}
    (hOmega_B : Omega ≤ B_big) (hOm_fin : mu (Omega : Set _) ≠ ∞) (hB_fin : mu (B_big : Set _) ≠ ∞)
    {E_K : Set (EuclideanSpace ℝ ι)} (hEK_cpt : IsCompact E_K) (hEK_sub : E_K ⊆ (B_big : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_cpt : HasCompactSupport g)
    (hg_le1 : ∀ x, g x ≤ 1) (hg_EK : ∀ x ∈ tsupport g, x ∉ (Omega : Set _) → x ∈ E_K)
    {gw u : W1p mu Omega 2} (hgw_ae : g =ᵐ[mu.restrict Omega] W1p.value gw)
    (hu_trace : u - gw ∈ w1p0Submodule mu Omega 2)
    (hu_harm0 : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) :
    let a_ext := extendEllipticMatrix (Omega : Set _) lam a
    let hell_ext : UniformlyEllipticOn (B_big : Set _) a_ext lam Lam :=
      hell.extendEllipticMatrix_univ.mono_set (subset_univ _)
    let ha_ext : AEStronglyMeasurable a_ext (mu.restrict B_big) :=
      (ha.extendEllipticMatrix Omega.isOpen.measurableSet).mono_measure Measure.restrict_le_self
    let hsym_ext : ∀ x ∈ (B_big : Set _), (a_ext x).IsSymm := fun x _ ↦
      isSymm_extendEllipticMatrix hsym x
    let wEK := capPotential (mu := mu) hB_fin hEK_cpt hEK_sub hell_ext ha_ext hsym_ext
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value u x ≤ W1p.value (W1p.restrictL hOmega_B (wEK : W1p mu B_big 2)) x := by
  intro a_ext hell_ext ha_ext hsym_ext wEK
  have hgw_le_wE : W1p.posPart (by norm_num) (gw - W1p.restrictL hOmega_B (wEK : W1p mu B_big 2)) ∈
      w1p0Submodule mu Omega 2 := by
    have hw_cl : wEK ∈ closure (capSmoothSet mu E_K B_big) := by
      rw [← capAdmissibleSet_def]
      exact capPotential_mem hB_fin hEK_cpt hEK_sub hell_ext ha_ext hsym_ext
    obtain ⟨w_seq, hw_rng, hw_lim⟩ := mem_closure_iff_seq_limit.mp hw_cl
    let seq : ℕ → W1p mu Omega 2 := fun j ↦
      W1p.posPart (by norm_num)
        (gw - W1p.restrictL hOmega_B (W1p.posPart (by norm_num) (w_seq j : W1p mu B_big 2)))
    have hseq_mem : ∀ j, seq j ∈ w1p0Submodule mu Omega 2 := fun j ↦ by
      obtain ⟨φj, hφj_eq, Vj, hVj_open, hKVj, hφj1⟩ := (capSmoothSet_def mu E_K B_big ▸ hw_rng j)
      let F_j : Set (EuclideanSpace ℝ ι) := tsupport g \ Vj
      have hFj_cpt : IsCompact F_j :=
        hg_cpt.isCompact.of_isClosed_subset ((isClosed_tsupport g).sdiff hVj_open) sdiff_subset
      have hFj_sub : F_j ⊆ (Omega : Set _) := fun x hx ↦ by
        by_contra hxO; exact hx.2 (hKVj (hg_EK x hx.1 hxO))
      refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hFj_cpt hFj_sub ?_
      have hp_out : ∀ᵐ x ∂mu.restrict Omega,
          W1p.value (seq j) x =
            max (W1p.value (gw - W1p.restrictL hOmega_B
              (W1p.posPart (by norm_num) (w_seq j : W1p mu B_big 2))) x) 0 := by
        dsimp only [seq]; rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
      have hp_in : ∀ᵐ x ∂mu.restrict B_big,
          W1p.value (W1p.posPart (by norm_num) (w_seq j : W1p mu B_big 2)) x =
            max (W1p.value (w_seq j : W1p mu B_big 2) x) 0 := by
        rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
      filter_upwards [hp_out,
        W1p.value_sub_ae gw (W1p.restrictL hOmega_B
          (W1p.posPart (by norm_num) (w_seq j : W1p mu B_big 2))),
        hgw_ae,
        W1p.value_restrictL_ae hOmega_B (W1p.posPart (by norm_num) (w_seq j : W1p mu B_big 2)),
        ae_restrict_of_ae_restrict_of_subset hOmega_B hp_in,
        ae_restrict_of_ae_restrict_of_subset hOmega_B
          (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B_big) (p := 2) φj)]
        with x h1 h2 hgw hres hpi hφx hxFj
      rw [h1, h2, Pi.sub_apply, ← hgw, hres, hpi, hφj_eq, hφx]
      by_cases hxts : x ∈ tsupport g
      · have hxV : x ∈ Vj := by
          by_contra hnot; exact hxFj ⟨hxts, hnot⟩
        exact max_eq_right
          (sub_nonpos.mpr ((hg_le1 x).trans ((hφj1 x hxV).trans (le_max_left _ _))))
      · rw [image_eq_zero_of_notMem_tsupport hxts]
        exact max_eq_right (sub_nonpos.mpr (le_max_right _ _))
    have hseq_lim : Tendsto seq atTop
        (𝓝 (W1p.posPart (by norm_num) (gw - W1p.restrictL hOmega_B (wEK : W1p mu B_big 2)))) := by
      have hw_val_lim : Tendsto (fun j ↦ (w_seq j : W1p mu B_big 2)) atTop
          (𝓝 (wEK : W1p mu B_big 2)) :=
        continuous_subtypeVal.continuousAt.tendsto.comp hw_lim
      have hp_lim := ((W1p.continuous_posPart (by norm_num)).tendsto _).comp hw_val_lim
      rw [W1p.posPart_eq_self_of_ae_nonneg (by norm_num)
        (capPotential_nonneg_ae hB_fin hEK_cpt hEK_sub hell_ext ha_ext hsym_ext)] at hp_lim
      have hres_lim := ((W1p.restrictL hOmega_B).continuous.tendsto _).comp hp_lim
      exact ((W1p.continuous_posPart (by norm_num)).tendsto _).comp
        (tendsto_const_nhds.sub hres_lim)
    exact (w1p0Submodule mu Omega 2).isClosed.mem_of_tendsto hseq_lim
      (Eventually.of_forall hseq_mem)
  have hcoeff_O := memLp_energyIntegrand_of_elliptic (B := Omega) hell ha
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hOm_fin hell.pos
  have hbd := posPart_sub_mem_w1p0Submodule hu_trace hgw_le_wE
  refine value_le_of_energyFormH1_le hcoeff_O hbd hc₀
    (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v) (fun v hv ↦ ?_)
  rw [hu_harm0 v]
  have heq_a : energyFormH1 a 0 0 (W1p.restrictL hOmega_B (wEK : W1p mu B_big 2))
      (v : W1p mu Omega 2) =
      energyFormH1 a_ext 0 0 (W1p.restrictL hOmega_B (wEK : W1p mu B_big 2))
        (v : W1p mu Omega 2) := by
    rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxO
    dsimp only [a_ext]; rw [extendEllipticMatrix_of_mem hxO]
  rw [heq_a, energyFormH1_restrictL a_ext 0 0 hOmega_B (wEK : W1p mu B_big 2) v]
  exact capPotential_isSupersolution hB_fin hEK_cpt hEK_sub hell_ext ha_ext hsym_ext
    (W1p0.extendByZeroL hOmega_B v) (w1p0_extendByZeroL_nonneg_ae hOmega_B v hv)

/-- If `Omega` fails Wiener's capacity divergence condition at `x₀ ∈ frontier Omega`, then for
every uniformly elliptic measurable symmetric matrix field `a` on `Omega`, there exist a smooth
compactly supported function `0 ≤ g ≤ 1` with `g x₀ = 1` and a weak `a`-harmonic solution `u` on
`Omega` with boundary datum `g` whose precise representative takes values `< 1 / 2` arbitrarily
close to `x₀` inside `Omega`. -/
theorem not_hasWienerConditionAt_exists_irregular_solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι}
    (hnW : ¬ HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀) :
    ∃ (g : EuclideanSpace ℝ ι → ℝ) (gw : W1p mu Omega 2) (u : W1p mu Omega 2),
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      HasCompactSupport g ∧
      (∀ x, g x ∈ Icc 0 1) ∧
      g x₀ = 1 ∧
      (g =ᵐ[mu.restrict Omega] W1p.value gw) ∧
      u - gw ∈ w1p0Submodule mu Omega 2 ∧
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ δ,
        TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) x < 1 / 2 := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R₀, hR₀_sub⟩ := hb.subset_ball x₀
  set R_big : ℝ := max R₀ 4
  have hRbig_ge4 : 4 ≤ R_big := le_max_right _ _
  let B_big : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R_big, isOpen_ball⟩
  have hOmega_B : Omega ≤ B_big := hR₀_sub.trans (ball_subset_ball (le_max_left _ _))
  have hball2_B : ball x₀ 2 ⊆ (B_big : Set _) := ball_subset_ball (by linarith)
  have hcl1_B : closedBall x₀ 1 ⊆ (B_big : Set _) := closedBall_subset_ball (by linarith)
  have hB_fin : mu (B_big : Set _) ≠ ∞ := measure_ball_lt_top.ne
  have _ : IsFiniteMeasure (mu.restrict (B_big : Set _)) := isFiniteMeasure_restrict.mpr hB_fin
  let a_ext := extendEllipticMatrix (Omega : Set _) lam a
  have hell_ext : UniformlyEllipticOn (B_big : Set _) a_ext lam Lam :=
    hell.extendEllipticMatrix_univ.mono_set (subset_univ _)
  have ha_ext : AEStronglyMeasurable a_ext (mu.restrict B_big) :=
    (ha.extendEllipticMatrix Omega.isOpen.measurableSet).mono_measure Measure.restrict_le_self
  have hsym_ext : ∀ x ∈ (B_big : Set _), (a_ext x).IsSymm := fun x _ ↦
    isSymm_extendEllipticMatrix hsym x
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  let E : ℕ → Set (EuclideanSpace ℝ ι) := fun k ↦ (Omega : Set _)ᶜ ∩ closedBall x₀ (r k)
  have hE_cpt : ∀ k, IsCompact (E k) := fun k ↦
    (isCompact_closedBall _ _).of_isClosed_subset
      (Omega.isOpen.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  have hE_sub : ∀ k, E k ⊆ (B_big : Set _) := fun k ↦
    inter_subset_right.trans ((closedBall_subset_closedBall
      (pow_le_one₀ (by positivity) (by norm_num))).trans hcl1_B)
  obtain ⟨K, havg_quarter⟩ := exists_small_avg_capPotential_of_not_hasWienerConditionAt
    (Omega := Omega) hcard hB_fin hball2_B hell_ext ha_ext hsym_ext hnW
  let wEK : W1p0 mu B_big 2 :=
    capPotential hB_fin (hE_cpt K) (hE_sub K) hell_ext ha_ext hsym_ext
  obtain ⟨_, _, hcutoff⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ ι)
  obtain ⟨g, hg_cd, hg_rng, hg_eq1, hg_tsupp, _, _⟩ :=
    hcutoff x₀ (r := r K / 2) (R := 3 * r K / 4) (by positivity) (by linarith [hr_pos K])
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r K / 4))
      ((subset_tsupport g).trans hg_tsupp)
  have hrK_le : r K ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hg_tsupp_B : tsupport g ⊆ (B_big : Set _) :=
    hg_tsupp.trans ((closedBall_subset_closedBall (by linarith : 3 * r K / 4 ≤ 1)).trans hcl1_B)
  let g_B : 𝓓(B_big, ℝ) := ⟨g, hg_cd, hg_cpt, hg_tsupp_B⟩
  let gw : W1p mu Omega 2 := W1p.restrictL hOmega_B (W1p.ofTestFunctionₗ mu B_big 2 g_B)
  have hgw_ae : g =ᵐ[mu.restrict Omega] W1p.value gw := by
    filter_upwards [W1p.value_restrictL_ae hOmega_B (W1p.ofTestFunctionₗ mu B_big 2 g_B),
      ae_restrict_of_ae_restrict_of_subset hOmega_B
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B_big) (p := 2) g_B)] with x h1 h2
    exact (h1.trans h2).symm
  have hOm_fin : mu (Omega : Set _) ≠ ∞ := hb.measure_lt_top.ne
  have hcoeff_O := memLp_energyIntegrand_of_elliptic (B := Omega) hell ha
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hOm_fin hell.pos
  have hcoerc_O : IsCoercive (energyFormH1L0 hcoeff_O) :=
    isCoercive_energyFormH1L0 hcoeff_O hc₀
      (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
        (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v)
  obtain ⟨u, ⟨hu_trace, hu_harm⟩, _⟩ :=
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff_O hcoerc_O gw 0
  have hu_harm0 : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0 :=
    fun v ↦ by simpa using hu_harm v
  have hu_le_wE : ∀ᵐ x ∂mu.restrict Omega,
      W1p.value u x ≤ W1p.value (W1p.restrictL hOmega_B (wEK : W1p mu B_big 2)) x :=
    ae_le_capPotential_of_harmonic_of_cutoff hOmega_B hOm_fin hB_fin (hE_cpt K) (hE_sub K)
      hell ha hsym hg_cpt (fun x ↦ (hg_rng ⟨x, rfl⟩).2)
      (fun x hx hxO ↦ ⟨hxO, closedBall_subset_closedBall (by linarith [hr_pos K]) (hg_tsupp hx)⟩)
      hgw_ae hu_trace hu_harm0
  refine ⟨g, gw, u, hg_cd, hg_cpt, fun x ↦ hg_rng ⟨x, rfl⟩,
    hg_eq1 (mem_closedBall_self (by positivity)), hgw_ae, hu_trace, hu_harm0, ?_⟩
  intro δ hδ
  obtain ⟨m, hm_rad⟩ : ∃ m : ℕ, r (K + m + 2) < δ := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨N, (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans_lt hN⟩
  by_contra hall
  push Not at hall
  set B_m : Set (EuclideanSpace ℝ ι) := ball x₀ (r (K + m + 2))
  have hBm_sub_δ : B_m ⊆ ball x₀ δ := ball_subset_ball hm_rad.le
  have hBm_sub_K : B_m ⊆ closedBall x₀ (r K) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)))
  have hBm_sub_B : B_m ⊆ (B_big : Set _) :=
    ball_subset_ball ((pow_le_one₀ (by positivity) (by norm_num)).trans (by linarith))
  have _ : IsFiniteMeasure (mu.restrict (Omega : Set _)) := isFiniteMeasure_restrict.mpr hOm_fin
  have hu_ae_pr : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative Omega.isOpen
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.value u)).integrable one_le_two))
  have hw_ge_half : ∀ᵐ x ∂mu.restrict B_m,
      (1 / 2 : ℝ) ≤ W1p.value (wEK : W1p mu B_big 2) x := by
    have hO_ae := (ae_restrict_iff' Omega.isOpen.measurableSet).mp
      (hu_ae_pr.and (hu_le_wE.and (W1p.value_restrictL_ae hOmega_B (wEK : W1p mu B_big 2))))
    have hEK_ae := (ae_restrict_iff' (hE_cpt K).isClosed.measurableSet).mp
      (capPotential_ge_one_ae_on_compact hB_fin (hE_cpt K) (hE_sub K) hell_ext ha_ext hsym_ext)
    filter_upwards [ae_restrict_of_ae (s := B_m) hO_ae, ae_restrict_of_ae (s := B_m) hEK_ae,
      ae_restrict_mem isOpen_ball.measurableSet] with x hOx hEKx hxBm
    by_cases hxO : x ∈ (Omega : Set _)
    · obtain ⟨hpr, hle, hres⟩ := hOx hxO
      have hge := hall x ⟨hxO, hBm_sub_δ hxBm⟩
      rw [← hpr] at hge
      rw [hres] at hle
      exact hge.trans hle
    · have hxEK : x ∈ E K := ⟨hxO, hBm_sub_K hxBm⟩
      linarith [hEKx hxEK]
  have hBm_pos : 0 < mu B_m := measure_ball_pos mu x₀ (hr_pos _)
  have hBm_lt : mu B_m < ⊤ := measure_ball_lt_top
  have hw_int : IntegrableOn (W1p.value (wEK : W1p mu B_big 2)) B_m mu :=
    IntegrableOn.mono_set ((Lp.memLp (W1p.value (wEK : W1p mu B_big 2))).integrable one_le_two)
      hBm_sub_B
  have havg_ge : (1 / 2 : ℝ) ≤ ⨍ x in B_m, W1p.value (wEK : W1p mu B_big 2) x ∂mu := by
    have hBmr_pos : 0 < mu.real B_m := ENNReal.toReal_pos hBm_pos.ne' hBm_lt.ne
    have h1 := integral_mono_ae (integrableOn_const hBm_lt.ne) hw_int hw_ge_half
    rw [setAverage_eq, smul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hBmr_pos.le)
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hBmr_pos.ne', one_mul] at h2
    exact h2
  have hq : ⨍ x in B_m, W1p.value (wEK : W1p mu B_big 2) x ∂mu ≤ 1 / 4 := havg_quarter m
  linarith

/-- **Wiener necessity for divergence-form operators**: if `x₀` is a divergence-form regular
boundary point of a bounded open set `Omega ⊆ ℝ^ι` (`|ι| ≥ 3`) for a uniformly elliptic
measurable symmetric matrix field `a`, then `Omega` satisfies Wiener's capacity divergence
condition at `x₀`. -/
theorem isDivRegularBoundaryPoint_imp_hasWienerConditionAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι}
    (hreg : IsDivRegularBoundaryPoint mu Omega a x₀) :
    HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀ := by
  by_contra hnW
  obtain ⟨g, gw, u, hg_cd, _, _, hgx₀, hgw_ae, hu_trace, hu_harm, hbad⟩ :=
    not_hasWienerConditionAt_exists_irregular_solution mu hcard hb hell ha hsym hnW
  have htend := hreg g gw hg_cd.continuous hgw_ae u hu_trace hu_harm
  rw [hgx₀, Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hclose⟩ := htend (1 / 2) (by norm_num)
  obtain ⟨x, ⟨hxO, hxB⟩, hlt⟩ := hbad δ hδ
  have h1 := hclose hxO (mem_ball.mp hxB)
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.mp h1).1]

end TauCeti.PDE

end
