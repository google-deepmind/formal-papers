module

public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.SphericalEquivalence
public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.Topology.Algebra.Group.DoubleCoset

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular

/-!
# Smooth Vectors, Hecke Actions, Admissibility, and the CCR Property on TDLC Groups

This module develops the bridge between strongly continuous unitary representations and
smooth/admissible representations on locally compact nonarchimedean (tdlc) groups:

1. **Integrated $L^1(G, \mu)$ operators and compact-open Haar projections**:
   `ContRepresentation.integratedL1Op` extends a strongly continuous unitary representation `π` on
   a Hilbert space `H` to `(G →₁[μ] ℂ) →L[ℂ] (H →L[ℂ] H)`, and `ContRepresentation.compactOpenProj`
   realizes the normalized Haar average on a compact open subgroup `K` as an idempotent projection
   onto `H^K`.
2. **Density of smooth vectors**: `ContRepresentation.dense_smoothSubmodule_of_isStronglyContinuous`
   shows that `H^\infty` is norm-dense in `H` for every strongly continuous unitary representation.
3. **Hecke algebra irreducibility criteria and admissibility**:
   `Representation.isIrreducible_smooth_iff_forall_hecke_invariants`,
   `ContRepresentation.isTopIrreducible_iff_forall_heckeL1_invariants`,
   `ContRepresentation.isTopIrreducible_iff_forall_heckeKOp_invariants`, and
   `ContRepresentation.isIrreducible_smoothRep_of_isAdmissible_isTopIrreducible`.
4. **Admissibility and the CCR property**:
   `ContRepresentation.forall_isCompactOperator_integratedL1Op_iff_isAdmissible` and
   `ContRepresentation.forall_irred_isCompactOperator_iff_forall_irred_isAdmissible`.
5. **Nontrivial witness**: `ContRepresentation.zmodTwoSignRep_smooth_admissible_ccr_witness` on
   discrete `Multiplicative (ZMod 2)`.

## Main declarations

* `ContRepresentation.integratedL1Op`, `ContRepresentation.norm_integratedL1Op_le`,
  `ContRepresentation.compactOpenIndicatorL1`, `ContRepresentation.compactOpenProj`,
  `ContRepresentation.compactOpenProj_mem_invariants`,
  `ContRepresentation.compactOpenProj_of_mem_invariants`,
  `ContRepresentation.compactOpenProj_comp_self`,
  `ContRepresentation.norm_compactOpenProj_sub_le`.
* `ContRepresentation.dense_smoothSubmodule_of_isStronglyContinuous`,
  `ContRepresentation.nontrivial_smoothSubmodule_of_isStronglyContinuous`.
* `Representation.isIrreducible_smooth_iff_forall_hecke_invariants`,
  `ContRepresentation.heckeKOp`, `ContRepresentation.heckeKOpSet`,
  `ContRepresentation.doubleCosetIndicatorL1`,
  `ContRepresentation.integratedL1Op_doubleCosetIndicatorL1_mem_heckeKOpSet`,
  `ContRepresentation.isTopIrreducible_iff_forall_heckeL1_invariants`,
  `ContRepresentation.isTopIrreducible_iff_forall_heckeKOp_invariants`,
  `ContRepresentation.isAdmissible_smoothRep_iff`,
  `ContRepresentation.isIrreducible_smoothRep_of_isAdmissible_isTopIrreducible`.
* `ContRepresentation.forall_isCompactOperator_integratedL1Op_iff_isAdmissible`,
  `ContRepresentation.forall_isCompactOperator_integratedL1Op_iff_isAdmissible_smoothRep`,
  `ContRepresentation.forall_irred_isCompactOperator_iff_forall_irred_isAdmissible`,
  `ContRepresentation.zmodTwoSignRep_smooth_admissible_ccr_witness`.

## References

* Yuval Gorfine, *A Spectral Gap Absorption Principle*, arXiv:2504.07845 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal HeckeCosetModule InnerProductSpace MonoidAlgebra Pointwise symmDiff

namespace ContRepresentation

section ClosedAux

private theorem integral_mem_of_isClosed {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : Submodule ℂ H} (hW : IsClosed (W : Set H)) {φ : X → H}
    (hφ : Integrable φ μ) (hmem : ∀ x, φ x ∈ W) : ∫ x, φ x ∂μ ∈ W := by
  have hcomp : CompleteSpace W := hW.completeSpace_coe
  rw [← W.starProjection_eq_self_iff, ← W.starProjection.integral_comp_comm hφ]
  exact integral_congr_ae (.of_forall fun x ↦ W.starProjection_eq_self_iff.mpr (hmem x))

private theorem isClosed_toRepresentation_invariants {G H : Type*} [Group G]
    [NormedAddCommGroup H] [Module ℂ H] (π : ContRepresentation ℂ G H) :
    IsClosed (Representation.invariants π.toRepresentation : Set H) := by
  have heq :
      (Representation.invariants π.toRepresentation : Set H) = (π.invariants : Set H) := by
    ext v; simp [Representation.mem_invariants]
  exact heq ▸ π.isClosed_invariants

end ClosedAux

section IntegratedL1Op

private theorem norm_integral_smul_orbit_le {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    {μ : Measure G} {f : G → ℂ} (hf : Integrable f μ) (v : H) :
    ‖∫ g, f g • π g v ∂μ‖ ≤ (∫ g, ‖f g‖ ∂μ) * ‖v‖ :=
  (norm_integral_le_of_norm_le (hf.norm.mul_const ‖v‖)
    (.of_forall fun g ↦ by rw [norm_smul, hπ.norm_map])).trans_eq (integral_mul_const ‖v‖ _)

private theorem integrable_smul_orbit {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [R1Space G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {μ : Measure G} [μ.InnerRegularCompactLTTop] {f : G → ℂ} (hf : Integrable f μ) (v : H) :
    Integrable (fun g ↦ f g • π g v) μ :=
  (hf.norm.mul_const ‖v‖).mono'
    (hf.aefinStronglyMeasurable.aestronglyMeasurable_smul (hcont v))
    (.of_forall fun g ↦ by rw [norm_smul, hπ.norm_map])

section IntegratedL1Def

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Integrated $L^1(G, \mu)$ representation operator** `π(f) v = ∫ g, f g • π g v ∂μ` of a
strongly continuous unitary representation `π` on an inner product space `H`. -/
noncomputable def integratedL1Op (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop] :
    (G →₁[μ] ℂ) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun (f : G →₁[μ] ℂ) (v : H) ↦ ∫ g, f g • π g v ∂μ)
      (fun f₁ f₂ v ↦ by
        rw [← integral_add (integrable_smul_orbit hπ hcont (L1.integrable_coeFn f₁) v)
          (integrable_smul_orbit hπ hcont (L1.integrable_coeFn f₂) v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with g hg; rw [hg, Pi.add_apply, add_smul])
      (fun c f v ↦ by
        rw [← integral_smul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with g hg; rw [hg, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun f v w ↦ by
        rw [← integral_add (integrable_smul_orbit hπ hcont (L1.integrable_coeFn f) v)
          (integrable_smul_orbit hπ hcont (L1.integrable_coeFn f) w)]
        simp_rw [map_add, smul_add])
      (fun c f v ↦ by rw [← integral_smul]; simp_rw [map_smul, smul_comm c]))
    1 fun f v ↦ by
      change ‖∫ g, f g • π g v ∂μ‖ ≤ 1 * ‖f‖ * ‖v‖
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_smul_orbit_le hπ (L1.integrable_coeFn f) v

/-- Definitional characterization of `ContRepresentation.integratedL1Op`. -/
theorem integratedL1Op_def (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (f : G →₁[μ] ℂ) (v : H) : π.integratedL1Op hπ hcont μ f v = ∫ g, f g • π g v ∂μ := rfl

/-- Pointwise evaluation of `ContRepresentation.integratedL1Op`. -/
@[simp, grind =]
theorem integratedL1Op_apply (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (f : G →₁[μ] ℂ) (v : H) : π.integratedL1Op hπ hcont μ f v = ∫ g, f g • π g v ∂μ := rfl

/-- Evaluation of `ContRepresentation.integratedL1Op` on `hf.toL1 f`. -/
theorem integratedL1Op_toL1 (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    {f : G → ℂ} (hf : Integrable f μ) (v : H) :
    π.integratedL1Op hπ hcont μ (hf.toL1 f) v = ∫ g, f g • π g v ∂μ := by
  rw [integratedL1Op_apply]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with g hg; rw [hg]

/-- Evaluation of `ContRepresentation.integratedL1Op` on `indicatorConstLp`. -/
theorem integratedL1Op_indicatorConstLp (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    {s : Set G} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : ℂ) (v : H) :
    π.integratedL1Op hπ hcont μ (indicatorConstLp 1 hs hμs c) v = ∫ g in s, c • π g v ∂μ := by
  rw [integratedL1Op_apply, ← integral_indicator hs]; refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs) (c := c)] with g hg
  by_cases hgs : g ∈ s <;> simp [hg, hgs]

/-- Operator-norm contractivity `‖π(f)‖ ≤ ‖f‖₁` of `ContRepresentation.integratedL1Op`. -/
theorem norm_integratedL1Op_le (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (f : G →₁[μ] ℂ) : ‖π.integratedL1Op hπ hcont μ f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ by
    simpa only [integratedL1Op_apply, L1.norm_eq_integral_norm] using
      norm_integral_smul_orbit_le hπ (L1.integrable_coeFn f) v

/-- Matrix coefficient formula for `ContRepresentation.integratedL1Op`. -/
theorem inner_integratedL1Op_apply [CompleteSpace H] (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (f : G →₁[μ] ℂ) (w v : H) :
    ⟪w, π.integratedL1Op hπ hcont μ f v⟫_ℂ = ∫ g, f g * ⟪w, π g v⟫_ℂ ∂μ := by
  rw [integratedL1Op_apply]
  have hcomm := (innerSL ℂ w).integral_comp_comm
    (integrable_smul_orbit hπ hcont (L1.integrable_coeFn f) v)
  simp only [innerSL_apply_apply, inner_smul_right] at hcomm
  exact hcomm.symm

private theorem integrableOn_orbit_of_measure_ne_top {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) {μ : Measure G}
    [μ.InnerRegularCompactLTTop] {s : Set G} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (v : H) :
    IntegrableOn (fun g ↦ π g v) s μ := by
  have hc : Integrable (s.indicator fun _ : G ↦ (1 : ℂ)) μ :=
    (integrableOn_const (C := (1 : ℂ)) hμs).integrable_indicator hs
  have hint := integrable_smul_orbit hπ hcont hc v
  refine (integrable_indicator_iff hs).mp (hint.congr (.of_forall fun g ↦ ?_))
  by_cases hg : g ∈ s <;> simp [hg]

end IntegratedL1Def

end IntegratedL1Op

section CompactOpenIndicator

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized $L^1(G, \mu)$ indicator `(μ K).toReal⁻¹ • 1_K` of a compact open subgroup `K`. -/
noncomputable def compactOpenIndicatorL1 (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : G →₁[μ] ℂ :=
  ((μ (K : Set G)).toReal⁻¹ : ℂ) •
    indicatorConstLp 1 K.isOpen.measurableSet hK.measure_lt_top.ne (1 : ℂ)

/-- Definitional unfolding of `ContRepresentation.compactOpenIndicatorL1`. -/
theorem compactOpenIndicatorL1_def (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    compactOpenIndicatorL1 μ K hK =
      ((μ (K : Set G)).toReal⁻¹ : ℂ) •
        indicatorConstLp 1 K.isOpen.measurableSet hK.measure_lt_top.ne (1 : ℂ) := rfl

end CompactOpenIndicator

section CompactOpenProj

section Def

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Compact-open Haar projection** `P_K = π(e_K)` averaging along a compact open subgroup `K`. -/
noncomputable def compactOpenProj (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : H →L[ℂ] H :=
  π.integratedL1Op hπ hcont μ (compactOpenIndicatorL1 μ K hK)

/-- Definitional unfolding of `ContRepresentation.compactOpenProj`. -/
theorem compactOpenProj_def (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    π.compactOpenProj hπ hcont μ K hK =
      π.integratedL1Op hπ hcont μ (compactOpenIndicatorL1 μ K hK) := rfl

/-- Explicit set-integral formula `P_K v = (μ K).toReal⁻¹ • ∫ k in K, π k v ∂μ`. -/
theorem compactOpenProj_apply (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : H) :
    π.compactOpenProj hπ hcont μ K hK v =
      (μ (K : Set G)).toReal⁻¹ • ∫ k in (K : Set G), π k v ∂μ := by
  rw [compactOpenProj_def, compactOpenIndicatorL1_def, map_smul, FunLike.coe_smul,
    Pi.smul_apply, integratedL1Op_indicatorConstLp, ← Complex.ofReal_inv, Complex.coe_smul]
  simp only [one_smul]

/-- `compactOpenProj` fixes every `K`-invariant vector. -/
@[simp]
theorem compactOpenProj_of_mem_invariants [CompleteSpace H] (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {v : H}
    (hv : v ∈ Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) :
    π.compactOpenProj hπ hcont μ K hK v = v := by
  have hpos : 0 < (μ (K : Set G)).toReal :=
    ENNReal.toReal_pos (K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩) (hK.measure_lt_top (μ := μ)).ne
  rw [compactOpenProj_apply, setIntegral_congr_fun K.isOpen.measurableSet fun k hk ↦ hv ⟨k, hk⟩,
    setIntegral_const, Measure.real_def, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Perturbation bound: if `‖π k v - v‖ ≤ ε` for all `k ∈ K`, then `‖P_K v - v‖ ≤ ε`. -/
theorem norm_compactOpenProj_sub_le [CompleteSpace H] (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {v : H} {ε : ℝ}
    (hε : ∀ k ∈ K, ‖π k v - v‖ ≤ ε) :
    ‖π.compactOpenProj hπ hcont μ K hK v - v‖ ≤ ε := by
  have hpos : 0 < (μ (K : Set G)).toReal :=
    ENNReal.toReal_pos (K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩) (hK.measure_lt_top (μ := μ)).ne
  have hint_pi := integrableOn_orbit_of_measure_ne_top hπ hcont K.isOpen.measurableSet
    (hK.measure_lt_top (μ := μ)).ne v
  have hsub_eq : π.compactOpenProj hπ hcont μ K hK v - v =
      (μ (K : Set G)).toReal⁻¹ • ∫ k in (K : Set G), (π k v - v) ∂μ := by
    rw [compactOpenProj_apply,
      integral_sub hint_pi (integrableOn_const (hK.measure_lt_top (μ := μ)).ne),
      setIntegral_const, Measure.real_def, smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hb := norm_setIntegral_le_of_norm_le_const (hK.measure_lt_top (μ := μ))
    fun k hk ↦ hε k hk
  rw [Measure.real_def] at hb
  calc
    (μ (K : Set G)).toReal⁻¹ * ‖∫ k in (K : Set G), (π k v - v) ∂μ‖ ≤
        (μ (K : Set G)).toReal⁻¹ * (ε * (μ (K : Set G)).toReal) := by gcongr
    _ = ε := by rw [mul_comm ε, inv_mul_cancel_left₀ hpos.ne']

/-- Operator norm bound `‖P_K‖ ≤ 1` for `ContRepresentation.compactOpenProj`. -/
theorem norm_compactOpenProj_le_one (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    ‖π.compactOpenProj hπ hcont μ K hK‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    have hpos : 0 < (μ (K : Set G)).toReal :=
      ENNReal.toReal_pos (K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩) (hK.measure_lt_top (μ := μ)).ne
    rw [one_mul, compactOpenProj_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hb := norm_setIntegral_le_of_norm_le_const (hK.measure_lt_top (μ := μ))
      fun k (_ : k ∈ (K : Set G)) ↦ (hπ.norm_map k v).le
    rw [Measure.real_def] at hb
    calc
      (μ (K : Set G)).toReal⁻¹ * ‖∫ k in (K : Set G), π k v ∂μ‖ ≤
          (μ (K : Set G)).toReal⁻¹ * (‖v‖ * (μ (K : Set G)).toReal) := by gcongr
      _ = ‖v‖ := by rw [mul_comm ‖v‖, inv_mul_cancel_left₀ hpos.ne']

end Def

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [R1Space G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Left `K`-invariance `π k (P_K v) = P_K v` for every `k ∈ K`. -/
theorem apply_compactOpenProj_of_mem (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) (v : H) :
    π k (π.compactOpenProj hπ hcont μ K hK v) = π.compactOpenProj hπ hcont μ K hK v := by
  have hint := integrableOn_orbit_of_measure_ne_top hπ hcont K.isOpen.measurableSet
    (hK.measure_lt_top (μ := μ)).ne v
  rw [compactOpenProj_apply, (π k).map_smul_of_tower, ← (π k).integral_comp_comm hint]
  congr 1
  rw [← integral_indicator K.isOpen.measurableSet,
    ← integral_indicator K.isOpen.measurableSet,
    ← integral_mul_left_eq_self (fun g ↦ (K : Set G).indicator (fun x ↦ π x v) g) k]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  have hm : k * g ∈ (K : Set G) ↔ g ∈ (K : Set G) := Subgroup.mul_mem_cancel_left K.toSubgroup hk
  by_cases hg : g ∈ (K : Set G)
  · rw [indicator_of_mem hg, indicator_of_mem (hm.mpr hg), ← mul_apply_eq_comp, ← map_mul]
  · rw [indicator_of_notMem hg, indicator_of_notMem (mt hm.mp hg)]

/-- For every `v : H`, `compactOpenProj` lands in the `K`-invariant subspace `H^K`. -/
theorem compactOpenProj_mem_invariants (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : H) :
    π.compactOpenProj hπ hcont μ K hK v ∈
      Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation :=
  fun k ↦ π.apply_compactOpenProj_of_mem hπ hcont μ K hK k.property v

/-- Idempotence `P_K ∘L P_K = P_K` of `ContRepresentation.compactOpenProj`. -/
@[simp]
theorem compactOpenProj_comp_self (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    π.compactOpenProj hπ hcont μ K hK ∘L π.compactOpenProj hπ hcont μ K hK =
      π.compactOpenProj hπ hcont μ K hK :=
  ContinuousLinearMap.ext fun v ↦ π.compactOpenProj_of_mem_invariants hπ hcont μ K hK
    (π.compactOpenProj_mem_invariants hπ hcont μ K hK v)

/-- Every image `P_K v` of `compactOpenProj` is a smooth vector of `π`. -/
theorem compactOpenProj_mem_smoothSubmodule (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : H) :
    π.compactOpenProj hπ hcont μ K hK v ∈ π.toRepresentation.smoothVectors :=
  Representation.mem_smoothVectors_iff_exists_openSubgroup.mpr
    ⟨K, fun _ hg ↦ π.apply_compactOpenProj_of_mem hπ hcont μ K hK hg v⟩

end CompactOpenProj

section SmoothDensity

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Density of Smooth Vectors**: for a strongly continuous unitary representation `π` of a
locally compact nonarchimedean group `G` on a Hilbert space `H`, the smooth submodule `H^\infty`
is dense in `H`. -/
theorem dense_smoothSubmodule_of_isStronglyContinuous (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    Dense (π.toRepresentation.smoothVectors : Set H) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  rw [Metric.dense_iff]
  intro v ε hε
  have h1 : π 1 v = v := by simp
  have hnhds : (fun g : G ↦ π g v) ⁻¹' Metric.ball (π 1 v) (ε / 2) ∈ 𝓝 (1 : G) :=
    (hcont v).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨K, hK, hKsub⟩ := Representation.exists_compact_openSubgroup_subset hnhds
  refine ⟨π.compactOpenProj hπ hcont μ K hK v, ?_,
    π.compactOpenProj_mem_smoothSubmodule hπ hcont μ K hK v⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (π.norm_compactOpenProj_sub_le hπ hcont μ K hK fun k hk ↦ ?_).trans_lt (half_lt_self hε)
  have hk_b : dist (π k v) (π 1 v) < ε / 2 := hKsub hk
  rw [dist_eq_norm, h1] at hk_b; exact hk_b.le

/-- For a strongly continuous unitary representation on a nontrivial Hilbert space `H`, the smooth
submodule `H^\infty` is nontrivial. -/
theorem nontrivial_smoothSubmodule_of_isStronglyContinuous [Nontrivial H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    Nontrivial π.toRepresentation.smoothVectors.toSubmodule := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp
    (π.dense_smoothSubmodule_of_isStronglyContinuous hπ hcont v) ‖v‖ (norm_pos_iff.mpr hv)
  refine ⟨⟨0, ⟨w, hw_mem⟩, fun h0 ↦ ?_⟩⟩
  have hw0 : w = 0 := congrArg Subtype.val h0.symm
  rw [hw0, dist_zero_right] at hw_dist; exact lt_irrefl _ hw_dist

private theorem exists_ne_zero_smooth_of_isClosed_invariant {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) {W : Submodule ℂ H}
    (hW_closed : IsClosed (W : Set H)) (hW_inv : ∀ g : G, ∀ w ∈ W, π g w ∈ W) (hW_ne : W ≠ ⊥) :
    ∃ w ∈ W, w ≠ 0 ∧ w ∈ π.toRepresentation.smoothVectors := by
  have hcomp : CompleteSpace W := hW_closed.completeSpace_coe
  obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let πW : ContRepresentation ℂ G W := π.subrepresentation W hW_inv
  have hπW_cont : πW.IsStronglyContinuous := fun u ↦
    Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      (hcont u.val).congr fun g ↦ (coe_subrepresentation_apply g u).symm
  let u₀ : W := ⟨w₀, hw₀W⟩
  obtain ⟨u, hu_smooth, hu_dist⟩ := Metric.mem_closure_iff.mp
    (πW.dense_smoothSubmodule_of_isStronglyContinuous (hπ.subrepresentation hW_inv) hπW_cont u₀)
    ‖u₀‖ (norm_pos_iff.mpr fun h0 ↦ hw₀_ne (congrArg Subtype.val h0))
  obtain ⟨U, hU⟩ := Representation.mem_smoothVectors_iff_exists_openSubgroup.mp hu_smooth
  refine ⟨u.val, u.property, fun h0 ↦ ?_,
    Representation.mem_smoothVectors_iff_exists_openSubgroup.mpr ⟨U, fun g hg ↦ ?_⟩⟩
  · have hu0 : u = 0 := Subtype.ext h0
    rw [hu0, dist_zero_right] at hu_dist; exact lt_irrefl _ hu_dist
  · change π g u.val = u.val
    exact (coe_subrepresentation_apply g u).symm.trans (congrArg Subtype.val (hU hg))

end SmoothDensity

end ContRepresentation

namespace Representation

/-- **Algebraic Irreducibility Criterion via Compact-Open Hecke Invariants**: for a smooth
representation `ρ` over a field `k` of characteristic zero on a locally compact nonarchimedean
group `G`, `ρ` is algebraically irreducible if and only if `V` is nontrivial and for every compact
open subgroup `K`, the `K`-invariant space `V^K` has no proper nontrivial
`𝕋 (⊤ : Submonoid G) K.toSubgroup k`-submodule. -/
theorem isIrreducible_smooth_iff_forall_hecke_invariants {G k V : Type*}
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.IsIrreducible ↔
      Nontrivial V ∧
        ∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)),
          let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
            K.isHeckeTriple_top hK
          ∀ W : Submodule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
              (invariants (ρ.comp K.toSubgroup.subtype)), W = ⊥ ∨ W = ⊤ := by
  refine ⟨fun hirr ↦ ⟨hirr.nontrivial, fun K hK W ↦ ?_⟩, fun ⟨hnt, hforall⟩ ↦ ?_⟩
  · have hHT : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup := K.isHeckeTriple_top hK
    by_cases hVK : Nontrivial (invariants (ρ.comp K.toSubgroup.subtype))
    · have hsimple : IsSimpleModule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
          (invariants (ρ.comp K.toSubgroup.subtype)) :=
        @isSimpleModule_hecke_invariants G _ _ _ k _ _ V _ _ ρ hρ hirr K hK hHT hVK
      exact IsSimpleOrder.eq_bot_or_eq_top W
    · rw [not_nontrivial_iff_subsingleton] at hVK; exact Or.inl (Subsingleton.elim W ⊥)
  · have hbot_lt_top : (⊥ : Subrepresentation ρ) < ⊤ := by
      obtain ⟨v, hv⟩ := @exists_ne V hnt 0
      refine lt_of_le_of_ne bot_le fun hbt ↦ hv ?_
      have hv_top : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
      rw [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv_top
      exact hv_top
    have hnt_sub : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_lt_top.ne⟩⟩
    refine ⟨fun U ↦ ?_⟩
    rw [or_iff_not_imp_left]; intro hU_ne
    obtain ⟨u₀, hu₀U, hu₀_ne⟩ : ∃ u₀ ∈ U.toSubmodule, u₀ ≠ 0 := by
      by_contra hall; push Not at hall
      refine hU_ne (Subrepresentation.toSubmodule_injective ?_)
      rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
      exact fun x hx ↦ hall x hx
    obtain ⟨K₁, hK₁, hu₀K₁⟩ := isSmooth_iff_exists_isCompact_openSubgroup.mp hρ u₀
    refine Subrepresentation.toSubmodule_injective ?_
    rw [Subrepresentation.toSubmodule_top, Submodule.eq_top_iff']
    intro v
    obtain ⟨K₂, hK₂, hvK₂⟩ := isSmooth_iff_exists_isCompact_openSubgroup.mp hρ v
    let K : OpenSubgroup G := K₁ ⊓ K₂
    have hK : IsCompact (K : Set G) := hK₁.inter_right K₂.isClosed
    have hHT : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup := K.isHeckeTriple_top hK
    let uK : invariants (ρ.comp K.toSubgroup.subtype) := ⟨u₀, fun k ↦ hu₀K₁ k.property.1⟩
    let vK : invariants (ρ.comp K.toSubgroup.subtype) := ⟨v, fun k ↦ hvK₂ k.property.2⟩
    let W := Submodule.span (𝕋 (⊤ : Submonoid G) K.toSubgroup k) {uK}
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hm : uK ∈ (⊥ : Submodule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
          (invariants (ρ.comp K.toSubgroup.subtype))) :=
        hbot ▸ Submodule.mem_span_singleton_self uK
      rw [Submodule.mem_bot] at hm
      exact hu₀_ne (congrArg Subtype.val hm)
    have hvW : vK ∈ W := ((hforall K hK W).resolve_left hW_ne) ▸ (Submodule.mem_top : vK ∈ ⊤)
    obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hvW
    have hsub : ∀ t : 𝕋 (⊤ : Submonoid G) K.toSubgroup k, ((t • uK : _) : V) ∈ U.toSubmodule := by
      intro t; induction t using HeckeCosetModule.induction_linear with
      | h0 => simp only [zero_smul, ZeroMemClass.coe_zero, U.toSubmodule.zero_mem]
      | hadd t₁ t₂ ht₁ ht₂ =>
        simpa only [add_smul, Submodule.coe_add] using U.toSubmodule.add_mem ht₁ ht₂
      | hsingle D a =>
        rw [← HeckeCosetModule.smul_single_one, smul_assoc, Submodule.coe_smul_of_tower]
        refine U.toSubmodule.smul_mem a ?_
        rw [(HeckeCoset.mk_rep D).symm, coe_hecke_single_smul_invariants_decomp]
        exact U.toSubmodule.sum_mem fun q _ ↦ U.apply_mem_toSubmodule _ hu₀U
    simpa only [hh] using hsub h

end Representation

namespace ContRepresentation

section DoubleCosetTop

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For any compact open subgroup `K`, every double coset `K g K` is compact. -/
theorem isCompact_doubleCoset (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    IsCompact (DoubleCoset.doubleCoset g (K : Set G) (K : Set G)) := by
  rw [DoubleCoset.doubleCoset]
  exact (hK.mul isCompact_singleton).mul hK

end DoubleCosetTop

section HeckeL1Ops

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [R1Space G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compressed $L^1$ Hecke operator `P_K ∘L π(f) ∘L P_K` restricted to `H^K`. -/
noncomputable def heckeKOp (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (f : G →₁[μ] ℂ) :
    Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation →L[ℂ]
      Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation :=
  ((π.compactOpenProj hπ hcont μ K hK).comp
    ((π.integratedL1Op hπ hcont μ f).comp
      (Representation.invariants
        (π.restrict K.toSubgroup.subtype).toRepresentation).subtypeL)).codRestrict
    (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)
    fun _ ↦ π.compactOpenProj_mem_invariants hπ hcont μ K hK _

/-- Coercion to `H` of `ContRepresentation.heckeKOp` applied to `w ∈ H^K`. -/
@[simp, grind =]
theorem coe_heckeKOp_apply (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (f : G →₁[μ] ℂ)
    (w : Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) :
    (π.heckeKOp hπ hcont μ K hK f w : H) =
      π.compactOpenProj hπ hcont μ K hK (π.integratedL1Op hπ hcont μ f w.val) := rfl

/-- Family of compressed $L^1$ Hecke operators `heckeKOp` acting on `H^K`. -/
noncomputable def heckeKOpSet (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Set (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation →L[ℂ]
      Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) :=
  Set.range (π.heckeKOp hπ hcont μ K hK)

/-- Membership in `ContRepresentation.heckeKOpSet`. -/
@[simp]
theorem mem_heckeKOpSet_iff {π : ContRepresentation ℂ G H} {hπ : π.IsUnitary}
    {hcont : π.IsStronglyContinuous} {μ : Measure G} [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {K : OpenSubgroup G} {hK : IsCompact (K : Set G)}
    {T : Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation →L[ℂ]
      Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation} :
    T ∈ π.heckeKOpSet hπ hcont μ K hK ↔ ∃ f : G →₁[μ] ℂ, π.heckeKOp hπ hcont μ K hK f = T :=
  Iff.rfl

/-- Indicator in $L^1(G, \mu)$ of a compact open double coset `K g K`. -/
noncomputable def doubleCosetIndicatorL1 (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) : G →₁[μ] ℂ :=
  indicatorConstLp 1 (K.isOpen.doubleCoset g (K : Set G)).measurableSet
    ((isCompact_doubleCoset K hK g).measure_lt_top (μ := μ)).ne (1 : ℂ)

/-- For every double coset `K g K`, `π(1_{K g K})` preserves `H^K` and its restriction belongs to
`heckeKOpSet`. -/
theorem integratedL1Op_doubleCosetIndicatorL1_mem_heckeKOpSet
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    ∃ (hinv : ∀ w : Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation,
        π.integratedL1Op hπ hcont μ (doubleCosetIndicatorL1 μ K hK g) w.val ∈
          Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation),
      ((π.integratedL1Op hπ hcont μ (doubleCosetIndicatorL1 μ K hK g)).comp
        (Representation.invariants
          (π.restrict K.toSubgroup.subtype).toRepresentation).subtypeL).codRestrict
        (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) hinv ∈
        π.heckeKOpSet hπ hcont μ K hK := by
  have hinv : ∀ w : Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation,
      π.integratedL1Op hπ hcont μ (doubleCosetIndicatorL1 μ K hK g) w.val ∈
        Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation := by
    intro w k
    let S := DoubleCoset.doubleCoset g (K : Set G) (K : Set G)
    have hS_open : IsOpen S := K.isOpen.doubleCoset g (K : Set G)
    have hint := integrableOn_orbit_of_measure_ne_top hπ hcont hS_open.measurableSet
      ((isCompact_doubleCoset K hK g).measure_lt_top (μ := μ)).ne w.val
    change π k.val (π.integratedL1Op hπ hcont μ (doubleCosetIndicatorL1 μ K hK g) w.val) = _
    rw [doubleCosetIndicatorL1, integratedL1Op_indicatorConstLp]
    simp only [one_smul]
    change π k.val (∫ x in S, π x w.val ∂μ) = ∫ x in S, π x w.val ∂μ
    rw [← (π k.val).integral_comp_comm hint, ← integral_indicator hS_open.measurableSet,
      ← integral_indicator hS_open.measurableSet,
      ← integral_mul_left_eq_self (fun x ↦ S.indicator (fun y ↦ π y w.val) x) k.val]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hm : k.val * x ∈ S ↔ x ∈ S := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hx
        refine DoubleCoset.mem_doubleCoset.mpr ⟨k.val⁻¹ * k₁, K.mul_mem (K.inv_mem k.property) hk₁,
          k₂, hk₂, ?_⟩
        calc
          x = k.val⁻¹ * (k.val * x) := (inv_mul_cancel_left k.val x).symm
          _ = k.val⁻¹ * (k₁ * g * k₂) := by rw [heq]
          _ = k.val⁻¹ * k₁ * g * k₂ := by group
      · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
        refine DoubleCoset.mem_doubleCoset.mpr ⟨k.val * k₁, K.mul_mem k.property hk₁, k₂, hk₂, ?_⟩
        group
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), ← mul_apply_eq_comp, ← map_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  refine ⟨hinv, ⟨doubleCosetIndicatorL1 μ K hK g, ?_⟩⟩
  ext w
  exact π.compactOpenProj_of_mem_invariants hπ hcont μ K hK (hinv w)

end HeckeL1Ops

section HeckeL1Irreducibility

variable {G H : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_heckeKOp_norm_sub_lt [R1Space G]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (w : Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)
    (g : G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : G →₁[μ] ℂ,
      ‖(π.heckeKOp hπ hcont μ K hK f w : H) -
          π.compactOpenProj hπ hcont μ K hK (π g w.val)‖ < δ := by
  have h1 : π 1 (π g w.val) = π g w.val := by simp
  have hnhds : (fun x : G ↦ π x (π g w.val)) ⁻¹' Metric.ball (π 1 (π g w.val)) (δ / 2) ∈ 𝓝
      (1 : G) :=
    (hcont (π g w.val)).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hδ))
  obtain ⟨K', hK', hK'sub⟩ := Representation.exists_compact_openSubgroup_subset hnhds
  let Kg : Set G := (K' : Set G) * {g}
  have hKg_open : IsOpen Kg := K'.isOpen.mul_right
  have hKg_comp : IsCompact Kg := hK'.mul isCompact_singleton
  have hKg_pos : 0 < (μ Kg).toReal :=
    ENNReal.toReal_pos (hKg_open.measure_ne_zero μ ⟨1 * g, ⟨1, K'.one_mem, g, rfl, rfl⟩⟩)
      (hKg_comp.measure_lt_top (μ := μ)).ne
  let f₀ : G →₁[μ] ℂ := ((μ Kg).toReal⁻¹ : ℂ) •
    indicatorConstLp 1 hKg_open.measurableSet (hKg_comp.measure_lt_top (μ := μ)).ne 1
  refine ⟨f₀, ?_⟩
  rw [coe_heckeKOp_apply, ← map_sub]
  have hf₀_sub : ‖π.integratedL1Op hπ hcont μ f₀ w.val - π g w.val‖ < δ := by
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, integratedL1Op_indicatorConstLp,
      ← Complex.ofReal_inv, Complex.coe_smul]
    simp only [one_smul]
    have hint_Kg := integrableOn_orbit_of_measure_ne_top hπ hcont hKg_open.measurableSet
      (hKg_comp.measure_lt_top (μ := μ)).ne w.val
    have hsub_eq : (μ Kg).toReal⁻¹ • ∫ x in Kg, π x w.val ∂μ - π g w.val =
        (μ Kg).toReal⁻¹ • ∫ x in Kg, (π x w.val - π g w.val) ∂μ := by
      rw [integral_sub hint_Kg (integrableOn_const (hKg_comp.measure_lt_top (μ := μ)).ne),
        setIntegral_const, Measure.real_def, smul_sub, smul_smul, inv_mul_cancel₀ hKg_pos.ne',
        one_smul]
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKg_pos.le)]
    have hb : ‖∫ x in Kg, (π x w.val - π g w.val) ∂μ‖ ≤ (δ / 2) * μ.real Kg :=
      norm_setIntegral_le_of_norm_le_const (hKg_comp.measure_lt_top (μ := μ)) <| by
        intro x hx
        rcases Set.mem_mul.mp hx with ⟨k', hk', y, hy, rfl⟩
        rw [Set.mem_singleton_iff.mp hy]
        have hk_b : dist (π k' (π g w.val)) (π 1 (π g w.val)) < δ / 2 := hK'sub hk'
        rw [dist_eq_norm, h1, ← mul_apply_eq_comp, ← map_mul] at hk_b; exact hk_b.le
    rw [Measure.real_def] at hb
    calc
      (μ Kg).toReal⁻¹ * ‖∫ x in Kg, (π x w.val - π g w.val) ∂μ‖ ≤
          (μ Kg).toReal⁻¹ * ((δ / 2) * (μ Kg).toReal) := by gcongr
      _ = δ / 2 := by rw [mul_comm (δ / 2), inv_mul_cancel_left₀ hKg_pos.ne']
      _ < δ := half_lt_self hδ
  calc
    ‖π.compactOpenProj hπ hcont μ K hK (π.integratedL1Op hπ hcont μ f₀ w.val - π g w.val)‖ ≤
        ‖π.compactOpenProj hπ hcont μ K hK‖ * ‖π.integratedL1Op hπ hcont μ f₀ w.val - π g w.val‖ :=
      (π.compactOpenProj hπ hcont μ K hK).le_opNorm _
    _ ≤ 1 * ‖π.integratedL1Op hπ hcont μ f₀ w.val - π g w.val‖ := by
      gcongr; exact π.norm_compactOpenProj_le_one hπ hcont μ K hK
    _ < δ := by simpa only [one_mul] using hf₀_sub

/-- **Topological Irreducibility Criterion via $L^1$ Hecke Operators**: for a strongly continuous
unitary representation `π` of a locally compact nonarchimedean group `G` on a Hilbert space `H`,
`π` is topologically irreducible if and only if `H` is nontrivial and for every compact open
subgroup `K`, every closed subspace `W ≤ H^K` stable under `heckeKOp` is `⊥` or `⊤`. -/
theorem isTopIrreducible_iff_forall_heckeL1_invariants [R1Space G]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    π.IsTopIrreducible ↔
      Nontrivial H ∧
        ∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
          (W : Submodule ℂ
            (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)),
          IsClosed
            (W : Set
              (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)) →
          (∀ f : G →₁[μ] ℂ, ∀ w ∈ W, π.heckeKOp hπ hcont μ K hK f w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  refine ⟨fun hirr ↦ ⟨hirr.nontrivial, fun K hK W hW_closed hW_inv ↦ ?_⟩,
    fun ⟨hnt, hforall⟩ ↦ ?_⟩
  · rw [or_iff_not_imp_left]; intro hW_ne
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    let S₀ : Submodule ℂ H := Submodule.span ℂ (Set.range fun g : G ↦ π g w₀.val)
    let M : Submodule ℂ H := S₀.topologicalClosure
    have hM_closed : IsClosed (M : Set H) := S₀.isClosed_topologicalClosure
    have hM_inv : ∀ g : G, ∀ u ∈ M, π g u ∈ M := fun g u hu ↦ by
      have hsub : M ≤ M.comap (π g).toLinearMap :=
        S₀.topologicalClosure_minimal
          (Submodule.span_le.mpr fun _ hx ↦ by
            rcases hx with ⟨x, rfl⟩
            refine S₀.le_topologicalClosure (Submodule.subset_span ⟨g * x, ?_⟩)
            change π (g * x) w₀.val = π g (π x w₀.val)
            rw [map_mul, mul_apply_eq_comp])
          (hM_closed.preimage (π g).continuous)
      exact hsub hu
    have hM_ne : M ≠ ⊥ := by
      intro hbot
      have hm : w₀.val ∈ (⊥ : Submodule ℂ H) :=
        hbot ▸ S₀.le_topologicalClosure (Submodule.subset_span ⟨1, by simp⟩)
      rw [Submodule.mem_bot] at hm
      exact hw₀_ne (Subtype.ext hm)
    have hM_top : M = ⊤ := (hirr.eq_bot_or_eq_top hM_closed hM_inv).resolve_left hM_ne
    let pK : H →ₗ[ℂ]
        Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation :=
      (π.compactOpenProj hπ hcont μ K hK).toLinearMap.codRestrict
        (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)
        (π.compactOpenProj_mem_invariants hπ hcont μ K hK)
    have hspan_mem : ∀ y ∈ S₀, pK y ∈ W := by
      intro y hy; refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro _ hx; rcases hx with ⟨g, rfl⟩
        apply hW_closed.closure_subset; rw [Metric.mem_closure_iff]; intro δ hδ
        obtain ⟨f, hf⟩ := exists_heckeKOp_norm_sub_lt hπ hcont μ K hK w₀ g hδ
        refine ⟨π.heckeKOp hπ hcont μ K hK f w₀, hW_inv f w₀ hw₀W, ?_⟩
        rwa [Subtype.dist_eq, dist_comm, dist_eq_norm]
      · rw [map_zero]; exact W.zero_mem
      · intro y₁ y₂ _ _ hy₁ hy₂; rw [map_add]; exact W.add_mem hy₁ hy₂
      · intro c y _ hy; rw [map_smul]; exact W.smul_mem c hy
    rw [Submodule.eq_top_iff']; intro v; apply hW_closed.closure_subset
    rw [Metric.mem_closure_iff]; intro ε hε
    have hvM : v.val ∈ closure (S₀ : Set H) :=
      S₀.topologicalClosure_coe ▸ (hM_top ▸ Submodule.mem_top : v.val ∈ (M : Set H))
    rw [Metric.mem_closure_iff] at hvM
    obtain ⟨z, hz_span, hz_dist⟩ := hvM ε hε
    refine ⟨pK z, hspan_mem z hz_span, ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖v.val - π.compactOpenProj hπ hcont μ K hK z‖ < ε
    have hv_fix := π.compactOpenProj_of_mem_invariants hπ hcont μ K hK v.property
    calc
      ‖v.val - π.compactOpenProj hπ hcont μ K hK z‖ =
          ‖π.compactOpenProj hπ hcont μ K hK (v.val - z)‖ := by rw [map_sub, hv_fix]
      _ ≤ ‖π.compactOpenProj hπ hcont μ K hK‖ * ‖v.val - z‖ :=
        (π.compactOpenProj hπ hcont μ K hK).le_opNorm _
      _ ≤ 1 * ‖v.val - z‖ := by gcongr; exact π.norm_compactOpenProj_le_one hπ hcont μ K hK
      _ < ε := by simpa only [one_mul, dist_eq_norm] using hz_dist
  · rw [isTopIrreducible_iff]
    refine ⟨hnt, fun U hU_closed hU_inv ↦ ?_⟩
    rw [or_iff_not_imp_left]; intro hU_ne
    obtain ⟨w₀, hw₀U, hw₀_ne, hw₀_smooth⟩ :=
      exists_ne_zero_smooth_of_isClosed_invariant hπ hcont hU_closed hU_inv hU_ne
    obtain ⟨K₁, hK₁, hw₀K₁⟩ :=
      Representation.mem_smoothVectors_iff_exists_isCompact_openSubgroup.mp hw₀_smooth
    have hsmooth_sub : (π.toRepresentation.smoothVectors : Set H) ⊆ (U : Set H) := by
      intro v hv
      obtain ⟨K₂, hK₂, hvK₂⟩ :=
        Representation.mem_smoothVectors_iff_exists_isCompact_openSubgroup.mp hv
      let K : OpenSubgroup G := K₁ ⊓ K₂
      have hK : IsCompact (K : Set G) := hK₁.inter_right K₂.isClosed
      let HK := Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation
      let W : Submodule ℂ HK := U.comap HK.subtype
      have hW_hecke : ∀ f : G →₁[μ] ℂ, ∀ w ∈ W, π.heckeKOp hπ hcont μ K hK f w ∈ W := by
        intro f w hw
        have hint_U := integral_mem_of_isClosed hU_closed
          (integrable_smul_orbit hπ hcont (L1.integrable_coeFn f) w.val)
          fun g ↦ U.smul_mem (f g) (hU_inv g w.val hw)
        exact integral_mem_of_isClosed hU_closed
          (integrable_smul_orbit hπ hcont (L1.integrable_coeFn (compactOpenIndicatorL1 μ K hK)) _)
          fun g ↦ U.smul_mem _ (hU_inv g _ hint_U)
      let wK : HK := ⟨w₀, fun k ↦ hw₀K₁ k.property.1⟩
      let vK : HK := ⟨v, fun k ↦ hvK₂ k.property.2⟩
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        have hm : wK ∈ (⊥ : Submodule ℂ HK) := hbot ▸ (hw₀U : wK ∈ W)
        rw [Submodule.mem_bot] at hm
        exact hw₀_ne (congrArg Subtype.val hm)
      have hW_top := (hforall K hK W (hU_closed.preimage continuous_subtypeVal)
        hW_hecke).resolve_left hW_ne
      exact (hW_top ▸ Submodule.mem_top : vK ∈ W)
    rw [Submodule.eq_top_iff']; intro x
    exact hU_closed.closure_subset
      (closure_mono hsmooth_sub (π.dense_smoothSubmodule_of_isStronglyContinuous hπ hcont x))

/-- Reformulation of `isTopIrreducible_iff_forall_heckeL1_invariants` via `heckeKOpSet`. -/
theorem isTopIrreducible_iff_forall_heckeKOp_invariants [R1Space G]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    π.IsTopIrreducible ↔
      Nontrivial H ∧
        ∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
          (W : Submodule ℂ
            (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)),
          IsClosed
            (W : Set
              (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)) →
          (∀ T ∈ π.heckeKOpSet hπ hcont μ K hK, ∀ w ∈ W, T w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  rw [π.isTopIrreducible_iff_forall_heckeL1_invariants hπ hcont μ]
  exact and_congr_right fun _ ↦ forall₂_congr fun K hK ↦ forall_congr' fun W ↦
    imp_congr_right fun _ ↦
      ⟨fun h hset ↦ h fun f w hw ↦ hset _ ⟨f, rfl⟩ w hw,
       fun h hL1 ↦ h fun T hT w hw ↦ by rcases hT with ⟨f, rfl⟩; exact hL1 f w hw⟩

end HeckeL1Irreducibility

section SmoothAdmissibleIrreducibility

section Equiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `π.toRepresentation.smoothVectors.toRepresentation` is admissible iff `H^K` is
finite-dimensional for all compact open subgroups `K`. -/
theorem isAdmissible_smoothRep_iff (π : ContRepresentation ℂ G H) :
    π.toRepresentation.smoothVectors.toRepresentation.IsAdmissible ↔
      ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
        FiniteDimensional ℂ
          (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) := by
  rw [Representation.isAdmissible_iff]
  refine ⟨fun ⟨_, hfin⟩ K hK ↦ ?_, fun hfin ↦ ⟨inferInstance, fun K hK ↦ ?_⟩⟩
  · have hKfin := hfin K hK
    exact Module.Finite.equiv (Representation.smoothVectorsInvariantsEquiv π.toRepresentation K)
  · have hKfin : Module.Finite ℂ
        (Representation.invariants (π.toRepresentation.comp K.toSubgroup.subtype)) := hfin K hK
    exact Module.Finite.equiv
      (Representation.smoothVectorsInvariantsEquiv π.toRepresentation K).symm

end Equiv

section CompleteNonarchimedean

variable {G H : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem compactOpenProj_eq_smoothAverage [R1Space G] [MeasurableSpace G] [BorelSpace G]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (v : π.toRepresentation.smoothVectors.toSubmodule) :
    π.compactOpenProj hπ hcont μ K hK v.val =
      (Representation.smoothAverage π.toRepresentation.smoothVectors.toRepresentation
        inferInstance K hK v : H) := by
  classical
  obtain ⟨U, hU⟩ := Representation.mem_smoothVectors_iff_exists_openSubgroup.mp v.property
  let H₀ : Subgroup K.toSubgroup := U.toSubgroup.subgroupOf K.toSubgroup
  let N : Subgroup K.toSubgroup := H₀.normalCore
  have hN_open : IsOpen (N : Set K.toSubgroup) :=
    Representation.isOpen_normalCore_of_isOpen_subgroup hK H₀
      (K.toSubgroup.subgroupOf_isOpen U.toSubgroup U.isOpen)
  have hN_fin : N.FiniteIndex := Representation.finiteIndex_of_isOpen_subgroup hK N hN_open
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite (K.toSubgroup ⧸ N)
  have hvN : v ∈ Representation.invariants
      ((π.toRepresentation.smoothVectors.toRepresentation.comp K.toSubgroup.subtype).comp
        N.subtype) :=
    fun n ↦ Subtype.ext (hU (H₀.normalCore_le n.property))
  rw [Representation.smoothAverage_eq_of_fintype_quotient
    π.toRepresentation.smoothVectors.toRepresentation inferInstance K hK N hvN]
  let N_G : Subgroup G := N.map K.toSubgroup.subtype
  have hNG_open : IsOpen (N_G : Set G) := by
    obtain ⟨V, hV_open, hV_pre⟩ := isOpen_induced_iff.mp hN_open
    have heq : (N_G : Set G) = (K : Set G) ∩ V := by
      ext x
      refine ⟨fun ⟨k, hkN, hkx⟩ ↦ hkx ▸ ⟨k.property, ?_⟩, fun ⟨hxK, hxV⟩ ↦ ⟨⟨x, hxK⟩, ?_, rfl⟩⟩
      · have hkV : k ∈ Subtype.val ⁻¹' V := hV_pre.symm ▸ hkN
        exact hkV
      · rw [← hV_pre]; exact hxV
    exact heq ▸ K.isOpen.inter hV_open
  have hNG_comp : IsCompact (N_G : Set G) :=
    hK.of_isClosed_subset (N_G.isClosed_of_isOpen hNG_open) fun x ⟨k, _, hkx⟩ ↦ hkx ▸ k.property
  let Cset : K.toSubgroup ⧸ N → Set G := fun q ↦ q.out.val • (N_G : Set G)
  have hC_meas : ∀ q, MeasurableSet (Cset q) := fun q ↦ (hNG_open.smul q.out.val).measurableSet
  have hC_disj : Pairwise fun q₁ q₂ ↦ Disjoint (Cset q₁) (Cset q₂) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨n₁, hn₁, rfl⟩, rfl⟩ ⟨_, ⟨n₂, hn₂, rfl⟩, heq⟩; apply hne
    have hmul : q₁.out.val * n₁.val = q₂.out.val * n₂.val := heq.symm
    have hsub : q₁.out⁻¹ * q₂.out = n₁ * n₂⁻¹ := Subtype.ext <| by
      change q₁.out.val⁻¹ * q₂.out.val = n₁.val * n₂.val⁻¹
      calc
        q₁.out.val⁻¹ * q₂.out.val = q₁.out.val⁻¹ * (q₂.out.val * n₂.val) * n₂.val⁻¹ := by group
        _ = q₁.out.val⁻¹ * (q₁.out.val * n₁.val) * n₂.val⁻¹ := by rw [hmul]
        _ = n₁.val * n₂.val⁻¹ := by group
    have hmem : q₁.out⁻¹ * q₂.out ∈ N := hsub ▸ N.mul_mem hn₁ (N.inv_mem hn₂)
    rwa [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
  have hC_union : (⋃ q : K.toSubgroup ⧸ N, Cset q) = (K : Set G) := by
    ext x; simp only [mem_iUnion, Cset, mem_smul_set, N_G, Subgroup.coe_map,
      Subgroup.coe_subtype, mem_image, Subtype.exists]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨q, _, ⟨k, hkK, _, rfl⟩, rfl⟩; exact K.toSubgroup.mul_mem q.out.property hkK
    · let xK : K.toSubgroup := ⟨x, hx⟩
      let q : K.toSubgroup ⧸ N := QuotientGroup.mk xK
      exact ⟨q, (q.out⁻¹ * xK).val,
        ⟨q.out⁻¹ * xK, (q.out⁻¹ * xK).property, QuotientGroup.eq.mp (QuotientGroup.out_eq' q), rfl⟩,
        mul_inv_cancel_left q.out.val x⟩
  have hμC : ∀ q, μ (Cset q) = μ (N_G : Set G) := fun q ↦ measure_smul μ q.out.val (N_G : Set G)
  have hNG_pos : 0 < (μ (N_G : Set G)).toReal :=
    ENNReal.toReal_pos (hNG_open.measure_ne_zero μ ⟨1, N_G.one_mem⟩)
      (hNG_comp.measure_lt_top (μ := μ)).ne
  have hμK_real : (μ (K : Set G)).toReal =
      (Fintype.card (K.toSubgroup ⧸ N) : ℝ) * (μ (N_G : Set G)).toReal := by
    rw [← hC_union, measure_iUnion hC_disj hC_meas, tsum_fintype]
    simp only [hμC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  have hint_K := integrableOn_orbit_of_measure_ne_top hπ hcont K.isOpen.measurableSet
    (hK.measure_lt_top (μ := μ)).ne v.val
  have hdecomp : ∫ k in (K : Set G), π k v.val ∂μ = ∑ q, ∫ x in Cset q, π x v.val ∂μ := by
    rw [← hC_union]
    exact integral_iUnion_fintype hC_meas hC_disj fun q ↦
      hint_K.mono_set (hC_union ▸ subset_iUnion Cset q)
  rw [compactOpenProj_apply, hdecomp]
  have hterm : ∀ q : K.toSubgroup ⧸ N, ∫ x in Cset q, π x v.val ∂μ =
      (μ (N_G : Set G)).toReal • π q.out.val v.val := fun q ↦ by
    have hcongr : ∫ x in Cset q, π x v.val ∂μ = ∫ _ in Cset q, π q.out.val v.val ∂μ :=
      setIntegral_congr_fun (hC_meas q) fun x hx ↦ by
        rcases hx with ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        change π (q.out.val * n.val) v.val = π q.out.val v.val
        have hfix : π n.val v.val = v.val := hU (H₀.normalCore_le hn)
        rw [map_mul, mul_apply_eq_comp, hfix]
    rw [hcongr, setIntegral_const, Measure.real_def, hμC]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [smul_smul, hμK_real, mul_inv, mul_assoc, inv_mul_cancel₀ hNG_pos.ne', mul_one,
    ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Submodule.coe_smul,
    Submodule.coe_sum]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : ((Representation.quotientToInvariants
      (π.toRepresentation.smoothVectors.toRepresentation.comp K.toSubgroup.subtype) N q ⟨v, hvN⟩ :
      Representation.invariants
        ((π.toRepresentation.smoothVectors.toRepresentation.comp K.toSubgroup.subtype).comp
          N.subtype)) :
      π.toRepresentation.smoothVectors.toSubmodule) =
      π.toRepresentation.smoothVectors.toRepresentation q.out.val v := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [hq]; rfl

/-- **Algebraic Irreducibility of Smooth Vectors for Admissible Topologically Irreducible Unitary
Representations**: if `π` is strongly continuous, unitary, topologically irreducible, and
admissible on a locally compact nonarchimedean group `G`, then
`π.toRepresentation.smoothVectors.toRepresentation` is algebraically irreducible. -/
theorem isIrreducible_smoothRep_of_isAdmissible_isTopIrreducible [LocallyCompactSpace G]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (hirr : π.IsTopIrreducible)
    (hadm : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      FiniteDimensional ℂ
        (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)) :
    π.toRepresentation.smoothVectors.toRepresentation.IsIrreducible := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  rw [Representation.isIrreducible_smooth_iff_forall_hecke_invariants
    (inferInstance : π.toRepresentation.smoothVectors.toRepresentation.IsSmooth)]
  refine ⟨@nontrivial_smoothSubmodule_of_isStronglyContinuous G H _ _ _ _ _ _ _
    hirr.nontrivial π hπ hcont, fun K hK W ↦ ?_⟩
  have hHT : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup := K.isHeckeTriple_top hK
  have hfin : FiniteDimensional ℂ
      (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) := hadm K hK
  let HK := Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation
  let eK := Representation.smoothVectorsInvariantsEquiv π.toRepresentation K
  let W_H : Submodule ℂ HK := (W.restrictScalars ℂ).map eK.toLinearMap
  have hWH_closed : IsClosed (W_H : Set HK) := W_H.isClosed_of_finiteDimensional
  have hWH_hecke : ∀ f : G →₁[Measure.haar] ℂ, ∀ u ∈ W_H,
      π.heckeKOp hπ hcont Measure.haar K hK f u ∈ W_H := by
    intro f u hu
    obtain ⟨w, hwW, rfl⟩ := Submodule.mem_map.mp hu
    have hspan : ∀ g : G,
        (⟨π.compactOpenProj hπ hcont Measure.haar K hK (π g (eK w).val),
          π.compactOpenProj_mem_invariants hπ hcont Measure.haar K hK _⟩ : HK) ∈ W_H := fun g ↦ by
      let gw := π.toRepresentation.smoothVectors.toRepresentation g w.val
      let avg_smooth : Representation.invariants
          (π.toRepresentation.smoothVectors.toRepresentation.comp K.toSubgroup.subtype) :=
        ⟨Representation.smoothAverage π.toRepresentation.smoothVectors.toRepresentation
          inferInstance K hK gw,
          Representation.smoothAverage_mem_invariants
            π.toRepresentation.smoothVectors.toRepresentation inferInstance K hK gw⟩
      have havg_mem : avg_smooth ∈ W := by
        change (⟨Representation.smoothAverage π.toRepresentation.smoothVectors.toRepresentation
          inferInstance K hK (π.toRepresentation.smoothVectors.toRepresentation g w.val),
          Representation.smoothAverage_mem_invariants
            π.toRepresentation.smoothVectors.toRepresentation inferInstance K hK gw⟩ :
          Representation.invariants
            (π.toRepresentation.smoothVectors.toRepresentation.comp K.toSubgroup.subtype)) ∈ W
        rw [Representation.smoothAverage_apply_eq_inv_card_smul_hecke_single
          (inferInstance : π.toRepresentation.smoothVectors.toRepresentation.IsSmooth) K hK g w]
        exact Submodule.smul_of_tower_mem W _ (W.smul_mem _ hwW)
      refine ⟨avg_smooth, havg_mem, Subtype.ext ?_⟩
      change (eK avg_smooth : H) = π.compactOpenProj hπ hcont Measure.haar K hK (π g (eK w).val)
      rw [Representation.smoothVectorsInvariantsEquiv_apply,
        Representation.smoothVectorsInvariantsEquiv_apply]
      exact (compactOpenProj_eq_smoothAverage π hπ hcont Measure.haar K hK gw).symm
    let W_sub_H : Submodule ℂ H := W_H.map HK.subtype
    have hWsub_closed : IsClosed (W_sub_H : Set H) :=
      (isClosed_toRepresentation_invariants _).isClosedEmbedding_subtypeVal.isClosedMap _
        hWH_closed
    have hint1 := integrable_smul_orbit hπ hcont (L1.integrable_coeFn f) (eK w).val
    have hcomm : π.compactOpenProj hπ hcont Measure.haar K hK
          (∫ g, f g • π g (eK w).val ∂Measure.haar) =
        ∫ g, f g • π.compactOpenProj hπ hcont Measure.haar K hK
          (π g (eK w).val) ∂Measure.haar := by
      rw [← (π.compactOpenProj hπ hcont Measure.haar K hK).integral_comp_comm hint1]
      exact integral_congr_ae (.of_forall fun _ ↦ map_smul _ _ _)
    have hint2 : Integrable (fun g ↦ f g • π.compactOpenProj hπ hcont Measure.haar K hK
        (π g (eK w).val)) Measure.haar := by
      simpa only [map_smul] using
        (π.compactOpenProj hπ hcont Measure.haar K hK).integrable_comp hint1
    have hval_mem := integral_mem_of_isClosed hWsub_closed hint2 fun g ↦
      W_sub_H.smul_mem (f g) ⟨_, hspan g, rfl⟩
    obtain ⟨z, hzW, hz_eq⟩ := Submodule.mem_map.mp hval_mem
    have heq_z : (z : H) = (π.heckeKOp hπ hcont Measure.haar K hK f (eK w) : H) :=
      hz_eq.trans (by rw [coe_heckeKOp_apply, integratedL1Op_apply, hcomm])
    exact Subtype.ext heq_z ▸ hzW
  rcases ((π.isTopIrreducible_iff_forall_heckeL1_invariants hπ hcont Measure.haar).mp hirr).2
    K hK W_H hWH_closed hWH_hecke with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun w hw ↦ eK.injective ?_)
    have hm : eK w ∈ (⊥ : Submodule ℂ HK) :=
      hbot ▸ Submodule.mem_map_of_mem hw
    rw [map_zero]
    rwa [Submodule.mem_bot] at hm
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun w ↦ ?_)
    obtain ⟨w', hw'W, hw'eq⟩ := Submodule.mem_map.mp (htop ▸ Submodule.mem_top : eK w ∈ W_H)
    exact eK.injective hw'eq ▸ hw'W

end CompleteNonarchimedean

end SmoothAdmissibleIrreducibility

section AdmissibleCCR

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]

private theorem exists_compactOpenSubgroup_leftCoset_cover {C U : Set G}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (K : OpenSubgroup G) (F : Finset G),
      IsCompact (K : Set G) ∧ C ⊆ ⋃ g ∈ F, (K : Set G) * {g} ∧
        (⋃ g ∈ F, (K : Set G) * {g}) ⊆ U := by
  classical
  by_cases hCne : C.Nonempty
  · have hlocal : ∀ x : G, ∃ Kx : OpenSubgroup G,
        IsCompact (Kx : Set G) ∧ (x ∈ C → (Kx : Set G) * {x} ⊆ U) := fun x ↦ by
      by_cases hx : x ∈ C
      · have hcont_mul : Continuous fun g : G ↦ g * x := continuous_id.mul continuous_const
        obtain ⟨Kx, hKx_comp, hKx_sub⟩ := Representation.exists_compact_openSubgroup_subset <|
          hcont_mul.continuousAt.preimage_mem_nhds
            (hU.mem_nhds (by simpa only [one_mul] using hCU hx))
        refine ⟨Kx, hKx_comp, fun _ z hz ↦ ?_⟩
        rcases Set.mem_mul.mp hz with ⟨k, hk, y, hy, rfl⟩
        rw [Set.mem_singleton_iff.mp hy]
        exact hKx_sub hk
      · obtain ⟨K₀, hK₀, -⟩ :=
          Representation.exists_compact_openSubgroup_subset (univ_mem : Set.univ ∈ 𝓝 (1 : G))
        exact ⟨K₀, hK₀, fun h ↦ (hx h).elim⟩
    choose Kx hKx_comp hKx_sub using hlocal
    obtain ⟨F, hFC, hF_cover⟩ := hC.elim_nhds_subcover (fun x : G ↦ (Kx x : Set G) * {x})
      fun x _ ↦ ((Kx x).isOpen.mul_right).mem_nhds ⟨1, (Kx x).one_mem, x, rfl, one_mul x⟩
    obtain ⟨x₀, _⟩ := hCne
    let K : OpenSubgroup G := (insert x₀ F).inf Kx
    have hK_le_x₀ : K ≤ Kx x₀ := Finset.inf_le (Finset.mem_insert_self x₀ F)
    have hK_comp : IsCompact (K : Set G) :=
      (hKx_comp x₀).of_isClosed_subset K.isClosed hK_le_x₀
    have hK_le : ∀ g ∈ F, (K : Set G) ⊆ (Kx g : Set G) := fun g hg ↦ by
      have hle : K ≤ Kx g := Finset.inf_le (Finset.mem_insert_of_mem hg)
      exact hle
    have hsub_each : ∀ g ∈ F, ∃ Fg : Finset G,
        (Kx g : Set G) * {g} ⊆ ⋃ y ∈ Fg, (K : Set G) * {y} ∧
          (⋃ y ∈ Fg, (K : Set G) * {y}) ⊆ (Kx g : Set G) * {g} := fun g hgF ↦ by
      obtain ⟨Fg, hFg_sub, hFg_cov⟩ := ((hKx_comp g).mul isCompact_singleton).elim_nhds_subcover
        (fun y : G ↦ (K : Set G) * {y}) fun y _ ↦
          K.isOpen.mul_right.mem_nhds ⟨1, K.one_mem, y, rfl, one_mul y⟩
      refine ⟨Fg, hFg_cov, iUnion₂_subset fun y hy z hz ↦ ?_⟩
      rcases Set.mem_mul.mp (hFg_sub y hy) with ⟨k₁, hk₁, y₁, hy1, rfl⟩
      rw [Set.mem_singleton_iff.mp hy1] at hz
      rcases Set.mem_mul.mp hz with ⟨k, hk, z₁, hz1, rfl⟩
      rw [Set.mem_singleton_iff.mp hz1]
      exact ⟨k * k₁, (Kx g).mul_mem (hK_le g hgF hk) hk₁, g, rfl, mul_assoc k k₁ g⟩
    let Fg_fun : G → Finset G := fun g ↦ if hg : g ∈ F then (hsub_each g hg).choose else ∅
    refine ⟨K, F.biUnion Fg_fun, hK_comp, fun z hz ↦ ?_, iUnion₂_subset fun y hy ↦ ?_⟩
    · obtain ⟨g, hgF, hzg⟩ := mem_iUnion₂.mp (hF_cover hz)
      obtain ⟨y, hyFg, hzy⟩ := mem_iUnion₂.mp ((hsub_each g hgF).choose_spec.1 hzg)
      exact mem_iUnion₂.mpr ⟨y, Finset.mem_biUnion.mpr
        ⟨g, hgF, by simpa only [Fg_fun, hgF, ↓reduceDIte] using hyFg⟩, hzy⟩
    · obtain ⟨g, hgF, hyFg⟩ := Finset.mem_biUnion.mp hy
      simp only [Fg_fun, hgF, ↓reduceDIte] at hyFg
      exact (subset_biUnion_of_mem (u := fun z ↦ (K : Set G) * {z}) hyFg).trans
        ((hsub_each g hgF).choose_spec.2.trans (hKx_sub g (hFC g hgF)))
  · rw [Set.not_nonempty_iff_eq_empty] at hCne; subst hCne
    obtain ⟨K₀, hK₀, -⟩ :=
      Representation.exists_compact_openSubgroup_subset (univ_mem : Set.univ ∈ 𝓝 (1 : G))
    exact ⟨K₀, ∅, hK₀, empty_subset _, by simp⟩

private theorem exists_compactOpenSubgroup_symmDiff_lt [R1Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {s : Set G} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (K : OpenSubgroup G) (F : Finset G), IsCompact (K : Set G) ∧
      μ ((⋃ g ∈ F, (K : Set G) * {g}) ∆ s) < ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨C, hCs, hC_comp, hC_cl, hμ_sC⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs hε2
  obtain ⟨U, hCU, hU_open, hμU⟩ := hC_comp.exists_isOpen_lt_add (μ := μ) hε2
  obtain ⟨K, F, hK, hCW, hWU⟩ := exists_compactOpenSubgroup_leftCoset_cover hC_comp hU_open hCU
  have hW_open : IsOpen (⋃ g ∈ F, (K : Set G) * {g}) := isOpen_biUnion fun g _ ↦ K.isOpen.mul_right
  refine ⟨K, F, hK, ?_⟩
  rw [← ENNReal.add_halves ε, measure_symmDiff_eq hW_open.nullMeasurableSet hs.nullMeasurableSet]
  gcongr
  · exact (measure_mono (sdiff_le_sdiff hWU hCs)).trans_lt
      (measure_sdiff_lt_of_lt_add hC_cl.nullMeasurableSet hCU
        (hC_comp.measure_lt_top (μ := μ)).ne hμU)
  · exact (measure_mono (sdiff_le_sdiff_left hCW)).trans_lt hμ_sC

section WithHilbert

variable [R1Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [LocallyCompactSpace G] in
private theorem isCompactOperator_coset_indicator {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (hadm : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      FiniteDimensional ℂ
        (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) (c : ℂ) :
    IsCompactOperator
      (π.integratedL1Op hπ hcont μ
        (indicatorConstLp 1 (K.isOpen.mul_right (t := {g})).measurableSet
          ((hK.mul (isCompact_singleton (x := g))).measure_lt_top (μ := μ)).ne c)) := by
  let Kg : Set G := (K : Set G) * {g}
  have hKg_open : IsOpen Kg := K.isOpen.mul_right
  have hKg_comp : IsCompact Kg := hK.mul isCompact_singleton
  let T := π.integratedL1Op hπ hcont μ
    (indicatorConstLp 1 hKg_open.measurableSet (hKg_comp.measure_lt_top (μ := μ)).ne c)
  have hrange : ∀ v : H, T v ∈
      Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation := by
    intro v k; change π k.val (T v) = T v
    have hint : IntegrableOn (fun x ↦ c • π x v) Kg μ :=
      (integrableOn_orbit_of_measure_ne_top hπ hcont hKg_open.measurableSet
        (hKg_comp.measure_lt_top (μ := μ)).ne v).smul c
    dsimp only [T]
    rw [integratedL1Op_indicatorConstLp, ← (π k.val).integral_comp_comm hint,
      ← integral_indicator hKg_open.measurableSet,
      ← integral_indicator hKg_open.measurableSet,
      ← integral_mul_left_eq_self (fun x ↦ Kg.indicator (fun y ↦ c • π y v) x) k.val]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hm : k.val * x ∈ Kg ↔ x ∈ Kg := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases Set.mem_mul.mp hx with ⟨k', hk', y, hy, heq⟩
        rw [Set.mem_singleton_iff.mp hy] at heq
        refine Set.mem_mul.mpr ⟨k.val⁻¹ * k', K.mul_mem (K.inv_mem k.property) hk', g, rfl, ?_⟩
        rw [mul_assoc, heq, inv_mul_cancel_left]
      · rcases Set.mem_mul.mp hx with ⟨k', hk', y, hy, rfl⟩
        rw [Set.mem_singleton_iff.mp hy]
        refine Set.mem_mul.mpr ⟨k.val * k', K.mul_mem k.property hk', g, rfl, ?_⟩
        exact mul_assoc k.val k' g
    by_cases hx : x ∈ Kg
    · rw [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), map_smul, ← mul_apply_eq_comp,
        ← map_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  let HK := Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation
  have hfin : FiniteDimensional ℂ HK := hadm K hK
  have hprop : ProperSpace HK := FiniteDimensional.proper ℂ HK
  exact (isCompactOperator_of_locallyCompactSpace_dom (T.codRestrict HK hrange)).clm_comp
    HK.subtypeL

omit [LocallyCompactSpace G] in
private theorem isCompactOperator_coset_biUnion {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (hadm : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      FiniteDimensional ℂ
        (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (S : Finset G) (c : ℂ) :
    IsCompactOperator (π.integratedL1Op hπ hcont μ
      (indicatorConstLp 1
        (isOpen_biUnion fun g (_ : g ∈ S) ↦ K.isOpen.mul_right (t := {g})).measurableSet
        ((S.isCompact_biUnion fun g _ ↦
          hK.mul (isCompact_singleton (x := g))).measure_lt_top (μ := μ)).ne c)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hemp : indicatorConstLp (μ := μ) 1
        (isOpen_biUnion fun g (_ : g ∈ (∅ : Finset G)) ↦
          K.isOpen.mul_right (t := {g})).measurableSet
        (((∅ : Finset G).isCompact_biUnion fun g _ ↦
          hK.mul (isCompact_singleton (x := g))).measure_lt_top (μ := μ)).ne c = 0 := by
      ext1
      filter_upwards [indicatorConstLp_coeFn (p := 1)
        (hs := (isOpen_biUnion fun g (_ : g ∈ (∅ : Finset G)) ↦
          K.isOpen.mul_right (t := {g})).measurableSet)
        (hμs := (((∅ : Finset G).isCompact_biUnion fun g _ ↦
          hK.mul (isCompact_singleton (x := g))).measure_lt_top (μ := μ)).ne) (c := c),
        Lp.coeFn_zero ℂ 1 μ] with x hx h0x
      rw [hx, h0x]; simp
    rw [hemp, map_zero]; exact isCompactOperator_zero
  | insert a T _ ih =>
    let U_T : Set G := ⋃ g ∈ (T : Set G), (K : Set G) * {g}
    let U_a : Set G := (K : Set G) * {a}
    have hUT_o : IsOpen U_T := isOpen_biUnion fun g _ ↦ K.isOpen.mul_right
    have hUT_c : IsCompact U_T := T.isCompact_biUnion fun g _ ↦ hK.mul isCompact_singleton
    have hUa_o : IsOpen U_a := K.isOpen.mul_right
    have hUa_c : IsCompact U_a := hK.mul isCompact_singleton
    have hset_ins : (⋃ g ∈ ((insert a T : Finset G) : Set G), (K : Set G) * {g}) = U_a ∪ U_T := by
      ext x; simp [U_a, U_T]
    have h_ins_m := (isOpen_biUnion fun g (_ : g ∈ insert a T) ↦
      K.isOpen.mul_right (t := {g})).measurableSet
    have h_ins_f := (((insert a T).isCompact_biUnion fun g _ ↦
      hK.mul (isCompact_singleton (x := g))).measure_lt_top (μ := μ)).ne
    by_cases hdisj : Disjoint U_a U_T
    · have heq : indicatorConstLp (μ := μ) 1 h_ins_m h_ins_f c =
          indicatorConstLp 1 hUa_o.measurableSet (hUa_c.measure_lt_top (μ := μ)).ne c +
            indicatorConstLp 1 hUT_o.measurableSet (hUT_c.measure_lt_top (μ := μ)).ne c := by
        ext1
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := h_ins_m) (hμs := h_ins_f) (c := c),
          Lp.coeFn_add
            (indicatorConstLp 1 hUa_o.measurableSet (hUa_c.measure_lt_top (μ := μ)).ne c)
            (indicatorConstLp 1 hUT_o.measurableSet (hUT_c.measure_lt_top (μ := μ)).ne c),
          indicatorConstLp_coeFn (p := 1) (hs := hUa_o.measurableSet)
            (hμs := (hUa_c.measure_lt_top (μ := μ)).ne) (c := c),
          indicatorConstLp_coeFn (p := 1) (hs := hUT_o.measurableSet)
            (hμs := (hUT_c.measure_lt_top (μ := μ)).ne) (c := c)] with x hx hadd hx1 hx2
        have hdisj_eq := congrFun (Set.indicator_union_of_disjoint hdisj (fun _ : G ↦ c)) x
        rw [hx, hadd, Pi.add_apply, hx1, hx2, hset_ins, hdisj_eq]
      rw [heq, map_add]; exact (isCompactOperator_coset_indicator hπ hcont μ hadm K hK a c).add ih
    · rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨z, hz_a, hzT⟩ := hdisj
      rcases Set.mem_mul.mp hz_a with ⟨k₁, hk₁, _, ha1, rfl⟩
      rw [Set.mem_singleton_iff.mp ha1] at hzT
      obtain ⟨b, hbT, hzb_mem⟩ := mem_iUnion₂.mp hzT
      rcases Set.mem_mul.mp hzb_mem with ⟨k₂, hk₂, _, hb1, hzb⟩
      rw [Set.mem_singleton_iff.mp hb1] at hzb
      have hsub : U_a ⊆ U_T := by
        intro w hw
        rcases Set.mem_mul.mp hw with ⟨k, hk, _, hw1, rfl⟩
        rw [Set.mem_singleton_iff.mp hw1]
        refine mem_iUnion₂.mpr ⟨b, hbT, Set.mem_mul.mpr ⟨k * k₁⁻¹ * k₂,
          K.mul_mem (K.mul_mem hk (K.inv_mem hk₁)) hk₂, b, rfl, ?_⟩⟩
        rw [mul_assoc (k * k₁⁻¹), hzb]; group
      have heq : indicatorConstLp (μ := μ) 1 h_ins_m h_ins_f c =
          indicatorConstLp 1 hUT_o.measurableSet (hUT_c.measure_lt_top (μ := μ)).ne c := by
        ext1
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := h_ins_m) (hμs := h_ins_f) (c := c),
          indicatorConstLp_coeFn (p := 1) (hs := hUT_o.measurableSet)
            (hμs := (hUT_c.measure_lt_top (μ := μ)).ne) (c := c)] with x hx1 hx2
        rw [hx1, hx2, hset_ins, union_eq_right.mpr hsub]
      rwa [heq]

private theorem isCompactOperator_indicatorConstLp_of_admissible
    {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (hadm : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      FiniteDimensional ℂ
        (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation))
    {s : Set G} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : ℂ) :
    IsCompactOperator (π.integratedL1Op hπ hcont μ (indicatorConstLp 1 hs hμs c)) := by
  let approx (n : ℕ) := exists_compactOpenSubgroup_symmDiff_lt μ hs hμs
    (ε := ENNReal.ofReal (1 / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let K (n : ℕ) := (approx n).choose
  let F (n : ℕ) := (approx n).choose_spec.choose
  let hK (n : ℕ) : IsCompact (K n : Set G) := (approx n).choose_spec.choose_spec.1
  apply isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ π.integratedL1Op hπ hcont μ
      (indicatorConstLp 1
        (isOpen_biUnion fun g (_ : g ∈ F n) ↦ (K n).isOpen.mul_right (t := {g})).measurableSet
        (((F n).isCompact_biUnion fun g _ ↦
          (hK n).mul (isCompact_singleton (x := g))).measure_lt_top (μ := μ)).ne c))
  · refine ((π.integratedL1Op hπ hcont μ).continuous.tendsto _).comp ?_
    refine tendsto_indicatorConstLp_set (by simp : (1 : ℝ≥0∞) ≠ ∞) ?_
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases htop : ε = ∞
    · subst htop; exact Eventually.of_forall fun _ ↦ le_top
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε.toReal)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ (approx n).choose_spec.choose_spec.2.le.trans ?_⟩
      rw [← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn_pos, ← div_le_iff₀' hε_pos]
      have hN' : 1 / ε.toReal < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      linarith
  · exact Eventually.of_forall fun n ↦
      isCompactOperator_coset_biUnion hπ hcont μ hadm (K n) (hK n) (F n) c

/-- **CCR–Admissibility Equivalence for Individual TDLC Unitary Representations**: for a strongly
continuous unitary representation `π` of a locally compact nonarchimedean group `G` on a Hilbert
space `H`, every integrated operator `π(f)` (`f ∈ L¹(G, μ)`) is compact if and only if `π` is
admissible (`H^K` is finite-dimensional for every compact open subgroup `K`). -/
theorem forall_isCompactOperator_integratedL1Op_iff_isAdmissible
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    (∀ f : G →₁[μ] ℂ, IsCompactOperator (π.integratedL1Op hπ hcont μ f)) ↔
      ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
        FiniteDimensional ℂ
          (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation) := by
  refine ⟨fun hcomp K hK ↦ ?_, fun hadm f ↦ ?_⟩
  · let HK := Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation
    have hPK_res : IsCompactOperator
        ((π.compactOpenProj hπ hcont μ K hK).toLinearMap.restrict
          fun v _ ↦ π.compactOpenProj_mem_invariants hπ hcont μ K hK v) :=
      (hcomp (compactOpenIndicatorL1 μ K hK)).restrict
        (fun v _ ↦ π.compactOpenProj_mem_invariants hπ hcont μ K hK v)
        (isClosed_toRepresentation_invariants (π.restrict K.toSubgroup.subtype))
    have hid_eq : ((π.compactOpenProj hπ hcont μ K hK).toLinearMap.restrict
        fun v _ ↦ π.compactOpenProj_mem_invariants hπ hcont μ K hK v : HK → HK) = id := by
      ext v; exact π.compactOpenProj_of_mem_invariants hπ hcont μ K hK v.property
    rw [hid_eq] at hPK_res
    exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hPK_res
  · have hsimple_comp : ∀ s : Lp.simpleFunc ℂ 1 μ,
        IsCompactOperator (π.integratedL1Op hπ hcont μ (s : G →₁[μ] ℂ)) := by
      refine Lp.simpleFunc.induction (by simp) ?_ ?_
      · intro c s hs hμs; rw [Lp.simpleFunc.coe_indicatorConst]
        exact isCompactOperator_indicatorConstLp_of_admissible hπ hcont μ hadm hs hμs.ne c
      · intro φ ψ hφ hψ _ ihφ ihψ
        change IsCompactOperator (π.integratedL1Op hπ hcont μ
          ((SimpleFunc.toLp φ hφ : G →₁[μ] ℂ) + (SimpleFunc.toLp ψ hψ : G →₁[μ] ℂ)))
        rw [map_add]; exact ihφ.add ihψ
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (Lp.simpleFunc.dense (E := ℂ) (p := 1) (μ := μ) (by simp : (1 : ℝ≥0∞) ≠ ∞) f)
    exact isCompactOperator_of_tendsto
      (((π.integratedL1Op hπ hcont μ).continuous.tendsto f).comp hu_lim)
      (Eventually.of_forall fun n ↦ hsimple_comp ⟨u n, hu_mem n⟩)

/-- Reformulation of `forall_isCompactOperator_integratedL1Op_iff_isAdmissible` via
`π.toRepresentation.smoothVectors.toRepresentation.IsAdmissible`. -/
theorem forall_isCompactOperator_integratedL1Op_iff_isAdmissible_smoothRep
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    (∀ f : G →₁[μ] ℂ, IsCompactOperator (π.integratedL1Op hπ hcont μ f)) ↔
      π.toRepresentation.smoothVectors.toRepresentation.IsAdmissible := by
  rw [π.forall_isCompactOperator_integratedL1Op_iff_isAdmissible hπ hcont μ,
    π.isAdmissible_smoothRep_iff]

end WithHilbert

/-- **CCR Equivalence for TDLC Groups**: on a locally compact nonarchimedean group `G` with Haar
measure `μ`, every topologically irreducible strongly continuous unitary representation on any
Hilbert space in `Type v` maps `L¹(G, μ)` into compact operators if and only if every such
representation is admissible. -/
theorem forall_irred_isCompactOperator_iff_forall_irred_isAdmissible.{v} [R1Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous),
        π.IsTopIrreducible →
          ∀ f : G →₁[μ] ℂ, IsCompactOperator (π.integratedL1Op hπ hcont μ f)) ↔
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H),
        π.IsUnitary → π.IsStronglyContinuous → π.IsTopIrreducible →
          ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
            FiniteDimensional ℂ
              (Representation.invariants (π.restrict K.toSubgroup.subtype).toRepresentation)) :=
  ⟨fun hccr H _ _ _ π hπ hcont hirr ↦
    (π.forall_isCompactOperator_integratedL1Op_iff_isAdmissible hπ hcont μ).mp
      (hccr H π hπ hcont hirr),
   fun hadm H _ _ _ π hπ hcont hirr ↦
    (π.forall_isCompactOperator_integratedL1Op_iff_isAdmissible hπ hcont μ).mpr
      (hadm H π hπ hcont hirr)⟩

end AdmissibleCCR

section Witness

/-- Concrete `[Nontrivial]` witness on discrete `Multiplicative (ZMod 2)` with counting Haar
measure: `zmodTwoSignRep` is unitary, strongly continuous, topologically irreducible, has dense
smooth vectors, is smooth-admissible, has algebraically irreducible smooth representation, and maps
every `f ∈ L¹(Multiplicative (ZMod 2), Measure.count)` to a compact operator. -/
theorem zmodTwoSignRep_smooth_admissible_ccr_witness :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
    zmodTwoSignRep.IsUnitary ∧
      zmodTwoSignRep.IsStronglyContinuous ∧
      zmodTwoSignRep.IsTopIrreducible ∧
      Dense (zmodTwoSignRep.toRepresentation.smoothVectors : Set ℂ) ∧
      zmodTwoSignRep.toRepresentation.smoothVectors.toRepresentation.IsAdmissible ∧
      zmodTwoSignRep.toRepresentation.smoothVectors.toRepresentation.IsIrreducible ∧
      ∀ f : Multiplicative (ZMod 2) →₁[Measure.count] ℂ,
        IsCompactOperator
          (zmodTwoSignRep.integratedL1Op isUnitary_zmodTwoSignRep
            isStronglyContinuous_zmodTwoSignRep Measure.count f) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have hdisc : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have htop_grp : IsTopologicalGroup (Multiplicative (ZMod 2)) := {}
  have hna : NonarchimedeanGroup (Multiplicative (ZMod 2)) :=
    { is_nonarchimedean := fun U hU ↦
        ⟨⟨⊥, isOpen_discrete _⟩, fun x hx ↦ by
          rw [Subgroup.mem_bot.mp hx]; exact mem_of_mem_nhds hU⟩ }
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
  have hborel : BorelSpace (Multiplicative (ZMod 2)) := ⟨borel_eq_top_of_discrete.symm⟩
  have hleft : (Measure.count : Measure (Multiplicative (ZMod 2))).IsMulLeftInvariant :=
    ⟨fun g ↦ Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_mul g) hs,
        ← Measure.count_injective_image (mul_right_injective g) ((fun x ↦ g * x) ⁻¹' s),
        image_preimage_eq _ (mul_left_surjective g)]⟩
  have hopen_pos : (Measure.count : Measure (Multiplicative (ZMod 2))).IsOpenPosMeasure :=
    ⟨fun U _ hUne ↦ Measure.count_ne_zero hUne⟩
  have hhaar : (Measure.count : Measure (Multiplicative (ZMod 2))).IsHaarMeasure := {}
  have hunit : zmodTwoSignRep.IsUnitary := isUnitary_zmodTwoSignRep
  have hcont : zmodTwoSignRep.IsStronglyContinuous := isStronglyContinuous_zmodTwoSignRep
  have hirr : zmodTwoSignRep.IsTopIrreducible := isTopIrreducible_self zmodTwoSignRep
  have hadm : ∀ K : OpenSubgroup (Multiplicative (ZMod 2)),
      IsCompact (K : Set (Multiplicative (ZMod 2))) →
        FiniteDimensional ℂ
          (Representation.invariants
            (zmodTwoSignRep.restrict K.toSubgroup.subtype).toRepresentation) :=
    fun _ _ ↦ inferInstance
  exact ⟨hunit, hcont, hirr,
    zmodTwoSignRep.dense_smoothSubmodule_of_isStronglyContinuous hunit hcont,
    (zmodTwoSignRep.isAdmissible_smoothRep_iff).mpr hadm,
    zmodTwoSignRep.isIrreducible_smoothRep_of_isAdmissible_isTopIrreducible hunit hcont hirr hadm,
    (zmodTwoSignRep.forall_isCompactOperator_integratedL1Op_iff_isAdmissible hunit hcont
      Measure.count).mpr hadm⟩

end Witness

end ContRepresentation
