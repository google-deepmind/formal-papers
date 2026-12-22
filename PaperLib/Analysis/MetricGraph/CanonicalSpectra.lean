module

public import PaperLib.Analysis.MetricGraph.DirichletInterval

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Canonical Quantum-Graph Interval Spectra and Courant--Fischer Identification

Exact zero-potential Laplacian spectra and complete orthonormal variational eigenbases on canonical
compact segment graphs, proved under standard Lean axioms:

1. **Monotone Courant--Fischer identification (`FormDomain`)**: Direct identification
   `G.schrodingerEigval D 0 0 k = μ k` whenever `μ : ℕ → ℝ` is monotone with finite sublevel sets
   and realized by an orthonormal eigenbasis of `G.schrodingerForm D 0 0`.
2. **Neumann / Kirchhoff spectrum on `segmentGraph L hL` (`D = ∅`)**: Complete orthonormal cosine
   basis `neumannCosineHilbertBasis` on `(0, L)` and exact eigenvalues `((k : ℝ) * π / L) ^ 2`.
3. **Mixed-Dirichlet spectrum on `segmentGraph L hL` (`D = {false}`)**: Complete orthonormal
   half-integer sine basis `mixedSineHilbertBasis` on `(0, L)` and exact eigenvalues
   `(((k : ℝ) + 1 / 2) * π / L) ^ 2`.

## Main declarations
- `MetricGraph.schrodingerEigval_eq_of_monotone_hilbertBasis`
- `MetricGraph.neumannCosineFun`, `MetricGraph.neumannCosineW1p`,
  `MetricGraph.inner_value_neumannCosineW1p`, `MetricGraph.inner_gradient_neumannCosineW1p_eq`,
  `MetricGraph.neumannCosineHilbertBasis`, `MetricGraph.segmentGraph_kirchhoff_schrodingerEigval_eq`
- `MetricGraph.mixedSineFun`, `MetricGraph.mixedSineW1p`, `MetricGraph.inner_value_mixedSineW1p`,
  `MetricGraph.inner_gradient_mixedSineW1p_eq`, `MetricGraph.mixedSineHilbertBasis`,
  `MetricGraph.segmentGraph_mixed_schrodingerEigval_eq`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section
namespace MetricGraph
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainCanonicalSpectra
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainCanonicalSpectra
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

/-! ### 1. Monotone Courant--Fischer identification and 1D variational/Fourier helpers -/
section MonotoneIdentificationAndHelpers

/-- **Monotone Courant--Fischer eigenvalue identification**: if `basis : HilbertBasis ℕ ℝ G.GraphL2`
is realized by variational eigenfunctions `eigvec : ℕ → G.FormDomain D` of
`G.schrodingerForm D 0 0` whose eigenvalues `μ : ℕ → ℝ` are nondecreasing (`Monotone μ`) with
finite sublevel sets, then `G.schrodingerEigval D 0 0 k = μ k` for every `k : ℕ` (allowing
arbitrary finite multiplicities). -/
theorem schrodingerEigval_eq_of_monotone_hilbertBasis {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (D : Set V)
    (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D) (μ : ℕ → ℝ)
    (hmono : Monotone μ)
    (hJ : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (heig : ∀ n w, G.schrodingerForm D 0 0 (eigvec n) w =
      μ n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {n : ℕ | μ n ≤ R}.Finite) (k : ℕ) :
    G.schrodingerEigval D 0 0 k = μ k := by
  have hle : G.schrodingerEigval D 0 0 k ≤ μ k := by
    rw [G.schrodingerEigval_le_iff_lt_ncard D basis eigvec μ hJ heig hfin k (μ k)]
    have hsub : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ) ⊆ {n : ℕ | μ n ≤ μ k} := by
      intro n hn
      simp only [Finset.coe_range, mem_Iio] at hn
      exact hmono (Nat.lt_succ_iff.mp hn)
    have hcard := Set.ncard_le_ncard hsub (hfin (μ k))
    rw [Set.ncard_coe_finset, Finset.card_range] at hcard
    exact Nat.lt_of_succ_le hcard
  have hnlt : ¬ G.schrodingerEigval D 0 0 k < μ k := by
    rw [G.schrodingerEigval_lt_iff_lt_ncard D basis eigvec μ hJ heig hfin k (μ k), not_lt]
    have hsub : {n : ℕ | μ n < μ k} ⊆ ((Finset.range k : Finset ℕ) : Set ℕ) := by
      intro n (hn : μ n < μ k)
      simp only [Finset.coe_range, mem_Iio]
      by_contra hnk
      exact (not_lt_of_ge (hmono (not_lt.mp hnk))) hn
    have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at hcard
  exact le_antisymm hle (not_lt.mp hnlt)

private lemma memLp_of_continuous_on_Ioo (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo 0 L)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) L) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private lemma hasWeakFDerivOn_of_hasDerivAt {L : ℝ} {φ φ' : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
      ((memLp_of_continuous_on_Ioo L hφ_cont).toLp φ)
      (fun x ↦ innerSL ℝ ((memLp_of_continuous_on_Ioo L hφ'_cont).toLp φ' x)) := by
  have hweak_raw : TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
      φ (fun x ↦ innerSL ℝ (φ' x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hloc1 : LocallyIntegrableOn φ (Ioo 0 L) volume :=
      hφ_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo
    have hloc2 : LocallyIntegrableOn (fun x ↦ innerSL ℝ (φ' x) v) (Ioo 0 L) volume :=
      (((continuous_const (y := v)).mul hφ'_cont).congr fun x ↦ by
        rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
        rfl).continuousOn.locallyIntegrableOn measurableSet_Ioo
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc1 hloc2 fun x _ ↦ ?_
    simpa [innerSL_apply_apply, smul_eq_mul, mul_comm] using
      (hderiv x).hasFDerivAt.hasLineDerivAt v
  refine (hweak_raw.congr_ae
    (memLp_of_continuous_on_Ioo L hφ_cont).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [(memLp_of_continuous_on_Ioo L hφ'_cont).coeFn_toLp] with x hx
  rw [hx]

private noncomputable def smoothModeW1p (L : ℝ) {φ φ' : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) :
    TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  TauCeti.W1p.mk
    ((memLp_of_continuous_on_Ioo L hφ_cont).toLp φ)
    ((memLp_of_continuous_on_Ioo L hφ'_cont).toLp φ')
    (hasWeakFDerivOn_of_hasDerivAt hφ_cont hφ'_cont hderiv)

private lemma value_smoothModeW1p_ae (L : ℝ) {φ φ' : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) :
    (TauCeti.W1p.value (smoothModeW1p L hφ_cont hφ'_cont hderiv) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 L)] φ := by
  change (TauCeti.W1p.value (TauCeti.W1p.mk _ _ _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] _
  rw [TauCeti.W1p.value_mk]
  exact (memLp_of_continuous_on_Ioo L hφ_cont).coeFn_toLp

private lemma gradient_smoothModeW1p_ae (L : ℝ) {φ φ' : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) :
    (TauCeti.W1p.gradient (smoothModeW1p L hφ_cont hφ'_cont hderiv) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 L)] φ' := by
  change (TauCeti.W1p.gradient (TauCeti.W1p.mk _ _ _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] _
  rw [TauCeti.W1p.gradient_mk]
  exact (memLp_of_continuous_on_Ioo L hφ'_cont).coeFn_toLp

private lemma intervalRepresentativeL_smoothModeW1p {L : ℝ} (hL : 0 < L) {φ φ' : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x) (t : Icc 0 L) :
    TauCeti.W1p.intervalRepresentativeL hL (smoothModeW1p L hφ_cont hφ'_cont hderiv) t =
      φ t.val := by
  let w : C(Icc 0 L, ℝ) := ⟨fun s ↦ φ s.val, hφ_cont.comp continuous_subtypeVal⟩
  have hw : TauCeti.W1p.intervalRepresentativeL hL
      (smoothModeW1p L hφ_cont hφ'_cont hderiv) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [value_smoothModeW1p_ae L hφ_cont hφ'_cont hderiv,
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx]
    change φ x = φ (projIcc 0 L hL.le x).val
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hxIoo)]
  rw [hw]; rfl

private lemma inner_gradient_smoothModeW1p_ibp {L : ℝ} (hL : 0 < L) {φ φ' : ℝ → ℝ} {μ : ℝ}
    (hφ_cont : Continuous φ) (hcd' : ContDiff ℝ 1 φ')
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x)
    (hderiv2 : ∀ x, deriv φ' x = -μ * φ x)
    (w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ⟪TauCeti.W1p.gradient (smoothModeW1p L hφ_cont hcd'.continuous hderiv),
      TauCeti.W1p.gradient w⟫_ℝ =
      (φ' L * TauCeti.W1p.intervalRepresentativeL hL w ⟨L, right_mem_Icc.mpr hL.le⟩ -
        φ' 0 * TauCeti.W1p.intervalRepresentativeL hL w ⟨0, left_mem_Icc.mpr hL.le⟩) +
      μ * ⟪TauCeti.W1p.value (smoothModeW1p L hφ_cont hcd'.continuous hderiv),
        TauCeti.W1p.value w⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  let u := smoothModeW1p L hφ_cont hcd'.continuous hderiv
  let v : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL w (projIcc 0 L hL.le t)
  have hv : ContinuousOn v (Icc 0 L) :=
    ((TauCeti.W1p.intervalRepresentativeL hL w).continuous.comp continuous_projIcc).continuousOn
  have hae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] v :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL w
  have hibp := (by simpa using (TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1 :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
        (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) 1).integral_deriv_smul_eq_sub
    ((Lp.memLp (TauCeti.W1p.gradient w)).integrable one_le_two) hv hae hL.le hcd'
  have hv0 : v 0 = TauCeti.W1p.intervalRepresentativeL hL w ⟨0, left_mem_Icc.mpr hL.le⟩ := by
    simp [v, projIcc_left]
  have hvL : v L = TauCeti.W1p.intervalRepresentativeL hL w ⟨L, right_mem_Icc.mpr hL.le⟩ := by
    simp [v, projIcc_right]
  have hlhs : ∫ t in (0 : ℝ)..L, deriv φ' t • v t =
      -μ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ := by
    rw [L2.inner_def]; simp only [Opens.coe_mk]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [value_smoothModeW1p_ae L hφ_cont hcd'.continuous hderiv, hae] with t ht_u ht_v
    rw [hderiv2 t, smul_eq_mul, ht_u, ht_v, RCLike.inner_apply, conj_trivial]; ring
  have hrhs : ∫ t in (0 : ℝ)..L, φ' t • (TauCeti.W1p.gradient w : ℝ → ℝ) t =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ := by
    rw [L2.inner_def]; simp only [Opens.coe_mk]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_smoothModeW1p_ae L hφ_cont hcd'.continuous hderiv] with t ht_du
    rw [ht_du, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
  rw [hv0, hvL, smul_eq_mul, smul_eq_mul, hlhs, hrhs] at hibp
  linarith

private lemma integral_cos_pos_mul_cos_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then Real.pi / 2 else 0 := by
  have hprod (θ : ℝ) : Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      Real.cos (((m - n : ℤ) : ℝ) * θ) / 2 + Real.cos (((m + n : ℤ) : ℝ) * θ) / 2 := by
    push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp only [hprod]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    TauCeti.integral_cos_int_mul, TauCeti.integral_cos_int_mul,
    ite_eq_right_iff.mpr (by omega : ¬ (m : ℤ) + n = 0).elim]
  simp only [sub_eq_zero, Int.ofNat_inj, zero_div, add_zero]
  split_ifs <;> ring

private lemma integral_sin_half_mul_sin_half (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin (((m : ℝ) + 1 / 2) * θ) * Real.sin (((n : ℝ) + 1 / 2) * θ) =
      if m = n then Real.pi / 2 else 0 := by
  have hprod (θ : ℝ) : Real.sin (((m : ℝ) + 1 / 2) * θ) * Real.sin (((n : ℝ) + 1 / 2) * θ) =
      Real.cos (((m - n : ℤ) : ℝ) * θ) / 2 - Real.cos (((m + n + 1 : ℤ) : ℝ) * θ) / 2 := by
    push_cast
    rw [show ((m : ℝ) - n) * θ = ((m : ℝ) + 1 / 2) * θ - ((n : ℝ) + 1 / 2) * θ by ring,
      show ((m : ℝ) + n + 1) * θ = ((m : ℝ) + 1 / 2) * θ + ((n : ℝ) + 1 / 2) * θ by ring,
      Real.cos_sub, Real.cos_add]; ring
  simp only [hprod]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    TauCeti.integral_cos_int_mul, TauCeti.integral_cos_int_mul,
    ite_eq_right_iff.mpr (by omega : ¬ (m : ℤ) + n + 1 = 0).elim]
  simp only [sub_eq_zero, Int.ofNat_inj, zero_div, sub_zero]
  split_ifs <;> ring

private lemma mem_formDomainSubmodule_empty_of_subsingleton {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (hsub : ∀ v : V, Subsingleton (G.IncidHalfEdge v))
    (u : G.GraphH1) :
    u ∈ G.formDomainSubmodule ∅ := by
  rw [G.mem_formDomainSubmodule_iff]
  exact ⟨fun v h₁ h₂ ↦ by rw [Subsingleton.elim h₁ h₂], fun _ hv ↦ hv.elim⟩

end MonotoneIdentificationAndHelpers

/-! ### 2. Neumann / Kirchhoff spectrum of `segmentGraph L hL` (`D = ∅`) -/

section SegmentKirchhoff

/-- Normalized 1D Neumann cosine mode on `(0, L)`: `1 / √L` for `k = 0` and
`√(2 / L) * cos (k π x / L)` for `k ≥ 1`. -/
noncomputable def neumannCosineFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 / Real.sqrt L
  else Real.sqrt (2 / L) * Real.cos ((k : ℝ) * Real.pi * x / L)

lemma neumannCosineFun_def (L : ℝ) (k : ℕ) (x : ℝ) :
    neumannCosineFun L k x =
      if k = 0 then 1 / Real.sqrt L
      else Real.sqrt (2 / L) * Real.cos ((k : ℝ) * Real.pi * x / L) := by rfl

@[simp, grind =]
lemma neumannCosineFun_zero_index (L : ℝ) (x : ℝ) :
    neumannCosineFun L 0 x = 1 / Real.sqrt L := by rfl

@[simp, grind =]
lemma neumannCosineFun_succ (L : ℝ) (k : ℕ) (x : ℝ) :
    neumannCosineFun L (k + 1) x =
      Real.sqrt (2 / L) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) := by
  simp [neumannCosineFun]

lemma neumannCosineFun_of_ne_zero (L : ℝ) {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    neumannCosineFun L k x = Real.sqrt (2 / L) * Real.cos ((k : ℝ) * Real.pi * x / L) :=
  ite_eq_right_iff.mpr hk.elim

private noncomputable def neumannCosineDerivFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0
  else -(((k : ℝ) * Real.pi / L) * Real.sqrt (2 / L)) * Real.sin ((k : ℝ) * Real.pi * x / L)

private lemma continuous_neumannCosineFun (L : ℝ) (k : ℕ) :
    Continuous (neumannCosineFun L k) := by
  by_cases hk : k = 0
  · subst hk; exact continuous_const
  · rw [show neumannCosineFun L k = fun x ↦
        Real.sqrt (2 / L) * Real.cos ((k : ℝ) * Real.pi * x / L) from by
        ext x; exact neumannCosineFun_of_ne_zero L hk x]
    fun_prop

private lemma contDiff_neumannCosineDerivFun (L : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (neumannCosineDerivFun L k) := by
  by_cases hk : k = 0
  · subst hk
    exact contDiff_const (c := (0 : ℝ))
  · rw [show neumannCosineDerivFun L k = fun x ↦
        -(((k : ℝ) * Real.pi / L) * Real.sqrt (2 / L)) *
          Real.sin ((k : ℝ) * Real.pi * x / L) from by
        ext x; exact ite_eq_right_iff.mpr hk.elim]
    exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const L))

private lemma hasDerivAt_neumannCosineFun (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (neumannCosineFun L k) (neumannCosineDerivFun L k x) x := by
  by_cases hk : k = 0
  · subst hk; exact hasDerivAt_const x (1 / Real.sqrt L)
  · have harg : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t / L) ((k : ℝ) * Real.pi / L) x := by
      simpa [mul_one] using ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)).div_const L
    have hcomp := ((Real.hasDerivAt_cos _).comp x harg).const_mul (Real.sqrt (2 / L))
    rw [show (fun y ↦ Real.sqrt (2 / L) *
          (Real.cos ∘ fun t : ℝ ↦ (k : ℝ) * Real.pi * t / L) y) =
        neumannCosineFun L k from by
        ext y; exact (neumannCosineFun_of_ne_zero L hk y).symm] at hcomp
    exact hcomp.congr_deriv (by
      rw [neumannCosineDerivFun, ite_eq_right_iff.mpr hk.elim]; ring)

private lemma deriv_neumannCosineDerivFun (L : ℝ) (k : ℕ) (x : ℝ) :
    deriv (neumannCosineDerivFun L k) x =
      -(((k : ℝ) * Real.pi / L) ^ 2) * neumannCosineFun L k x := by
  by_cases hk : k = 0
  · subst hk
    rw [show neumannCosineDerivFun L 0 = fun _ ↦ (0 : ℝ) from rfl, deriv_const]
    simp
  · have harg : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t / L) ((k : ℝ) * Real.pi / L) x := by
      simpa [mul_one] using ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)).div_const L
    have hcomp := ((Real.hasDerivAt_sin _).comp x harg).const_mul
      (-(((k : ℝ) * Real.pi / L) * Real.sqrt (2 / L)))
    rw [show (fun y ↦ -(((k : ℝ) * Real.pi / L) * Real.sqrt (2 / L)) *
        (Real.sin ∘ fun t : ℝ ↦ (k : ℝ) * Real.pi * t / L) y) =
        neumannCosineDerivFun L k from by
        ext y; exact (ite_eq_right_iff.mpr hk.elim).symm] at hcomp
    rw [hcomp.deriv, neumannCosineFun_of_ne_zero L hk]; ring

/-- The `k`-th 1D Neumann cosine mode `neumannCosineFun L k` in `W^{1,2}(0, L)` (`0 < L`). -/
noncomputable def neumannCosineW1p {L : ℝ} (_hL : 0 < L) (k : ℕ) :
    TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  smoothModeW1p L (continuous_neumannCosineFun L k)
    (contDiff_neumannCosineDerivFun L k).continuous (hasDerivAt_neumannCosineFun L k)

/-- Almost-everywhere value representative of `neumannCosineW1p hL k` on `(0, L)`. -/
theorem value_neumannCosineW1p_ae {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (TauCeti.W1p.value (neumannCosineW1p hL k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      neumannCosineFun L k :=
  value_smoothModeW1p_ae L _ _ _

/-- Continuous representative of `neumannCosineW1p hL k` on `[0, L]`. -/
theorem intervalRepresentativeL_neumannCosineW1p {L : ℝ} (hL : 0 < L) (k : ℕ) (t : Icc 0 L) :
    TauCeti.W1p.intervalRepresentativeL hL (neumannCosineW1p hL k) t =
      neumannCosineFun L k t.val :=
  intervalRepresentativeL_smoothModeW1p hL _ _ _ t

/-- Exact $L^2(0, L)$ orthonormality of the 1D Neumann cosine modes `neumannCosineW1p hL`. -/
theorem inner_value_neumannCosineW1p {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ⟪TauCeti.W1p.value (neumannCosineW1p hL m), TauCeti.W1p.value (neumannCosineW1p hL n)⟫_ℝ =
      if m = n then 1 else 0 := by
  rw [L2.inner_def]; simp only [Opens.coe_mk]
  have hae : ∫ x in Ioo 0 L, inner ℝ (TauCeti.W1p.value (neumannCosineW1p hL m) x)
        (TauCeti.W1p.value (neumannCosineW1p hL n) x) =
      ∫ x in (0 : ℝ)..L, neumannCosineFun L m x * neumannCosineFun L n x := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_neumannCosineW1p_ae hL m, value_neumannCosineW1p_ae hL n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hae]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [neumannCosineFun_zero_index, ↓reduceIte, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
      have hne : Real.sqrt L ≠ 0 := Real.sqrt_ne_zero'.mpr hL
      field_simp [hne]; linarith
    · rw [ite_eq_right_iff.mpr hn.ne.elim]
      simp only [neumannCosineFun_zero_index, neumannCosineFun_of_ne_zero L hn.ne']
      have hsub : (fun x : ℝ ↦ 1 / Real.sqrt L *
          (Real.sqrt (2 / L) * Real.cos ((n : ℝ) * Real.pi * x / L))) =
          fun x ↦ (1 / Real.sqrt L * Real.sqrt (2 / L)) *
            Real.cos (((n : ℤ) : ℝ) * ((Real.pi / L) * x)) := by
        ext x; push_cast; ring_nf
      rw [hsub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.cos (((n : ℤ) : ℝ) * θ))
          (div_ne_zero Real.pi_ne_zero hL.ne'),
        mul_zero, div_mul_cancel₀ Real.pi hL.ne', TauCeti.integral_cos_int_mul,
        ite_eq_right_iff.mpr (by omega : ¬ (n : ℤ) = 0).elim, smul_zero, mul_zero]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ite_eq_right_iff.mpr hm.ne'.elim]
      simp only [neumannCosineFun_of_ne_zero L hm.ne', neumannCosineFun_zero_index]
      have hsub : (fun x : ℝ ↦ (Real.sqrt (2 / L) * Real.cos ((m : ℝ) * Real.pi * x / L)) *
          (1 / Real.sqrt L)) =
          fun x ↦ (Real.sqrt (2 / L) / Real.sqrt L) *
            Real.cos (((m : ℤ) : ℝ) * ((Real.pi / L) * x)) := by
        ext x; push_cast; ring_nf
      rw [hsub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.cos (((m : ℤ) : ℝ) * θ))
          (div_ne_zero Real.pi_ne_zero hL.ne'),
        mul_zero, div_mul_cancel₀ Real.pi hL.ne', TauCeti.integral_cos_int_mul,
        ite_eq_right_iff.mpr (by omega : ¬ (m : ℤ) = 0).elim, smul_zero, mul_zero]
    · simp only [neumannCosineFun_of_ne_zero L hm.ne', neumannCosineFun_of_ne_zero L hn.ne']
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (div_nonneg zero_le_two hL.le)
      let g : ℝ → ℝ := fun θ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)
      have hsub : (fun x : ℝ ↦ (Real.sqrt (2 / L) * Real.cos ((m : ℝ) * Real.pi * x / L)) *
          (Real.sqrt (2 / L) * Real.cos ((n : ℝ) * Real.pi * x / L))) =
          fun x ↦ (2 / L) * g ((Real.pi / L) * x) := by
        ext x; simp only [g]
        have ha1 : (m : ℝ) * (Real.pi / L * x) = (m : ℝ) * Real.pi * x / L := by ring
        have ha2 : (n : ℝ) * (Real.pi / L * x) = (n : ℝ) * Real.pi * x / L := by ring
        rw [ha1, ha2]
        linear_combination (Real.cos ((m : ℝ) * Real.pi * x / L) *
          Real.cos ((n : ℝ) * Real.pi * x / L)) * hsq
      rw [hsub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL.ne'),
        mul_zero, div_mul_cancel₀ Real.pi hL.ne', smul_eq_mul,
        integral_cos_pos_mul_cos_pos hm hn]
      split_ifs <;> field_simp [hL.ne', Real.pi_ne_zero]; ring

/-- **1D Neumann weak-derivative integration-by-parts identity**: for every `k : ℕ` and every
`w ∈ W^{1,2}(0, L)` (with no boundary restrictions on `w`),
`⟪(neumannCosineW1p hL k)', w'⟫_{L²} = (k π / L)² * ⟪neumannCosineW1p hL k, w⟫_{L²}`. -/
theorem inner_gradient_neumannCosineW1p_eq {L : ℝ} (hL : 0 < L) (k : ℕ)
    (w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ⟪TauCeti.W1p.gradient (neumannCosineW1p hL k), TauCeti.W1p.gradient w⟫_ℝ =
      ((k : ℝ) * Real.pi / L) ^ 2 *
        ⟪TauCeti.W1p.value (neumannCosineW1p hL k), TauCeti.W1p.value w⟫_ℝ := by
  have hibp := inner_gradient_smoothModeW1p_ibp hL (continuous_neumannCosineFun L k)
    (contDiff_neumannCosineDerivFun L k) (hasDerivAt_neumannCosineFun L k)
    (deriv_neumannCosineDerivFun L k) w
  have hd0 : neumannCosineDerivFun L k 0 = 0 := by simp [neumannCosineDerivFun]
  have hdL : neumannCosineDerivFun L k L = 0 := by
    by_cases hk : k = 0
    · simp [neumannCosineDerivFun, hk]
    · simp [neumannCosineDerivFun, hk, mul_div_cancel_right₀ _ hL.ne', Real.sin_nat_mul_pi]
  change ⟪TauCeti.W1p.gradient (neumannCosineW1p hL k), TauCeti.W1p.gradient w⟫_ℝ = _ at hibp
  rw [hd0, hdL, zero_mul, zero_mul, sub_self, zero_add] at hibp
  exact hibp

/-- Complete $L^2(0, L)$ orthonormal Neumann cosine Hilbert basis indexed by `ℕ`. -/
noncomputable def neumannCosineHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ TauCeti.W1p.value (neumannCosineW1p hL k))
    (by rw [orthonormal_iff_ite]; intro m n; exact inner_value_neumannCosineW1p hL m n)
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hf_oc : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc 0 L)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have horth (k : ℕ) : ∫ x in (0 : ℝ)..L, neumannCosineFun L k x * (f : ℝ → ℝ) x = 0 := by
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [L2.inner_def] at hin
        rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
        refine (integral_congr_ae ((value_neumannCosineW1p_ae hL k).mono fun x hx ↦ ?_)).trans hin
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      have h0_int : ∫ y in (0 : ℝ)..L, (f : ℝ → ℝ) y = 0 := by
        have h := horth 0
        simp only [neumannCosineFun_zero_index, intervalIntegral.integral_const_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hL))
      have hcos_int (m : ℕ) (hm : 0 < m) :
          ∫ y in (0 : ℝ)..L, (f : ℝ → ℝ) y * Real.cos ((m : ℝ) * Real.pi * y / L) = 0 := by
        have h := horth m
        simp only [neumannCosineFun_of_ne_zero L hm.ne'] at h
        rw [show (fun x ↦ Real.sqrt (2 / L) * Real.cos ((m : ℝ) * Real.pi * x / L) *
            (f : ℝ → ℝ) x) = fun x ↦ Real.sqrt (2 / L) *
            ((f : ℝ → ℝ) x * Real.cos ((m : ℝ) * Real.pi * x / L)) by ext x; ring,
          intervalIntegral.integral_const_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_ne_zero'.mpr (div_pos two_pos hL))
      have hf0 : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
        have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) :=
          isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero
          (hf_oc.integrable one_le_two) fun k ↦ ?_
        simp only [sub_zero]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa using h0_int
        · exact hcos_int k hk
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf0
      exact Lp.ext (hf0.trans (Lp.coeFn_zero ℝ 2 _).symm))

@[simp, grind =] lemma neumannCosineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    neumannCosineHilbertBasis hL k = TauCeti.W1p.value (neumannCosineW1p hL k) := by
  rw [neumannCosineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma subsingleton_incidHalfEdge_segmentGraph (L : ℝ) (hL : 0 < L) (v : Bool) :
    Subsingleton ((segmentGraph L hL).IncidHalfEdge v) :=
  ⟨fun h₁ h₂ ↦ by
    cases h₁ with
    | outEdge e₁ hs₁ =>
      cases e₁; cases h₂ with
      | outEdge e₂ _ => cases e₂; rfl
      | inEdge e₂ ht₂ => exact absurd (hs₁.trans ht₂.symm) Bool.false_ne_true
      | ray r _ => exact r.elim
    | inEdge e₁ ht₁ =>
      cases e₁; cases h₂ with
      | outEdge e₂ hs₂ => exact absurd (hs₂.trans ht₁.symm) Bool.false_ne_true
      | inEdge e₂ _ => cases e₂; rfl
      | ray r _ => exact r.elim
    | ray r _ => exact r.elim⟩

/-- Exact Kirchhoff (`D = ∅`) zero-potential eigenvalues of `segmentGraph L hL` (`L > 0`):
`(segmentGraph L hL).schrodingerEigval ∅ 0 0 k = ((k : ℝ) * Real.pi / L) ^ 2`. -/
@[simp, grind =] theorem segmentGraph_kirchhoff_schrodingerEigval_eq (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (segmentGraph L hL).schrodingerEigval ∅ 0 0 k = ((k : ℝ) * Real.pi / L) ^ 2 := by
  let G := segmentGraph L hL
  have hlen : G.edgeLen () = L := segmentGraph_edgeLen L hL ()
  let φ : ℕ → G.FormDomain ∅ := fun n ↦
    ⟨WithLp.toLp 2 (fun _ ↦ neumannCosineW1p (hlen ▸ hL) n),
      mem_formDomainSubmodule_empty_of_subsingleton G
        (subsingleton_incidHalfEdge_segmentGraph L hL) _⟩
  let b : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun n ↦ FormDomain.toL2 (φ n))
      (by
        rw [orthonormal_iff_ite]; intro m n
        rw [PiLp.inner_apply, Fintype.sum_unique, FormDomain.toL2_apply, FormDomain.toL2_apply]
        exact inner_value_neumannCosineW1p (hlen ▸ hL) m n)
      (by
        rw [Submodule.eq_bot_iff]; intro f hf; apply PiLp.ext; rintro ⟨⟩
        have hrepr : (neumannCosineHilbertBasis (hlen ▸ hL)).repr (f ()) = 0 := by
          ext n; rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
          have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
          rwa [PiLp.inner_apply, Fintype.sum_unique, FormDomain.toL2_apply,
            ← neumannCosineHilbertBasis_apply] at hin
        exact (neumannCosineHilbertBasis (hlen ▸ hL)).repr.map_eq_zero_iff.mp hrepr)
  let μ : ℕ → ℝ := fun n ↦ ((n : ℝ) * Real.pi / L) ^ 2
  have hmono : Monotone μ := fun m n hmn ↦ by
    dsimp only [μ]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) Real.pi_nonneg) hL.le) 2
  have heig (n : ℕ) (w : G.FormDomain ∅) :
      G.schrodingerForm ∅ 0 0 (φ n) w = μ n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ := by
    rw [schrodingerForm_zero_apply, PiLp.inner_apply, Fintype.sum_unique, PiLp.inner_apply,
      Fintype.sum_unique, FormDomain.toDerivL2_apply, FormDomain.toDerivL2_apply,
      FormDomain.toL2_apply, FormDomain.toL2_apply]
    simpa [μ, hlen] using inner_gradient_neumannCosineW1p_eq (hlen ▸ hL) n (w.val ())
  have hfin (R : ℝ) : {n : ℕ | μ n ≤ R}.Finite := by
    refine (finite_Iio (Nat.floor (Real.sqrt R * L / Real.pi) + 1)).subset fun n hn ↦ ?_
    change μ n ≤ R at hn; dsimp only [μ] at hn; simp only [mem_Iio]
    by_cases hR : R < 0
    · linarith [sq_nonneg ((n : ℝ) * Real.pi / L)]
    · push Not at hR
      have hle : (n : ℝ) * Real.pi / L ≤ Real.sqrt R := by
        have hsq : ((n : ℝ) * Real.pi / L) ^ 2 ≤ (Real.sqrt R) ^ 2 := by rwa [Real.sq_sqrt hR]
        have hnn : 0 ≤ (n : ℝ) * Real.pi / L := by positivity
        rwa [sq_le_sq, abs_of_nonneg hnn, abs_of_nonneg (Real.sqrt_nonneg R)] at hsq
      have hn_le : (n : ℝ) ≤ Real.sqrt R * L / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; exact (div_le_iff₀ hL).mp hle
      exact Nat.lt_succ_of_le (Nat.le_floor hn_le)
  exact G.schrodingerEigval_eq_of_monotone_hilbertBasis ∅ b φ μ hmono
    (fun n ↦ by simp [b]) heig hfin k

end SegmentKirchhoff

/-! ### 3. Mixed-Dirichlet spectrum of `segmentGraph L hL` (`D = {false}`) -/

section SegmentMixed

/-- Normalized 1D mixed-Dirichlet sine mode `x ↦ √(2 / L) * sin ((k + 1/2) π x / L)` on `(0, L)`. -/
noncomputable def mixedSineFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * x / L)

lemma mixedSineFun_def (L : ℝ) (k : ℕ) (x : ℝ) :
    mixedSineFun L k x = Real.sqrt (2 / L) * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * x / L) := by
  rfl

@[simp, grind =] lemma mixedSineFun_apply (L : ℝ) (k : ℕ) (x : ℝ) :
    mixedSineFun L k x = Real.sqrt (2 / L) * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * x / L) := by
  rfl

lemma mixedSineFun_zero (L : ℝ) (k : ℕ) : mixedSineFun L k 0 = 0 := by simp

private noncomputable def mixedSineDerivFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (((k : ℝ) + 1 / 2) * Real.pi / L) * Real.sqrt (2 / L) *
    Real.cos (((k : ℝ) + 1 / 2) * Real.pi * x / L)

private lemma continuous_mixedSineFun (L : ℝ) (k : ℕ) : Continuous (mixedSineFun L k) := by
  rw [show mixedSineFun L k = fun x ↦
      Real.sqrt (2 / L) * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * x / L) from rfl]; fun_prop

private lemma contDiff_mixedSineDerivFun (L : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (mixedSineDerivFun L k) :=
  contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L))

private lemma hasDerivAt_mixedSineFun (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (mixedSineFun L k) (mixedSineDerivFun L k x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1 / 2) * Real.pi * t / L)
      (((k : ℝ) + 1 / 2) * Real.pi / L) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul (((k : ℝ) + 1 / 2) * Real.pi)).div_const L
  have hcomp := ((Real.hasDerivAt_sin _).comp x harg).const_mul (Real.sqrt (2 / L))
  rw [show (fun y ↦ Real.sqrt (2 / L) *
      (Real.sin ∘ fun t ↦ ((k : ℝ) + 1 / 2) * Real.pi * t / L) y) =
      mixedSineFun L k from rfl] at hcomp
  exact hcomp.congr_deriv (by dsimp only [mixedSineDerivFun]; ring)

private lemma deriv_mixedSineDerivFun (L : ℝ) (k : ℕ) (x : ℝ) :
    deriv (mixedSineDerivFun L k) x =
      -((((k : ℝ) + 1 / 2) * Real.pi / L) ^ 2) * mixedSineFun L k x := by
  have harg : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1 / 2) * Real.pi * t / L)
      (((k : ℝ) + 1 / 2) * Real.pi / L) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul (((k : ℝ) + 1 / 2) * Real.pi)).div_const L
  have hcomp := ((Real.hasDerivAt_cos _).comp x harg).const_mul
    ((((k : ℝ) + 1 / 2) * Real.pi / L) * Real.sqrt (2 / L))
  rw [show (fun y ↦ ((((k : ℝ) + 1 / 2) * Real.pi / L) * Real.sqrt (2 / L)) *
      (Real.cos ∘ fun t ↦ ((k : ℝ) + 1 / 2) * Real.pi * t / L) y) =
      mixedSineDerivFun L k from rfl] at hcomp
  rw [hcomp.deriv, mixedSineFun_def]; ring

/-- The `k`-th 1D mixed-Dirichlet mode `mixedSineFun L k` in `W^{1,2}(0, L)` (`0 < L`). -/
noncomputable def mixedSineW1p {L : ℝ} (_hL : 0 < L) (k : ℕ) :
    TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  smoothModeW1p L (continuous_mixedSineFun L k)
    (contDiff_mixedSineDerivFun L k).continuous (hasDerivAt_mixedSineFun L k)

/-- Almost-everywhere value representative of `mixedSineW1p hL k` on `(0, L)`. -/
theorem value_mixedSineW1p_ae {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (TauCeti.W1p.value (mixedSineW1p hL k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      mixedSineFun L k :=
  value_smoothModeW1p_ae L _ _ _

/-- Continuous representative of `mixedSineW1p hL k` on `[0, L]`. -/
theorem intervalRepresentativeL_mixedSineW1p {L : ℝ} (hL : 0 < L) (k : ℕ) (t : Icc 0 L) :
    TauCeti.W1p.intervalRepresentativeL hL (mixedSineW1p hL k) t = mixedSineFun L k t.val :=
  intervalRepresentativeL_smoothModeW1p hL _ _ _ t

/-- Exact $L^2(0, L)$ orthonormality of the 1D mixed-Dirichlet sine modes `mixedSineW1p hL`. -/
theorem inner_value_mixedSineW1p {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ⟪TauCeti.W1p.value (mixedSineW1p hL m), TauCeti.W1p.value (mixedSineW1p hL n)⟫_ℝ =
      if m = n then 1 else 0 := by
  rw [L2.inner_def]; simp only [Opens.coe_mk]
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
    Real.mul_self_sqrt (div_nonneg zero_le_two hL.le)
  let g : ℝ → ℝ := fun θ ↦
    Real.sin (((m : ℝ) + 1 / 2) * θ) * Real.sin (((n : ℝ) + 1 / 2) * θ)
  have hint : ∫ x in Ioo 0 L, inner ℝ (TauCeti.W1p.value (mixedSineW1p hL m) x)
        (TauCeti.W1p.value (mixedSineW1p hL n) x) =
      (2 / L) * ∫ x in (0 : ℝ)..L, g ((Real.pi / L) * x) := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [value_mixedSineW1p_ae hL m, value_mixedSineW1p_ae hL n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, conj_trivial, mixedSineFun_def, mixedSineFun_def]
    simp only [g]
    have harg1 : ((m : ℝ) + 1 / 2) * (Real.pi / L * x) = ((m : ℝ) + 1 / 2) * Real.pi * x / L := by
      ring
    have harg2 : ((n : ℝ) + 1 / 2) * (Real.pi / L * x) = ((n : ℝ) + 1 / 2) * Real.pi * x / L := by
      ring
    rw [harg1, harg2]
    linear_combination (Real.sin (((m : ℝ) + 1 / 2) * Real.pi * x / L) *
      Real.sin (((n : ℝ) + 1 / 2) * Real.pi * x / L)) * hsq
  rw [hint, intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL.ne'),
    mul_zero, div_mul_cancel₀ Real.pi hL.ne', smul_eq_mul, integral_sin_half_mul_sin_half]
  split_ifs <;> field_simp [hL.ne', Real.pi_ne_zero]; ring

/-- **1D mixed-Dirichlet integration-by-parts identity**: for every `k : ℕ` and every
`w ∈ W^{1,2}(0, L)` vanishing at the left endpoint `0`,
`⟪(mixedSineW1p hL k)', w'⟫_{L²} = ((k + 1/2) π / L)² * ⟪mixedSineW1p hL k, w⟫_{L²}`. -/
theorem inner_gradient_mixedSineW1p_eq {L : ℝ} (hL : 0 < L) (k : ℕ)
    {w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hw0 : TauCeti.W1p.intervalRepresentativeL hL w ⟨0, left_mem_Icc.mpr hL.le⟩ = 0) :
    ⟪TauCeti.W1p.gradient (mixedSineW1p hL k), TauCeti.W1p.gradient w⟫_ℝ =
      (((k : ℝ) + 1 / 2) * Real.pi / L) ^ 2 *
        ⟪TauCeti.W1p.value (mixedSineW1p hL k), TauCeti.W1p.value w⟫_ℝ := by
  have hibp := inner_gradient_smoothModeW1p_ibp hL (continuous_mixedSineFun L k)
    (contDiff_mixedSineDerivFun L k) (hasDerivAt_mixedSineFun L k)
    (deriv_mixedSineDerivFun L k) w
  have hdL : mixedSineDerivFun L k L = 0 := by
    rw [mixedSineDerivFun, mul_div_cancel_right₀ _ hL.ne',
      show ((k : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
      Real.cos_add, Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul,
      Real.sin_nat_mul_pi, zero_sub, neg_zero, mul_zero]
  change ⟪TauCeti.W1p.gradient (mixedSineW1p hL k), TauCeti.W1p.gradient w⟫_ℝ = _ at hibp
  rw [hdL, hw0, zero_mul, mul_zero, sub_self, zero_add] at hibp
  exact hibp

/-- Complete $L^2(0, L)$ orthonormal mixed-Dirichlet sine Hilbert basis indexed by `ℕ`. -/
noncomputable def mixedSineHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ TauCeti.W1p.value (mixedSineW1p hL k))
    (by rw [orthonormal_iff_ite]; intro m n; exact inner_value_mixedSineW1p hL m n)
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hf_oc : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc 0 L)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have horth (k : ℕ) :
          ∫ y in (0 : ℝ)..L, (f : ℝ → ℝ) y * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * y / L) =
            0 := by
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [L2.inner_def] at hin
        have hmul : Real.sqrt (2 / L) * ∫ y in (0 : ℝ)..L,
            (f : ℝ → ℝ) y * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * y / L) = 0 := by
          rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul]
          refine (integral_congr_ae ((value_mixedSineW1p_ae hL k).mono fun x hx ↦ ?_)).trans hin
          rw [RCLike.inner_apply, conj_trivial, hx, mixedSineFun_def]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (Real.sqrt_ne_zero'.mpr (div_pos two_pos hL))
      have hf0 : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
        have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) :=
          isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_two_mul_add_one_eq_zero
          (hf_oc.integrable one_le_two) fun k ↦ ?_
        have harg : (fun y ↦ (f : ℝ → ℝ) y *
              Real.sin ((2 * (k : ℝ) + 1) * Real.pi * (y - 0) / (2 * (L - 0)))) =
            fun y ↦ (f : ℝ → ℝ) y * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * y / L) := by
          ext y; congr 2; ring
        rw [harg, horth k]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf0
      exact Lp.ext (hf0.trans (Lp.coeFn_zero ℝ 2 _).symm))

@[simp, grind =]
lemma mixedSineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    mixedSineHilbertBasis hL k = TauCeti.W1p.value (mixedSineW1p hL k) := by
  rw [mixedSineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Exact mixed-Dirichlet (`D = {false}`) zero-potential eigenvalues of `segmentGraph L hL`
(`L > 0`):
`(segmentGraph L hL).schrodingerEigval {false} 0 0 k = (((k : ℝ) + 1 / 2) * Real.pi / L) ^ 2`. -/
@[simp, grind =]
theorem segmentGraph_mixed_schrodingerEigval_eq (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (segmentGraph L hL).schrodingerEigval {false} 0 0 k =
      (((k : ℝ) + 1 / 2) * Real.pi / L) ^ 2 := by
  let G := segmentGraph L hL
  have hlen : G.edgeLen () = L := segmentGraph_edgeLen L hL ()
  let φ : ℕ → G.FormDomain {false} := fun n ↦
    ⟨WithLp.toLp 2 (fun _ ↦ mixedSineW1p (hlen ▸ hL) n), by
      rw [G.mem_formDomainSubmodule_iff]
      refine ⟨fun v h₁ h₂ ↦ ?_, fun v hv h ↦ ?_⟩
      · have := subsingleton_incidHalfEdge_segmentGraph L hL v
        rw [Subsingleton.elim h₁ h₂]
      · obtain rfl : v = false := Set.mem_singleton_iff.mp hv
        cases h with
        | outEdge e _ =>
            cases e
            rw [G.halfEdgeTraceL_outEdge, G.edgeH1RepMap_def]
            exact (intervalRepresentativeL_mixedSineW1p (hlen ▸ hL) n _).trans
              (mixedSineFun_zero _ n)
        | inEdge e ht => cases e; exact Bool.noConfusion ht
        | ray r _ => exact r.elim⟩
  let b : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun n ↦ FormDomain.toL2 (φ n))
      (by
        rw [orthonormal_iff_ite]; intro m n
        rw [PiLp.inner_apply, Fintype.sum_unique, FormDomain.toL2_apply, FormDomain.toL2_apply]
        exact inner_value_mixedSineW1p (hlen ▸ hL) m n)
      (by
        rw [Submodule.eq_bot_iff]; intro f hf; apply PiLp.ext; rintro ⟨⟩
        have hrepr : (mixedSineHilbertBasis (hlen ▸ hL)).repr (f ()) = 0 := by
          ext n; rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
          have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
          rwa [PiLp.inner_apply, Fintype.sum_unique, FormDomain.toL2_apply,
            ← mixedSineHilbertBasis_apply] at hin
        exact (mixedSineHilbertBasis (hlen ▸ hL)).repr.map_eq_zero_iff.mp hrepr)
  let μ : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2
  have hmono : Monotone μ := fun m n hmn ↦ by
    dsimp only [μ]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hmn]) Real.pi_nonneg)
        hL.le) 2
  have heig (n : ℕ) (w : G.FormDomain {false}) :
      G.schrodingerForm {false} 0 0 (φ n) w =
        μ n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ := by
    have hsrc : G.src () = false := rfl
    have hw0 : TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos ()) (w.val ())
        ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg ())⟩ = 0 := by
      have h0 := (G.mem_formDomainSubmodule_iff.mp w.property).2 false (Set.mem_singleton false)
        (.outEdge () hsrc)
      rwa [G.halfEdgeTraceL_outEdge, G.edgeH1RepMap_def] at h0
    rw [schrodingerForm_zero_apply, PiLp.inner_apply, Fintype.sum_unique, PiLp.inner_apply,
      Fintype.sum_unique, FormDomain.toDerivL2_apply, FormDomain.toDerivL2_apply,
      FormDomain.toL2_apply, FormDomain.toL2_apply]
    simpa [μ, hlen] using inner_gradient_mixedSineW1p_eq (hlen ▸ hL) n hw0
  have hfin (R : ℝ) : {n : ℕ | μ n ≤ R}.Finite := by
    refine (finite_Iio (Nat.floor (Real.sqrt R * L / Real.pi) + 1)).subset fun n hn ↦ ?_
    change μ n ≤ R at hn; dsimp only [μ] at hn
    simp only [mem_Iio]
    by_cases hR : R < 0
    · linarith [sq_nonneg (((n : ℝ) + 1 / 2) * Real.pi / L)]
    · push Not at hR
      have hle : ((n : ℝ) + 1 / 2) * Real.pi / L ≤ Real.sqrt R := by
        have hsq : (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2 ≤ (Real.sqrt R) ^ 2 := by
          rwa [Real.sq_sqrt hR]
        have hnn : 0 ≤ ((n : ℝ) + 1 / 2) * Real.pi / L := by positivity
        rwa [sq_le_sq, abs_of_nonneg hnn, abs_of_nonneg (Real.sqrt_nonneg R)] at hsq
      have hn_le : (n : ℝ) ≤ Real.sqrt R * L / Real.pi := by
        have h1 : (n : ℝ) + 1 / 2 ≤ Real.sqrt R * L / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]; exact (div_le_iff₀ hL).mp hle
        linarith
      exact Nat.lt_succ_of_le (Nat.le_floor hn_le)
  exact G.schrodingerEigval_eq_of_monotone_hilbertBasis {false} b φ μ hmono
    (fun n ↦ by simp [b]) heig hfin k

end SegmentMixed

end MetricGraph
