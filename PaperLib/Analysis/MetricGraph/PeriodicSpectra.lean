module

public import PaperLib.Analysis.MetricGraph.CanonicalSpectra
public import PaperLib.Analysis.MetricGraph.OrbitScattering

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Periodic Cycle Spectrum and Disconnected Two-Segment Benchmark Graph

Exact zero-potential Laplacian spectra and periodic-orbit classifications on `cycleGraph L hL`
(`L > 0`) and on `disjointTwoSegments` ($\mathcal{I}_1 \sqcup \mathcal{I}_1$), proved under
standard Lean axioms:

1. **Periodic / Kirchhoff spectrum on `cycleGraph L hL` (`D = ∅`)**: Complete orthonormal periodic
   trigonometric basis `periodicFourierHilbertBasis` on `(0, L)`, periodic weak-derivative
   integration by parts, and exact eigenvalues `(2 * π * (((k + 1) / 2 : ℕ) : ℝ) / L) ^ 2`.
2. **Disconnected two-segment graph `disjointTwoSegments` ($\mathcal{I}_1 \sqcup \mathcal{I}_1$)**:
   Disconnectedness, compactness, total length `2`, exact Kirchhoff spectrum
   `(((k / 2 : ℕ) : ℝ) * π) ^ 2`, and periodic-orbit classification `disjointTwoSegmentsOrbitEquiv`.

## Main declarations
- `MetricGraph.periodicFourierFun`, `MetricGraph.periodicFourierW1p`,
  `MetricGraph.inner_value_periodicFourierW1p`, `MetricGraph.inner_gradient_periodicFourierW1p_eq`,
  `MetricGraph.periodicFourierHilbertBasis`, `MetricGraph.cycleGraph_kirchhoff_schrodingerEigval_eq`
- `MetricGraph.disjointTwoSegments`, `MetricGraph.not_isConnected_disjointTwoSegments`,
  `MetricGraph.isCompactGraph_disjointTwoSegments`, `MetricGraph.totalLen_disjointTwoSegments`,
  `MetricGraph.disjointTwoSegments_kirchhoff_schrodingerEigval_eq`,
  `MetricGraph.disjointTwoSegmentsOrbit`, `MetricGraph.disjointTwoSegmentsOrbitEquiv`,
  `MetricGraph.orbitLength_disjointTwoSegmentsOrbit`,
  `MetricGraph.primLength_disjointTwoSegmentsOrbit`,
  `MetricGraph.scatteringWeight_disjointTwoSegmentsOrbit`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section
namespace MetricGraph
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainPeriodicSpectra {V BEdge : Type*}
    [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainPeriodicSpectra {V BEdge : Type*}
    [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

/-! ### 1. Periodic trigonometric basis and Kirchhoff spectrum of `cycleGraph L hL` -/
section CycleKirchhoffSpectrum

private lemma ae_eq_zero_of_forall_periodic_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (h0 : ∫ x in (0 : ℝ)..L, f x = 0)
    (hcos : ∀ m : ℕ, 0 < m →
      ∫ x in (0 : ℝ)..L, f x * Real.cos (2 * Real.pi * (m : ℝ) * x / L) = 0)
    (hsin : ∀ m : ℕ, 0 < m →
      ∫ x in (0 : ℝ)..L, f x * Real.sin (2 * Real.pi * (m : ℝ) * x / L) = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := isFiniteMeasure_restrict.2 (by simp)
  have hfi : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hf.integrable one_le_two)
  have hcosZ (n : ℤ) : ∫ x in (0 : ℝ)..L, f x * Real.cos (2 * Real.pi * (n : ℝ) * x / L) = 0 := by
    rcases n with (_ | m) | m
    · simpa using h0
    · exact hcos (m + 1) m.succ_pos
    · rw [show (fun x ↦ f x * Real.cos (2 * Real.pi * ((Int.negSucc m : ℤ) : ℝ) * x / L)) =
          fun x ↦ f x * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x / L) from by
        ext x; rw [show 2 * Real.pi * ((Int.negSucc m : ℤ) : ℝ) * x / L =
          -(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x / L) by push_cast; ring, Real.cos_neg]]
      exact hcos (m + 1) m.succ_pos
  have hsinZ (n : ℤ) : ∫ x in (0 : ℝ)..L, f x * Real.sin (2 * Real.pi * (n : ℝ) * x / L) = 0 := by
    rcases n with (_ | m) | m
    · simp
    · exact hsin (m + 1) m.succ_pos
    · rw [show (fun x ↦ f x * Real.sin (2 * Real.pi * ((Int.negSucc m : ℤ) : ℝ) * x / L)) =
          fun x ↦ -(f x * Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x / L)) from by
        ext x; rw [show 2 * Real.pi * ((Int.negSucc m : ℤ) : ℝ) * x / L =
          -(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x / L) by push_cast; ring, Real.sin_neg]; ring,
        intervalIntegral.integral_neg, hsin (m + 1) m.succ_pos, neg_zero]
  have hfc (n : ℤ) : AddCircle.fourierCoeffOn hL (fun x ↦ (f x : ℂ)) n = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]; simp only [smul_eq_mul]
    let θ : ℝ → ℝ := fun x ↦ 2 * Real.pi * (n : ℝ) * x / L
    have hθ_cont : Continuous θ := by dsimp only [θ]; fun_prop
    have hpt (x : ℝ) : AddCircle.fourier (-n) (x : AddCircle (L - 0)) * (f x : ℂ) =
        ((f x * Real.cos (θ x) : ℝ) : ℂ) - Complex.I * ((f x * Real.sin (θ x) : ℝ) : ℂ) := by
      rw [AddCircle.fourier_coe_apply, show 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(L - 0) =
        ((-θ x : ℝ) : ℂ) * Complex.I from by simp only [θ, sub_zero]; push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul]; ring
    simp_rw [hpt]
    have hc_re : IntervalIntegrable (fun x ↦ f x * Real.cos (θ x)) volume 0 L :=
      hfi.mul_continuousOn (Real.continuous_cos.comp hθ_cont).continuousOn
    have hs_re : IntervalIntegrable (fun x ↦ f x * Real.sin (θ x)) volume 0 L :=
      hfi.mul_continuousOn (Real.continuous_sin.comp hθ_cont).continuousOn
    have hc_int : IntervalIntegrable (fun x ↦ ((f x * Real.cos (θ x) : ℝ) : ℂ)) volume 0 L :=
      ⟨hc_re.1.ofReal, hc_re.2.ofReal⟩
    have hs_int : IntervalIntegrable
        (fun x ↦ Complex.I * ((f x * Real.sin (θ x) : ℝ) : ℂ)) volume 0 L :=
      IntervalIntegrable.const_mul ⟨hs_re.1.ofReal, hs_re.2.ofReal⟩ Complex.I
    rw [intervalIntegral.integral_sub hc_int hs_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hcosZ n, hsinZ n]; simp
  filter_upwards [IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hL
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 hfi).ofReal hfc] with x hx
  exact Complex.ofReal_eq_zero.mp hx

private lemma nat_zero_or_odd_or_even_pos (k : ℕ) :
    k = 0 ∨ (∃ m : ℕ, k = 2 * m + 1) ∨ (∃ m : ℕ, k = 2 * m + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · exact Or.inl rfl
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rcases j with _ | m; · omega
    · exact Or.inr (Or.inr ⟨m, by omega⟩)
  · exact Or.inr (Or.inl ⟨j, rfl⟩)

/-- Normalized 1D periodic Fourier mode on `(0, L)`: `1 / √L` for `k = 0`,
`√(2 / L) * cos (2 π m x / L)` for odd `k = 2m - 1`, and `√(2 / L) * sin (2 π m x / L)` for
positive even `k = 2m`, where `m = (k + 1) / 2`. -/
noncomputable def periodicFourierFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 / Real.sqrt L
  else if k % 2 = 1 then
    Real.sqrt (2 / L) * Real.cos (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) * x / L)
  else Real.sqrt (2 / L) * Real.sin (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) * x / L)

lemma periodicFourierFun_def (L : ℝ) (k : ℕ) (x : ℝ) : periodicFourierFun L k x =
    if k = 0 then 1 / Real.sqrt L
    else if k % 2 = 1 then
      Real.sqrt (2 / L) * Real.cos (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) * x / L)
    else Real.sqrt (2 / L) * Real.sin (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) * x / L) := by rfl

@[simp, grind =] lemma periodicFourierFun_zero_index (L : ℝ) (x : ℝ) :
    periodicFourierFun L 0 x = 1 / Real.sqrt L := by rfl

lemma periodicFourierFun_two_mul_add_one (L : ℝ) (m : ℕ) (x : ℝ) :
    periodicFourierFun L (2 * m + 1) x =
      Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x / L) := by
  have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [periodicFourierFun_def, ite_eq_right_iff.mpr (by omega : 2 * m + 1 ≠ 0).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (2 * m + 1) % 2 = 1) h, h3]

lemma periodicFourierFun_two_mul_add_two (L : ℝ) (m : ℕ) (x : ℝ) :
    periodicFourierFun L (2 * m + 2) x =
      Real.sqrt (2 / L) * Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x / L) := by
  have h3 : (2 * m + 2 + 1) / 2 = m + 1 := by omega
  rw [periodicFourierFun_def, ite_eq_right_iff.mpr (by omega : 2 * m + 2 ≠ 0).elim,
    ite_eq_right_iff.mpr (by omega : (2 * m + 2) % 2 ≠ 1).elim, h3]

private lemma periodicFourierFun_two_mul_add_one_eq_neumann (L : ℝ) (m : ℕ) (x : ℝ) :
    periodicFourierFun L (2 * m + 1) x = neumannCosineFun L (2 * (m + 1)) x := by
  rw [periodicFourierFun_two_mul_add_one, neumannCosineFun_of_ne_zero L (by omega)]
  congr 2; push_cast; ring

private def evenModePNat (m : ℕ) : ℕ+ := ⟨2 * (m + 1), by omega⟩

private lemma periodicFourierFun_two_mul_add_two_eq_dirichlet (L : ℝ) (m : ℕ) (x : ℝ) :
    periodicFourierFun L (2 * m + 2) x = dirichletSineFun L (evenModePNat m) x := by
  rw [periodicFourierFun_two_mul_add_two, dirichletSineFun_def]
  simp only [evenModePNat, PNat.mk_coe]; congr 2; push_cast; ring

private lemma periodicFourierFun_end_eq_zero_at {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    periodicFourierFun L k L = periodicFourierFun L k 0 := by
  rcases nat_zero_or_odd_or_even_pos k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rfl
  · rw [periodicFourierFun_two_mul_add_one, periodicFourierFun_two_mul_add_one,
      mul_div_cancel_right₀ _ hL, show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]; simp
  · rw [periodicFourierFun_two_mul_add_two, periodicFourierFun_two_mul_add_two,
      mul_div_cancel_right₀ _ hL, show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) =
        ((2 * (m + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]; simp

/-- The `k`-th 1D periodic Fourier mode `periodicFourierFun L k` in `W^{1,2}(0, L)` (`0 < L`). -/
noncomputable def periodicFourierW1p {L : ℝ} (hL : 0 < L) (k : ℕ) :
    TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  if hk : k = 0 then neumannCosineW1p hL 0
  else if k % 2 = 1 then neumannCosineW1p hL (2 * ((k + 1) / 2))
  else dirichletSineW1p hL (⟨2 * ((k + 1) / 2), by omega⟩ : ℕ+)

private lemma periodicFourierW1p_zero {L : ℝ} (hL : 0 < L) :
    periodicFourierW1p hL 0 = neumannCosineW1p hL 0 := by simp [periodicFourierW1p]

private lemma periodicFourierW1p_two_mul_add_one {L : ℝ} (hL : 0 < L) (m : ℕ) :
    periodicFourierW1p hL (2 * m + 1) = neumannCosineW1p hL (2 * (m + 1)) := by
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  simp [periodicFourierW1p, h2, h3]

private lemma periodicFourierW1p_two_mul_add_two {L : ℝ} (hL : 0 < L) (m : ℕ) :
    periodicFourierW1p hL (2 * m + 2) = dirichletSineW1p hL (evenModePNat m) := by
  have h3 : (2 * m + 2 + 1) / 2 = m + 1 := by omega
  simp [periodicFourierW1p, h3, evenModePNat]

/-- Almost-everywhere value representative of `periodicFourierW1p hL k` on `(0, L)`. -/
theorem value_periodicFourierW1p_ae {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (TauCeti.W1p.value (periodicFourierW1p hL k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      periodicFourierFun L k := by
  rcases nat_zero_or_odd_or_even_pos k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [periodicFourierW1p_zero]
    exact (value_neumannCosineW1p_ae hL 0).trans (Filter.Eventually.of_forall fun _ ↦ by simp)
  · rw [periodicFourierW1p_two_mul_add_one]
    exact (value_neumannCosineW1p_ae hL _).trans (Filter.Eventually.of_forall fun x ↦
      (periodicFourierFun_two_mul_add_one_eq_neumann L m x).symm)
  · rw [periodicFourierW1p_two_mul_add_two]
    exact (value_dirichletSineW1p_ae hL _).trans (Filter.Eventually.of_forall fun x ↦
      (periodicFourierFun_two_mul_add_two_eq_dirichlet L m x).symm)

/-- Continuous representative of `periodicFourierW1p hL k` on `[0, L]`. -/
theorem intervalRepresentativeL_periodicFourierW1p {L : ℝ} (hL : 0 < L) (k : ℕ) (t : Icc 0 L) :
    TauCeti.W1p.intervalRepresentativeL hL (periodicFourierW1p hL k) t =
      periodicFourierFun L k t.val := by
  rcases nat_zero_or_odd_or_even_pos k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [periodicFourierW1p_zero, intervalRepresentativeL_neumannCosineW1p]; simp
  · rw [periodicFourierW1p_two_mul_add_one, intervalRepresentativeL_neumannCosineW1p,
      periodicFourierFun_two_mul_add_one_eq_neumann]
  · rw [periodicFourierW1p_two_mul_add_two, intervalRepresentativeL_dirichletSineW1p,
      periodicFourierFun_two_mul_add_two_eq_dirichlet]

private lemma integral_sin_two_mul_int_mul_pi (r : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((2 * (r : ℝ)) * θ) = 0 := by
  by_cases hr : r = 0; · simp [hr]
  have hc : 2 * (r : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hr)
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc, mul_zero, smul_eq_mul, integral_sin,
    Real.cos_zero, show 2 * (r : ℝ) * Real.pi = (r : ℝ) * (2 * Real.pi) by ring,
    Real.cos_int_mul_two_pi, sub_self, mul_zero]

private lemma integral_cos_mul_sin_periodic {L : ℝ} (hL : 0 < L) (a b : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * (a : ℝ) * x / L) *
      Real.sin (2 * Real.pi * ((b + 1 : ℕ) : ℝ) * x / L) = 0 := by
  let g : ℝ → ℝ := fun θ ↦ Real.cos ((2 * (a : ℝ)) * θ) * Real.sin ((2 * ((b + 1 : ℕ) : ℝ)) * θ)
  have hsub : (fun x : ℝ ↦ Real.cos (2 * Real.pi * (a : ℝ) * x / L) *
      Real.sin (2 * Real.pi * ((b + 1 : ℕ) : ℝ) * x / L)) = fun x ↦ g ((Real.pi / L) * x) := by
    ext x; simp only [g]; congr 2 <;> ring
  have hg_int : ∫ θ in (0 : ℝ)..Real.pi, g θ = 0 := by
    have hprod (θ : ℝ) : g θ = Real.sin ((2 * (((b + 1 : ℕ) + a : ℤ) : ℝ)) * θ) / 2 +
        Real.sin ((2 * (((b + 1 : ℕ) - a : ℤ) : ℝ)) * θ) / 2 := by
      simp only [g]; push_cast
      rw [show 2 * ((b : ℝ) + 1 + a) * θ = 2 * ((b : ℝ) + 1) * θ + 2 * (a : ℝ) * θ by ring,
        show 2 * ((b : ℝ) + 1 - a) * θ = 2 * ((b : ℝ) + 1) * θ - 2 * (a : ℝ) * θ by ring,
        Real.sin_add, Real.sin_sub]; ring
    simp only [hprod]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      integral_sin_two_mul_int_mul_pi, integral_sin_two_mul_int_mul_pi]; ring
  rw [hsub, intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL.ne'),
    mul_zero, div_mul_cancel₀ Real.pi hL.ne', hg_int, smul_zero]

/-- Exact $L^2(0, L)$ orthonormality of the 1D periodic Fourier modes `periodicFourierW1p hL`. -/
theorem inner_value_periodicFourierW1p {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ⟪TauCeti.W1p.value (periodicFourierW1p hL j), TauCeti.W1p.value (periodicFourierW1p hL k)⟫_ℝ =
      if j = k then 1 else 0 := by
  have hneum_even (a b : ℕ) :
      ⟪TauCeti.W1p.value (neumannCosineW1p hL (2 * a)),
        TauCeti.W1p.value (periodicFourierW1p hL (2 * b + 2))⟫_ℝ = 0 := by
    let c : ℝ := if a = 0 then 1 / Real.sqrt L else Real.sqrt (2 / L)
    have h0 := integral_cos_mul_sin_periodic hL a b
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h0
    have hmul : (c * Real.sqrt (2 / L)) * ∫ x in Ioo 0 L,
        Real.cos (2 * Real.pi * (a : ℝ) * x / L) *
          Real.sin (2 * Real.pi * ((b + 1 : ℕ) : ℝ) * x / L) = 0 := by rw [h0, mul_zero]
    rw [← integral_const_mul] at hmul; rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans hmul
    filter_upwards [value_neumannCosineW1p_ae hL (2 * a),
      value_periodicFourierW1p_ae hL (2 * b + 2)] with x hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, conj_trivial, periodicFourierFun_two_mul_add_two]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [show 2 * Real.pi * ((0 : ℕ) : ℝ) * x / L = 0 by simp, Real.cos_zero]
      simp only [c, ↓reduceIte, mul_zero, neumannCosineFun_zero_index]; ring
    · rw [neumannCosineFun_of_ne_zero L (by omega),
        show ((2 * a : ℕ) : ℝ) * Real.pi * x / L = 2 * Real.pi * (a : ℝ) * x / L by
          push_cast; ring]; simp only [c, ite_eq_right_iff.mpr ha.ne'.elim]; ring
  rcases nat_zero_or_odd_or_even_pos j with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases nat_zero_or_odd_or_even_pos k with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [periodicFourierW1p_zero, inner_value_neumannCosineW1p]
  · rw [periodicFourierW1p_zero, periodicFourierW1p_two_mul_add_one, inner_value_neumannCosineW1p]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right_iff.mpr (by omega : ¬ 0 = 2 * n + 2).elim, periodicFourierW1p_zero]
    exact hneum_even 0 n
  · rw [periodicFourierW1p_two_mul_add_one, periodicFourierW1p_zero, inner_value_neumannCosineW1p]
    exact if_congr (by omega) rfl rfl
  · rw [periodicFourierW1p_two_mul_add_one, periodicFourierW1p_two_mul_add_one,
      inner_value_neumannCosineW1p]; exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right_iff.mpr (by omega : ¬ 2 * m + 1 = 2 * n + 2).elim,
      periodicFourierW1p_two_mul_add_one]; exact hneum_even (m + 1) n
  · rw [real_inner_comm, ite_eq_right_iff.mpr (by omega : ¬ 2 * m + 2 = 0).elim,
      periodicFourierW1p_zero]; exact hneum_even 0 m
  · rw [real_inner_comm, ite_eq_right_iff.mpr (by omega : ¬ 2 * m + 2 = 2 * n + 1).elim,
      periodicFourierW1p_two_mul_add_one]; exact hneum_even (n + 1) m
  · rw [periodicFourierW1p_two_mul_add_two, periodicFourierW1p_two_mul_add_two,
      inner_value_dirichletSineW1p]
    exact if_congr (by rw [← PNat.coe_inj]; simp only [evenModePNat, PNat.mk_coe]; omega) rfl rfl

/-- **1D periodic weak-derivative integration-by-parts identity**: for every `k : ℕ` and every
`w ∈ W^{1,2}(0, L)` with matching endpoint traces `w̃(0) = w̃(L)`, the weak-gradient pairing equals
`(2 π ((k + 1) / 2) / L) ^ 2` times the $L^2$ inner product. -/
theorem inner_gradient_periodicFourierW1p_eq {L : ℝ} (hL : 0 < L) (k : ℕ)
    {w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hw : TauCeti.W1p.intervalRepresentativeL hL w ⟨0, left_mem_Icc.mpr hL.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hL w ⟨L, right_mem_Icc.mpr hL.le⟩) :
    ⟪TauCeti.W1p.gradient (periodicFourierW1p hL k), TauCeti.W1p.gradient w⟫_ℝ =
      (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) / L) ^ 2 *
        ⟪TauCeti.W1p.value (periodicFourierW1p hL k), TauCeti.W1p.value w⟫_ℝ := by
  rcases nat_zero_or_odd_or_even_pos k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa [periodicFourierW1p_zero] using inner_gradient_neumannCosineW1p_eq hL 0 w
  · have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [periodicFourierW1p_two_mul_add_one, h3, inner_gradient_neumannCosineW1p_eq]
    congr 1; push_cast; ring
  · have h3 : (2 * m + 2 + 1) / 2 = m + 1 := by omega
    rw [periodicFourierW1p_two_mul_add_two, h3]
    have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
    let n : ℕ+ := evenModePNat m
    let φ' : ℝ → ℝ := fun x ↦ ((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L) *
      Real.cos ((n : ℝ) * Real.pi * x / L)
    have hcd : ContDiff ℝ 1 φ' :=
      contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L))
    have hderiv2 (x : ℝ) :
        deriv φ' x = -(((n : ℝ) * Real.pi / L) ^ 2) * dirichletSineFun L n x := by
      have harg : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * t / L)
          ((n : ℝ) * Real.pi / L) x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)).div_const L
      have hcomp := ((Real.hasDerivAt_cos _).comp x harg).const_mul
        (((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L))
      rw [show (fun y ↦ (((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L)) *
          (Real.cos ∘ fun t : ℝ ↦ (n : ℝ) * Real.pi * t / L) y) = φ' from rfl] at hcomp
      rw [hcomp.deriv, dirichletSineFun_def]; ring
    let v : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL w (projIcc 0 L hL.le t)
    have hv : ContinuousOn v (Icc 0 L) :=
      ((TauCeti.W1p.intervalRepresentativeL hL w).continuous.comp continuous_projIcc).continuousOn
    have hae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] v :=
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL w
    have hibp := (by simpa using (TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1 :
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
          (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) 1).integral_deriv_smul_eq_sub
      ((Lp.memLp (TauCeti.W1p.gradient w)).integrable one_le_two) hv hae hL.le hcd
    have hvL_eq : v L = v 0 := by simp only [v, projIcc_left, projIcc_right]; exact hw.symm
    have hφ'L_eq : φ' L = φ' 0 := by
      simp only [φ', n, evenModePNat, PNat.mk_coe, mul_div_cancel_right₀ _ hL.ne', mul_zero,
        zero_div, Real.cos_zero,
        show ((2 * (m + 1) : ℕ) : ℝ) * Real.pi = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        Real.cos_nat_mul_two_pi]
    have hlhs : ∫ t in (0 : ℝ)..L, deriv φ' t • v t =
        -(((n : ℝ) * Real.pi / L) ^ 2) *
          ⟪TauCeti.W1p.value (dirichletSineW1p hL n), TauCeti.W1p.value w⟫_ℝ := by
      rw [L2.inner_def]; simp only [Opens.coe_mk]
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [value_dirichletSineW1p_ae hL n, hae] with t ht_u ht_v
      rw [hderiv2 t, smul_eq_mul, ht_u, ht_v, RCLike.inner_apply, conj_trivial]; ring
    have hrhs : ∫ t in (0 : ℝ)..L, φ' t • (TauCeti.W1p.gradient w : ℝ → ℝ) t =
        ⟪TauCeti.W1p.gradient (dirichletSineW1p hL n), TauCeti.W1p.gradient w⟫_ℝ := by
      rw [L2.inner_def]; simp only [Opens.coe_mk]
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [gradient_dirichletSineW1p_ae hL n] with t ht_du
      rw [ht_du, smul_eq_mul, RCLike.inner_apply, conj_trivial]; dsimp only [φ']; ring
    rw [hvL_eq, hφ'L_eq, sub_self, hlhs, hrhs] at hibp
    have hfreq : (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 = ((n : ℝ) * Real.pi / L) ^ 2 := by
      simp only [n, evenModePNat, PNat.mk_coe]; push_cast; ring
    rw [hfreq]; linarith

/-- Complete $L^2(0, L)$ orthonormal periodic trigonometric Hilbert basis indexed by `ℕ`. -/
noncomputable def periodicFourierHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ TauCeti.W1p.value (periodicFourierW1p hL k))
    (by rw [orthonormal_iff_ite]; intro j k; exact inner_value_periodicFourierW1p hL j k)
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hf_oc : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc 0 L)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have horth (k : ℕ) : ∫ x in (0 : ℝ)..L, periodicFourierFun L k x * (f : ℝ → ℝ) x = 0 := by
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [L2.inner_def] at hin
        rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
        refine (integral_congr_ae
          ((value_periodicFourierW1p_ae hL k).mono fun x hx ↦ ?_)).trans hin
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      have h0 : ∫ x in (0 : ℝ)..L, (f : ℝ → ℝ) x = 0 := by
        have h := horth 0; simp only [periodicFourierFun_zero_index,
          intervalIntegral.integral_const_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hL))
      have hne_sqrt : Real.sqrt (2 / L) ≠ 0 := Real.sqrt_ne_zero'.mpr (div_pos two_pos hL)
      have htrig (m : ℕ) (hm : 0 < m) :
          (∫ x in (0 : ℝ)..L, (f : ℝ → ℝ) x * Real.cos (2 * Real.pi * (m : ℝ) * x / L) = 0) ∧
          (∫ x in (0 : ℝ)..L, (f : ℝ → ℝ) x * Real.sin (2 * Real.pi * (m : ℝ) * x / L) = 0) := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
        have hc := horth (2 * j + 1); simp only [periodicFourierFun_two_mul_add_one] at hc
        have hs := horth (2 * j + 2); simp only [periodicFourierFun_two_mul_add_two] at hs
        rw [show (fun x ↦ Real.sqrt (2 / L) *
            Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x / L) * (f : ℝ → ℝ) x) = fun x ↦
            Real.sqrt (2 / L) * ((f : ℝ → ℝ) x *
              Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x / L)) by ext x; ring,
          intervalIntegral.integral_const_mul] at hc
        rw [show (fun x ↦ Real.sqrt (2 / L) *
            Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x / L) * (f : ℝ → ℝ) x) = fun x ↦
            Real.sqrt (2 / L) * ((f : ℝ → ℝ) x *
              Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x / L)) by ext x; ring,
          intervalIntegral.integral_const_mul] at hs
        exact ⟨(mul_eq_zero.mp hc).resolve_left hne_sqrt,
          (mul_eq_zero.mp hs).resolve_left hne_sqrt⟩
      have hf0 := ae_eq_zero_of_forall_periodic_integral hL hf_oc h0
        (fun m hm ↦ (htrig m hm).1) (fun m hm ↦ (htrig m hm).2)
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf0
      exact Lp.ext (hf0.trans (Lp.coeFn_zero ℝ 2 _).symm))

@[simp, grind =] lemma periodicFourierHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    periodicFourierHilbertBasis hL k = TauCeti.W1p.value (periodicFourierW1p hL k) := by
  rw [periodicFourierHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Exact Kirchhoff (`D = ∅`) zero-potential eigenvalues of `cycleGraph L hL` (`L > 0`):
`(cycleGraph L hL).schrodingerEigval ∅ 0 0 k = (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) / L) ^ 2`. -/
@[simp, grind =] theorem cycleGraph_kirchhoff_schrodingerEigval_eq (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (cycleGraph L hL).schrodingerEigval ∅ 0 0 k =
      (2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) / L) ^ 2 := by
  let G := cycleGraph L hL
  have hlen : G.edgeLen 0 = L := cycleGraph_edgeLen L hL 0
  let φ : ℕ → G.FormDomain ∅ := fun n ↦
    ⟨WithLp.toLp 2 (fun e ↦ periodicFourierW1p (G.edgeLen_pos e) n), by
      rw [G.mem_formDomainSubmodule_iff]; refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
      have htr (h : G.IncidHalfEdge v) : G.halfEdgeTraceL h
          (WithLp.toLp 2 fun e ↦ periodicFourierW1p (G.edgeLen_pos e) n) =
          periodicFourierFun L n 0 := by
        cases h with
        | outEdge e _ =>
            obtain rfl : e = 0 := Subsingleton.elim e 0
            rw [G.halfEdgeTraceL_outEdge, G.edgeH1RepMap_def]
            exact (intervalRepresentativeL_periodicFourierW1p (G.edgeLen_pos 0) n _).trans
              (by change periodicFourierFun (G.edgeLen 0) n 0 = _; rw [hlen])
        | inEdge e _ =>
            obtain rfl : e = 0 := Subsingleton.elim e 0
            rw [G.halfEdgeTraceL_inEdge, G.edgeH1RepMap_def]
            exact (intervalRepresentativeL_periodicFourierW1p (G.edgeLen_pos 0) n _).trans
              (by change periodicFourierFun (G.edgeLen 0) n (G.edgeLen 0) = _;
                  rw [hlen, periodicFourierFun_end_eq_zero_at hL.ne' n])
        | ray r _ => exact r.elim
      rw [htr h₁, htr h₂]⟩
  let b : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun n ↦ FormDomain.toL2 (φ n))
      (by rw [orthonormal_iff_ite]; intro j n
          rw [PiLp.inner_apply, Fintype.sum_unique, FormDomain.toL2_apply, FormDomain.toL2_apply]
          exact inner_value_periodicFourierW1p (G.edgeLen_pos (default : Fin 1)) j n)
      (by rw [Submodule.eq_bot_iff]; intro f hf; apply PiLp.ext; intro e
          obtain rfl : e = 0 := Subsingleton.elim e 0
          have hrepr : (periodicFourierHilbertBasis (G.edgeLen_pos 0)).repr (f 0) = 0 := by
            ext n; rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
            have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
            have hdef : (default : Fin 1) = 0 := rfl
            rwa [PiLp.inner_apply, Fintype.sum_unique, hdef, FormDomain.toL2_apply,
              ← periodicFourierHilbertBasis_apply] at hin
          exact (periodicFourierHilbertBasis (G.edgeLen_pos 0)).repr.map_eq_zero_iff.mp hrepr)
  let μ : ℕ → ℝ := fun n ↦ (2 * Real.pi * (((n + 1) / 2 : ℕ) : ℝ) / L) ^ 2
  have hmono : Monotone μ := fun m n hmn ↦ pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right hmn 1))) (by positivity))
      hL.le) 2
  have heig (n : ℕ) (w : G.FormDomain ∅) :
      G.schrodingerForm ∅ 0 0 (φ n) w = μ n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ := by
    have hw_per : TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos 0) (w.val 0)
          ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg 0)⟩ =
        TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos 0) (w.val 0)
          ⟨G.edgeLen 0, right_mem_Icc.mpr (G.edgeLen_nonneg 0)⟩ := by
      have h := (G.mem_formDomainSubmodule_iff.mp w.property).1 () (.outEdge 0 rfl) (.inEdge 0 rfl)
      rwa [G.halfEdgeTraceL_outEdge, G.halfEdgeTraceL_inEdge, G.edgeH1RepMap_def] at h
    have hdef : (default : Fin 1) = 0 := rfl
    rw [schrodingerForm_zero_apply, PiLp.inner_apply, Fintype.sum_unique, PiLp.inner_apply,
      Fintype.sum_unique, hdef, FormDomain.toDerivL2_apply, FormDomain.toDerivL2_apply,
      FormDomain.toL2_apply, FormDomain.toL2_apply]
    simpa [μ, hlen] using inner_gradient_periodicFourierW1p_eq (G.edgeLen_pos 0) n hw_per
  have hfin (R : ℝ) : {n : ℕ | μ n ≤ R}.Finite := by
    refine (finite_Iio (2 * (Nat.floor (Real.sqrt R * L / (2 * Real.pi)) + 1))).subset fun n hn ↦ ?_
    change μ n ≤ R at hn; dsimp only [μ] at hn; simp only [mem_Iio]
    by_cases hR : R < 0; · linarith [sq_nonneg (2 * Real.pi * (((n + 1) / 2 : ℕ) : ℝ) / L)]
    push Not at hR
    have hsq : (2 * Real.pi * (((n + 1) / 2 : ℕ) : ℝ) / L) ^ 2 ≤ (Real.sqrt R) ^ 2 := by
      rwa [Real.sq_sqrt hR]
    have hle : 2 * Real.pi * (((n + 1) / 2 : ℕ) : ℝ) / L ≤ Real.sqrt R := by
      rwa [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg R)] at hsq
    have hm_le : (((n + 1) / 2 : ℕ) : ℝ) ≤ Real.sqrt R * L / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm]; exact (div_le_iff₀ hL).mp hle
    have := Nat.le_floor hm_le; omega
  exact G.schrodingerEigval_eq_of_monotone_hilbertBasis ∅ b φ μ hmono
    (fun n ↦ by simp [b]) heig hfin k

end CycleKirchhoffSpectrum

/-! ### 2. Disconnected two-segment benchmark graph `disjointTwoSegments` (`I₁ ⊔ I₁`) -/
section DisjointTwoSegments

/-- The disconnected two-segment benchmark graph $\mathcal{I}_1 \sqcup \mathcal{I}_1$ on four
vertices `Bool × Bool` with two unit-length bounded edges `b : Bool` joining `(b, false)` to
`(b, true)`. -/
def disjointTwoSegments : MetricGraph (Bool × Bool) Bool Empty :=
  ofEdgeLen (fun b ↦ (b, false)) (fun b ↦ (b, true)) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim

lemma disjointTwoSegments_def : disjointTwoSegments =
    ofEdgeLen (fun b ↦ (b, false)) (fun b ↦ (b, true)) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      Empty.elim := by rfl

@[simp, grind =] lemma disjointTwoSegments_src (b : Bool) :
    disjointTwoSegments.src b = (b, false) := by rfl

@[simp, grind =] lemma disjointTwoSegments_tgt (b : Bool) :
    disjointTwoSegments.tgt b = (b, true) := by rfl

@[simp, grind =] lemma disjointTwoSegments_edgeLen (b : Bool) :
    disjointTwoSegments.edgeLen b = 1 := by rfl

private lemma walk_fst_eq_disjointTwoSegments {u v : Bool × Bool}
    (p : disjointTwoSegments.Walk u v) : u.1 = v.1 := by
  induction p with
  | nil _ => rfl
  | consFwd _ hs ht _ ih =>
      exact (congrArg Prod.fst hs).symm.trans ((congrArg Prod.fst ht).trans ih)
  | consBwd _ ht hs _ ih =>
      exact (congrArg Prod.fst ht).symm.trans ((congrArg Prod.fst hs).trans ih)

/-- `disjointTwoSegments` is disconnected. -/
theorem not_isConnected_disjointTwoSegments : ¬ disjointTwoSegments.IsConnected := fun h ↦ by
  obtain ⟨p⟩ := h.isPreconnected (false, false) (true, false)
  exact Bool.false_ne_true (walk_fst_eq_disjointTwoSegments p)

/-- `disjointTwoSegments` is combinatorially compact (`Finite Bool` and `IsEmpty Empty`). -/
theorem isCompactGraph_disjointTwoSegments : disjointTwoSegments.IsCompactGraph := by
  rw [isCompactGraph_iff]; exact ⟨inferInstance, inferInstance⟩

/-- Total metric length of `disjointTwoSegments` equals `2`. -/
@[simp, grind =] theorem totalLen_disjointTwoSegments : disjointTwoSegments.totalLen = 2 := by
  rw [totalLen_def, Fintype.sum_bool, disjointTwoSegments_edgeLen, disjointTwoSegments_edgeLen]
  norm_num

/-- Every vertex of `disjointTwoSegments` has combinatorial degree `1`. -/
@[simp, grind =] theorem disjointTwoSegments_vertexDegree (v : Bool × Bool) :
    disjointTwoSegments.vertexDegree v = 1 := by
  rw [vertexDegree_eq_card_filter_add]; rcases v with ⟨b, c⟩; cases b <;> cases c <;> decide

private lemma subsingleton_incidHalfEdge_disjointTwoSegments (v : Bool × Bool) :
    Subsingleton (disjointTwoSegments.IncidHalfEdge v) :=
  ⟨fun h₁ h₂ ↦ by
    cases h₁ with
    | outEdge e₁ hs₁ =>
      cases h₂ with
      | outEdge e₂ hs₂ => obtain rfl : e₁ = e₂ := congrArg Prod.fst (hs₁.trans hs₂.symm); rfl
      | inEdge _ ht₂ => exact absurd (congrArg Prod.snd (hs₁.trans ht₂.symm)) Bool.false_ne_true
      | ray r _ => exact r.elim
    | inEdge e₁ ht₁ =>
      cases h₂ with
      | outEdge _ hs₂ => exact absurd (congrArg Prod.snd (hs₂.trans ht₁.symm)) Bool.false_ne_true
      | inEdge e₂ ht₂ => obtain rfl : e₁ = e₂ := congrArg Prod.fst (ht₁.trans ht₂.symm); rfl
      | ray r _ => exact r.elim
    | ray r _ => exact r.elim⟩

/-- Exact Kirchhoff (`D = ∅`) zero-potential eigenvalues of `disjointTwoSegments`:
`disjointTwoSegments.schrodingerEigval ∅ 0 0 k = (((k / 2 : ℕ) : ℝ) * Real.pi) ^ 2`. -/
@[simp, grind =] theorem disjointTwoSegments_kirchhoff_schrodingerEigval_eq (k : ℕ) :
    disjointTwoSegments.schrodingerEigval ∅ 0 0 k = (((k / 2 : ℕ) : ℝ) * Real.pi) ^ 2 := by
  let G := disjointTwoSegments
  let edgeOf : ℕ → Bool := fun n ↦ decide (n % 2 = 1)
  let φ : ℕ → G.FormDomain ∅ := fun n ↦
    ⟨PiLp.single 2 (edgeOf n) (neumannCosineW1p (G.edgeLen_pos (edgeOf n)) (n / 2)), by
      rw [G.mem_formDomainSubmodule_iff]; refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
      have := subsingleton_incidHalfEdge_disjointTwoSegments v; rw [Subsingleton.elim h₁ h₂]⟩
  have htoL2 (n : ℕ) (b : Bool) : FormDomain.toL2 (φ n) b =
      if b = edgeOf n then TauCeti.W1p.value (neumannCosineW1p (G.edgeLen_pos b) (n / 2))
      else 0 := by
    rw [FormDomain.toL2_apply]; by_cases hb : b = edgeOf n; · subst hb; simp [φ]
    · simp [φ, hb]
  have htoDeriv (n : ℕ) (b : Bool) : FormDomain.toDerivL2 (φ n) b =
      if b = edgeOf n then TauCeti.W1p.gradient (neumannCosineW1p (G.edgeLen_pos b) (n / 2))
      else 0 := by
    rw [FormDomain.toDerivL2_apply]; by_cases hb : b = edgeOf n; · subst hb; simp [φ]
    · simp [φ, hb]
  let b : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun n ↦ FormDomain.toL2 (φ n))
      (by rw [orthonormal_iff_ite]; intro j n; rw [PiLp.inner_apply]; simp_rw [htoL2]
          by_cases he : edgeOf j = edgeOf n
          · rw [Finset.sum_eq_single (edgeOf j) (fun c _ hc ↦ by simp [hc])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, he.symm]; rw [inner_value_neumannCosineW1p]
            have hmod : j % 2 = n % 2 := by simp only [edgeOf, decide_eq_decide] at he; omega
            exact if_congr (by omega) rfl rfl
          · rw [ite_eq_right_iff.mpr fun (hjn : j = n) ↦ absurd (hjn ▸ rfl) he]
            refine Finset.sum_eq_zero fun c _ ↦ ?_; by_cases hc : c = edgeOf j <;> simp [hc, he])
      (by rw [Submodule.eq_bot_iff]; intro f hf; apply PiLp.ext; intro c
          have hrepr : (neumannCosineHilbertBasis (G.edgeLen_pos c)).repr (f c) = 0 := by
            ext m; rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
            let n := 2 * m + c.toNat
            have hedge : edgeOf n = c := by cases c <;> simp [edgeOf, n]
            have hdiv : n / 2 = m := by cases c <;> simp [n]; omega
            have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
            rw [PiLp.inner_apply] at hin; simp_rw [htoL2] at hin
            rw [Finset.sum_eq_single c (fun d _ hd ↦ by simp [hedge, hd])
              (fun h ↦ absurd (Finset.mem_univ c) h)] at hin
            rw [neumannCosineHilbertBasis_apply]
            simpa [hedge, hdiv] using hin
          exact (neumannCosineHilbertBasis (G.edgeLen_pos c)).repr.map_eq_zero_iff.mp hrepr)
  let μ : ℕ → ℝ := fun n ↦ (((n / 2 : ℕ) : ℝ) * Real.pi) ^ 2
  have hmono : Monotone μ := fun j n hjn ↦ pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_div_right hjn)) Real.pi_nonneg) 2
  have heig (n : ℕ) (w : G.FormDomain ∅) :
      G.schrodingerForm ∅ 0 0 (φ n) w = μ n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ := by
    rw [schrodingerForm_zero_apply, PiLp.inner_apply, PiLp.inner_apply]; simp_rw [htoDeriv, htoL2]
    rw [Finset.sum_eq_single (edgeOf n) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (edgeOf n) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, FormDomain.toDerivL2_apply, FormDomain.toL2_apply]
    have hlen : G.edgeLen (edgeOf n) = 1 := disjointTwoSegments_edgeLen (edgeOf n)
    simpa [μ, hlen] using inner_gradient_neumannCosineW1p_eq (G.edgeLen_pos (edgeOf n)) (n / 2)
      (w.val (edgeOf n))
  have hfin (R : ℝ) : {n : ℕ | μ n ≤ R}.Finite := by
    refine (finite_Iio (2 * (Nat.floor (Real.sqrt R / Real.pi) + 1))).subset fun n hn ↦ ?_
    change μ n ≤ R at hn; dsimp only [μ] at hn; simp only [mem_Iio]
    by_cases hR : R < 0; · linarith [sq_nonneg (((n / 2 : ℕ) : ℝ) * Real.pi)]
    push Not at hR
    have hsq : (((n / 2 : ℕ) : ℝ) * Real.pi) ^ 2 ≤ (Real.sqrt R) ^ 2 := by rwa [Real.sq_sqrt hR]
    have hle : ((n / 2 : ℕ) : ℝ) * Real.pi ≤ Real.sqrt R := by
      rwa [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg R)] at hsq
    have := Nat.le_floor ((le_div_iff₀ Real.pi_pos).mpr hle); omega
  exact G.schrodingerEigval_eq_of_monotone_hilbertBasis ∅ b φ μ hmono
    (fun n ↦ by simp [b]) heig hfin k

/-! ### 3. Periodic-orbit classification on `disjointTwoSegments` -/

private def disjointTwoSegmentsStepList (b : Bool) : disjointTwoSegments.ClosedStepList where
  steps := [(b, false), (b, true)]
  nonempty := List.cons_ne_nil _ _
  isClosed p hp := by
    simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

/-- The `m`-fold periodic orbit (`m > 0`) on component `b : Bool` of `disjointTwoSegments`. -/
def disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) : disjointTwoSegments.PeriodicOrbit :=
  PeriodicOrbit.mk ((disjointTwoSegmentsStepList b).iterate m hm)

private lemma disjointTwoSegmentsOrbit_eq_iterate (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegmentsOrbit b m hm =
      disjointTwoSegments.orbitIterate (disjointTwoSegmentsOrbit b 1 Nat.one_pos) m hm := by
  simp [disjointTwoSegmentsOrbit]

@[simp, grind =] theorem orbitStepCount_disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegments.orbitStepCount (disjointTwoSegmentsOrbit b m hm) = 2 * m := by
  simp [disjointTwoSegmentsOrbit, disjointTwoSegmentsStepList, ClosedStepList.stepCount_def,
    Nat.mul_comm]

/-- Metric length of `disjointTwoSegmentsOrbit b m hm` equals `2 * (m : ℝ)`. -/
@[simp, grind =] theorem orbitLength_disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegments.orbitLength (disjointTwoSegmentsOrbit b m hm) = 2 * (m : ℝ) := by
  rw [disjointTwoSegmentsOrbit_eq_iterate, orbitLength_orbitIterate, disjointTwoSegmentsOrbit,
    ClosedStepList.iterate_one, orbitLength_mk, ClosedStepList.length_def]
  simp only [disjointTwoSegmentsStepList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    disjointTwoSegments_edgeLen, add_zero]; ring

@[simp, grind =] theorem takePrim_disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegments.takePrim (disjointTwoSegmentsOrbit b m hm) =
      disjointTwoSegmentsOrbit b 1 Nat.one_pos := by
  rw [disjointTwoSegmentsOrbit_eq_iterate, takePrim_orbitIterate, disjointTwoSegmentsOrbit,
    ClosedStepList.iterate_one]
  exact disjointTwoSegments.takePrim_mk_of_stepCount_eq_two rfl
    (by simp [disjointTwoSegmentsStepList])

/-- Primitive length of `disjointTwoSegmentsOrbit b m hm` equals `2`. -/
@[simp, grind =] theorem primLength_disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegments.primLength (disjointTwoSegmentsOrbit b m hm) = 2 := by
  rw [primLength_def, takePrim_disjointTwoSegmentsOrbit, orbitLength_disjointTwoSegmentsOrbit]; simp

@[simp, grind =] theorem repetitionCount_disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegments.repetitionCount (disjointTwoSegmentsOrbit b m hm) = m := by
  have h := disjointTwoSegments.orbitLength_eq_repetitionCount_mul_primLength
    (disjointTwoSegmentsOrbit b m hm)
  rw [orbitLength_disjointTwoSegmentsOrbit, primLength_disjointTwoSegmentsOrbit] at h
  exact_mod_cast (by linarith :
    (disjointTwoSegments.repetitionCount (disjointTwoSegmentsOrbit b m hm) : ℝ) = (m : ℝ))

/-- Standard Kirchhoff vertex scattering weight of `disjointTwoSegmentsOrbit b m hm` equals `1`. -/
@[simp, grind =] theorem scatteringWeight_disjointTwoSegmentsOrbit (b : Bool) (m : ℕ) (hm : 0 < m) :
    disjointTwoSegments.scatteringWeight (disjointTwoSegmentsOrbit b m hm) = 1 := by
  rw [disjointTwoSegmentsOrbit_eq_iterate, scatteringWeight_orbitIterate]
  suffices hbase : disjointTwoSegments.scatteringWeight
      (disjointTwoSegmentsOrbit b 1 Nat.one_pos) = 1 by rw [hbase, one_pow]
  rw [disjointTwoSegmentsOrbit, ClosedStepList.iterate_one, scatteringWeight_mk]
  have hs1 : disjointTwoSegments.stepScattering (b, false) (b, true) = 1 := by
    rw [disjointTwoSegments.stepScattering_eq_of_turnback (s₁ := (b, false)) (s₂ := (b, true))
      ⟨rfl, rfl⟩]
    simp [stepSrc_true, disjointTwoSegments_tgt, disjointTwoSegments_vertexDegree]; norm_num
  have hs2 : disjointTwoSegments.stepScattering (b, true) (b, false) = 1 := by
    rw [disjointTwoSegments.stepScattering_eq_of_turnback (s₁ := (b, true)) (s₂ := (b, false))
      ⟨rfl, rfl⟩]
    simp [stepSrc_false, disjointTwoSegments_src, disjointTwoSegments_vertexDegree]; norm_num
  simp [disjointTwoSegmentsStepList, hs1, hs2]

private lemma stepTgt_eq_stepSrc_disjointTwoSegments {b₁ σ₁ b₂ σ₂ : Bool} :
    disjointTwoSegments.stepTgt (b₁, σ₁) = disjointTwoSegments.stepSrc (b₂, σ₂) ↔
      b₁ = b₂ ∧ σ₂ = !σ₁ := by
  cases σ₁ <;> cases σ₂ <;> simp [stepTgt_false, stepTgt_true, stepSrc_false, stepSrc_true,
    disjointTwoSegments_src, disjointTwoSegments_tgt]

private lemma disjointTwoSegments_closedStepList_eq_flatten (b : Bool) :
    ∀ (n : ℕ) (l : List (Bool × Bool)),
      l.length ≤ n → l ≠ [] → l.head? = some (b, false) →
      (∀ p ∈ l.zip (l.rotate 1),
        disjointTwoSegments.stepTgt p.1 = disjointTwoSegments.stepSrc p.2) →
      ∃ m : ℕ, 0 < m ∧ l = (List.replicate m [(b, false), (b, true)]).flatten
  | 0, l, hn, hl, _, _ => absurd (Nat.eq_zero_of_le_zero hn) (List.length_pos_of_ne_nil hl).ne'
  | n + 1, l, hn, hl, hhead, hclosed => by
    rcases l with _ | ⟨s₀, rest⟩; · exact absurd rfl hl
    obtain rfl : s₀ = (b, false) := by simpa using hhead
    rcases rest with _ | ⟨⟨b₁, σ₁⟩, rest₁⟩
    · exact Bool.noConfusion
        (stepTgt_eq_stepSrc_disjointTwoSegments.mp (hclosed ((b, false), (b, false)) (by simp))).2
    · obtain ⟨rfl, rfl⟩ := stepTgt_eq_stepSrc_disjointTwoSegments.mp
        (hclosed ((b, false), (b₁, σ₁)) (by simp [List.rotate_cons_succ]))
      rcases rest₁ with _ | ⟨⟨b₂, σ₂⟩, rest₂⟩
      · exact ⟨1, Nat.one_pos, rfl⟩
      · obtain ⟨rfl, rfl⟩ := stepTgt_eq_stepSrc_disjointTwoSegments.mp
          (hclosed ((b, true), (b₂, σ₂)) (by simp [List.rotate_cons_succ]))
        have hclosed_sub : ∀ p ∈ ((b, false) :: rest₂).zip (((b, false) :: rest₂).rotate 1),
            disjointTwoSegments.stepTgt p.1 = disjointTwoSegments.stepSrc p.2 := fun p hp ↦ by
          apply hclosed p
          simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append,
            List.zip_cons_cons, List.mem_cons] at hp ⊢
          exact Or.inr (Or.inr hp)
        obtain ⟨m, hm, hm_eq⟩ := disjointTwoSegments_closedStepList_eq_flatten b n
          ((b, false) :: rest₂) (by simp only [List.length_cons] at hn ⊢; omega)
          (List.cons_ne_nil _ _) rfl hclosed_sub
        exact ⟨m + 1, Nat.succ_pos m, by rw [List.replicate_succ, List.flatten_cons, ← hm_eq]; rfl⟩

/-- Injectivity of `disjointTwoSegmentsOrbit` in both component `b` and repetition count `m`. -/
theorem disjointTwoSegmentsOrbit_inj {b₁ b₂ : Bool} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    disjointTwoSegmentsOrbit b₁ m₁ hm₁ = disjointTwoSegmentsOrbit b₂ m₂ hm₂ ↔
      b₁ = b₂ ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hm⟩ ↦ by subst hb; subst hm; rfl⟩
  have hm : m₁ = m₂ := by
    have hcnt := congrArg disjointTwoSegments.orbitStepCount h
    simp only [orbitStepCount_disjointTwoSegmentsOrbit] at hcnt; omega
  subst hm
  have hrot : ((disjointTwoSegmentsStepList b₁).iterate m₁ hm₁).steps ~r
      ((disjointTwoSegmentsStepList b₂).iterate m₁ hm₁).steps := by
    rwa [disjointTwoSegmentsOrbit, disjointTwoSegmentsOrbit, PeriodicOrbit.mk_eq_mk_iff] at h
  have hmem1 : (b₁, false) ∈ ((disjointTwoSegmentsStepList b₁).iterate m₁ hm₁).steps := by
    rcases m₁ with _ | k; · omega
    · simp [ClosedStepList.iterate_steps, disjointTwoSegmentsStepList, List.replicate_succ]
  have hmem2 := hrot.mem_iff.mp hmem1
  simp only [ClosedStepList.iterate_steps, disjointTwoSegmentsStepList, List.mem_flatten] at hmem2
  obtain ⟨l, hl, hbl⟩ := hmem2
  rw [(List.mem_replicate.mp hl).2] at hbl
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbl
  rcases hbl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨rfl, rfl⟩

/-- Every periodic orbit of `disjointTwoSegments` has the form `disjointTwoSegmentsOrbit b m hm`. -/
theorem exists_eq_disjointTwoSegmentsOrbit (p : disjointTwoSegments.PeriodicOrbit) :
    ∃ b m hm, p = disjointTwoSegmentsOrbit b m hm := by
  induction p with | h c =>
  rcases List.exists_cons_of_ne_nil c.nonempty with ⟨⟨b, σ⟩, tl, htl⟩
  cases σ with
  | false =>
      obtain ⟨m, hm, hsteps⟩ := disjointTwoSegments_closedStepList_eq_flatten b c.steps.length
        c.steps le_rfl c.nonempty (by simp [htl]) c.isClosed
      exact ⟨b, m, hm, by rw [disjointTwoSegmentsOrbit, PeriodicOrbit.mk_eq_mk_iff,
        ClosedStepList.iterate_steps, disjointTwoSegmentsStepList, ← hsteps]⟩
  | true =>
      have hrot : (c.rotate 1).steps.head? = some (b, false) := by
        rcases tl with _ | ⟨⟨b₁, σ₁⟩, _⟩
        · exact Bool.noConfusion (stepTgt_eq_stepSrc_disjointTwoSegments.mp
            (c.isClosed ((b, true), (b, true)) (by simp [htl]))).2
        · obtain ⟨rfl, rfl⟩ := stepTgt_eq_stepSrc_disjointTwoSegments.mp
            (c.isClosed ((b, true), (b₁, σ₁)) (by simp [htl, List.rotate_cons_succ]))
          simp [htl]
      obtain ⟨m, hm, hsteps⟩ := disjointTwoSegments_closedStepList_eq_flatten b
        (c.rotate 1).steps.length (c.rotate 1).steps le_rfl (c.rotate 1).nonempty hrot
        (c.rotate 1).isClosed
      exact ⟨b, m, hm, by rw [← PeriodicOrbit.mk_rotate c 1, disjointTwoSegmentsOrbit,
        PeriodicOrbit.mk_eq_mk_iff, ClosedStepList.iterate_steps, disjointTwoSegmentsStepList,
        ← hsteps]⟩

/-- Canonical bijection `(Bool × ℕ+) ≃ disjointTwoSegments.PeriodicOrbit`. -/
noncomputable def disjointTwoSegmentsOrbitEquiv :
    (Bool × ℕ+) ≃ disjointTwoSegments.PeriodicOrbit where
  toFun q := disjointTwoSegmentsOrbit q.1 q.2 q.2.pos
  invFun p :=
    let h := exists_eq_disjointTwoSegmentsOrbit p
    (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩)
  left_inv := fun ⟨b, m⟩ ↦ by
    obtain ⟨hb, hm⟩ := (disjointTwoSegmentsOrbit_inj _ m.pos).mp
      (exists_eq_disjointTwoSegmentsOrbit
        (disjointTwoSegmentsOrbit b m m.pos)).choose_spec.choose_spec.choose_spec.symm
    exact Prod.ext hb (Subtype.ext hm)
  right_inv p := (exists_eq_disjointTwoSegmentsOrbit p).choose_spec.choose_spec.choose_spec.symm

@[simp, grind =] lemma disjointTwoSegmentsOrbitEquiv_apply (q : Bool × ℕ+) :
    disjointTwoSegmentsOrbitEquiv q = disjointTwoSegmentsOrbit q.1 q.2 q.2.pos := by rfl

/-- Minimal periodic-orbit length of `disjointTwoSegments` equals `2`. -/
@[simp, grind =] theorem minOrbitLength_disjointTwoSegments :
    disjointTwoSegments.minOrbitLength = 2 := by
  rw [disjointTwoSegments.minOrbitLength_eq_two_mul_iInf_of_no_loop (fun b ↦ by simp)]
  rw [iInf_congr disjointTwoSegments_edgeLen, ciInf_const, mul_one]

end DisjointTwoSegments
end MetricGraph
