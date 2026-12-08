module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Weighted
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne

import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Commutator
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.StrongTopology
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.MeasureTheory.Function.Lp.Operator.LocalBound

/-!
# David–Journé $T(1)$ Corollaries: Necessity, Uniqueness, Transpose Transfer, and Sharp $A_2$

This module complements `PaperLib.Analysis.HarmonicAnalysis.DavidJourne` by establishing:

1. **Under standard Lean axioms, uniqueness** of bounded $L^2$ extensions from distributional
   pairings
   (`MeasureTheory.lpToDistribution_injective`, `MeasureTheory.eq_of_distributional_pairing_eq`),
   together with the canonical distributional transpose `MeasureTheory.distOpTranspose` and its
   $L^2$ counterpart `MeasureTheory.lpOpTranspose`.
2. **Under standard Lean axioms, necessary direction** of the David–Journé $T(1)$ theorem
   (`MeasureTheory.hasT1InBMO_of_L2_extension`,
   `MeasureTheory.hasTransposeT1InBMO_of_L2_extension`): every distributional singular integral
   operator admitting a bounded $L^2$ extension satisfies $T(1) \in \mathrm{BMO}(V)$ and
   $T^t(1) \in \mathrm{BMO}(V)$.
3. **Characterizations (under standard Lean axioms), uniqueness, transpose transfer, and atomic
   Hardy
   $H^1 \to L^1$
   corollaries**, together with **Hytönen-$A_2$-dependent consequences**:
   * `MeasureTheory.david_journe_T1_iff`: full equivalence of $L^2$ extendability with
     `HasWeakBoundednessProperty T ∧ HasT1InBMO T K ∧ HasTransposeT1InBMO T K`.
   * `MeasureTheory.david_journe_T1_existsUnique_L2_extension`: existence and uniqueness (`∃!`).
   * `MeasureTheory.david_journe_T1_antisymmetric_iff`: antisymmetric equivalence dropping
     $T^t(1) \in \mathrm{BMO}$.
   * `MeasureTheory.david_journe_T1_transpose`: transfer to `distOpTranspose T`.
   * `MeasureTheory.david_journe_T1_hardyAtom_L1`: uniform $H^1_{\mathrm{at}}(V) \to L^1(V)$
     boundedness on `(1, q)`-atoms (`2 ≤ q ≤ ∞`).
   * `MeasureTheory.david_journe_T1_weighted_A2`: linear-$[w]_{A_2}$
     weighted $L^2(w)$ bound combining David–Journé with Hytönen's sharp $A_2$ theorem.
   * `MeasureTheory.david_journe_T1_commutator_Lp`:
     Coifman–Rochberg–Weiss $L^p$ commutator boundedness `[b, T₂]` for `b ∈ BMO(V; ℂ)` and
     `1 < p < ∞`.
4. **standard Lean axioms Hilbert base-case witnesses**:
   `MeasureTheory.hasT1InBMO_hilbertDistOp`, `MeasureTheory.hasTransposeT1InBMO_hilbertDistOp`,
   and `MeasureTheory.eq_hilbertTransform_of_distributional_pairing`.

## Main declarations

* Under standard Lean axioms, uniqueness and transpose API:
  `MeasureTheory.lpToDistribution_injective`,
  `MeasureTheory.eq_of_distributional_pairing_eq`, `MeasureTheory.distOpTranspose`,
  `MeasureTheory.distOpTranspose_distOpTranspose`, `MeasureTheory.lpOpTranspose`,
  `MeasureTheory.lpToDistribution_lpOpTranspose`, `MeasureTheory.hasT1InBMO_of_L2_extension`,
  `MeasureTheory.hasTransposeT1InBMO_of_L2_extension`.
* standard Lean axioms David–Journé $T(1)$ characterizations and transfers:
  `MeasureTheory.david_journe_T1_iff`, `MeasureTheory.david_journe_T1_existsUnique_L2_extension`,
  `MeasureTheory.david_journe_T1_antisymmetric_iff`, `MeasureTheory.david_journe_T1_transpose`,
  `MeasureTheory.david_journe_T1_hardyAtom_L1`.
* Hytönen-$A_2$-dependent weighted and commutator consequences:
  `MeasureTheory.david_journe_T1_weighted_A2`, `MeasureTheory.david_journe_T1_commutator_Lp`.
* standard Lean axioms Hilbert base-case witnesses: `MeasureTheory.hasT1InBMO_hilbertDistOp`,
  `MeasureTheory.hasTransposeT1InBMO_hilbertDistOp`,
  `MeasureTheory.eq_hilbertTransform_of_distributional_pairing`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. standard Lean axioms Uniqueness of the $L^2$ Extension -/

section Uniqueness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma denseRange_ambientToLp_complex :
    DenseRange (TestFunction.ambientToLp (p := 2) (volume : Measure V) :
      𝓓((⊤ : Opens V), ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure V)) := by
  intro f; rw [Metric.mem_closure_iff]; intro ε hε
  set δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  obtain ⟨h, hhc, hfh, hcont, _⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr hδ).ne'
  set Cvol : ℝ := (volume (cthickening (1 : ℝ) (tsupport h))).toReal ^ (2⁻¹ : ℝ) + 1
  set η : ℝ := δ / Cvol; have hη_pos : 0 < η := div_pos hδ (by positivity)
  obtain ⟨Φ, hΦ_supp, hΦ_dist⟩ := hcont.exists_testFunction_dist_le (Ω := (⊤ : Opens V))
    hhc.isCompact Subset.rfl one_pos (subset_univ _) hη_pos
  have hΦh : eLpNorm (fun x : V ↦ (Φ x : ℂ) - h x) 2 volume ≤ ENNReal.ofReal δ := by
    refine (eLpNorm_mono_ae_real (g := (cthickening (1 : ℝ) (tsupport h)).indicator (fun _ ↦ η))
      (p := 2) (μ := volume) (Φ.continuous.sub hcont).aestronglyMeasurable (.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]
        by_cases hx : x ∈ cthickening (1 : ℝ) (tsupport h)
        · rw [indicator_of_mem hx, ← dist_eq_norm]; exact hΦ_dist x
        · rw [indicator_of_notMem hx,
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hΦ_supp hm)),
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (self_subset_cthickening _ hm)),
            sub_self, norm_zero])).trans ?_
    rw [eLpNorm_indicator_const isClosed_cthickening.measurableSet.nullMeasurableSet
        (by norm_num) (by norm_num), Real.eNorm_eq_ofReal hη_pos.le, ENNReal.toReal_ofNat,
      ← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        hhc.isCompact.cthickening.measure_lt_top.ne),
      ← ENNReal.toReal_rpow, ← ENNReal.ofReal_mul hη_pos.le]
    exact ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using le_add_of_nonneg_right zero_le_one) hη_pos.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine ⟨TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ, mem_range_self Φ, ?_⟩
  rw [dist_comm, dist_eq_norm, Lp.norm_def]
  have hle : eLpNorm (TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ - f :
      Lp ℂ 2 (volume : Measure V)) 2 volume ≤ ENNReal.ofReal (δ + δ) := by
    rw [eLpNorm_congr_ae (g := (fun x : V ↦ (Φ x : ℂ) - h x) + (h - (f : V → ℂ))) (by
      filter_upwards [Lp.coeFn_sub (TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ) f,
        TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) Φ] with x h1 h2
      dsimp only [Pi.add_apply, Pi.sub_apply]; rw [h1, Pi.sub_apply, h2]; ring)]
    exact (eLpNorm_add_le (by norm_num)).trans ((add_le_add hΦh
      (by simpa only [eLpNorm_sub_comm] using hfh)).trans_eq
      (by rw [← ENNReal.ofReal_add hδ.le hδ.le]))
  have htoReal := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  dsimp only [δ] at htoReal; linarith

/-- **Under standard Lean axioms, injectivity of `lpToDistribution`**: an `L²` function whose
distributional pairing
against all real test functions vanishes is zero in `L²`. -/
theorem lpToDistribution_injective : Function.Injective (lpToDistribution (V := V)) := by
  intro u v huv
  have hzero : ∀ ψ : 𝓓((⊤ : Opens V), ℝ), lpToDistribution (u - v) ψ = 0 := fun ψ ↦ by
    rw [map_sub, sub_apply, huv, sub_self]
  have hae : ∀ᵐ x : V, (u - v : Lp ℂ 2 (volume : Measure V)) x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp (u - v)).locallyIntegrable (by norm_num)) fun g hg hgc ↦ by
        let ψ : 𝓓((⊤ : Opens V), ℝ) := ⟨g, hg.of_le (by exact_mod_cast le_top), hgc, subset_univ _⟩
        have heq : (fun x : V ↦ g x • (u - v : Lp ℂ 2 (volume : Measure V)) x) =
            fun x : V ↦ (u - v : Lp ℂ 2 (volume : Measure V)) x * (ψ x : ℂ) :=
          funext fun x ↦ by rw [Complex.real_smul, mul_comm]; rfl
        rw [heq, ← lpToDistribution_apply, hzero ψ]
  exact sub_eq_zero.mp <| Lp.ext <| by
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure V)] with x hx h0
    rw [hx, h0]; rfl

/-- **Under standard Lean axioms, uniqueness of the $L^2$ extension**: two bounded complex-linear
operators on
`Lp ℂ 2 volume` whose distributional pairings agree on all real test functions are equal. -/
theorem eq_of_distributional_pairing_eq
    {T₁ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    (h : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      lpToDistribution (T₁ (testFunctionToLpComplex φ)) ψ =
        lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) :
    T₁ = T₂ := by
  have hreal : ∀ φ : 𝓓((⊤ : Opens V), ℝ),
      T₁ (testFunctionToLpComplex φ) = T₂ (testFunctionToLpComplex φ) := fun φ ↦
    lpToDistribution_injective (ContinuousLinearMap.ext fun ψ ↦ h φ ψ)
  have hcomplex : ∀ Φ : 𝓓((⊤ : Opens V), ℂ),
      T₁ (TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ) =
        T₂ (TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ) := fun Φ ↦ by
    let φ₁ : 𝓓((⊤ : Opens V), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM Φ
    let φ₂ : 𝓓((⊤ : Opens V), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM Φ
    have hsplit : TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ =
        testFunctionToLpComplex φ₁ + Complex.I • testFunctionToLpComplex φ₂ := by
      apply Lp.ext
      filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) Φ,
        Lp.coeFn_add (testFunctionToLpComplex φ₁) (Complex.I • testFunctionToLpComplex φ₂),
        coeFn_testFunctionToLpComplex φ₁, Lp.coeFn_smul Complex.I (testFunctionToLpComplex φ₂),
        coeFn_testFunctionToLpComplex φ₂] with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, smul_eq_mul]
      simp only [φ₁, φ₂, TestFunction.postcompCLM_apply, Function.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply]
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal φ₁, hreal φ₂]
  exact ContinuousLinearMap.ext fun f ↦
    congrFun (denseRange_ambientToLp_complex.equalizer T₁.continuous T₂.continuous
      (funext hcomplex)) f

end Uniqueness

/-! ### 2. standard Lean axioms Distributional Transpose and $L^2$ Transpose -/

section Transpose

section DistTranspose

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma continuous_distOpTranspose_aux
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) :
    let evalT : 𝓓((⊤ : Opens V), ℝ) → 𝓓'((⊤ : Opens V), ℂ) := fun φ ↦
      { toFun ψ := T ψ φ
        map_add' ψ₁ ψ₂ := by rw [map_add, add_apply]
        map_smul' r ψ := by rw [map_smul, smul_apply]; rfl
        cont := (continuous_eval_const φ).comp T.continuous }
    Continuous evalT := by
  intro evalT
  have : LocallyConvexSpace ℝ 𝓓'((⊤ : Opens V), ℂ) :=
    UniformConvergenceCLM.locallyConvexSpace ℝ {S : Set 𝓓((⊤ : Opens V), ℝ) | IsCompact S}
      ⟨∅, isCompact_empty⟩
      (fun s hs t ht ↦ ⟨s ∪ t, hs.union ht, subset_union_left, subset_union_right⟩)
  let L : 𝓓((⊤ : Opens V), ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
    { toFun := evalT
      map_add' φ₁ φ₂ := ContinuousLinearMap.ext fun ψ ↦ map_add (T ψ) φ₁ φ₂
      map_smul' r φ := ContinuousLinearMap.ext fun ψ ↦ map_smul (T ψ) r φ }
  change Continuous L
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K K_sub
  let B : 𝓓^{⊤}_{K}(V, ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
    L.comp (TestFunction.ofSupportedInCLM ℝ K_sub).toLinearMap
  change Continuous B
  refine continuous_of_tendsto_nhds_zero (f := B) ?_
  suffices ∀ s : Set 𝓓((⊤ : Opens V), ℝ), IsCompact s → ∀ U ∈ 𝓝 (0 : ℂ),
      ∀ᶠ g : 𝓓^{⊤}_{K}(V, ℝ) in 𝓝 0, ∀ ψ ∈ s, B g ψ ∈ U by
    simpa [UniformConvergenceCLM.nhds_zero_eq, MapsTo]
  intro s hs U hU
  let 𝓕 : s → 𝓓^{⊤}_{K}(V, ℝ) →L[ℝ] ℂ := fun ψ ↦
    (T ψ.1).comp (TestFunction.ofSupportedInCLM ℝ K_sub)
  have hbdd : ∀ g : 𝓓^{⊤}_{K}(V, ℝ),
      Bornology.IsVonNBounded ℝ (range fun i : s ↦ 𝓕 i g) := fun g ↦
    IsCompact.isVonNBounded ℝ <| by
      rw [show (range fun i : s ↦ 𝓕 i g) =
          (fun ψ : 𝓓((⊤ : Opens V), ℝ) ↦ T ψ (TestFunction.ofSupportedIn K_sub g)) '' s from
        Set.ext fun _ ↦ ⟨fun ⟨⟨a, ha⟩, hz⟩ ↦ ⟨a, ha, hz⟩, fun ⟨a, ha, hz⟩ ↦ ⟨⟨a, ha⟩, hz⟩⟩]
      exact hs.image ((continuous_eval_const _).comp T.continuous)
  have heq := Metric.equicontinuousAt_iff_right.mp <|
    (PolynormableSpace.banach_steinhaus (𝕜₁ := ℝ) (𝕜₂ := ℝ) (𝓕 := 𝓕) hbdd).equicontinuous 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [heq ε hε] with g hg ψ hψ
  exact hball <| by
    rw [mem_ball, dist_comm, show B g ψ = 𝓕 ⟨ψ, hψ⟩ g from rfl]
    simpa only [Function.comp_apply, map_zero] using hg ⟨ψ, hψ⟩

/-- Canonical **distributional transpose** `T^t : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` defined by
`distOpTranspose T φ ψ = T ψ φ`. Continuity on each Fréchet subspace `𝓓_K(V, ℝ)` follows from
the Banach–Steinhaus theorem (`PolynormableSpace.banach_steinhaus`). -/
noncomputable def distOpTranspose
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) :
    𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ) where
  toFun φ :=
    { toFun ψ := T ψ φ
      map_add' ψ₁ ψ₂ := by rw [map_add, add_apply]
      map_smul' r ψ := by rw [map_smul, smul_apply]; rfl
      cont := (continuous_eval_const φ).comp T.continuous }
  map_add' φ₁ φ₂ := ContinuousLinearMap.ext fun ψ ↦ map_add (T ψ) φ₁ φ₂
  map_smul' r φ := ContinuousLinearMap.ext fun ψ ↦ map_smul (T ψ) r φ
  cont := continuous_distOpTranspose_aux T

/-- Definitional unfolding of `MeasureTheory.distOpTranspose`. -/
theorem distOpTranspose_def (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    distOpTranspose T φ ψ = T ψ φ := by rfl

@[simp, grind =]
theorem distOpTranspose_apply (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    distOpTranspose T φ ψ = T ψ φ := by rfl

@[simp, grind =]
theorem distOpTranspose_distOpTranspose (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) :
    distOpTranspose (distOpTranspose T) = T :=
  ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- The distributional transpose preserves the Weak Boundedness Property. -/
theorem HasWeakBoundednessProperty.distOpTranspose
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    (hT : HasWeakBoundednessProperty T) :
    HasWeakBoundednessProperty (distOpTranspose T) :=
  let ⟨hfin, C, N, hCN⟩ := hT
  ⟨hfin, C, N, fun x₀ r hr φ ψ hφ hψ hdφ hdψ ↦ hCN x₀ r hr ψ φ hψ hφ hdψ hdφ⟩

end DistTranspose

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `HasT1InBMO` for the transpose operator with swapped kernel is definitionally equivalent to
`HasTransposeT1InBMO` for `T`. -/
theorem hasT1InBMO_distOpTranspose_iff
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)} {K : V → V → ℂ} :
    HasT1InBMO (distOpTranspose T) (fun x y ↦ K y x) ↔ HasTransposeT1InBMO T K := Iff.rfl

/-- `HasTransposeT1InBMO` for the transpose operator with swapped kernel is definitionally
equivalent to `HasT1InBMO` for `T`. -/
theorem hasTransposeT1InBMO_distOpTranspose_iff
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)} {K : V → V → ℂ} :
    HasTransposeT1InBMO (distOpTranspose T) (fun x y ↦ K y x) ↔ HasT1InBMO T K := Iff.rfl

/-- If `T` has off-diagonal representation by a standard kernel `K`, then `distOpTranspose T` has
off-diagonal representation by the swapped kernel `(x, y) ↦ K y x`. -/
theorem hasOffDiagonalKernelRep_distOpTranspose
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)} {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasOffDiagonalKernelRep T K) :
    HasOffDiagonalKernelRep (distOpTranspose T) (fun x y ↦ K y x) := by
  intro φ ψ hdisj
  rw [distOpTranspose_apply, hrep ψ φ hdisj.symm]
  obtain ⟨d, hd, hdist⟩ : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ tsupport (φ : V → ℝ), ∀ y ∈ tsupport (ψ : V → ℝ), d ≤ dist x y := by
    by_cases hne : (tsupport (φ : V → ℝ) ×ˢ tsupport (ψ : V → ℝ)).Nonempty
    · obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ :=
        (φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).exists_isMinOn
          hne continuous_dist.continuousOn
      exact ⟨dist x₀ y₀, dist_pos.mpr fun heq ↦ hdisj.le_bot ⟨hmem.1, heq ▸ hmem.2⟩,
        fun x hx y hy ↦ hmin (show (x, y) ∈ _ ×ˢ _ from ⟨hx, hy⟩)⟩
    · exact ⟨1, one_pos, fun x hx y hy ↦ False.elim (hne ⟨(x, y), hx, hy⟩)⟩
  set M : ℝ := (C₀ : ℝ) * d ^ (-(Module.finrank ℝ V : ℝ))
  have hint_c : ∀ η : 𝓓((⊤ : Opens V), ℝ), Integrable (fun x : V ↦ (η x : ℂ)) volume := fun η ↦
    (Complex.continuous_ofReal.comp η.continuous).integrable_of_hasCompactSupport
      (η.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hprod : Integrable (fun p : V × V ↦ K p.1 p.2 * (ψ p.2 : ℂ) * (φ p.1 : ℂ))
      (volume.prod volume) := by
    refine Integrable.mono' (((hint_c φ).norm.mul_prod (hint_c ψ).norm).const_mul M)
      ((hK.2.1.aestronglyMeasurable.mul (hint_c ψ).aestronglyMeasurable.comp_snd).mul
        (hint_c φ).aestronglyMeasurable.comp_fst) (.of_forall fun ⟨x, y⟩ ↦ ?_)
    by_cases hx : x ∈ tsupport (φ : V → ℝ)
    · by_cases hy : y ∈ tsupport (ψ : V → ℝ)
      · have hxy := hdist x hx y hy
        have hK_le : ‖K x y‖ ≤ M := by
          refine (hK.2.2.2.1 x y fun h ↦ by subst h; linarith [dist_self x]).trans
            (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
          rw [Real.rpow_neg (hd.le.trans hxy), Real.rpow_neg hd.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hd _)
            (Real.rpow_le_rpow hd.le hxy (Nat.cast_nonneg _))
        dsimp only; rw [norm_mul, norm_mul]
        calc ‖K x y‖ * ‖(ψ y : ℂ)‖ * ‖(φ x : ℂ)‖
            ≤ M * ‖(ψ y : ℂ)‖ * ‖(φ x : ℂ)‖ := by gcongr
          _ = M * (‖(φ x : ℂ)‖ * ‖(ψ y : ℂ)‖) := by ring
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [integral_integral_swap hprod]
  exact integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ by ring))

private def complexConjSL : ℂ →L⋆[ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add (starRingEnd ℂ)
  map_smul' c z := map_mul (starRingEnd ℂ) c z
  cont := Complex.conjCLE.continuous

/-- Canonical **complex-bilinear transpose** `T₂^t := conj ∘ T₂† ∘ conj` of a bounded complex-linear
operator `T₂ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume`. -/
noncomputable def lpOpTranspose
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  let J := complexConjSL.compLpL 2 (volume : Measure V)
  J.comp ((ContinuousLinearMap.adjoint T₂).comp J)

/-- The distributional pairing of `lpOpTranspose T₂` on real test functions is the swapped pairing
of `T₂`. -/
@[grind =]
theorem lpToDistribution_lpOpTranspose
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    lpToDistribution (lpOpTranspose T₂ (testFunctionToLpComplex φ)) ψ =
      lpToDistribution (T₂ (testFunctionToLpComplex ψ)) φ := by
  let J := complexConjSL.compLpL 2 (volume : Measure V)
  have hJ_real : ∀ η : 𝓓((⊤ : Opens V), ℝ),
      J (testFunctionToLpComplex η) = testFunctionToLpComplex η := fun η ↦ Lp.ext <| by
    filter_upwards [complexConjSL.coeFn_compLpL (p := 2) (μ := (volume : Measure V))
        (testFunctionToLpComplex η), coeFn_testFunctionToLpComplex η] with x hx1 hx2
    rw [show (J (testFunctionToLpComplex η) : V → ℂ) x = _ from hx1, hx2]
    exact Complex.conj_ofReal (η x)
  have hJ_pair : ∀ u : Lp ℂ 2 (volume : Measure V),
      lpToDistribution (J u) ψ = inner ℂ u (testFunctionToLpComplex ψ) := fun u ↦ by
    rw [lpToDistribution_apply, ← inner_conj_symm, inner_testFunctionToLpComplex]
    have hint : Integrable (fun x : V ↦ u x * (ψ x : ℂ)) volume := by
      simpa only [Complex.real_smul, mul_comm] using
        ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
          ψ.continuous ψ.hasCompactSupport
    have hconj : starRingEnd ℂ (∫ x : V, u x * (ψ x : ℂ)) =
        ∫ x : V, starRingEnd ℂ (u x) * (ψ x : ℂ) := by
      rw [show starRingEnd ℂ (∫ x : V, u x * (ψ x : ℂ)) =
          (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) _ from rfl,
        ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.conj_ofReal])
    rw [hconj]
    exact integral_congr_ae <| (complexConjSL.coeFn_compLpL (p := 2) (μ := (volume : Measure V))
      u).mono fun x hx ↦ by dsimp only; rw [show (J u : V → ℂ) x = _ from hx]; rfl
  change lpToDistribution (J ((ContinuousLinearMap.adjoint T₂)
    (J (testFunctionToLpComplex φ)))) ψ = _
  rw [hJ_real φ, hJ_pair, ContinuousLinearMap.adjoint_inner_left, ← lpToDistribution_def]

end Transpose

/-! ### 3. standard Lean axioms Necessary Direction: $L^2$ Boundedness Implies $T(1), T^t(1)
\in \mathrm{BMO}$
-/

section NecessaryDirection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrableOn_kernel_of_dist_ge {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {x : V} {s : Set V} (hs : MeasurableSet s)
    (hs_fin : volume s < ∞) {d : ℝ} (hd : 0 < d) (hdist : ∀ y ∈ s, d ≤ dist x y) :
    IntegrableOn (fun y : V ↦ K x y) s volume := by
  set M : ℝ := (C₀ : ℝ) * d ^ (-(Module.finrank ℝ V : ℝ))
  refine Integrable.mono' (integrableOn_const (C := M) hs_fin.ne)
    (hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_restrict_of_forall_mem hs fun y hy ↦ ?_)
  have hxy := hdist y hy
  refine (hK.2.2.2.1 x y fun h ↦ by subst h; linarith [dist_self x]).trans
    (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
  rw [Real.rpow_neg (hd.le.trans hxy), Real.rpow_neg hd.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hd _)
    (Real.rpow_le_rpow hd.le hxy (Nat.cast_nonneg _))

private noncomputable def hormanderBound (C : ℝ≥0) (δ : ℝ) : ℝ≥0∞ :=
  C * volume (ball (0 : V) 1) * ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))

private lemma hormanderBound_ne_top (C : ℝ≥0) (δ : ℝ) : hormanderBound (V := V) C δ ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne)
    ENNReal.ofReal_ne_top

private lemma hormander_bound_kernel {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (x x' : V) :
    ∫⁻ y in {y : V | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ≤
      hormanderBound (V := V) C δ :=
  TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow (K := fun y u ↦ K u y)
    (fun r hr ↦ by
      rw [Measure.addHaar_closedBall volume x' hr.le, Real.rpow_natCast, mul_comm])
    hK.2.2.1 (fun y hy ↦ by rw [dist_comm y x'] at hy ⊢; exact hK.2.2.2.2.2 x x' y hy)

private lemma integrableOn_kernel_sub_of_subset_hormander {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {x x' : V} {s : Set V}
    (hsub : s ⊆ {y : V | 2 * dist x x' < dist y x'}) :
    IntegrableOn (fun y : V ↦ K x y - K x' y) s volume := by
  have hmeas : AEStronglyMeasurable (fun y : V ↦ K x y - K x' y) (volume.restrict s) :=
    ((hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub
      (hK.2.1.comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  exact ⟨hmeas, (lintegral_mono_set hsub).trans_lt
    ((hormander_bound_kernel hK x x').trans_lt (hormanderBound_ne_top (V := V) C δ).lt_top)⟩

private lemma lt_two_pow_floor (t : ℝ) : t < (2 : ℝ) ^ (Nat.floor t) := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : ((Nat.floor t + 1 : ℕ) : ℝ) ≤ ((2 ^ Nat.floor t : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := Nat.floor t))
  push_cast at h2; linarith

private lemma ae_apply_indLp_sdiff
    {T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)} {K : V → V → ℂ}
    (hrep_T₂ : ∀ (f : Lp ℂ 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ x, x ∉ s → T₂ f x = ∫ y : V, K x y * f y)
    {R₂ : ℝ} {S₁ : Set V} (hS₁_open : IsOpen S₁) (hsub : S₁ ⊆ ball (0 : V) R₂)
    {f₂ f₁ : Lp ℂ 2 (volume : Measure V)}
    (hf₂ : (f₂ : V → ℂ) =ᵐ[volume] (ball (0 : V) R₂).indicator (fun _ ↦ (1 : ℂ)))
    (hf₁ : (f₁ : V → ℂ) =ᵐ[volume] S₁.indicator (fun _ ↦ (1 : ℂ))) :
    ∀ᵐ x : V, x ∈ S₁ → T₂ f₂ x - T₂ f₁ x = ∫ y in ball (0 : V) R₂ \ S₁, K x y := by
  have hdiff_ae : ((f₂ - f₁ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
      (ball (0 : V) R₂ \ S₁).indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [Lp.coeFn_sub f₂ f₁, hf₂, hf₁] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases h2y : y ∈ ball (0 : V) R₂ <;> by_cases h1y : y ∈ S₁
    · simp [h2y, h1y]
    · simp [h2y, h1y]
    · exact absurd (hsub h1y) h2y
    · simp [h2y, h1y]
  let s : Set V := closedBall (0 : V) R₂ \ S₁
  have hvan : ∀ᵐ y, y ∉ s → (f₂ - f₁ : Lp ℂ 2 (volume : Measure V)) y = 0 :=
    hdiff_ae.mono fun y hy hys ↦ by
      rw [hy]
      refine indicator_of_notMem (fun (hm : y ∈ ball (0 : V) R₂ \ S₁) ↦
        hys ⟨ball_subset_closedBall hm.1, hm.2⟩) _
  filter_upwards [hrep_T₂ (f₂ - f₁) s ((isCompact_closedBall 0 R₂).diff hS₁_open) hvan,
    Lp.coeFn_sub (T₂ f₂) (T₂ f₁)] with x hx hsubx hxS₁
  rw [← Pi.sub_apply, ← hsubx, ← map_sub, hx (fun hm ↦ hm.2 hxS₁),
    integral_congr_ae (hdiff_ae.mono fun y hy ↦ by rw [hy]),
    show (fun y : V ↦ K x y * (ball (0 : V) R₂ \ S₁).indicator (fun _ ↦ (1 : ℂ)) y) =
        (ball (0 : V) R₂ \ S₁).indicator (fun y ↦ K x y) from funext fun y ↦ by
      by_cases hy : y ∈ ball (0 : V) R₂ \ S₁ <;> simp [hy]]
  exact integral_indicator (measurableSet_ball.diff hS₁_open.measurableSet)

private lemma setIntegral_compl_eq_sdiff_add_compl {f : V → ℂ} {S₁ S₂ : Set V}
    (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂) (hf : IntegrableOn f S₁ᶜ volume) :
    ∫ y in S₁ᶜ, f y = (∫ y in S₂ \ S₁, f y) + ∫ y in S₂ᶜ, f y := by
  have hunion : S₁ᶜ = (S₂ \ S₁) ∪ S₂ᶜ := by
    ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    by_cases hm : y ∈ S₂
    · tauto
    · exact ⟨fun _ ↦ Or.inr hm, fun _ h1 ↦ hm (hsub h1)⟩
  rw [hunion]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1) hS₂.compl
    (hf.mono_set (by rw [hunion]; exact subset_union_left))
    (hf.mono_set (by rw [hunion]; exact subset_union_right))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma ball_subset_ball_zero_of_lt {x₀ : V} {r R : ℝ} (h : ‖x₀‖ + r ≤ R) :
    ball x₀ r ⊆ ball (0 : V) R := fun y hy ↦ by
  simp only [mem_ball_zero_iff]
  have hy' : dist y x₀ < r := hy
  calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
    _ ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
    _ = dist y x₀ + ‖x₀‖ := by rw [dist_zero_right]
    _ < R := by linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma compl_ball_two_pow_succ_subset {n : ℕ} {x : V}
    (hx : x ∈ ball (0 : V) ((2 : ℝ) ^ n)) :
    (ball (0 : V) ((2 : ℝ) ^ (n + 1)))ᶜ ⊆ {y : V | 2 * dist x 0 < dist y 0} := fun y hy ↦ by
  simp only [mem_compl_iff, mem_ball, not_lt, mem_ofPred_eq] at hy hx ⊢
  have : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  linarith

private noncomputable def indBallLp (x₀ : V) (r : ℝ) : Lp ℂ 2 (volume : Measure V) :=
  (memLp_indicator_const (2 : ℝ≥0∞) measurableSet_ball.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_ball_lt_top.ne)).toLp ((ball x₀ r).indicator fun _ ↦ (1 : ℂ))

private lemma coeFn_indBallLp (x₀ : V) (r : ℝ) :
    (indBallLp x₀ r : V → ℂ) =ᵐ[volume] (ball x₀ r).indicator (fun _ ↦ (1 : ℂ)) :=
  (memLp_indicator_const _ measurableSet_ball.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_ball_lt_top.ne)).coeFn_toLp

private noncomputable def gluedT1Piece (K : V → V → ℂ)
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (n : ℕ) (x : V) : ℂ :=
  T₂ (indBallLp (0 : V) ((2 : ℝ) ^ (n + 1))) x +
    ∫ y in (ball (0 : V) ((2 : ℝ) ^ (n + 1)))ᶜ, (K x y - K 0 y)

private noncomputable def gluedT1Const (K : V → V → ℂ) (n : ℕ) : ℂ :=
  ∫ y in ball (0 : V) ((2 : ℝ) ^ (n + 1)) \ ball (0 : V) 2, K 0 y

private noncomputable def gluedT1Func (K : V → V → ℂ)
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (x : V) : ℂ :=
  gluedT1Piece K T₂ (Nat.floor ‖x‖) x - gluedT1Const K (Nat.floor ‖x‖)

private lemma gluedT1Func_ae_eq
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    (hrep_T₂ : ∀ (f : Lp ℂ 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ x, x ∉ s → T₂ f x = ∫ y : V, K x y * f y)
    (N : ℕ) :
    ∀ᵐ x : V, x ∈ ball (0 : V) ((2 : ℝ) ^ N) →
      gluedT1Func K T₂ x = gluedT1Piece K T₂ N x - gluedT1Const K N := by
  let B : ℕ → Set V := fun n ↦ ball (0 : V) ((2 : ℝ) ^ n)
  have hB_mono : ∀ {n m : ℕ}, n ≤ m → B n ⊆ B m := fun hnm ↦
    ball_subset_ball (pow_le_pow_right₀ one_le_two hnm)
  have hcompat : ∀ {n m : ℕ}, n ≤ m → ∀ᵐ x, x ∈ B n →
      gluedT1Piece K T₂ m x - gluedT1Const K m =
        gluedT1Piece K T₂ n x - gluedT1Const K n := by
    intro n m hnm
    have hT_sub := ae_apply_indLp_sdiff hrep_T₂ isOpen_ball (hB_mono (Nat.succ_le_succ hnm))
      (coeFn_indBallLp (0 : V) _) (coeFn_indBallLp (0 : V) _)
    filter_upwards [hT_sub] with x hxT hxB
    have hTdiff := hxT (hB_mono (Nat.le_succ n) hxB)
    have htail_split := setIntegral_compl_eq_sdiff_add_compl measurableSet_ball
      (hB_mono (Nat.succ_le_succ hnm))
      (integrableOn_kernel_sub_of_subset_hormander hK (compl_ball_two_pow_succ_subset hxB))
    have hfin_ann : volume (B (m + 1) \ B (n + 1)) < ∞ :=
      (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    have hint_Kx := integrableOn_kernel_of_dist_ge hK (measurableSet_ball.diff measurableSet_ball)
      hfin_ann (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) (x := x) fun y hy ↦ by
        have hy' : (2 : ℝ) ^ (n + 1) ≤ dist y 0 := not_lt.mp hy.2
        have hx' : dist x 0 < (2 : ℝ) ^ n := hxB
        have : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
        linarith [dist_triangle y x 0, dist_comm y x]
    have hint_K0 := integrableOn_kernel_of_dist_ge hK (measurableSet_ball.diff measurableSet_ball)
      hfin_ann (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1)) (x := 0)
      fun y hy ↦ by rw [dist_comm]; exact not_lt.mp hy.2
    have hsub_int := integral_sub hint_Kx hint_K0
    have hc_diff : gluedT1Const K m - gluedT1Const K n =
        ∫ y in B (m + 1) \ B (n + 1), K 0 y := by
      have hunion_c : B (m + 1) \ ball (0 : V) 2 =
          (B (n + 1) \ ball (0 : V) 2) ∪ (B (m + 1) \ B (n + 1)) := by
        ext y; simp only [mem_union, Set.mem_sdiff]
        have h1 : ball (0 : V) 2 ⊆ B (n + 1) := by
          simpa only [B, pow_one] using hB_mono (Nat.succ_le_succ (Nat.zero_le n))
        have h2 := hB_mono (Nat.succ_le_succ hnm); tauto
      have hint_K0m := integrableOn_kernel_of_dist_ge hK (s := B (m + 1) \ ball (0 : V) 2)
        (measurableSet_ball.diff measurableSet_ball)
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top)
        (by positivity : (0 : ℝ) < 2) (x := 0)
        fun y hy ↦ by rw [dist_comm]; exact not_lt.mp hy.2
      have hcm : gluedT1Const K m = gluedT1Const K n + ∫ y in B (m + 1) \ B (n + 1), K 0 y := by
        dsimp only [gluedT1Const]; rw [hunion_c]
        exact setIntegral_union (Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.2 hy1.1)
          (measurableSet_ball.diff measurableSet_ball)
          (hint_K0m.mono_set (by rw [hunion_c]; exact subset_union_left))
          (hint_K0m.mono_set (by rw [hunion_c]; exact subset_union_right))
      linear_combination hcm
    dsimp only [gluedT1Piece]; linear_combination hTdiff - htail_split - hsub_int - hc_diff
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    (hcompat (le_max_left k N)).and (hcompat (le_max_right k N))] with x hx hxN
  have hxk : x ∈ B (Nat.floor ‖x‖) := by
    simpa only [B, mem_ball_zero_iff] using lt_two_pow_floor ‖x‖
  exact ((hx (Nat.floor ‖x‖)).1 hxk).symm.trans ((hx (Nat.floor ‖x‖)).2 hxN)

private lemma gluedT1Func_locallyIntegrable
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    (hrep_T₂ : ∀ (f : Lp ℂ 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ x, x ∉ s → T₂ f x = ∫ y : V, K x y * f y) :
    LocallyIntegrable (gluedT1Func K T₂) volume := by
  intro x₀; let N := Nat.floor ‖x₀‖
  have hx₀N : x₀ ∈ ball (0 : V) ((2 : ℝ) ^ N) := by
    simpa only [mem_ball_zero_iff] using lt_two_pow_floor ‖x₀‖
  refine ⟨ball (0 : V) ((2 : ℝ) ^ N), isOpen_ball.mem_nhds hx₀N, ?_⟩
  have htail_int : IntegrableOn
      (fun x ↦ ∫ y in (ball (0 : V) ((2 : ℝ) ^ (N + 1)))ᶜ, (K x y - K 0 y))
      (ball (0 : V) ((2 : ℝ) ^ N)) volume := by
    have hsm : StronglyMeasurable
        (fun x : V ↦ ∫ y in (ball (0 : V) ((2 : ℝ) ^ (N + 1)))ᶜ, (K x y - K 0 y)) :=
      (hK.2.1.sub (hK.2.1.comp_measurable
        (measurable_const.prodMk measurable_snd))).integral_prod_right'
    refine Integrable.mono'
      (integrableOn_const (C := (hormanderBound (V := V) C δ).toReal) measure_ball_lt_top.ne)
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (hormanderBound_ne_top C δ) <|
      (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono_set (compl_ball_two_pow_succ_subset hxB)).trans
          (hormander_bound_kernel hK x 0))
  have huN_int : IntegrableOn (fun x ↦ gluedT1Piece K T₂ N x - gluedT1Const K N)
      (ball (0 : V) ((2 : ℝ) ^ N)) volume :=
    ((((Lp.memLp (T₂ (indBallLp (0 : V) _))).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall |>.add htail_int).sub
      (integrableOn_const measure_ball_lt_top.ne)
  exact huN_int.congr_fun_ae ((ae_restrict_iff' measurableSet_ball).mpr
    ((gluedT1Func_ae_eq hK hrep_T₂ N).mono fun x hx hxB ↦ (hx hxB).symm))

private lemma gluedT1Func_memBMO
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    (hrep_T₂ : ∀ (f : Lp ℂ 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ x, x ∉ s → T₂ f x = ∫ y : V, K x y * f y) :
    TauCeti.MemBMO (gluedT1Func K T₂) volume := by
  have hb_loc := gluedT1Func_locallyIntegrable hK hrep_T₂
  rw [TauCeti.memBMO_iff]; refine ⟨hb_loc, ?_⟩
  set B_K : ℝ≥0∞ := hormanderBound (V := V) C δ
  set M : ℝ≥0∞ := 2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T₂‖ₑ + B_K)
  have hM_lt : M < ∞ :=
    ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by finiteness)) eNorm_lt_top,
      (hormanderBound_ne_top (V := V) C δ).lt_top⟩)
  refine (TauCeti.bmoSeminorm_le fun x₀ r ↦ ?_).trans_lt hM_lt
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr]
  let Q := ball x₀ r; let Q2 := ball x₀ (2 * r); let N := Nat.floor (‖x₀‖ + 2 * r)
  let BN := ball (0 : V) ((2 : ℝ) ^ N); let BN1 := ball (0 : V) ((2 : ℝ) ^ (N + 1))
  have hQ2_sub : Q2 ⊆ BN := ball_subset_ball_zero_of_lt (lt_two_pow_floor _).le
  have hQ_sub_Q2 : Q ⊆ Q2 := ball_subset_ball (by linarith)
  have hQ_sub_BN : Q ⊆ BN := hQ_sub_Q2.trans hQ2_sub
  have hQ2_sub_BN1 : Q2 ⊆ BN1 :=
    hQ2_sub.trans (ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ N)))
  let χ_loc := indBallLp x₀ (2 * r)
  let a₀ : ℂ := (∫ y in BN1 \ Q2, K x₀ y) + (∫ y in BN1ᶜ, (K x₀ y - K 0 y)) - gluedT1Const K N
  have hT_sub := ae_apply_indLp_sdiff hrep_T₂ isOpen_ball hQ2_sub_BN1
    (coeFn_indBallLp (0 : V) _) (coeFn_indBallLp x₀ (2 * r))
  have hpt_bound : ∀ᵐ x ∂volume.restrict Q, ‖gluedT1Func K T₂ x - a₀‖ₑ ≤ ‖T₂ χ_loc x‖ₑ + B_K := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [gluedT1Func_ae_eq hK hrep_T₂ N, hT_sub] with x hbx hxT hxQ
    have hsub_Q2 : Q2ᶜ ⊆ {y : V | 2 * dist x x₀ < dist y x₀} := fun y hy ↦ by
      simp only [Q2, mem_compl_iff, mem_ball, not_lt, mem_ofPred_eq] at hy ⊢
      have hx' : dist x x₀ < r := hxQ; linarith
    have hx_eq : gluedT1Func K T₂ x - a₀ = T₂ χ_loc x + ∫ y in Q2ᶜ, (K x y - K x₀ y) := by
      have hTdiff := hxT (hQ_sub_Q2 hxQ)
      have hfin_ann : volume (BN1 \ Q2) < ∞ :=
        (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
      have hint_Kx := integrableOn_kernel_of_dist_ge hK
        (measurableSet_ball.diff measurableSet_ball) hfin_ann hr (x := x) fun y hy ↦ by
          have hy' : 2 * r ≤ dist y x₀ := not_lt.mp hy.2
          have hx' : dist x x₀ < r := hxQ
          linarith [dist_triangle y x x₀, dist_comm y x]
      have hint_Kx0 := integrableOn_kernel_of_dist_ge hK
        (measurableSet_ball.diff measurableSet_ball) hfin_ann (by positivity : 0 < 2 * r)
        (x := x₀) fun y hy ↦ by rw [dist_comm]; exact not_lt.mp hy.2
      have hQ2_split := setIntegral_compl_eq_sdiff_add_compl measurableSet_ball hQ2_sub_BN1
        (integrableOn_kernel_sub_of_subset_hormander hK hsub_Q2)
      have htail_diff : ∫ y in BN1ᶜ, (K x y - K x₀ y) =
          (∫ y in BN1ᶜ, (K x y - K 0 y)) - ∫ y in BN1ᶜ, (K x₀ y - K 0 y) := by
        rw [← integral_sub
          (integrableOn_kernel_sub_of_subset_hormander hK
            (compl_ball_two_pow_succ_subset (hQ_sub_BN hxQ)))
          (integrableOn_kernel_sub_of_subset_hormander hK
            (compl_ball_two_pow_succ_subset (hQ_sub_BN (mem_ball_self hr))))]
        exact integral_congr_ae (.of_forall fun y ↦ by ring)
      have hann_diff := integral_sub hint_Kx hint_Kx0
      rw [hbx (hQ_sub_BN hxQ)]; dsimp only [gluedT1Piece, a₀]
      linear_combination hTdiff - hQ2_split - hann_diff - htail_diff
    rw [hx_eq]
    exact (eNorm_add_le _ _).trans (add_le_add_right
      ((eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono_set hsub_Q2).trans (hormander_bound_kernel hK x x₀))) _)
  have hQ_int : IntegrableOn (gluedT1Func K T₂) Q volume :=
    (hb_loc.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  refine (TauCeti.setLAverage_enorm_sub_setAverage_le hQ_int a₀).trans (mul_le_mul_right ?_ 2)
  have hvol_Q2 : volume Q2 ≤ (2 ^ Module.finrank ℝ V : ℝ≥0∞) * volume Q := by
    by_cases hnt : Nontrivial V
    · rw [show Q2 = ball x₀ (2 * r) from rfl, Measure.addHaar_ball_mul volume x₀ zero_le_two r,
        Measure.addHaar_ball_center volume x₀ r, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hQ : Q = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x₀ ▸ mem_ball_self hr
      have hQ2 : Q2 = univ :=
        eq_univ_of_forall fun y ↦ Subsingleton.elim y x₀ ▸ mem_ball_self (by positivity)
      rw [hQ, hQ2, Module.finrank_zero_of_subsingleton, pow_zero, one_mul]
  have hχ_ae : (χ_loc : V → ℂ) =ᵐ[volume] Q2.indicator χ_loc :=
    (coeFn_indBallLp x₀ (2 * r)).mono fun y hy ↦ by
      by_cases hy2 : y ∈ Q2
      · rw [indicator_of_mem hy2]
      · rw [indicator_of_notMem hy2]; exact hy.trans (indicator_of_notMem hy2 _)
  have hχ_top : eLpNorm (χ_loc : V → ℂ) ∞ volume ≤ 1 := by
    rw [eLpNorm_congr_ae (coeFn_indBallLp x₀ (2 * r)),
      eLpNorm_exponent_top (aestronglyMeasurable_const.indicator measurableSet_ball),
      ← ENNReal.ofReal_one]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun y ↦ ?_)
    by_cases hy2 : y ∈ Q2
    · rw [indicator_of_mem hy2, norm_one]
    · rw [indicator_of_notMem hy2, norm_zero]; exact zero_le_one
  have hloc_avg : ⨍⁻ x in Q, ‖T₂ χ_loc x‖ₑ ≤
      (2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T₂‖ₑ := by
    have h1 := T₂.setLIntegral_enorm_apply_le_of_ae_eq_indicator_of_measure_le
      (f := χ_loc) (g := χ_loc) (s := Q2) (t := Q) (D := (2 ^ Module.finrank ℝ V : ℝ≥0∞))
      measurableSet_ball hχ_ae hvol_Q2 measure_ball_lt_top.ne
    rw [ENNReal.toReal_ofNat] at h1; rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul (h1.trans ?_)
    calc _ ≤ (2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T₂‖ₑ * 1 * volume Q := by gcongr
      _ = _ := by rw [mul_one]
  have hconst_avg : ⨍⁻ _ in Q, B_K ≤ B_K := by
    rw [setLAverage_eq, setLIntegral_const]; exact ENNReal.div_le_of_le_mul le_rfl
  calc ⨍⁻ x in Q, ‖gluedT1Func K T₂ x - a₀‖ₑ
      ≤ ⨍⁻ x in Q, (‖T₂ χ_loc x‖ₑ + B_K) := laverage_mono_ae hpt_bound
    _ = (⨍⁻ x in Q, ‖T₂ χ_loc x‖ₑ) + ⨍⁻ _ in Q, B_K := by
        rw [setLAverage_eq, lintegral_add_right _ measurable_const, ENNReal.add_div,
          ← setLAverage_eq, ← setLAverage_eq]
    _ ≤ (2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T₂‖ₑ + B_K :=
        add_le_add hloc_avg hconst_avg

private lemma integrableOn_kernel_mul_one_sub_cutoff
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {η : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ} (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1)
    {N : ℕ} {z : V} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ y ∈ ball (0 : V) ((2 : ℝ) ^ (N + 1)) \ ball x₀ (2 * R), d ≤ dist z y) :
    IntegrableOn (fun y ↦ K z y * (1 - (η y : ℂ)))
      (ball (0 : V) ((2 : ℝ) ^ (N + 1))) volume := by
  obtain ⟨Mη, hMη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  have h1η_meas : StronglyMeasurable (fun y : V ↦ (1 : ℂ) - (η y : ℂ)) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp η.continuous)).stronglyMeasurable
  have hbase := integrableOn_kernel_of_dist_ge hK (measurableSet_ball.diff measurableSet_ball)
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top) hd hdist
  refine Integrable.mono'
    ((integrable_indicator_iff (measurableSet_ball.diff measurableSet_ball)).mpr
      (hbase.norm.const_mul (1 + |Mη|)) |>.integrableOn)
    ((hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).mul
      h1η_meas).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
  by_cases hy2 : y ∈ ball x₀ (2 * R)
  · rw [hη y hy2]; simp only [Complex.ofReal_one, sub_self, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) y
  · rw [indicator_of_mem (show y ∈ ball (0 : V) ((2 : ℝ) ^ (N + 1)) \ ball x₀ (2 * R) from
      ⟨hy, hy2⟩), norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one, Complex.norm_real]
    exact add_le_add_right ((hMη y).trans (le_abs_self Mη)) 1

private lemma integrable_kernel_sub_cutoff_mul_test
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {ψ η : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ}
    (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R) (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    Integrable
      (fun x : V ↦ (∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))) * (ψ x : ℂ)) volume := by
  set B_K : ℝ≥0∞ := hormanderBound (V := V) C δ
  obtain ⟨Mη, hMη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  have h1η_bound : ∀ y : V, ‖(1 : ℂ) - (η y : ℂ)‖ ≤ 1 + |Mη| := fun y ↦
    (norm_sub_le _ _).trans (by
      rw [norm_one, Complex.norm_real]
      exact add_le_add_right ((hMη y).trans (le_abs_self Mη)) 1)
  have h1η_meas : StronglyMeasurable (fun y : V ↦ (1 : ℂ) - (η y : ℂ)) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp η.continuous)).stronglyMeasurable
  have hsm : StronglyMeasurable (fun x : V ↦ ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))) :=
    ((hK.2.1.sub (hK.2.1.comp_measurable (measurable_const.prodMk measurable_snd))).mul
      (h1η_meas.comp_measurable measurable_snd)).integral_prod_right'
  refine Integrable.mono'
    (((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm).const_mul
      ((1 + |Mη|) * B_K.toReal))
    (hsm.mul
      (Complex.continuous_ofReal.comp ψ.continuous).stronglyMeasurable).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  by_cases hxψ : x ∈ tsupport (ψ : V → ℝ)
  · have hxR : x ∈ ball x₀ R := hsupp hxψ
    have hS_m : MeasurableSet {y : V | 2 * dist x x₀ < dist y x₀} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    have hen : ‖∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))‖ₑ ≤
        ENNReal.ofReal (1 + |Mη|) * B_K :=
      (eNorm_integral_le_lintegral_eNorm _).trans <|
        (lintegral_mono (g := {y : V | 2 * dist x x₀ < dist y x₀}.indicator fun y ↦
          ENNReal.ofReal (1 + |Mη|) * ‖K x y - K x₀ y‖ₑ) fun y ↦ by
          by_cases hy2 : y ∈ ball x₀ (2 * R)
          · rw [hη y hy2]; simp
          · have hmem : y ∈ {y : V | 2 * dist x x₀ < dist y x₀} := by
              have hy' : 2 * R ≤ dist y x₀ := not_lt.mp hy2
              have hx' : dist x x₀ < R := hxR
              simpa only [mem_ofPred_eq] using show 2 * dist x x₀ < dist y x₀ by linarith
            rw [indicator_of_mem hmem, eNorm_mul, mul_comm]
            exact mul_le_mul_left
              (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1η_bound y)) _).trans <|
        by rw [lintegral_indicator hS_m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
           exact mul_le_mul_right (hormander_bound_kernel hK x x₀) _
    have hnorm : ‖∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))‖ ≤ (1 + |Mη|) * B_K.toReal := by
      rw [← toReal_eNorm, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + |Mη|),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hormanderBound_ne_top (V := V) C δ)) hen
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hxψ]

private lemma gluedT1Func_pairing_eq
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    (hpair : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ)
    (hrep_T₂ : ∀ (f : Lp ℂ 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ x, x ∉ s → T₂ f x = ∫ y : V, K x y * f y)
    {ψ η : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ} (hR : 0 < R)
    (hmean : ∫ x : V, ψ x = 0) (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R)
    (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    ∫ x : V, gluedT1Func K T₂ x * (ψ x : ℂ) =
      T η ψ + ∫ x : V, ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) := by
  obtain ⟨R₁, hR₁⟩ := η.hasCompactSupport.isCompact.isBounded.subset_ball (0 : V)
  let N := Nat.floor (max (‖x₀‖ + 2 * R) (max R₁ 0))
  let BN := ball (0 : V) ((2 : ℝ) ^ N); let BN1 := ball (0 : V) ((2 : ℝ) ^ (N + 1))
  have hlt_2N := lt_two_pow_floor (max (‖x₀‖ + 2 * R) (max R₁ 0))
  have hQ2_sub : ball x₀ (2 * R) ⊆ BN :=
    ball_subset_ball_zero_of_lt ((le_max_left _ _).trans hlt_2N.le)
  have hη_sub : tsupport (η : V → ℝ) ⊆ BN1 :=
    hR₁.trans (ball_subset_ball (((le_max_left R₁ 0).trans (le_max_right _ _)).trans
      (hlt_2N.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ N)))))
  let g : Lp ℂ 2 (volume : Measure V) :=
    indBallLp (0 : V) ((2 : ℝ) ^ (N + 1)) - testFunctionToLpComplex η
  have hg_ae : (g : V → ℂ) =ᵐ[volume] BN1.indicator (fun y ↦ (1 : ℂ) - (η y : ℂ)) := by
    filter_upwards [Lp.coeFn_sub (indBallLp (0 : V) _) (testFunctionToLpComplex η),
      coeFn_indBallLp (0 : V) _, coeFn_testFunctionToLpComplex η] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases hy : y ∈ BN1
    · dsimp only [BN1] at hy ⊢; simp [hy]
    · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_sub hm))
      dsimp only [BN1] at hy ⊢; simp [hy, hη0]
  let s : Set V := closedBall (0 : V) ((2 : ℝ) ^ (N + 1)) \ ball x₀ (2 * R)
  have hg_van : ∀ᵐ y, y ∉ s → g y = 0 := hg_ae.mono fun y hy hys ↦ by
    rw [hy]
    by_cases h1 : y ∈ BN1
    · simp [h1, hη y (by_contra fun hn ↦ hys ⟨ball_subset_closedBall h1, hn⟩)]
    · simp [h1]
  have hTg := hrep_T₂ g s ((isCompact_closedBall 0 _).diff isOpen_ball) hg_van
  let a₁ : ℂ := (∫ y in BN1, K x₀ y * (1 - (η y : ℂ))) +
    (∫ y in BN1ᶜ, (K x₀ y - K 0 y)) - gluedT1Const K N
  have hsub_x0 := compl_ball_two_pow_succ_subset (hQ2_sub (mem_ball_self (by positivity)))
  have hK_x0_int := integrableOn_kernel_mul_one_sub_cutoff hK hη (N := N) (z := x₀)
    (by positivity : 0 < 2 * R) fun y hy ↦ by rw [dist_comm]; exact not_lt.mp hy.2
  have hae_ident : ∀ᵐ x : V, gluedT1Func K T₂ x * (ψ x : ℂ) =
      T₂ (testFunctionToLpComplex η) x * (ψ x : ℂ) +
        (∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))) * (ψ x : ℂ) + a₁ * (ψ x : ℂ) := by
    filter_upwards [gluedT1Func_ae_eq hK hrep_T₂ N, hTg,
      Lp.coeFn_sub (T₂ (indBallLp (0 : V) _)) (T₂ (testFunctionToLpComplex η))]
      with x hbx hxT hsub
    by_cases hxψ : x ∈ tsupport (ψ : V → ℝ)
    · have hxR : x ∈ ball x₀ R := hsupp hxψ
      have hx2R : x ∈ ball x₀ (2 * R) := ball_subset_ball (by linarith) hxR
      have hxBN : x ∈ BN := hQ2_sub hx2R
      have hTdiff : T₂ (indBallLp (0 : V) ((2 : ℝ) ^ (N + 1))) x -
          T₂ (testFunctionToLpComplex η) x = ∫ y in BN1, K x y * (1 - (η y : ℂ)) := by
        rw [← Pi.sub_apply, ← hsub, ← map_sub, hxT (fun hm ↦ hm.2 hx2R),
          integral_congr_ae (hg_ae.mono fun y hy ↦ by rw [hy]),
          show (fun y : V ↦ K x y * BN1.indicator (fun z ↦ (1 : ℂ) - (η z : ℂ)) y) =
              BN1.indicator (fun y ↦ K x y * (1 - (η y : ℂ))) from funext fun y ↦ by
            by_cases hy : y ∈ BN1 <;> simp [hy]]
        exact integral_indicator measurableSet_ball
      have hKx_int := integrableOn_kernel_mul_one_sub_cutoff hK hη (N := N) (z := x) hR
        fun y hy ↦ by
          have hy' : 2 * R ≤ dist y x₀ := not_lt.mp hy.2
          have hx' : dist x x₀ < R := hxR
          linarith [dist_triangle y x x₀, dist_comm y x]
      have hsub_x := compl_ball_two_pow_succ_subset hxBN
      have htail_compl : IntegrableOn (fun y ↦ (K x y - K x₀ y) * (1 - (η y : ℂ))) BN1ᶜ volume :=
        ((integrableOn_kernel_sub_of_subset_hormander hK hsub_x).sub
          (integrableOn_kernel_sub_of_subset_hormander hK hsub_x0)).congr_fun
          (fun y hy ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_sub hm))]; simp)
          measurableSet_ball.compl
      have hBN_int : IntegrableOn (fun y ↦ (K x y - K x₀ y) * (1 - (η y : ℂ))) BN1 volume :=
        (hKx_int.sub hK_x0_int).congr (.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
      have hall_int : Integrable (fun y ↦ (K x y - K x₀ y) * (1 - (η y : ℂ))) volume := by
        rw [← integrableOn_univ, ← union_compl_self BN1]; exact hBN_int.union htail_compl
      have hsplit_all := (integral_add_compl (s := BN1) measurableSet_ball hall_int).symm
      have hBN_diff : ∫ y in BN1, (K x y - K x₀ y) * (1 - (η y : ℂ)) =
          (∫ y in BN1, K x y * (1 - (η y : ℂ))) - ∫ y in BN1, K x₀ y * (1 - (η y : ℂ)) := by
        rw [← integral_sub hKx_int hK_x0_int]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
      have hcompl_diff : ∫ y in BN1ᶜ, (K x y - K x₀ y) * (1 - (η y : ℂ)) =
          (∫ y in BN1ᶜ, (K x y - K 0 y)) - ∫ y in BN1ᶜ, (K x₀ y - K 0 y) := by
        rw [← integral_sub (integrableOn_kernel_sub_of_subset_hormander hK hsub_x)
          (integrableOn_kernel_sub_of_subset_hormander hK hsub_x0)]
        exact setIntegral_congr_fun measurableSet_ball.compl fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_sub hm))]; simp
      have hbx_eq : gluedT1Func K T₂ x = T₂ (testFunctionToLpComplex η) x +
          (∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))) + a₁ := by
        rw [hbx hxBN]; dsimp only [gluedT1Piece, a₁]
        linear_combination hTdiff - hsplit_all - hBN_diff - hcompl_diff
      rw [hbx_eq]; ring
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  have hint1 : Integrable (fun x : V ↦ T₂ (testFunctionToLpComplex η) x * (ψ x : ℂ)) volume := by
    simpa only [Complex.real_smul, mul_comm] using
      ((Lp.memLp (T₂ (testFunctionToLpComplex η))).locallyIntegrable
        (by norm_num)).integrable_smul_left_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
  have hint2 := integrable_kernel_sub_cutoff_mul_test hK hsupp hη
  have hint12 : Integrable (fun x : V ↦ T₂ (testFunctionToLpComplex η) x * (ψ x : ℂ) +
      (∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ))) * (ψ x : ℂ)) volume := hint1.add hint2
  have hint3 : Integrable (fun x : V ↦ a₁ * (ψ x : ℂ)) volume :=
    ((Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)).const_mul a₁
  rw [integral_congr_ae hae_ident, integral_add hint12 hint3, integral_add hint1 hint2]
  have hmean_c : ∫ x : V, a₁ * (ψ x : ℂ) = 0 := by
    rw [integral_const_mul, show ∫ x : V, (ψ x : ℂ) = Complex.ofRealCLM (∫ x : V, ψ x) from
      Complex.ofRealCLM.integral_comp_comm
        (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport),
      hmean, map_zero, mul_zero]
  rw [hmean_c, add_zero, ← lpToDistribution_apply, ← hpair η ψ]
  congr 1; exact integral_congr_ae (.of_forall fun x ↦ (integral_mul_const _ _).symm)

/-- **Necessary direction of the David–Journé $T(1)$ Theorem (under standard Lean axioms)**: if a
continuous
distributional operator `T : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` is associated off the diagonal with a
standard Calderón–Zygmund kernel `K` and admits a bounded `ℂ`-linear extension `T₂` on `L²(V; ℂ)`,
then `T(1) ∈ BMO(V)`. -/
theorem hasT1InBMO_of_L2_extension
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasOffDiagonalKernelRep T K)
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (hpair : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) :
    HasT1InBMO T K := by
  have hCZ := isCalderonZygmundOperator_of_distributional_pairing hK hrep
    (fun φ ψ ↦ (lpToDistribution_apply _ _).symm.trans (hpair φ ψ).symm)
  have hrep_T₂ : ∀ (f : Lp ℂ 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ x, x ∉ s → T₂ f x = ∫ y : V, K x y * f y := fun f s hs hf ↦
    (hCZ.2.1 f s hs hf).mono fun x hx hxs ↦ by
      simpa only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] using hx hxs
  exact ⟨gluedT1Func K T₂, gluedT1Func_memBMO hK hrep_T₂,
    fun ψ η x₀ R hR hmean hsupp hη ↦
      gluedT1Func_pairing_eq hK hpair hrep_T₂ hR hmean hsupp hη⟩

/-- **Necessary direction for the transpose (under standard Lean axioms)**: if `T` is associated
off the diagonal
with a standard Calderón–Zygmund kernel `K` and admits a bounded `ℂ`-linear extension `T₂` on
`L²(V; ℂ)`, then `T^t(1) ∈ BMO(V)`. -/
theorem hasTransposeT1InBMO_of_L2_extension
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasOffDiagonalKernelRep T K)
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (hpair : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) :
    HasTransposeT1InBMO T K :=
  hasT1InBMO_distOpTranspose_iff.mp <|
    hasT1InBMO_of_L2_extension hK.swap (hasOffDiagonalKernelRep_distOpTranspose hK hrep)
      (lpOpTranspose T₂) fun φ ψ ↦ by
        rw [distOpTranspose_apply, hpair ψ φ, lpToDistribution_lpOpTranspose]

end NecessaryDirection

/-! ### 4. Full Characterization, Uniqueness, Transpose Transfer, and Sharp $A_2$ Corollaries -/

section FullCorollaries

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
  (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
  {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
  (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasOffDiagonalKernelRep T K)

include hK hrep

/-- **Full Necessary-and-Sufficient David–Journé $T(1)$ Characterization**: a distributional
operator `T : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` associated off the diagonal with a standard
Calderón–Zygmund kernel `K` extends to a bounded complex-linear operator on `L²(V; ℂ)` if and only
if it satisfies the Weak Boundedness Property together with `T(1) ∈ BMO(V)` and
`T^t(1) ∈ BMO(V)`. -/
theorem david_journe_T1_iff :
    (∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) ↔
      HasWeakBoundednessProperty T ∧ HasT1InBMO T K ∧ HasTransposeT1InBMO T K := by
  refine ⟨fun ⟨T₂, hpair⟩ ↦
    ⟨hasWeakBoundednessProperty_of_L2_bounded T₂ fun φ ψ ↦
        (lpToDistribution_apply _ _).symm.trans (hpair φ ψ).symm,
      hasT1InBMO_of_L2_extension hK hrep T₂ hpair,
      hasTransposeT1InBMO_of_L2_extension hK hrep T₂ hpair⟩,
    fun ⟨hwbp, hT1, hT1t⟩ ↦ ?_⟩
  obtain ⟨T₂, hpair⟩ := david_journe_T1_exists_L2_extension T hK hrep hwbp hT1 hT1t
  exact ⟨T₂, fun φ ψ ↦ (hpair φ ψ).symm.trans (lpToDistribution_apply _ _).symm⟩

/-- **Existence and Uniqueness of the David–Journé $L^2$ Extension**: under the David–Journé $T(1)$
hypotheses, there exists a unique bounded complex-linear operator `T₂ : Lp ℂ 2 volume →L[ℂ]
Lp ℂ 2 volume` agreeing with `T` in the distributional pairing on real test functions. -/
theorem david_journe_T1_existsUnique_L2_extension
    (hwbp : HasWeakBoundednessProperty T) (hT1 : HasT1InBMO T K) (hT1t : HasTransposeT1InBMO T K) :
    ∃! T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ := by
  obtain ⟨T₂, hpair⟩ := david_journe_T1_exists_L2_extension T hK hrep hwbp hT1 hT1t
  refine ⟨T₂, fun φ ψ ↦ (hpair φ ψ).symm.trans (lpToDistribution_apply _ _).symm,
    fun S hS ↦ eq_of_distributional_pairing_eq fun φ ψ ↦ ?_⟩
  rw [← hS φ ψ, ← hpair φ ψ, lpToDistribution_apply]

/-- **Antisymmetric David–Journé $T(1)$ Equivalence**: when both `T` and `K` are antisymmetric,
`L²`-extendability is equivalent to `HasWeakBoundednessProperty T ∧ HasT1InBMO T K` (without
separately checking `T^t(1) ∈ BMO`). -/
theorem david_journe_T1_antisymmetric_iff
    (hT_anti : ∀ φ ψ, T φ ψ = -T ψ φ) (hK_anti : ∀ x y, K y x = -K x y) :
    (∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) ↔
      HasWeakBoundednessProperty T ∧ HasT1InBMO T K :=
  (david_journe_T1_iff T hK hrep).trans
    ⟨fun ⟨hwbp, hT1, _⟩ ↦ ⟨hwbp, hT1⟩,
      fun ⟨hwbp, hT1⟩ ↦ ⟨hwbp, hT1, hT1.hasTransposeT1InBMO_of_antisymm hT_anti hK_anti⟩⟩

/-- **Sharp Weighted $A_2$ Bound from David–Journé + Hytönen**: the unique $L^2$ extension of a
David–Journé $T(1)$ operator satisfies the linear-$[w]_{A_2}$ weighted $L^2(w)$ estimate for every
Muckenhoupt $A_2$ weight `w`. -/
theorem david_journe_T1_weighted_A2
    (hwbp : HasWeakBoundednessProperty T) (hT1 : HasT1InBMO T K) (hT1t : HasTransposeT1InBMO T K) :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (A : ℝ≥0),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) ∧
      ∀ (w : V → ℝ≥0∞), IsMuckenhouptWeight (volume : Measure V) 2 w →
        ∀ f : Lp ℂ 2 (volume : Measure V),
          (∫⁻ x, ‖T₂ f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
            (A : ℝ≥0∞) * muckenhouptConst (volume : Measure V) 2 w *
              (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  obtain ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  obtain ⟨A, hA⟩ := hytonen_sharp_A2_calderonZygmund (T₂.restrictScalars ℝ) hCZ
  exact ⟨T₂, A, fun φ ψ ↦ (hpair φ ψ).symm.trans (lpToDistribution_apply _ _).symm, hA⟩

/-- **David–Journé $T(1)$ Transpose Transfer**: under the David–Journé $T(1)$ hypotheses on `T`,
the distributional transpose `distOpTranspose T` admits a unique bounded $L^2$ extension which is
a Calderón–Zygmund operator associated with the swapped kernel `(x, y) ↦ K y x • id_ℂ`. -/
theorem david_journe_T1_transpose
    (hwbp : HasWeakBoundednessProperty T) (hT1 : HasT1InBMO T K) (hT1t : HasTransposeT1InBMO T K) :
    ∃! T₂t : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        distOpTranspose T φ ψ = lpToDistribution (T₂t (testFunctionToLpComplex φ)) ψ) ∧
      IsCalderonZygmundOperator (T₂t.restrictScalars ℝ)
        (fun x y ↦ K y x • ContinuousLinearMap.id ℝ ℂ) := by
  obtain ⟨T₂t, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator (distOpTranspose T)
    hK.swap (hasOffDiagonalKernelRep_distOpTranspose hK hrep) hwbp.distOpTranspose
    (hasT1InBMO_distOpTranspose_iff.mpr hT1t) (hasTransposeT1InBMO_distOpTranspose_iff.mpr hT1)
  refine ⟨T₂t, ⟨fun φ ψ ↦ (hpair φ ψ).symm.trans (lpToDistribution_apply _ _).symm, hCZ⟩,
    fun S hS ↦ eq_of_distributional_pairing_eq fun φ ψ ↦ ?_⟩
  rw [← hS.1 φ ψ, ← hpair φ ψ, lpToDistribution_apply]

/-- **David–Journé $T(1)$ Atomic Hardy Boundedness ($H^1_{\mathrm{at}}(V) \to L^1(V)$)**: the
unique $L^2$ extension of a David–Journé $T(1)$ operator maps all `(1, q)`-atoms (`2 ≤ q ≤ ∞`)
uniformly into `L¹(V)`. -/
theorem david_journe_T1_hardyAtom_L1
    (hwbp : HasWeakBoundednessProperty T) (hT1 : HasT1InBMO T K) (hT1t : HasTransposeT1InBMO T K) :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (M : ℝ≥0),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) ∧
      ∀ {q : ℝ≥0∞} (hq : 2 ≤ q) {a : V → ℂ} (ha : IsBallHardyAtom (volume : Measure V) q a),
        ∫⁻ x, ‖T₂ ((ha.memLp_two hq).toLp a) x‖ₑ ≤ M := by
  obtain ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  obtain ⟨M, hM⟩ := hCZ.exists_lintegral_enorm_le_of_isBallHardyAtom
  exact ⟨T₂, M, fun φ ψ ↦ (hpair φ ψ).symm.trans (lpToDistribution_apply _ _).symm, hM⟩

/-- **David–Journé $T(1)$ BMO Commutator Boundedness**: for every `1 < p < ∞`, the unique $L^2$
extension `T₂` of a David–Journé $T(1)$ operator satisfies the Coifman–Rochberg–Weiss $L^p$
commutator estimate `‖[b, T₂] f‖_p ≤ C * ‖b‖_{BMO} * ‖f‖_p` for all `b ∈ BMO(V; ℂ)`. -/
theorem david_journe_T1_commutator_Lp
    (hwbp : HasWeakBoundednessProperty T) (hT1 : HasT1InBMO T K) (hT1t : HasTransposeT1InBMO T K)
    {p : ℝ} (hp : 1 < p) :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (A : ℝ≥0),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) ∧
      ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
        ∀ (f : Lp ℂ 2 (volume : Measure V)) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
          eLpNorm (fun x ↦ b x * T₂ f x - T₂ (hbf.toLp _) x) (ENNReal.ofReal p) volume ≤
            A * TauCeti.bmoSeminorm b volume * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  obtain ⟨A, hA⟩ := hCZ.exists_commutator_eLpNorm_le hp
  exact ⟨T₂, A, fun φ ψ ↦ (hpair φ ψ).symm.trans (lpToDistribution_apply _ _).symm, hA⟩

end FullCorollaries

/-! ### 5. standard Lean axioms Hilbert Base-Case Witnesses -/

section HilbertWitnesses

/-- **Base-Case (under standard Lean axioms) Witness**: the distributional Hilbert transform
satisfies
`T(1) ∈ BMO(ℝ)` with respect to the Hilbert kernel `(x, y) ↦ (π (x - y))⁻¹`. -/
theorem hasT1InBMO_hilbertDistOp :
    HasT1InBMO hilbertDistOp (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ)) :=
  hasT1InBMO_of_L2_extension isStandardCZKernel_hilbertKernel
    hasOffDiagonalKernelRep_hilbertDistOp hilbertTransform fun _ _ ↦ rfl

/-- **Base-Case (under standard Lean axioms) Witness**: the distributional Hilbert transform
satisfies
`T^t(1) ∈ BMO(ℝ)` with respect to the Hilbert kernel `(x, y) ↦ (π (x - y))⁻¹`. -/
theorem hasTransposeT1InBMO_hilbertDistOp :
    HasTransposeT1InBMO hilbertDistOp (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ)) :=
  hasTransposeT1InBMO_of_L2_extension isStandardCZKernel_hilbertKernel
    hasOffDiagonalKernelRep_hilbertDistOp hilbertTransform fun _ _ ↦ rfl

/-- **standard Lean axioms Uniqueness Witness**: any bounded complex-linear operator on `L²(ℝ;
ℂ)` whose
distributional pairing agrees with `hilbertDistOp` equals `hilbertTransform`. -/
theorem eq_hilbertTransform_of_distributional_pairing
    {T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hpair : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      hilbertDistOp φ ψ = lpToDistribution (T₂ (testFunctionToLpComplex φ)) ψ) :
    T₂ = hilbertTransform :=
  eq_of_distributional_pairing_eq fun φ ψ ↦ (hpair φ ψ).symm

end HilbertWitnesses

end MeasureTheory

end
