module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Partial Integral Operators and Three-Particle Model Operators on Product $L^2$ Spaces

Operator-theoretic infrastructure for continuous multiplication operators, continuous-kernel
Hilbert–Schmidt integral operators, partial integral operators on product $L^2$ spaces,
fiber-multiplication and channel operators, and three-particle model operators
$H = H_0 - (T_1 + T_2)$, where $H_0$ multiplies by $k_0 \in C(\Omega_1 \times \Omega_2, \mathbb{R})$
and $T_1 = K_1 \mathbin{\widehat{\otimes}} I$, $T_2 = I \mathbin{\widehat{\otimes}} K_2$ are
conjugated across `HilbertTensor.fubiniIsometry`.

All constructions build on canonical `Lp.multiplicationOperator`, `hilbertSchmidtIntegralCLM`,
`compKernelL2`, `HilbertTensor.fubiniIsometry`, `HilbertTensor.mapL`,
`ContinuousLinearMap.essentialSpectrum`, and `MeasureTheory.IsAtomless` APIs with minimal
hypotheses (`CompactSpace` + `OpensMeasurableSpace`, no metric assumption, `SigmaFinite` /
`IsSemifinite` / `IsAtomless` where finiteness is unneeded), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Atomless $L^2$ helpers**: `exists_pairwiseDisjoint_pos_measure_subset`,
  `exists_orthonormal_of_pairwiseDisjoint`, `exists_orthonormal_supported_in`,
  `not_finiteDimensional_lp_two_of_isAtomless`.
- **Continuous real multiplication**: `memLp_top_continuousMap`, `continuousRealToLpTop`,
  `continuousRealMulCLM`, algebraic/adjoint/norm/quadratic-form API,
  `spectrum_continuousRealMulCLM`, `essentialSpectrum_continuousRealMulCLM`.
- **Continuous kernel integral operator (`[RCLike 𝕜]`)**: `adjointContinuousKernel`,
  `continuousKernelToL2`, `continuousKernelCLM`, `isCompactOperator_continuousKernelCLM`,
  `adjoint_continuousKernelCLM`, `isSelfAdjoint_continuousKernelCLM_of_hermitian`,
  `isSelfAdjoint_continuousKernelCLM_ofReal_of_symm`.
- **Partial, fiber-multiplication, channel, and three-particle operators**: `partialLeftCLM`,
  `partialRightCLM`, `partialSumCLM`, `fiberMulLeftCLM`, `fiberMulRightCLM`, `channelLeftCLM`,
  `channelRightCLM`, `threeParticleModelCLM`, Fubini conjugation, commutation laws, Hilbert–Schmidt
  and continuous-kernel a.e. integral formulas, and positivity / Loewner monotonicity.
- **Unit-interval compact measure**: `unitIccSubtypeMeasure` with `IsProbabilityMeasure`,
  `IsAtomless`, and `IsOpenPosMeasure` instances.

## References

- L. D. Faddeev and S. P. Merkuriev, *Quantum Scattering Theory for Several Particle Systems*,
  Springer, 1993, DOI `10.1007/978-94-017-2832-4`.
- T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  DOI `10.1007/978-3-642-66282-9`.
- B. Simon, *Trace Ideals and Their Applications*, AMS, 2010, DOI `10.1090/surv/120`.
- S. Weinberg, *Systematic Solution of Multiparticle Scattering Problems*, Phys. Rev. 133 (1964),
  1B, B232–B256, DOI `10.1103/physrev.133.b232`.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate TensorProduct

namespace PaperLib.MeasureTheory

/-! ### Atomless $L^2$ helpers -/

section AtomlessLp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exists_disjoint_split_lt_top [IsAtomless μ] {s : Set Ω}
    (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s < ∞) :
    ∃ A R : Set Ω, MeasurableSet A ∧ MeasurableSet R ∧ A ⊆ s ∧ R ⊆ s ∧
      Disjoint A R ∧ 0 < μ A ∧ μ A < ∞ ∧ 0 < μ R ∧ μ R < ∞ := by
  obtain ⟨A, hAm, hAs, hApos, hAlt⟩ := IsAtomless.exists_lt_lt hs hpos
  have hAfin : μ A < ∞ := hAlt.trans hfin
  refine ⟨A, s \ A, hAm, hs.diff hAm, hAs, Set.sdiff_subset, disjoint_sdiff_self_right, hApos,
    hAfin, ?_, (measure_mono Set.sdiff_subset).trans_lt hfin⟩
  rw [measure_sdiff hAs hAm.nullMeasurableSet hAfin.ne]; exact tsub_pos_of_lt hAlt

private noncomputable def atomlessSplitChain [IsAtomless μ] {s : Set Ω}
    (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s < ∞) :
    ℕ → {R : Set Ω // MeasurableSet R ∧ R ⊆ s ∧ 0 < μ R ∧ μ R < ∞}
  | 0 => ⟨s, hs, Set.Subset.rfl, hpos, hfin⟩
  | n + 1 =>
    let cur := atomlessSplitChain hs hpos hfin n
    let hR := Classical.choose_spec
      (exists_disjoint_split_lt_top cur.property.1 cur.property.2.2.1 cur.property.2.2.2)
    let hspec := Classical.choose_spec hR
    ⟨Classical.choose hR, hspec.2.1, hspec.2.2.2.1.trans cur.property.2.1,
      hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2⟩

/-- Given an atomless measure `μ` and a measurable set `s` of positive measure, there exists a
sequence `A : ℕ → Set Ω` of pairwise disjoint measurable subsets of `s` with positive finite
measure `0 < μ (A n) < ∞`. -/
theorem exists_pairwiseDisjoint_pos_measure_subset [IsAtomless μ] {s : Set Ω}
    (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧ (∀ n, A n ⊆ s) ∧
      Pairwise (Disjoint on A) ∧ ∀ n, 0 < μ (A n) ∧ μ (A n) < ∞ := by
  obtain ⟨s₀, hs₀, hs₀s, hpos₀, hfin₀⟩ := IsSemifinite.exists_pos_lt_top hs hpos
  let chain := atomlessSplitChain hs₀ hpos₀ hfin₀
  let step (n : ℕ) :=
    exists_disjoint_split_lt_top (chain n).property.1 (chain n).property.2.2.1
        (chain n).property.2.2.2
  have hspec (n : ℕ) := Classical.choose_spec (Classical.choose_spec (step n))
  have hR_eq (n : ℕ) : (chain (n + 1)).val =
      Classical.choose (Classical.choose_spec (step n)) := rfl
  have hanti : Antitone (fun n ↦ (chain n).val) :=
    antitone_nat_of_succ_le fun n ↦ (hR_eq n).symm ▸ (hspec n).2.2.2.1
  exact ⟨fun n ↦ Classical.choose (step n), fun n ↦ (hspec n).1,
    fun n ↦ ((hspec n).2.2.1.trans (chain n).property.2.1).trans hs₀s,
    Pairwise.of_lt fun m n hmn ↦
      ((hR_eq m).symm ▸ (hspec m).2.2.2.2.1).mono_right ((hspec n).2.2.1.trans (hanti hmn)),
    fun n ↦ ⟨(hspec n).2.2.2.2.2.1, (hspec n).2.2.2.2.2.2.1⟩⟩

/-- Normalized indicators of pairwise disjoint measurable subsets of `s` with positive finite
measure form an orthonormal sequence in `Lp 𝕜 2 μ` vanishing a.e. outside `s`. -/
theorem exists_orthonormal_of_pairwiseDisjoint (𝕜 : Type*) [RCLike 𝕜] {s : Set Ω}
    {A : ℕ → Set Ω} (hAm : ∀ n, MeasurableSet (A n)) (hAs : ∀ n, A n ⊆ s)
    (hdisj : Pairwise (Disjoint on A)) (hpos : ∀ n, 0 < μ (A n)) (hfin : ∀ n, μ (A n) < ∞) :
    ∃ u : ℕ → Lp 𝕜 2 μ, Orthonormal 𝕜 u ∧ ∀ n, ∀ᵐ x ∂μ, x ∉ s → u n x = 0 := by
  let f : ℕ → Lp 𝕜 2 μ := fun n ↦ indicatorConstLp 2 (hAm n) (hfin n).ne (1 : 𝕜)
  have hf_pos (n : ℕ) : 0 < ‖f n‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hpos n).ne' (hfin n).ne) _
  let u : ℕ → Lp 𝕜 2 μ := fun n ↦ ((‖f n‖ : 𝕜)⁻¹) • f n
  refine ⟨u, orthonormal_iff_ite.mpr fun m n ↦ ?_, fun n ↦ ?_⟩
  · by_cases hmn : m = n
    · subst hmn
      have hnorm : ‖u m‖ = 1 := by
        dsimp [u]
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hf_pos m),
          inv_mul_cancel₀ (hf_pos m).ne']
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    · simp only [hmn, ↓reduceIte, u, inner_smul_left, inner_smul_right]
      have h0 : ⟪f m, f n⟫_𝕜 = 0 := by
        rw [L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hAm m) (hμs := (hfin m).ne)
            (c := (1 : 𝕜)),
          indicatorConstLp_coeFn (p := 2) (hs := hAm n) (hμs := (hfin n).ne) (c := (1 : 𝕜))]
          with x hxm hxn
        rw [hxm, hxn]
        by_cases hx : x ∈ A m
        · simp [Set.indicator_of_mem hx,
            Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hmn) hx)]
        · simp [Set.indicator_of_notMem hx]
      rw [h0, mul_zero, mul_zero]
  · filter_upwards [Lp.coeFn_smul ((‖f n‖ : 𝕜)⁻¹) (f n),
      indicatorConstLp_coeFn (p := 2) (hs := hAm n) (hμs := (hfin n).ne) (c := (1 : 𝕜))]
      with x hxsmul hxf hxs
    dsimp only [u]
    rw [hxsmul, Pi.smul_apply, hxf, Set.indicator_of_notMem fun h ↦ hxs (hAs n h), smul_zero]

/-- For an atomless measure `μ` and any measurable set `s` of positive measure, there exists an
orthonormal sequence `u : ℕ → Lp 𝕜 2 μ` vanishing a.e. outside `s`. -/
theorem exists_orthonormal_supported_in (𝕜 : Type*) [RCLike 𝕜] [IsAtomless μ] {s : Set Ω}
    (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ u : ℕ → Lp 𝕜 2 μ, Orthonormal 𝕜 u ∧ ∀ n, ∀ᵐ x ∂μ, x ∉ s → u n x = 0 := by
  obtain ⟨A, hAm, hAs, hdisj, hmeas⟩ := exists_pairwiseDisjoint_pos_measure_subset hs hpos
  exact exists_orthonormal_of_pairwiseDisjoint 𝕜 hAm hAs hdisj
    (fun n ↦ (hmeas n).1) (fun n ↦ (hmeas n).2)

/-- For any nonzero atomless measure `μ`, the Hilbert space `Lp 𝕜 2 μ` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two_of_isAtomless (𝕜 : Type*) [RCLike 𝕜]
    [IsAtomless μ] [NeZero μ] : ¬ FiniteDimensional 𝕜 (Lp 𝕜 2 μ) := by
  intro _
  have hpos : 0 < μ Set.univ := pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
  obtain ⟨u, hu, _⟩ := exists_orthonormal_supported_in (μ := μ) 𝕜 MeasurableSet.univ hpos
  have : Finite ℕ := LinearIndependent.finite hu.linearIndependent
  exact not_finite ℕ

end AtomlessLp

/-! ### Continuous real multiplication operators on $L^2(\mu; \mathbb{C})$ -/

section ContinuousRealMul
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- Every continuous function from a compact `OpensMeasurableSpace` into a second-countable
normed group belongs to `MemLp · ∞ μ` for an arbitrary measure `μ`. -/
theorem memLp_top_continuousMap {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (μ : Measure Ω) (f : C(Ω, E)) : MemLp f ∞ μ :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)

private noncomputable def continuousComplexToLpTop (μ : Measure Ω) (f : C(Ω, ℂ)) : Lp ℂ ∞ μ :=
  (memLp_top_continuousMap μ f).toLp f

private theorem coeFn_continuousComplexToLpTop (μ : Measure Ω) (f : C(Ω, ℂ)) :
    (continuousComplexToLpTop μ f : Ω → ℂ) =ᵐ[μ] f :=
  MemLp.coeFn_toLp (memLp_top_continuousMap μ f)

/-- Lift a continuous real-valued function on a compact space `Ω` to `Lp ℂ ∞ μ`. -/
def continuousRealToLpTop (μ : Measure Ω) (g : C(Ω, ℝ)) : Lp ℂ ∞ μ :=
  (memLp_top_continuousMap μ
    (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ g)).toLp
    (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ g)

/-- Definitional unfolding of `continuousRealToLpTop`. -/
theorem continuousRealToLpTop_def (μ : Measure Ω) (g : C(Ω, ℝ)) :
    continuousRealToLpTop μ g =
      (memLp_top_continuousMap μ
        (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ g)).toLp
        (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ g) := by rfl

/-- Almost-everywhere representative of `continuousRealToLpTop μ g`. -/
theorem coeFn_continuousRealToLpTop (μ : Measure Ω) (g : C(Ω, ℝ)) :
    (continuousRealToLpTop μ g : Ω → ℂ) =ᵐ[μ] fun x ↦ (g x : ℂ) :=
  MemLp.coeFn_toLp (memLp_top_continuousMap μ
    (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ g))

@[simp, grind =] theorem continuousRealToLpTop_zero (μ : Measure Ω) :
    continuousRealToLpTop μ (0 : C(Ω, ℝ)) = 0 := Lp.ext <| by
  filter_upwards [coeFn_continuousRealToLpTop μ 0, Lp.coeFn_zero ℂ ∞ μ] with x hx hz
  rw [hx, hz]; simp

@[simp, grind =] theorem continuousRealToLpTop_add (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    continuousRealToLpTop μ (g₁ + g₂) =
      continuousRealToLpTop μ g₁ + continuousRealToLpTop μ g₂ := Lp.ext <| by
  filter_upwards [coeFn_continuousRealToLpTop μ (g₁ + g₂), coeFn_continuousRealToLpTop μ g₁,
    coeFn_continuousRealToLpTop μ g₂,
    Lp.coeFn_add (continuousRealToLpTop μ g₁) (continuousRealToLpTop μ g₂)] with x h12 h1 h2 ha
  rw [h12, ha, Pi.add_apply, h1, h2]; simp

@[simp, grind =] theorem continuousRealToLpTop_sub (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    continuousRealToLpTop μ (g₁ - g₂) =
      continuousRealToLpTop μ g₁ - continuousRealToLpTop μ g₂ := Lp.ext <| by
  filter_upwards [coeFn_continuousRealToLpTop μ (g₁ - g₂), coeFn_continuousRealToLpTop μ g₁,
    coeFn_continuousRealToLpTop μ g₂,
    Lp.coeFn_sub (continuousRealToLpTop μ g₁) (continuousRealToLpTop μ g₂)] with x h12 h1 h2 hs
  rw [h12, hs, Pi.sub_apply, h1, h2]; simp

@[simp, grind =] theorem continuousRealToLpTop_smul (μ : Measure Ω) (c : ℝ) (g : C(Ω, ℝ)) :
    continuousRealToLpTop μ (c • g) = (c : ℂ) • continuousRealToLpTop μ g := Lp.ext <| by
  filter_upwards [coeFn_continuousRealToLpTop μ (c • g), coeFn_continuousRealToLpTop μ g,
    Lp.coeFn_smul (c : ℂ) (continuousRealToLpTop μ g)] with x hcg hg hs
  rw [hcg, hs, Pi.smul_apply, hg]; simp

@[simp, grind =] theorem continuousRealToLpTop_mul (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    continuousRealToLpTop μ (g₁ * g₂) =
      continuousRealToLpTop μ g₁ * continuousRealToLpTop μ g₂ := Lp.ext <| by
  filter_upwards [coeFn_continuousRealToLpTop μ (g₁ * g₂), coeFn_continuousRealToLpTop μ g₁,
    coeFn_continuousRealToLpTop μ g₂,
    Lp.coeFn_mul (continuousRealToLpTop μ g₁) (continuousRealToLpTop μ g₂)] with x h12 h1 h2 hm
  rw [h12, hm, Pi.mul_apply, h1, h2]; simp

@[simp, grind =] theorem star_continuousRealToLpTop (μ : Measure Ω) (g : C(Ω, ℝ)) :
    star (continuousRealToLpTop μ g) = continuousRealToLpTop μ g := Lp.ext <| by
  filter_upwards [Lp.coeFn_star (continuousRealToLpTop μ g),
    coeFn_continuousRealToLpTop μ g] with x hstar hg
  rw [hstar, Pi.star_apply, hg]; simp

/-- The $L^\infty$ norm of `continuousRealToLpTop μ g` is bounded by the sup norm `‖g‖`. -/
theorem norm_continuousRealToLpTop_le (μ : Measure Ω) (g : C(Ω, ℝ)) :
    ‖continuousRealToLpTop μ g‖ ≤ ‖g‖ := by
  refine Lp.norm_le_of_ae_bound_top (norm_nonneg g) ?_
  filter_upwards [coeFn_continuousRealToLpTop μ g] with x hx
  rw [hx, Complex.norm_real]; exact ContinuousMap.norm_coe_le_norm g x

/-- On a space with an open-positive measure, `continuousRealToLpTop μ` is norm-preserving. -/
theorem norm_continuousRealToLpTop_eq (μ : Measure Ω) [μ.IsOpenPosMeasure] (g : C(Ω, ℝ)) :
    ‖continuousRealToLpTop μ g‖ = ‖g‖ := by
  refine le_antisymm (norm_continuousRealToLpTop_le μ g)
    ((ContinuousMap.norm_le g (norm_nonneg _)).mpr fun x ↦ ?_)
  by_contra hlt; push Not at hlt
  let U : Set Ω := {y | ‖continuousRealToLpTop μ g‖ < ‖g y‖}
  have hU_pos : 0 < μ U := (isOpen_lt continuous_const g.continuous.norm).measure_pos μ ⟨x, hlt⟩
  have hae : ∀ᵐ y ∂μ, ‖g y‖ ≤ ‖continuousRealToLpTop μ g‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top (continuousRealToLpTop μ g),
      coeFn_continuousRealToLpTop μ g] with y hle hy
    simpa [hy, Complex.norm_real] using hle
  have hsub : U ⊆ {y | ¬ ‖g y‖ ≤ ‖continuousRealToLpTop μ g‖} := fun y hy hle ↦
    not_lt_of_ge hle hy
  exact hU_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- Multiplication operator on `Lp ℂ 2 μ` associated with a continuous real-valued symbol
`g : C(Ω, ℝ)` on a compact space `Ω`. -/
def continuousRealMulCLM (μ : Measure Ω) (g : C(Ω, ℝ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Lp.multiplicationOperator (continuousRealToLpTop μ g)

/-- Definitional unfolding of `continuousRealMulCLM`. -/
theorem continuousRealMulCLM_def (μ : Measure Ω) (g : C(Ω, ℝ)) :
    continuousRealMulCLM μ g = Lp.multiplicationOperator (continuousRealToLpTop μ g) := by rfl

/-- Almost-everywhere action of `continuousRealMulCLM μ g`. -/
theorem continuousRealMulCLM_ae (μ : Measure Ω) (g : C(Ω, ℝ)) (f : Lp ℂ 2 μ) :
    (continuousRealMulCLM μ g f : Ω → ℂ) =ᵐ[μ] fun x ↦ (g x : ℂ) * f x := by
  filter_upwards [Lp.multiplicationOperator_ae (continuousRealToLpTop μ g) f,
    coeFn_continuousRealToLpTop μ g] with x hmul hg
  rw [continuousRealMulCLM_def, hmul, hg, smul_eq_mul]

@[simp, grind =] theorem continuousRealMulCLM_zero (μ : Measure Ω) :
    continuousRealMulCLM μ (0 : C(Ω, ℝ)) = 0 := by
  rw [continuousRealMulCLM_def, continuousRealToLpTop_zero, Lp.multiplicationOperator_zero]

@[simp, grind =] theorem continuousRealMulCLM_add (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    continuousRealMulCLM μ (g₁ + g₂) = continuousRealMulCLM μ g₁ + continuousRealMulCLM μ g₂ := by
  rw [continuousRealMulCLM_def, continuousRealToLpTop_add, Lp.multiplicationOperator_add]; rfl

@[simp, grind =] theorem continuousRealMulCLM_smul (μ : Measure Ω) (c : ℝ) (g : C(Ω, ℝ)) :
    continuousRealMulCLM μ (c • g) = (c : ℂ) • continuousRealMulCLM μ g := by
  rw [continuousRealMulCLM_def, continuousRealToLpTop_smul, Lp.multiplicationOperator_smul]; rfl

@[simp, grind =] theorem continuousRealMulCLM_sub (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    continuousRealMulCLM μ (g₁ - g₂) = continuousRealMulCLM μ g₁ - continuousRealMulCLM μ g₂ := by
  rw [sub_eq_add_neg, show -g₂ = (-1 : ℝ) • g₂ by simp, continuousRealMulCLM_add,
    continuousRealMulCLM_smul]; simp [sub_eq_add_neg]

@[simp, grind =] theorem continuousRealMulCLM_const (μ : Measure Ω) (c : ℝ) :
    continuousRealMulCLM μ (ContinuousMap.const Ω c) =
      (c : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) :=
  continuousRealMulCLM_def μ _ ▸
    Lp.multiplicationOperator_of_ae_eq_const (coeFn_continuousRealToLpTop μ _)

/-- Composing continuous real multiplication operators multiplies their symbols. -/
theorem continuousRealMulCLM_comp (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    continuousRealMulCLM μ g₁ ∘L continuousRealMulCLM μ g₂ = continuousRealMulCLM μ (g₁ * g₂) := by
  rw [continuousRealMulCLM_def, continuousRealMulCLM_def, continuousRealMulCLM_def,
    Lp.multiplicationOperator_comp_multiplicationOperator, continuousRealToLpTop_mul]

/-- Continuous real multiplication operators commute pairwise. -/
theorem commute_continuousRealMulCLM (μ : Measure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    Commute (continuousRealMulCLM μ g₁) (continuousRealMulCLM μ g₂) :=
  Lp.commute_multiplicationOperator (continuousRealToLpTop μ g₁) (continuousRealToLpTop μ g₂)

@[simp, grind =] theorem adjoint_continuousRealMulCLM (μ : Measure Ω) (g : C(Ω, ℝ)) :
    (continuousRealMulCLM μ g).adjoint = continuousRealMulCLM μ g := by
  rw [continuousRealMulCLM_def, Lp.adjoint_multiplicationOperator, star_continuousRealToLpTop]

/-- Every continuous real multiplication operator is self-adjoint. -/
theorem isSelfAdjoint_continuousRealMulCLM (μ : Measure Ω) (g : C(Ω, ℝ)) :
    IsSelfAdjoint (continuousRealMulCLM μ g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_continuousRealMulCLM]

/-- Operator-norm upper bound `‖continuousRealMulCLM μ g‖ ≤ ‖g‖`. -/
theorem norm_continuousRealMulCLM_le (μ : Measure Ω) (g : C(Ω, ℝ)) :
    ‖continuousRealMulCLM μ g‖ ≤ ‖g‖ :=
  (Lp.norm_multiplicationOperator_le _).trans (norm_continuousRealToLpTop_le μ g)

/-- On a $\sigma$-finite open-positive measure space, `‖continuousRealMulCLM μ g‖ = ‖g‖`. -/
theorem norm_continuousRealMulCLM_eq (μ : Measure Ω) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (g : C(Ω, ℝ)) : ‖continuousRealMulCLM μ g‖ = ‖g‖ := by
  rw [continuousRealMulCLM_def, Lp.norm_multiplicationOperator, norm_continuousRealToLpTop_eq μ g]

private theorem re_inner_mul_real_eq (r : ℝ) (z : ℂ) :
    (⟪(r : ℂ) * z, z⟫_ℂ).re = r * ‖z‖ ^ 2 := by
  change (⟪(r : ℂ) • z, z⟫_ℂ).re = r * ‖z‖ ^ 2
  rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]
  simp [← Complex.ofReal_pow]

/-- Quadratic form formula for `continuousRealMulCLM μ g`:
$\mathrm{Re}\,\langle M_g f, f \rangle = \int_\Omega g(x) \|f(x)\|^2 \, d\mu(x)$. -/
theorem re_inner_continuousRealMulCLM (μ : Measure Ω) (g : C(Ω, ℝ)) (f : Lp ℂ 2 μ) :
    (⟪continuousRealMulCLM μ g f, f⟫_ℂ).re = ∫ x, g x * ‖f x‖ ^ 2 ∂μ := by
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (L2.integrable_inner (𝕜 := ℂ) (continuousRealMulCLM μ g f) f)]
  refine integral_congr_ae ?_
  filter_upwards [continuousRealMulCLM_ae μ g f] with x hx
  rw [Complex.reCLM_apply, hx, re_inner_mul_real_eq]

/-- Loewner monotonicity of `continuousRealMulCLM`. -/
theorem re_inner_continuousRealMulCLM_mono (μ : Measure Ω) {g₁ g₂ : C(Ω, ℝ)}
    (hle : ∀ x, g₁ x ≤ g₂ x) (f : Lp ℂ 2 μ) :
    (⟪continuousRealMulCLM μ g₁ f, f⟫_ℂ).re ≤ (⟪continuousRealMulCLM μ g₂ f, f⟫_ℂ).re := by
  rw [re_inner_continuousRealMulCLM, re_inner_continuousRealMulCLM]
  have hint (g : C(Ω, ℝ)) : Integrable (fun x ↦ g x * ‖f x‖ ^ 2) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (continuousRealMulCLM μ g f) f).re.congr ?_
    filter_upwards [continuousRealMulCLM_ae μ g f] with x hx
    change (⟪(continuousRealMulCLM μ g f) x, f x⟫_ℂ).re = g x * ‖f x‖ ^ 2
    rw [hx, re_inner_mul_real_eq]
  exact integral_mono (hint g₁) (hint g₂) fun x ↦ mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)

/-- Positivity of `continuousRealMulCLM`. -/
theorem re_inner_continuousRealMulCLM_nonneg (μ : Measure Ω) {g : C(Ω, ℝ)}
    (hg : ∀ x, 0 ≤ g x) (f : Lp ℂ 2 μ) : 0 ≤ (⟪continuousRealMulCLM μ g f, f⟫_ℂ).re := by
  simpa using re_inner_continuousRealMulCLM_mono μ (g₁ := 0) (g₂ := g) hg f

/-- **Spectrum of a continuous real multiplication operator**: for a semifinite (in particular
$\sigma$-finite, finite, or atomless) open-positive measure `μ` on a compact space `Ω`,
$\sigma(M_g) = \iota(\mathrm{range}\,g) \subset \mathbb{C}$. -/
theorem spectrum_continuousRealMulCLM (μ : Measure Ω) [IsSemifinite μ] [μ.IsOpenPosMeasure]
    (g : C(Ω, ℝ)) : spectrum ℂ (continuousRealMulCLM μ g) = Complex.ofReal '' Set.range g := by
  ext z; constructor
  · intro hz; by_contra hnot
    have hne : ∀ x : Ω, z - (g x : ℂ) ≠ 0 := fun x heq ↦
      hnot ⟨g x, ⟨x, rfl⟩, (sub_eq_zero.mp heq).symm⟩
    let invF : C(Ω, ℂ) := ⟨fun x ↦ (z - (g x : ℂ))⁻¹,
      (continuous_const.sub (Complex.continuous_ofReal.comp g.continuous)).inv₀ hne⟩
    let a : Lp ℂ ∞ μ := algebraMap ℂ (Lp ℂ ∞ μ) z - continuousRealToLpTop μ g
    let b : Lp ℂ ∞ μ := continuousComplexToLpTop μ invF
    have hab : a * b = 1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul a b, Lp.coeFn_one (E := ℂ) (μ := μ),
        Lp.coeFn_sub (algebraMap ℂ (Lp ℂ ∞ μ) z) (continuousRealToLpTop μ g),
        Lp.coeFn_algebraMap (R := ℂ) (μ := μ) z, coeFn_continuousRealToLpTop μ g,
        coeFn_continuousComplexToLpTop μ invF] with x hmul h1 hsub halg hg hinv
      rw [hmul, h1, Pi.mul_apply, Pi.one_apply, hsub, Pi.sub_apply, halg, hg, hinv]
      exact mul_inv_cancel₀ (hne x)
    let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - continuousRealMulCLM μ g
    have hA_eq : A = Lp.multiplicationOperator a := ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
      have h1 : A f = z • f - continuousRealMulCLM μ g f := by
        simp [A, Algebra.algebraMap_eq_smul_one]
      rw [h1]
      filter_upwards [Lp.coeFn_sub (z • f) (continuousRealMulCLM μ g f), Lp.coeFn_smul z f,
        continuousRealMulCLM_ae μ g f, Lp.multiplicationOperator_ae a f,
        Lp.coeFn_sub (algebraMap ℂ (Lp ℂ ∞ μ) z) (continuousRealToLpTop μ g),
        Lp.coeFn_algebraMap (R := ℂ) (μ := μ) z, coeFn_continuousRealToLpTop μ g]
        with x hsub hsmul hmg hmul hsym halg hg
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmg, hmul, smul_eq_mul, hsym,
        Pi.sub_apply, halg, hg, Algebra.algebraMap_self_apply, sub_mul]
    have hmul_one : Lp.multiplicationOperator (E := ℂ) (1 : Lp ℂ ∞ μ) =
        (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
      simp [ContinuousLinearMap.one_def]
    refine spectrum.mem_iff.mp hz ⟨⟨A, Lp.multiplicationOperator b, ?_, ?_⟩, rfl⟩
    · rw [hA_eq, ContinuousLinearMap.mul_def,
        Lp.multiplicationOperator_comp_multiplicationOperator, hab, hmul_one]
    · rw [hA_eq, ContinuousLinearMap.mul_def,
        Lp.multiplicationOperator_comp_multiplicationOperator, mul_comm b a, hab, hmul_one]
  · rintro ⟨_, ⟨x₀, rfl⟩, rfl⟩
    rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
    let B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := u.inv
    have hC_pos : 0 < ‖B‖ + 1 := by positivity
    have hC (f : Lp ℂ 2 μ) : ‖f‖ ≤ (‖B‖ + 1) * ‖u.val f‖ := by
      have hBf : B (u.val f) = f := DFunLike.congr_fun u.inv_val f
      calc ‖f‖ = ‖B (u.val f)‖ := by rw [hBf]
        _ ≤ ‖B‖ * ‖u.val f‖ := B.le_opNorm _
        _ ≤ (‖B‖ + 1) * ‖u.val f‖ := by gcongr; linarith
    let ε : ℝ := (2 * (‖B‖ + 1))⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    let U : Set Ω := {x | |g x - g x₀| < ε}
    have hU_open : IsOpen U := isOpen_lt (g.continuous.sub continuous_const).abs continuous_const
    obtain ⟨t, ht_meas, htU, ht_pos, ht_fin⟩ := IsSemifinite.exists_pos_lt_top hU_open.measurableSet
      (hU_open.measure_pos μ ⟨x₀, by simpa [U] using hε_pos⟩)
    let f : Lp ℂ 2 μ := indicatorConstLp 2 ht_meas ht_fin.ne (1 : ℂ)
    have hf_pos : 0 < ‖f‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos ht_pos.ne' ht_fin.ne) _
    have hu_apply : u.val f = (g x₀ : ℂ) • f - continuousRealMulCLM μ g f := by
      have h : (u.val : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
          (g x₀ : ℂ) • ContinuousLinearMap.id ℂ _ - continuousRealMulCLM μ g := by
        rw [hu, Algebra.algebraMap_eq_smul_one]; rfl
      rw [h]; rfl
    have hbound : ‖u.val f‖ ≤ ε * ‖f‖ := by
      have hpoint : ∀ᵐ x ∂μ, ‖(u.val f) x‖ ≤ ‖((ε : ℂ) • f) x‖ := by
        filter_upwards [Lp.coeFn_sub ((g x₀ : ℂ) • f) (continuousRealMulCLM μ g f),
          Lp.coeFn_smul (g x₀ : ℂ) f, continuousRealMulCLM_ae μ g f, Lp.coeFn_smul (ε : ℂ) f,
          indicatorConstLp_coeFn (p := 2) (hs := ht_meas) (hμs := ht_fin.ne) (c := (1 : ℂ))]
          with x hsub hsmul hmg hεf hind
        rw [hu_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmg, hεf,
          Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hε_pos]
        by_cases hx : x ∈ t
        · have hxt : |g x - g x₀| < ε := htU hx
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right hxt.le (norm_nonneg _)
        · simp [f, hind, Set.indicator_of_notMem hx]
      calc ‖u.val f‖ ≤ ‖(ε : ℂ) • f‖ := Lp.norm_le_norm_of_ae_le hpoint
        _ = ε * ‖f‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hcontra : ‖f‖ ≤ (1 / 2 : ℝ) * ‖f‖ := calc
      ‖f‖ ≤ (‖B‖ + 1) * ‖u.val f‖ := hC f
      _ ≤ (‖B‖ + 1) * (ε * ‖f‖) := mul_le_mul_of_nonneg_left hbound hC_pos.le
      _ = (1 / 2 : ℝ) * ‖f‖ := by dsimp [ε]; field_simp [hC_pos.ne']
    linarith

/-- **Essential spectrum of a continuous real multiplication operator**: for an atomless
open-positive measure `μ` on a compact space `Ω`, every point of the spectrum belongs to the
Fredholm essential spectrum, so $\sigma_{\mathrm{ess}}(M_g) = \iota(\mathrm{range}\,g)$. -/
theorem essentialSpectrum_continuousRealMulCLM (μ : Measure Ω) [μ.IsOpenPosMeasure] [IsAtomless μ]
    (g : C(Ω, ℝ)) :
    ContinuousLinearMap.essentialSpectrum ℂ (continuousRealMulCLM μ g) =
      Complex.ofReal '' Set.range g := by
  let T := continuousRealMulCLM μ g
  have hspec : spectrum ℂ T = Complex.ofReal '' Set.range g := spectrum_continuousRealMulCLM μ g
  refine Set.Subset.antisymm ((ContinuousLinearMap.essentialSpectrum_subset_spectrum T).trans_eq
    hspec) fun z hz ↦ ?_
  by_contra hnot
  obtain ⟨_, hiso, hfin_ker⟩ :=
    (ContinuousLinearMap.mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint
      (isSelfAdjoint_continuousRealMulCLM μ g)).mp ⟨hspec.symm ▸ hz, hnot⟩
  rcases hz with ⟨_, ⟨x₀, rfl⟩, rfl⟩
  obtain ⟨δ, hδ, hgap⟩ := Metric.eventually_nhds_iff_ball.mp
    (by rwa [accPt_iff_frequently, Filter.not_frequently] at hiso)
  let U : Set Ω := {x | |g x - g x₀| < δ}
  have hU_open : IsOpen U := isOpen_lt (g.continuous.sub continuous_const).abs continuous_const
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨x₀, by simpa [U] using hδ⟩
  have hU_eq : ∀ x ∈ U, g x = g x₀ := fun x hx ↦ by
    have hlt : |g x - g x₀| < δ := hx
    have hdist : dist (g x : ℂ) (g x₀ : ℂ) < δ := by
      simpa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hlt
    by_contra hne
    exact hgap (g x : ℂ) (Metric.mem_ball.mpr hdist)
      ⟨Complex.ofReal_injective.ne hne, hspec ▸ ⟨g x, ⟨x, rfl⟩, rfl⟩⟩
  obtain ⟨u, hu_ortho, hu_supp⟩ :=
    exists_orthonormal_supported_in (μ := μ) ℂ hU_open.measurableSet hU_pos
  have hu_ker (n : ℕ) : u n ∈ (T - (g x₀ : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).ker := by
    rw [LinearMap.mem_ker]; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (T (u n)) ((g x₀ : ℂ) • u n),
      continuousRealMulCLM_ae μ g (u n), Lp.coeFn_smul (g x₀ : ℂ) (u n),
      Lp.coeFn_zero ℂ 2 μ, hu_supp n] with x hsub hT hsmul h0 hsupp
    change ((T (u n) - (g x₀ : ℂ) • u n : Lp ℂ 2 μ) : Ω → ℂ) x = (0 : Lp ℂ 2 μ) x
    rw [hsub, Pi.sub_apply, hT, hsmul, Pi.smul_apply, smul_eq_mul, h0, Pi.zero_apply]
    by_cases hxU : x ∈ U
    · rw [hU_eq x hxU, sub_self]
    · rw [hsupp hxU, mul_zero, mul_zero, sub_self]
  let v : ℕ → (T - (g x₀ : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).ker := fun n ↦ ⟨u n, hu_ker n⟩
  have hv_lin : LinearIndependent ℂ v :=
    hu_ortho.linearIndependent.of_comp (T - (g x₀ : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).ker.subtype
  have : Finite ℕ := LinearIndependent.finite hv_lin
  exact not_finite ℕ

end ContinuousRealMul

/-! ### Continuous kernel integral operators (`[RCLike 𝕜]`) -/

section AdjointContinuousKernel
variable {𝕜 Ω₁ Ω₂ : Type*} [RCLike 𝕜] [TopologicalSpace Ω₁] [TopologicalSpace Ω₂]

/-- Hermitian-transpose continuous kernel $k^\dagger(y, x) = \overline{k(x, y)}$. -/
def adjointContinuousKernel (k : C(Ω₁ × Ω₂, 𝕜)) : C(Ω₂ × Ω₁, 𝕜) :=
  ⟨fun q ↦ star (k q.swap), continuous_star.comp (k.continuous.comp continuous_swap)⟩

/-- Definitional unfolding of `adjointContinuousKernel`. -/
theorem adjointContinuousKernel_def (k : C(Ω₁ × Ω₂, 𝕜)) :
    adjointContinuousKernel k =
      ⟨fun q ↦ star (k q.swap), continuous_star.comp (k.continuous.comp continuous_swap)⟩ := by rfl

@[simp, grind =] theorem adjointContinuousKernel_apply (k : C(Ω₁ × Ω₂, 𝕜)) (y : Ω₂) (x : Ω₁) :
    adjointContinuousKernel k (y, x) = star (k (x, y)) := by rfl

end AdjointContinuousKernel

section ContinuousKernel
variable {𝕜 Ω₁ Ω₂ : Type*} [RCLike 𝕜]
  [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
  [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
  (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
  [OpensMeasurableSpace (Ω₁ × Ω₂)]

/-- Embed a continuous kernel $k \in C(\Omega_1 \times \Omega_2, \mathbb{K})$ into
$L^2(\nu_1 \otimes \nu_2; \mathbb{K})$ on compact finite-measure spaces. -/
def continuousKernelToL2 (k : C(Ω₁ × Ω₂, 𝕜)) : Lp 𝕜 2 (ν₁.prod ν₂) :=
  (MemLp.of_bound k.continuous.aestronglyMeasurable ‖k‖
    (.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm k p)).toLp k

/-- Definitional unfolding of `continuousKernelToL2`. -/
theorem continuousKernelToL2_def (k : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelToL2 ν₁ ν₂ k =
      (MemLp.of_bound k.continuous.aestronglyMeasurable ‖k‖
        (.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm k p)).toLp k := by rfl

/-- Almost-everywhere representative of `continuousKernelToL2 ν₁ ν₂ k`. -/
theorem coeFn_continuousKernelToL2 (k : C(Ω₁ × Ω₂, 𝕜)) :
    (continuousKernelToL2 ν₁ ν₂ k : Ω₁ × Ω₂ → 𝕜) =ᵐ[ν₁.prod ν₂] k := MemLp.coeFn_toLp _

@[simp, grind =] theorem continuousKernelToL2_zero :
    continuousKernelToL2 (𝕜 := 𝕜) ν₁ ν₂ (0 : C(Ω₁ × Ω₂, 𝕜)) = 0 := Lp.ext <| by
  filter_upwards [coeFn_continuousKernelToL2 ν₁ ν₂ (0 : C(Ω₁ × Ω₂, 𝕜)),
    Lp.coeFn_zero 𝕜 2 (ν₁.prod ν₂)] with p hp hz; rw [hp, hz]; rfl

@[simp, grind =] theorem continuousKernelToL2_add (k₁ k₂ : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelToL2 ν₁ ν₂ (k₁ + k₂) =
      continuousKernelToL2 ν₁ ν₂ k₁ + continuousKernelToL2 ν₁ ν₂ k₂ := Lp.ext <| by
  filter_upwards [coeFn_continuousKernelToL2 ν₁ ν₂ (k₁ + k₂), coeFn_continuousKernelToL2 ν₁ ν₂ k₁,
    coeFn_continuousKernelToL2 ν₁ ν₂ k₂,
    Lp.coeFn_add (continuousKernelToL2 ν₁ ν₂ k₁) (continuousKernelToL2 ν₁ ν₂ k₂)]
    with p h12 h1 h2 ha; rw [h12, ha, Pi.add_apply, h1, h2]; rfl

@[simp, grind =] theorem continuousKernelToL2_smul (c : 𝕜) (k : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelToL2 ν₁ ν₂ (c • k) = c • continuousKernelToL2 ν₁ ν₂ k := Lp.ext <| by
  filter_upwards [coeFn_continuousKernelToL2 ν₁ ν₂ (c • k), coeFn_continuousKernelToL2 ν₁ ν₂ k,
    Lp.coeFn_smul c (continuousKernelToL2 ν₁ ν₂ k)] with p hck hk hs
  rw [hck, hs, Pi.smul_apply, hk]; rfl

@[simp, grind =] theorem continuousKernelToL2_sub (k₁ k₂ : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelToL2 ν₁ ν₂ (k₁ - k₂) =
      continuousKernelToL2 ν₁ ν₂ k₁ - continuousKernelToL2 ν₁ ν₂ k₂ := by
  rw [sub_eq_add_neg, show -k₂ = (-1 : 𝕜) • k₂ by simp, continuousKernelToL2_add,
    continuousKernelToL2_smul]; simp [sub_eq_add_neg]

@[simp, grind =] theorem adjointKernelL2_continuousKernelToL2 [OpensMeasurableSpace (Ω₂ × Ω₁)]
    (k : C(Ω₁ × Ω₂, 𝕜)) :
    adjointKernelL2 (continuousKernelToL2 ν₁ ν₂ k) =
      continuousKernelToL2 ν₂ ν₁ (adjointContinuousKernel k) := by
  refine adjointKernelL2_eq_iff.mpr ?_
  have hmp := (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)).quasiMeasurePreserving
  filter_upwards [hmp.ae_eq_comp (coeFn_continuousKernelToL2 ν₁ ν₂ k),
    coeFn_continuousKernelToL2 ν₂ ν₁ (adjointContinuousKernel k)] with q hswap hq
  have hswap' : continuousKernelToL2 ν₁ ν₂ k q.swap = k q.swap := hswap
  rw [hq, hswap', ← RCLike.star_def]
  exact (adjointContinuousKernel_apply k q.1 q.2).symm

/-- Hilbert–Schmidt integral operator associated with a continuous kernel
$k \in C(\Omega_1 \times \Omega_2, \mathbb{K})$ on compact finite-measure spaces. -/
def continuousKernelCLM (k : C(Ω₁ × Ω₂, 𝕜)) : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₁ :=
  hilbertSchmidtIntegralCLM (continuousKernelToL2 ν₁ ν₂ k)

/-- Definitional unfolding of `continuousKernelCLM`. -/
theorem continuousKernelCLM_def (k : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelCLM ν₁ ν₂ k = hilbertSchmidtIntegralCLM (continuousKernelToL2 ν₁ ν₂ k) := by rfl

@[simp, grind =] theorem continuousKernelCLM_zero :
    continuousKernelCLM (𝕜 := 𝕜) ν₁ ν₂ (0 : C(Ω₁ × Ω₂, 𝕜)) = 0 := by
  rw [continuousKernelCLM_def, continuousKernelToL2_zero, map_zero]

@[simp, grind =] theorem continuousKernelCLM_add (k₁ k₂ : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelCLM ν₁ ν₂ (k₁ + k₂) =
      continuousKernelCLM ν₁ ν₂ k₁ + continuousKernelCLM ν₁ ν₂ k₂ := by
  rw [continuousKernelCLM_def, continuousKernelToL2_add, map_add]; rfl

@[simp, grind =] theorem continuousKernelCLM_smul (c : 𝕜) (k : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelCLM ν₁ ν₂ (c • k) = c • continuousKernelCLM ν₁ ν₂ k := by
  rw [continuousKernelCLM_def, continuousKernelToL2_smul, map_smul]; rfl

@[simp, grind =] theorem continuousKernelCLM_sub (k₁ k₂ : C(Ω₁ × Ω₂, 𝕜)) :
    continuousKernelCLM ν₁ ν₂ (k₁ - k₂) =
      continuousKernelCLM ν₁ ν₂ k₁ - continuousKernelCLM ν₁ ν₂ k₂ := by
  rw [continuousKernelCLM_def, continuousKernelToL2_sub, map_sub]; rfl

/-- Almost-everywhere integral representation of `continuousKernelCLM`. -/
theorem coeFn_continuousKernelCLM (k : C(Ω₁ × Ω₂, 𝕜)) (u : Lp 𝕜 2 ν₂) :
    (continuousKernelCLM ν₁ ν₂ k u : Ω₁ → 𝕜) =ᵐ[ν₁] fun x ↦ ∫ y, k (x, y) * u y ∂ν₂ := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (continuousKernelToL2 ν₁ ν₂ k) u,
    Measure.ae_ae_of_ae_prod (coeFn_continuousKernelToL2 ν₁ ν₂ k)] with x hx hkx
  rw [continuousKernelCLM_def]
  change hilbertSchmidtIntegralCLM (continuousKernelToL2 ν₁ ν₂ k) u x = _
  rw [hx]; exact integral_congr_ae (hkx.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Every continuous-kernel integral operator on compact finite-measure spaces is compact. -/
theorem isCompactOperator_continuousKernelCLM (k : C(Ω₁ × Ω₂, 𝕜)) :
    IsCompactOperator (continuousKernelCLM ν₁ ν₂ k) :=
  isCompactOperator_hilbertSchmidtIntegralCLM (continuousKernelToL2 ν₁ ν₂ k)

@[simp, grind =] theorem adjoint_continuousKernelCLM [OpensMeasurableSpace (Ω₂ × Ω₁)]
    (k : C(Ω₁ × Ω₂, 𝕜)) :
    (continuousKernelCLM ν₁ ν₂ k).adjoint =
      continuousKernelCLM ν₂ ν₁ (adjointContinuousKernel k) := by
  rw [continuousKernelCLM_def, adjoint_hilbertSchmidtIntegralCLM,
    adjointKernelL2_continuousKernelToL2, continuousKernelCLM_def]

end ContinuousKernel

section ContinuousKernelSelfAdjoint
variable {𝕜 Ω₁ : Type*} [RCLike 𝕜] [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
  (ν : Measure Ω₁) [IsFiniteMeasure ν] [OpensMeasurableSpace (Ω₁ × Ω₁)]

/-- Self-adjointness of `continuousKernelCLM` for a continuous Hermitian kernel
$k(x, y) = \overline{k(y, x)}$. -/
theorem isSelfAdjoint_continuousKernelCLM_of_hermitian (k : C(Ω₁ × Ω₁, 𝕜))
    (hk : ∀ x y, k (x, y) = star (k (y, x))) : IsSelfAdjoint (continuousKernelCLM ν ν k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_continuousKernelCLM]
  congr 1; ext ⟨x, y⟩; exact (hk x y).symm

/-- Lift a real-valued symmetric continuous kernel ($k(y, x) = k(x, y)$) to a self-adjoint
complex-valued `continuousKernelCLM`. -/
theorem isSelfAdjoint_continuousKernelCLM_ofReal_of_symm (k : C(Ω₁ × Ω₁, ℝ))
    (hk : ∀ x y, k (y, x) = k (x, y)) :
    IsSelfAdjoint (continuousKernelCLM ν ν
      (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ k)) := by
  refine isSelfAdjoint_continuousKernelCLM_of_hermitian ν _ fun x y ↦ ?_
  change (k (x, y) : ℂ) = star (k (y, x) : ℂ); rw [hk x y, Complex.star_def, Complex.conj_ofReal]

end ContinuousKernelSelfAdjoint

/-! ### Partial, fiber-multiplication, channel, and three-particle operators -/

section HilbertTensorPositivity
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem exists_sum_tmul_of_tensor (t : E ⊗[𝕜] F) :
    ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F), t = ∑ i, x i ⊗ₜ[𝕜] y i := by
  refine TensorProduct.inductionOn t (fun a b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩)
    fun _ _ ⟨n₁, x₁, y₁, h₁⟩ ⟨n₂, x₂, y₂, h₂⟩ ↦ ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, h₁, h₂]

private theorem re_inner_mapL_id_right_nonneg {S : E →L[𝕜] E}
    (hS : ∀ x : E, 0 ≤ RCLike.re ⟪S x, x⟫_𝕜) (w : HilbertTensor 𝕜 E F) :
    0 ≤ RCLike.re ⟪HilbertTensor.mapL S (.id 𝕜 F) w, w⟫_𝕜 := by
  refine UniformSpace.Completion.induction_on w
    (isClosed_le continuous_const
      (RCLike.continuous_re.comp ((HilbertTensor.mapL S (.id 𝕜 F)).continuous.inner continuous_id)))
    fun t ↦ ?_
  obtain ⟨n, x, y, rfl⟩ := exists_sum_tmul_of_tensor t
  classical
  let W : Submodule 𝕜 F := Submodule.span 𝕜 (Set.range y)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  let b := stdOrthonormalBasis 𝕜 W
  let e : Fin (Module.finrank 𝕜 W) → F := fun j ↦ (b j : F)
  let c : Fin n → Fin (Module.finrank 𝕜 W) → 𝕜 := fun i j ↦
    b.repr ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩ j
  have hy (i : Fin n) : y i = ∑ j, c i j • e j := by
    simpa [e, c] using congrArg Subtype.val
      (b.sum_repr ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩).symm
  let u : Fin (Module.finrank 𝕜 W) → E := fun j ↦ ∑ i, c i j • x i
  have halg : (∑ i : Fin n, x i ⊗ₜ[𝕜] y i : E ⊗[𝕜] F) = ∑ j, u j ⊗ₜ[𝕜] e j := by
    calc ∑ i : Fin n, x i ⊗ₜ[𝕜] y i
        = ∑ i : Fin n, x i ⊗ₜ[𝕜] (∑ j, c i j • e j) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hy i]
      _ = ∑ i : Fin n, ∑ j, (c i j • x i) ⊗ₜ[𝕜] e j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [TensorProduct.tmul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ j, (∑ i : Fin n, c i j • x i) ⊗ₜ[𝕜] e j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.sum_tmul]
  have ht_eq : ((∑ i : Fin n, x i ⊗ₜ[𝕜] y i : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) =
      ∑ j, HilbertTensor.tmul 𝕜 (u j) (e j) := by
    rw [halg]
    change (UniformSpace.Completion.toComplL (S := 𝕜) (∑ j, u j ⊗ₜ[𝕜] e j)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (HilbertTensor.tmul_def (u j) (e j)).symm
  rw [ht_eq, map_sum, sum_inner]
  have hinner_e (j k : Fin (Module.finrank 𝕜 W)) : ⟪e j, e k⟫_𝕜 = if j = k then 1 else 0 := by
    simpa [e] using orthonormal_iff_ite.mp b.orthonormal j k
  have hsum_eq : ∑ j, ⟪HilbertTensor.mapL S (.id 𝕜 F) (HilbertTensor.tmul 𝕜 (u j) (e j)),
      ∑ k, HilbertTensor.tmul 𝕜 (u k) (e k)⟫_𝕜 = ∑ j, ⟪S (u j), u j⟫_𝕜 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
    have hterm (k : Fin (Module.finrank 𝕜 W)) :
        ⟪HilbertTensor.tmul 𝕜 (S (u j)) (e j), HilbertTensor.tmul 𝕜 (u k) (e k)⟫_𝕜 =
          if j = k then ⟪S (u j), u k⟫_𝕜 else 0 := by
      rw [HilbertTensor.inner_tmul, hinner_e j k]; split_ifs <;> simp
    simp [hterm]
  rw [hsum_eq, map_sum]; exact Finset.sum_nonneg fun j _ ↦ hS (u j)

end HilbertTensorPositivity

section PartialOperators

private abbrev fubiniCLM (𝕜 : Type*) [RCLike 𝕜] {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] :
    HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂) →L[𝕜] Lp 𝕜 2 (ν₁.prod ν₂) :=
  (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap

private abbrev fubiniSymmCLM (𝕜 : Type*) [RCLike 𝕜] {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] :
    Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂) :=
  (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap

section PartialDefs
variable {𝕜 Ω₁ Ω₂ : Type*} [RCLike 𝕜] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Left partial operator $K_1 \mathbin{\widehat{\otimes}} I$ on $L^2(\nu_1 \otimes \nu_2)$. -/
def partialLeftCLM {ν₁ : Measure Ω₁} (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) : Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] Lp 𝕜 2 (ν₁.prod ν₂) :=
  fubiniCLM 𝕜 ν₁ ν₂ ∘L HilbertTensor.mapL K₁ (.id 𝕜 (Lp 𝕜 2 ν₂)) ∘L fubiniSymmCLM 𝕜 ν₁ ν₂

/-- Right partial operator $I \mathbin{\widehat{\otimes}} K_2$ on $L^2(\nu_1 \otimes \nu_2)$. -/
def partialRightCLM (ν₁ : Measure Ω₁) {ν₂ : Measure Ω₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) : Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] Lp 𝕜 2 (ν₁.prod ν₂) :=
  fubiniCLM 𝕜 ν₁ ν₂ ∘L HilbertTensor.mapL (.id 𝕜 (Lp 𝕜 2 ν₁)) K₂ ∘L fubiniSymmCLM 𝕜 ν₁ ν₂

end PartialDefs

variable {𝕜 Ω₁ Ω₂ : Type*} [RCLike 𝕜] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} [SigmaFinite ν₁] [SigmaFinite ν₂]

private theorem prodMul_hom_ext {T₁ T₂ : Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] Lp 𝕜 2 (ν₁.prod ν₂)}
    (h : ∀ (f : Lp 𝕜 2 ν₁) (g : Lp 𝕜 2 ν₂), T₁ (Lp.prodMul f g) = T₂ (Lp.prodMul f g)) :
    T₁ = T₂ := by
  have hc : T₁ ∘L fubiniCLM 𝕜 ν₁ ν₂ = T₂ ∘L fubiniCLM 𝕜 ν₁ ν₂ :=
    HilbertTensor.hom_ext fun f g ↦ by
      change T₁ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ (HilbertTensor.tmul 𝕜 f g)) =
        T₂ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ (HilbertTensor.tmul 𝕜 f g))
      rw [HilbertTensor.fubiniIsometry_tmul]; exact h f g
  refine ContinuousLinearMap.ext fun F ↦ ?_
  have hF := DFunLike.congr_fun hc ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm F)
  change T₁ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm F)) =
    T₂ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm F)) at hF
  simpa using hF

private theorem inner_conj_fubini {T : HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂) →L[𝕜]
    HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂)} (F G : Lp 𝕜 2 (ν₁.prod ν₂)) :
    ⟪(fubiniCLM 𝕜 ν₁ ν₂ ∘L T ∘L fubiniSymmCLM 𝕜 ν₁ ν₂) F, G⟫_𝕜 =
      ⟪T ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm F),
        (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm G⟫_𝕜 := by
  let U := HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂
  change ⟪U (T (U.symm F)), G⟫_𝕜 = _
  calc ⟪U (T (U.symm F)), G⟫_𝕜 = ⟪U (T (U.symm F)), U (U.symm G)⟫_𝕜 := by simp
    _ = ⟪T (U.symm F), U.symm G⟫_𝕜 := U.inner_map_map _ _

private theorem adjoint_conj_fubini (T : HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂) →L[𝕜]
    HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂)) :
    (fubiniCLM 𝕜 ν₁ ν₂ ∘L T ∘L fubiniSymmCLM 𝕜 ν₁ ν₂).adjoint =
      fubiniCLM 𝕜 ν₁ ν₂ ∘L T.adjoint ∘L fubiniSymmCLM 𝕜 ν₁ ν₂ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun F G ↦ ?_).symm
  let U := HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂
  rw [inner_conj_fubini, ContinuousLinearMap.adjoint_inner_left]
  calc ⟪U.symm F, T (U.symm G)⟫_𝕜 = ⟪U (U.symm F), U (T (U.symm G))⟫_𝕜 := (U.inner_map_map _ _).symm
    _ = ⟪F, (fubiniCLM 𝕜 ν₁ ν₂ ∘L T ∘L fubiniSymmCLM 𝕜 ν₁ ν₂) G⟫_𝕜 := by
        simp [U, fubiniCLM, fubiniSymmCLM]

private theorem norm_conj_fubini_le (T : HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂) →L[𝕜]
    HilbertTensor 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂)) :
    ‖fubiniCLM 𝕜 ν₁ ν₂ ∘L T ∘L fubiniSymmCLM 𝕜 ν₁ ν₂‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun F ↦ ?_
  let U := HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂
  change ‖U (T (U.symm F))‖ ≤ ‖T‖ * ‖F‖
  rw [U.norm_map]; exact (T.le_opNorm (U.symm F)).trans_eq (by rw [U.symm.norm_map])

/-- Definitional unfolding of `partialLeftCLM`. -/
theorem partialLeftCLM_def (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    partialLeftCLM ν₂ K₁ =
      (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        HilbertTensor.mapL K₁ (.id 𝕜 (Lp 𝕜 2 ν₂)) ∘L
        (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  by rfl

/-- Definitional unfolding of `partialRightCLM`. -/
theorem partialRightCLM_def (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    partialRightCLM ν₁ K₂ =
      (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        HilbertTensor.mapL (.id 𝕜 (Lp 𝕜 2 ν₁)) K₂ ∘L
        (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  by rfl

/-- Sum of partial operators
$T = K_1 \mathbin{\widehat{\otimes}} I + I \mathbin{\widehat{\otimes}} K_2$. -/
def partialSumCLM (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] Lp 𝕜 2 (ν₁.prod ν₂) :=
  partialLeftCLM ν₂ K₁ + partialRightCLM ν₁ K₂

/-- Definitional unfolding of `partialSumCLM`. -/
theorem partialSumCLM_def (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    partialSumCLM K₁ K₂ = partialLeftCLM ν₂ K₁ + partialRightCLM ν₁ K₂ := by rfl

@[simp, grind =] theorem partialLeftCLM_prodMul (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁)
    (f : Lp 𝕜 2 ν₁) (g : Lp 𝕜 2 ν₂) :
    partialLeftCLM ν₂ K₁ (Lp.prodMul f g) = Lp.prodMul (K₁ f) g := by
  change (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂)
    (HilbertTensor.mapL K₁ (.id 𝕜 _) ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm
      (Lp.prodMul f g))) = _
  simp

@[simp, grind =] theorem partialRightCLM_prodMul (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂)
    (f : Lp 𝕜 2 ν₁) (g : Lp 𝕜 2 ν₂) :
    partialRightCLM ν₁ K₂ (Lp.prodMul f g) = Lp.prodMul f (K₂ g) := by
  change (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂)
    (HilbertTensor.mapL (.id 𝕜 _) K₂ ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm
      (Lp.prodMul f g))) = _
  simp

@[simp, grind =] theorem partialSumCLM_prodMul (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁)
    (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) (f : Lp 𝕜 2 ν₁) (g : Lp 𝕜 2 ν₂) :
    partialSumCLM K₁ K₂ (Lp.prodMul f g) = Lp.prodMul (K₁ f) g + Lp.prodMul f (K₂ g) := by
  simp [partialSumCLM_def]

theorem inner_partialLeftCLM_prodMul (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁)
    (f₁ f₂ : Lp 𝕜 2 ν₁) (g₁ g₂ : Lp 𝕜 2 ν₂) :
    ⟪Lp.prodMul f₁ g₁, partialLeftCLM ν₂ K₁ (Lp.prodMul f₂ g₂)⟫_𝕜 = ⟪f₁, K₁ f₂⟫_𝕜 * ⟪g₁, g₂⟫_𝕜 := by
  rw [partialLeftCLM_prodMul, MeasureTheory.Lp.inner_prodMul]

theorem inner_partialRightCLM_prodMul (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂)
    (f₁ f₂ : Lp 𝕜 2 ν₁) (g₁ g₂ : Lp 𝕜 2 ν₂) :
    ⟪Lp.prodMul f₁ g₁, partialRightCLM ν₁ K₂ (Lp.prodMul f₂ g₂)⟫_𝕜 =
      ⟪f₁, f₂⟫_𝕜 * ⟪g₁, K₂ g₂⟫_𝕜 := by
  rw [partialRightCLM_prodMul, MeasureTheory.Lp.inner_prodMul]

@[simp, grind =] theorem partialLeftCLM_zero :
    partialLeftCLM (𝕜 := 𝕜) (ν₁ := ν₁) ν₂ (0 : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) = 0 :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialRightCLM_zero :
    partialRightCLM (𝕜 := 𝕜) (ν₂ := ν₂) ν₁ (0 : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) = 0 :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialLeftCLM_id :
    partialLeftCLM (𝕜 := 𝕜) (ν₁ := ν₁) ν₂ (.id 𝕜 (Lp 𝕜 2 ν₁)) = .id 𝕜 _ :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialRightCLM_id :
    partialRightCLM (𝕜 := 𝕜) (ν₂ := ν₂) ν₁ (.id 𝕜 (Lp 𝕜 2 ν₂)) = .id 𝕜 _ :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialLeftCLM_add (K₁ K₁' : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    partialLeftCLM ν₂ (K₁ + K₁') = partialLeftCLM ν₂ K₁ + partialLeftCLM ν₂ K₁' :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialRightCLM_add (K₂ K₂' : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    partialRightCLM ν₁ (K₂ + K₂') = partialRightCLM ν₁ K₂ + partialRightCLM ν₁ K₂' :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialLeftCLM_smul (c : 𝕜) (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    partialLeftCLM ν₂ (c • K₁) = c • partialLeftCLM ν₂ K₁ :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialRightCLM_smul (c : 𝕜) (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    partialRightCLM ν₁ (c • K₂) = c • partialRightCLM ν₁ K₂ :=
  prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem partialLeftCLM_sub (K₁ K₁' : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    partialLeftCLM ν₂ (K₁ - K₁') = partialLeftCLM ν₂ K₁ - partialLeftCLM ν₂ K₁' := by
  rw [sub_eq_add_neg, show -K₁' = (-1 : 𝕜) • K₁' by simp, partialLeftCLM_add,
    partialLeftCLM_smul]; simp [sub_eq_add_neg]

@[simp, grind =] theorem partialRightCLM_sub (K₂ K₂' : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    partialRightCLM ν₁ (K₂ - K₂') = partialRightCLM ν₁ K₂ - partialRightCLM ν₁ K₂' := by
  rw [sub_eq_add_neg, show -K₂' = (-1 : 𝕜) • K₂' by simp, partialRightCLM_add,
    partialRightCLM_smul]; simp [sub_eq_add_neg]

theorem partialLeftCLM_comp (K₁ K₁' : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    partialLeftCLM ν₂ (K₁ ∘L K₁') = partialLeftCLM ν₂ K₁ ∘L partialLeftCLM ν₂ K₁' :=
  prodMul_hom_ext fun _ _ ↦ by simp

theorem partialRightCLM_comp (K₂ K₂' : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    partialRightCLM ν₁ (K₂ ∘L K₂') = partialRightCLM ν₁ K₂ ∘L partialRightCLM ν₁ K₂' :=
  prodMul_hom_ext fun _ _ ↦ by simp

/-- Left and right partial operators commute: $[K_1 \otimes I, I \otimes K_2] = 0$. -/
theorem commute_partialLeftCLM_partialRightCLM
    (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    Commute (partialLeftCLM ν₂ K₁) (partialRightCLM ν₁ K₂) :=
  (commute_iff_eq _ _).mpr <| prodMul_hom_ext fun _ _ ↦ by simp

@[simp, grind =] theorem adjoint_partialLeftCLM (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    (partialLeftCLM ν₂ K₁).adjoint = partialLeftCLM ν₂ K₁.adjoint := by
  rw [partialLeftCLM_def, partialLeftCLM_def, adjoint_conj_fubini,
    HilbertTensor.adjoint_mapL_id_right]

@[simp, grind =] theorem adjoint_partialRightCLM (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    (partialRightCLM ν₁ K₂).adjoint = partialRightCLM ν₁ K₂.adjoint := by
  rw [partialRightCLM_def, partialRightCLM_def, adjoint_conj_fubini,
    HilbertTensor.adjoint_mapL_id_left]

@[simp, grind =] theorem adjoint_partialSumCLM (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁)
    (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    (partialSumCLM K₁ K₂).adjoint = partialSumCLM K₁.adjoint K₂.adjoint := by
  rw [partialSumCLM_def, map_add, adjoint_partialLeftCLM, adjoint_partialRightCLM,
    partialSumCLM_def]

theorem isSelfAdjoint_partialLeftCLM {K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁}
    (hK₁ : IsSelfAdjoint K₁) : IsSelfAdjoint (partialLeftCLM ν₂ K₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_partialLeftCLM, hK₁.adjoint_eq]

theorem isSelfAdjoint_partialRightCLM {K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂}
    (hK₂ : IsSelfAdjoint K₂) : IsSelfAdjoint (partialRightCLM ν₁ K₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_partialRightCLM, hK₂.adjoint_eq]

theorem isSelfAdjoint_partialSumCLM {K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁}
    {K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂} (hK₁ : IsSelfAdjoint K₁) (hK₂ : IsSelfAdjoint K₂) :
    IsSelfAdjoint (partialSumCLM K₁ K₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_partialSumCLM, hK₁.adjoint_eq, hK₂.adjoint_eq]

/-- Operator-norm bound `‖partialLeftCLM ν₂ K₁‖ ≤ ‖K₁‖`. -/
theorem norm_partialLeftCLM_le (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    ‖partialLeftCLM ν₂ K₁‖ ≤ ‖K₁‖ :=
  (norm_conj_fubini_le _).trans <| (HilbertTensor.norm_mapL_le _ _).trans <| by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := Lp 𝕜 2 ν₂))
        (norm_nonneg K₁)

/-- Operator-norm bound `‖partialRightCLM ν₁ K₂‖ ≤ ‖K₂‖`. -/
theorem norm_partialRightCLM_le (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    ‖partialRightCLM ν₁ K₂‖ ≤ ‖K₂‖ :=
  (norm_conj_fubini_le _).trans <| (HilbertTensor.norm_mapL_le _ _).trans <| by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := Lp 𝕜 2 ν₁))
        (norm_nonneg K₂)

/-- Conjugating `partialLeftCLM ν₂ K₁` by `fubiniIsometry` recovers `mapL K₁ id`. -/
theorem conj_fubiniIsometry_partialLeftCLM (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) :
    (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        partialLeftCLM ν₂ K₁ ∘L
        (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap =
      HilbertTensor.mapL K₁ (.id 𝕜 (Lp 𝕜 2 ν₂)) :=
  HilbertTensor.hom_ext fun f g ↦ by
    change (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm
      (partialLeftCLM ν₂ K₁ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ (HilbertTensor.tmul 𝕜 f g))) = _
    simp

/-- Conjugating `partialRightCLM ν₁ K₂` by `fubiniIsometry` recovers `mapL id K₂`. -/
theorem conj_fubiniIsometry_partialRightCLM (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        partialRightCLM ν₁ K₂ ∘L
        (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap =
      HilbertTensor.mapL (.id 𝕜 (Lp 𝕜 2 ν₁)) K₂ :=
  HilbertTensor.hom_ext fun f g ↦ by
    change (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm
      (partialRightCLM ν₁ K₂ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ (HilbertTensor.tmul 𝕜 f g))) = _
    simp

/-- Conjugating `partialSumCLM K₁ K₂` by `fubiniIsometry` recovers `mapL K₁ id + mapL id K₂`. -/
theorem conj_fubiniIsometry_partialSumCLM
    (K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁) (K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂) :
    (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        partialSumCLM K₁ K₂ ∘L
        (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap =
      HilbertTensor.mapL K₁ (.id 𝕜 (Lp 𝕜 2 ν₂)) + HilbertTensor.mapL (.id 𝕜 (Lp 𝕜 2 ν₁)) K₂ :=
  HilbertTensor.hom_ext fun f g ↦ by
    change (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm
      (partialSumCLM K₁ K₂ (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂ (HilbertTensor.tmul 𝕜 f g))) = _
    simp

/-- Positivity of `partialLeftCLM`: if `0 ≤ re ⟪K₁ f, f⟫` for all `f`, then
`0 ≤ re ⟪partialLeftCLM ν₂ K₁ F, F⟫` for all `F`. -/
theorem re_inner_partialLeftCLM_nonneg {K₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁}
    (hK₁ : ∀ f : Lp 𝕜 2 ν₁, 0 ≤ RCLike.re ⟪K₁ f, f⟫_𝕜) (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    0 ≤ RCLike.re ⟪partialLeftCLM ν₂ K₁ F, F⟫_𝕜 := by
  rw [partialLeftCLM_def, inner_conj_fubini]
  exact re_inner_mapL_id_right_nonneg hK₁ ((HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm F)

/-- Positivity of `partialRightCLM`: if `0 ≤ re ⟪K₂ g, g⟫` for all `g`, then
`0 ≤ re ⟪partialRightCLM ν₁ K₂ F, F⟫` for all `F`. -/
theorem re_inner_partialRightCLM_nonneg {K₂ : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂}
    (hK₂ : ∀ g : Lp 𝕜 2 ν₂, 0 ≤ RCLike.re ⟪K₂ g, g⟫_𝕜) (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    0 ≤ RCLike.re ⟪partialRightCLM ν₁ K₂ F, F⟫_𝕜 := by
  let w := (HilbertTensor.fubiniIsometry 𝕜 ν₁ ν₂).symm F
  let S := HilbertTensor.commIsometry 𝕜 (Lp 𝕜 2 ν₁) (Lp 𝕜 2 ν₂)
  rw [partialRightCLM_def, inner_conj_fubini]
  have hcomm := DFunLike.congr_fun (HilbertTensor.commIsometry_comp_mapL (.id 𝕜 (Lp 𝕜 2 ν₁)) K₂) w
  have heq : ⟪HilbertTensor.mapL (.id 𝕜 (Lp 𝕜 2 ν₁)) K₂ w, w⟫_𝕜 =
      ⟪HilbertTensor.mapL K₂ (.id 𝕜 (Lp 𝕜 2 ν₁)) (S w), S w⟫_𝕜 :=
    (S.inner_map_map _ _).symm.trans (by simpa [S] using congrArg (fun z ↦ ⟪z, S w⟫_𝕜) hcomm)
  rw [heq]; exact re_inner_mapL_id_right_nonneg hK₂ (S w)

/-- Loewner monotonicity of `partialLeftCLM`. -/
theorem re_inner_partialLeftCLM_mono {K₁ K₁' : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 ν₁}
    (hle : ∀ f : Lp 𝕜 2 ν₁, RCLike.re ⟪K₁ f, f⟫_𝕜 ≤ RCLike.re ⟪K₁' f, f⟫_𝕜)
    (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    RCLike.re ⟪partialLeftCLM ν₂ K₁ F, F⟫_𝕜 ≤ RCLike.re ⟪partialLeftCLM ν₂ K₁' F, F⟫_𝕜 := by
  have h := re_inner_partialLeftCLM_nonneg (ν₂ := ν₂) (K₁ := K₁' - K₁)
    (fun f ↦ by simpa [sub_apply, inner_sub_left, map_sub, sub_nonneg] using hle f) F
  simpa [partialLeftCLM_sub, sub_apply, inner_sub_left, map_sub, sub_nonneg] using h

/-- Loewner monotonicity of `partialRightCLM`. -/
theorem re_inner_partialRightCLM_mono {K₂ K₂' : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 ν₂}
    (hle : ∀ g : Lp 𝕜 2 ν₂, RCLike.re ⟪K₂ g, g⟫_𝕜 ≤ RCLike.re ⟪K₂' g, g⟫_𝕜)
    (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    RCLike.re ⟪partialRightCLM ν₁ K₂ F, F⟫_𝕜 ≤ RCLike.re ⟪partialRightCLM ν₁ K₂' F, F⟫_𝕜 := by
  have h := re_inner_partialRightCLM_nonneg (ν₁ := ν₁) (K₂ := K₂' - K₂)
    (fun g ↦ by simpa [sub_apply, inner_sub_left, map_sub, sub_nonneg] using hle g) F
  simpa [partialRightCLM_sub, sub_apply, inner_sub_left, map_sub, sub_nonneg] using h

/-- For a Hilbert–Schmidt kernel $K_1 \in L^2(\nu_1 \otimes \nu_1)$, the left partial integral
operator coincides with kernel composition `compKernelL2 K₁` on $L^2(\nu_1 \otimes \nu_2)$. -/
theorem partialLeftCLM_hilbertSchmidtIntegralCLM (K₁ : Lp 𝕜 2 (ν₁.prod ν₁)) :
    partialLeftCLM ν₂ (hilbertSchmidtIntegralCLM K₁) = compKernelL2 K₁ := by
  refine prodMul_hom_ext fun f g ↦ ?_
  rw [partialLeftCLM_prodMul]; refine (compKernelL2_eq_iff.mpr ?_).symm
  have hcol : ∀ᵐ q : Ω₁ × Ω₂ ∂(ν₁.prod ν₂), ∀ᵐ s ∂ν₁, Lp.prodMul f g (s, q.2) = f s * g q.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually <|
      Measure.ae_ae_of_ae_prod <|
        (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_prodMul f g)
  filter_upwards [Lp.coeFn_prodMul (hilbertSchmidtIntegralCLM K₁ f) g,
    (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (coeFn_hilbertSchmidtIntegralCLM K₁ f), hcol] with q hprod hT hfg
  rw [hprod, hT]
  change ∫ s, K₁ (q.1, s) * Lp.prodMul f g (s, q.2) ∂ν₁ = (∫ s, K₁ (q.1, s) * f s ∂ν₁) * g q.2
  rw [← integral_mul_const]
  exact integral_congr_ae (hfg.mono fun s hs ↦ by dsimp only; rw [hs, mul_assoc])

/-- Almost-everywhere integral formula for `partialLeftCLM ν₂ (hilbertSchmidtIntegralCLM K₁)`. -/
theorem partialLeftCLM_hilbertSchmidt_ae (K₁ : Lp 𝕜 2 (ν₁.prod ν₁)) (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    (partialLeftCLM ν₂ (hilbertSchmidtIntegralCLM K₁) F : Ω₁ × Ω₂ → 𝕜) =ᵐ[ν₁.prod ν₂]
      fun q ↦ ∫ s, K₁ (q.1, s) * F (s, q.2) ∂ν₁ := by
  rw [partialLeftCLM_hilbertSchmidtIntegralCLM]; exact coeFn_compKernelL2 K₁ F

omit [SigmaFinite ν₁] in
private theorem ae_swap_col_kernel (K₂ : Lp 𝕜 2 (ν₂.prod ν₂)) :
    ∀ᵐ q : Ω₁ × Ω₂ ∂(ν₁.prod ν₂), ∀ᵐ t ∂ν₂,
      Lp.compMeasurePreserving Prod.swap
        (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₂)) K₂ (t, q.2) = K₂ (q.2, t) :=
  (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually <|
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₂)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving K₂ (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₂)))

/-- For a Hilbert–Schmidt kernel $K_2 \in L^2(\nu_2 \otimes \nu_2)$, the right partial integral
operator coincides with right kernel composition against $K_2 \circ \mathrm{swap}$. -/
theorem partialRightCLM_hilbertSchmidtIntegralCLM (K₂ : Lp 𝕜 2 (ν₂.prod ν₂)) :
    partialRightCLM ν₁ (hilbertSchmidtIntegralCLM K₂) =
      compKernelL2.flip (Lp.compMeasurePreserving Prod.swap
        (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₂)) K₂) := by
  let K₂s := Lp.compMeasurePreserving Prod.swap
    (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₂)) K₂
  refine prodMul_hom_ext fun f g ↦ ?_
  rw [partialRightCLM_prodMul]
  change Lp.prodMul f (hilbertSchmidtIntegralCLM K₂ g) = compKernelL2 (Lp.prodMul f g) K₂s
  refine (compKernelL2_eq_iff.mpr ?_).symm
  have hrow : ∀ᵐ q : Ω₁ × Ω₂ ∂(ν₁.prod ν₂), ∀ᵐ t ∂ν₂, Lp.prodMul f g (q.1, t) = f q.1 * g t :=
    (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul f g))
  filter_upwards [Lp.coeFn_prodMul f (hilbertSchmidtIntegralCLM K₂ g),
    (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (coeFn_hilbertSchmidtIntegralCLM K₂ g), hrow, ae_swap_col_kernel (ν₁ := ν₁) K₂]
    with q hprod hT hfg hK2
  rw [hprod, hT]
  change ∫ t, Lp.prodMul f g (q.1, t) * K₂s (t, q.2) ∂ν₂ = f q.1 * ∫ t, K₂ (q.2, t) * g t ∂ν₂
  rw [← integral_const_mul]
  exact integral_congr_ae ((hfg.and hK2).mono fun t ⟨ht1, ht2⟩ ↦ by dsimp only; rw [ht1, ht2]; ring)

/-- Almost-everywhere integral formula for `partialRightCLM ν₁ (hilbertSchmidtIntegralCLM K₂)`. -/
theorem partialRightCLM_hilbertSchmidt_ae (K₂ : Lp 𝕜 2 (ν₂.prod ν₂)) (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    (partialRightCLM ν₁ (hilbertSchmidtIntegralCLM K₂) F : Ω₁ × Ω₂ → 𝕜) =ᵐ[ν₁.prod ν₂]
      fun q ↦ ∫ t, K₂ (q.2, t) * F (q.1, t) ∂ν₂ := by
  let K₂s := Lp.compMeasurePreserving Prod.swap
    (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₂)) K₂
  rw [partialRightCLM_hilbertSchmidtIntegralCLM]
  filter_upwards [coeFn_compKernelL2 F K₂s, ae_swap_col_kernel (ν₁ := ν₁) K₂] with q hq hK2
  change compKernelL2 F K₂s q = _; rw [hq]
  exact integral_congr_ae (hK2.mono fun t ht ↦ by dsimp only; rw [ht, mul_comm])

/-- Almost-everywhere integral formula for a left continuous-kernel partial integral operator. -/
theorem partialLeftCLM_continuousKernel_ae [TopologicalSpace Ω₁] [CompactSpace Ω₁]
    [IsFiniteMeasure ν₁] [OpensMeasurableSpace (Ω₁ × Ω₁)]
    (k₁ : C(Ω₁ × Ω₁, 𝕜)) (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    (partialLeftCLM ν₂ (continuousKernelCLM ν₁ ν₁ k₁) F : Ω₁ × Ω₂ → 𝕜) =ᵐ[ν₁.prod ν₂]
      fun q ↦ ∫ s, k₁ (q.1, s) * F (s, q.2) ∂ν₁ := by
  have hk := (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod (coeFn_continuousKernelToL2 ν₁ ν₁ k₁))
  filter_upwards [partialLeftCLM_hilbertSchmidt_ae (ν₂ := ν₂) (continuousKernelToL2 ν₁ ν₁ k₁) F,
    hk] with q hq hkq
  rw [continuousKernelCLM_def, hq]
  exact integral_congr_ae (hkq.mono fun s hs ↦ by dsimp only; rw [hs])

/-- Almost-everywhere integral formula for a right continuous-kernel partial integral operator. -/
theorem partialRightCLM_continuousKernel_ae [TopologicalSpace Ω₂] [CompactSpace Ω₂]
    [IsFiniteMeasure ν₂] [OpensMeasurableSpace (Ω₂ × Ω₂)]
    (k₂ : C(Ω₂ × Ω₂, 𝕜)) (F : Lp 𝕜 2 (ν₁.prod ν₂)) :
    (partialRightCLM ν₁ (continuousKernelCLM ν₂ ν₂ k₂) F : Ω₁ × Ω₂ → 𝕜) =ᵐ[ν₁.prod ν₂]
      fun q ↦ ∫ t, k₂ (q.2, t) * F (q.1, t) ∂ν₂ := by
  have hk := (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod (coeFn_continuousKernelToL2 ν₂ ν₂ k₂))
  filter_upwards [partialRightCLM_hilbertSchmidt_ae (ν₁ := ν₁) (continuousKernelToL2 ν₂ ν₂ k₂) F,
    hk] with q hq hkq
  rw [continuousKernelCLM_def, hq]
  exact integral_congr_ae (hkq.mono fun t ht ↦ by dsimp only; rw [ht])

end PartialOperators

/-! ### Fiber multiplication, channel, and three-particle model operators -/

section FiberAndModel
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)

private theorem memLp_liftFst (g : Lp ℂ ∞ ν₁) : MemLp (fun p : Ω₁ × Ω₂ ↦ g p.1) ∞ (ν₁.prod ν₂) :=
  memLp_top_of_bound (Lp.aestronglyMeasurable g).comp_fst ‖g‖
    ((Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top g))

private theorem memLp_liftSnd (h : Lp ℂ ∞ ν₂) : MemLp (fun p : Ω₁ × Ω₂ ↦ h p.2) ∞ (ν₁.prod ν₂) :=
  memLp_top_of_bound (Lp.aestronglyMeasurable h).comp_snd ‖h‖
    ((Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top h))

private noncomputable def liftFstLpTop (g : Lp ℂ ∞ ν₁) : Lp ℂ ∞ (ν₁.prod ν₂) :=
  (memLp_liftFst ν₁ ν₂ g).toLp _

private noncomputable def liftSndLpTop (h : Lp ℂ ∞ ν₂) : Lp ℂ ∞ (ν₁.prod ν₂) :=
  (memLp_liftSnd ν₁ ν₂ h).toLp _

private theorem coeFn_liftFstLpTop (g : Lp ℂ ∞ ν₁) :
    (liftFstLpTop ν₁ ν₂ g : Ω₁ × Ω₂ → ℂ) =ᵐ[ν₁.prod ν₂] fun p ↦ g p.1 :=
  (memLp_liftFst ν₁ ν₂ g).coeFn_toLp

private theorem coeFn_liftSndLpTop (h : Lp ℂ ∞ ν₂) :
    (liftSndLpTop ν₁ ν₂ h : Ω₁ × Ω₂ → ℂ) =ᵐ[ν₁.prod ν₂] fun p ↦ h p.2 :=
  (memLp_liftSnd ν₁ ν₂ h).coeFn_toLp

variable [SigmaFinite ν₁] [SigmaFinite ν₂]

/-- Left fiber multiplication operator $M_g \mathbin{\widehat{\otimes}} I$ on
$L^2(\nu_1 \otimes \nu_2; \mathbb{C})$ for $g \in L^\infty(\nu_1; \mathbb{C})$. -/
def fiberMulLeftCLM (g : Lp ℂ ∞ ν₁) : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) :=
  partialLeftCLM ν₂ (Lp.multiplicationOperator g)

/-- Definitional unfolding of `fiberMulLeftCLM`. -/
theorem fiberMulLeftCLM_def (g : Lp ℂ ∞ ν₁) :
    fiberMulLeftCLM ν₁ ν₂ g =
      partialLeftCLM ν₂ (Lp.multiplicationOperator (E := ℂ) (p := 2) g) := by rfl

/-- Right fiber multiplication operator $I \mathbin{\widehat{\otimes}} M_h$ on
$L^2(\nu_1 \otimes \nu_2; \mathbb{C})$ for $h \in L^\infty(\nu_2; \mathbb{C})$. -/
def fiberMulRightCLM (h : Lp ℂ ∞ ν₂) : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) :=
  partialRightCLM ν₁ (Lp.multiplicationOperator h)

/-- Definitional unfolding of `fiberMulRightCLM`. -/
theorem fiberMulRightCLM_def (h : Lp ℂ ∞ ν₂) :
    fiberMulRightCLM ν₁ ν₂ h =
      partialRightCLM ν₁ (Lp.multiplicationOperator (E := ℂ) (p := 2) h) := by rfl

private theorem fiberMulLeftCLM_eq_multiplicationOperator (g : Lp ℂ ∞ ν₁) :
    fiberMulLeftCLM ν₁ ν₂ g = Lp.multiplicationOperator (liftFstLpTop ν₁ ν₂ g) := by
  refine prodMul_hom_ext fun f₁ f₂ ↦ Lp.ext ?_
  rw [fiberMulLeftCLM_def, partialLeftCLM_prodMul]
  filter_upwards [Lp.coeFn_prodMul (Lp.multiplicationOperator g f₁) f₂,
    Lp.multiplicationOperator_ae (liftFstLpTop ν₁ ν₂ g) (Lp.prodMul f₁ f₂),
    (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (Lp.multiplicationOperator_ae g f₁),
    coeFn_liftFstLpTop ν₁ ν₂ g, Lp.coeFn_prodMul f₁ f₂] with p h1 h2 hg hlift hprod
  rw [h1, h2, hprod, smul_eq_mul, hlift]
  change (Lp.multiplicationOperator g f₁) p.1 * f₂ p.2 = g p.1 * (f₁ p.1 * f₂ p.2)
  rw [hg, smul_eq_mul, mul_assoc]

private theorem fiberMulRightCLM_eq_multiplicationOperator (h : Lp ℂ ∞ ν₂) :
    fiberMulRightCLM ν₁ ν₂ h = Lp.multiplicationOperator (liftSndLpTop ν₁ ν₂ h) := by
  refine prodMul_hom_ext fun f₁ f₂ ↦ Lp.ext ?_
  rw [fiberMulRightCLM_def, partialRightCLM_prodMul]
  filter_upwards [Lp.coeFn_prodMul f₁ (Lp.multiplicationOperator h f₂),
    Lp.multiplicationOperator_ae (liftSndLpTop ν₁ ν₂ h) (Lp.prodMul f₁ f₂),
    (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (Lp.multiplicationOperator_ae h f₂),
    coeFn_liftSndLpTop ν₁ ν₂ h, Lp.coeFn_prodMul f₁ f₂] with p h1 h2 hh hlift hprod
  rw [h1, h2, hprod, smul_eq_mul, hlift]
  change f₁ p.1 * (Lp.multiplicationOperator h f₂) p.2 = h p.2 * (f₁ p.1 * f₂ p.2)
  rw [hh, smul_eq_mul, mul_left_comm]

/-- Almost-everywhere action of `fiberMulLeftCLM`: `((g ⊗ 1) F)(x, y) = g(x) * F(x, y)`. -/
theorem fiberMulLeftCLM_ae (g : Lp ℂ ∞ ν₁) (F : Lp ℂ 2 (ν₁.prod ν₂)) :
    (fiberMulLeftCLM ν₁ ν₂ g F : Ω₁ × Ω₂ → ℂ) =ᵐ[ν₁.prod ν₂] fun p ↦ g p.1 * F p := by
  rw [fiberMulLeftCLM_eq_multiplicationOperator]
  filter_upwards [Lp.multiplicationOperator_ae (liftFstLpTop ν₁ ν₂ g) F,
    coeFn_liftFstLpTop ν₁ ν₂ g] with p hmul hlift
  rw [hmul, smul_eq_mul, hlift]

/-- Almost-everywhere action of `fiberMulRightCLM`: `((1 ⊗ h) F)(x, y) = h(y) * F(x, y)`. -/
theorem fiberMulRightCLM_ae (h : Lp ℂ ∞ ν₂) (F : Lp ℂ 2 (ν₁.prod ν₂)) :
    (fiberMulRightCLM ν₁ ν₂ h F : Ω₁ × Ω₂ → ℂ) =ᵐ[ν₁.prod ν₂] fun p ↦ h p.2 * F p := by
  rw [fiberMulRightCLM_eq_multiplicationOperator]
  filter_upwards [Lp.multiplicationOperator_ae (liftSndLpTop ν₁ ν₂ h) F,
    coeFn_liftSndLpTop ν₁ ν₂ h] with p hmul hlift
  rw [hmul, smul_eq_mul, hlift]

@[simp, grind =] theorem adjoint_fiberMulLeftCLM (g : Lp ℂ ∞ ν₁) :
    (fiberMulLeftCLM ν₁ ν₂ g).adjoint = fiberMulLeftCLM ν₁ ν₂ (star g) := by
  rw [fiberMulLeftCLM_def, adjoint_partialLeftCLM, Lp.adjoint_multiplicationOperator,
    fiberMulLeftCLM_def]

@[simp, grind =] theorem adjoint_fiberMulRightCLM (h : Lp ℂ ∞ ν₂) :
    (fiberMulRightCLM ν₁ ν₂ h).adjoint = fiberMulRightCLM ν₁ ν₂ (star h) := by
  rw [fiberMulRightCLM_def, adjoint_partialRightCLM, Lp.adjoint_multiplicationOperator,
    fiberMulRightCLM_def]

section Channels
variable [TopologicalSpace Ω₁] [CompactSpace Ω₁] [TopologicalSpace Ω₂] [CompactSpace Ω₂]
  [OpensMeasurableSpace (Ω₁ × Ω₂)]

/-- Left channel operator $H_1 = M_{k_0} - (K_1 \mathbin{\widehat{\otimes}} I)$. -/
def channelLeftCLM (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) :
    Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) :=
  continuousRealMulCLM (ν₁.prod ν₂) k₀ - partialLeftCLM ν₂ K₁

/-- Definitional unfolding of `channelLeftCLM`. -/
theorem channelLeftCLM_def (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) :
    channelLeftCLM ν₁ ν₂ k₀ K₁ =
      continuousRealMulCLM (ν₁.prod ν₂) k₀ - partialLeftCLM ν₂ K₁ := by rfl

/-- Right channel operator $H_2 = M_{k_0} - (I \mathbin{\widehat{\otimes}} K_2)$. -/
def channelRightCLM (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) :=
  continuousRealMulCLM (ν₁.prod ν₂) k₀ - partialRightCLM ν₁ K₂

/-- Definitional unfolding of `channelRightCLM`. -/
theorem channelRightCLM_def (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    channelRightCLM ν₁ ν₂ k₀ K₂ =
      continuousRealMulCLM (ν₁.prod ν₂) k₀ - partialRightCLM ν₁ K₂ := by rfl

/-- Three-particle model operator
$H = M_{k_0} - (K_1 \mathbin{\widehat{\otimes}} I + I \mathbin{\widehat{\otimes}} K_2)$. -/
def threeParticleModelCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) :=
  continuousRealMulCLM (ν₁.prod ν₂) k₀ - partialSumCLM K₁ K₂

/-- Definitional unfolding of `threeParticleModelCLM`. -/
theorem threeParticleModelCLM_def (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂ =
      continuousRealMulCLM (ν₁.prod ν₂) k₀ - partialSumCLM K₁ K₂ := by rfl

/-- `continuousRealMulCLM` commutes with `fiberMulLeftCLM`. -/
theorem commute_continuousRealMulCLM_fiberMulLeftCLM (k₀ : C(Ω₁ × Ω₂, ℝ)) (g : Lp ℂ ∞ ν₁) :
    Commute (continuousRealMulCLM (ν₁.prod ν₂) k₀) (fiberMulLeftCLM ν₁ ν₂ g) := by
  rw [continuousRealMulCLM_def, fiberMulLeftCLM_eq_multiplicationOperator]
  exact Lp.commute_multiplicationOperator _ _

/-- `continuousRealMulCLM` commutes with `fiberMulRightCLM`. -/
theorem commute_continuousRealMulCLM_fiberMulRightCLM (k₀ : C(Ω₁ × Ω₂, ℝ)) (h : Lp ℂ ∞ ν₂) :
    Commute (continuousRealMulCLM (ν₁.prod ν₂) k₀) (fiberMulRightCLM ν₁ ν₂ h) := by
  rw [continuousRealMulCLM_def, fiberMulRightCLM_eq_multiplicationOperator]
  exact Lp.commute_multiplicationOperator _ _

/-- The left channel operator commutes with right fiber multiplications. -/
theorem commute_channelLeftCLM_fiberMulRightCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (h : Lp ℂ ∞ ν₂) :
    Commute (channelLeftCLM ν₁ ν₂ k₀ K₁) (fiberMulRightCLM ν₁ ν₂ h) :=
  (commute_continuousRealMulCLM_fiberMulRightCLM ν₁ ν₂ k₀ h).sub_left
    (commute_partialLeftCLM_partialRightCLM K₁ (Lp.multiplicationOperator h))

/-- The right channel operator commutes with left fiber multiplications. -/
theorem commute_channelRightCLM_fiberMulLeftCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) (g : Lp ℂ ∞ ν₁) :
    Commute (channelRightCLM ν₁ ν₂ k₀ K₂) (fiberMulLeftCLM ν₁ ν₂ g) :=
  (commute_continuousRealMulCLM_fiberMulLeftCLM ν₁ ν₂ k₀ g).sub_left
    (commute_partialLeftCLM_partialRightCLM (Lp.multiplicationOperator (E := ℂ) (p := 2) g) K₂).symm

@[simp, grind =] theorem adjoint_channelLeftCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) :
    (channelLeftCLM ν₁ ν₂ k₀ K₁).adjoint = channelLeftCLM ν₁ ν₂ k₀ K₁.adjoint := by
  rw [channelLeftCLM_def, map_sub, adjoint_continuousRealMulCLM, adjoint_partialLeftCLM,
    channelLeftCLM_def]

@[simp, grind =] theorem adjoint_channelRightCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    (channelRightCLM ν₁ ν₂ k₀ K₂).adjoint = channelRightCLM ν₁ ν₂ k₀ K₂.adjoint := by
  rw [channelRightCLM_def, map_sub, adjoint_continuousRealMulCLM, adjoint_partialRightCLM,
    channelRightCLM_def]

@[simp, grind =] theorem adjoint_threeParticleModelCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂).adjoint =
      threeParticleModelCLM ν₁ ν₂ k₀ K₁.adjoint K₂.adjoint := by
  rw [threeParticleModelCLM_def, map_sub, adjoint_continuousRealMulCLM, adjoint_partialSumCLM,
    threeParticleModelCLM_def]

theorem isSelfAdjoint_channelLeftCLM (k₀ : C(Ω₁ × Ω₂, ℝ)) {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁}
    (hK₁ : IsSelfAdjoint K₁) : IsSelfAdjoint (channelLeftCLM ν₁ ν₂ k₀ K₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_channelLeftCLM, hK₁.adjoint_eq]

theorem isSelfAdjoint_channelRightCLM (k₀ : C(Ω₁ × Ω₂, ℝ)) {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂}
    (hK₂ : IsSelfAdjoint K₂) : IsSelfAdjoint (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_channelRightCLM, hK₂.adjoint_eq]

theorem isSelfAdjoint_threeParticleModelCLM (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂}
    (hK₁ : IsSelfAdjoint K₁) (hK₂ : IsSelfAdjoint K₂) :
    IsSelfAdjoint (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_threeParticleModelCLM,
    hK₁.adjoint_eq, hK₂.adjoint_eq]

end Channels
end FiberAndModel

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Lebesgue measure pulled back to the compact unit interval subtype `Set.Icc (0 : ℝ) 1`. -/
abbrev unitIccSubtypeMeasure : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume

/-- Definitional unfolding of `unitIccSubtypeMeasure`. -/
theorem unitIccSubtypeMeasure_def :
    unitIccSubtypeMeasure = Measure.comap Subtype.val volume := by rfl

private theorem unitIccSubtypeMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIccSubtypeMeasure s = volume (Subtype.val '' s) := by
  rw [unitIccSubtypeMeasure_def]
  exact (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply _ _

/-- `unitIccSubtypeMeasure` on compact `Set.Icc (0 : ℝ) 1` is a probability measure. -/
instance instIsProbabilityMeasureUnitIccSubtype : IsProbabilityMeasure unitIccSubtypeMeasure := by
  refine ⟨?_⟩
  rw [unitIccSubtypeMeasure_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num

/-- `unitIccSubtypeMeasure` on compact `Set.Icc (0 : ℝ) 1` is atomless. -/
instance instIsAtomlessUnitIccSubtype : IsAtomless unitIccSubtypeMeasure := by
  refine isAtomless_iff_nullSingletonClass.mpr ⟨fun x ↦ ?_⟩
  rw [unitIccSubtypeMeasure_apply, Set.image_singleton]; exact measure_singleton (x : ℝ)

/-- `unitIccSubtypeMeasure` on compact `Set.Icc (0 : ℝ) 1` is open-positive. -/
instance instIsOpenPosMeasureUnitIccSubtype : unitIccSubtypeMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  rw [unitIccSubtypeMeasure_apply]
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (x : ℝ) (by rwa [← Set.mem_preimage, hVU])
  have hsub : Set.Ioo (max 0 ((x : ℝ) - ε)) (min 1 ((x : ℝ) + ε)) ⊆ Subtype.val '' U := by
    intro y hy
    refine ⟨⟨y, le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩, ?_, rfl⟩
    rw [← hVU]; refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right (0 : ℝ) ((x : ℝ) - ε)],
      by linarith [hy.2, min_le_right (1 : ℝ) ((x : ℝ) + ε)]⟩
  have hlt : max 0 ((x : ℝ) - ε) < min 1 ((x : ℝ) + ε) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [x.property.2]⟩, ⟨by linarith [x.property.1], by linarith⟩⟩
  have hpos : 0 < volume (Set.Ioo (max 0 ((x : ℝ) - ε)) (min 1 ((x : ℝ) + ε))) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  exact (hpos.trans_le (measure_mono hsub)).ne'

-- Positive witness on compact `[0, 1]`: for $g(x) = x$, both the spectrum and Fredholm essential
-- spectrum of `continuousRealMulCLM unitIccSubtypeMeasure g` equal $\iota([0, 1])$.
example :
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
    spectrum ℂ (continuousRealMulCLM unitIccSubtypeMeasure g) =
        Complex.ofReal '' Set.Icc (0 : ℝ) 1 ∧
      ContinuousLinearMap.essentialSpectrum ℂ (continuousRealMulCLM unitIccSubtypeMeasure g) =
        Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  intro g
  have hrange : Set.range g = Set.Icc (0 : ℝ) 1 := by ext y; simp [g]
  exact ⟨(spectrum_continuousRealMulCLM unitIccSubtypeMeasure g).trans (by rw [hrange]),
    (essentialSpectrum_continuousRealMulCLM unitIccSubtypeMeasure g).trans (by rw [hrange])⟩

-- Negative sharpness witness on nontrivial compact `Fin 2` with counting measure:
-- `Measure.count` fails `IsAtomless`, and for $g(0) = 0, g(1) = 1$, $\sigma(M_g) = \{0, 1\}$ while
-- $\sigma_{\mathrm{ess}}(M_g) = \emptyset \ne \sigma(M_g)$.
example :
    let μ : Measure (Fin 2) := Measure.count
    let g : C(Fin 2, ℝ) := ⟨fun i ↦ (i : ℕ), continuous_of_discreteTopology⟩
    ¬ IsAtomless μ ∧
      spectrum ℂ (continuousRealMulCLM μ g) = ({0, 1} : Set ℂ) ∧
      ContinuousLinearMap.essentialSpectrum ℂ (continuousRealMulCLM μ g) = ∅ := by
  intro μ g
  have hnot_atom : ¬ IsAtomless μ := fun h ↦ by
    have h0 : μ ({(0 : Fin 2)} : Set (Fin 2)) = 0 :=
      @IsAtomless.measure_singleton_eq_zero _ _ _ h 0 (measurableSet_singleton 0)
    have h1 : μ ({(0 : Fin 2)} : Set (Fin 2)) = 1 := Measure.count_singleton 0
    exact one_ne_zero (h1.symm.trans h0)
  have hspec : spectrum ℂ (continuousRealMulCLM μ g) = ({0, 1} : Set ℂ) := by
    rw [spectrum_continuousRealMulCLM μ g]
    ext z; simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, g,
      ContinuousMap.coe_mk]
    constructor
    · rintro ⟨r, ⟨i, rfl⟩, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, ⟨0, by simp⟩, by simp⟩
      · exact ⟨1, ⟨1, by simp⟩, by simp⟩
  have hess : ContinuousLinearMap.essentialSpectrum ℂ (continuousRealMulCLM μ g) = ∅ := by
    have hae_pt {p : Fin 2 → Prop} (hp : ∀ᵐ i ∂μ, p i) (i : Fin 2) : p i := by
      by_contra hne
      have hnull : μ ({i} : Set (Fin 2)) = 0 :=
        measure_mono_null (fun j hj ↦ by rwa [Set.mem_singleton_iff.mp hj]) (ae_iff.mp hp)
      rw [Measure.count_singleton] at hnull; exact one_ne_zero hnull
    let e : Lp ℂ 2 μ →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun f i ↦ f i
        map_add' := fun f₁ f₂ ↦ funext fun i ↦ hae_pt (Lp.coeFn_add f₁ f₂) i
        map_smul' := fun c f ↦ funext fun i ↦ hae_pt (Lp.coeFn_smul c f) i }
    have : FiniteDimensional ℂ (Lp ℂ 2 μ) := FiniteDimensional.of_injective e fun f₁ f₂ h ↦
      Lp.ext <| .of_forall fun i ↦ congrFun h i
    ext z
    simp only [ContinuousLinearMap.mem_essentialSpectrum_iff, Set.mem_empty_iff_false, iff_false,
      not_not]
    exact ContinuousLinearMap.isFredholm_of_finiteDimensional _
  exact ⟨hnot_atom, hspec, hess⟩

end Witnesses

end PaperLib.MeasureTheory
