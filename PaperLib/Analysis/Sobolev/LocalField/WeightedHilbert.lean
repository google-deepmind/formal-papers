module

public import PaperLib.Analysis.HarmonicAnalysis.LocalField.FourierDuality

/-!
# Weighted Hilbert--Sobolev Spaces on Non-Archimedean Local Fields

This module constructs the Zúñiga-Galindo weighted Hilbert--Sobolev spaces
$\mathcal{H}_\ell(K^n)$ (`LocalFieldAnalysis.LocalVecSobolevSpace`) over any nonarchimedean
local field $K$ equipped with a rank-zero additive character $\chi$ and normalized product Haar
measure `LocalFieldAnalysis.localVecHaar`.

It establishes the ultrametric dot-pairing bound
`LocalFieldAnalysis.normalizedAbsoluteValue_dotBilin_le`, defines the bracket weight
`LocalFieldAnalysis.localVecBracketWeight` ($\langle \xi \rangle_{K^n}^\ell$), the weighted Borel
measure `LocalFieldAnalysis.localVecSobolevMeasure`
($\langle \xi \rangle_{K^n}^\ell\,d\mu_{K^n}(\xi)$), and the $\mathbb{C}$-linear Sobolev
submodule `LocalFieldAnalysis.localVecSobolevSubmodule`, constructs the Hilbert space structure
and completeness on `LocalFieldAnalysis.LocalVecSobolevSpace`, proves the unitary equivalences
`LocalFieldAnalysis.LocalVecSobolevSpace.fourierWeightedEquiv` ($\mathcal{H}_\ell
\simeq_{\mathbb{C}} L^2_\ell$) and `LocalFieldAnalysis.LocalVecSobolevSpace.zeroEquivL2`
($\mathcal{H}_0 \simeq_{\mathbb{C}} L^2$), establishes the continuous contractive inclusions
`LocalFieldAnalysis.LocalVecSobolevSpace.cast` ($\mathcal{H}_m \hookrightarrow \mathcal{H}_\ell$
for $\ell \le m$), and proves explicit weighted Fourier integral formulas for the inner product
and squared norm. All declarations are proved under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.normalizedAbsoluteValue_dotBilin_le`: ultrametric Cauchy--Schwarz-type
  bound $|x \cdot \xi|_K \le \|x\|_K \|\xi\|_K$.
* `LocalFieldAnalysis.localVecBracketWeight`, `LocalFieldAnalysis.localVecBracketWeight_def`,
  `LocalFieldAnalysis.coe_localVecBracketWeight`,
  `LocalFieldAnalysis.one_le_localVecBracketWeight`,
  `LocalFieldAnalysis.localVecBracketWeight_mono`,
  `LocalFieldAnalysis.continuous_localVecBracketWeight`,
  `LocalFieldAnalysis.measurable_localVecBracketWeight`: `NNReal`-valued bracket weight
  $\langle \xi \rangle_{K^n}^\ell$.
* `LocalFieldAnalysis.localVecSobolevMeasure`, `LocalFieldAnalysis.localVecSobolevMeasure_def`,
  `LocalFieldAnalysis.localVecSobolevMeasure_zero`,
  `LocalFieldAnalysis.localVecSobolevMeasure_mono`,
  `LocalFieldAnalysis.localVecHaar_le_localVecSobolevMeasure`,
  `LocalFieldAnalysis.localVecHaar_absolutelyContinuous_localVecSobolevMeasure`,
  `LocalFieldAnalysis.localVecSobolevMeasure_absolutelyContinuous_localVecHaar`,
  `LocalFieldAnalysis.instSigmaFiniteLocalVecSobolevMeasure`: weighted Sobolev measure
  $\langle \xi \rangle_{K^n}^\ell\,d\mu_{K^n}(\xi)$.
* `LocalFieldAnalysis.localVecSobolevSubmodule`,
  `LocalFieldAnalysis.localVecSobolevSubmodule_def`,
  `LocalFieldAnalysis.mem_localVecSobolevSubmodule_iff`,
  `LocalFieldAnalysis.mem_localVecSobolevSubmodule_iff_integrable`,
  `LocalFieldAnalysis.localVecSobolevSubmodule_antitone`: Sobolev submodule of $L^2(K^n)$.
* `LocalFieldAnalysis.LocalVecSobolevSpace`, `LocalFieldAnalysis.LocalVecSobolevSpace.ofMem`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.toL2`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.toL2_ofMem`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.mem_sobolev`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.fourierWeightedLp`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.ext_toL2`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.fourierWeightedLinearMap`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.fourierWeightedEquiv`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.zeroEquivL2`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.cast`,
  `LocalFieldAnalysis.localVecSobolevSpace_inner_eq_integral`,
  `LocalFieldAnalysis.localVecSobolevSpace_norm_sq_eq_integral`: Hilbert--Sobolev space
  $\mathcal{H}_\ell(K^n)$, unitary Fourier equivalences, contractive embeddings, and explicit
  integral identities.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace NNRat NNReal Pointwise

/-! ### Weighted Bracket Measure and $L^2_\ell$ Submodule -/

section WeightedMeasure

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Dot-pairing ultrametric bound: $|x \cdot \xi|_K \le \|x\|_{K^n} \|\xi\|_{K^n}$. -/
theorem normalizedAbsoluteValue_dotBilin_le {n : ℕ} (x ξ : Fin n → K) :
    normalizedAbsoluteValue K (dotBilin K n x ξ) ≤ localVecNorm K x * localVecNorm K ξ := by
  rw [dotBilin_apply]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    refine (isNonarchimedean_normalizedAbsoluteValue _ _).trans (max_le ?_ ?_)
    · refine (ih (x ∘ Fin.castSucc) (ξ ∘ Fin.castSucc)).trans (mul_le_mul ?_ ?_ zero_le zero_le)
      · rw [localVecNorm_le_iff]
        exact fun i ↦ normalizedAbsoluteValue_le_localVecNorm x i.castSucc
      · rw [localVecNorm_le_iff]
        exact fun i ↦ normalizedAbsoluteValue_le_localVecNorm ξ i.castSucc
    · rw [map_mul]
      exact mul_le_mul (normalizedAbsoluteValue_le_localVecNorm x _)
        (normalizedAbsoluteValue_le_localVecNorm ξ _) zero_le zero_le

variable (K) in
/-- The `NNReal`-valued Sobolev bracket weight $\langle \xi \rangle_{K^n}^\ell$. -/
noncomputable def localVecBracketWeight (n ℓ : ℕ) (ξ : Fin n → K) : ℝ≥0 :=
  (⟨localVecBracket K ξ, (localVecBracket_pos ξ).le⟩ : ℝ≥0) ^ ℓ

/-- Defining formula for `localVecBracketWeight`. -/
theorem localVecBracketWeight_def (n ℓ : ℕ) (ξ : Fin n → K) :
    localVecBracketWeight K n ℓ ξ =
      (⟨localVecBracket K ξ, (localVecBracket_pos ξ).le⟩ : ℝ≥0) ^ ℓ := by
  rfl

/-- Real coercion of `localVecBracketWeight`: `localVecBracket K ξ ^ ℓ`. -/
@[simp, grind =]
theorem coe_localVecBracketWeight (n ℓ : ℕ) (ξ : Fin n → K) :
    (localVecBracketWeight K n ℓ ξ : ℝ) = localVecBracket K ξ ^ ℓ := by
  rw [localVecBracketWeight_def]
  norm_cast

/-- `localVecBracketWeight K n ℓ ξ` is always at least `1`. -/
theorem one_le_localVecBracketWeight (n ℓ : ℕ) (ξ : Fin n → K) :
    1 ≤ localVecBracketWeight K n ℓ ξ := by
  rw [← NNReal.coe_le_coe, coe_localVecBracketWeight, NNReal.coe_one]
  exact one_le_pow₀ (one_le_localVecBracket ξ)

/-- Monotonicity of `localVecBracketWeight` in the order `ℓ`. -/
theorem localVecBracketWeight_mono {n ℓ m : ℕ} (h : ℓ ≤ m) (ξ : Fin n → K) :
    localVecBracketWeight K n ℓ ξ ≤ localVecBracketWeight K n m ξ := by
  rw [← NNReal.coe_le_coe, coe_localVecBracketWeight, coe_localVecBracketWeight]
  exact pow_le_pow_right₀ (one_le_localVecBracket ξ) h

/-- Continuity of `localVecBracketWeight K n ℓ`. -/
@[fun_prop]
theorem continuous_localVecBracketWeight (n ℓ : ℕ) :
    Continuous (localVecBracketWeight K n ℓ) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun ξ ↦ (localVecBracketWeight K n ℓ ξ : ℝ))
  simp_rw [coe_localVecBracketWeight]
  exact (continuous_localVecBracket K n).pow ℓ

/-- Measurability of `localVecBracketWeight K n ℓ`. -/
theorem measurable_localVecBracketWeight (n ℓ : ℕ) [MeasurableSpace (Fin n → K)]
    [OpensMeasurableSpace (Fin n → K)] : Measurable (localVecBracketWeight K n ℓ) :=
  (continuous_localVecBracketWeight n ℓ).measurable

variable (K) in
/-- The weighted Borel measure $\langle \xi \rangle_{K^n}^\ell \, d\mu_{K^n}(\xi)$ on $K^n$. -/
noncomputable def localVecSobolevMeasure (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (ℓ : ℕ) : Measure (Fin n → K) :=
  (localVecHaar K n).withDensity fun ξ ↦ (localVecBracketWeight K n ℓ ξ : ℝ≥0∞)

/-- Defining formula for `localVecSobolevMeasure`. -/
theorem localVecSobolevMeasure_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (ℓ : ℕ) :
    localVecSobolevMeasure K n ℓ =
      (localVecHaar K n).withDensity fun ξ ↦ (localVecBracketWeight K n ℓ ξ : ℝ≥0∞) := by
  rfl

/-- At order `ℓ = 0`, `localVecSobolevMeasure K n 0` equals `localVecHaar K n`. -/
@[simp, grind =]
theorem localVecSobolevMeasure_zero (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : localVecSobolevMeasure K n 0 = localVecHaar K n := by
  rw [localVecSobolevMeasure_def]
  have h1 : (fun ξ : Fin n → K ↦ (localVecBracketWeight K n 0 ξ : ℝ≥0∞)) = 1 := by
    ext ξ
    rw [Pi.one_apply, ← ENNReal.coe_one, ENNReal.coe_inj]
    exact NNReal.coe_injective (by simp [coe_localVecBracketWeight])
  rw [h1, withDensity_one]

/-- Monotonicity of `localVecSobolevMeasure`: if `ℓ ≤ m`, then `μ_ℓ ≤ μ_m`. -/
theorem localVecSobolevMeasure_mono {n ℓ m : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (h : ℓ ≤ m) :
    localVecSobolevMeasure K n ℓ ≤ localVecSobolevMeasure K n m :=
  withDensity_mono
    (Filter.Eventually.of_forall fun ξ ↦ ENNReal.coe_le_coe.mpr (localVecBracketWeight_mono h ξ))

/-- `localVecHaar K n ≤ localVecSobolevMeasure K n ℓ`. -/
theorem localVecHaar_le_localVecSobolevMeasure (n ℓ : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : localVecHaar K n ≤ localVecSobolevMeasure K n ℓ := by
  simpa only [localVecSobolevMeasure_zero] using
    localVecSobolevMeasure_mono (K := K) (n := n) (Nat.zero_le ℓ)

/-- `localVecHaar K n ≪ localVecSobolevMeasure K n ℓ`. -/
theorem localVecHaar_absolutelyContinuous_localVecSobolevMeasure (n ℓ : ℕ)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] :
    localVecHaar K n ≪ localVecSobolevMeasure K n ℓ :=
  Measure.absolutelyContinuous_of_le (localVecHaar_le_localVecSobolevMeasure n ℓ)

/-- `localVecSobolevMeasure K n ℓ ≪ localVecHaar K n`. -/
theorem localVecSobolevMeasure_absolutelyContinuous_localVecHaar (n ℓ : ℕ)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] :
    localVecSobolevMeasure K n ℓ ≪ localVecHaar K n :=
  withDensity_absolutelyContinuous _ _

/-- `localVecSobolevMeasure K n ℓ` is $\sigma$-finite. -/
instance instSigmaFiniteLocalVecSobolevMeasure (n ℓ : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : SigmaFinite (localVecSobolevMeasure K n ℓ) :=
  SigmaFinite.withDensity (localVecBracketWeight K n ℓ)

end WeightedMeasure

/-! ### Zúñiga-Galindo Hilbert--Sobolev Space $\mathcal{H}_\ell(K^n)$ -/

section HilbertSobolev

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma memLp_fourier_zero_of {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) :
    MemLp (localVecFourierLp K n χ hχ 0 : (Fin n → K) → ℂ) 2 (localVecSobolevMeasure K n ℓ) := by
  rw [map_zero]
  exact (MemLp.zero (μ := localVecSobolevMeasure K n ℓ) (p := 2)).ae_eq
    ((localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq
      (Lp.coeFn_zero ℂ 2 (localVecHaar K n)).symm)

private lemma memLp_fourier_add_of {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u v : Lp ℂ 2 (localVecHaar K n)}
    (hu : MemLp (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) 2 (localVecSobolevMeasure K n ℓ))
    (hv : MemLp (localVecFourierLp K n χ hχ v : (Fin n → K) → ℂ) 2
      (localVecSobolevMeasure K n ℓ)) :
    MemLp (localVecFourierLp K n χ hχ (u + v) : (Fin n → K) → ℂ) 2
      (localVecSobolevMeasure K n ℓ) := by
  have hae_haar : (localVecFourierLp K n χ hχ (u + v) : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) +
        (localVecFourierLp K n χ hχ v : (Fin n → K) → ℂ) := by
    rw [map_add]
    exact Lp.coeFn_add (localVecFourierLp K n χ hχ u) (localVecFourierLp K n χ hχ v)
  exact (hu.add hv).ae_eq
    ((localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq hae_haar.symm)

private lemma memLp_fourier_smul_of {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (c : ℂ)
    {u : Lp ℂ 2 (localVecHaar K n)}
    (hu : MemLp (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) 2
      (localVecSobolevMeasure K n ℓ)) :
    MemLp (localVecFourierLp K n χ hχ (c • u) : (Fin n → K) → ℂ) 2
      (localVecSobolevMeasure K n ℓ) := by
  have hae_haar : (localVecFourierLp K n χ hχ (c • u) : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      c • (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) := by
    rw [map_smul]
    exact Lp.coeFn_smul c (localVecFourierLp K n χ hχ u)
  exact (hu.const_smul c).ae_eq
    ((localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq hae_haar.symm)

variable (K) in
/-- The $\mathbb{C}$-linear subspace of $L^2(K^n)$ defining the Zúñiga-Galindo Sobolev space
$\mathcal{H}_\ell(K^n)$. -/
noncomputable def localVecSobolevSubmodule (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) :
    Submodule ℂ (Lp ℂ 2 (localVecHaar K n)) where
  carrier := {u | MemLp (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) 2
    (localVecSobolevMeasure K n ℓ)}
  zero_mem' := memLp_fourier_zero_of hχ
  add_mem' := fun hu hv ↦ memLp_fourier_add_of hχ hu hv
  smul_mem' := fun c _ hu ↦ memLp_fourier_smul_of hχ c hu

/-- Defining carrier formula for `localVecSobolevSubmodule`. -/
theorem localVecSobolevSubmodule_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) :
    (localVecSobolevSubmodule K n χ hχ ℓ : Set (Lp ℂ 2 (localVecHaar K n))) =
      {u | MemLp (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) 2
        (localVecSobolevMeasure K n ℓ)} := by
  rfl

/-- Membership characterization for `localVecSobolevSubmodule`. -/
@[simp, grind =]
theorem mem_localVecSobolevSubmodule_iff {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u : Lp ℂ 2 (localVecHaar K n)} :
    u ∈ localVecSobolevSubmodule K n χ hχ ℓ ↔
      MemLp (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) 2
        (localVecSobolevMeasure K n ℓ) := by
  rfl

/-- Integrability characterization of `localVecSobolevSubmodule`. -/
theorem mem_localVecSobolevSubmodule_iff_integrable {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u : Lp ℂ 2 (localVecHaar K n)} :
    u ∈ localVecSobolevSubmodule K n χ hχ ℓ ↔
      Integrable (fun ξ ↦ (localVecBracket K ξ ^ ℓ) *
        ‖(localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) ξ‖ ^ 2) (localVecHaar K n) := by
  have hae : AEStronglyMeasurable (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ)
      (localVecSobolevMeasure K n ℓ) :=
    (Lp.aestronglyMeasurable _).mono_ac
      (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ)
  rw [mem_localVecSobolevSubmodule_iff, memLp_two_iff_integrable_sq_norm hae,
    localVecSobolevMeasure_def,
    integrable_withDensity_iff_integrable_smul (measurable_localVecBracketWeight n ℓ)]
  simp_rw [NNReal.smul_def, smul_eq_mul, coe_localVecBracketWeight]

/-- Antitonicity of `localVecSobolevSubmodule` in the order `ℓ`. -/
theorem localVecSobolevSubmodule_antitone (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    Antitone (localVecSobolevSubmodule K n χ hχ) := fun _ _ h _ hu ↦
  hu.mono_measure (localVecSobolevMeasure_mono h)

variable (K) in
/-- The Zúñiga-Galindo Hilbert--Sobolev space $\mathcal{H}_\ell(K^n)$ of order $\ell \in
\mathbb{N}$, wrapped from the submodule `localVecSobolevSubmodule` so it carries its weighted
Hilbert-space structure directly without typeclass diamonds on `Lp`. -/
@[ext]
structure LocalVecSobolevSpace (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) where
  /-- The underlying `L^2(K^n)` element together with its weighted Fourier integrability. -/
  val : ↥(localVecSobolevSubmodule K n χ hχ ℓ)

namespace LocalVecSobolevSpace

section Instances

variable {n ℓ : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
  {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}

/-- Construct an element of `LocalVecSobolevSpace K n χ hχ ℓ` from an element of
`localVecSobolevSubmodule K n χ hχ ℓ`. -/
noncomputable def ofMem (u : Lp ℂ 2 (localVecHaar K n))
    (hu : u ∈ localVecSobolevSubmodule K n χ hχ ℓ) : LocalVecSobolevSpace K n χ hχ ℓ :=
  ⟨⟨u, hu⟩⟩

/-- The underlying element of `Lp ℂ 2 (localVecHaar K n)`. -/
noncomputable def toL2 (u : LocalVecSobolevSpace K n χ hχ ℓ) : Lp ℂ 2 (localVecHaar K n) :=
  u.val.val

/-- `toL2` recovers the input element from `ofMem`. -/
@[simp, grind =]
theorem toL2_ofMem (u : Lp ℂ 2 (localVecHaar K n))
    (hu : u ∈ localVecSobolevSubmodule K n χ hχ ℓ) : (ofMem u hu).toL2 = u := by
  rfl

/-- Weighted $L^2_\ell$ membership of the Fourier transform of `u`. -/
theorem mem_sobolev (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    MemLp (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) 2
      (localVecSobolevMeasure K n ℓ) := u.val.property

/-- The Fourier transform of `u` in the weighted Lebesgue space
`Lp ℂ 2 (localVecSobolevMeasure K n ℓ)`. -/
noncomputable def fourierWeightedLp (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    Lp ℂ 2 (localVecSobolevMeasure K n ℓ) :=
  u.mem_sobolev.toLp (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ)

/-- Defining formula for `fourierWeightedLp`. -/
theorem fourierWeightedLp_def (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    u.fourierWeightedLp =
      u.mem_sobolev.toLp (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) := by
  rfl

/-- Almost-everywhere representative of `fourierWeightedLp` with respect to the weighted
measure. -/
theorem coeFn_fourierWeightedLp (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    (u.fourierWeightedLp : (Fin n → K) → ℂ) =ᵐ[localVecSobolevMeasure K n ℓ]
      (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) :=
  u.mem_sobolev.coeFn_toLp

/-- Extensionality via `toL2`. -/
@[ext]
theorem ext_toL2 {u v : LocalVecSobolevSpace K n χ hχ ℓ} (h : u.toL2 = v.toL2) : u = v :=
  LocalVecSobolevSpace.ext (Subtype.ext h)

/-- The additive commutative group structure on `LocalVecSobolevSpace K n χ hχ ℓ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (LocalVecSobolevSpace K n χ hχ ℓ) :=
  fast_instance% Equiv.addCommGroup
    { toFun := fun u ↦ u.val
      invFun := fun v ↦ ⟨v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Coercion `toL2` maps `0` to `0`. -/
@[simp, grind =]
theorem toL2_zero : (0 : LocalVecSobolevSpace K n χ hχ ℓ).toL2 = 0 := by rfl

/-- Coercion `toL2` preserves addition. -/
@[simp, grind =]
theorem toL2_add (u v : LocalVecSobolevSpace K n χ hχ ℓ) :
    (u + v).toL2 = u.toL2 + v.toL2 := by rfl

/-- Coercion `toL2` preserves negation. -/
@[simp, grind =]
theorem toL2_neg (u : LocalVecSobolevSpace K n χ hχ ℓ) : (-u).toL2 = -u.toL2 := by rfl

/-- Coercion `toL2` preserves subtraction. -/
@[simp, grind =]
theorem toL2_sub (u v : LocalVecSobolevSpace K n χ hχ ℓ) :
    (u - v).toL2 = u.toL2 - v.toL2 := by rfl

/-- Submodule-element compatibility with addition on `LocalVecSobolevSpace`. -/
theorem val_add (u v : LocalVecSobolevSpace K n χ hχ ℓ) : (u + v).val = u.val + v.val := by rfl

/-- The complex vector-space structure on `LocalVecSobolevSpace K n χ hχ ℓ`. -/
noncomputable instance instModule : Module ℂ (LocalVecSobolevSpace K n χ hχ ℓ) :=
  fast_instance% AddEquiv.module ℂ
    { toFun := fun u ↦ u.val
      invFun := fun v ↦ ⟨v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := val_add }

/-- Coercion `toL2` preserves complex scalar multiplication. -/
@[simp, grind =]
theorem toL2_smul (c : ℂ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    (c • u).toL2 = c • u.toL2 := by rfl

/-- Additivity of `fourierWeightedLp`. -/
@[simp, grind =]
theorem fourierWeightedLp_add (u v : LocalVecSobolevSpace K n χ hχ ℓ) :
    (u + v).fourierWeightedLp = u.fourierWeightedLp + v.fourierWeightedLp := by
  ext1
  have h1 := u.coeFn_fourierWeightedLp
  have h2 := v.coeFn_fourierWeightedLp
  have h12 := (u + v).coeFn_fourierWeightedLp
  have hadd := Lp.coeFn_add u.fourierWeightedLp v.fourierWeightedLp
  have hhaar : (localVecFourierLp K n χ hχ (u + v).toL2 : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) +
        (localVecFourierLp K n χ hχ v.toL2 : (Fin n → K) → ℂ) := by
    rw [toL2_add, map_add]
    exact Lp.coeFn_add (localVecFourierLp K n χ hχ u.toL2) (localVecFourierLp K n χ hχ v.toL2)
  have hμ := (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq hhaar
  filter_upwards [h1, h2, h12, hadd, hμ] with ξ hξ1 hξ2 hξ12 hξa hξm
  rw [hξ12, hξm, Pi.add_apply, ← hξ1, ← hξ2, ← Pi.add_apply, ← hξa]

/-- Complex scalar homogeneity of `fourierWeightedLp`. -/
@[simp, grind =]
theorem fourierWeightedLp_smul (c : ℂ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    (c • u).fourierWeightedLp = c • u.fourierWeightedLp := by
  ext1
  have h1 := u.coeFn_fourierWeightedLp
  have hc1 := (c • u).coeFn_fourierWeightedLp
  have hsmul := Lp.coeFn_smul c u.fourierWeightedLp
  have hhaar : (localVecFourierLp K n χ hχ (c • u).toL2 : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      c • (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) := by
    rw [toL2_smul, map_smul]
    exact Lp.coeFn_smul c (localVecFourierLp K n χ hχ u.toL2)
  have hμ := (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq hhaar
  filter_upwards [h1, hc1, hsmul, hμ] with ξ hξ1 hξc hξs hξm
  rw [hξc, hξm, Pi.smul_apply, ← hξ1, ← Pi.smul_apply, ← hξs]

/-- The $\mathbb{C}$-linear Fourier embedding $\mathcal{H}_\ell(K^n) \to L^2_\ell(K^n)$. -/
noncomputable def fourierWeightedLinearMap :
    LocalVecSobolevSpace K n χ hχ ℓ →ₗ[ℂ] Lp ℂ 2 (localVecSobolevMeasure K n ℓ) where
  toFun := fun u ↦ u.fourierWeightedLp
  map_add' := fourierWeightedLp_add
  map_smul' := fun c u ↦ by simp

/-- Evaluation of `fourierWeightedLinearMap`. -/
@[simp, grind =]
theorem fourierWeightedLinearMap_apply (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    fourierWeightedLinearMap u = u.fourierWeightedLp := by rfl

/-- Injectivity of `fourierWeightedLinearMap`. -/
theorem fourierWeightedLinearMap_injective :
    Function.Injective
      (fourierWeightedLinearMap (K := K) (n := n) (χ := χ) (hχ := hχ) (ℓ := ℓ)) := by
  intro u v huv
  rw [fourierWeightedLinearMap_apply, fourierWeightedLinearMap_apply] at huv
  have h_eq : (u.fourierWeightedLp : (Fin n → K) → ℂ) = v.fourierWeightedLp :=
    congrArg (fun g : Lp ℂ 2 (localVecSobolevMeasure K n ℓ) ↦ (g : (Fin n → K) → ℂ)) huv
  have hae_w : (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) =ᵐ[
      localVecSobolevMeasure K n ℓ] (localVecFourierLp K n χ hχ v.toL2 : (Fin n → K) → ℂ) := by
    filter_upwards [u.coeFn_fourierWeightedLp, v.coeFn_fourierWeightedLp] with ξ hξu hξv
    rw [← hξu, ← hξv, h_eq]
  have hae_h := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n ℓ).ae_eq hae_w
  exact ext_toL2 ((localVecFourierLp K n χ hχ).injective (Lp.ext hae_h))

private lemma fourierWeightedLinearMap_surjective :
    Function.Surjective
      (fourierWeightedLinearMap (K := K) (n := n) (χ := χ) (hχ := hχ) (ℓ := ℓ)) := by
  intro h
  have hh_haar : MemLp (h : (Fin n → K) → ℂ) 2 (localVecHaar K n) :=
    (Lp.memLp h).mono_measure (localVecHaar_le_localVecSobolevMeasure n ℓ)
  let g : Lp ℂ 2 (localVecHaar K n) := hh_haar.toLp (h : (Fin n → K) → ℂ)
  let u₀ : Lp ℂ 2 (localVecHaar K n) := (localVecFourierLp K n χ hχ).symm g
  have hu₀_mem : u₀ ∈ localVecSobolevSubmodule K n χ hχ ℓ := by
    rw [mem_localVecSobolevSubmodule_iff]
    have hg : localVecFourierLp K n χ hχ u₀ = g :=
      (localVecFourierLp K n χ hχ).apply_symm_apply g
    have hae_w : (localVecFourierLp K n χ hχ u₀ : (Fin n → K) → ℂ) =ᵐ[
        localVecSobolevMeasure K n ℓ] (h : (Fin n → K) → ℂ) := by
      rw [hg]
      exact (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq
        hh_haar.coeFn_toLp
    exact (Lp.memLp h).ae_eq hae_w.symm
  refine ⟨ofMem u₀ hu₀_mem, ?_⟩
  rw [fourierWeightedLinearMap_apply]
  ext1
  have hg : localVecFourierLp K n χ hχ u₀ = g :=
    (localVecFourierLp K n χ hχ).apply_symm_apply g
  have hae1 := (ofMem u₀ hu₀_mem).coeFn_fourierWeightedLp
  have hae2 := (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ).ae_eq
    hh_haar.coeFn_toLp
  filter_upwards [hae1, hae2] with ξ hξ1 hξ2
  rw [hξ1, toL2_ofMem, hg]
  exact hξ2

/-- The Hilbert norm on `LocalVecSobolevSpace K n χ hχ ℓ` induced by $L^2_\ell(K^n)$. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (LocalVecSobolevSpace K n χ hχ ℓ) :=
  NormedAddCommGroup.induced (LocalVecSobolevSpace K n χ hχ ℓ)
    (Lp ℂ 2 (localVecSobolevMeasure K n ℓ))
    (fourierWeightedLinearMap (K := K) (n := n) (χ := χ) (hχ := hχ) (ℓ := ℓ)).toAddMonoidHom
    fourierWeightedLinearMap_injective

/-- The `NormedSpace ℂ` instance on `LocalVecSobolevSpace K n χ hχ ℓ`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (LocalVecSobolevSpace K n χ hχ ℓ) :=
  NormedSpace.induced ℂ (LocalVecSobolevSpace K n χ hχ ℓ)
    (Lp ℂ 2 (localVecSobolevMeasure K n ℓ))
    (fourierWeightedLinearMap (K := K) (n := n) (χ := χ) (hχ := hχ) (ℓ := ℓ))

/-- The sesquilinear inner product on `LocalVecSobolevSpace K n χ hχ ℓ` (Mathlib conjugate-left
convention: $\langle u, v \rangle = \langle \widehat{u}, \widehat{v} \rangle_{L^2_\ell}$). -/
noncomputable instance instInner : Inner ℂ (LocalVecSobolevSpace K n χ hχ ℓ) :=
  ⟨fun u v ↦ ⟪u.fourierWeightedLp, v.fourierWeightedLp⟫_ℂ⟩

/-- Norm equality `‖u‖ = ‖u.fourierWeightedLp‖`. -/
theorem norm_def_weighted (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    ‖u‖ = ‖u.fourierWeightedLp‖ := by rfl

/-- Inner product equality `⟪u, v⟫_ℂ = ⟪u.fourierWeightedLp, v.fourierWeightedLp⟫_ℂ`. -/
theorem inner_def_weighted (u v : LocalVecSobolevSpace K n χ hχ ℓ) :
    ⟪u, v⟫_ℂ = ⟪u.fourierWeightedLp, v.fourierWeightedLp⟫_ℂ := by rfl

/-- The complex inner product space structure on `LocalVecSobolevSpace K n χ hχ ℓ`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (LocalVecSobolevSpace K n χ hχ ℓ) :=
  InnerProductSpace.mk
    (fun u ↦ by
      rw [norm_def_weighted, inner_def_weighted]
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u.fourierWeightedLp)
    (fun u v ↦ by
      rw [inner_def_weighted, inner_def_weighted]
      exact InnerProductSpace.conj_inner_symm (𝕜 := ℂ) u.fourierWeightedLp v.fourierWeightedLp)
    (fun u v w ↦ by
      rw [inner_def_weighted, inner_def_weighted, inner_def_weighted, fourierWeightedLp_add]
      exact InnerProductSpace.add_left (𝕜 := ℂ)
        u.fourierWeightedLp v.fourierWeightedLp w.fourierWeightedLp)
    (fun u v r ↦ by
      rw [inner_def_weighted, inner_def_weighted, fourierWeightedLp_smul]
      exact InnerProductSpace.smul_left (𝕜 := ℂ) u.fourierWeightedLp v.fourierWeightedLp r)

private theorem fourierWeightedLinearMap_bijective :
    Function.Bijective
      (fourierWeightedLinearMap (K := K) (n := n) (χ := χ) (hχ := hχ) (ℓ := ℓ)) :=
  ⟨fourierWeightedLinearMap_injective, fourierWeightedLinearMap_surjective⟩

/-- Unitary Fourier isomorphism $\mathcal{F}_\chi : \mathcal{H}_\ell(K^n) \xrightarrow{\sim}
L^2_\ell(K^n)$. -/
noncomputable def fourierWeightedEquiv :
    LocalVecSobolevSpace K n χ hχ ℓ ≃ₗᵢ[ℂ] Lp ℂ 2 (localVecSobolevMeasure K n ℓ) :=
  { toLinearEquiv := LinearEquiv.ofBijective fourierWeightedLinearMap
      fourierWeightedLinearMap_bijective
    norm_map' := fun u ↦ by
      change ‖(LinearEquiv.ofBijective fourierWeightedLinearMap
        fourierWeightedLinearMap_bijective) u‖ = ‖u‖
      rw [LinearEquiv.ofBijective_apply, fourierWeightedLinearMap_apply, norm_def_weighted] }

/-- Evaluation of `fourierWeightedEquiv`. -/
@[simp, grind =]
theorem fourierWeightedEquiv_apply (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    fourierWeightedEquiv u = u.fourierWeightedLp := by rfl

/-- Completeness of the Hilbert space `LocalVecSobolevSpace K n χ hχ ℓ`. -/
noncomputable instance instCompleteSpace : CompleteSpace (LocalVecSobolevSpace K n χ hχ ℓ) :=
  (fourierWeightedEquiv (K := K) (n := n) (χ := χ) (hχ := hχ)
    (ℓ := ℓ)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

private noncomputable def zeroLpEquivL2 :
    Lp ℂ 2 (localVecSobolevMeasure K n 0) ≃ₗᵢ[ℂ] Lp ℂ 2 (localVecHaar K n) :=
  have hmeas : localVecSobolevMeasure K n 0 = localVecHaar K n := localVecSobolevMeasure_zero n
  { toLinearEquiv :=
      { toFun := fun g ↦ (Lp.memLp g |>.mono_measure hmeas.ge).toLp (g : (Fin n → K) → ℂ)
        map_add' := fun g₁ g₂ ↦ by
          ext1
          let f₁ : Lp ℂ 2 (localVecHaar K n) :=
            (Lp.memLp g₁ |>.mono_measure hmeas.ge).toLp (g₁ : (Fin n → K) → ℂ)
          let f₂ : Lp ℂ 2 (localVecHaar K n) :=
            (Lp.memLp g₂ |>.mono_measure hmeas.ge).toLp (g₂ : (Fin n → K) → ℂ)
          have h1 := ((Lp.memLp g₁).mono_measure hmeas.ge).coeFn_toLp
          have h2 := ((Lp.memLp g₂).mono_measure hmeas.ge).coeFn_toLp
          have h12 := ((Lp.memLp (g₁ + g₂)).mono_measure hmeas.ge).coeFn_toLp
          have hadd := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n 0).ae_eq
            (Lp.coeFn_add g₁ g₂)
          filter_upwards [h1, h2, h12, Lp.coeFn_add f₁ f₂, hadd] with ξ a1 a2 a12 b1 b2
          rw [a12, b2, Pi.add_apply, ← a1, ← a2, ← Pi.add_apply, ← b1]
        map_smul' := fun c g ↦ by
          ext1
          let f : Lp ℂ 2 (localVecHaar K n) :=
            (Lp.memLp g |>.mono_measure hmeas.ge).toLp (g : (Fin n → K) → ℂ)
          have h1 := ((Lp.memLp g).mono_measure hmeas.ge).coeFn_toLp
          have hc := ((Lp.memLp (c • g)).mono_measure hmeas.ge).coeFn_toLp
          have hsm := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n 0).ae_eq
            (Lp.coeFn_smul c g)
          filter_upwards [h1, hc, Lp.coeFn_smul c f, hsm] with ξ a1 ac b1 b2
          simp only [RingHom.id_apply]
          rw [ac, b2, Pi.smul_apply, ← a1, ← Pi.smul_apply, ← b1]
        invFun := fun g ↦ (Lp.memLp g |>.mono_measure hmeas.le).toLp (g : (Fin n → K) → ℂ)
        left_inv := fun g ↦ by
          ext1
          have ha := (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n 0).ae_eq
            ((Lp.memLp g).mono_measure hmeas.ge).coeFn_toLp
          have hb := ((Lp.memLp ((Lp.memLp g |>.mono_measure hmeas.ge).toLp
            (g : (Fin n → K) → ℂ))).mono_measure hmeas.le).coeFn_toLp
          filter_upwards [ha, hb] with ξ hξa hξb
          exact hξb.trans hξa
        right_inv := fun g ↦ by
          ext1
          have ha := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n 0).ae_eq
            ((Lp.memLp g).mono_measure hmeas.le).coeFn_toLp
          have hb := ((Lp.memLp ((Lp.memLp g |>.mono_measure hmeas.le).toLp
            (g : (Fin n → K) → ℂ))).mono_measure hmeas.ge).coeFn_toLp
          filter_upwards [ha, hb] with ξ hξa hξb
          exact hξb.trans hξa }
    norm_map' := fun g ↦ by
      change ‖(Lp.memLp g |>.mono_measure hmeas.ge).toLp (g : (Fin n → K) → ℂ)‖ = ‖g‖
      let gf : (Fin n → K) → ℂ := (g : (Fin n → K) → ℂ)
      rw [Lp.norm_toLp, show eLpNorm gf 2 (localVecHaar K n) =
        eLpNorm gf 2 (localVecSobolevMeasure K n 0) from
          congrArg (fun μ ↦ eLpNorm gf 2 μ) hmeas.symm,
        Lp.norm_def] }

private lemma zeroLpEquivL2_apply (g : Lp ℂ 2 (localVecSobolevMeasure K n 0)) :
    (zeroLpEquivL2 g : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] (g : (Fin n → K) → ℂ) := by
  exact ((Lp.memLp g).mono_measure (localVecSobolevMeasure_zero n).ge).coeFn_toLp

/-- Unitary isomorphism $\mathcal{H}_0(K^n) \simeq_{\mathbb{C}} L^2(K^n, \mu_{K^n})$. -/
noncomputable def zeroEquivL2 :
    LocalVecSobolevSpace K n χ hχ 0 ≃ₗᵢ[ℂ] Lp ℂ 2 (localVecHaar K n) :=
  ((fourierWeightedEquiv (K := K) (n := n) (χ := χ) (hχ := hχ) (ℓ := 0)).trans
    (zeroLpEquivL2 (K := K) (n := n))).trans (localVecFourierLp K n χ hχ).symm

/-- `zeroEquivL2` acts as the underlying `toL2` coercion. -/
@[simp, grind =]
theorem zeroEquivL2_apply (u : LocalVecSobolevSpace K n χ hχ 0) :
    zeroEquivL2 u = u.toL2 := by
  change (localVecFourierLp K n χ hχ).symm (zeroLpEquivL2 (fourierWeightedEquiv u)) = u.toL2
  rw [fourierWeightedEquiv_apply]
  apply (localVecFourierLp K n χ hχ).injective
  rw [(localVecFourierLp K n χ hχ).apply_symm_apply]
  ext1
  have ha := zeroLpEquivL2_apply u.fourierWeightedLp
  have hb := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n 0).ae_eq
    u.coeFn_fourierWeightedLp
  filter_upwards [ha, hb] with ξ hξa hξb
  exact hξa.trans hξb

/-- Underlying $L^2$ element of `zeroEquivL2.symm g`. -/
@[simp, grind =]
theorem toL2_zeroEquivL2_symm (g : Lp ℂ 2 (localVecHaar K n)) :
    (zeroEquivL2 (K := K) (n := n) (χ := χ) (hχ := hχ).symm g).toL2 = g := by
  rw [← zeroEquivL2_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Norm of `u` at order `0` agrees with `‖u.toL2‖`. -/
theorem norm_zero_eq_norm_toL2 (u : LocalVecSobolevSpace K n χ hχ 0) :
    ‖u‖ = ‖u.toL2‖ := by
  simpa [zeroEquivL2_apply] using (zeroEquivL2.norm_map u).symm

private lemma norm_cast_le_raw {m ℓ : ℕ} (h : ℓ ≤ m) (u : LocalVecSobolevSpace K n χ hχ m) :
    ‖ofMem u.toL2 (localVecSobolevSubmodule_antitone n χ hχ h
      ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev))‖ ≤ ‖u‖ := by
  let v : LocalVecSobolevSpace K n χ hχ ℓ :=
    ofMem u.toL2 (localVecSobolevSubmodule_antitone n χ hχ h
      ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev))
  change ‖v‖ ≤ ‖u‖
  rw [norm_def_weighted, norm_def_weighted, Lp.norm_def, Lp.norm_def]
  have he1 : eLpNorm v.fourierWeightedLp 2 (localVecSobolevMeasure K n ℓ) =
      eLpNorm (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) 2
        (localVecSobolevMeasure K n ℓ) := by
    refine eLpNorm_congr_ae ?_
    simpa [v] using v.coeFn_fourierWeightedLp
  have he2 : eLpNorm u.fourierWeightedLp 2 (localVecSobolevMeasure K n m) =
      eLpNorm (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) 2
        (localVecSobolevMeasure K n m) :=
    eLpNorm_congr_ae u.coeFn_fourierWeightedLp
  rw [he1, he2]
  exact ENNReal.toReal_mono (by rw [← he2]; exact Lp.eLpNorm_ne_top u.fourierWeightedLp)
    (eLpNorm_mono_measure _ (localVecSobolevMeasure_mono h))

private noncomputable def castLinearMap {m ℓ : ℕ} (h : ℓ ≤ m) :
    LocalVecSobolevSpace K n χ hχ m →ₗ[ℂ] LocalVecSobolevSpace K n χ hχ ℓ where
  toFun u := ofMem u.toL2 (localVecSobolevSubmodule_antitone n χ hχ h
    ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev))
  map_add' _ _ := ext_toL2 (by simp)
  map_smul' _ _ := ext_toL2 (by simp)

/-- Continuous contractive embedding $\mathcal{H}_m(K^n) \hookrightarrow \mathcal{H}_\ell(K^n)$
for $\ell \le m$. -/
noncomputable def cast {m ℓ : ℕ} (h : ℓ ≤ m) :
    LocalVecSobolevSpace K n χ hχ m →L[ℂ] LocalVecSobolevSpace K n χ hχ ℓ :=
  (castLinearMap h).mkContinuous 1 fun u ↦ by
    change ‖ofMem u.toL2 _‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact norm_cast_le_raw h u

/-- `toL2` commutes with the Sobolev inclusion `cast`. -/
@[simp, grind =]
theorem toL2_cast {m ℓ : ℕ} (h : ℓ ≤ m) (u : LocalVecSobolevSpace K n χ hχ m) :
    (cast h u).toL2 = u.toL2 := by
  change ((castLinearMap h).mkContinuous 1 _ u).toL2 = u.toL2
  rw [LinearMap.mkContinuous_apply]
  exact toL2_ofMem _ _

/-- Contraction bound `‖cast h u‖ ≤ ‖u‖` for $\ell \le m$. -/
theorem norm_cast_le {m ℓ : ℕ} (h : ℓ ≤ m) (u : LocalVecSobolevSpace K n χ hχ m) :
    ‖cast h u‖ ≤ ‖u‖ := by
  have hcast : cast h u = ofMem u.toL2 (localVecSobolevSubmodule_antitone n χ hχ h
      ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev)) :=
    ext_toL2 (by simp)
  rw [hcast]
  exact norm_cast_le_raw h u

end Instances

end LocalVecSobolevSpace

/-- Explicit weighted Fourier integral formula for the Hilbert inner product on
$\mathcal{H}_\ell(K^n)$:
$\langle u, v \rangle_\ell = \int_{K^n} \langle \xi \rangle^\ell \overline{\widehat{u}(\xi)}
\widehat{v}(\xi)\,d\xi$. -/
theorem localVecSobolevSpace_inner_eq_integral {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (u v : LocalVecSobolevSpace K n χ hχ ℓ) :
    ⟪u, v⟫_ℂ = ∫ ξ, ((localVecBracket K ξ ^ ℓ : ℝ) : ℂ) *
      (star ((localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ) *
        (localVecFourierLp K n χ hχ v.toL2 : (Fin n → K) → ℂ) ξ) ∂(localVecHaar K n) := by
  rw [LocalVecSobolevSpace.inner_def_weighted, L2.inner_def]
  let f : (Fin n → K) → ℂ := fun ξ ↦ ⟪(u.fourierWeightedLp : (Fin n → K) → ℂ) ξ,
    (v.fourierWeightedLp : (Fin n → K) → ℂ) ξ⟫_ℂ
  change ∫ ξ, f ξ ∂(localVecSobolevMeasure K n ℓ) = _
  rw [localVecSobolevMeasure_def,
    integral_withDensity_eq_integral_smul (measurable_localVecBracketWeight n ℓ)]
  refine integral_congr_ae ?_
  have hae1 := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n ℓ).ae_eq
    u.coeFn_fourierWeightedLp
  have hae2 := (localVecHaar_absolutelyContinuous_localVecSobolevMeasure n ℓ).ae_eq
    v.coeFn_fourierWeightedLp
  filter_upwards [hae1, hae2] with ξ hξ1 hξ2
  dsimp only [f]
  rw [hξ1, hξ2, RCLike.inner_apply', NNReal.smul_def, coe_localVecBracketWeight,
    Complex.real_smul, RCLike.star_def]

/-- Explicit weighted Fourier $L^2$-norm integral formula on $\mathcal{H}_\ell(K^n)$:
$\|u\|_\ell^2 = \int_{K^n} \langle \xi \rangle^\ell \|\widehat{u}(\xi)\|^2\,d\xi$. -/
theorem localVecSobolevSpace_norm_sq_eq_integral {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    ‖u‖ ^ 2 = ∫ ξ, (localVecBracket K ξ ^ ℓ) *
      ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2 ∂(localVecHaar K n) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u, localVecSobolevSpace_inner_eq_integral]
  have hae : (fun ξ ↦ ((localVecBracket K ξ ^ ℓ : ℝ) : ℂ) *
      (star ((localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ) *
        (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ)) =
      fun ξ ↦ (((localVecBracket K ξ ^ ℓ) *
        ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    ext ξ; rw [RCLike.star_def, Complex.conj_mul']; push_cast; ring
  rw [hae, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

end HilbertSobolev

end LocalFieldAnalysis
