module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Distribution.Sobolev

import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Band-Limited Spaces, Sobolev Regularity, and Sinc Plancherel Theory

On a finite-dimensional real inner product space $E$ equipped with Lebesgue measure and a complex
Hilbert space $H$, $f \in L^2(E; H)$ is $\sigma$-*band-limited* ($f \in B_\sigma(E; H)$) if
`Lp.bochnerPlancherelEquiv E H f` vanishes almost everywhere on $\{\xi \in E : \|\xi\| > \sigma\}$.
Building on `Lp.bochnerPlancherelEquiv`, `TemperedDistribution.MemSobolev` / `BesselPotentialSpace`,
`TemperedDistribution.realSobolevFunctions`, `MemSobolev.exists_contDiff_ae_eq`, and `Real.sinc`,
this module develops the $L^2$ subspace and function predicates, spectral $L^1$ integrability and
continuous Fourier inversion, Sobolev regularity of all orders $s \in \mathbb{R}$ (with explicit
$H^s$ norm bounds and $C^k$ representatives), `Real.sinc` Plancherel energy, weighted $L^2$
spectral bounds, and positive/negative witnesses.

## Main declarations

* `MeasureTheory.Lp.IsBandLimited`, `MeasureTheory.Lp.bandLimitedSubspace`,
  `MeasureTheory.IsBandLimited`, `MeasureTheory.IsRealBandLimited`
* `MeasureTheory.Lp.integrable_of_ae_eq_zero_of_lt_norm`,
  `MeasureTheory.Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv`
* `MeasureTheory.Lp.IsBandLimited.memSobolev`,
  `MeasureTheory.Lp.IsBandLimited.norm_toBesselPotentialSpace_le`,
  `MeasureTheory.IsRealBandLimited.mem_realSobolevFunctions`,
  `MeasureTheory.IsBandLimited.exists_contDiff_ae_eq`
* `MeasureTheory.bochnerFourierInv_indicator_Icc`, `MeasureTheory.bochnerFourierInv_sincSpectrum`,
  `MeasureTheory.isRealBandLimited_sinc`, `MeasureTheory.integral_sinc_sq`
* `MeasureTheory.Lp.integral_norm_sq_div_le_of_ae_eq_zero`,
  `MeasureTheory.exists_isRealBandLimited_integral_sq_ne_zero`,
  `MeasureTheory.not_isBandLimited_gaussian_real`
-/

public section
noncomputable section

open MeasureTheory Real Set Filter TemperedDistribution
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap BesselPotentialSpace

namespace MeasureTheory

section Helpers

private theorem lp_norm_sq_eq_integral_norm_sq {E H : Type*}
    [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure E} (g : Lp (α := E) H 2 μ) : ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 ∂μ := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private theorem indicator_const_integrable_and_memLp {E H : Type*}
    [MeasurableSpace E] [NormedAddCommGroup H] {μ : Measure E}
    {s : Set E} (hs_meas : MeasurableSet s) (hs_fin : μ s < ⊤) (v : H) :
    Integrable (s.indicator (fun _ : E ↦ v)) μ ∧
      MemLp (s.indicator (fun _ : E ↦ v)) 2 μ := by
  have hint : Integrable (s.indicator (fun _ : E ↦ v)) μ :=
    (integrableOn_const (hs := hs_fin.ne)).integrable_indicator hs_meas
  have h1 : Integrable (s.indicator (fun _ : E ↦ ‖v‖ ^ 2)) μ :=
    (integrableOn_const (hs := hs_fin.ne)).integrable_indicator hs_meas
  exact ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr
    (h1.congr (.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]))⟩

private theorem finrank_add_two_mul_lt (E : Type*) [AddCommMonoid E] [Module ℝ E] (k : ℕ) :
    (Module.finrank ℝ E : ℝ) + 2 * (k : ℝ) <
      2 * ((Module.finrank ℝ E : ℝ) + 2 * (k : ℝ) + 1) := by
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E), Nat.cast_nonneg (α := ℝ) k]

end Helpers

section LpBandLimited

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Lp

/-- An `L²` function `f : Lp H 2 volume` is `σ`-band-limited if its angular-frequency
Bochner–Plancherel transform vanishes almost everywhere on `{ξ : E | σ < ‖ξ‖}`. -/
def IsBandLimited (σ : ℝ) (f : Lp (α := E) H 2 volume) : Prop :=
  ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → (bochnerPlancherelEquiv E H f) ξ = 0

theorem isBandLimited_def (σ : ℝ) (f : Lp (α := E) H 2 volume) :
    IsBandLimited σ f =
      (∀ᵐ ξ ∂volume, σ < ‖ξ‖ → (bochnerPlancherelEquiv E H f) ξ = 0) := by
  unfold IsBandLimited; rfl

theorem isBandLimited_iff {σ : ℝ} {f : Lp (α := E) H 2 volume} :
    IsBandLimited σ f ↔
      ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → (bochnerPlancherelEquiv E H f) ξ = 0 :=
  Iff.rfl

theorem IsBandLimited.mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {f : Lp (α := E) H 2 volume}
    (hf : IsBandLimited σ₁ f) : IsBandLimited σ₂ f := by
  filter_upwards [hf] with ξ hξ hlt; exact hξ (lt_of_le_of_lt hσ hlt)

@[simp]
theorem isBandLimited_zero (σ : ℝ) : IsBandLimited σ (0 : Lp (α := E) H 2 volume) := by
  rw [isBandLimited_iff, map_zero]
  filter_upwards [Lp.coeFn_zero H 2 (volume : Measure E)] with ξ hξ _; exact hξ

theorem IsBandLimited.add {σ : ℝ} {f g : Lp (α := E) H 2 volume}
    (hf : IsBandLimited σ f) (hg : IsBandLimited σ g) : IsBandLimited σ (f + g) := by
  rw [isBandLimited_iff, map_add]
  filter_upwards [hf, hg, Lp.coeFn_add (bochnerPlancherelEquiv E H f)
    (bochnerPlancherelEquiv E H g)] with ξ hξf hξg hξadd hlt
  rw [hξadd, Pi.add_apply, hξf hlt, hξg hlt, add_zero]

theorem IsBandLimited.neg {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : IsBandLimited σ f) : IsBandLimited σ (-f) := by
  rw [isBandLimited_iff, map_neg]
  filter_upwards [hf, Lp.coeFn_neg (bochnerPlancherelEquiv E H f)] with ξ hξf hξneg hlt
  rw [hξneg, Pi.neg_apply, hξf hlt, neg_zero]

theorem IsBandLimited.sub {σ : ℝ} {f g : Lp (α := E) H 2 volume}
    (hf : IsBandLimited σ f) (hg : IsBandLimited σ g) : IsBandLimited σ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsBandLimited.smul {σ : ℝ} (c : ℂ) {f : Lp (α := E) H 2 volume}
    (hf : IsBandLimited σ f) : IsBandLimited σ (c • f) := by
  rw [isBandLimited_iff, map_smul]
  filter_upwards [hf, Lp.coeFn_smul c (bochnerPlancherelEquiv E H f)] with ξ hξf hξsmul hlt
  rw [hξsmul, Pi.smul_apply, hξf hlt, smul_zero]

/-- A `σ`-band-limited `L²` function with negative bandwidth `σ < 0` vanishes in `L²`. -/
theorem IsBandLimited.eq_zero_of_lt_zero {σ : ℝ} (hσ : σ < 0) {f : Lp (α := E) H 2 volume}
    (hf : IsBandLimited σ f) : f = 0 := by
  apply (bochnerPlancherelEquiv E H).injective
  rw [map_zero]; apply Lp.ext
  filter_upwards [hf, Lp.coeFn_zero H 2 (volume : Measure E)] with ξ hξ h0
  rw [h0]; exact hξ (lt_of_lt_of_le hσ (norm_nonneg ξ))

variable (E H) in
/-- The `ℂ`-linear subspace of `σ`-band-limited functions in `L²(E; H)`. -/
def bandLimitedSubspace (σ : ℝ) : Submodule ℂ (Lp (α := E) H 2 volume) where
  carrier := {f | IsBandLimited σ f}
  add_mem' := IsBandLimited.add
  zero_mem' := isBandLimited_zero σ
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_bandLimitedSubspace {σ : ℝ} {f : Lp (α := E) H 2 volume} :
    f ∈ bandLimitedSubspace E H σ ↔ IsBandLimited σ f := Iff.rfl

/-- `Lp.bandLimitedSubspace` is monotone in the bandwidth `σ`. -/
theorem bandLimitedSubspace_mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    bandLimitedSubspace E H σ₁ ≤ bandLimitedSubspace E H σ₂ := fun _ hf ↦ hf.mono hσ

end Lp

end LpBandLimited

section FunctionBandLimited

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `f : E → H` is `σ`-band-limited (`f ∈ B_σ(E; H)`) if it agrees a.e. with the inverse
Bochner–Plancherel transform of an `L²` spectrum vanishing a.e. on `{ξ | σ < ‖ξ‖}`. -/
def IsBandLimited (σ : ℝ) (f : E → H) : Prop :=
  ∃ fHat : Lp (α := E) H 2 volume,
    (∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0) ∧
      (⇑((Lp.bochnerPlancherelEquiv E H).symm fHat) : E → H) =ᵐ[volume] f

theorem isBandLimited_def (σ : ℝ) (f : E → H) :
    IsBandLimited σ f = (∃ fHat : Lp (α := E) H 2 volume,
      (∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0) ∧
        (⇑((Lp.bochnerPlancherelEquiv E H).symm fHat) : E → H) =ᵐ[volume] f) := by
  unfold IsBandLimited; rfl

theorem IsBandLimited.memLp_two {σ : ℝ} {f : E → H} (hf : IsBandLimited σ f) :
    MemLp f 2 volume :=
  (Lp.memLp ((Lp.bochnerPlancherelEquiv E H).symm hf.choose)).ae_eq hf.choose_spec.2

/-- Characterization of `IsBandLimited` via `MemLp f 2 volume` and `Lp.IsBandLimited`. -/
theorem isBandLimited_iff_memLp_and_ae {σ : ℝ} {f : E → H} :
    IsBandLimited σ f ↔ ∃ hf : MemLp f 2 volume, Lp.IsBandLimited σ (hf.toLp f) := by
  constructor
  · rintro ⟨fHat, hvan, hae⟩
    have hf := (Lp.memLp ((Lp.bochnerPlancherelEquiv E H).symm fHat)).ae_eq hae
    have hto : hf.toLp f = (Lp.bochnerPlancherelEquiv E H).symm fHat :=
      Lp.ext (hf.coeFn_toLp.trans hae.symm)
    refine ⟨hf, ?_⟩
    rwa [Lp.isBandLimited_iff, hto, (Lp.bochnerPlancherelEquiv E H).apply_symm_apply]
  · rintro ⟨hf, hbl⟩
    exact ⟨Lp.bochnerPlancherelEquiv E H (hf.toLp f), hbl, by
      rw [(Lp.bochnerPlancherelEquiv E H).symm_apply_apply]; exact hf.coeFn_toLp⟩

theorem isBandLimited_iff_lp {σ : ℝ} {f : E → H} (hf : MemLp f 2 volume) :
    IsBandLimited σ f ↔ Lp.IsBandLimited σ (hf.toLp f) := by
  rw [isBandLimited_iff_memLp_and_ae]
  exact ⟨fun ⟨hf', h'⟩ ↦ by rwa [show hf.toLp f = hf'.toLp f from
    Lp.ext (hf.coeFn_toLp.trans hf'.coeFn_toLp.symm)], fun h ↦ ⟨hf, h⟩⟩

/-- For `f ∈ L¹ ∩ L²`, `IsBandLimited σ f` equates to `bochnerFourier f` vanishing a.e. on
`{ξ : E | σ < ‖ξ‖}`. -/
theorem isBandLimited_iff_bochnerFourier {σ : ℝ} {f : E → H}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    IsBandLimited σ f ↔ ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → bochnerFourier f ξ = 0 := by
  rw [isBandLimited_iff_lp hf₂, Lp.isBandLimited_iff]
  have hcoe := hf.coeFn_bochnerPlancherelEquiv_toLp hf₂
  exact ⟨fun h ↦ by filter_upwards [h, hcoe] with ξ h1 h2 hlt; exact h2 ▸ h1 hlt,
    fun h ↦ by filter_upwards [h, hcoe] with ξ h1 h2 hlt; exact h2.symm ▸ h1 hlt⟩

theorem IsBandLimited.lp_isBandLimited {σ : ℝ} {f : E → H} (hf : IsBandLimited σ f) :
    Lp.IsBandLimited σ (hf.memLp_two.toLp f) := (isBandLimited_iff_lp hf.memLp_two).mp hf

theorem Lp.IsBandLimited.isBandLimited_coeFn {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : Lp.IsBandLimited σ f) : MeasureTheory.IsBandLimited σ (f : E → H) := by
  refine (isBandLimited_iff_lp (Lp.memLp f)).mpr ?_; rwa [Lp.toLp_coeFn f (Lp.memLp f)]

theorem IsBandLimited.of_ae_eq {σ : ℝ} {f g : E → H}
    (hf : IsBandLimited σ f) (hfg : f =ᵐ[volume] g) : IsBandLimited σ g :=
  ⟨hf.choose, hf.choose_spec.1, hf.choose_spec.2.trans hfg⟩

theorem IsBandLimited.mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {f : E → H}
    (hf : IsBandLimited σ₁ f) : IsBandLimited σ₂ f :=
  (isBandLimited_iff_lp hf.memLp_two).mpr (hf.lp_isBandLimited.mono hσ)

@[simp]
theorem isBandLimited_zero (σ : ℝ) : IsBandLimited σ (0 : E → H) := by
  rw [isBandLimited_iff_lp (MemLp.zero (p := 2) (μ := volume)), MemLp.toLp_zero]
  exact Lp.isBandLimited_zero σ

theorem IsBandLimited.add {σ : ℝ} {f g : E → H}
    (hf : IsBandLimited σ f) (hg : IsBandLimited σ g) : IsBandLimited σ (f + g) := by
  refine (isBandLimited_iff_lp (hf.memLp_two.add hg.memLp_two)).mpr ?_
  rw [MemLp.toLp_add hf.memLp_two hg.memLp_two]; exact hf.lp_isBandLimited.add hg.lp_isBandLimited

theorem IsBandLimited.neg {σ : ℝ} {f : E → H} (hf : IsBandLimited σ f) :
    IsBandLimited σ (-f) := by
  refine (isBandLimited_iff_lp hf.memLp_two.neg).mpr ?_
  rw [MemLp.toLp_neg]; exact hf.lp_isBandLimited.neg

theorem IsBandLimited.sub {σ : ℝ} {f g : E → H}
    (hf : IsBandLimited σ f) (hg : IsBandLimited σ g) : IsBandLimited σ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsBandLimited.smul {σ : ℝ} (c : ℂ) {f : E → H} (hf : IsBandLimited σ f) :
    IsBandLimited σ (c • f) := by
  refine (isBandLimited_iff_lp (hf.memLp_two.const_smul c)).mpr ?_
  rw [MemLp.toLp_const_smul]; exact hf.lp_isBandLimited.smul c

/-- Any `σ`-band-limited function with negative bandwidth `σ < 0` vanishes a.e. -/
theorem IsBandLimited.ae_eq_zero_of_lt_zero {σ : ℝ} (hσ : σ < 0) {f : E → H}
    (hf : IsBandLimited σ f) : f =ᵐ[volume] 0 := by
  have hlp : hf.memLp_two.toLp f = 0 := hf.lp_isBandLimited.eq_zero_of_lt_zero hσ
  filter_upwards [hf.memLp_two.coeFn_toLp, Lp.coeFn_zero H 2 (volume : Measure E)] with x hx1 hx0
  rw [← hx1, hlp, hx0]

section RealBandLimited

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- A real-valued function `f : E' → ℝ` is `σ`-band-limited if `x ↦ (f x : ℂ)` satisfies
`IsBandLimited σ`. -/
def IsRealBandLimited (σ : ℝ) (f : E' → ℝ) : Prop := IsBandLimited σ (fun x ↦ (f x : ℂ))

theorem isRealBandLimited_def (σ : ℝ) (f : E' → ℝ) :
    IsRealBandLimited σ f = IsBandLimited σ (fun x ↦ (f x : ℂ)) := by
  unfold IsRealBandLimited; rfl

theorem isRealBandLimited_iff {σ : ℝ} {f : E' → ℝ} :
    IsRealBandLimited σ f ↔ IsBandLimited σ (fun x ↦ (f x : ℂ)) := Iff.rfl

theorem IsRealBandLimited.toIsBandLimited {σ : ℝ} {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) : IsBandLimited σ (fun x ↦ (f x : ℂ)) := hf

theorem IsRealBandLimited.mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {f : E' → ℝ}
    (hf : IsRealBandLimited σ₁ f) : IsRealBandLimited σ₂ f := hf.toIsBandLimited.mono hσ

@[simp]
theorem isRealBandLimited_zero (σ : ℝ) : IsRealBandLimited σ (0 : E' → ℝ) := by
  rw [isRealBandLimited_iff]; exact isBandLimited_zero σ

theorem IsRealBandLimited.add {σ : ℝ} {f g : E' → ℝ}
    (hf : IsRealBandLimited σ f) (hg : IsRealBandLimited σ g) : IsRealBandLimited σ (f + g) := by
  simpa [isRealBandLimited_iff, Pi.add_def] using hf.toIsBandLimited.add hg.toIsBandLimited

theorem IsRealBandLimited.neg {σ : ℝ} {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) : IsRealBandLimited σ (-f) := by
  simpa [isRealBandLimited_iff, Pi.neg_def] using hf.toIsBandLimited.neg

theorem IsRealBandLimited.sub {σ : ℝ} {f g : E' → ℝ}
    (hf : IsRealBandLimited σ f) (hg : IsRealBandLimited σ g) : IsRealBandLimited σ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsRealBandLimited.smul {σ : ℝ} (c : ℝ) {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) : IsRealBandLimited σ (c • f) := by
  simpa [isRealBandLimited_iff, Pi.smul_def, smul_eq_mul] using hf.toIsBandLimited.smul (c : ℂ)

/-- Every real `σ`-band-limited function belongs to `L²(E'; ℝ)`. -/
theorem IsRealBandLimited.memLp_two {σ : ℝ} {f : E' → ℝ} (hf : IsRealBandLimited σ f) :
    MemLp f 2 volume := by
  simpa [Function.comp_def] using Complex.reCLM.comp_memLp' hf.toIsBandLimited.memLp_two

theorem IsRealBandLimited.of_ae_eq {σ : ℝ} {f g : E' → ℝ}
    (hf : IsRealBandLimited σ f) (hfg : f =ᵐ[volume] g) : IsRealBandLimited σ g :=
  hf.toIsBandLimited.of_ae_eq (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Any real `σ`-band-limited function with negative bandwidth `σ < 0` vanishes a.e. -/
theorem IsRealBandLimited.ae_eq_zero_of_lt_zero {σ : ℝ} (hσ : σ < 0) {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) : f =ᵐ[volume] 0 := by
  filter_upwards [hf.toIsBandLimited.ae_eq_zero_of_lt_zero hσ] with x hx
  have hx' : (f x : ℂ) = 0 := hx; exact_mod_cast hx'

end RealBandLimited

end FunctionBandLimited

section SpectralIntegrability

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H]

/-- An `L²` spectrum vanishing a.e. outside `{ξ | ‖ξ‖ ≤ σ}` belongs to `L¹(E; H)`. -/
theorem Lp.integrable_of_ae_eq_zero_of_lt_norm {σ : ℝ} (fHat : Lp (α := E) H 2 volume)
    (hfHat : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0) :
    Integrable (fHat : E → H) volume := by
  let s : Set E := Metric.closedBall (0 : E) (max σ 0)
  have hs_fin : Fact (volume s < ⊤) :=
    ⟨(isCompact_closedBall (0 : E) (max σ 0)).measure_lt_top⟩
  have hintOn : IntegrableOn (fHat : E → H) s volume :=
    ((Lp.memLp fHat).restrict s).integrable one_le_two
  refine (hintOn.integrable_indicator measurableSet_closedBall).congr ?_
  filter_upwards [hfHat] with ξ hξ
  by_cases hmem : ξ ∈ s
  · exact Set.indicator_of_mem hmem (fHat : E → H)
  · rw [Set.indicator_of_notMem hmem]
    have hnot : ¬ ‖ξ‖ ≤ max σ 0 := by
      simpa [s, Metric.mem_closedBall, dist_zero_right] using hmem
    exact (hξ (lt_of_le_of_lt (le_max_left σ 0) (lt_of_not_ge hnot))).symm

variable [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `fHat : Lp H 2 volume` vanishes a.e. on `{ξ | σ < ‖ξ‖}`, then its inverse
Bochner–Plancherel transform agrees a.e. with `bochnerFourierInv (fHat : E → H)`. -/
theorem Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv {σ : ℝ}
    (fHat : Lp (α := E) H 2 volume) (hfHat : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0) :
    (⇑((Lp.bochnerPlancherelEquiv E H).symm fHat) : E → H) =ᵐ[volume]
      bochnerFourierInv (fHat : E → H) := by
  have hint := Lp.integrable_of_ae_eq_zero_of_lt_norm fHat hfHat
  have hmem := Lp.memLp fHat
  simpa only [Lp.toLp_coeFn fHat hmem] using hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem

/-- A `σ`-band-limited `L²` function has an `L¹` Bochner–Plancherel spectrum. -/
theorem Lp.IsBandLimited.integrable_bochnerPlancherelEquiv {σ : ℝ}
    {f : Lp (α := E) H 2 volume} (hf : Lp.IsBandLimited σ f) :
    Integrable ((Lp.bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume) : E → H) volume :=
  Lp.integrable_of_ae_eq_zero_of_lt_norm (Lp.bochnerPlancherelEquiv E H f) hf

/-- Every `σ`-band-limited `L²` function agrees a.e. with `bochnerFourierInv` of its spectrum. -/
theorem Lp.IsBandLimited.coeFn_ae_eq_bochnerFourierInv {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : Lp.IsBandLimited σ f) :
    (f : E → H) =ᵐ[volume]
      bochnerFourierInv
        ((Lp.bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume) : E → H) := by
  have hsym := Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv _ hf
  rwa [(Lp.bochnerPlancherelEquiv E H).symm_apply_apply] at hsym

/-- Every `σ`-band-limited function `f : E → H` agrees a.e. with a continuous function. -/
theorem IsBandLimited.exists_continuous_ae_eq {σ : ℝ} {f : E → H} (hf : IsBandLimited σ f) :
    ∃ g : E → H, Continuous g ∧ f =ᵐ[volume] g := by
  obtain ⟨fHat, hvan, hae⟩ := hf
  have hint := Lp.integrable_of_ae_eq_zero_of_lt_norm fHat hvan
  have hcont : Continuous (bochnerFourierInv (fHat : E → H)) := by
    rw [funext (bochnerFourierInv_eq_smul_fourierInv (fHat : E → H))]
    exact (hint.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  exact ⟨bochnerFourierInv (fHat : E → H), hcont,
    hae.symm.trans (Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv fHat hvan)⟩

/-- Every real `σ`-band-limited function agrees a.e. with a continuous real function. -/
theorem IsRealBandLimited.exists_continuous_ae_eq {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {σ : ℝ} {f : E' → ℝ} (hf : IsRealBandLimited σ f) :
    ∃ g : E' → ℝ, Continuous g ∧ f =ᵐ[volume] g := by
  obtain ⟨g, hg, hae⟩ := hf.toIsBandLimited.exists_continuous_ae_eq
  exact ⟨fun x ↦ (g x).re, Complex.continuous_re.comp hg, hae.mono fun x hx ↦ by
    have hre : ((f x : ℂ)).re = (g x).re := congrArg Complex.re hx; simpa using hre⟩

end SpectralIntegrability

section SobolevRegularity

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem ae_eq_zero_fourier_of_isBandLimited {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : Lp.IsBandLimited σ f) :
    ∀ᵐ η ∂volume, σ / (2 * Real.pi) < ‖η‖ →
      ((𝓕 f : Lp (α := E) H 2 volume) : E → H) η = 0 := by
  have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_ne : (2 * Real.pi : ℝ) ≠ 0 := hc_pos.ne'
  have hinv_ne : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero hc_ne
  have hqmp := Measure.quasiMeasurePreserving_smul (E := E) volume hc_ne
  have h1 : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ →
      (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ((𝓕 f : Lp (α := E) H 2 volume) : E → H) ((2 * Real.pi)⁻¹ • ξ) = 0 := by
    filter_upwards [hf, Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hinv_ne
      (𝓕 f : Lp (α := E) H 2 volume)] with ξ hξ1 hξ2 hlt
    have hboch : (Lp.bochnerPlancherelEquiv E H f) ξ =
        (Lp.dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ hinv_ne
          (𝓕 f : Lp (α := E) H 2 volume)) ξ := by
      rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]; rfl
    rw [← hξ2, ← hboch]; exact hξ1 hlt
  filter_upwards [hqmp.tendsto_ae.eventually h1] with η hη hlt
  have hsmul0 := hη (by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; exact (div_lt_iff₀' hc_pos).mp hlt)
  rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul0
  exact (smul_eq_zero.mp hsmul0).resolve_left (Real.rpow_pos_of_pos (abs_pos.mpr hinv_ne) _).ne'

private theorem exists_memLp_bessel_weight_smul {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : Lp.IsBandLimited σ f) (s : ℝ) :
    ∃ g : Lp (α := E) H 2 volume,
      smulLeftCLM H (fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 (f : 𝓢'(E, H))) =
        (g : 𝓢'(E, H)) ∧
      ‖g‖ ≤ (1 + (max σ 0 / (2 * Real.pi)) ^ 2) ^ (max s 0 / 2) * ‖f‖ := by
  let w : E → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2)
  let Ff : Lp (α := E) H 2 volume := 𝓕 f
  let gFun : E → H := fun η ↦ w η • (Ff : E → H) η
  set R : ℝ := max σ 0 / (2 * Real.pi)
  set C : ℝ := (1 + R ^ 2) ^ (max s 0 / 2)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hC_nonneg : 0 ≤ C := by positivity
  have hw_cont : Continuous w :=
    (by fun_prop : Continuous fun η : E ↦ 1 + ‖η‖ ^ 2).rpow_const fun η ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2).ne'
  have hg_meas : AEStronglyMeasurable gFun volume :=
    hw_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Ff)
  have hbd_smul : ∀ᵐ η ∂volume, ‖gFun η‖ ≤ ‖(C • (Ff : E → H)) η‖ := by
    filter_upwards [ae_eq_zero_fourier_of_isBandLimited hf] with η hη
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hC_nonneg]
    by_cases hnorm : ‖η‖ ≤ R
    · have hpos : 0 < 1 + ‖η‖ ^ 2 := by positivity
      have hr1 : w η ≤ (1 + ‖η‖ ^ 2) ^ (max s 0 / 2) := Real.rpow_le_rpow_of_exponent_le
        (by linarith [sq_nonneg ‖η‖])
        (div_le_div_of_nonneg_right (le_max_left s 0) (by norm_num))
      have hr2 : (1 + ‖η‖ ^ 2) ^ (max s 0 / 2) ≤ C := Real.rpow_le_rpow hpos.le
        (by gcongr) (div_nonneg (le_max_right s 0) (by norm_num))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      exact mul_le_mul_of_nonneg_right (hr1.trans hr2) (norm_nonneg _)
    · have hlt : σ / (2 * Real.pi) < ‖η‖ := lt_of_le_of_lt
        (div_le_div_of_nonneg_right (le_max_left σ 0) hpi_pos.le) (lt_of_not_ge hnorm)
      simp [Ff, hη hlt]
  have hg_mem : MemLp gFun 2 volume := MemLp.mono ((Lp.memLp Ff).const_smul C) hg_meas hbd_smul
  refine ⟨hg_mem.toLp gFun, ?_, ?_⟩
  · ext φ
    have hwg : (fun η : E ↦ ((w η : ℝ) : ℂ)).HasTemperateGrowth := by dsimp [w]; fun_prop
    rw [Lp.fourier_toTemperedDistribution_eq f,
      Lp.smulLeftCLM_toTemperedDistribution_apply hwg Ff φ, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hg_mem.coeFn_toLp.mono fun _ hη ↦ by
      dsimp only [gFun, Ff]; rw [hη, Complex.coe_smul])
  · have hel_le : eLpNorm gFun 2 volume ≤ ENNReal.ofReal C * eLpNorm (Ff : E → H) 2 volume :=
      (eLpNorm_mono_ae hg_meas hbd_smul).trans_eq (by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC_nonneg])
    have hnorm_le : ‖hg_mem.toLp gFun‖ ≤ C * ‖Ff‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_mem.coeFn_toLp,
        ← ENNReal.toReal_ofReal hC_nonneg, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hel_le
    simpa [Ff, Lp.norm_fourier_eq] using hnorm_le

/-- **Sobolev regularity of band-limited `L²` functions**: every `σ`-band-limited function
`f : Lp H 2 volume` satisfies `TemperedDistribution.MemSobolev s 2 (f : 𝓢'(E, H))` for all
`s : ℝ`. -/
theorem Lp.IsBandLimited.memSobolev {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : Lp.IsBandLimited σ f) (s : ℝ) :
    TemperedDistribution.MemSobolev s 2 (f : 𝓢'(E, H)) :=
  memSobolev_iff_exists_smulLeftCLM_fourier.mpr (by
    obtain ⟨g, hg, -⟩ := exists_memLp_bessel_weight_smul hf s; exact ⟨g, hg⟩)

/-- Quantitative `H^s` Bessel-potential norm bound for all `s : ℝ`. -/
theorem Lp.IsBandLimited.norm_toBesselPotentialSpace_le_max {σ : ℝ}
    {f : Lp (α := E) H 2 volume} (hf : Lp.IsBandLimited σ f) (s : ℝ) :
    ‖(hf.memSobolev s).toBesselPotentialSpace‖ ≤
      (1 + (max σ 0 / (2 * Real.pi)) ^ 2) ^ (max s 0 / 2) * ‖f‖ := by
  obtain ⟨g, hg_eq, hg_norm⟩ := exists_memLp_bessel_weight_smul hf s
  let v : Lp (α := E) H 2 volume := (hf.memSobolev s).toBesselPotentialSpace.toLp
  have hv_bessel : besselPotential E H s (f : 𝓢'(E, H)) = (v : 𝓢'(E, H)) := by
    simpa using (hf.memSobolev s).toBesselPotentialSpace.bessel_toDistr_eq_toLp
  have hfour : ((𝓕 v : Lp (α := E) H 2 volume) : 𝓢'(E, H)) = (g : 𝓢'(E, H)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq v, ← hv_bessel,
      fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hg_eq]
  have hv_eq : 𝓕 v = g := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot hfour
  calc ‖(hf.memSobolev s).toBesselPotentialSpace‖
      = ‖v‖ := (BesselPotentialSpace.norm_toLp_eq _).symm
    _ = ‖𝓕 v‖ := (Lp.norm_fourier_eq v).symm
    _ = ‖g‖ := by rw [hv_eq]
    _ ≤ (1 + (max σ 0 / (2 * Real.pi)) ^ 2) ^ (max s 0 / 2) * ‖f‖ := hg_norm

/-- Quantitative `H^s` norm bound for `0 ≤ s` in terms of `‖f‖` and `max σ 0 / (2 * π)`. -/
theorem Lp.IsBandLimited.norm_toBesselPotentialSpace_le {σ : ℝ}
    {f : Lp (α := E) H 2 volume} (hf : Lp.IsBandLimited σ f) {s : ℝ} (hs : 0 ≤ s) :
    ‖(hf.memSobolev s).toBesselPotentialSpace‖ ≤
      (1 + (max σ 0 / (2 * Real.pi)) ^ 2) ^ (s / 2) * ‖f‖ := by
  simpa only [max_eq_left hs] using hf.norm_toBesselPotentialSpace_le_max s

/-- Every `σ`-band-limited function `f : E → H` lies in `MemSobolev s 2` for all `s : ℝ`. -/
theorem IsBandLimited.memSobolev {σ : ℝ} {f : E → H} (hf : IsBandLimited σ f) (s : ℝ) :
    TemperedDistribution.MemSobolev s 2
      ((hf.memLp_two.toLp f : Lp (α := E) H 2 volume) : 𝓢'(E, H)) :=
  hf.lp_isBandLimited.memSobolev s

/-- Quantitative `H^s` norm bound for a function-level `σ`-band-limited `f` and `0 ≤ s`. -/
theorem IsBandLimited.norm_toBesselPotentialSpace_le {σ : ℝ} {f : E → H}
    (hf : IsBandLimited σ f) {s : ℝ} (hs : 0 ≤ s) :
    ‖(hf.memSobolev s).toBesselPotentialSpace‖ ≤
      (1 + (max σ 0 / (2 * Real.pi)) ^ 2) ^ (s / 2) * ‖hf.memLp_two.toLp f‖ :=
  hf.lp_isBandLimited.norm_toBesselPotentialSpace_le hs

/-- Every `σ`-band-limited `L²` function agrees a.e. with a `C^k` function for every `k : ℕ`. -/
theorem Lp.IsBandLimited.exists_contDiff_ae_eq {σ : ℝ} {f : Lp (α := E) H 2 volume}
    (hf : Lp.IsBandLimited σ f) (k : ℕ) :
    ∃ g : E → H, ContDiff ℝ k g ∧ (f : E → H) =ᵐ[volume] g :=
  (hf.memSobolev _).exists_contDiff_ae_eq (finrank_add_two_mul_lt E k)

/-- Every `σ`-band-limited function `f : E → H` agrees a.e. with a `C^k` function. -/
theorem IsBandLimited.exists_contDiff_ae_eq {σ : ℝ} {f : E → H}
    (hf : IsBandLimited σ f) (k : ℕ) :
    ∃ g : E → H, ContDiff ℝ k g ∧ f =ᵐ[volume] g := by
  obtain ⟨g, hg, hfg⟩ := hf.lp_isBandLimited.exists_contDiff_ae_eq k
  exact ⟨g, hg, hf.memLp_two.coeFn_toLp.symm.trans hfg⟩

end SobolevRegularity

section RealSobolevRegularity

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- Every real `σ`-band-limited function belongs to `TemperedDistribution.realSobolevFunctions`
for every regularity order `s : ℝ`. -/
theorem IsRealBandLimited.mem_realSobolevFunctions {σ : ℝ} {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) (s : ℝ) :
    f ∈ TemperedDistribution.realSobolevFunctions E' s 2 :=
  TemperedDistribution.mem_realSobolevFunctions_of_ae_eq_ofReal
    (hf.toIsBandLimited.memSobolev s) hf.toIsBandLimited.memLp_two.coeFn_toLp

/-- Every continuous real `σ`-band-limited function is `C^k` everywhere for every `k : ℕ`. -/
theorem IsRealBandLimited.contDiff_of_continuous {σ : ℝ} {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) (hcont : Continuous f) (k : ℕ) : ContDiff ℝ k f :=
  TemperedDistribution.contDiff_of_mem_realSobolevFunctions (finrank_add_two_mul_lt E' k)
    (hf.mem_realSobolevFunctions _) hcont

/-- Every continuous real `σ`-band-limited function vanishes at infinity. -/
theorem IsRealBandLimited.tendsto_cocompact_of_continuous {σ : ℝ} {f : E' → ℝ}
    (hf : IsRealBandLimited σ f) (hcont : Continuous f) : Tendsto f (cocompact E') (nhds 0) :=
  TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions
    (by simpa using finrank_add_two_mul_lt E' 0) (hf.mem_realSobolevFunctions _) hcont

end RealSobolevRegularity

section SincPlancherel

private theorem sqrt_pi_div_two_mul_sqrt_two_div_pi :
    Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
  rw [← Real.sqrt_mul (by positivity),
    show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

/-- Exact Bochner inverse Fourier integral of `1_{[-σ, σ]}` for `0 ≤ σ`:
`bochnerFourierInv (1_{[-σ, σ]}) x = √(2 / π) * σ * Real.sinc (σ * x)`. -/
theorem bochnerFourierInv_indicator_Icc {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    bochnerFourierInv (Set.indicator (Set.Icc (-σ) σ) (fun _ ↦ (1 : ℂ))) x =
      ((Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * x) : ℝ) : ℂ) := by
  rw [bochnerFourierInv_def, Module.finrank_self ℝ]
  have hintegrand : (fun ξ : ℝ ↦ Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
        (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) ξ) =
      (Set.Icc (-σ) σ).indicator (fun ξ : ℝ ↦ Complex.exp ((ξ * x : ℂ) * Complex.I)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Icc (-σ) σ <;> simp [hξ, RCLike.inner_apply, mul_comm]
  rw [hintegrand, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hint_eval : (∫ ξ in (-σ)..σ, Complex.exp ((ξ * x : ℂ) * Complex.I)) =
      ((2 * σ * Real.sinc (σ * x) : ℝ) : ℂ) := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simp
    · by_cases hx : x = 0
      · subst hx; simp [Real.sinc_zero]; ring
      · have hxC : (x : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
        let F : ℝ → ℂ :=
          fun ξ ↦ Complex.exp ((ξ * x : ℂ) * Complex.I) / ((x : ℂ) * Complex.I)
        have hderiv : ∀ ξ ∈ Set.uIcc (-σ) σ,
            HasDerivAt F (Complex.exp ((ξ * x : ℂ) * Complex.I)) ξ := fun ξ _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * (x : ℂ)) * Complex.I)
              ((x : ℂ) * Complex.I) ξ := by
            simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (x : ℂ)).mul_const Complex.I
          simpa [F, mul_div_cancel_right₀ _ hxC] using
            ((Complex.hasDerivAt_exp _).comp ξ hlin).div_const ((x : ℂ) * Complex.I)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (-σ) σ)]
        have harg₁ : (σ : ℂ) * x * Complex.I = ((σ * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have harg₂ :
            ((-σ : ℝ) : ℂ) * x * Complex.I = ((-(σ * x) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        dsimp [F]; rw [← sub_div, harg₁, harg₂, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        set z : ℂ := ((σ * x : ℝ) : ℂ)
        rw [show (Complex.cos z + Complex.sin z * Complex.I) -
            (Complex.cos z + -Complex.sin z * Complex.I) =
            (2 : ℂ) * Complex.I * Complex.sin z by ring,
          Real.sinc_of_ne_zero (mul_ne_zero hσ_pos.ne' hx)]
        dsimp [z]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hσ_pos.ne', Complex.ofReal_ne_zero.mpr hx,
          Complex.I_ne_zero]
  have hcoeff : (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) * 2 = Real.sqrt (2 / Real.pi) := by
    rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, inv_mul_eq_div, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith
  rw [hint_eval, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1; rw [show (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) * (2 * σ * Real.sinc (σ * x)) =
    ((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) * 2) * σ * Real.sinc (σ * x) by ring, hcoeff]

private theorem bochnerFourierInv_indicator_const (σ : ℝ) (c : ℂ) (x : ℝ) :
    bochnerFourierInv (Set.indicator (Set.Icc (-σ) σ) (fun _ ↦ c)) x =
      c * bochnerFourierInv (Set.indicator (Set.Icc (-σ) σ) (fun _ ↦ (1 : ℂ))) x := by
  rw [bochnerFourierInv_def, bochnerFourierInv_def, ← smul_eq_mul c,
    smul_comm c ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ), ← integral_smul c]
  refine congrArg _ (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  simp only [Set.indicator_apply, smul_eq_mul]; split_ifs <;> ring

/-- Exact Bochner–Fourier inversion for `Real.sinc` from `√(π / 2) · 1_{[-1, 1]}`. -/
theorem bochnerFourierInv_sincSpectrum (x : ℝ) :
    bochnerFourierInv
      (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (Real.sqrt (Real.pi / 2) : ℂ))) x =
      (Real.sinc x : ℂ) := by
  rw [bochnerFourierInv_indicator_const, bochnerFourierInv_indicator_Icc zero_le_one x,
    ← Complex.ofReal_mul]
  congr 1; rw [mul_one, one_mul, ← mul_assoc, sqrt_pi_div_two_mul_sqrt_two_div_pi, one_mul]

private theorem indicator_Icc_bandLimited_energy {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) :
    IsRealBandLimited σ (fun x ↦ c * (Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * x))) ∧
      ∫ x, (c * (Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * x))) ^ 2 = 2 * σ * c ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ c * (Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * x))
  have hs : volume (Set.Icc (-σ) σ) < ⊤ := (isCompact_Icc (a := -σ) (b := σ)).measure_lt_top
  obtain ⟨hint, hmem⟩ := indicator_const_integrable_and_memLp measurableSet_Icc hs (c : ℂ)
  let fHat : Lp (α := ℝ) ℂ 2 volume := hmem.toLp _
  have hsymm : (⇑((Lp.bochnerPlancherelEquiv ℝ ℂ).symm fHat) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (f x : ℂ) := by
    filter_upwards [hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem] with x hx
    rw [hx, bochnerFourierInv_indicator_const, bochnerFourierInv_indicator_Icc hσ x]
    dsimp [f]; push_cast; rfl
  refine ⟨⟨fHat, hmem.coeFn_toLp.mono fun ξ hξ hlt ↦ by
    rw [hξ]; exact Set.indicator_of_notMem (fun hm ↦ by
      have habs : ‖ξ‖ ≤ σ := by rw [Real.norm_eq_abs, abs_le]; exact hm
      linarith) _, hsymm⟩, ?_⟩
  have hL : ‖(Lp.bochnerPlancherelEquiv ℝ ℂ).symm fHat‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (hsymm.mono fun x hx ↦ by
      dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have hR : ‖fHat‖ ^ 2 = 2 * σ * c ^ 2 := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    have hsq : ∫ ξ : ℝ, ‖fHat ξ‖ ^ 2 =
        ∫ ξ : ℝ, (Set.Icc (-σ) σ).indicator (fun _ ↦ c ^ 2) ξ :=
      integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ]; by_cases hm : ξ ∈ Set.Icc (-σ) σ <;> simp [hm, sq_abs])
    rw [hsq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]; ring
  rw [← hL, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.norm_map fHat, hR]

private theorem sinc_eq_scaled :
    Real.sinc = fun x : ℝ ↦
      Real.sqrt (Real.pi / 2) * (Real.sqrt (2 / Real.pi) * 1 * Real.sinc (1 * x)) :=
  funext fun x ↦ by rw [← mul_assoc, ← mul_assoc, sqrt_pi_div_two_mul_sqrt_two_div_pi]; simp

/-- The real sinc function `Real.sinc` belongs to `B_1(ℝ)` (`IsRealBandLimited 1 Real.sinc`). -/
theorem isRealBandLimited_sinc : IsRealBandLimited 1 Real.sinc := by
  rw [sinc_eq_scaled]
  exact (indicator_Icc_bandLimited_energy zero_le_one (Real.sqrt (Real.pi / 2))).1

/-- The complexified sinc function `x ↦ (Real.sinc x : ℂ)` is `1`-band-limited on `ℝ`. -/
theorem isBandLimited_sinc : IsBandLimited 1 (fun x : ℝ ↦ (Real.sinc x : ℂ)) :=
  isRealBandLimited_sinc.toIsBandLimited

/-- `Real.sinc` is square-integrable on `ℝ` (`MemLp Real.sinc 2 volume`). -/
theorem memLp_two_sinc : MemLp Real.sinc 2 volume := isRealBandLimited_sinc.memLp_two

/-- **Plancherel energy of `Real.sinc`**: `∫ x : ℝ, (Real.sinc x) ^ 2 = Real.pi`. -/
theorem integral_sinc_sq : ∫ x : ℝ, (Real.sinc x) ^ 2 = Real.pi := by
  rw [sinc_eq_scaled,
    (indicator_Icc_bandLimited_energy zero_le_one (Real.sqrt (Real.pi / 2))).2,
    Real.sq_sqrt (by positivity)]; ring

end SincPlancherel

section WeightedSpectralBound

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]

private theorem ae_norm_sq_div_le {σ M : ℝ}
    {fHat : Lp (α := E) H 2 volume} (hfHat : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0)
    {w : E → ℝ} (hw : ∀ ξ, ‖ξ‖ ≤ σ → 0 ≤ (w ξ)⁻¹ ∧ (w ξ)⁻¹ ≤ M ^ 2) :
    ∀ᵐ ξ ∂volume, 0 ≤ ‖fHat ξ‖ ^ 2 / w ξ ∧
      ‖fHat ξ‖ ^ 2 / w ξ ≤ M ^ 2 * ‖fHat ξ‖ ^ 2 := by
  filter_upwards [hfHat] with ξ hξ
  by_cases hnorm : ‖ξ‖ ≤ σ
  · refine ⟨by rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg _) (hw ξ hnorm).1, ?_⟩
    rw [div_eq_mul_inv, mul_comm (M ^ 2)]
    exact mul_le_mul_of_nonneg_left (hw ξ hnorm).2 (sq_nonneg _)
  · simp [hξ (lt_of_not_ge hnorm)]

/-- Integrability of `‖fHat ξ‖ ^ 2 / w ξ` for a compactly supported `L²` spectrum and a
measurable weight `w` satisfying `0 ≤ (w ξ)⁻¹ ≤ M ^ 2` on `{ξ | ‖ξ‖ ≤ σ}`. -/
theorem Lp.integrable_norm_sq_div_of_ae_eq_zero {σ M : ℝ}
    {fHat : Lp (α := E) H 2 volume} (hfHat : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0)
    {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → 0 ≤ (w ξ)⁻¹ ∧ (w ξ)⁻¹ ≤ M ^ 2) :
    Integrable (fun ξ : E ↦ ‖fHat ξ‖ ^ 2 / w ξ) volume := by
  have hsq_int : Integrable (fun ξ : E ↦ ‖fHat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable fHat)).mp (Lp.memLp fHat)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖fHat ξ‖ ^ 2 / w ξ) volume := by
    rw [funext fun ξ ↦ div_eq_mul_inv (‖fHat ξ‖ ^ 2) (w ξ)]
    exact ((Lp.aestronglyMeasurable fHat).norm.pow 2).mul
      (measurable_inv.comp hw_meas).aestronglyMeasurable
  exact (hsq_int.const_mul (M ^ 2)).mono' hmeas
    ((ae_norm_sq_div_le hfHat hw).mono fun _ ⟨hnn, hle⟩ ↦ by rwa [Real.norm_of_nonneg hnn])

/-- Weighted `L²` spectral bound for an `L²` function supported a.e. in `{ξ | ‖ξ‖ ≤ σ}`:
`∫ ξ, ‖fHat ξ‖ ^ 2 / w ξ ≤ M ^ 2 * ∫ ξ, ‖fHat ξ‖ ^ 2`. -/
theorem Lp.integral_norm_sq_div_le_of_ae_eq_zero {σ M : ℝ}
    {fHat : Lp (α := E) H 2 volume} (hfHat : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0)
    {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → 0 ≤ (w ξ)⁻¹ ∧ (w ξ)⁻¹ ≤ M ^ 2) :
    ∫ ξ : E, ‖fHat ξ‖ ^ 2 / w ξ ≤ M ^ 2 * ∫ ξ : E, ‖fHat ξ‖ ^ 2 := by
  have hsq_int : Integrable (fun ξ : E ↦ ‖fHat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable fHat)).mp (Lp.memLp fHat)
  exact (integral_mono_ae (Lp.integrable_norm_sq_div_of_ae_eq_zero hfHat hw_meas hw)
    (hsq_int.const_mul (M ^ 2)) ((ae_norm_sq_div_le hfHat hw).mono fun _ h ↦ h.2)).trans_eq
    (integral_const_mul (M ^ 2) _)

variable [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Lp.IsBandLimited.integrable_norm_sq_div_bochnerPlancherelEquiv {σ M : ℝ}
    {f : Lp (α := E) H 2 volume} (hf : Lp.IsBandLimited σ f)
    {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → 0 ≤ (w ξ)⁻¹ ∧ (w ξ)⁻¹ ≤ M ^ 2) :
    Integrable (fun ξ : E ↦ ‖(Lp.bochnerPlancherelEquiv E H f) ξ‖ ^ 2 / w ξ) volume :=
  Lp.integrable_norm_sq_div_of_ae_eq_zero hf hw_meas hw

/-- Plancherel-form weighted `L²` spectral bound for a `σ`-band-limited `L²` function:
`∫ ξ, ‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2 / w ξ ≤ M ^ 2 * ∫ x, ‖f x‖ ^ 2`. -/
theorem Lp.IsBandLimited.integral_norm_sq_div_bochnerPlancherelEquiv_le {σ M : ℝ}
    {f : Lp (α := E) H 2 volume} (hf : Lp.IsBandLimited σ f)
    {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → 0 ≤ (w ξ)⁻¹ ∧ (w ξ)⁻¹ ≤ M ^ 2) :
    ∫ ξ : E, ‖(Lp.bochnerPlancherelEquiv E H f) ξ‖ ^ 2 / w ξ ≤
      M ^ 2 * ∫ x : E, ‖f x‖ ^ 2 := by
  have hbd := Lp.integral_norm_sq_div_le_of_ae_eq_zero hf hw_meas hw
  rwa [← lp_norm_sq_eq_integral_norm_sq (Lp.bochnerPlancherelEquiv E H f),
    Lp.norm_bochnerPlancherelEquiv, lp_norm_sq_eq_integral_norm_sq f] at hbd

/-- Weighted `L²` spectral bound for an `L¹ ∩ L²` `σ`-band-limited function `f : E → H`,
expressed directly in terms of `bochnerFourier f`. -/
theorem IsBandLimited.integral_norm_sq_div_bochnerFourier_le {σ M : ℝ} {f : E → H}
    (hf : IsBandLimited σ f) (hf_int : Integrable f volume)
    {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → 0 ≤ (w ξ)⁻¹ ∧ (w ξ)⁻¹ ≤ M ^ 2) :
    ∫ ξ : E, ‖bochnerFourier f ξ‖ ^ 2 / w ξ ≤ M ^ 2 * ∫ x : E, ‖f x‖ ^ 2 := by
  have hf₂ := hf.memLp_two
  have hbd := hf.lp_isBandLimited.integral_norm_sq_div_bochnerPlancherelEquiv_le hw_meas hw
  have hL : ∫ ξ : E, ‖bochnerFourier f ξ‖ ^ 2 / w ξ =
      ∫ ξ : E, ‖(Lp.bochnerPlancherelEquiv E H (hf₂.toLp f)) ξ‖ ^ 2 / w ξ :=
    integral_congr_ae ((hf_int.coeFn_bochnerPlancherelEquiv_toLp hf₂).mono fun _ hx ↦ by
      dsimp only; rw [hx])
  have hR : ∫ x : E, ‖(hf₂.toLp f) x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  rwa [hL, ← hR]

end WeightedSpectralBound

section Witnesses

private theorem gaussian_integrable_and_memLp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (v : H) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) volume ∧
      MemLp (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) 2 volume := by
  have hg_int : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).smul_const v).congr
      (.of_forall fun x ↦ by dsimp only; rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 by ring])
  have hsq : Integrable (fun x : ℝ ↦ ‖Real.exp (-(x ^ 2) / 2) • v‖ ^ 2) volume :=
    ((integrable_exp_neg_mul_sq zero_lt_one).mul_const (‖v‖ ^ 2)).congr (.of_forall fun x ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← exp_natCast_mul,
        show (2 : ℕ) * (-(x ^ 2) / 2) = -(1 : ℝ) * x ^ 2 by push_cast; ring])
  exact ⟨hg_int, (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr hsq⟩

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive real band-limited witness on `ℝ` for every `0 < σ`. -/
theorem exists_isRealBandLimited_integral_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    ∃ f : ℝ → ℝ, IsRealBandLimited σ f ∧ (∫ x : ℝ, f x ^ 2) ≠ 0 := by
  obtain ⟨hbl, hint⟩ := indicator_Icc_bandLimited_energy hσ.le 1
  exact ⟨_, hbl, by rw [hint]; linarith⟩

/-- Positive `L²` band-limited witness on any `E` and nontrivial `H` whenever `0 < σ`. -/
theorem exists_nonzero_lp_isBandLimited [Nontrivial H] {σ : ℝ} (hσ : 0 < σ) :
    ∃ f : Lp (α := E) H 2 volume, f ≠ 0 ∧ Lp.IsBandLimited σ f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let s : Set E := Metric.closedBall (0 : E) σ
  obtain ⟨-, hmem⟩ := indicator_const_integrable_and_memLp measurableSet_closedBall
    ((isCompact_closedBall (0 : E) σ).measure_lt_top (μ := volume)) v
  let fHat : Lp (α := E) H 2 volume := hmem.toLp _
  refine ⟨(Lp.bochnerPlancherelEquiv E H).symm fHat, fun hzero ↦ ?_, ?_⟩
  · have hfHat0 : fHat = 0 := by simpa using congrArg (Lp.bochnerPlancherelEquiv E H) hzero
    have h0 : (fHat : E → H) =ᵐ[volume] 0 := hfHat0 ▸ Lp.coeFn_zero H 2 (volume : Measure E)
    have hnull : volume (Metric.ball (0 : E) σ) = 0 := by
      refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp (hmem.coeFn_toLp.symm.trans h0))
      change s.indicator (fun _ : E ↦ v) ξ ≠ 0
      rwa [Set.indicator_of_mem (Metric.ball_subset_closedBall hξ)]
    exact (Metric.isOpen_ball.measure_pos (volume : Measure E)
      ⟨0, Metric.mem_ball_self hσ⟩).ne' hnull
  · rw [Lp.isBandLimited_iff, (Lp.bochnerPlancherelEquiv E H).apply_symm_apply]
    filter_upwards [hmem.coeFn_toLp] with ξ hξ hlt
    exact hξ ▸ Set.indicator_of_notMem (by
      simpa [s, Metric.mem_closedBall, dist_zero_right] using not_le_of_gt hlt) _

private theorem not_isBandLimited_gaussian_vec {v : H} (hv : v ≠ 0) (σ : ℝ) :
    ¬ IsBandLimited σ (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) := by
  obtain ⟨hg_int, hg₂⟩ := gaussian_integrable_and_memLp v
  intro hbl
  have hle : ∀ᵐ ξ : ℝ ∂volume, ‖ξ‖ ≤ σ := by
    filter_upwards [(isBandLimited_iff_bochnerFourier hg_int hg₂).mp hbl] with ξ hξ
    by_contra hnot
    exact (smul_ne_zero (Real.exp_pos _).ne' hv) (by
      have h0 := hξ (lt_of_not_ge hnot); rwa [bochnerFourier_gaussian_real v ξ] at h0)
  let R : ℝ := max σ 0 + 1
  have hnull : volume (Set.Ioi R) = 0 := by
    refine measure_mono_null (fun ξ (hξ : R < ξ) ↦ ?_) (ae_iff.mp hle)
    change ¬ ‖ξ‖ ≤ σ
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity : (0 : ℝ) ≤ R) hξ.le)]
    exact not_le_of_gt (lt_of_le_of_lt (by linarith [le_max_left σ 0]) hξ)
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) ⟨R + 1, by simp⟩).ne' hnull

/-- Negative witness: `x ↦ exp (-x ^ 2 / 2)` is NOT band-limited at any bandwidth `σ : ℝ`. -/
theorem not_isBandLimited_gaussian_real (σ : ℝ) :
    ¬ IsBandLimited σ (fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) := by
  simpa [Complex.real_smul] using not_isBandLimited_gaussian_vec (one_ne_zero : (1 : ℂ) ≠ 0) σ

/-- Negative witness: `x ↦ exp (-x ^ 2 / 2)` does not satisfy `IsRealBandLimited σ`. -/
theorem not_isRealBandLimited_gaussian_real (σ : ℝ) :
    ¬ IsRealBandLimited σ (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) :=
  not_isBandLimited_gaussian_real σ

/-- Negative `L²` witness: on `ℝ`, for any nontrivial `H` and `σ : ℝ`, there exists an `L²`
function that is not `σ`-band-limited. -/
theorem exists_not_lp_isBandLimited [Nontrivial H] (σ : ℝ) :
    ∃ f : Lp (α := ℝ) H 2 volume, ¬ Lp.IsBandLimited σ f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨-, hg₂⟩ := gaussian_integrable_and_memLp v
  exact ⟨hg₂.toLp _, fun hbl ↦
    not_isBandLimited_gaussian_vec hv σ ((isBandLimited_iff_lp hg₂).mpr hbl)⟩

end Witnesses

end MeasureTheory
