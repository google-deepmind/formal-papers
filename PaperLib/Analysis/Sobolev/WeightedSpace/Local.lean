module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local First-Order Sobolev Spaces and Removable Finite Poles

Local $L^p_{\mathrm{loc}}(\Omega; F)$ and Sobolev classes $W^{1,p}_{\mathrm{loc}}(\Omega)$ with
canonical weak gradients on open sets of a finite-dimensional real inner product space $E$, smooth
cutoff localization into $W^{1,p}(E)$, and weak differentiability across finite pole sets

## References

* A. Canale, *Multipolar potentials and weighted Hardy inequalities*, arXiv:2212.00835 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

section LocallyMemLp

/-- Local `Lᵖ` membership on an open set `Ω ⊆ E`. -/
def IsLocallyMemLpOn (p : ℝ≥0∞) (Ω : Opens E) {F : Type*} [NormedAddCommGroup F]
    (u : E → F) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp u p (volume.restrict K)

/-- Unfolding characterization of `WeightedSobolev.IsLocallyMemLpOn`. -/
theorem isLocallyMemLpOn_def (p : ℝ≥0∞) (Ω : Opens E) {F : Type*} [NormedAddCommGroup F]
    (u : E → F) : IsLocallyMemLpOn p Ω u ↔
      ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp u p (volume.restrict K) := Iff.rfl

/-- Zero belongs to `Lᵖ_loc(Ω; F)`. -/
@[simp] theorem isLocallyMemLpOn_zero (p : ℝ≥0∞) (Ω : Opens E) {F : Type*}
    [NormedAddCommGroup F] : IsLocallyMemLpOn p Ω (0 : E → F) := fun _ _ _ ↦ MemLp.zero

/-- Every constant function belongs to `Lᵖ_loc(Ω; F)`. -/
theorem isLocallyMemLpOn_const (p : ℝ≥0∞) (Ω : Opens E) {F : Type*} [NormedAddCommGroup F]
    (c : F) : IsLocallyMemLpOn p Ω (fun _ ↦ c) := fun _ hK _ ↦
  let _ : IsFiniteMeasure (volume.restrict _) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  memLp_const c

/-- Pointwise sum preserves `Lᵖ_loc(Ω; F)`. -/
theorem IsLocallyMemLpOn.add {p : ℝ≥0∞} {Ω : Opens E} {F : Type*} [NormedAddCommGroup F]
    {u v : E → F} (hu : IsLocallyMemLpOn p Ω u) (hv : IsLocallyMemLpOn p Ω v) :
    IsLocallyMemLpOn p Ω (u + v) := fun K hK hKΩ ↦ (hu K hK hKΩ).add (hv K hK hKΩ)

/-- Pointwise negation preserves `Lᵖ_loc(Ω; F)`. -/
theorem IsLocallyMemLpOn.neg {p : ℝ≥0∞} {Ω : Opens E} {F : Type*} [NormedAddCommGroup F]
    {u : E → F} (hu : IsLocallyMemLpOn p Ω u) : IsLocallyMemLpOn p Ω (-u) :=
  fun K hK hKΩ ↦ (hu K hK hKΩ).neg

/-- Pointwise difference preserves `Lᵖ_loc(Ω; F)`. -/
theorem IsLocallyMemLpOn.sub {p : ℝ≥0∞} {Ω : Opens E} {F : Type*} [NormedAddCommGroup F]
    {u v : E → F} (hu : IsLocallyMemLpOn p Ω u) (hv : IsLocallyMemLpOn p Ω v) :
    IsLocallyMemLpOn p Ω (u - v) := fun K hK hKΩ ↦ (hu K hK hKΩ).sub (hv K hK hKΩ)

/-- Bounded scalar multiplication preserves `Lᵖ_loc(Ω; F)`. -/
theorem IsLocallyMemLpOn.const_smul {p : ℝ≥0∞} {Ω : Opens E} {F : Type*} [NormedAddCommGroup F]
    {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {u : E → F}
    (hu : IsLocallyMemLpOn p Ω u) (c : 𝕜) : IsLocallyMemLpOn p Ω (c • u) :=
  fun K hK hKΩ ↦ (hu K hK hKΩ).const_smul c

/-- `IsLocallyMemLpOn` is invariant under a.e. equality on `Ω`. -/
theorem IsLocallyMemLpOn.congr_ae {p : ℝ≥0∞} {Ω : Opens E} {F : Type*} [NormedAddCommGroup F]
    {u v : E → F} (hu : IsLocallyMemLpOn p Ω u) (huv : u =ᵐ[volume.restrict Ω] v) :
    IsLocallyMemLpOn p Ω v :=
  fun K hK hKΩ ↦ (hu K hK hKΩ).ae_eq (ae_restrict_of_ae_restrict_of_subset hKΩ huv)

/-- Restriction of `IsLocallyMemLpOn` to `Ω' ≤ Ω`. -/
theorem IsLocallyMemLpOn.mono {p : ℝ≥0∞} {Ω Ω' : Opens E} {F : Type*} [NormedAddCommGroup F]
    {u : E → F} (hu : IsLocallyMemLpOn p Ω u) (hΩ : Ω' ≤ Ω) : IsLocallyMemLpOn p Ω' u :=
  fun K hK hKΩ' ↦ hu K hK (hKΩ'.trans hΩ)

/-- Monotonicity of `IsLocallyMemLpOn` in the exponent `p ≤ q`. -/
theorem IsLocallyMemLpOn.mono_exponent {p q : ℝ≥0∞} {Ω : Opens E} {F : Type*}
    [NormedAddCommGroup F] {u : E → F} (hu : IsLocallyMemLpOn q Ω u) (hpq : p ≤ q) :
    IsLocallyMemLpOn p Ω u := fun K hK hKΩ ↦
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  (hu K hK hKΩ).mono_exponent hpq

/-- For `1 ≤ p`, every `Lᵖ_loc(Ω; F)` map is locally integrable on `Ω`. -/
theorem IsLocallyMemLpOn.locallyIntegrableOn {p : ℝ≥0∞} {Ω : Opens E} {F : Type*}
    [NormedAddCommGroup F] {u : E → F} (hu : IsLocallyMemLpOn p Ω u) (hp : 1 ≤ p) :
    LocallyIntegrableOn u Ω volume :=
  (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun _ hKΩ hK ↦
    let _ : IsFiniteMeasure (volume.restrict _) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    (hu _ hK hKΩ).integrable hp

/-- Every map continuous on `Ω` belongs to `Lᵖ_loc(Ω; F)` for every `p`. -/
theorem isLocallyMemLpOn_of_continuousOn {p : ℝ≥0∞} {Ω : Opens E} {F : Type*}
    [NormedAddCommGroup F] {u : E → F} (hu : ContinuousOn u Ω) : IsLocallyMemLpOn p Ω u :=
  fun _ hK hKΩ ↦ (hu.mono hKΩ).memLp_restrict_of_subset_isCompact hK hK.isClosed.measurableSet
    Subset.rfl p

/-- Whole-space characterization of `IsLocallyMemLpOn`. -/
theorem isLocallyMemLpOn_top_iff {p : ℝ≥0∞} {F : Type*} [NormedAddCommGroup F] {u : E → F} :
    IsLocallyMemLpOn p (⊤ : Opens E) u ↔
      ∀ K : Set E, IsCompact K → MemLp u p (volume.restrict K) := by simp [IsLocallyMemLpOn]

/-- Equivalence between `IsLocallyMemLpOn 1 Ω u` and `LocallyIntegrableOn u Ω volume`. -/
theorem isLocallyMemLpOn_one_iff {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] {u : E → F} :
    IsLocallyMemLpOn 1 Ω u ↔ LocallyIntegrableOn u Ω volume :=
  ⟨fun h ↦ h.locallyIntegrableOn le_rfl,
    fun h _ hK hKΩ ↦ memLp_one_iff_integrable.2 (h.integrableOn_compact_subset hKΩ hK)⟩

/-- Equivalence between `IsLocallyMemLpOn 1 ⊤ u` and `LocallyIntegrable u volume`. -/
theorem isLocallyMemLpOn_one_top_iff {F : Type*} [NormedAddCommGroup F] {u : E → F} :
    IsLocallyMemLpOn 1 (⊤ : Opens E) u ↔ LocallyIntegrable u volume := by
  rw [isLocallyMemLpOn_one_iff, Opens.coe_top, locallyIntegrableOn_univ]

end LocallyMemLp

section LocalSobolev

/-- Membership in `W^{1,p}_loc(Ω)`: `u ∈ Lᵖ_loc(Ω)` with weak gradient `g ∈ Lᵖ_loc(Ω; E)`. -/
def MemW1pLoc (p : ℝ≥0∞) (Ω : Opens E) (u : E → ℝ) : Prop :=
  IsLocallyMemLpOn p Ω u ∧
    ∃ g : E → E, IsLocallyMemLpOn p Ω g ∧ HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))

/-- Characterization equivalence for `WeightedSobolev.MemW1pLoc`. -/
theorem memW1pLoc_iff {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ} :
    MemW1pLoc p Ω u ↔ IsLocallyMemLpOn p Ω u ∧ ∃ g : E → E,
      IsLocallyMemLpOn p Ω g ∧ HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) := Iff.rfl

/-- Whole-space characterization of `MemW1pLoc`. -/
theorem memW1pLoc_top_iff {p : ℝ≥0∞} {u : E → ℝ} :
    MemW1pLoc p (⊤ : Opens E) u ↔ (∀ K : Set E, IsCompact K → MemLp u p (volume.restrict K)) ∧
      ∃ g : E → E, (∀ K : Set E, IsCompact K → MemLp g p (volume.restrict K)) ∧
        HasWeakFDerivOn volume ⊤ u (fun x ↦ innerSL ℝ (g x)) := by
  simp only [memW1pLoc_iff, isLocallyMemLpOn_top_iff]

/-- Canonical local weak gradient of `u : E → ℝ` on `Ω : Opens E`. -/
@[expose] noncomputable def locWeakGrad (Ω : Opens E) (u : E → ℝ) : E → E := by
  classical
  exact if h : ∃ g : E → E, HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) then
    h.choose else 0

/-- Unfolding identity for `WeightedSobolev.locWeakGrad`. -/
theorem locWeakGrad_def (Ω : Opens E) (u : E → ℝ) : locWeakGrad Ω u =
    @dite (E → E) (∃ g : E → E, HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

private theorem hasWeakFDerivOn_locWeakGrad_of_exists {Ω : Opens E} {u : E → ℝ}
    (hex : ∃ g : E → E, HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (locWeakGrad Ω u x)) := by
  classical
  unfold locWeakGrad; split_ifs with h <;> [exact h.choose_spec; exact absurd hex h]

/-- Any weak gradient `g` of `u` on `Ω` agrees a.e. on `Ω` with `locWeakGrad Ω u`. -/
theorem locWeakGrad_ae_eq_of_hasWeakFDerivOn {Ω : Opens E} {u : E → ℝ} {g : E → E}
    (hg : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    locWeakGrad Ω u =ᵐ[volume.restrict Ω] g :=
  ((hasWeakFDerivOn_locWeakGrad_of_exists ⟨g, hg⟩).ae_eq hg).mono fun _ hx ↦ innerSL_inj.mp hx

/-- A function in `W^{1,p}_loc(Ω)` belongs to `Lᵖ_loc(Ω)`. -/
theorem MemW1pLoc.isLocallyMemLpOn {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ}
    (hu : MemW1pLoc p Ω u) : IsLocallyMemLpOn p Ω u := hu.1

/-- `locWeakGrad Ω u` represents the weak Fréchet derivative of `u ∈ W^{1,p}_loc(Ω)`. -/
theorem MemW1pLoc.hasWeakFDerivOn {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ} (hu : MemW1pLoc p Ω u) :
    HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (locWeakGrad Ω u x)) :=
  hasWeakFDerivOn_locWeakGrad_of_exists ⟨_, hu.2.choose_spec.2⟩

/-- For `u ∈ W^{1,p}_loc(Ω)`, `locWeakGrad Ω u` belongs to `Lᵖ_loc(Ω; E)`. -/
theorem MemW1pLoc.isLocallyMemLpOn_locWeakGrad {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ}
    (hu : MemW1pLoc p Ω u) : IsLocallyMemLpOn p Ω (locWeakGrad Ω u) :=
  hu.2.choose_spec.1.congr_ae (locWeakGrad_ae_eq_of_hasWeakFDerivOn hu.2.choose_spec.2).symm

/-- For `1 ≤ p`, any `u ∈ W^{1,p}_loc(Ω)` is locally integrable on `Ω`. -/
theorem MemW1pLoc.locallyIntegrableOn {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ}
    (hu : MemW1pLoc p Ω u) (hp : 1 ≤ p) : LocallyIntegrableOn u Ω volume :=
  hu.isLocallyMemLpOn.locallyIntegrableOn hp

/-- For `1 ≤ p` and `u ∈ W^{1,p}_loc(Ω)`, `locWeakGrad Ω u` is locally integrable on `Ω`. -/
theorem MemW1pLoc.locallyIntegrableOn_locWeakGrad {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ}
    (hu : MemW1pLoc p Ω u) (hp : 1 ≤ p) : LocallyIntegrableOn (locWeakGrad Ω u) Ω volume :=
  hu.isLocallyMemLpOn_locWeakGrad.locallyIntegrableOn hp

/-- Zero belongs to `W^{1,p}_loc(Ω)`. -/
@[simp] theorem memW1pLoc_zero (p : ℝ≥0∞) (Ω : Opens E) : MemW1pLoc p Ω 0 :=
  ⟨isLocallyMemLpOn_zero p Ω, 0, isLocallyMemLpOn_zero p Ω,
    hasWeakFDerivOn_zero.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Every constant function belongs to `W^{1,p}_loc(Ω)`. -/
theorem memW1pLoc_const (p : ℝ≥0∞) (Ω : Opens E) (c : ℝ) : MemW1pLoc p Ω (fun _ ↦ c) :=
  ⟨isLocallyMemLpOn_const p Ω c, 0, isLocallyMemLpOn_zero p Ω,
    hasWeakFDerivOn_iff.2 fun _ ↦ by simpa using hasWeakLineDerivOn_const (μ := volume) c⟩

/-- The canonical weak gradient of a constant vanishes a.e. on `Ω`. -/
theorem locWeakGrad_const_ae (Ω : Opens E) (c : ℝ) :
    locWeakGrad Ω (fun _ ↦ c) =ᵐ[volume.restrict Ω] 0 :=
  locWeakGrad_ae_eq_of_hasWeakFDerivOn (hasWeakFDerivOn_iff.2 fun v ↦ by
    simpa using hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := v) c)

/-- `W^{1,p}_loc(Ω)` is closed under addition. -/
theorem MemW1pLoc.add {p : ℝ≥0∞} {Ω : Opens E} {u v : E → ℝ} (hu : MemW1pLoc p Ω u)
    (hv : MemW1pLoc p Ω v) : MemW1pLoc p Ω (u + v) := ⟨hu.1.add hv.1, locWeakGrad Ω u +
  locWeakGrad Ω v, hu.isLocallyMemLpOn_locWeakGrad.add hv.isLocallyMemLpOn_locWeakGrad,
  (hu.hasWeakFDerivOn.add hv.hasWeakFDerivOn).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)⟩

/-- `W^{1,p}_loc(Ω)` is closed under negation. -/
theorem MemW1pLoc.neg {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ} (hu : MemW1pLoc p Ω u) :
    MemW1pLoc p Ω (-u) := ⟨hu.1.neg, -locWeakGrad Ω u, hu.isLocallyMemLpOn_locWeakGrad.neg,
  hu.hasWeakFDerivOn.neg.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)⟩

/-- `W^{1,p}_loc(Ω)` is closed under subtraction. -/
theorem MemW1pLoc.sub {p : ℝ≥0∞} {Ω : Opens E} {u v : E → ℝ} (hu : MemW1pLoc p Ω u)
    (hv : MemW1pLoc p Ω v) : MemW1pLoc p Ω (u - v) := ⟨hu.1.sub hv.1, locWeakGrad Ω u -
  locWeakGrad Ω v, hu.isLocallyMemLpOn_locWeakGrad.sub hv.isLocallyMemLpOn_locWeakGrad,
  (hu.hasWeakFDerivOn.sub hv.hasWeakFDerivOn).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)⟩

/-- `W^{1,p}_loc(Ω)` is closed under real scalar multiplication. -/
theorem MemW1pLoc.const_smul {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ} (hu : MemW1pLoc p Ω u)
    (c : ℝ) : MemW1pLoc p Ω (c • u) := ⟨hu.1.const_smul c, c • locWeakGrad Ω u,
  hu.isLocallyMemLpOn_locWeakGrad.const_smul c, (hu.hasWeakFDerivOn.const_smul c).congr_ae_deriv
  (Eventually.of_forall fun _ ↦ by simp)⟩

/-- `W^{1,p}_loc(Ω)` is invariant under a.e. equality on `Ω`. -/
theorem MemW1pLoc.congr_ae {p : ℝ≥0∞} {Ω : Opens E} {u v : E → ℝ} (hu : MemW1pLoc p Ω u)
    (huv : u =ᵐ[volume.restrict Ω] v) : MemW1pLoc p Ω v :=
  ⟨hu.1.congr_ae huv, locWeakGrad Ω u, hu.isLocallyMemLpOn_locWeakGrad,
    hu.hasWeakFDerivOn.congr_ae huv⟩

/-- Restriction of `W^{1,p}_loc(Ω)` to `Ω' ≤ Ω`. -/
theorem MemW1pLoc.mono {p : ℝ≥0∞} {Ω Ω' : Opens E} {u : E → ℝ} (hu : MemW1pLoc p Ω u)
    (hΩ : Ω' ≤ Ω) : MemW1pLoc p Ω' u := ⟨hu.1.mono hΩ, locWeakGrad Ω u,
  hu.isLocallyMemLpOn_locWeakGrad.mono hΩ, hu.hasWeakFDerivOn.mono hΩ⟩

/-- Restricting to `Ω' ≤ Ω` preserves `locWeakGrad` a.e. on `Ω'`. -/
theorem locWeakGrad_mono_ae {p : ℝ≥0∞} {Ω Ω' : Opens E} {u : E → ℝ} (hu : MemW1pLoc p Ω u)
    (hΩ : Ω' ≤ Ω) : locWeakGrad Ω' u =ᵐ[volume.restrict Ω'] locWeakGrad Ω u :=
  locWeakGrad_ae_eq_of_hasWeakFDerivOn (hu.hasWeakFDerivOn.mono hΩ)

/-- Every `C¹` function on `Ω` belongs to `W^{1,p}_loc(Ω)` for every `p`. -/
theorem memW1pLoc_of_contDiffOn {p : ℝ≥0∞} {Ω : Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) : MemW1pLoc p Ω u :=
  ⟨isLocallyMemLpOn_of_continuousOn hu.continuousOn, ∇ u, isLocallyMemLpOn_of_continuousOn <|
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl), hasWeakFDerivOn_gradient_of_contDiffOn hu⟩

/-- On a `C¹` function on `Ω`, `locWeakGrad Ω u` agrees a.e. on `Ω` with `∇ u`. -/
theorem locWeakGrad_ae_eq_gradient_of_contDiffOn {Ω : Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) : locWeakGrad Ω u =ᵐ[volume.restrict Ω] ∇ u :=
  locWeakGrad_ae_eq_of_hasWeakFDerivOn (hasWeakFDerivOn_gradient_of_contDiffOn hu)

end LocalSobolev

section CutoffLocalization

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private lemma memLp_top_of_memLp_compact {F : Type*} [NormedAddCommGroup F] {K : Set E}
    (hK : IsCompact K) {p : ℝ≥0∞} {f : E → F} (hf : MemLp f p (volume.restrict K))
    (h0 : ∀ x ∉ K, f x = 0) : MemLp f p (volume.restrict (⊤ : Opens E)) := by
  have hind : K.indicator f = f := funext fun x ↦ by
    by_cases hx : x ∈ K <;> [exact indicator_of_mem hx _; simp [hx, h0 x hx]]
  rwa [Opens.coe_top, Measure.restrict_univ, ← hind,
    memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet]

/-- Smooth cutoff localization from `W^{1,p}_loc(Ω)` (`1 ≤ p`) into `W1p volume ⊤ p`. -/
theorem MemW1pLoc.exists_w1p_top_contDiff_mul {Ω : Opens E} {u χ : E → ℝ}
    (hu : MemW1pLoc p Ω u) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ (Ω : Set E)) :
    ∃ w : W1p volume ⊤ p, (W1p.value w =ᵐ[volume.restrict (⊤ : Opens E)] fun x ↦ χ x * u x) ∧
      (W1p.gradient w =ᵐ[volume.restrict (⊤ : Opens E)]
        fun x ↦ χ x • locWeakGrad Ω u x + u x • ∇ χ x) := by
  set K : Set E := tsupport χ
  have hgχc : Continuous (∇ χ) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((hχ.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hgχ0 : ∀ x ∉ K, ∇ χ x = 0 := fun x hx ↦ (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hχK := hχ.continuous.memLp_top_of_hasCompactSupport hχc (volume.restrict K)
  have hv_lp : MemLp (fun x ↦ χ x * u x) p (volume.restrict (⊤ : Opens E)) :=
    memLp_top_of_memLp_compact hχc ((hχK.smul (r := p) (hu.isLocallyMemLpOn K hχc hχΩ)).ae_eq
      (Eventually.of_forall fun _ ↦ rfl)) fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  set G : E → E := fun x ↦ χ x • locWeakGrad Ω u x + u x • ∇ χ x
  have hG_lp : MemLp G p (volume.restrict (⊤ : Opens E)) := by
    refine memLp_top_of_memLp_compact hχc ?_ fun x hx ↦ by
      simp [G, image_eq_zero_of_notMem_tsupport hx, hgχ0 x hx]
    obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuousOn hgχc.continuousOn
    refine (hχK.smul (r := p) (hu.isLocallyMemLpOn_locWeakGrad K hχc hχΩ)).add (MemLp.of_le_mul
      (c := C) (hu.isLocallyMemLpOn K hχc hχΩ) ((hu.isLocallyMemLpOn K hχc
        hχΩ).aestronglyMeasurable.smul hgχc.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem (isClosed_tsupport χ).measurableSet] with x hx
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg (u x))
  have hw_top := ((hu.hasWeakFDerivOn.contDiff_smul_gradient hχ).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ rfl)).indicator_of_isCompact hχc hχΩ
    (Eventually.of_forall fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (Eventually.of_forall fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx, hgχ0 x hx])
  have hind_v : (Ω : Set E).indicator (fun x ↦ χ x • u x) = fun x ↦ χ x * u x := funext fun x ↦
    by by_cases h : x ∈ (Ω : Set E)
       · exact indicator_of_mem h _
       · simp [h, image_eq_zero_of_notMem_tsupport fun hx ↦ h (hχΩ hx)]
  have hind_D : (Ω : Set E).indicator (fun x ↦ innerSL ℝ (G x)) = fun x ↦ innerSL ℝ (G x) :=
    funext fun x ↦ by
      by_cases h : x ∈ (Ω : Set E)
      · exact indicator_of_mem h _
      · have hxK : x ∉ K := fun hx ↦ h (hχΩ hx)
        simp [G, h, image_eq_zero_of_notMem_tsupport hxK, hgχ0 x hxK]
  rw [show (fun x ↦ innerSL ℝ (χ x • locWeakGrad Ω u x + u x • ∇ χ x)) =
      fun x ↦ innerSL ℝ (G x) from rfl, hind_v, hind_D] at hw_top
  obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_lp
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp_memLp' hG_lp) hw_top
  exact ⟨w, hwv, hwg.trans (Eventually.of_forall fun x ↦
    (InnerProductSpace.toDual ℝ E).symm_apply_apply (G x))⟩

end CutoffLocalization

section RemovablePoles

private lemma integral_cutoff_mul_eq_zero {s : Finset E} {u : E → ℝ} {g : E → E}
    (hd : ∀ x, x ∉ (s : Set E) → HasFDerivAt u (innerSL ℝ (g x)) x)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) {r : ℝ} (hr : 0 < r)
    (hη_zero : ∀ {a}, a ∈ s → ∀ y ∈ ball a r, η y = 0) (φ : 𝓓((⊤ : Opens E), ℝ)) (v : E)
    (hi12 : Integrable (fun x ↦ η x * ((φ : E → ℝ) x • innerSL ℝ (g x) v +
      lineDeriv ℝ (φ : E → ℝ) x v • u x)) volume)
    (hi3 : Integrable (fun x ↦ fderiv ℝ η x v * ((φ : E → ℝ) x * u x)) volume) :
    (∫ x, η x * ((φ : E → ℝ) x • innerSL ℝ (g x) v + lineDeriv ℝ (φ : E → ℝ) x v • u x)) +
      (∫ x, fderiv ℝ η x v * ((φ : E → ℝ) x * u x)) = 0 := by
  let w : E → ℝ := η * (φ : E → ℝ)
  have hφd := φ.contDiff.differentiable (by simp); have hηd := hη.differentiable (by simp)
  let D : E → E →L[ℝ] ℝ := fun x ↦ w x • innerSL ℝ (g x) + (fderiv ℝ w x).smulRight (u x)
  have hΨ : ∀ x, HasFDerivAt (fun y ↦ w y * u y) (D x) x := fun x ↦ by
    by_cases hxs : x ∈ (s : Set E)
    · have hw : w =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
        fun y hy ↦ by simp [w, hη_zero (Finset.mem_coe.mp hxs) y hy]
      have hf0 : fderiv ℝ w x = 0 := (hw.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 x)).fderiv
      rw [show D x = 0 by simp [D, hw.eq_of_nhds, hf0]]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hw.mono fun y hy ↦ by simp [hy])
    · exact ((hηd x).mul (hφd x)).hasFDerivAt.smul (hd x hxs)
  have hz := integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := volume) (s := ∅)
    countable_empty (continuous_iff_continuousAt.2 fun x ↦ (hΨ x).continuousAt)
    (φ.hasCompactSupport.mul_left (f := η)).smul_right (fun x _ ↦ hΨ x) v
  rw [← integral_add hi12 hi3]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hz
  simp only [D, w, Pi.mul_apply, ((hηd x).hasFDerivAt.mul (hφd x).hasFDerivAt).fderiv, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, (hφd x).lineDeriv_eq_fderiv.symm, smul_eq_mul]
  ring

/-- Removable finite-pole theorem for distributional weak derivatives across `s : Finset E`
when `u, g ∈ L¹_loc(E)`, `u` is classically differentiable with gradient `g` off `s`, and
`x ↦ |u x| / ‖x - a‖ ∈ L¹_loc(E)` for every `a ∈ s`. -/
theorem hasWeakFDerivOn_top_of_hasFDerivAt_off_finset (s : Finset E) (u : E → ℝ) (g : E → E)
    (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    (hd : ∀ x, x ∉ (s : Set E) → HasFDerivAt u (innerSL ℝ (g x)) x)
    (hpole : ∀ a ∈ s, LocallyIntegrable (fun x ↦ |u x| / ‖x - a‖) volume) :
    HasWeakFDerivOn volume ⊤ u (fun x ↦ innerSL ℝ (g x)) := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine hasWeakFDerivOn_iff.2 fun v ↦ ?_; rw [Subsingleton.elim v 0]
    exact hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu.locallyIntegrableOn _,
      by simpa using (locallyIntegrableOn_zero (μ := volume) (s := ((⊤ : Opens E) : Set E)) :
        LocallyIntegrableOn (0 : E → ℝ) _ volume),
      fun φ ↦ by simp [((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv]⟩
  refine hasWeakFDerivOn_iff.2 fun v ↦ hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, hu.locallyIntegrableOn _, by simpa only [innerSL_apply_apply] using
      (hg.inner_const (𝕜 := ℝ) v).locallyIntegrableOn _, fun φ ↦ ?_⟩
  obtain ⟨C, hC0, hC_cut⟩ := exists_cutoff_fderiv_bound (E := E)
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr : ∀ k, 0 < r k := fun k ↦ inv_pos.2 (by positivity)
  choose ρ ρ' hρ_sm hρ_01 hρ_1 hρ_0 hρ_fd hρ_bd using fun k a ↦ hC_cut a (r k) (hr k)
  let θ : ℕ → E → E → ℝ := fun k a x ↦ 1 - ρ k a x
  let η : ℕ → E → ℝ := fun k x ↦ ∏ a ∈ s, θ k a x
  have hθs : ∀ k a, ContDiff ℝ ∞ (θ k a) := fun k a ↦ contDiff_const.sub (hρ_sm k a ⊤)
  have hηs : ∀ k, ContDiff ℝ ∞ (η k) := fun k ↦ contDiff_prod fun a _ ↦ hθs k a
  have hθb : ∀ k a x, 0 ≤ θ k a x ∧ θ k a x ≤ 1 := fun k a x ↦
    ⟨sub_nonneg.2 (hρ_01 k a x).2, sub_le_self _ (hρ_01 k a x).1⟩
  have hηn : ∀ k x, ‖η k x‖ ≤ 1 := fun k x ↦ by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun a _ ↦ (hθb k a x).1)]
    exact Finset.prod_le_one₀ (fun a _ ↦ (hθb k a x).1) fun a _ ↦ (hθb k a x).2
  have hη0 : ∀ k {a}, a ∈ s → ∀ y ∈ ball a (r k), η k y = 0 := fun k a ha y hy ↦
    Finset.prod_eq_zero ha (by simp [θ, hρ_1 k a y (ball_subset_closedBall hy)])
  have hθ_bd : ∀ k a x, ‖fderiv ℝ (θ k a) x‖ ≤ 2 * C / ‖x - a‖ := fun k a x ↦ by
    rw [show fderiv ℝ (θ k a) x = -(ρ' k a x) from
      ((hasFDerivAt_const 1 x).sub (hρ_fd k a x)).congr_fderiv (zero_sub _)|>.fderiv, norm_neg]
    rcases lt_or_ge ‖x - a‖ (r k) with hlt | hge
    · have h1 : ρ k a =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hlt)) fun y hy ↦
          hρ_1 k a y (ball_subset_closedBall hy)
      rw [← (hρ_fd k a x).fderiv, h1.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
    · rcases lt_or_ge (2 * r k) ‖x - a‖ with hgt | hle
      · have h0 : ρ k a =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
          (isClosed_closedBall.isOpen_compl.mem_nhds
            (by simpa [mem_closedBall, dist_eq_norm, not_le] using hgt))
          fun y hy ↦ hρ_0 k a y (by simpa [mem_closedBall, not_le] using hy)
        rw [← (hρ_fd k a x).fderiv, h0.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
      · have hxa : 0 < ‖x - a‖ := (hr k).trans_le hge
        calc ‖ρ' k a x‖ ≤ C * (r k)⁻¹ := (hρ_bd k a).1 x
          _ ≤ C * (2 / ‖x - a‖) := mul_le_mul_of_nonneg_left
              ((le_div_iff₀ hxa).2 ((inv_mul_le_iff₀ (hr k)).2 (hle.trans_eq (mul_comm _ _)))) hC0
          _ = 2 * C / ‖x - a‖ := by ring
  have hηfd : ∀ k x, ‖fderiv ℝ (η k) x v‖ ≤ ∑ a ∈ s, (2 * C * ‖v‖) * (1 / ‖x - a‖) :=
    fun k x ↦ by
      rw [fderiv_finsetProd (fun a _ ↦ (hθs k a).differentiable (by simp) x), FunLike.coe_sum,
        Finset.sum_apply]
      refine (norm_sum_le s _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have hp0 := Finset.prod_nonneg fun c (_ : c ∈ s.erase a) ↦ (hθb k c x).1
      have hp1 := Finset.prod_le_one₀ (fun c (_ : c ∈ s.erase a) ↦ (hθb k c x).1)
        fun c _ ↦ (hθb k c x).2
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hp0]
      calc (∏ c ∈ s.erase a, θ k c x) * ‖fderiv ℝ (θ k a) x v‖
          ≤ 1 * (‖fderiv ℝ (θ k a) x‖ * ‖v‖) :=
            mul_le_mul hp1 ((fderiv ℝ (θ k a) x).le_opNorm v) (norm_nonneg _) zero_le_one
        _ ≤ (2 * C / ‖x - a‖) * ‖v‖ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hθ_bd k a x) (norm_nonneg v)
        _ = (2 * C * ‖v‖) * (1 / ‖x - a‖) := by ring
  have hi_g : Integrable (fun x ↦ (φ : E → ℝ) x • innerSL ℝ (g x) v) volume := φ.integrable_smul
    (by simpa only [innerSL_apply_apply] using (hg.inner_const (𝕜 := ℝ) v).locallyIntegrableOn _)
  have hi_u := integrable_lineDeriv_smul_of_locallyIntegrableOn (hu.locallyIntegrableOn _) φ v
  have hi12 := hi_g.add hi_u; have hi_φu := φ.integrable_smul (hu.locallyIntegrableOn _)
  have hdom : Integrable (fun x ↦ ∑ a ∈ s, (2 * C * ‖v‖) * ‖(φ : E → ℝ) x • (|u x| / ‖x - a‖)‖)
      volume := integrable_finsetSum s fun a ha ↦
    (φ.integrable_smul ((hpole a ha).locallyIntegrableOn _)).norm.const_mul (2 * C * ‖v‖)
  have hm3 : ∀ k,
      AEStronglyMeasurable (fun x ↦ fderiv ℝ (η k) x v * ((φ : E → ℝ) x * u x)) volume := fun k ↦
    (((hηs k).of_le (by simp)).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).aestronglyMeasurable.mul hi_φu.aestronglyMeasurable
  have hdom_le : ∀ k x, ‖fderiv ℝ (η k) x v * ((φ : E → ℝ) x * u x)‖ ≤
      ∑ a ∈ s, (2 * C * ‖v‖) * ‖(φ : E → ℝ) x • (|u x| / ‖x - a‖)‖ := fun k x ↦ by
    rw [norm_mul, norm_mul, Real.norm_eq_abs (u x)]
    refine (mul_le_mul_of_nonneg_right (hηfd k x) (by positivity)).trans_eq ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]; ring
  have hs_null : ∀ᵐ x ∂(volume : Measure E), x ∉ (s : Set E) :=
    compl_mem_ae_iff.mpr (s.countable_toSet.measure_zero volume)
  have hη1 : ∀ x ∉ (s : Set E), ∀ᶠ k in atTop, η k =ᶠ[𝓝 x] fun _ ↦ 1 := fun x hxs ↦ by
    have hall : ∀ a ∈ s, ∀ᶠ k in atTop, 2 * r k < dist x a := fun a ha ↦ by
      have hrt : Tendsto (fun k : ℕ ↦ 2 * r k) atTop (𝓝 0) := by
        simpa [r] using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
          (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (2 : ℝ)
      have hne : x ≠ a := fun hEq ↦ hxs (hEq ▸ Finset.mem_coe.mpr ha)
      exact hrt.eventually (gt_mem_nhds (dist_pos.2 hne))
    filter_upwards [(Finset.eventually_all s).2 hall] with k hk
    have hxmem : x ∈ ⋂ a ∈ s, (closedBall a (2 * r k))ᶜ := by
      simpa only [mem_iInter, mem_compl_iff, mem_closedBall, not_le] using hk
    filter_upwards [(isOpen_biInter_finset fun a _ ↦
      isClosed_closedBall.isOpen_compl).mem_nhds hxmem] with y hy
    simp only [mem_iInter, mem_compl_iff, mem_closedBall, not_le] at hy
    exact Finset.prod_eq_one fun a ha ↦ by simp [θ, hρ_0 k a y (hy a ha)]
  have ht12 : Tendsto (fun k ↦ ∫ x, η k x * ((φ : E → ℝ) x • innerSL ℝ (g x) v +
      lineDeriv ℝ (φ : E → ℝ) x v • u x)) atTop
      (𝓝 (∫ x, (φ : E → ℝ) x • innerSL ℝ (g x) v + lineDeriv ℝ (φ : E → ℝ) x v • u x)) :=
    tendsto_integral_of_dominated_convergence _
      (fun k ↦ (hηs k).continuous.aestronglyMeasurable.mul hi12.aestronglyMeasurable) hi12.norm
      (fun k ↦ Eventually.of_forall fun x ↦ (norm_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_right (hηn k x) (norm_nonneg _)).trans_eq (one_mul _)))
      (hs_null.mono fun x hxs ↦ tendsto_nhds_of_eventually_eq
        ((hη1 x hxs).mono fun k hk ↦ by simp [hk.eq_of_nhds]))
  have ht3 : Tendsto (fun k ↦ ∫ x, fderiv ℝ (η k) x v * ((φ : E → ℝ) x * u x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) by simp]
    exact tendsto_integral_of_dominated_convergence _ hm3 hdom
      (fun k ↦ Eventually.of_forall (hdom_le k)) (hs_null.mono fun x hxs ↦
        tendsto_nhds_of_eventually_eq ((hη1 x hxs).mono fun k hk ↦ by
          simp [(hk.hasFDerivAt_iff.mpr (hasFDerivAt_const (1 : ℝ) x)).fderiv]))
  have hl0 := tendsto_nhds_unique (by simpa using ht12.add ht3)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (integral_cutoff_mul_eq_zero hd (hηs k) (hr k) (hη0 k) φ v
        (hi12.bdd_mul (hηs k).continuous.aestronglyMeasurable (Eventually.of_forall (hηn k)))
        (hdom.mono' (hm3 k) (Eventually.of_forall (hdom_le k)))).symm))
  have hsp : (∫ x, (φ : E → ℝ) x • innerSL ℝ (g x) v) +
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x) = 0 := by rwa [← integral_add hi_g hi_u]
  linarith

end RemovablePoles

end WeightedSobolev

end
