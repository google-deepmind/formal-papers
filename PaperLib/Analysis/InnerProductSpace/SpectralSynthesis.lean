module

public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import PaperLib.Analysis.Spectral.CompactPerturbation

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Hereditary Completeness, Strong Markushevich Bases, and Markus's Spectral Synthesis Theorem

Hilbert-space theory of hereditarily complete families (strong Markushevich bases), dual symmetry,
complement and orthogonal-annihilator criteria, invariance under index reparametrizations and
topological linear isomorphisms, bridges from orthonormal, Hilbert Schauder, and Riesz bases,
point-spectrum enumeration for compact operators on Banach spaces, operator spectral synthesis,
and Markus's spectral synthesis theorem (1970) characterizing spectral synthesis of injective
compact operators with simple eigenvalues via hereditary completeness of their eigenvectors over
`𝕜` (`[RCLike 𝕜]`).

## Main declarations

- Hereditary completeness and strong Markushevich bases (`InnerProductSpace`, `HilbertBasis`):
  `IsHereditarilyComplete`, `isHereditarilyComplete_def`, `isHereditarilyComplete_iff`,
  `IsHereditarilyComplete.isExactFamily`, `IsHereditarilyComplete.isCompleteFamily`,
  `IsHereditarilyComplete.isMinimalFamily`, `IsHereditarilyComplete.isMarkushevichBasis`,
  `isHereditarilyComplete_comp_equiv_iff`, `IsHereditarilyComplete.symm_of_isBiorthogonal`,
  `IsExactFamily.isHereditarilyComplete_iff`, `IsExactFamily.isHereditarilyComplete_iff_compl`,
  `IsExactFamily.isHereditarilyComplete_iff_forall_inner_eq_zero`,
  `IsExactFamily.isHereditarilyComplete_iff_forall_inner_right_eq_zero`,
  `IsExactFamily.isHereditarilyComplete_iff_topologicalClosure_eq_orthogonal`,
  `IsHereditarilyComplete.map_continuousLinearEquiv`,
  `isHereditarilyComplete_map_continuousLinearEquiv_iff`,
  `HilbertBasis.isHereditarilyComplete`, `IsHilbertSchauderBasis.isHereditarilyComplete`,
  `IsRieszBasis.isHereditarilyComplete`, `not_isHereditarilyComplete_shiftedAugmentFamily`.
- Compact-operator point spectrum, spectral synthesis, and Markus's theorem (`ContinuousLinearMap`):
  `exists_eigenvector_of_mem_spectrum_of_isCompactOperator`,
  `spectrum_eq_insert_zero_range_of_isCompactOperator`,
  `AdmitsSpectralSynthesis`, `admitsSpectralSynthesis_def`, `admitsSpectralSynthesis_iff`,
  `span_eigenvectors_in_eq`, `AdmitsSpectralSynthesis.topologicalClosure_span_eigenvectors_eq_top`,
  `admitsSpectralSynthesis_iff_isHereditarilyComplete`,
  `admitsSpectralSynthesis_diagOpFin2`, `not_admitsSpectralSynthesis_jordanOpFin2`,
  `exists_admitsSpectralSynthesis_and_not_admitsSpectralSynthesis_euclideanFinTwo`.

## References

* Elias Zikkos, Gajath Gunatillake, *Hereditary completeness of Exponential systems
  $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral
  Synthesis*, arXiv:2401.01132 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace InnerProductSpace

/-! ### Hereditary completeness (strong Markushevich bases) -/

section HereditaryCompletenessDefs

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is hereditarily complete (a strong Markushevich basis)
if `v` is exact in `H` and admits a biorthogonal dual family `g : ι → H` such that for every
disjoint partition `ι = N₁ ∪ N₂`, the mixed system `(v '' N₁) ∪ (g '' N₂)` spans a norm-dense
subspace of `H`. -/
def IsHereditarilyComplete (v : ι → H) : Prop :=
  IsExactFamily 𝕜 v ∧
    ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧
      ∀ N₁ N₂ : Set ι, Disjoint N₁ N₂ → N₁ ∪ N₂ = Set.univ →
        (Submodule.span 𝕜 ((v '' N₁) ∪ (g '' N₂))).topologicalClosure = ⊤

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsHereditarilyComplete`. -/
theorem isHereditarilyComplete_def (v : ι → H) :
    IsHereditarilyComplete 𝕜 v =
      (IsExactFamily 𝕜 v ∧
        ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧
          ∀ N₁ N₂ : Set ι, Disjoint N₁ N₂ → N₁ ∪ N₂ = Set.univ →
            (Submodule.span 𝕜 ((v '' N₁) ∪ (g '' N₂))).topologicalClosure = ⊤) := by rfl

/-- Characterization of `InnerProductSpace.IsHereditarilyComplete`. -/
@[simp, grind =]
theorem isHereditarilyComplete_iff {v : ι → H} :
    IsHereditarilyComplete 𝕜 v ↔
      IsExactFamily 𝕜 v ∧
        ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧
          ∀ N₁ N₂ : Set ι, Disjoint N₁ N₂ → N₁ ∪ N₂ = Set.univ →
            (Submodule.span 𝕜 ((v '' N₁) ∪ (g '' N₂))).topologicalClosure = ⊤ := by rfl

/-- Exactness projection for `InnerProductSpace.IsHereditarilyComplete`. -/
theorem IsHereditarilyComplete.isExactFamily {v : ι → H} (hv : IsHereditarilyComplete 𝕜 v) :
    IsExactFamily 𝕜 v := hv.1

/-- Completeness projection for `InnerProductSpace.IsHereditarilyComplete`. -/
theorem IsHereditarilyComplete.isCompleteFamily {v : ι → H} (hv : IsHereditarilyComplete 𝕜 v) :
    IsCompleteFamily 𝕜 v := hv.isExactFamily.isCompleteFamily

/-- Minimality projection for `InnerProductSpace.IsHereditarilyComplete`. -/
theorem IsHereditarilyComplete.isMinimalFamily {v : ι → H} (hv : IsHereditarilyComplete 𝕜 v) :
    IsMinimalFamily 𝕜 v := hv.isExactFamily.isMinimalFamily

/-- Every hereditarily complete family in an inner product space is a Markushevich basis. -/
theorem IsHereditarilyComplete.isMarkushevichBasis {v : ι → H}
    (hv : IsHereditarilyComplete 𝕜 v) : IsMarkushevichBasis 𝕜 v := by
  obtain ⟨hexact, g, hbio, hpart⟩ := hv
  rw [isMarkushevichBasis_iff]
  refine ⟨hexact, g, hbio, isExactFamily_iff.mpr ⟨?_, hbio.symm.isMinimalFamily⟩⟩
  rw [isCompleteFamily_iff_topologicalClosure_eq_top]
  have htop := hpart ∅ Set.univ (empty_disjoint _) (empty_union _)
  simpa only [image_empty, image_univ, empty_union] using htop

private lemma IsHereditarilyComplete.comp_equiv {ι' : Type*} {v : ι → H}
    (hv : IsHereditarilyComplete 𝕜 v) (σ : ι' ≃ ι) :
    IsHereditarilyComplete 𝕜 (v ∘ σ) := by
  obtain ⟨hexact, g, hbio, hpart⟩ := hv
  refine ⟨(isExactFamily_comp_equiv_iff σ).mpr hexact, g ∘ σ, ?_, fun N₁ N₂ hd hu ↦ ?_⟩
  · classical
    rw [isBiorthogonal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hbio.inner_self (σ i)]
    · simp [hij, hbio.inner_ne (σ.injective.ne hij)]
  · have hd' : Disjoint (σ '' N₁) (σ '' N₂) := disjoint_image_of_injective σ.injective hd
    have hu' : σ '' N₁ ∪ σ '' N₂ = Set.univ := by
      rw [← image_union, hu, image_univ, range_eq_univ.mpr σ.surjective]
    simpa only [image_comp] using hpart (σ '' N₁) (σ '' N₂) hd' hu'

/-- Equivalence of `IsHereditarilyComplete` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isHereditarilyComplete_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsHereditarilyComplete 𝕜 (v ∘ σ) ↔ IsHereditarilyComplete 𝕜 v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv σ⟩
  have h' := h.comp_equiv σ.symm
  have heq : (v ∘ σ) ∘ σ.symm = v := by ext i; simp
  rwa [heq] at h'

/-- Every orthonormal `HilbertBasis` of an inner product space is hereditarily complete. -/
theorem _root_.HilbertBasis.isHereditarilyComplete (b : HilbertBasis ι 𝕜 H) :
    IsHereditarilyComplete 𝕜 b := by
  refine ⟨isExactFamily_iff.mpr ⟨isCompleteFamily_iff_topologicalClosure_eq_top.mpr b.dense_span,
    b.orthonormal.isMinimalFamily⟩, b, b.orthonormal.isBiorthogonal_self, fun N₁ N₂ _ hu ↦ ?_⟩
  rw [← image_union, hu, image_univ]
  exact b.dense_span

/-- Negative benchmark: although `shiftedAugmentFamily` is exact in `ℓ²(ℕ, ℂ)`, it is not
hereditarily complete. -/
theorem not_isHereditarilyComplete_shiftedAugmentFamily :
    ¬ IsHereditarilyComplete ℂ shiftedAugmentFamily :=
  fun h ↦ not_isMarkushevichBasis_shiftedAugmentFamily h.isMarkushevichBasis

private lemma inner_eq_zero_of_mem_span {S : Set H} {x : H} (hx : ∀ u ∈ S, ⟪u, x⟫_𝕜 = 0)
    {w : H} (hw : w ∈ Submodule.span 𝕜 S) : ⟪w, x⟫_𝕜 = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
  exact fun u hu ↦ hx u hu

private lemma mem_topologicalClosure_span_orthogonal_iff {S : Set H} {x : H} :
    x ∈ ((Submodule.span 𝕜 S).topologicalClosure)ᗮ ↔ ∀ u ∈ S, ⟪u, x⟫_𝕜 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx u hu ↦ hx u (Submodule.le_topologicalClosure _ (Submodule.subset_span hu)),
    fun hx y hy ↦ ?_⟩
  have hclosed : IsClosed {z : H | ⟪z, x⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact closure_minimal (fun _ hz ↦ inner_eq_zero_of_mem_span hx hz) hclosed hy

end HereditaryCompletenessDefs

section HereditaryCompletenessCompleteSpace

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma topologicalClosure_span_eq_top_iff_forall_inner_eq_zero {S : Set H} :
    (Submodule.span 𝕜 S).topologicalClosure = ⊤ ↔ ∀ x : H, (∀ u ∈ S, ⟪u, x⟫_𝕜 = 0) → x = 0 := by
  set V : Submodule 𝕜 H := (Submodule.span 𝕜 S).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨fun htop x hx ↦ ?_, fun hzero ↦ ?_⟩
  · have hmem : x ∈ Vᗮ := mem_topologicalClosure_span_orthogonal_iff.mpr hx
    rw [htop, Submodule.top_orthogonal_eq_bot] at hmem
    exact (Submodule.mem_bot 𝕜).mp hmem
  · have hbot : Vᗮ = ⊥ := eq_bot_iff.mpr fun x hx ↦
      (Submodule.mem_bot 𝕜).mpr (hzero x (mem_topologicalClosure_span_orthogonal_iff.mp hx))
    calc V = Vᗮᗮ := V.orthogonal_orthogonal.symm
      _ = (⊥ : Submodule 𝕜 H)ᗮ := by rw [hbot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- Dual symmetry of hereditary completeness in a complete Hilbert space: if `v` is hereditarily
complete and `(v, g)` is biorthogonal, then `g` is hereditarily complete. -/
theorem IsHereditarilyComplete.symm_of_isBiorthogonal {v g : ι → H}
    (hv : IsHereditarilyComplete 𝕜 v) (hbio : IsBiorthogonal 𝕜 v g) :
    IsHereditarilyComplete 𝕜 g := by
  obtain ⟨hexact, g', hbio', hpart⟩ := hv
  have hg_eq : g = g' := hexact.isCompleteFamily.eq_of_isBiorthogonal hbio hbio'
  subst hg_eq
  have hg_exact : IsExactFamily 𝕜 g :=
    hexact.eq_biorthogonalDual_of_isBiorthogonal hbio ▸
      (hexact.isMarkushevichBasis_iff_isExactFamily_biorthogonalDual.mp
        (IsHereditarilyComplete.isMarkushevichBasis ⟨hexact, g, hbio, hpart⟩))
  refine ⟨hg_exact, v, hbio.symm, fun N₁ N₂ hd hu ↦ ?_⟩
  rw [union_comm (g '' N₁) (v '' N₂)]
  exact hpart N₂ N₁ hd.symm (union_comm N₂ N₁ ▸ hu)

/-- In a complete Hilbert space, an exact family `v` is hereditarily complete if and only if for
every disjoint partition `ι = N₁ ∪ N₂`, `(v '' N₁) ∪ (hv.biorthogonalDual '' N₂)` spans a
norm-dense subspace of `H`. -/
theorem IsExactFamily.isHereditarilyComplete_iff {v : ι → H} (hv : IsExactFamily 𝕜 v) :
    IsHereditarilyComplete 𝕜 v ↔
      ∀ N₁ N₂ : Set ι, Disjoint N₁ N₂ → N₁ ∪ N₂ = Set.univ →
        (Submodule.span 𝕜 ((v '' N₁) ∪ (hv.biorthogonalDual '' N₂))).topologicalClosure = ⊤ := by
  refine ⟨fun ⟨_, g, hbio, hpart⟩ ↦ ?_,
    fun hpart ↦ ⟨hv, hv.biorthogonalDual, hv.isBiorthogonal_biorthogonalDual, hpart⟩⟩
  rwa [← hv.eq_biorthogonalDual_of_isBiorthogonal hbio]

/-- Single-subset complement characterization of hereditary completeness for an exact family `v`
in a complete Hilbert space. -/
theorem IsExactFamily.isHereditarilyComplete_iff_compl {v : ι → H} (hv : IsExactFamily 𝕜 v) :
    IsHereditarilyComplete 𝕜 v ↔
      ∀ N₁ : Set ι,
        (Submodule.span 𝕜 ((v '' N₁) ∪ (hv.biorthogonalDual '' N₁ᶜ))).topologicalClosure = ⊤ := by
  rw [hv.isHereditarilyComplete_iff]
  refine ⟨fun h N₁ ↦ h N₁ N₁ᶜ disjoint_compl_right (union_compl_self N₁),
    fun h N₁ N₂ hd hu ↦ ?_⟩
  have hN₂ : N₂ = N₁ᶜ := Set.ext fun i ↦
    ⟨fun hi2 hi1 ↦ hd.le_bot ⟨hi1, hi2⟩, fun hi1 ↦ (eq_univ_iff_forall.mp hu i).resolve_left hi1⟩
  rw [hN₂]
  exact h N₁

/-- Orthogonal-annihilator characterization of hereditary completeness (right-argument form) for
an exact family `v` in a complete Hilbert space. -/
theorem IsExactFamily.isHereditarilyComplete_iff_forall_inner_eq_zero {v : ι → H}
    (hv : IsExactFamily 𝕜 v) :
    IsHereditarilyComplete 𝕜 v ↔
      ∀ (N₁ : Set ι) (x : H),
        (∀ i ∈ N₁, ⟪v i, x⟫_𝕜 = 0) →
        (∀ i ∉ N₁, ⟪hv.biorthogonalDual i, x⟫_𝕜 = 0) → x = 0 := by
  rw [hv.isHereditarilyComplete_iff_compl]
  refine forall_congr' fun N₁ ↦ ?_
  rw [topologicalClosure_span_eq_top_iff_forall_inner_eq_zero]
  refine forall_congr' fun x ↦ ?_
  rw [← and_imp]
  refine imp_congr_left ?_
  constructor
  · intro h
    exact ⟨fun i hi ↦ h (v i) (Or.inl ⟨i, hi, rfl⟩),
      fun i hi ↦ h (hv.biorthogonalDual i) (Or.inr ⟨i, hi, rfl⟩)⟩
  · rintro ⟨h₁, h₂⟩ u (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact h₁ i hi
    · exact h₂ i hi

/-- Orthogonal-annihilator characterization of hereditary completeness (left-argument form) for an
exact family `v` in a complete Hilbert space. -/
theorem IsExactFamily.isHereditarilyComplete_iff_forall_inner_right_eq_zero {v : ι → H}
    (hv : IsExactFamily 𝕜 v) :
    IsHereditarilyComplete 𝕜 v ↔
      ∀ (N₁ : Set ι) (x : H),
        (∀ i ∈ N₁, ⟪x, v i⟫_𝕜 = 0) →
        (∀ i ∉ N₁, ⟪x, hv.biorthogonalDual i⟫_𝕜 = 0) → x = 0 := by
  rw [hv.isHereditarilyComplete_iff_forall_inner_eq_zero]
  refine forall₂_congr fun N₁ x ↦ ?_
  simp only [inner_eq_zero_symm]

/-- Orthogonal-complement characterization of hereditary completeness for an exact family `v` in a
complete Hilbert space: `(Submodule.span 𝕜 (v '' N₁)).topologicalClosure` equals the orthogonal
complement of `Submodule.span 𝕜 (hv.biorthogonalDual '' N₁ᶜ)` for every `N₁ : Set ι`. -/
theorem IsExactFamily.isHereditarilyComplete_iff_topologicalClosure_eq_orthogonal {v : ι → H}
    (hv : IsExactFamily 𝕜 v) :
    IsHereditarilyComplete 𝕜 v ↔
      ∀ N₁ : Set ι,
        (Submodule.span 𝕜 (v '' N₁)).topologicalClosure =
          (Submodule.span 𝕜 (hv.biorthogonalDual '' N₁ᶜ))ᗮ := by
  rw [hv.isHereditarilyComplete_iff_forall_inner_eq_zero]
  have hbio := hv.isBiorthogonal_biorthogonalDual
  refine ⟨fun h N₁ ↦ ?_, fun h N₁ x hx₁ hx₂ ↦ ?_⟩
  · set V₁ := (Submodule.span 𝕜 (v '' N₁)).topologicalClosure
    set G₂ := Submodule.span 𝕜 (hv.biorthogonalDual '' N₁ᶜ)
    have hV₁_le : V₁ ≤ G₂ᗮ := by
      refine (Submodule.isClosed_orthogonal G₂).submodule_topologicalClosure_eq ▸
        Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro w hw
      refine inner_eq_zero_of_mem_span ?_ hw
      rintro _ ⟨j, hj, rfl⟩
      exact hbio.symm.inner_ne fun hji ↦ hj (hji ▸ hi)
    refine le_antisymm hV₁_le fun y hy ↦ ?_
    have : CompleteSpace V₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    set z : H := y - V₁.starProjection y
    have hz_orth : z ∈ V₁ᗮ := V₁.sub_starProjection_mem_orthogonal y
    have hz_G₂ : z ∈ G₂ᗮ := G₂ᗮ.sub_mem hy (hV₁_le (V₁.starProjection_apply_mem y))
    have hz0 : z = 0 := by
      refine h N₁ z (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · exact (Submodule.mem_orthogonal V₁ z).mp hz_orth (v i)
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩))
      · exact (Submodule.mem_orthogonal G₂ z).mp hz_G₂ (hv.biorthogonalDual j)
          (Submodule.subset_span ⟨j, hj, rfl⟩)
    exact sub_eq_zero.mp hz0 ▸ V₁.starProjection_apply_mem y
  · set V₁ := (Submodule.span 𝕜 (v '' N₁)).topologicalClosure
    set G₂ := Submodule.span 𝕜 (hv.biorthogonalDual '' N₁ᶜ)
    have hx_orth : x ∈ V₁ᗮ :=
      mem_topologicalClosure_span_orthogonal_iff.mpr fun _ ⟨i, hi, hu⟩ ↦ hu ▸ hx₁ i hi
    have hx_G₂ : x ∈ G₂ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine inner_eq_zero_of_mem_span ?_ hw
      rintro _ ⟨j, hj, rfl⟩
      exact hx₂ j hj
    rw [← h N₁] at hx_G₂
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal V₁ x).mp hx_orth x hx_G₂)

/-- Transport of `IsHereditarilyComplete` along a topological linear isomorphism `e : H ≃L[𝕜] H'`
between complete Hilbert spaces. -/
theorem IsHereditarilyComplete.map_continuousLinearEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} (hv : IsHereditarilyComplete 𝕜 v)
    (e : H ≃L[𝕜] H') : IsHereditarilyComplete 𝕜 (fun i ↦ e (v i)) := by
  have hexact : IsExactFamily 𝕜 v := hv.isExactFamily
  have hexact' : IsExactFamily 𝕜 (fun i ↦ e (v i)) := hexact.map_continuousLinearEquiv e
  let g : ι → H := hexact.biorthogonalDual
  have hbio : IsBiorthogonal 𝕜 v g := hexact.isBiorthogonal_biorthogonalDual
  let g' : ι → H' := fun j ↦ (e.symm : H' →L[𝕜] H).adjoint (g j)
  have hbio' : IsBiorthogonal 𝕜 (fun i ↦ e (v i)) g' := by
    rw [isBiorthogonal_iff]
    intro i j
    change ⟪e (v i), (e.symm : H' →L[𝕜] H).adjoint (g j)⟫_𝕜 = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      isBiorthogonal_iff.mp hbio i j
  have hg'_eq : hexact'.biorthogonalDual = g' :=
    (hexact'.eq_biorthogonalDual_of_isBiorthogonal hbio').symm
  rw [hexact'.isHereditarilyComplete_iff_forall_inner_eq_zero, hg'_eq]
  intro N₁ x hx₁ hx₂
  have hex_orth : e.symm x ∈ (Submodule.span 𝕜 (g '' N₁ᶜ))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine inner_eq_zero_of_mem_span ?_ hw
    rintro _ ⟨j, hj, rfl⟩
    have h0 : ⟪(e.symm : H' →L[𝕜] H).adjoint (g j), x⟫_𝕜 = 0 := hx₂ j hj
    rwa [ContinuousLinearMap.adjoint_inner_left] at h0
  rw [← hexact.isHereditarilyComplete_iff_topologicalClosure_eq_orthogonal.mp hv N₁] at hex_orth
  set W : Submodule 𝕜 H' := (Submodule.span 𝕜 ((fun i ↦ e (v i)) '' N₁)).topologicalClosure
  have hx_mem : x ∈ W := by
    have hclosed : IsClosed {u : H | e u ∈ W} :=
      (Submodule.isClosed_topologicalClosure _).preimage e.continuous
    have hsub : (Submodule.span 𝕜 (v '' N₁) : Set H) ⊆ {u : H | e u ∈ W} := by
      intro u hu
      change e u ∈ W
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact W.smul_mem c ha) hu
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    have he_mem : e (e.symm x) ∈ W := closure_minimal hsub hclosed hex_orth
    simpa only [e.apply_symm_apply] using he_mem
  have hx_orth : x ∈ Wᗮ :=
    mem_topologicalClosure_span_orthogonal_iff.mpr fun _ ⟨i, hi, hu⟩ ↦ hu ▸ hx₁ i hi
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal W x).mp hx_orth x hx_mem)

/-- Invariance of `IsHereditarilyComplete` under a topological linear isomorphism `e : H ≃L[𝕜] H'`
between complete Hilbert spaces. -/
theorem isHereditarilyComplete_map_continuousLinearEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} (e : H ≃L[𝕜] H') :
    IsHereditarilyComplete 𝕜 (fun i ↦ e (v i)) ↔ IsHereditarilyComplete 𝕜 v :=
  ⟨fun h ↦ by simpa using h.map_continuousLinearEquiv e.symm,
    fun h ↦ h.map_continuousLinearEquiv e⟩

/-- Every Hilbert Schauder basis along a nontrivial summation filter below `atTop` in a complete
Hilbert space is hereditarily complete. -/
theorem IsHilbertSchauderBasis.isHereditarilyComplete {L : SummationFilter ι} [L.NeBot]
    [L.LeAtTop] {v : ι → H} (hb : IsHilbertSchauderBasis 𝕜 L v) :
    IsHereditarilyComplete 𝕜 v := by
  rw [hb.isExactFamily.isHereditarilyComplete_iff_forall_inner_eq_zero]
  intro N₁ x hx₁ hx₂
  set V₁ : Submodule 𝕜 H := (Submodule.span 𝕜 (v '' N₁)).topologicalClosure
  have hsum := hb.hasSum_inner_biorthogonalDual x
  have hx_mem : x ∈ V₁ := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun S ↦ ?_)
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ N₁
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hx₂ i hi, zero_smul]
      exact Submodule.zero_mem _
  have hx_orth : x ∈ V₁ᗮ :=
    mem_topologicalClosure_span_orthogonal_iff.mpr fun _ ⟨i, hi, hu⟩ ↦ hu ▸ hx₁ i hi
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal V₁ x).mp hx_orth x hx_mem)

/-- Every `(A, B)`-Riesz basis in a complete Hilbert space is hereditarily complete. -/
theorem IsRieszBasis.isHereditarilyComplete {v : ι → H} {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) :
    IsHereditarilyComplete 𝕜 v :=
  (hb.isHilbertSchauderBasis (L := SummationFilter.unconditional ι)).isHereditarilyComplete

end HereditaryCompletenessCompleteSpace

end InnerProductSpace

namespace ContinuousLinearMap

/-! ### Compact-operator point spectrum, spectral synthesis, and Markus's theorem -/

section CompactPointSpectrum

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Every nonzero spectral value `μ ∈ spectrum 𝕜 T` of a compact operator `T : X →L[𝕜] X` on a
Banach space admits a nonzero eigenvector `v ≠ 0` satisfying `T v = μ • v`. -/
theorem exists_eigenvector_of_mem_spectrum_of_isCompactOperator {T : X →L[𝕜] X}
    (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) (hmem : μ ∈ spectrum 𝕜 T) :
    ∃ v : X, v ≠ 0 ∧ T v = μ • v := by
  obtain ⟨v, hv_mem, hv_ne⟩ :=
    ((hT.hasEigenvalue_iff_mem_spectrum hμ).mpr hmem).exists_hasEigenvector
  exact ⟨v, hv_ne, Module.End.mem_genEigenspace_one.mp hv_mem⟩

/-- If `T : X →L[𝕜] X` is a compact operator on a Banach space and `f : ℕ → X` is a sequence of
nonzero eigenvectors with eigenvalues `μ : ℕ → 𝕜` tending to `0` that exhaust all nonzero
eigenvalues of `T`, then `spectrum 𝕜 T = insert 0 (Set.range μ)`. -/
theorem spectrum_eq_insert_zero_range_of_isCompactOperator {T : X →L[𝕜] X}
    (hT : IsCompactOperator T) {μ : ℕ → 𝕜} {f : ℕ → X} (hf_ne : ∀ n, f n ≠ 0)
    (hf_eig : ∀ n, T (f n) = μ n • f n) (htend : Tendsto μ atTop (𝓝 0))
    (honly : ∀ (ν : 𝕜) (v : X), ν ≠ 0 → v ≠ 0 → T v = ν • v → ν ∈ Set.range μ) :
    spectrum 𝕜 T = insert 0 (Set.range μ) := by
  have hrange : ∀ n : ℕ, μ n ∈ spectrum 𝕜 T := fun n ↦ by
    have hev : Module.End.HasEigenvector (T : Module.End 𝕜 X) (μ n) (f n) :=
      Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hf_eig n), hf_ne n⟩
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
  have hzero : (0 : 𝕜) ∈ spectrum 𝕜 T :=
    (spectrum.isClosed (𝕜 := 𝕜) T).mem_of_tendsto htend (Eventually.of_forall hrange)
  ext ν
  simp only [mem_insert_iff]
  refine ⟨fun hν ↦ ?_, ?_⟩
  · by_cases hν0 : ν = 0
    · exact Or.inl hν0
    · obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_mem_spectrum_of_isCompactOperator hT hν0 hν
      exact Or.inr (honly ν v hν0 hv_ne hv_eig)
  · rintro (rfl | ⟨n, rfl⟩)
    · exact hzero
    · exact hrange n

end CompactPointSpectrum

section SpectralSynthesisDefs

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A bounded linear operator `T : H →L[𝕜] H` on an inner product space over `𝕜` admits spectral
synthesis if every closed `T`-invariant `𝕜`-submodule `A` of `H` coincides with the topological
closure of the `𝕜`-linear span of the nonzero eigenvectors of `T` contained in `A`. -/
def AdmitsSpectralSynthesis (T : H →L[𝕜] H) : Prop :=
  ∀ A : Submodule 𝕜 H, IsClosed (A : Set H) → (∀ x ∈ A, T x ∈ A) →
    (Submodule.span 𝕜 {v : H | v ∈ A ∧ v ≠ 0 ∧ ∃ μ : 𝕜, T v = μ • v}).topologicalClosure = A

variable (𝕜) in
/-- Definitional equation for `ContinuousLinearMap.AdmitsSpectralSynthesis`. -/
theorem admitsSpectralSynthesis_def (T : H →L[𝕜] H) :
    T.AdmitsSpectralSynthesis 𝕜 =
      ∀ A : Submodule 𝕜 H, IsClosed (A : Set H) → (∀ x ∈ A, T x ∈ A) →
        (Submodule.span 𝕜
          {v : H | v ∈ A ∧ v ≠ 0 ∧ ∃ μ : 𝕜, T v = μ • v}).topologicalClosure = A := by rfl

/-- Characterization of `ContinuousLinearMap.AdmitsSpectralSynthesis`. -/
@[simp, grind =]
theorem admitsSpectralSynthesis_iff {T : H →L[𝕜] H} :
    T.AdmitsSpectralSynthesis 𝕜 ↔
      ∀ A : Submodule 𝕜 H, IsClosed (A : Set H) → (∀ x ∈ A, T x ∈ A) →
        (Submodule.span 𝕜
          {v : H | v ∈ A ∧ v ≠ 0 ∧ ∃ μ : 𝕜, T v = μ • v}).topologicalClosure = A := by rfl

/-- Omitting `v = 0` does not change the `𝕜`-linear span of vectors in `A` satisfying
`T v = μ • v` for some `μ : 𝕜`. -/
theorem span_eigenvectors_in_eq (T : H →L[𝕜] H) (A : Submodule 𝕜 H) :
    Submodule.span 𝕜 {v : H | v ∈ A ∧ v ≠ 0 ∧ ∃ μ : 𝕜, T v = μ • v} =
      Submodule.span 𝕜 {v : H | v ∈ A ∧ ∃ μ : 𝕜, T v = μ • v} := by
  refine le_antisymm (Submodule.span_mono fun v hv ↦ ⟨hv.1, hv.2.2⟩) (Submodule.span_le.mpr ?_)
  intro v ⟨hvA, hμ⟩
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨hvA, hv0, hμ⟩

/-- If `T : H →L[𝕜] H` admits spectral synthesis, then the `𝕜`-linear span of all nonzero
eigenvectors of `T` is norm-dense in `H`. -/
theorem AdmitsSpectralSynthesis.topologicalClosure_span_eigenvectors_eq_top {T : H →L[𝕜] H}
    (h : T.AdmitsSpectralSynthesis 𝕜) :
    (Submodule.span 𝕜 {v : H | v ≠ 0 ∧ ∃ μ : 𝕜, T v = μ • v}).topologicalClosure = ⊤ := by
  simpa using h ⊤ isClosed_univ (fun _ _ ↦ trivial)

private lemma sub_smul_pow_apply_eigenvector (T : H →L[𝕜] H) {ν c : 𝕜} {v : H}
    (hv : T v = ν • v) (m : ℕ) :
    (((T - c • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) ^ m) v = ((ν - c) ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
    have h1 : (T - c • (1 : H →L[𝕜] H)) v = (ν - c) • v := by simp [hv, sub_smul]
    change ((ν - c) ^ m) • (T - c • (1 : H →L[𝕜] H)) v = _
    rw [h1, smul_smul, pow_succ]

private lemma sub_smul_restrict_pow_coe {T : H →L[𝕜] H} {A : Submodule 𝕜 H}
    (hA : ∀ x ∈ A, T x ∈ A) (c : 𝕜) (m : ℕ) (w : A) :
    (((((T.restrict hA - c • (1 : A →L[𝕜] A) : A →L[𝕜] A) : A →ₗ[𝕜] A) ^ m) w) : H) =
      (((T - c • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) ^ m) (w : H) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    rfl

end SpectralSynthesisDefs

section MarkusTheorem

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma rieszProjection_mapsTo_closed_invariant {T P : H →L[𝕜] H}
    (hT : IsCompactOperator T) {c : 𝕜} (hc : c ≠ 0) {p₁ : ℕ} (hP : IsIdempotentElem P)
    (hP_stab : ∀ n, p₁ ≤ n →
      P.range = LinearMap.ker (((T - c • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) ^ n) ∧
      P.ker = LinearMap.range (((T - c • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) ^ n))
    {A : Submodule 𝕜 H} (hA_closed : IsClosed (A : Set H)) (hA : ∀ x ∈ A, T x ∈ A) :
    ∀ a ∈ A, P a ∈ A := by
  have : CompleteSpace A := hA_closed.completeSpace_coe
  let T_A : A →L[𝕜] A := T.restrict hA
  have hTA_cpt : IsCompactOperator T_A := hT.restrict hA hA_closed
  obtain ⟨p₂, hp₂, hcompl⟩ := hTA_cpt.exists_stable_ker_range_pow_sub_smul hc
  set m : ℕ := max p₁ p₂
  have hm₁ : p₁ ≤ m := le_max_left p₁ p₂
  have hm₂ : p₂ ≤ m := le_max_right p₁ p₂
  let f_A : A →ₗ[𝕜] A := (T_A - c • (1 : A →L[𝕜] A) : A →L[𝕜] A)
  intro a ha
  have htop : (⟨a, ha⟩ : A) ∈ LinearMap.ker (f_A ^ p₂) ⊔ LinearMap.range (f_A ^ p₂) := by
    rw [hcompl.isCompl.codisjoint.eq_top]; trivial
  obtain ⟨u, huM, w, hwN, huw⟩ := Submodule.mem_sup.mp htop
  rw [← (hp₂ m hm₂).1] at huM
  rw [← (hp₂ m hm₂).2] at hwN
  have hu_range : (u : H) ∈ P.range := by
    rw [(hP_stab m hm₁).1, LinearMap.mem_ker, ← sub_smul_restrict_pow_coe hA c m u]
    exact congrArg Subtype.val (LinearMap.mem_ker.mp huM)
  obtain ⟨u₀, hu₀⟩ := hu_range
  change P u₀ = (u : H) at hu₀
  have hPu : P (u : H) = (u : H) := by
    rw [← hu₀, ← mul_apply_eq_comp, hP.eq]
  obtain ⟨y, rfl⟩ := hwN
  have hw_ker : ((f_A ^ m) y : H) ∈ P.ker := by
    rw [(hP_stab m hm₁).2]
    exact ⟨(y : H), (sub_smul_restrict_pow_coe hA c m y).symm⟩
  have hPw : P ((f_A ^ m) y : H) = 0 := LinearMap.mem_ker.mp hw_ker
  have ha_eq : a = (u : H) + ((f_A ^ m) y : H) := (congrArg Subtype.val huw).symm
  rw [ha_eq, map_add, hPu, hPw, add_zero]
  exact u.property

/-- **Markus's Spectral Synthesis Theorem** (A. S. Markus, *Math. USSR Izv.* 4 (1970), Theorem 4.1):
for a compact injective operator `T : H →L[𝕜] H` on a complete Hilbert space `H` whose nonzero
eigenvectors are exhausted up to scalar multiples by a family `f : ι → H` of nonzero eigenvectors
with pairwise distinct eigenvalues `μ : ι → 𝕜`, `T` admits spectral synthesis over `𝕜` if and only
if `f` is hereditarily complete in `H`. -/
theorem admitsSpectralSynthesis_iff_isHereditarilyComplete {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hker : LinearMap.ker (T : H →ₗ[𝕜] H) = ⊥) {μ : ι → 𝕜}
    {f : ι → H} (hf_ne : ∀ i, f i ≠ 0) (hf_eig : ∀ i, T (f i) = μ i • f i)
    (hμ_inj : Function.Injective μ)
    (hsimple : ∀ (ν : 𝕜) (v : H), v ≠ 0 → T v = ν • v →
      ∃ i : ι, ν = μ i ∧ v ∈ Submodule.span 𝕜 {f i}) :
    T.AdmitsSpectralSynthesis 𝕜 ↔ InnerProductSpace.IsHereditarilyComplete 𝕜 f := by
  have hμ_ne : ∀ i : ι, μ i ≠ 0 := fun i h0 ↦ by
    have hmem : f i ∈ LinearMap.ker (T : H →ₗ[𝕜] H) := by
      rw [LinearMap.mem_ker, coe_coe, hf_eig i, h0, zero_smul]
    rw [hker, Submodule.mem_bot] at hmem
    exact hf_ne i hmem
  have hriesz : ∀ k : ι, ∃ (p₁ : ℕ) (P : H →L[𝕜] H), IsIdempotentElem P ∧
      (∀ n, p₁ ≤ n →
        P.range = LinearMap.ker (((T - μ k • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) ^ n) ∧
        P.ker = LinearMap.range (((T - μ k • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) ^ n)) ∧
      P (f k) = f k ∧ ∀ j : ι, j ≠ k → P (f j) = 0 := fun k ↦ by
    obtain ⟨p₁, P, hP, -, hP_stab⟩ := hT.exists_projection_ker_range_pow_sub_smul (hμ_ne k)
    refine ⟨p₁, P, hP, hP_stab, ?_, fun j hjk ↦ ?_⟩
    · have hfk_range : f k ∈ P.range := by
        rw [(hP_stab (p₁ + 1) (Nat.le_succ p₁)).1, LinearMap.mem_ker,
          sub_smul_pow_apply_eigenvector T (hf_eig k) (p₁ + 1), sub_self,
          zero_pow (Nat.succ_ne_zero p₁), zero_smul]
      obtain ⟨u₀, hu₀⟩ := hfk_range
      change P u₀ = f k at hu₀
      rw [← hu₀, ← mul_apply_eq_comp, hP.eq]
    · have hne : (μ j - μ k) ^ p₁ ≠ 0 := pow_ne_zero p₁ (sub_ne_zero.mpr (hμ_inj.ne hjk))
      have hfj_ker : f j ∈ P.ker := by
        rw [(hP_stab p₁ le_rfl).2]
        refine ⟨((μ j - μ k) ^ p₁)⁻¹ • f j, ?_⟩
        rw [map_smul, sub_smul_pow_apply_eigenvector T (hf_eig j) p₁, inv_smul_smul₀ hne]
      exact LinearMap.mem_ker.mp hfj_ker
  have hmin : InnerProductSpace.IsMinimalFamily 𝕜 f := by
    rw [InnerProductSpace.isMinimalFamily_iff]
    intro k hmem
    obtain ⟨_, P, -, -, hPfk, hPfj⟩ := hriesz k
    have hclosed : IsClosed (P.ker : Set H) := P.isClosed_ker
    have hsub : (Submodule.span 𝕜 (f '' {j : ι | j ≠ k}) : Set H) ⊆ (P.ker : Set H) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      exact LinearMap.mem_ker.mpr (hPfj j hj)
    have hfk0 : P (f k) = 0 := LinearMap.mem_ker.mp (closure_minimal hsub hclosed hmem)
    exact hf_ne k (hPfk.symm.trans hfk0)
  have hadj_eig : ∀ (hf_exact : InnerProductSpace.IsExactFamily 𝕜 f) (k : ι),
      T.adjoint (hf_exact.biorthogonalDual k) =
        star (μ k) • hf_exact.biorthogonalDual k := fun hf_exact k ↦ by
    have hbio := hf_exact.isBiorthogonal_biorthogonalDual
    refine sub_eq_zero.mp (InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
      hf_exact.isCompleteFamily _ fun n ↦ ?_)
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hf_eig n, inner_smul_left,
      inner_smul_right, starRingEnd_apply]
    by_cases hnk : n = k
    · subst hnk; rw [sub_self]
    · rw [hbio.inner_ne hnk, mul_zero, mul_zero, sub_self]
  refine ⟨fun hsyn ↦ ?_, fun hf_hc ↦ ?_⟩
  · have hcomp : InnerProductSpace.IsCompleteFamily 𝕜 f := by
      rw [InnerProductSpace.isCompleteFamily_iff_topologicalClosure_eq_top]
      refine top_unique ?_
      rw [← hsyn.topologicalClosure_span_eigenvectors_eq_top]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro v ⟨hv_ne, ν, hTv⟩
      obtain ⟨i, -, hvi⟩ := hsimple ν v hv_ne hTv
      exact Submodule.span_mono (singleton_subset_iff.mpr (mem_range_self i)) hvi
    have hf_exact : InnerProductSpace.IsExactFamily 𝕜 f :=
      InnerProductSpace.isExactFamily_iff.mpr ⟨hcomp, hmin⟩
    have hbio := hf_exact.isBiorthogonal_biorthogonalDual
    rw [hf_exact.isHereditarilyComplete_iff_forall_inner_eq_zero]
    intro N₁ z hz₁ hz₂
    set G₂ : Submodule 𝕜 H := Submodule.span 𝕜 (hf_exact.biorthogonalDual '' N₁ᶜ)
    set A : Submodule 𝕜 H := G₂ᗮ
    have hA_inv : ∀ x ∈ A, T x ∈ A := fun x hx ↦ by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
      rintro _ ⟨j, hj, rfl⟩
      have hgx : ⟪hf_exact.biorthogonalDual j, x⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal G₂ x).mp hx _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj_eig hf_exact j, inner_smul_left, hgx,
        mul_zero]
    have hA_eq := hsyn A (Submodule.isClosed_orthogonal G₂) hA_inv
    set V₁ : Submodule 𝕜 H := (Submodule.span 𝕜 (f '' N₁)).topologicalClosure
    have hA_le_V₁ : A ≤ V₁ := by
      rw [← hA_eq]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro v ⟨hvA, hv_ne, ν, hTv⟩
      obtain ⟨i, -, hvi⟩ := hsimple ν v hv_ne hTv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvi
      have hc : c ≠ 0 := fun hc0 ↦ hv_ne (by simp [hc0])
      have hiN₁ : i ∈ N₁ := by
        by_contra hi
        have hgi : hf_exact.biorthogonalDual i ∈ G₂ := Submodule.subset_span ⟨i, hi, rfl⟩
        have h0 : ⟪hf_exact.biorthogonalDual i, c • f i⟫_𝕜 = 0 :=
          (Submodule.mem_orthogonal G₂ (c • f i)).mp hvA _ hgi
        rw [inner_smul_right, hbio.symm.inner_self, mul_one] at h0
        exact hc h0
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, hiN₁, rfl⟩)
    have hz_A : z ∈ A := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
      rintro _ ⟨j, hj, rfl⟩
      exact hz₂ j hj
    have hz_orth : z ∈ V₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hclosed : IsClosed {u : H | ⟪u, z⟫_𝕜 = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (Submodule.span 𝕜 (f '' N₁) : Set H) ⊆ {u : H | ⟪u, z⟫_𝕜 = 0} := by
        intro u hu
        change ⟪u, z⟫_𝕜 = 0
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
        rintro _ ⟨i, hi, rfl⟩
        exact hz₁ i hi
      exact closure_minimal hsub hclosed hy
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal V₁ z).mp hz_orth z (hA_le_V₁ hz_A))
  · have hf_exact : InnerProductSpace.IsExactFamily 𝕜 f := hf_hc.isExactFamily
    let g : ι → H := hf_exact.biorthogonalDual
    have hbio := hf_exact.isBiorthogonal_biorthogonalDual
    rw [admitsSpectralSynthesis_iff]
    intro A hA_closed hA_inv
    have horth_outside : ∀ k : ι, f k ∉ A → ∀ a ∈ A, ⟪g k, a⟫_𝕜 = 0 := fun k hfk a ha ↦ by
      obtain ⟨p₁, P, hP, hP_stab, hPfk, hPfj⟩ := hriesz k
      let R : H →L[𝕜] H := (innerSL 𝕜 (g k)).smulRight (f k)
      have hPR_eq : P = R := by
        have hker_top : (P - R).ker = ⊤ := by
          refine top_unique ?_
          rw [← InnerProductSpace.isCompleteFamily_iff_topologicalClosure_eq_top.mp
            hf_exact.isCompleteFamily]
          calc (Submodule.span 𝕜 (Set.range f)).topologicalClosure
              ≤ (P - R).ker.topologicalClosure := Submodule.topologicalClosure_mono
                  (Submodule.span_le.mpr ?_)
            _ = (P - R).ker := (P - R).isClosed_ker.submodule_topologicalClosure_eq
          rintro _ ⟨j, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, sub_apply, sub_eq_zero]
          change P (f j) = ⟪g k, f j⟫_𝕜 • f k
          by_cases hjk : j = k
          · subst hjk
            rw [hPfk, hbio.symm.inner_self, one_smul]
          · rw [hPfj j hjk, hbio.symm.inner_ne (Ne.symm hjk), zero_smul]
        ext x
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker_top.symm ▸ trivial : x ∈ (P - R).ker))
      have hPa_mem : R a ∈ A :=
        hPR_eq ▸ rieszProjection_mapsTo_closed_invariant hT (hμ_ne k) hP hP_stab hA_closed
          hA_inv a ha
      change ⟪g k, a⟫_𝕜 • f k ∈ A at hPa_mem
      by_contra hne
      exact hfk ((inv_smul_smul₀ hne (f k)) ▸ A.smul_mem (⟪g k, a⟫_𝕜)⁻¹ hPa_mem)
    set S_A : Set H := {v : H | v ∈ A ∧ v ≠ 0 ∧ ∃ ν : 𝕜, T v = ν • v}
    set E_A : Submodule 𝕜 H := (Submodule.span 𝕜 S_A).topologicalClosure
    have hEA_le : E_A ≤ A := by
      calc E_A ≤ A.topologicalClosure :=
            Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ hv ↦ hv.1)
        _ = A := hA_closed.submodule_topologicalClosure_eq
    refine le_antisymm hEA_le fun a ha ↦ ?_
    have : CompleteSpace E_A := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    set z : H := a - E_A.starProjection a
    have hz_orth : z ∈ E_Aᗮ := E_A.sub_starProjection_mem_orthogonal a
    have hz_A : z ∈ A := A.sub_mem ha (hEA_le (E_A.starProjection_apply_mem a))
    have hz0 : z = 0 := by
      refine (hf_exact.isHereditarilyComplete_iff_forall_inner_eq_zero.mp hf_hc)
        {k : ι | f k ∈ A} z (fun k hk ↦ ?_) (fun k hk ↦ horth_outside k hk z hz_A)
      exact (Submodule.mem_orthogonal E_A z).mp hz_orth (f k)
        (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨hk, hf_ne k, μ k, hf_eig k⟩))
    exact sub_eq_zero.mp hz0 ▸ E_A.starProjection_apply_mem a

end MarkusTheorem

/-! ### Two-dimensional positive and negative benchmarks -/

section Fin2Benchmarks

/-- Positive benchmark on `EuclideanSpace ℝ (Fin 2)`: for nonzero distinct `a, b : ℝ`, the
diagonal operator `diagOpFin2 a b` satisfies all hypotheses of Markus's theorem with respect to
the standard orthonormal basis and admits spectral synthesis over `ℝ`. -/
theorem admitsSpectralSynthesis_diagOpFin2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (diagOpFin2 a b).AdmitsSpectralSynthesis ℝ := by
  let e : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  have hker : LinearMap.ker
      ((diagOpFin2 a b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, coe_coe] at hx
    have hx0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hx
    have hx1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hx
    simp only [diagOpFin2_apply, PiLp.zero_apply] at hx0 hx1
    norm_num at hx0 hx1
    ext i
    fin_cases i
    · exact hx0.resolve_left ha
    · exact hx1.resolve_left hb
  have he_ne : ∀ i : Fin 2, e i ≠ 0 := fun i ↦ e.orthonormal.ne_zero i
  have he_eig : ∀ i : Fin 2, diagOpFin2 a b (e i) = μ i • e i := fun i ↦ by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [e, μ, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl
  have hsimple : ∀ (ν : ℝ) (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → diagOpFin2 a b v = ν • v →
      ∃ i : Fin 2, ν = μ i ∧ v ∈ Submodule.span ℝ {e i} := by
    intro ν v hv_ne hTv
    have hv0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hTv
    have hv1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hTv
    simp only [diagOpFin2_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
    norm_num at hv0 hv1
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
      have hνb : ν = b := (hv1.resolve_right h1).symm
      refine ⟨1, by simp [μ, hνb], Submodule.mem_span_singleton.mpr ⟨v 1, ?_⟩⟩
      ext i
      fin_cases i <;> simp [e, h0, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · have hνa : ν = a := (hv0.resolve_right h0).symm
      have hv1_zero : v 1 = 0 := hv1.resolve_left (hνa ▸ hab.symm)
      refine ⟨0, by simp [μ, hνa], Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩⟩
      ext i
      fin_cases i <;> simp [e, hv1_zero, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  exact (admitsSpectralSynthesis_iff_isHereditarilyComplete (isCompactOperator_diagOpFin2 a b)
    hker he_ne he_eig hμ_inj hsimple).mpr e.isHereditarilyComplete

/-- Negative benchmark on `EuclideanSpace ℝ (Fin 2)`: for every `μ : ℝ`, the `2 × 2` Jordan block
`jordanOpFin2 μ` fails to admit spectral synthesis over `ℝ`. -/
theorem not_admitsSpectralSynthesis_jordanOpFin2 (μ : ℝ) :
    ¬ (jordanOpFin2 μ).AdmitsSpectralSynthesis ℝ := by
  intro hsyn
  have htop := hsyn.topologicalClosure_span_eigenvectors_eq_top
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 1
  have hsub : {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0 ∧ ∃ ν : ℝ, jordanOpFin2 μ v = ν • v} ⊆
      (π₁.ker : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro v ⟨-, ν, hJv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe]
    change v 1 = 0
    have hv0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hJv
    have hv1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hJv
    simp only [jordanOpFin2_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
    norm_num at hv0 hv1
    by_contra h1
    have hμν : μ = ν := hv1.resolve_right h1
    rw [hμν] at hv0
    exact h1 (by linarith)
  have hle : (Submodule.span ℝ
      {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0 ∧ ∃ ν : ℝ, jordanOpFin2 μ v = ν • v}
        ).topologicalClosure ≤ π₁.ker := by
    calc _ ≤ π₁.ker.topologicalClosure :=
          Submodule.topologicalClosure_mono (Submodule.span_le.mpr hsub)
      _ = π₁.ker := π₁.isClosed_ker.submodule_topologicalClosure_eq
  rw [htop] at hle
  have he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ π₁.ker :=
    hle (Submodule.mem_top : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ ⊤)
  rw [LinearMap.mem_ker, coe_coe] at he₁
  simp [π₁, EuclideanSpace.single] at he₁

/-- Positive and negative spectral synthesis witnesses on `EuclideanSpace ℂ (Fin 2)`: the complex
diagonal operator `(z₀, z₁) ↦ (z₀, 2 z₁)` admits spectral synthesis over `ℂ`, whereas the complex
Jordan block `(z₀, z₁) ↦ (z₀ + z₁, z₁)` does not admit spectral synthesis over `ℂ`. -/
theorem exists_admitsSpectralSynthesis_and_not_admitsSpectralSynthesis_euclideanFinTwo :
    ∃ D J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      D.AdmitsSpectralSynthesis ℂ ∧ ¬ J.AdmitsSpectralSynthesis ℂ := by
  let π₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℂ) 0
  let π₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℂ) 1
  let e : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    π₀.smulRight (e 0) + ((2 : ℂ) • π₁).smulRight (e 1)
  let J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + π₁.smulRight (e 0)
  refine ⟨D, J, ?_, ?_⟩
  · let μ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 2
    have hDcpt : IsCompactOperator D :=
      (isCompactOperator_id (E := EuclideanSpace ℂ (Fin 2))).clm_comp D
    have hD_apply : ∀ (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
        D x i = if i = 0 then x 0 else 2 * x 1 := fun x i ↦ by
      fin_cases i <;> simp [D, π₀, π₁, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hker : LinearMap.ker
        (D : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, coe_coe] at hx
      have hx0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hx
      have hx1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hx
      simp only [hD_apply, PiLp.zero_apply] at hx0 hx1
      norm_num at hx0 hx1
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
    have he_ne : ∀ i : Fin 2, e i ≠ 0 := fun i ↦ e.orthonormal.ne_zero i
    have he_eig : ∀ i : Fin 2, D (e i) = μ i • e i := fun i ↦ by
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [hD_apply, e, μ, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hμ_inj : Function.Injective μ := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · norm_num [μ] at hij
      · norm_num [μ] at hij
      · rfl
    have hsimple : ∀ (ν : ℂ) (v : EuclideanSpace ℂ (Fin 2)), v ≠ 0 → D v = ν • v →
        ∃ i : Fin 2, ν = μ i ∧ v ∈ Submodule.span ℂ {e i} := by
      intro ν v hv_ne hDv
      have hv0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hDv
      have hv1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hDv
      simp only [hD_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
      norm_num at hv0 hv1
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
        have hν2 : ν = 2 := (hv1.resolve_right h1).symm
        refine ⟨1, by simp [μ, hν2], Submodule.mem_span_singleton.mpr ⟨v 1, ?_⟩⟩
        ext i
        fin_cases i <;> simp [e, h0, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · have hν1 : ν = 1 := mul_right_cancel₀ h0 (by simpa using hv0.symm)
        have hv1_zero : v 1 = 0 := hv1.resolve_left (by rw [hν1]; norm_num)
        refine ⟨0, by simp [μ, hν1], Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩⟩
        ext i
        fin_cases i <;> simp [e, hv1_zero, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    exact (admitsSpectralSynthesis_iff_isHereditarilyComplete hDcpt hker he_ne he_eig hμ_inj
      hsimple).mpr e.isHereditarilyComplete
  · intro hsyn
    have htop := hsyn.topologicalClosure_span_eigenvectors_eq_top
    have hJ_apply : ∀ (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
        J x i = if i = 0 then x 0 + x 1 else x 1 := fun x i ↦ by
      fin_cases i <;> simp [J, π₁, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hsub : {v : EuclideanSpace ℂ (Fin 2) | v ≠ 0 ∧ ∃ ν : ℂ, J v = ν • v} ⊆
        (π₁.ker : Set (EuclideanSpace ℂ (Fin 2))) := by
      rintro v ⟨-, ν, hJv⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe]
      change v 1 = 0
      have hv0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hJv
      have hv1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hJv
      simp only [hJ_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
      norm_num at hv0 hv1
      by_contra h1
      have hν1 : ν = 1 := mul_right_cancel₀ h1 (by simpa using hv1.symm)
      rw [hν1, one_mul] at hv0
      exact h1 (by linear_combination hv0)
    have hle : (Submodule.span ℂ
        {v : EuclideanSpace ℂ (Fin 2) | v ≠ 0 ∧ ∃ ν : ℂ, J v = ν • v}).topologicalClosure ≤
          π₁.ker := by
      calc _ ≤ π₁.ker.topologicalClosure :=
            Submodule.topologicalClosure_mono (Submodule.span_le.mpr hsub)
        _ = π₁.ker := π₁.isClosed_ker.submodule_topologicalClosure_eq
    rw [htop] at hle
    have he₁ : e 1 ∈ π₁.ker := hle (Submodule.mem_top : e 1 ∈ ⊤)
    rw [LinearMap.mem_ker, coe_coe] at he₁
    simp [π₁, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single] at he₁

end Fin2Benchmarks

end ContinuousLinearMap
