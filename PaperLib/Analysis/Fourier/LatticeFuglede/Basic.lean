module

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.TranslationalTiling.UniformDensity
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Exponential Orthogonal Bases, Spectrum-as-Tiling, and Bounded Fuglede Conjecture

Foundational $L^2(\Omega)$ theory of orthogonal exponential systems, translational tiling at
level $1$, spectrum-as-tiling duality, uniform density of spectra, and the bounded-domain
formulation of Fuglede's conjecture on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Exponential orthogonality, orthogonal bases, and bounded Fuglede conjecture**:
   `MeasureTheory.IsExponentialOrthogonal`, `MeasureTheory.IsExponentialOrthogonalBasis`, and
   `MeasureTheory.FugledeConjectureBounded` (pure `Prop` predicate citing Fuglede 1974 and
   Kolountzakis 2025, implied by `MeasureTheory.FugledeConjecture` and holding unconditionally for
   $d = 0$).
2. **Level-$1$ indicator tiling equivalence**:
   `MeasureTheory.tilesAtLevelAE_indicator_iff_ae_unique` and
   `MeasureTheory.isTranslationalTile_iff_exists_tilesAtLevelAE_indicator`.
3. **Fourier zero-set bridge, uniform discreteness, countability, and invariances**:
   `MeasureTheory.isExponentialOrthogonal_iff_fourier_sub_eq_zero`,
   `MeasureTheory.isExponentialOrthogonal_iff_sub_mem_zeros`,
   `MeasureTheory.IsExponentialOrthogonal.isUniformlyDiscrete`,
   `MeasureTheory.IsExponentialOrthogonal.countable`, translation invariance of spectra and
   domains, and equivalence with `MeasureTheory.IsSpectralPair` and `MeasureTheory.IsSpectralSet`.
4. **Bessel, Parseval, spectrum-as-tiling, and uniform density**:
   `MeasureTheory.tsum_norm_inner_expBasisLp_sq_le`,
   `MeasureTheory.parseval_expBasisLp_iff_dense_span`,
   `MeasureTheory.isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier`,
   `MeasureTheory.isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier`,
   `MeasureTheory.integrable_norm_fourier_indicator_sq`,
   `MeasureTheory.integral_norm_fourier_indicator_sq`,
   `MeasureTheory.hasUniformDensity_of_isExponentialOrthogonalBasis`,
   `MeasureTheory.fugledeConjecture_iff_tilesAtLevelAE_fourier`, and
   `MeasureTheory.fugledeConjectureBounded_iff_tilesAtLevelAE_fourier`.
5. **Positive and negative witnesses**: `centeredCube 2` with `Set.range zLatticeVec`, empty
   domain/spectrum witnesses, non-orthogonal pair on `centeredCube 2`, incomplete singleton
   orthogonal family on `centeredCube 2`, and non-tiling/non-spectral domain in $\mathbb{R}^2$.

## Main declarations

* `MeasureTheory.IsExponentialOrthogonal`, `MeasureTheory.isExponentialOrthogonal_def`,
  `MeasureTheory.isExponentialOrthogonal_iff`, `MeasureTheory.IsExponentialOrthogonalBasis`,
  `MeasureTheory.isExponentialOrthogonalBasis_def`,
  `MeasureTheory.isExponentialOrthogonalBasis_iff`, `MeasureTheory.FugledeConjectureBounded`,
  `MeasureTheory.fugledeConjectureBounded_def`, `MeasureTheory.fugledeConjectureBounded_iff`,
  `MeasureTheory.FugledeConjecture.fugledeConjectureBounded`,
  `MeasureTheory.fugledeConjectureBounded_zero`
* `MeasureTheory.tilesAtLevel_indicator_iff_unique`,
  `MeasureTheory.tilesAtLevelAE_indicator_iff_ae_unique`,
  `MeasureTheory.isTranslationalTile_iff_exists_tilesAtLevelAE_indicator`
* `MeasureTheory.fourier_indicator_eq_fourierMeasure`,
  `MeasureTheory.inner_expBasisLp_eq_fourier_indicator`,
  `MeasureTheory.isExponentialOrthogonal_iff_fourier_sub_eq_zero`,
  `MeasureTheory.isExponentialOrthogonal_iff_sub_mem_zeros`,
  `MeasureTheory.IsExponentialOrthogonal.isUniformlyDiscrete`,
  `MeasureTheory.IsExponentialOrthogonal.countable`,
  `MeasureTheory.IsExponentialOrthogonal.vadd_right`,
  `MeasureTheory.isExponentialOrthogonal_vadd_right_iff`,
  `MeasureTheory.IsExponentialOrthogonal.vadd_domain`,
  `MeasureTheory.isExponentialOrthogonal_vadd_domain_iff`
* `MeasureTheory.summable_norm_inner_expBasisLp_sq`,
  `MeasureTheory.tsum_norm_inner_expBasisLp_sq_le`,
  `MeasureTheory.parseval_expBasisLp_iff_dense_span`,
  `MeasureTheory.isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier`,
  `MeasureTheory.isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier`,
  `MeasureTheory.isExponentialOrthogonalBasis_iff_isSpectralPair_neg`,
  `MeasureTheory.isExponentialOrthogonalBasis_iff_isSpectralPair`,
  `MeasureTheory.exists_isExponentialOrthogonalBasis_iff_isSpectralSet`,
  `MeasureTheory.IsExponentialOrthogonalBasis.vadd_right`,
  `MeasureTheory.isExponentialOrthogonalBasis_vadd_right_iff`,
  `MeasureTheory.IsExponentialOrthogonalBasis.vadd_domain`,
  `MeasureTheory.isExponentialOrthogonalBasis_vadd_domain_iff`,
  `MeasureTheory.integrable_norm_fourier_indicator_sq`,
  `MeasureTheory.integral_norm_fourier_indicator_sq`,
  `MeasureTheory.hasUniformDensity_of_isExponentialOrthogonalBasis`,
  `MeasureTheory.fugledeConjecture_iff_tilesAtLevelAE_fourier`,
  `MeasureTheory.fugledeConjectureBounded_iff_tilesAtLevelAE_fourier`
* `MeasureTheory.isExponentialOrthogonalBasis_centeredCube`,
  `MeasureTheory.isExponentialOrthogonalBasis_centeredCube_finTwo`,
  `MeasureTheory.tilesAtLevel_fourier_centeredCube_finTwo`,
  `MeasureTheory.not_isExponentialOrthogonalBasis_empty`,
  `MeasureTheory.not_isExponentialOrthogonalBasis_empty_spectrum`,
  `MeasureTheory.not_isExponentialOrthogonal_centeredCube_half_single_finTwo`,
  `MeasureTheory.not_isExponentialOrthogonalBasis_centeredCube_singleton_zero_finTwo`,
  `MeasureTheory.exists_not_isTranslationalTile_and_not_isExponentialOrthogonalBasis_finTwo`

## References

* Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials*,
  arXiv:2509.05782 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function Metric Set
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Exponential orthogonality, orthogonal bases, and bounded Fuglede conjecture -/

section Defs

variable {d : ℕ}

/-- A frequency set $\Lambda \subseteq \mathbb{R}^d$ is **exponentially orthogonal** on $\Omega$
if $\mathrm{vol}(\Omega) < \infty$ and $\{e_\lambda^+ : \lambda \in \Lambda\}$ is pairwise
orthogonal in $L^2(\Omega)$. -/
def IsExponentialOrthogonal (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ hΩ : volume Ω ≠ ⊤, Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0

lemma isExponentialOrthogonal_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonal Ω Λ =
      (∃ hΩ : volume Ω ≠ ⊤,
        Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0) := rfl

@[grind =] lemma isExponentialOrthogonal_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonal Ω Λ ↔
      ∃ hΩ : volume Ω ≠ ⊤,
        Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0 := Iff.rfl

section ExpOrthogonalAPI

variable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}

lemma IsExponentialOrthogonal.volume_ne_top (h : IsExponentialOrthogonal Ω Λ) :
    volume Ω ≠ ⊤ := h.1

lemma IsExponentialOrthogonal.volume_lt_top (h : IsExponentialOrthogonal Ω Λ) :
    volume Ω < ⊤ := lt_top_iff_ne_top.mpr h.1

lemma IsExponentialOrthogonal.pairwise (h : IsExponentialOrthogonal Ω Λ) (hΩ : volume Ω ≠ ⊤) :
    Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0 := h.2

lemma isExponentialOrthogonal_iff_of_ne_top (hΩ : volume Ω ≠ ⊤) :
    IsExponentialOrthogonal Ω Λ ↔
      Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hΩ, h⟩⟩

/-- Every subset of an exponentially orthogonal frequency set is exponentially orthogonal. -/
theorem IsExponentialOrthogonal.mono {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Λ₁ ⊆ Λ₂)
    (h : IsExponentialOrthogonal Ω Λ₂) : IsExponentialOrthogonal Ω Λ₁ :=
  ⟨h.1, fun a b hab ↦ h.2 (i := ⟨a.val, hsub a.property⟩) (j := ⟨b.val, hsub b.property⟩)
    fun heq ↦ hab (Subtype.ext (congrArg (fun x : Λ₂ ↦ x.val) heq))⟩

/-- The empty frequency set is exponentially orthogonal on any finite-measure domain. -/
@[simp] theorem isExponentialOrthogonal_empty {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) : IsExponentialOrthogonal Ω ∅ :=
  ⟨hΩ, Subsingleton.pairwise⟩

/-- Any singleton frequency set is exponentially orthogonal on any finite-measure domain. -/
@[simp] theorem isExponentialOrthogonal_singleton {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (ξ : EuclideanSpace ℝ (Fin d)) : IsExponentialOrthogonal Ω {ξ} :=
  ⟨hΩ, Subsingleton.pairwise⟩

/-- Exponential orthogonality is invariant under modifying $\Omega$ on a Lebesgue null set. -/
theorem IsExponentialOrthogonal.congr_ae {Ω₁ Ω₂ Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonal Ω₁ Λ) (hae : Ω₁ =ᵐ[volume] Ω₂) :
    IsExponentialOrthogonal Ω₂ Λ := by
  have hvol : volume Ω₂ = volume Ω₁ := (measure_congr hae).symm
  have hΩ₂ : volume Ω₂ ≠ ⊤ := hvol ▸ h.1
  refine ⟨hΩ₂, fun a b hab ↦ ?_⟩
  change ⟪expBasisLp Ω₂ hΩ₂ a.val, expBasisLp Ω₂ hΩ₂ b.val⟫_ℂ = 0
  have h0 : ⟪expBasisLp Ω₁ h.1 a.val, expBasisLp Ω₁ h.1 b.val⟫_ℂ = 0 := h.2 hab
  rw [inner_expBasisLp_eq_integral, ← setIntegral_congr_set hae, ← inner_expBasisLp_eq_integral]
  exact h0

/-- Two sets coinciding almost everywhere have the same exponentially orthogonal frequency sets. -/
theorem isExponentialOrthogonal_congr_ae {Ω₁ Ω₂ Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hae : Ω₁ =ᵐ[volume] Ω₂) :
    IsExponentialOrthogonal Ω₁ Λ ↔ IsExponentialOrthogonal Ω₂ Λ :=
  ⟨fun h ↦ h.congr_ae hae, fun h ↦ h.congr_ae hae.symm⟩

end ExpOrthogonalAPI

/-- A frequency set $\Lambda \subseteq \mathbb{R}^d$ forms an **exponential orthogonal basis** on
a measurable set $\Omega$ of positive finite volume if $\{e_\lambda^+ : \lambda \in \Lambda\}$ is
pairwise orthogonal and spans a dense subspace of $L^2(\Omega)$. -/
def IsExponentialOrthogonalBasis (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ ∃ hΩ : volume Ω < ⊤,
    Pairwise (fun a b : Λ ↦ ⟪expBasisLp Ω hΩ.ne a.val, expBasisLp Ω hΩ.ne b.val⟫_ℂ = 0) ∧
      (Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hΩ.ne l.val)).topologicalClosure = ⊤

lemma isExponentialOrthogonalBasis_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonalBasis Ω Λ =
      (MeasurableSet Ω ∧ 0 < volume Ω ∧ ∃ hΩ : volume Ω < ⊤,
        Pairwise (fun a b : Λ ↦ ⟪expBasisLp Ω hΩ.ne a.val, expBasisLp Ω hΩ.ne b.val⟫_ℂ = 0) ∧
          (Submodule.span ℂ
            (Set.range fun l : Λ ↦ expBasisLp Ω hΩ.ne l.val)).topologicalClosure = ⊤) := rfl

@[grind =] lemma isExponentialOrthogonalBasis_iff
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ ∃ hΩ : volume Ω < ⊤,
        Pairwise (fun a b : Λ ↦ ⟪expBasisLp Ω hΩ.ne a.val, expBasisLp Ω hΩ.ne b.val⟫_ℂ = 0) ∧
          (Submodule.span ℂ
            (Set.range fun l : Λ ↦ expBasisLp Ω hΩ.ne l.val)).topologicalClosure = ⊤ := Iff.rfl

section ExpOrthogonalBasisAPI

variable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}

lemma IsExponentialOrthogonalBasis.measurableSet (h : IsExponentialOrthogonalBasis Ω Λ) :
    MeasurableSet Ω := h.1

lemma IsExponentialOrthogonalBasis.volume_pos (h : IsExponentialOrthogonalBasis Ω Λ) :
    0 < volume Ω := h.2.1

lemma IsExponentialOrthogonalBasis.volume_lt_top (h : IsExponentialOrthogonalBasis Ω Λ) :
    volume Ω < ⊤ := h.2.2.1

lemma IsExponentialOrthogonalBasis.volume_ne_top (h : IsExponentialOrthogonalBasis Ω Λ) :
    volume Ω ≠ ⊤ := h.2.2.1.ne

lemma IsExponentialOrthogonalBasis.isExponentialOrthogonal
    (h : IsExponentialOrthogonalBasis Ω Λ) : IsExponentialOrthogonal Ω Λ :=
  ⟨h.volume_ne_top, h.2.2.2.1⟩

lemma IsExponentialOrthogonalBasis.pairwise (h : IsExponentialOrthogonalBasis Ω Λ)
    (hΩ : volume Ω ≠ ⊤) :
    Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0 := h.2.2.2.1

lemma IsExponentialOrthogonalBasis.dense_span (h : IsExponentialOrthogonalBasis Ω Λ)
    (hΩ : volume Ω ≠ ⊤) :
    (Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hΩ l.val)).topologicalClosure = ⊤ :=
  h.2.2.2.2

/-- The empty set does not admit any exponential orthogonal basis. -/
@[simp] theorem not_isExponentialOrthogonalBasis_empty (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsExponentialOrthogonalBasis (∅ : Set (EuclideanSpace ℝ (Fin d))) Λ := fun h ↦ by
  have hpos := h.volume_pos
  simp at hpos

end ExpOrthogonalBasisAPI

end Defs

section BoundedConjecture

/-- **Fuglede's conjecture for bounded domains** in dimension $d$: every bounded measurable set
$\Omega \subseteq \mathbb{R}^d$ of positive Lebesgue measure tiles $\mathbb{R}^d$ by translations
if and only if $L^2(\Omega)$ admits an orthogonal basis of exponentials.

Stated strictly as a canonical `Prop` under standard Lean axioms following Fuglede (1974,
*Commuting self-adjoint partial differential operators and a group theoretic problem*,
J. Funct. Anal. **16**, 101–121). Known to fail in both directions for $d \ge 3$ and
open for $d \in \{1, 2\}$. -/
def FugledeConjectureBounded (d : ℕ) : Prop :=
  ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
      (IsTranslationalTile Ω ↔ ∃ Λ, IsExponentialOrthogonalBasis Ω Λ)

lemma fugledeConjectureBounded_def (d : ℕ) :
    FugledeConjectureBounded d = (∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
        (IsTranslationalTile Ω ↔ ∃ Λ, IsExponentialOrthogonalBasis Ω Λ)) := rfl

@[grind =] lemma fugledeConjectureBounded_iff {d : ℕ} :
    FugledeConjectureBounded d ↔ ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
        (IsTranslationalTile Ω ↔ ∃ Λ, IsExponentialOrthogonalBasis Ω Λ) := Iff.rfl

end BoundedConjecture

/-! ### 2. Tiling-level characterization of translational tiling -/

section IndicatorTiling

variable {d : ℕ}

private lemma summable_indicator_one_eq_one_iff_existsUnique
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    (Summable (fun t : T ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (ξ - t.val)) ∧
      (∑' t : T, Ω.indicator (fun _ ↦ (1 : ℝ)) (ξ - t.val)) = 1) ↔
      ∃! t, t ∈ T ∧ ξ ∈ t +ᵥ Ω := by
  classical
  let f : T → ℝ := fun t ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (ξ - t.val)
  have hf_mem : ∀ t : T, f t = if ξ ∈ t.val +ᵥ Ω then 1 else 0 := fun t ↦ by
    simp only [f, Set.indicator, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  constructor
  · rintro ⟨hsumm, hsum⟩
    have hex : ∃ t₀ : T, ξ ∈ t₀.val +ᵥ Ω := by
      by_contra hno
      push Not at hno
      have hf0 : ∀ t : T, Ω.indicator (fun _ ↦ (1 : ℝ)) (ξ - t.val) = 0 := fun t ↦ by
        change f t = 0; simp [hf_mem t, hno t]
      simp [hf0] at hsum
    obtain ⟨t₀, ht₀⟩ := hex
    refine ⟨t₀.val, ⟨t₀.property, ht₀⟩, fun t₁ ⟨ht₁T, ht₁⟩ ↦ ?_⟩
    by_contra hne
    let a : T := ⟨t₁, ht₁T⟩
    have hat₀ : a ≠ t₀ := fun h ↦ hne (congrArg Subtype.val h)
    have hle : ∑ t ∈ ({a, t₀} : Finset T), f t ≤ ∑' t : T, f t :=
      hsumm.sum_le_tsum {a, t₀} fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have ha1 : f a = 1 := by simp [a, hf_mem a, ht₁]
    have ht01 : f t₀ = 1 := by simp [hf_mem t₀, ht₀]
    rw [Finset.sum_pair hat₀, ha1, ht01] at hle
    change (1 : ℝ) + 1 ≤ ∑' t : T, Ω.indicator (fun _ ↦ (1 : ℝ)) (ξ - t.val) at hle
    linarith
  · rintro ⟨t₀, ⟨ht₀T, ht₀⟩, huniq⟩
    let s₀ : T := ⟨t₀, ht₀T⟩
    have hf_ite : (fun t : T ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (ξ - t.val)) =
        fun t : T ↦ if t = s₀ then (1 : ℝ) else 0 := funext fun t ↦ by
      change f t = _
      rw [hf_mem t]
      by_cases heq : t = s₀
      · subst heq; simp [s₀, ht₀]
      · have hnot : ξ ∉ t.val +ᵥ Ω := fun hmem ↦ heq (Subtype.ext (huniq t.val ⟨t.property, hmem⟩))
        simp [heq, hnot]
    rw [hf_ite]
    have hhas : HasSum (fun t : T ↦ if t = s₀ then (1 : ℝ) else 0) 1 := hasSum_ite_eq s₀ (1 : ℝ)
    exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- Pointwise level-`1` tiling of `Ω.indicator 1` along `T` means every point of `ℝ^d` is covered
by a unique translate `t +ᵥ Ω` (`t ∈ T`). -/
theorem tilesAtLevel_indicator_iff_unique (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    TilesAtLevel (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω := by
  simp only [tilesAtLevel_iff, summable_indicator_one_eq_one_iff_existsUnique]

/-- Almost-everywhere level-`1` tiling of `Ω.indicator 1` along `T` means almost every point of
`ℝ^d` is covered by a unique translate `t +ᵥ Ω` (`t ∈ T`). -/
theorem tilesAtLevelAE_indicator_iff_ae_unique (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 ↔
      ∀ᵐ x ∂volume, ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω := by
  rw [tilesAtLevelAE_iff]
  exact eventually_congr (ae_of_all volume fun ξ ↦
    summable_indicator_one_eq_one_iff_existsUnique Ω T ξ)

/-- A set $\Omega \subseteq \mathbb{R}^d$ is a translational tile if and only if it is measurable
of positive finite measure and $\mathbf{1}_\Omega$ tiles $\mathbb{R}^d$ almost everywhere at
level $1$ along a countable translation set $T$. -/
theorem isTranslationalTile_iff_exists_tilesAtLevelAE_indicator
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        ∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
          TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 := by
  constructor
  · intro h
    obtain ⟨hmeas, hpos, hfin, T, hT, hdisj, hcov⟩ := isTranslationalTile_iff.mp h
    refine ⟨hmeas, hpos, hfin, T, hT, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mpr ?_⟩
    rw [ae_iff]
    let Over := ⋃ t₁ ∈ T, ⋃ t₂ ∈ T, ⋃ (_ : t₁ ≠ t₂), (t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)
    have hOver : volume Over = 0 := (measure_biUnion_null_iff hT).mpr fun t₁ ht₁ ↦
      (measure_biUnion_null_iff hT).mpr fun t₂ ht₂ ↦
        measure_iUnion_null fun hne ↦ hdisj t₁ ht₁ t₂ ht₂ hne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hcov hOver)
    by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
    · right
      obtain ⟨t₁, ht₁, hxt₁⟩ := Set.mem_iUnion₂.mp hmem
      by_contra hnot
      apply hx
      refine ⟨t₁, ⟨ht₁, hxt₁⟩, fun t₂ ⟨ht₂, hxt₂⟩ ↦ ?_⟩
      by_contra hne
      exact hnot (Set.mem_iUnion₂.mpr ⟨t₂, ht₂, Set.mem_iUnion₂.mpr ⟨t₁, ht₁,
        Set.mem_iUnion.mpr ⟨hne, hxt₂, hxt₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ x, hmem⟩
  · rintro ⟨hmeas, hpos, hfin, T, _, htile⟩
    exact isTranslationalTile_iff_exists_ae_unique.mpr
      ⟨hmeas, hpos, hfin, T, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mp htile⟩

end IndicatorTiling

/-! ### 3. Fourier zero-set bridge, discreteness, countability, and invariances -/

section FourierBridge

variable {d : ℕ}

/-- For a measurable set `Ω`, the Fourier transform `𝓕 (Ω.indicator 1)` agrees with the measure
Fourier transform `fourierMeasure (volume.restrict Ω)`. -/
theorem fourier_indicator_eq_fourierMeasure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ = fourierMeasure (volume.restrict Ω) ξ := by
  rw [Real.fourier_eq', fourierMeasure_def, ← integral_indicator hmeas]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one, expChar_def]
    congr 1; rw [real_inner_comm]; push_cast; ring
  · simp [Set.indicator_of_notMem hx]

/-- For a measurable finite-volume set `Ω`, the $L^2(\Omega)$ inner product of two exponential
basis functions equals `𝓕 (Ω.indicator 1) (ξ₁ - ξ₂)`. -/
theorem inner_expBasisLp_eq_fourier_indicator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪expBasisLp Ω hΩ ξ₁, expBasisLp Ω hΩ ξ₂⟫_ℂ =
      𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ₁ - ξ₂) := by
  rw [inner_expBasisLp_eq_integral, fourier_indicator_eq_fourierMeasure hmeas, fourierMeasure_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [expBasisFun_def, neg_sub]

private lemma inner_expBasisLp_eq_fourierMeasure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪expBasisLp Ω hΩ ξ₁, expBasisLp Ω hΩ ξ₂⟫_ℂ = fourierMeasure (volume.restrict Ω) (ξ₁ - ξ₂) := by
  rw [inner_expBasisLp_eq_integral, fourierMeasure_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [expBasisFun_def, neg_sub]

/-- Orthogonality of `{expBasisLp Ω _ l : l ∈ Λ}` is equivalent to vanishing of
`𝓕 (Ω.indicator 1)` on all nonzero differences `l₁ - l₂` (`l₁, l₂ ∈ Λ`). -/
theorem isExponentialOrthogonal_iff_fourier_sub_eq_zero {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    IsExponentialOrthogonal Ω Λ ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (l₁ - l₂) = 0 := by
  rw [isExponentialOrthogonal_iff_of_ne_top hΩ]
  refine ⟨fun h l₁ h₁ l₂ h₂ hne ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hsub : (⟨l₁, h₁⟩ : Λ) ≠ ⟨l₂, h₂⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
    simpa [inner_expBasisLp_eq_fourier_indicator hmeas hΩ] using h hsub
  · change ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0
    rw [inner_expBasisLp_eq_fourier_indicator hmeas hΩ]
    exact h a.val a.property b.val b.property fun heq ↦ hab (Subtype.ext heq)

/-- Difference-set characterization of exponential orthogonality: `Λ - Λ` is contained in the zero
set of `𝓕 (Ω.indicator 1)` union `{0}`. -/
theorem isExponentialOrthogonal_iff_sub_mem_zeros {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    IsExponentialOrthogonal Ω Λ ↔
      Λ - Λ ⊆ {ξ | 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ = 0} ∪ {0} := by
  rw [isExponentialOrthogonal_iff_fourier_sub_eq_zero hmeas hΩ]
  constructor
  · rintro h _ ⟨l₁, h₁, l₂, h₂, rfl⟩
    by_cases heq : l₁ = l₂
    · right; simp [heq]
    · left; exact h l₁ h₁ l₂ h₂ heq
  · intro h l₁ h₁ l₂ h₂ hne
    rcases h (Set.sub_mem_sub h₁ h₂) with hzero | h0
    · exact hzero
    · exact absurd (sub_eq_zero.mp h0) hne

/-- Any exponentially orthogonal frequency set on a positive-measure domain is uniformly discrete
in `EuclideanSpace ℝ (Fin d)`. -/
theorem IsExponentialOrthogonal.isUniformlyDiscrete {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonal Ω Λ) (hpos : 0 < volume Ω) :
    Metric.IsUniformlyDiscrete Λ := by
  have hΩ := h.volume_ne_top
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  have hvol_pos : 0 < (volume.restrict Ω).real Set.univ := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hpos.ne' hΩ
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_fourierMeasure (volume.restrict Ω)).continuousAt
    ((volume.restrict Ω).real Set.univ) hvol_pos
  refine Metric.isUniformlyDiscrete_iff.mpr ⟨δ, hδ, fun l₁ h₁ l₂ h₂ hne ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hclose : dist (fourierMeasure (volume.restrict Ω) (l₁ - l₂))
      (fourierMeasure (volume.restrict Ω) 0) < (volume.restrict Ω).real Set.univ :=
    hball (by simpa [dist_eq_norm] using hlt)
  have hzero : fourierMeasure (volume.restrict Ω) (l₁ - l₂) = 0 := by
    rw [← inner_expBasisLp_eq_fourierMeasure hΩ]
    exact h.2 (i := ⟨l₁, h₁⟩) (j := ⟨l₂, h₂⟩) fun heq ↦ hne (congrArg Subtype.val heq)
  rw [hzero, fourierMeasure_zero, dist_zero_left, Complex.norm_real,
    Real.norm_of_nonneg hvol_pos.le] at hclose
  exact lt_irrefl _ hclose

private lemma countable_of_isUniformlyDiscrete {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Metric.IsUniformlyDiscrete s) : s.Countable := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isUniformlyDiscrete_iff.mp hs
  have : DiscreteTopology s := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro l
    have heq : ({l} : Set s) = Metric.ball l δ := by
      ext x
      refine ⟨by rintro rfl; simpa using hδ, fun hx ↦ ?_⟩
      by_contra hne
      exact not_lt_of_ge (hsep x.val x.property l.val l.property (fun hv ↦ hne (Subtype.ext hv))) hx
    rw [heq]
    exact Metric.isOpen_ball
  exact (TopologicalSpace.separableSpace_iff_countable (α := s)).mp inferInstance

/-- Any exponentially orthogonal frequency set on a positive-measure domain is countable. -/
theorem IsExponentialOrthogonal.countable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonal Ω Λ) (hpos : 0 < volume Ω) : Λ.Countable :=
  countable_of_isUniformlyDiscrete (h.isUniformlyDiscrete hpos)

/-- Every exponential orthogonal basis frequency set is uniformly discrete. -/
theorem IsExponentialOrthogonalBasis.isUniformlyDiscrete
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ) :
    Metric.IsUniformlyDiscrete Λ :=
  h.isExponentialOrthogonal.isUniformlyDiscrete h.volume_pos

/-- Every exponential orthogonal basis frequency set is countable. -/
theorem IsExponentialOrthogonalBasis.countable
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ) :
    Λ.Countable :=
  h.isExponentialOrthogonal.countable h.volume_pos

/-- Translating a frequency set preserves exponential orthogonality. -/
theorem IsExponentialOrthogonal.vadd_right {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonal Ω Λ) (a : EuclideanSpace ℝ (Fin d)) :
    IsExponentialOrthogonal Ω (a +ᵥ Λ) := by
  refine ⟨h.volume_ne_top, fun x y hxy ↦ ?_⟩
  change ⟪expBasisLp Ω h.volume_ne_top x.val, expBasisLp Ω h.volume_ne_top y.val⟫_ℂ = 0
  obtain ⟨l₁, h₁, hx⟩ := x.property
  obtain ⟨l₂, h₂, hy⟩ := y.property
  have hx' : a + l₁ = x.val := hx
  have hy' : a + l₂ = y.val := hy
  have hne : (⟨l₁, h₁⟩ : Λ) ≠ ⟨l₂, h₂⟩ := fun heq ↦
    hxy (Subtype.ext (by
      have hl : l₁ = l₂ := congrArg (fun z : Λ ↦ z.val) heq
      rw [← hx', ← hy', hl]))
  rw [inner_expBasisLp_eq_fourierMeasure h.volume_ne_top, ← hx', ← hy',
    show (a + l₁) - (a + l₂) = l₁ - l₂ by abel,
    ← inner_expBasisLp_eq_fourierMeasure h.volume_ne_top]
  exact h.2 hne

/-- Translating a frequency set preserves exponential orthogonality (`iff` form). -/
@[simp] theorem isExponentialOrthogonal_vadd_right_iff
    (a : EuclideanSpace ℝ (Fin d)) (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonal Ω (a +ᵥ Λ) ↔ IsExponentialOrthogonal Ω Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_right (-a), fun h ↦ h.vadd_right a⟩

/-- Translating the domain preserves exponential orthogonality of any frequency set. -/
theorem IsExponentialOrthogonal.vadd_domain {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonal Ω Λ) (a : EuclideanSpace ℝ (Fin d)) :
    IsExponentialOrthogonal (a +ᵥ Ω) Λ := by
  have hΩ := h.volume_ne_top
  have hΩ' : volume (a +ᵥ Ω) ≠ ⊤ := by rwa [measure_vadd]
  refine ⟨hΩ', fun x y hxy ↦ ?_⟩
  change ⟪expBasisLp (a +ᵥ Ω) hΩ' x.val, expBasisLp (a +ᵥ Ω) hΩ' y.val⟫_ℂ = 0
  have hrest : (volume.restrict Ω).map (· + a) = volume.restrict (a +ᵥ Ω) := by
    rw [show a +ᵥ Ω = (· + a) '' Ω by ext z; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]]
    exact ((measurePreserving_add_right volume a).restrict_image_emb
      (measurableEmbedding_addRight a) Ω).map_eq
  rw [inner_expBasisLp_eq_fourierMeasure hΩ', ← hrest, fourierMeasure_map_add_const,
    ← inner_expBasisLp_eq_fourierMeasure hΩ, h.2 hxy, mul_zero]

/-- Translating the domain preserves exponential orthogonality (`iff` form). -/
@[simp] theorem isExponentialOrthogonal_vadd_domain_iff
    (a : EuclideanSpace ℝ (Fin d)) (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonal (a +ᵥ Ω) Λ ↔ IsExponentialOrthogonal Ω Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_domain (-a), fun h ↦ h.vadd_domain a⟩

end FourierBridge

/-! ### 4. Bessel, Parseval, spectrum-as-tiling, and uniform density -/

section ParsevalAndSpectrumTiling

variable {d : ℕ}

private lemma orthonormal_inv_sqrt_expBasisLp {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (hpos : 0 < volume Ω)
    (hpair : Pairwise fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.val, expBasisLp Ω hΩ b.val⟫_ℂ = 0) :
    Orthonormal ℂ
      (fun l : Λ ↦ ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hΩ l.val) := by
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hΩ
  have hc : 0 < Real.sqrt (volume Ω).toReal := Real.sqrt_pos.mpr hvr
  refine ⟨fun l ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le,
      ← Real.sqrt_sq (norm_nonneg _), norm_expBasisLp_sq, inv_mul_cancel₀ hc.ne']
  · dsimp only
    rw [inner_smul_left, inner_smul_right, hpair hab, mul_zero, mul_zero]

private lemma expBasisLp_eq_zero_of_measure_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (h0 : volume Ω = 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    expBasisLp Ω hΩ ξ = 0 := by
  have hn : ‖expBasisLp Ω hΩ ξ‖ ^ 2 = 0 := by rw [norm_expBasisLp_sq, h0, ENNReal.toReal_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

private lemma mul_norm_inner_inv_sqrt_sq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (hpos : 0 < volume Ω) (f : Lp ℂ 2 (volume.restrict Ω))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (volume Ω).toReal *
      ‖⟪((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hΩ ξ, f⟫_ℂ‖ ^ 2 =
      ‖⟪f, expBasisLp Ω hΩ ξ⟫_ℂ‖ ^ 2 := by
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hΩ
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hvr.le,
    ← mul_assoc, mul_inv_cancel₀ hvr.ne', one_mul, norm_inner_symm]

/-- Bessel summability of squared Fourier coefficients for an exponentially orthogonal family. -/
theorem summable_norm_inner_expBasisLp_sq {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (h : IsExponentialOrthogonal Ω Λ)
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    Summable fun l : Λ ↦ ‖⟪f, expBasisLp Ω hΩ l.val⟫_ℂ‖ ^ 2 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ volume Ω) with h0 | hpos
  · have hzero : (fun l : Λ ↦ ‖⟪f, expBasisLp Ω hΩ l.val⟫_ℂ‖ ^ 2) = 0 := funext fun l ↦ by
      simp [expBasisLp_eq_zero_of_measure_zero hΩ h0.symm l.val]
    rw [hzero]
    exact summable_zero
  · have horth := orthonormal_inv_sqrt_expBasisLp hΩ hpos (h.pairwise hΩ)
    exact ((horth.inner_products_summable f).mul_left (volume Ω).toReal).congr fun l ↦
      mul_norm_inner_inv_sqrt_sq hΩ hpos f l.val

/-- **Bessel's inequality** for an exponentially orthogonal family in $L^2(\Omega)$:
`∑' l : Λ, ‖⟪f, expBasisLp Ω hΩ l.1⟫_ℂ‖ ^ 2 ≤ (volume Ω).toReal * ‖f‖ ^ 2`. -/
theorem tsum_norm_inner_expBasisLp_sq_le {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (h : IsExponentialOrthogonal Ω Λ)
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    ∑' l : Λ, ‖⟪f, expBasisLp Ω hΩ l.val⟫_ℂ‖ ^ 2 ≤ (volume Ω).toReal * ‖f‖ ^ 2 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ volume Ω) with h0 | hpos
  · have hzero : ∀ l : Λ, ‖⟪f, expBasisLp Ω hΩ l.val⟫_ℂ‖ ^ 2 = 0 := fun l ↦ by
      simp [expBasisLp_eq_zero_of_measure_zero hΩ h0.symm l.val]
    simp [hzero, h0.symm]
  · have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hΩ
    have horth := orthonormal_inv_sqrt_expBasisLp hΩ hpos (h.pairwise hΩ)
    have hle := mul_le_mul_of_nonneg_left (horth.tsum_inner_products_le f) hvr.le
    rw [← tsum_mul_left] at hle
    exact le_trans (le_of_eq (tsum_congr fun l ↦ (mul_norm_inner_inv_sqrt_sq hΩ hpos f l.val).symm))
      hle

/-- **Parseval characterization of completeness**: an exponentially orthogonal family spans a dense
subspace of $L^2(\Omega)$ if and only if Bessel's inequality is an equality for every
$f \in L^2(\Omega)$. -/
theorem parseval_expBasisLp_iff_dense_span {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (h : IsExponentialOrthogonal Ω Λ) :
    (Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hΩ l.val)).topologicalClosure = ⊤ ↔
      ∀ f : Lp ℂ 2 (volume.restrict Ω),
        ∑' l : Λ, ‖⟪f, expBasisLp Ω hΩ l.val⟫_ℂ‖ ^ 2 = (volume Ω).toReal * ‖f‖ ^ 2 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ volume Ω) with h0 | hpos
  · have hsub : Subsingleton (Lp ℂ 2 (volume.restrict Ω)) := ⟨fun f g ↦ by
      refine Lp.ext ?_
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (Set.subset_univ _) (by rw [Measure.restrict_apply_univ, h0.symm])⟩
    constructor
    · intro _ f
      rw [Subsingleton.elim f 0, norm_zero, zero_pow two_ne_zero, mul_zero]
      simp
    · intro _
      exact Submodule.eq_top_iff'.mpr fun f ↦ by
        rw [Subsingleton.elim f 0]; exact Submodule.zero_mem _
  · have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hΩ
    have hc : 0 < Real.sqrt (volume Ω).toReal := Real.sqrt_pos.mpr hvr
    let v : Λ → Lp ℂ 2 (volume.restrict Ω) :=
      fun l ↦ ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hΩ l.val
    have horth := orthonormal_inv_sqrt_expBasisLp hΩ hpos (h.pairwise hΩ)
    have hspan_eq : Submodule.span ℂ (Set.range v) =
        Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hΩ l.val) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨l, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        dsimp only
        rw [show expBasisLp Ω hΩ l.val =
          (Real.sqrt (volume Ω).toReal : ℂ) • v l by
            simp only [v, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
              one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    constructor
    · intro hdense f
      let b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)) :=
        HilbertBasis.mk horth (by rw [hspan_eq, hdense])
      have hb : ∀ l : Λ, b l = v l := fun l ↦ congrFun (HilbertBasis.coe_mk horth _) l
      have hmul := congrArg ((volume Ω).toReal * ·) (b.tsum_norm_inner_sq f)
      rw [← tsum_mul_left] at hmul
      refine (tsum_congr fun l ↦ ?_).symm.trans hmul
      rw [hb l]
      exact mul_norm_inner_inv_sqrt_sq hΩ hpos f l.val
    · intro hpar
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro f hf
      have hf0 : ∀ l : Λ, ⟪f, expBasisLp Ω hΩ l.val⟫_ℂ = 0 := fun l ↦ by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hf _
          (Submodule.subset_span ⟨l, rfl⟩), map_zero]
      have hsum0 := hpar f
      simp only [hf0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        tsum_zero] at hsum0
      have hnorm0 : ‖f‖ ^ 2 = 0 := (mul_eq_zero.mp hsum0.symm).resolve_left hvr.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma memLp_indicator_one_complex {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    MemLp (Ω.indicator (fun _ ↦ (1 : ℂ))) 2 volume :=
  memLp_indicator_const 2 hmeas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ)

private lemma integrable_indicator_one_complex {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    Integrable (Ω.indicator (fun _ ↦ (1 : ℂ))) volume :=
  (integrable_indicator_iff hmeas).mpr (integrableOn_const (C := (1 : ℂ)) (hs := hΩ))

private lemma continuous_expBasisLp {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤) :
    Continuous (expBasisLp Ω hΩ) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [Metric.continuous_iff]
  intro ξ₀ ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_fourierMeasure (volume.restrict Ω)).continuousAt (ε ^ 2 / 2) hε2
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖expBasisLp Ω hΩ ξ - expBasisLp Ω hΩ ξ₀‖ ^ 2 =
      2 * (fourierMeasure (volume.restrict Ω) 0 -
        fourierMeasure (volume.restrict Ω) (ξ - ξ₀)).re := by
    rw [@norm_sub_sq ℂ, norm_expBasisLp_sq, norm_expBasisLp_sq,
      inner_expBasisLp_eq_fourierMeasure hΩ, fourierMeasure_zero, Measure.real_def,
      Measure.restrict_apply_univ]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re]
    ring
  have hre : (fourierMeasure (volume.restrict Ω) 0 -
      fourierMeasure (volume.restrict Ω) (ξ - ξ₀)).re < ε ^ 2 / 2 := by
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hball (by simpa [dist_eq_norm] using hξ)
  nlinarith [norm_nonneg (expBasisLp Ω hΩ ξ - expBasisLp Ω hΩ ξ₀)]

private lemma eq_zero_of_forall_inner_expBasisLp_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) {f : Lp ℂ 2 (volume.restrict Ω)}
    (hzero : ∀ ξ : EuclideanSpace ℝ (Fin d), ⟪f, expBasisLp Ω hΩ ξ⟫_ℂ = 0) : f = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  let fstar : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ star ((f : EuclideanSpace ℝ (Fin d) → ℂ) x)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator fstar
  have hfstar2 : MemLp fstar 2 (volume.restrict Ω) := (Lp.memLp f).star
  have hg2 : MemLp g 2 volume := (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr hfstar2
  have hg1 : Integrable g volume :=
    (integrable_indicator_iff hmeas).mpr (hfstar2.integrable one_le_two)
  have hFg : 𝓕 g = 0 := by
    ext η
    have h0 := hzero (-η)
    rw [L2.inner_def] at h0
    have hcongr : ∫ x in Ω, ⟪(f : EuclideanSpace ℝ (Fin d) → ℂ) x,
        (expBasisLp Ω hΩ (-η) : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ ∂volume =
        ∫ x in Ω, fstar x * expBasisFun (-η) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_expBasisLp Ω hΩ (-η)] with x hx
      rw [hx, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rw [Real.fourier_eq', Pi.zero_apply]
    rw [hcongr, ← integral_indicator hmeas] at h0
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h0
    by_cases hx : x ∈ Ω
    · simp only [g, Set.indicator_of_mem hx, smul_eq_mul, expBasisFun_def, neg_neg, expChar_def]
      rw [mul_comm (fstar x)]; congr 2; rw [real_inner_comm]; push_cast; ring
    · simp [g, Set.indicator_of_notMem hx]
  have hel0 : eLpNorm g 2 volume = 0 := by
    rw [← hg1.eLpNorm_fourier_two_eq hg2, hFg, eLpNorm_zero]
  have hae : g =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp hel0
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hmeas,
    Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hxg hxΩ hz
  rw [hz]
  have h1 : g x = 0 := hxg
  simp only [g, Set.indicator_of_mem hxΩ, fstar, star_eq_zero] at h1
  exact h1

private lemma expBasisLp_mem_closure_of_tsum_eq {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (horth : IsExponentialOrthogonal Ω Λ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hsum : (∑' l : Λ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ - l.val)‖ ^ 2) =
      (volume Ω).toReal ^ 2) :
    expBasisLp Ω hfin.ne ξ ∈
      (Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hfin.ne l.val)).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hfin.ne l.val)
  let V := S.topologicalClosure
  have : CompleteSpace V := S.isClosed_topologicalClosure.completeSpace_coe
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let u := expBasisLp Ω hfin.ne ξ
  have hproj_add := V.starProjection_add_starProjection_orthogonal u
  have hnorm_sq := V.norm_sq_eq_add_norm_sq_starProjection u
  have hsum_u : ∑' l : Λ, ‖⟪V.starProjection u, expBasisLp Ω hfin.ne l.val⟫_ℂ‖ ^ 2 =
      (volume Ω).toReal ^ 2 := by
    refine (tsum_congr fun l ↦ ?_).trans hsum
    have horth_l : ⟪Vᗮ.starProjection u, expBasisLp Ω hfin.ne l.val⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      have hmem_l : expBasisLp Ω hfin.ne l.val ∈ V :=
        Submodule.le_topologicalClosure S (Submodule.subset_span ⟨l, rfl⟩)
      have hmem_orth : Vᗮ.starProjection u ∈ Vᗮ := Submodule.coe_mem _
      rw [(Submodule.mem_orthogonal V _).mp hmem_orth _ hmem_l, map_zero]
    have heq_in : ⟪u, expBasisLp Ω hfin.ne l.val⟫_ℂ =
        ⟪V.starProjection u, expBasisLp Ω hfin.ne l.val⟫_ℂ := by
      nth_rw 1 [← hproj_add]
      rw [inner_add_left, horth_l, add_zero]
    rw [← heq_in, inner_expBasisLp_eq_fourier_indicator hmeas hfin.ne]
  have hbes := tsum_norm_inner_expBasisLp_sq_le hfin.ne horth (V.starProjection u)
  rw [hsum_u, ← norm_expBasisLp_sq Ω hfin.ne ξ] at hbes
  have hle_norm : ‖u‖ ^ 2 ≤ ‖V.starProjection u‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖V.starProjection u‖]
  have horth_zero : Vᗮ.starProjection u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hu_eq : V.starProjection u = u := by rwa [horth_zero, add_zero] at hproj_add
  change u ∈ V
  rw [← hu_eq]
  exact Submodule.coe_mem _

private lemma isExponentialOrthogonalBasis_of_tilesAtLevelAE_fourier
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω)
    (hfin : volume Ω < ⊤)
    (htile_ae : TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
      Λ ((volume Ω).toReal ^ 2)) : IsExponentialOrthogonalBasis Ω Λ := by
  have hcont : Continuous (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) :=
    ((integrable_indicator_one_complex hmeas hfin.ne).continuous_fourier.norm).pow 2
  let w : ℝ := (volume Ω).toReal ^ 2
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  have hfin_le : ∀ (F : Finset Λ) (ξ : EuclideanSpace ℝ (Fin d)),
      ∑ l ∈ F, H (ξ - l.val) ≤ w := fun F ξ ↦ by
    by_contra hgt
    push Not at hgt
    let U : Set (EuclideanSpace ℝ (Fin d)) := {η | w < ∑ l ∈ F, H (η - l.val)}
    have hU_open : IsOpen U := isOpen_lt continuous_const <|
      continuous_finsetSum F fun l _ ↦ hcont.comp (continuous_id.sub continuous_const)
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨ξ, hgt⟩
    have hU_null : volume U = 0 := by
      refine measure_mono_null (t := {η | ¬ (Summable (fun l : Λ ↦ H (η - l.val)) ∧
        (∑' l : Λ, H (η - l.val)) = w)}) (fun η hη ⟨hsumm, hsum⟩ ↦ ?_)
        (mem_ae_iff.mp (tilesAtLevelAE_iff.mp htile_ae))
      have hle := hsumm.sum_le_tsum F fun _ _ ↦ sq_nonneg _
      rw [hsum] at hle
      exact not_lt_of_ge hle hη
    exact hU_pos.ne' hU_null
  have hzero0 : H 0 = w := by
    simp only [H, w, fourier_indicator_eq_fourierMeasure hmeas, fourierMeasure_zero,
      Measure.real_def, Measure.restrict_apply_univ, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have horth : IsExponentialOrthogonal Ω Λ := by
    rw [isExponentialOrthogonal_iff_fourier_sub_eq_zero hmeas hfin.ne]
    intro l₁ h₁ l₂ h₂ hne
    let a : Λ := ⟨l₁, h₁⟩
    let b : Λ := ⟨l₂, h₂⟩
    have hab : a ≠ b := fun heq ↦ hne (congrArg Subtype.val heq)
    have hle : ∑ l ∈ ({a, b} : Finset Λ), H (l₁ - l.val) ≤ w := hfin_le {a, b} l₁
    rw [Finset.sum_pair hab, show l₁ - a.val = 0 by simp [a], hzero0] at hle
    have hb0 : H (l₁ - b.val) = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
  let S := Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hfin.ne l.val)
  let V := S.topologicalClosure
  have hmem_ae : ∀ᵐ ξ ∂volume, expBasisLp Ω hfin.ne ξ ∈ V := by
    filter_upwards [tilesAtLevelAE_iff.mp htile_ae] with ξ ⟨_, hsum⟩
    exact expBasisLp_mem_closure_of_tsum_eq hmeas hpos hfin horth hsum
  have hclosed : IsClosed {ξ : EuclideanSpace ℝ (Fin d) | expBasisLp Ω hfin.ne ξ ∈ V} :=
    S.isClosed_topologicalClosure.preimage (continuous_expBasisLp hfin.ne)
  have hcompl_empty : {ξ : EuclideanSpace ℝ (Fin d) | expBasisLp Ω hfin.ne ξ ∈ V}ᶜ = ∅ :=
    (hclosed.isOpen_compl.measure_eq_zero_iff volume).mp (mem_ae_iff.mp hmem_ae)
  have hmem_all : ∀ ξ : EuclideanSpace ℝ (Fin d), expBasisLp Ω hfin.ne ξ ∈ V := fun ξ ↦ by
    by_contra hnot
    have hx : ξ ∈ ({η : EuclideanSpace ℝ (Fin d) | expBasisLp Ω hfin.ne η ∈ V}ᶜ) := hnot
    rw [hcompl_empty] at hx
    exact hx
  refine ⟨hmeas, hpos, hfin, horth.pairwise hfin.ne, ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  refine eq_zero_of_forall_inner_expBasisLp_eq_zero hmeas hfin.ne fun ξ ↦ ?_
  have hf' : f ∈ Vᗮ := by rwa [Submodule.orthogonal_closure]
  rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hf' _ (hmem_all ξ), map_zero]

/-- **Spectrum-as-tiling theorem** (pointwise form): a frequency set $\Lambda$ is an exponential
orthogonal basis of $L^2(\Omega)$ if and only if $\Omega$ is measurable of positive finite volume
and $|\widehat{\mathbf{1}_\Omega}|^2$ tiles $\mathbb{R}^d$ along $\Lambda$ at level
$\mathrm{vol}(\Omega)^2$. -/
theorem isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        TilesAtLevel (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
          Λ ((volume Ω).toReal ^ 2) := by
  constructor
  · intro h
    refine ⟨h.measurableSet, h.volume_pos, h.volume_lt_top, ?_⟩
    rw [tilesAtLevel_iff]
    intro ξ
    have hΩ := h.volume_ne_top
    have hsum := summable_norm_inner_expBasisLp_sq hΩ h.isExponentialOrthogonal
      (expBasisLp Ω hΩ ξ)
    have hpar := (parseval_expBasisLp_iff_dense_span hΩ h.isExponentialOrthogonal).mp
      (h.dense_span hΩ) (expBasisLp Ω hΩ ξ)
    rw [norm_expBasisLp_sq, ← sq] at hpar
    simp only [inner_expBasisLp_eq_fourier_indicator h.measurableSet hΩ] at hsum hpar
    exact ⟨hsum, hpar⟩
  · rintro ⟨hmeas, hpos, hfin, htile⟩
    exact isExponentialOrthogonalBasis_of_tilesAtLevelAE_fourier hmeas hpos hfin
      htile.tilesAtLevelAE

/-- **Spectrum-as-tiling theorem** (almost-everywhere form): a frequency set $\Lambda$ is an
exponential orthogonal basis of $L^2(\Omega)$ if and only if $\Omega$ is measurable of positive
finite volume and $|\widehat{\mathbf{1}_\Omega}|^2$ tiles $\mathbb{R}^d$ almost everywhere along
$\Lambda$ at level $\mathrm{vol}(\Omega)^2$. -/
theorem isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
          Λ ((volume Ω).toReal ^ 2) :=
  ⟨fun h ↦ let ⟨hm, hp, hf, ht⟩ := isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mp h
    ⟨hm, hp, hf, ht.tilesAtLevelAE⟩,
   fun ⟨hmeas, hpos, hfin, htile_ae⟩ ↦
    isExponentialOrthogonalBasis_of_tilesAtLevelAE_fourier hmeas hpos hfin htile_ae⟩

private lemma spectralSum_neg_eq_fourier_indicator {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum ((volume Ω)⁻¹ • volume.restrict Ω) (-Λ) ξ =
      ((volume Ω).toReal ^ 2)⁻¹ *
        ∑' l : Λ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ - l.val)‖ ^ 2 := by
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let e : Λ ≃ (-Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun l ↦ ⟨-l.val, Set.neg_mem_neg.mpr l.property⟩
      invFun := fun l ↦ ⟨-l.val, Set.mem_neg.mp l.property⟩
      left_inv := fun _ ↦ Subtype.ext (neg_neg _)
      right_inv := fun _ ↦ Subtype.ext (neg_neg _) }
  rw [spectralSum_def, ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  change ‖fourierMeasure μ (ξ + -l.val)‖ ^ 2 = _
  rw [← sub_eq_add_neg, show μ = (volume Ω)⁻¹ • volume.restrict Ω from rfl, fourierMeasure_smul,
    ← fourier_indicator_eq_fourierMeasure hmeas, ENNReal.toReal_inv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hvr.le), mul_pow, inv_pow]

private lemma isSpectralPair_neg_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectralPair μ (-Λ) ↔ IsSpectralPair μ Λ := by
  have hspec : ∀ (Γ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)),
      spectralSum μ (-Γ) ξ = spectralSum μ Γ (-ξ) := fun Γ ξ ↦ by
    rw [spectralSum_def, spectralSum_def]
    let e : Γ ≃ (-Γ : Set (EuclideanSpace ℝ (Fin d))) :=
      { toFun := fun l ↦ ⟨-l.val, Set.neg_mem_neg.mpr l.property⟩
        invFun := fun l ↦ ⟨-l.val, Set.mem_neg.mp l.property⟩
        left_inv := fun _ ↦ Subtype.ext (neg_neg _)
        right_inv := fun _ ↦ Subtype.ext (neg_neg _) }
    rw [← e.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    rw [show ξ + (e l).val = -(-ξ + l.val) by change ξ + -l.val = -(-ξ + l.val); abel,
      fourierMeasure_neg, norm_star]
  rw [isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one,
    isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun h ξ ↦ by simpa [hspec] using h (-ξ),
    fun h ξ ↦ by rw [hspec]; exact h (-ξ)⟩

/-- Equivalence between `IsExponentialOrthogonalBasis Ω Λ` and
`IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) (-Λ)`. -/
theorem isExponentialOrthogonalBasis_iff_isSpectralPair_neg
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) (-Λ) := by
  rw [isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier]
  refine and_congr_right fun hmeas ↦ and_congr_right fun hpos ↦ and_congr_right fun hfin ↦ ?_
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hvr2 : 0 < (volume Ω).toReal ^ 2 := sq_pos_of_pos hvr
  rw [tilesAtLevel_iff, isSpectralPair_iff_spectralSum_eq_one]
  let e : Λ ≃ (-Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun l ↦ ⟨-l.val, Set.neg_mem_neg.mpr l.property⟩
      invFun := fun l ↦ ⟨-l.val, Set.mem_neg.mp l.property⟩
      left_inv := fun _ ↦ Subtype.ext (neg_neg _)
      right_inv := fun _ ↦ Subtype.ext (neg_neg _) }
  constructor
  · intro h ξ
    rw [spectralSum_neg_eq_fourier_indicator hmeas hpos hfin, (h ξ).2, inv_mul_cancel₀ hvr2.ne']
  · intro h ξ
    have hsumm_neg := summable_of_spectralSum_eq_one (h ξ)
    have hsumm : Summable fun l : Λ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ - l.val)‖ ^ 2 := by
      have h1 := ((e.summable_iff.mpr hsumm_neg).mul_left ((volume Ω).toReal ^ 2))
      refine h1.congr fun l ↦ ?_
      change (volume Ω).toReal ^ 2 * ‖fourierMeasure μ (ξ + -l.val)‖ ^ 2 = _
      rw [← sub_eq_add_neg, show μ = (volume Ω)⁻¹ • volume.restrict Ω from rfl,
        fourierMeasure_smul, ← fourier_indicator_eq_fourierMeasure hmeas, ENNReal.toReal_inv,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvr.le), mul_pow, inv_pow,
        ← mul_assoc, mul_inv_cancel₀ hvr2.ne', one_mul]
    have hsum := h ξ
    rw [spectralSum_neg_eq_fourier_indicator hmeas hpos hfin] at hsum
    exact ⟨hsumm, ((inv_mul_eq_one₀ hvr2.ne').mp hsum).symm⟩

/-- Equivalence between `IsExponentialOrthogonalBasis Ω Λ` and
`IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ`. -/
theorem isExponentialOrthogonalBasis_iff_isSpectralPair
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ := by
  rw [isExponentialOrthogonalBasis_iff_isSpectralPair_neg, isSpectralPair_neg_iff]

/-- Existence of an exponential orthogonal basis on `Ω` is equivalent to `IsSpectralSet Ω`. -/
theorem exists_isExponentialOrthogonalBasis_iff_isSpectralSet
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    (∃ Λ, IsExponentialOrthogonalBasis Ω Λ) ↔ IsSpectralSet Ω := by
  simp_rw [isExponentialOrthogonalBasis_iff_isSpectralPair, isSpectralSet_iff,
    isSpectralMeasure_iff, exists_and_left]

/-- Translating a spectrum preserves exponential orthogonal bases. -/
theorem IsExponentialOrthogonalBasis.vadd_right {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonalBasis Ω Λ) (a : EuclideanSpace ℝ (Fin d)) :
    IsExponentialOrthogonalBasis Ω (a +ᵥ Λ) := by
  obtain ⟨hmeas, hpos, hfin, hsp⟩ := isExponentialOrthogonalBasis_iff_isSpectralPair.mp h
  refine isExponentialOrthogonalBasis_iff_isSpectralPair.mpr ⟨hmeas, hpos, hfin, ?_⟩
  exact hsp.image_add_left a

/-- Translating a spectrum preserves exponential orthogonal bases (`iff` form). -/
@[simp] theorem isExponentialOrthogonalBasis_vadd_right_iff
    (a : EuclideanSpace ℝ (Fin d)) (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonalBasis Ω (a +ᵥ Λ) ↔ IsExponentialOrthogonalBasis Ω Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_right (-a), fun h ↦ h.vadd_right a⟩

/-- Translating the domain preserves exponential orthogonal bases (with the same spectrum). -/
theorem IsExponentialOrthogonalBasis.vadd_domain {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonalBasis Ω Λ) (a : EuclideanSpace ℝ (Fin d)) :
    IsExponentialOrthogonalBasis (a +ᵥ Ω) Λ := by
  obtain ⟨hmeas, hpos, hfin, hsp⟩ := isExponentialOrthogonalBasis_iff_isSpectralPair.mp h
  refine isExponentialOrthogonalBasis_iff_isSpectralPair.mpr
    ⟨hmeas.const_vadd a, by rwa [measure_vadd], by rwa [measure_vadd], ?_⟩
  have hrest : (volume.restrict Ω).map (· + a) = volume.restrict (a +ᵥ Ω) := by
    rw [show a +ᵥ Ω = (· + a) '' Ω by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]]
    exact ((measurePreserving_add_right volume a).restrict_image_emb
      (measurableEmbedding_addRight a) Ω).map_eq
  rw [show (volume (a +ᵥ Ω))⁻¹ • volume.restrict (a +ᵥ Ω) =
      ((volume Ω)⁻¹ • volume.restrict Ω).map (· + a) by
    rw [measure_vadd, Measure.map_smul _ (measurable_add_const a).aemeasurable, hrest]]
  exact hsp.map_add_const a

/-- Translating the domain preserves exponential orthogonal bases (`iff` form). -/
@[simp] theorem isExponentialOrthogonalBasis_vadd_domain_iff
    (a : EuclideanSpace ℝ (Fin d)) (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonalBasis (a +ᵥ Ω) Λ ↔ IsExponentialOrthogonalBasis Ω Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_domain (-a), fun h ↦ h.vadd_domain a⟩

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def]
  change Complex.reCLM (∫ x, ⟪(f : α → ℂ) x, (f : α → ℂ) x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) ((f : α → ℂ) x))

/-- For a measurable finite-volume set $\Omega \subseteq \mathbb{R}^d$,
`ξ ↦ ‖𝓕 (Ω.indicator 1) ξ‖ ^ 2` is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_norm_fourier_indicator_sq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    Integrable (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) volume := by
  have h1 := integrable_indicator_one_complex hmeas hΩ
  have h2 := memLp_indicator_one_complex hmeas hΩ
  have hF := h1.memLp_fourier_two h2
  exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF

/-- By Plancherel's theorem on $L^1 \cap L^2$, the integral of
`‖𝓕 (Ω.indicator 1) ξ‖ ^ 2` over $\mathbb{R}^d$ equals `(volume Ω).toReal`. -/
theorem integral_norm_fourier_indicator_sq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    ∫ ξ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 = (volume Ω).toReal := by
  have h1 := integrable_indicator_one_complex hmeas hΩ
  have h2 := memLp_indicator_one_complex hmeas hΩ
  have hcoe := h1.coeFn_fourier_toLp h2
  have heq_norm : ‖(𝓕 (h2.toLp (Ω.indicator (fun _ ↦ (1 : ℂ)))) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ ^ 2 =
      ‖h2.toLp (Ω.indicator (fun _ ↦ (1 : ℂ)))‖ ^ 2 := by
    rw [Lp.norm_fourier_eq]
  have hL : ∫ ξ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 =
      ‖(𝓕 (h2.toLp (Ω.indicator (fun _ ↦ (1 : ℂ)))) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with ξ hξ
    rw [hξ]
  have hR : ‖h2.toLp (Ω.indicator (fun _ ↦ (1 : ℂ)))‖ ^ 2 = (volume Ω).toReal := by
    rw [l2_norm_sq_eq_integral]
    have hind : ∫ x, ‖(h2.toLp (Ω.indicator (fun _ ↦ (1 : ℂ))) :
        EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 =
        ∫ x, ‖Ω.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
    rw [hind]
    have hpt : (fun x ↦ ‖Ω.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
        Ω.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hpt, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [hL, heq_norm, hR]

/-- **Uniform density of a spectrum**: every exponential orthogonal basis $\Lambda$ of $L^2(\Omega)$
has uniform asymptotic density equal to `(volume Ω).toReal`. -/
theorem hasUniformDensity_of_isExponentialOrthogonalBasis
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ) :
    HasUniformDensity Λ (volume Ω).toReal := by
  have hmeas := h.measurableSet
  have hpos := h.volume_pos
  have hfin := h.volume_lt_top
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hvr2 : 0 < (volume Ω).toReal ^ 2 := sq_pos_of_pos hvr
  have htile := (isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier.mp h).2.2.2
  let H₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ ((volume Ω).toReal ^ 2)⁻¹ * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  have hH₁_int : Integrable H₁ volume :=
    (integrable_norm_fourier_indicator_sq hmeas hfin.ne).const_mul _
  have hH₁_nonneg : 0 ≤ᵐ[volume] H₁ := ae_of_all volume fun ξ ↦ by
    change 0 ≤ ((volume Ω).toReal ^ 2)⁻¹ * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
    positivity
  have htile₁ : TilesAtLevelAE H₁ Λ 1 := by
    rw [tilesAtLevelAE_iff] at htile ⊢
    filter_upwards [htile] with ξ ⟨hsumm, hsum⟩
    refine ⟨hsumm.mul_left _, ?_⟩
    simp only [H₁]
    rw [tsum_mul_left, hsum, inv_mul_cancel₀ hvr2.ne']
  have hdens := hasUniformDensity_of_tilesAtLevelAE hH₁_int.aestronglyMeasurable
    hH₁_nonneg h.countable htile₁
  have hint_eq : ∫⁻ x, ENNReal.ofReal (H₁ x) ∂volume = ENNReal.ofReal ((volume Ω).toReal⁻¹) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hH₁_int hH₁_nonneg]
    congr 1
    simp only [H₁]
    rw [integral_const_mul, integral_norm_fourier_indicator_sq hmeas hfin.ne]
    field_simp [hvr.ne']
  rw [hint_eq, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hvr), inv_inv,
    ENNReal.toReal_ofReal hvr.le] at hdens
  exact hdens

/-- **Symmetric spectrum-as-tiling reformulation of `FugledeConjecture`**: in dimension $d$,
Fuglede's conjecture holds if and only if for every measurable $\Omega \subseteq \mathbb{R}^d$ of
positive finite volume, $|\widehat{\mathbf{1}_\Omega}|^2$ tiles $\mathbb{R}^d$ a.e. at level
$\mathrm{vol}(\Omega)^2$ iff $\mathbf{1}_\Omega$ tiles $\mathbb{R}^d$ a.e. at level $1$. -/
theorem fugledeConjecture_iff_tilesAtLevelAE_fourier (d : ℕ) :
    FugledeConjecture d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
          ((∃ Λ, TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
              Λ ((volume Ω).toReal ^ 2)) ↔
            ∃ T, TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1) := by
  rw [fugledeConjecture_iff]
  refine forall_congr' fun Ω ↦ imp_congr_right fun hmeas ↦ imp_congr_right fun hpos ↦
    imp_congr_right fun hfin ↦ ?_
  have hspec : IsSpectralSet Ω ↔
      ∃ Λ, TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
        Λ ((volume Ω).toReal ^ 2) := by
    rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
    exact exists_congr fun Λ ↦ by
      rw [isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier]
      exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hmeas, hpos, hfin, h⟩⟩
  have htile : IsTranslationalTile Ω ↔ ∃ T, TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 := by
    rw [isTranslationalTile_iff_exists_ae_unique]
    refine ⟨fun ⟨_, _, _, T, hT⟩ ↦ ⟨T, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mpr hT⟩,
      fun ⟨T, hT⟩ ↦ ⟨hmeas, hpos, hfin, T, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mp hT⟩⟩
  rw [hspec, htile]

/-- **Bounded Fuglede conjecture** follows unconditionally from `FugledeConjecture d`. -/
theorem FugledeConjecture.fugledeConjectureBounded {d : ℕ} (h : FugledeConjecture d) :
    FugledeConjectureBounded d := by
  rw [fugledeConjectureBounded_iff]
  intro Ω hmeas hbd hpos
  have hfin : volume Ω < ⊤ := hbd.measure_lt_top
  rw [exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  exact ((fugledeConjecture_iff.mp h) Ω hmeas hpos hfin).symm

/-- Degenerate base case: `FugledeConjectureBounded 0` holds unconditionally. -/
@[simp] theorem fugledeConjectureBounded_zero : FugledeConjectureBounded 0 :=
  fugledeConjecture_zero.fugledeConjectureBounded

/-- **Symmetric spectrum-as-tiling reformulation of `FugledeConjectureBounded`**: on bounded
measurable sets $\Omega \subseteq \mathbb{R}^d$ of positive volume, $\mathbf{1}_\Omega$ tiles
$\mathbb{R}^d$ a.e. at level $1$ iff $|\widehat{\mathbf{1}_\Omega}|^2$ tiles $\mathbb{R}^d$
a.e. at level $\mathrm{vol}(\Omega)^2$. -/
theorem fugledeConjectureBounded_iff_tilesAtLevelAE_fourier (d : ℕ) :
    FugledeConjectureBounded d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
          ((∃ T, TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1) ↔
            ∃ Λ, TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
              Λ ((volume Ω).toReal ^ 2)) := by
  rw [fugledeConjectureBounded_iff]
  refine forall_congr' fun Ω ↦ imp_congr_right fun hmeas ↦ imp_congr_right fun hbd ↦
    imp_congr_right fun hpos ↦ ?_
  have hfin : volume Ω < ⊤ := hbd.measure_lt_top
  have hspec : (∃ Λ, IsExponentialOrthogonalBasis Ω Λ) ↔
      ∃ Λ, TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
        Λ ((volume Ω).toReal ^ 2) :=
    exists_congr fun Λ ↦ by
      rw [isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier]
      exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hmeas, hpos, hfin, h⟩⟩
  have htile : IsTranslationalTile Ω ↔ ∃ T, TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 := by
    rw [isTranslationalTile_iff_exists_ae_unique]
    refine ⟨fun ⟨_, _, _, T, hT⟩ ↦ ⟨T, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mpr hT⟩,
      fun ⟨T, hT⟩ ↦ ⟨hmeas, hpos, hfin, T, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mp hT⟩⟩
  rw [htile, hspec]

end ParsevalAndSpectrumTiling

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Positive witness in arbitrary dimension: `Set.range zLatticeVec` is an exponential orthogonal
basis for `centeredCube d`. -/
theorem isExponentialOrthogonalBasis_centeredCube (d : ℕ) :
    IsExponentialOrthogonalBasis (centeredCube d) (Set.range (zLatticeVec (d := d))) := by
  rw [isExponentialOrthogonalBasis_iff_isSpectralPair]
  refine ⟨measurableSet_centeredCube d, by simp, by simp, ?_⟩
  simpa using isSpectralPair_restrict_centeredCube d

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `centeredCube 2` has exponential orthogonal
basis `Set.range zLatticeVec`. -/
theorem isExponentialOrthogonalBasis_centeredCube_finTwo :
    IsExponentialOrthogonalBasis (centeredCube 2) (Set.range (zLatticeVec (d := 2))) :=
  isExponentialOrthogonalBasis_centeredCube 2

/-- Positive spectrum-as-tiling witness on `EuclideanSpace ℝ (Fin 2)`:
`‖𝓕 ((centeredCube 2).indicator 1)‖ ^ 2` tiles `ℝ^2` pointwise at level `1` along
`Set.range zLatticeVec`. -/
theorem tilesAtLevel_fourier_centeredCube_finTwo :
    TilesAtLevel (fun ξ ↦ ‖𝓕 ((centeredCube 2).indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
      (Set.range (zLatticeVec (d := 2))) 1 := by
  have h := (isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mp
    isExponentialOrthogonalBasis_centeredCube_finTwo).2.2.2
  simpa using h

/-- Negative witness: on any positive-volume domain, the empty frequency set is not an exponential
orthogonal basis. -/
theorem not_isExponentialOrthogonalBasis_empty_spectrum {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hpos : 0 < volume Ω) :
    ¬ IsExponentialOrthogonalBasis Ω ∅ := by
  intro h
  have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' h.volume_ne_top
  have hdense := h.dense_span h.volume_ne_top
  rw [Submodule.topologicalClosure_eq_top_iff] at hdense
  have hbot : Submodule.span ℂ
      (Set.range fun l : (∅ : Set (EuclideanSpace ℝ (Fin d))) ↦
        expBasisLp Ω h.volume_ne_top l.val) = ⊥ := by
    rw [Set.range_eq_empty, Submodule.span_empty]
  rw [hbot, Submodule.bot_orthogonal_eq_top] at hdense
  have h0 : expBasisLp Ω h.volume_ne_top 0 = 0 := by
    have hmem : expBasisLp Ω h.volume_ne_top 0 ∈ (⊥ : Submodule ℂ _) :=
      hdense ▸ Submodule.mem_top
    exact (Submodule.mem_bot ℂ).mp hmem
  have hsq : ‖expBasisLp Ω h.volume_ne_top 0‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_expBasisLp_sq] at hsq
  exact hvr.ne' hsq

/-- Negative non-orthogonal witness on `EuclideanSpace ℝ (Fin 2)`: `{0, (1/2) • e₀}` is not
exponentially orthogonal on `centeredCube 2`. -/
theorem not_isExponentialOrthogonal_centeredCube_half_single_finTwo :
    ¬ IsExponentialOrthogonal (centeredCube 2)
      {0, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  have hne : ξ₀ ≠ 0 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [ξ₀, e₀] at h0
  have hzero := (isExponentialOrthogonal_iff_fourier_sub_eq_zero (measurableSet_centeredCube 2)
    (by simp)).mp h ξ₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    0 (Set.mem_insert _ _) hne
  rw [sub_zero, fourier_indicator_eq_fourierMeasure (measurableSet_centeredCube 2),
    show centeredCube 2 = {x : EuclideanSpace ℝ (Fin 2) |
      ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)} by
        ext x; simp only [mem_centeredCube_iff]; rfl,
    fourierMeasure_restrict_pi_Ico (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ by norm_num),
    Fin.prod_univ_two] at hzero
  have hi1 : (∫ t in -(1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-(2 * Real.pi * ξ₀ 1 * t : ℝ) * Complex.I)) = 1 := by
    have hz : ξ₀ 1 = 0 := by simp [ξ₀, e₀]
    simp only [hz, mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  have hi0 : (∫ t in -(1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-(2 * Real.pi * ξ₀ 0 * t : ℝ) * Complex.I)) = (2 / Real.pi : ℂ) := by
    have hval : ξ₀ 0 = 1 / 2 := by simp [ξ₀, e₀]
    simp_rw [hval, show ∀ t : ℝ, 2 * Real.pi * (1 / 2 : ℝ) * t = Real.pi * t from fun t ↦ by ring]
    let c : ℂ := -(Real.pi : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
    have harg : ∀ t : ℝ, c * (t : ℂ) = -(Real.pi * t : ℝ) * Complex.I := fun t ↦ by
      dsimp only [c]; push_cast; ring
    have hd : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (-(Real.pi * t : ℝ) * Complex.I)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_one, mul_div_cancel_right₀ _ hc, harg t] using h1.cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _), harg, harg]
    have e_pos : Complex.exp (-((Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show -((Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I =
        -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have e_neg : Complex.exp (-((Real.pi * -(1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show -((Real.pi * -(1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    rw [e_pos, e_neg]
    dsimp only [c]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]
    ring
  rw [hi0, hi1, mul_one] at hzero
  exact (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hzero

/-- Negative incomplete witness on `EuclideanSpace ℝ (Fin 2)`: `{0}` is exponentially orthogonal
on `centeredCube 2` yet fails to be an exponential orthogonal basis (density mismatch). -/
theorem not_isExponentialOrthogonalBasis_centeredCube_singleton_zero_finTwo :
    IsExponentialOrthogonal (centeredCube 2) {0} ∧
      ¬ IsExponentialOrthogonalBasis (centeredCube 2) {0} := by
  refine ⟨isExponentialOrthogonal_singleton (by simp) 0, fun hbasis ↦ ?_⟩
  have h1 := hasUniformDensity_of_isExponentialOrthogonalBasis hbasis
  rw [volume_centeredCube, ENNReal.toReal_one] at h1
  have h0 : HasUniformDensity ({0} : Set (EuclideanSpace ℝ (Fin 2))) 0 :=
    HasUniformDensity.of_finite (Set.finite_singleton 0)
  linarith [h1.unique h0]

/-- Non-tiling, non-spectral witness in `EuclideanSpace ℝ (Fin 2)`: there exists a measurable
set of positive finite volume that neither tiles by translations nor admits any exponential
orthogonal basis. -/
theorem exists_not_isTranslationalTile_and_not_isExponentialOrthogonalBasis_finTwo :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ¬ IsTranslationalTile Ω ∧ ∀ Λ, ¬ IsExponentialOrthogonalBasis Ω Λ := by
  obtain ⟨Ω, hm, hp, hf, hns, hnt⟩ := exists_not_isSpectralSet_and_not_isTranslationalTile 2
  refine ⟨Ω, hm, hp, hf, hnt, fun Λ hΛ ↦ hns ?_⟩
  exact exists_isExponentialOrthogonalBasis_iff_isSpectralSet.mp ⟨Λ, hΛ⟩

end Witnesses

end MeasureTheory
