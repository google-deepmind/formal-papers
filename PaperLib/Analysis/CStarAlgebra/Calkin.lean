module

public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Analysis.Fredholm.EssentialSpectrum

import PaperLib.Analysis.OperatorIdeal.Calkin
import PaperLib.Analysis.VonNeumannAlgebra.FactorType
import TauCeti.Analysis.Fredholm.Zero
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Compact Operators, the Calkin Algebra, and Fredholm Essential Spectra

This module builds on the compact two-sided ideal `ContinuousLinearMap.compactTwoSidedIdeal`, the
unital Calkin $C^*$-algebra `ContinuousLinearMap.CalkinAlgebra`, the essential norm
`ContinuousLinearMap.essentialNorm`, and the Fredholm essential spectrum
`ContinuousLinearMap.essentialSpectrum` re-exported from
`PaperLib.Analysis.Fredholm.CalkinAlgebra` and `PaperLib.Analysis.Fredholm.EssentialSpectrum`.
It establishes the complex $C^*$-algebraic Calkin--Atkinson consequences, essential normality and
its essential spectral radius formulas, operator-norm density of finite-rank operators in
$\mathcal{K}(H)$, minimality of $\mathcal{K}(H)$ among nonzero closed two-sided ideals of
$\mathcal{B}(H)$, and simplicity of $\mathcal{K}(H)$ as a non-unital $C^*$-algebra.

## Main declarations

### New declarations in this module

- `ContinuousLinearMap.ker_calkinStarAlgHom`, `ContinuousLinearMap.essentialNorm_star_mul_self`,
  `ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff`,
  `ContinuousLinearMap.subsingleton_calkinAlgebra_iff`: kernel of the Calkin $*$-homomorphism,
  `star`-form essential-norm $C^*$-identity, and finite-dimensionality collapse of $\mathcal{Q}(E)$.
- `ContinuousLinearMap.calkin_essentialSpectrum_zero_of_not_finiteDimensional`,
  `ContinuousLinearMap.calkin_essentialSpectrum_eq_empty_of_finiteDimensional`,
  `ContinuousLinearMap.essentialSpectrum_nonempty_iff`: dimension dichotomy for
  $\sigma_{\mathrm{ess}}(T)$.
- `ContinuousLinearMap.IsEssentiallyNormal`,
  `ContinuousLinearMap.isEssentiallyNormal_iff_isStarNormal_calkinMk`,
  `ContinuousLinearMap.IsEssentiallyNormal.spectralRadius_calkinMk_eq_nnnorm`,
  `ContinuousLinearMap.IsEssentiallyNormal.spectralRadius_eq_ofReal_essentialNorm`,
  `ContinuousLinearMap.IsEssentiallyNormal.sSup_norm_essentialSpectrum_eq`: essential normality
  ($T^* T - T T^* \in \mathcal{K}(H)$) and essential spectral radius formulas.
- `ContinuousLinearMap.exists_hasFiniteRange_norm_sub_le`,
  `ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange`,
  `ContinuousLinearMap.compactTwoSidedIdeal_le_of_ne_bot`,
  `ContinuousLinearMap.compactTwoSidedIdeal_ne_bot`,
  `ContinuousLinearMap.eq_bot_or_eq_top_of_isClosed_compactTwoSidedIdeal`: finite-rank density in
  $\mathcal{K}(H)$, minimal nonzero closed two-sided ideal property in $\mathcal{B}(H)$, and
  simplicity of $\mathcal{K}(H)$ as a non-unital $C^*$-algebra.

### Re-exported from `PaperLib.Analysis.Fredholm.{CalkinAlgebra,EssentialSpectrum}`

- `ContinuousLinearMap.compactTwoSidedIdeal`, `ContinuousLinearMap.mem_compactTwoSidedIdeal_iff`,
  `ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal`, `ContinuousLinearMap.CalkinAlgebra`,
  `ContinuousLinearMap.instCStarAlgebraCalkinAlgebra`, `ContinuousLinearMap.calkinMk`,
  `ContinuousLinearMap.calkinStarAlgHom`, `ContinuousLinearMap.essentialNorm`,
  `ContinuousLinearMap.essentialNorm_eq_sInf_norm_add`,
  `ContinuousLinearMap.nontrivial_calkinAlgebra_iff`,
  `ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm`.
- `ContinuousLinearMap.essentialSpectrum`, `ContinuousLinearMap.mem_essentialSpectrum_iff`,
  `ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk`,
  `ContinuousLinearMap.essentialSpectrum_subset_spectrum`,
  `ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator`,
  `ContinuousLinearMap.isCompact_essentialSpectrum`,
  `ContinuousLinearMap.essentialSpectrum_nonempty`.
-/

public section

open Filter Set Topology
open scoped CStarAlgebra ENNReal InnerProductSpace NNReal lp

namespace ContinuousLinearMap

/-! ### Calkin $*$-Homomorphism Kernel, Essential Norm, and Essential Normality -/

section KerCalkin

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The kernel of the Calkin quotient $*$-homomorphism $\pi_{\mathcal{Q}}$ is
`compactTwoSidedIdeal ℂ H`. -/
@[simp]
theorem ker_calkinStarAlgHom :
    TwoSidedIdeal.ker (calkinStarAlgHom H) = compactTwoSidedIdeal ℂ H := by
  ext T
  rw [TwoSidedIdeal.mem_ker, calkinStarAlgHom_apply, calkinMk_eq_zero_iff,
    mem_compactTwoSidedIdeal_iff]

end KerCalkin

section EssentialNormalityDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `star`-form $C^*$-identity for the essential norm on a complex Hilbert space:
`‖T* T‖_ess = ‖T‖_ess ^ 2`. -/
@[simp]
theorem essentialNorm_star_mul_self (T : H →L[ℂ] H) :
    (star T * T).essentialNorm = T.essentialNorm ^ 2 := by
  rw [← norm_calkinMk, map_mul, ← star_calkinMk, norm_star_calkinMk_mul_self]

/-- A bounded operator $T \in \mathcal{B}(H)$ is *essentially normal* if its self-commutator
$T^* T - T T^*$ is compact. -/
def IsEssentiallyNormal (T : H →L[ℂ] H) : Prop :=
  IsCompactOperator ⇑(star T * T - T * star T)

/-- Definitional characterization of `ContinuousLinearMap.IsEssentiallyNormal`: an operator
$T \in \mathcal{B}(H)$ is essentially normal if and only if $T^* T - T T^*$ is compact. -/
@[simp, grind =]
theorem isEssentiallyNormal_iff {T : H →L[ℂ] H} :
    T.IsEssentiallyNormal ↔ IsCompactOperator ⇑(star T * T - T * star T) := Iff.rfl

end EssentialNormalityDef

/-! ### Finite-Dimensionality Dichotomy and Essential Spectral Radius -/

section DimensionDichotomy

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over a locally compact nontrivially normed field $\mathbb{k}$, the identity operator lies in
`compactTwoSidedIdeal 𝕜 E` if and only if $E$ is finite-dimensional. -/
theorem one_mem_compactTwoSidedIdeal_iff :
    (1 : E →L[𝕜] E) ∈ compactTwoSidedIdeal 𝕜 E ↔ FiniteDimensional 𝕜 E := by
  rw [TwoSidedIdeal.one_mem_iff, compactTwoSidedIdeal_eq_top_iff]

/-- Over a locally compact nontrivially normed field $\mathbb{k}$, the Calkin algebra
$\mathcal{Q}(E)$ is subsingleton ($\mathcal{Q}(E) = \{0\}$) if and only if $E$ is
finite-dimensional. -/
theorem subsingleton_calkinAlgebra_iff :
    Subsingleton (CalkinAlgebra 𝕜 E) ↔ FiniteDimensional 𝕜 E := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_calkinAlgebra_iff, not_not]

end DimensionDichotomy

section EssentialSpectrumDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Fredholm essential spectrum of the zero operator on an infinite-dimensional complex Banach
space is $\{0\}$. -/
theorem calkin_essentialSpectrum_zero_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℂ E) :
    essentialSpectrum ℂ (0 : E →L[ℂ] E) = {0} := by
  have : Nontrivial (CalkinAlgebra ℂ E) := nontrivial_calkinAlgebra_of_not_finiteDimensional hE
  rw [essentialSpectrum_eq_spectrum_calkinMk, map_zero, spectrum.zero_eq]

/-- On a finite-dimensional complex Banach space, every bounded operator is Fredholm and hence has
empty essential spectrum. -/
theorem calkin_essentialSpectrum_eq_empty_of_finiteDimensional [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) : essentialSpectrum ℂ T = ∅ := by
  have : Subsingleton (CalkinAlgebra ℂ E) := subsingleton_calkinAlgebra_iff.mpr inferInstance
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  ext μ
  simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact isUnit_of_subsingleton _

/-- On a complex Banach space $E$, the Fredholm essential spectrum $\sigma_{\mathrm{ess}}(T)$ is
nonempty if and only if $E$ is infinite-dimensional. -/
theorem essentialSpectrum_nonempty_iff (T : E →L[ℂ] E) :
    (essentialSpectrum ℂ T).Nonempty ↔ ¬ FiniteDimensional ℂ E := by
  refine ⟨fun hne hfd ↦ ?_, fun hE ↦ essentialSpectrum_nonempty hE T⟩
  rw [calkin_essentialSpectrum_eq_empty_of_finiteDimensional (E := E) T] at hne
  exact Set.not_nonempty_empty hne

end EssentialSpectrumDichotomy

section EssentialNormality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator $T \in \mathcal{B}(H)$ is essentially normal if and only if its Calkin class
$\pi_{\mathcal{Q}}(T)$ is normal in $\mathcal{Q}(H)$. -/
theorem isEssentiallyNormal_iff_isStarNormal_calkinMk {T : H →L[ℂ] H} :
    T.IsEssentiallyNormal ↔ IsStarNormal (calkinMk ℂ H T) := by
  rw [isEssentiallyNormal_iff, isStarNormal_iff, commute_iff_eq, star_calkinMk,
    ← map_mul, ← map_mul, calkinMk_eq_iff]

/-- Every normal bounded operator on $H$ is essentially normal. -/
theorem IsEssentiallyNormal.of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T] :
    T.IsEssentiallyNormal := by
  rw [isEssentiallyNormal_iff_isStarNormal_calkinMk, ← calkinStarAlgHom_apply]
  infer_instance

/-- Every compact operator is essentially normal. -/
theorem _root_.IsCompactOperator.isEssentiallyNormal {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) : K.IsEssentiallyNormal := by
  rw [isEssentiallyNormal_iff_isStarNormal_calkinMk, calkinMk_eq_zero_iff.mpr hK]
  infer_instance

/-- Essential normality is invariant under compact perturbations. -/
theorem IsEssentiallyNormal.add_of_isCompactOperator {T K : H →L[ℂ] H}
    (hT : T.IsEssentiallyNormal) (hK : IsCompactOperator K) : (T + K).IsEssentiallyNormal := by
  rw [isEssentiallyNormal_iff_isStarNormal_calkinMk, map_add, calkinMk_eq_zero_iff.mpr hK,
    add_zero]
  exact isEssentiallyNormal_iff_isStarNormal_calkinMk.mp hT

/-- Essential normality is preserved under Hilbert-space adjoints. -/
theorem IsEssentiallyNormal.star {T : H →L[ℂ] H} (hT : T.IsEssentiallyNormal) :
    (star T).IsEssentiallyNormal := by
  rw [isEssentiallyNormal_iff_isStarNormal_calkinMk, ← star_calkinMk]
  have : IsStarNormal (calkinMk ℂ H T) := isEssentiallyNormal_iff_isStarNormal_calkinMk.mp hT
  infer_instance

/-- For an essentially normal operator $T \in \mathcal{B}(H)$, the spectral radius of its Calkin
class $\pi_{\mathcal{Q}}(T)$ equals $\|\pi_{\mathcal{Q}}(T)\|_+$. -/
theorem IsEssentiallyNormal.spectralRadius_calkinMk_eq_nnnorm {T : H →L[ℂ] H}
    (hT : T.IsEssentiallyNormal) :
    spectralRadius ℂ (calkinMk ℂ H T) = (‖calkinMk ℂ H T‖₊ : ℝ≥0∞) := by
  have : IsStarNormal (calkinMk ℂ H T) := isEssentiallyNormal_iff_isStarNormal_calkinMk.mp hT
  exact IsStarNormal.spectralRadius_eq_nnNorm (calkinMk ℂ H T)

/-- For an essentially normal operator $T \in \mathcal{B}(H)$, the spectral radius of its Calkin
class $\pi_{\mathcal{Q}}(T)$ equals `ENNReal.ofReal T.essentialNorm`. -/
theorem IsEssentiallyNormal.spectralRadius_eq_ofReal_essentialNorm
    {T : H →L[ℂ] H} (hT : T.IsEssentiallyNormal) :
    spectralRadius ℂ (calkinMk ℂ H T) = ENNReal.ofReal T.essentialNorm := by
  rw [hT.spectralRadius_calkinMk_eq_nnnorm, ← norm_calkinMk, ← coe_nnNorm,
    ENNReal.ofReal_coe_nnreal]

/-- On an infinite-dimensional complex Hilbert space, for every essentially normal operator
$T \in \mathcal{B}(H)$, the supremum $\sup_{\mu \in \sigma_{\mathrm{ess}}(T)} |\mu|$ over the
nonempty compact Fredholm essential spectrum equals $\|T\|_{\mathrm{ess}}$. -/
theorem IsEssentiallyNormal.sSup_norm_essentialSpectrum_eq
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : T.IsEssentiallyNormal) :
    sSup ((fun μ : ℂ ↦ ‖μ‖) '' essentialSpectrum ℂ T) = T.essentialNorm := by
  have hne : (essentialSpectrum ℂ T).Nonempty := essentialSpectrum_nonempty hH T
  have hspec_ne : (spectrum ℂ (calkinMk ℂ H T)).Nonempty :=
    essentialSpectrum_eq_spectrum_calkinMk T ▸ hne
  obtain ⟨μ₀, hμ₀, hmax⟩ :=
    exists_eNorm_spectrum_eq_spectralRadius_of_nonempty (𝕜 := ℂ) hspec_ne
  have hrad := hT.spectralRadius_calkinMk_eq_nnnorm
  have hnn : ‖μ₀‖₊ = ‖calkinMk ℂ H T‖₊ := ENNReal.coe_inj.mp (hmax.trans hrad)
  have hμ₀_ess : μ₀ ∈ essentialSpectrum ℂ T :=
    (essentialSpectrum_eq_spectrum_calkinMk T).symm ▸ hμ₀
  have hμ₀_norm : ‖μ₀‖ = T.essentialNorm :=
    (congrArg NNReal.toReal hnn).trans (norm_calkinMk T)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rw [essentialSpectrum_eq_spectrum_calkinMk] at hμ
    have hμq : μ ∈ quasispectrum ℂ (calkinMk ℂ H T) :=
      spectrum_subset_quasispectrum ℂ (calkinMk ℂ H T) hμ
    have hle_enn : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (calkinMk ℂ H T) :=
      le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ (calkinMk ℂ H T)) ↦ (‖k‖₊ : ℝ≥0∞))
        μ hμq
    rw [hrad, ENNReal.coe_le_coe] at hle_enn
    exact (NNReal.coe_le_coe.mpr hle_enn).trans_eq (norm_calkinMk T)
  · rw [← hμ₀_norm]
    exact le_csSup ((isCompact_essentialSpectrum T).image continuous_norm).bddAbove
      (Set.mem_image_of_mem _ hμ₀_ess)

end EssentialNormality

/-! ### Finite-Rank Density, Minimal Nonzero Closed Ideal, and Simplicity of $\mathcal{K}(H)$ -/

section FiniteRankApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every compact operator $K \in \mathcal{K}(H)$ into an inner product space can be approximated
within any $\varepsilon > 0$ in operator norm by a bounded finite-rank operator $P_W K$, where
$P_W$ is the orthogonal projection onto a finite-dimensional subspace $W \subseteq H$. -/
theorem exists_hasFiniteRange_norm_sub_le {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : H →L[ℂ] H, (R : H →ₗ[ℂ] H).HasFiniteRange ∧ ‖K - R‖ ≤ ε := by
  obtain ⟨W, hW, hnorm⟩ := K.exists_finiteDimensional_quotient_norm_le hK hε
  refine ⟨W.starProjection.comp K, ?_, ?_⟩
  · have hrange :
        LinearMap.range ((W.starProjection.comp K : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ W :=
      (LinearMap.range_comp_le_range _ _).trans (by simp)
    have : FiniteDimensional ℂ
        (LinearMap.range ((W.starProjection.comp K : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      Submodule.finiteDimensional_of_le hrange
    exact (Submodule.fg_iff_finiteDimensional _).mpr this
  · refine (opNorm_le_bound _ (norm_nonneg (W.mkQL.comp K)) fun x ↦ ?_).trans hnorm
    have hdist : ‖(K - W.starProjection.comp K) x‖ = ‖(W.mkQL.comp K) x‖ := by
      calc
        ‖(K - W.starProjection.comp K) x‖ = dist (K x) (W.starProjection (K x)) := by
          simp [dist_eq_norm]
        _ = Metric.infDist (K x) W := Submodule.dist_starProjection_eq_infDist W (K x)
        _ = ‖(Submodule.Quotient.mk (K x) : H ⧸ W)‖ :=
          (QuotientAddGroup.norm_mk (S := W.toAddSubgroup) (K x)).symm
        _ = ‖(W.mkQL.comp K) x‖ := rfl
    rw [hdist]
    exact (W.mkQL.comp K).le_opNorm x

end FiniteRankApprox

section FiniteRankClosure

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On any complex Hilbert space $H$, the compact operator ideal $\mathcal{K}(H)$ equals the
operator-norm closure of the bounded finite-rank operators. -/
theorem coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange :
    (compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) =
      closure {R : H →L[ℂ] H | (R : H →ₗ[ℂ] H).HasFiniteRange} := by
  refine Subset.antisymm ?_ ?_
  · intro K hK
    rw [SetLike.mem_coe, mem_compactTwoSidedIdeal_iff] at hK
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨R, hR, hKR⟩ := exists_hasFiniteRange_norm_sub_le hK (half_pos hε)
    refine ⟨R, hR, ?_⟩
    rw [dist_eq_norm]
    exact hKR.trans_lt (half_lt_self hε)
  · refine closure_minimal ?_ instIsClosedCompactTwoSidedIdeal
    intro R hR
    rw [SetLike.mem_coe, mem_compactTwoSidedIdeal_iff]
    exact hR.isCompactOperator

end FiniteRankClosure

section Simplicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nonzero closed two-sided ideal $I \triangleleft \mathcal{B}(H)$ contains the compact
operator ideal $\mathcal{K}(H)$. -/
theorem compactTwoSidedIdeal_le_of_ne_bot {I : TwoSidedIdeal (H →L[ℂ] H)}
    [hI_closed : IsClosed (I : Set (H →L[ℂ] H))] (hI : I ≠ ⊥) :
    compactTwoSidedIdeal ℂ H ≤ I := by
  change (compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ (I : Set (H →L[ℂ] H))
  rw [coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange H]
  exact closure_minimal (fun _ hR ↦ mem_of_hasFiniteRange_of_ne_bot hI hR) hI_closed

/-- Simplicity of $\mathcal{K}(H)$ as a non-unital $C^*$-algebra: every closed two-sided ideal
$J \triangleleft \mathcal{K}(H)$ is either $\bot$ or $\top$. -/
theorem eq_bot_or_eq_top_of_isClosed_compactTwoSidedIdeal
    (J : TwoSidedIdeal (compactTwoSidedIdeal ℂ H))
    [IsClosed (J : Set (compactTwoSidedIdeal ℂ H))] :
    J = ⊥ ∨ J = ⊤ := by
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · refine Or.inr ?_
    have hamb_ne : J.toAmbient ≠ ⊥ := mt J.toAmbient_eq_bot_iff.mp hJ
    have hle : compactTwoSidedIdeal ℂ H ≤ J.toAmbient :=
      compactTwoSidedIdeal_le_of_ne_bot hamb_ne
    ext K
    simp only [TwoSidedIdeal.mem_top, iff_true]
    exact J.coe_mem_toAmbient_iff.mp (hle K.property)

end Simplicity

section CompactIdealNeBot

private lemma hasFiniteRange_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) :
    ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hfactor : ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (toSpanSingleton ℂ u).toLinearMap ∘ₗ (innerSL ℂ v).toLinearMap := rfl
  rw [hfactor]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- On a nontrivial complex inner product space $H \neq \{0\}$, the compact operator ideal
$\mathcal{K}(H)$ is nonzero; when $H$ is complete, $\mathcal{K}(H)$ is therefore the unique
minimal nonzero closed two-sided ideal of $\mathcal{B}(H)$. -/
theorem compactTwoSidedIdeal_ne_bot : compactTwoSidedIdeal ℂ H ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  intro hbot
  have hmem : InnerProductSpace.rankOne ℂ x x ∈ compactTwoSidedIdeal ℂ H :=
    mem_compactTwoSidedIdeal_iff.mpr (hasFiniteRange_rankOne x x).isCompactOperator
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  exact InnerProductSpace.rankOne_ne_zero hx hx hmem

end CompactIdealNeBot

/-! ### Concrete Separation and Non-Vacuity Witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section Witnesses

private noncomputable def l2BasisVec (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1

private lemma l2BasisVec_apply (n m : ℕ) :
    l2BasisVec n m = Pi.single (M := fun _ : ℕ ↦ ℂ) n (1 : ℂ) m :=
  lp.single_apply (E := fun _ : ℕ ↦ ℂ) 2 n 1 m

private lemma orthonormal_l2BasisVec : Orthonormal ℂ l2BasisVec := by
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · dsimp only [l2BasisVec]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := (2 : ℝ≥0∞)) (by norm_num) n 1,
      norm_one]
  · dsimp only [l2BasisVec]
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]

private noncomputable def evenSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ if Even n then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    change ‖if Even n then (1 : ℂ) else 0‖ ≤ 1
    by_cases h : Even n <;> simp [h]⟩⟩

private lemma evenSeq_even (k : ℕ) : evenSeq (2 * k) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, by ring⟩ h

private lemma evenSeq_odd (k : ℕ) : evenSeq (2 * k + 1) = 0 :=
  ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ by omega

private noncomputable def l2EvenShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  PaperLib.Analysis.VonNeumannAlgebra.rightShift.toContinuousLinearMap * lp.diagonalCLM (p :=
    2) evenSeq

private lemma l2EvenShift_apply_basis_even (k : ℕ) :
    l2EvenShift (l2BasisVec (2 * k)) = l2BasisVec (2 * k + 1) := by
  have hd : lp.diagonalCLM (p := 2) evenSeq (l2BasisVec (2 * k)) = l2BasisVec (2 * k) := by
    dsimp only [l2BasisVec]
    rw [lp.diagonalCLM_single, evenSeq_even, one_mul]
  rw [l2EvenShift, mul_def, comp_apply, hd]
  apply lp.ext
  funext n
  rcases n with _ | m
  · rw [PaperLib.Analysis.VonNeumannAlgebra.rightShift.coe_toContinuousLinearMap,
    PaperLib.Analysis.VonNeumannAlgebra.rightShift_apply_zero, l2BasisVec_apply,
      Pi.single_eq_of_ne (by omega)]
  · rw [PaperLib.Analysis.VonNeumannAlgebra.rightShift.coe_toContinuousLinearMap,
    PaperLib.Analysis.VonNeumannAlgebra.rightShift_apply_succ, l2BasisVec_apply,
      l2BasisVec_apply]
    by_cases h : m = 2 * k
    · subst h; simp
    · rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) (i := 2 * k) (i' := m) h,
        Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) (i := 2 * k + 1) (i' := m + 1) (by omega)]

private lemma star_l2EvenShift_apply_basis_even (k : ℕ) :
    (star l2EvenShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (l2BasisVec (2 * k)) = 0 := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [star_eq_adjoint, adjoint_inner_right, inner_zero_right, l2BasisVec, lp.inner_single_right]
  have hg : l2EvenShift g (2 * k) = 0 := by
    rw [l2EvenShift, mul_def, comp_apply]
    rcases k with _ | k'
    · rw [PaperLib.Analysis.VonNeumannAlgebra.rightShift.coe_toContinuousLinearMap]
      exact PaperLib.Analysis.VonNeumannAlgebra.rightShift_apply_zero _
    · have h2k : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [h2k, PaperLib.Analysis.VonNeumannAlgebra.rightShift.coe_toContinuousLinearMap,
        PaperLib.Analysis.VonNeumannAlgebra.rightShift_apply_succ,
        lp.diagonalCLM_apply, evenSeq_odd, zero_mul]
  rw [hg, inner_zero_left]

private lemma not_isEssentiallyNormal_l2EvenShift : ¬ l2EvenShift.IsEssentiallyNormal := by
  rw [isEssentiallyNormal_iff]
  intro hK
  let C : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    star l2EvenShift * l2EvenShift - l2EvenShift * star l2EvenShift
  have hKC :
      IsCompactOperator (C : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    hK
  have hC_even (k : ℕ) : C (l2BasisVec (2 * k)) = l2BasisVec (2 * k) := by
    have h1 : (star l2EvenShift * l2EvenShift) (l2BasisVec (2 * k)) = l2BasisVec (2 * k) := by
      refine ext_inner_left ℂ fun g ↦ ?_
      rw [mul_def, comp_apply, star_eq_adjoint, adjoint_inner_right, l2EvenShift_apply_basis_even]
      dsimp only [l2BasisVec]
      rw [lp.inner_single_right, lp.inner_single_right, l2EvenShift, mul_def, comp_apply,
        PaperLib.Analysis.VonNeumannAlgebra.rightShift.coe_toContinuousLinearMap,
          PaperLib.Analysis.VonNeumannAlgebra.rightShift_apply_succ,
        lp.diagonalCLM_apply, evenSeq_even, one_mul]
    have h2 : (l2EvenShift * star l2EvenShift) (l2BasisVec (2 * k)) = 0 := by
      rw [mul_def, comp_apply, star_l2EvenShift_apply_basis_even, map_zero]
    rw [sub_apply, h1, h2, sub_zero]
  have hu : ∀ k : ℕ, ‖l2BasisVec (2 * k)‖ ≤ 1 :=
    fun k ↦ (orthonormal_l2BasisVec.1 (2 * k)).le
  obtain ⟨m, n, hmn, hdist⟩ := hKC.exists_dist_lt_of_norm_le hu zero_lt_one
  change dist (C (l2BasisVec (2 * m))) (C (l2BasisVec (2 * n))) < 1 at hdist
  rw [hC_even m, hC_even n] at hdist
  have hne : 2 * m ≠ 2 * n := by omega
  have hsq : dist (l2BasisVec (2 * m)) (l2BasisVec (2 * n)) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℂ, orthonormal_l2BasisVec.1 (2 * m),
      orthonormal_l2BasisVec.1 (2 * n), orthonormal_l2BasisVec.2 hne, RCLike.zero_re, mul_zero,
      sub_zero]
    norm_num
  nlinarith [dist_nonneg (x := l2BasisVec (2 * m)) (y := l2BasisVec (2 * n))]

/-- Positive and negative witnesses on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{C})$:
1. nonzero compact vs non-compact operators (`compactTwoSidedIdeal`);
2. Fredholm vs non-Fredholm operators (`IsFredholm` / Calkin invertibility);
3. essentially normal vs non-essentially-normal operators (`IsEssentiallyNormal`). -/
theorem exists_witnesses_lp_nat_two :
    (∃ K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      K ≠ 0 ∧ K ∈ compactTwoSidedIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
    (∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      T ∉ compactTwoSidedIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
    (∃ F : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      F.IsFredholm ∧ IsUnit (calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) F)) ∧
    (∃ G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ G.IsFredholm ∧ (essentialSpectrum ℂ G).Nonempty) ∧
    (∃ N : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      N ∉ compactTwoSidedIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧ N.IsEssentiallyNormal) ∧
    (∃ S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ S.IsEssentiallyNormal) := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    nontrivial_calkinAlgebra_iff.mp inferInstance
  have he0_ne : l2BasisVec 0 ≠ 0 := by
    intro h0
    have hnorm := orthonormal_l2BasisVec.1 0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have h1_not_cpt : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∉
      compactTwoSidedIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [one_mem_compactTwoSidedIdeal_iff]
    exact hinf
  refine ⟨?_, ⟨1, h1_not_cpt⟩, ?_, ?_, ?_,
    ⟨l2EvenShift, not_isEssentiallyNormal_l2EvenShift⟩⟩
  · exact ⟨InnerProductSpace.rankOne ℂ (l2BasisVec 0) (l2BasisVec 0),
      InnerProductSpace.rankOne_ne_zero he0_ne he0_ne,
      mem_compactTwoSidedIdeal_iff.mpr
        (hasFiniteRange_rankOne (l2BasisVec 0) (l2BasisVec 0)).isCompactOperator⟩
  · refine ⟨1, ContinuousLinearMap.IsFredholm.id, ?_⟩
    rw [map_one]
    exact isUnit_one
  · refine ⟨0, ?_, essentialSpectrum_nonempty hinf 0⟩
    rw [TauCeti.isFredholm_zero_iff]
    exact fun ⟨hfd, _⟩ ↦ hinf hfd
  · exact ⟨1, h1_not_cpt, IsEssentiallyNormal.of_isStarNormal 1⟩

end Witnesses

end ContinuousLinearMap

end
