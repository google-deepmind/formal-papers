module

public import PaperLib.Algebra.Module.AscentDescent
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.Schwartz

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Semi-Fredholm Operators, Extended Index, and Kato Perturbation Stability

This module develops upper and lower semi-Fredholm operators, the extended Fredholm index in
`EReal`, Hilbert-space adjoint duality, and Kato's perturbation and compact-invariance theorems on
`Mathlib.Analysis.Normed.Operator.Fredholm.Basic`, `TauCeti.Analysis.Fredholm.*`, and
`PaperLib.Algebra.Module.AscentDescent`:

1. **Semi-Fredholm predicates and extended index** (`IsUpperSemiFredholm`, `IsLowerSemiFredholm`,
   `HasClosedFiniteCoker`, `nullity`, `deficiency`, `extendedIndex`).
2. **Banach criteria, composition, and Hilbert duality** (`IsUpperSemiFredholm.comp`,
   `HasClosedFiniteCoker.comp`, `isUpperSemiFredholm_adjoint_iff`, `extendedIndex_adjoint`).
3. **Kato perturbation stability, compact invariance, and shift witnesses**
   (`IsUpperSemiFredholm.exists_pos_norm_sub_lt`, `HasClosedFiniteCoker.exists_pos_norm_sub_lt`,
   `IsUpperSemiFredholm.add_of_isCompactOperator`, `lpDoubleShift`).

## Main declarations

- `ContinuousLinearMap.IsUpperSemiFredholm`, `ContinuousLinearMap.IsLowerSemiFredholm`,
  `ContinuousLinearMap.HasClosedFiniteCoker`, `ContinuousLinearMap.nullity`,
  `ContinuousLinearMap.deficiency`, `ContinuousLinearMap.extendedIndex`
- `ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff`, `ContinuousLinearMap.extendedIndex_adjoint`
- `ContinuousLinearMap.IsUpperSemiFredholm.exists_pos_norm_sub_lt`,
  `ContinuousLinearMap.HasClosedFiniteCoker.exists_pos_norm_sub_lt`,
  `ContinuousLinearMap.lpDoubleShift`

## References

* Nikola Sarajlija, *Invertibility properties of operator matrices on Hilbert spaces*,
  arXiv:2112.02350 (2021) (source licensed under CC BY 4.0).
-/

open Module Submodule Topology Filter
open scoped ENNReal NNReal InnerProduct

namespace ContinuousLinearMap
@[expose] public noncomputable section
/-! ### 1. Semi-Fredholm Predicates, Nullity, Deficiency, and Extended Index -/

section Defs
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- Upper semi-Fredholm predicate ($T \in \Phi_+(E, F)$): strict map with closed range and
finite-dimensional topologically complemented kernel. -/
structure IsUpperSemiFredholm (T : E →L[𝕜] F) : Prop where
  /-- `T` is a strict morphism onto its range. -/
  isStrictMap : IsStrictMap T
  /-- The range of `T` is closed in `F`. -/
  isClosed_range : IsClosed (T.range : Set F)
  /-- The kernel of `T` is finite-dimensional over `𝕜`. -/
  finite_ker : FiniteDimensional 𝕜 T.ker
  /-- The kernel of `T` admits a closed topological complement in `E`. -/
  closedComplemented_ker : T.ker.ClosedComplemented

/-- Characterization of `IsUpperSemiFredholm` by its four defining fields. -/
@[simp, grind =] theorem isUpperSemiFredholm_iff (T : E →L[𝕜] F) :
    T.IsUpperSemiFredholm ↔ IsStrictMap T ∧ IsClosed (T.range : Set F) ∧
      FiniteDimensional 𝕜 T.ker ∧ T.ker.ClosedComplemented :=
  ⟨fun h ↦ ⟨h.isStrictMap, h.isClosed_range, h.finite_ker, h.closedComplemented_ker⟩, fun ⟨h1, h2,
      h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Lower semi-Fredholm predicate ($T \in \Phi_-(E, F)$): strict map with closed
finite-codimension range and topologically complemented kernel. -/
structure IsLowerSemiFredholm (T : E →L[𝕜] F) : Prop where
  /-- `T` is a strict morphism onto its range. -/
  isStrictMap : IsStrictMap T
  /-- The range of `T` is closed in `F`. -/
  isClosed_range : IsClosed (T.range : Set F)
  /-- The range of `T` has finite codimension in `F`. -/
  finite_coker : T.range.CoFG
  /-- The kernel of `T` admits a closed topological complement in `E`. -/
  closedComplemented_ker : T.ker.ClosedComplemented

/-- Characterization of `IsLowerSemiFredholm` by its four defining fields. -/
@[simp, grind =] theorem isLowerSemiFredholm_iff (T : E →L[𝕜] F) :
    T.IsLowerSemiFredholm ↔ IsStrictMap T ∧ IsClosed (T.range : Set F) ∧
      T.range.CoFG ∧ T.ker.ClosedComplemented :=
  ⟨fun h ↦ ⟨h.isStrictMap, h.isClosed_range, h.finite_coker, h.closedComplemented_ker⟩, fun ⟨h1,
      h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Closed finite-codimension range predicate ($T \in \widetilde{\Phi}_-(E, F)$): strict map
with closed range of finite codimension, without requiring a complement for $\ker T$. -/
structure HasClosedFiniteCoker (T : E →L[𝕜] F) : Prop where
  /-- `T` is a strict morphism onto its range. -/
  isStrictMap : IsStrictMap T
  /-- The range of `T` is closed in `F`. -/
  isClosed_range : IsClosed (T.range : Set F)
  /-- The range of `T` has finite codimension in `F`. -/
  finite_coker : T.range.CoFG

/-- Characterization of `HasClosedFiniteCoker` by strictness, closed range, and finite
codimension. -/
@[simp, grind =] theorem hasClosedFiniteCoker_iff (T : E →L[𝕜] F) :
    T.HasClosedFiniteCoker ↔ IsStrictMap T ∧ IsClosed (T.range : Set F) ∧ T.range.CoFG :=
  ⟨fun h ↦ ⟨h.isStrictMap, h.isClosed_range, h.finite_coker⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every lower semi-Fredholm operator has closed finite-codimension range. -/
theorem IsLowerSemiFredholm.hasClosedFiniteCoker {T : E →L[𝕜] F} (hT : T.IsLowerSemiFredholm) :
    T.HasClosedFiniteCoker := ⟨hT.isStrictMap, hT.isClosed_range, hT.finite_coker⟩

/-- Every Fredholm operator is upper semi-Fredholm. -/
theorem IsFredholm.isUpperSemiFredholm {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.IsUpperSemiFredholm :=
        ⟨hT.isStrictMap, hT.isClosed_range, hT.finite_ker, hT.closedComplemented_ker⟩

/-- Every Fredholm operator is lower semi-Fredholm. -/
theorem IsFredholm.isLowerSemiFredholm {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.IsLowerSemiFredholm :=
        ⟨hT.isStrictMap, hT.isClosed_range, hT.finite_coker, hT.closedComplemented_ker⟩

/-- Every Fredholm operator has closed finite-codimension range. -/
theorem IsFredholm.hasClosedFiniteCoker {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.HasClosedFiniteCoker := ⟨hT.isStrictMap, hT.isClosed_range, hT.finite_coker⟩

/-- Fredholm decomposition: $T \in \Phi(E, F) \iff T \in \Phi_+(E, F) \cap \widetilde{\Phi}_-$. -/
theorem isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker (T : E →L[𝕜] F) :
    T.IsFredholm ↔ T.IsUpperSemiFredholm ∧ T.HasClosedFiniteCoker :=
  ⟨fun h ↦ ⟨h.isUpperSemiFredholm, h.hasClosedFiniteCoker⟩,
    fun ⟨hu, hl⟩ ↦ ⟨hu.isStrictMap, hu.isClosed_range, hu.finite_ker, hl.finite_coker,
        hu.closedComplemented_ker⟩⟩

/-- Fredholm decomposition: $T \in \Phi(E, F) \iff T \in \Phi_+(E, F) \cap \Phi_-(E, F)$. -/
theorem isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm (T : E →L[𝕜] F) :
    T.IsFredholm ↔ T.IsUpperSemiFredholm ∧ T.IsLowerSemiFredholm :=
  ⟨fun h ↦ ⟨h.isUpperSemiFredholm, h.isLowerSemiFredholm⟩,
    fun ⟨hu, hl⟩ ↦ ⟨hu.isStrictMap, hu.isClosed_range, hu.finite_ker, hl.finite_coker,
        hu.closedComplemented_ker⟩⟩

/-- The *nullity* $\alpha(T) = \dim_{\mathbb{K}}(\ker T) \in \mathbb{N}_\infty$ of a continuous
linear map $T \colon E \to F$, delegating to `LinearMap.nullity`. -/
def nullity (T : E →L[𝕜] F) : ℕ∞ := (T : E →ₗ[𝕜] F).nullity

/-- Definitional unfolding of `ContinuousLinearMap.nullity`. -/
theorem nullity_def (T : E →L[𝕜] F) : T.nullity = (T : E →ₗ[𝕜] F).nullity := rfl

/-- The *deficiency* $\beta(T) = \dim_{\mathbb{K}}(F / \mathrm{ran}\,T) \in \mathbb{N}_\infty$ of a
continuous linear map $T \colon E \to F$, delegating to `LinearMap.deficiency`. -/
def deficiency (T : E →L[𝕜] F) : ℕ∞ := (T : E →ₗ[𝕜] F).deficiency

/-- Definitional unfolding of `ContinuousLinearMap.deficiency`. -/
theorem deficiency_def (T : E →L[𝕜] F) : T.deficiency = (T : E →ₗ[𝕜] F).deficiency := rfl

/-- The nullity $\alpha(T)$ is finite if and only if $\ker T$ is finite-dimensional. -/
theorem nullity_lt_top_iff (T : E →L[𝕜] F) : T.nullity < ⊤ ↔ FiniteDimensional 𝕜 T.ker :=
  LinearMap.nullity_lt_top_iff (T : E →ₗ[𝕜] F)

/-- The deficiency $\beta(T)$ is finite if and only if $\mathrm{ran}\,T$ has finite codimension. -/
theorem deficiency_lt_top_iff (T : E →L[𝕜] F) : T.deficiency < ⊤ ↔ T.range.CoFG :=
  LinearMap.deficiency_lt_top_iff (T : E →ₗ[𝕜] F)

/-- The nullity $\alpha(T)$ is infinite (`⊤`) iff $\ker T$ is not finite-dimensional. -/
@[simp, grind =] theorem nullity_eq_top_iff (T : E →L[𝕜] F) :
    T.nullity = ⊤ ↔ ¬ FiniteDimensional 𝕜 T.ker := LinearMap.nullity_eq_top_iff (T : E →ₗ[𝕜] F)

/-- The deficiency $\beta(T)$ is infinite (`⊤`) iff $\mathrm{ran}\,T$ does not have finite
codimension. -/
@[simp, grind =] theorem deficiency_eq_top_iff (T : E →L[𝕜] F) :
    T.deficiency = ⊤ ↔ ¬ T.range.CoFG := LinearMap.deficiency_eq_top_iff (T : E →ₗ[𝕜] F)

/-- The nullity $\alpha(T)$ vanishes iff $\ker T = \bot$. -/
@[simp, grind =] theorem nullity_eq_zero_iff (T : E →L[𝕜] F) : T.nullity = 0 ↔ T.ker = ⊥ :=
  LinearMap.nullity_eq_zero_iff (T : E →ₗ[𝕜] F)

/-- The deficiency $\beta(T)$ vanishes iff $\mathrm{ran}\,T = \top$. -/
@[simp, grind =] theorem deficiency_eq_zero_iff (T : E →L[𝕜] F) : T.deficiency = 0 ↔ T.range = ⊤ :=
  LinearMap.deficiency_eq_zero_iff (T : E →ₗ[𝕜] F)

/-- Subadditivity of nullity under composition: $\alpha(S T) \le \alpha(T) + \alpha(S)$. -/
theorem nullity_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S.comp T).nullity ≤ T.nullity + S.nullity := by
  let f : E →ₗ[𝕜] F := T; let g : F →ₗ[𝕜] G := S
  change (g ∘ₗ f).nullity ≤ f.nullity + g.nullity
  by_cases hT : f.HasFiniteKernel
  · by_cases hS : g.HasFiniteKernel
    · have : FiniteDimensional 𝕜 f.ker := hT; have : FiniteDimensional 𝕜 g.ker := hS
      have hcomp : (g ∘ₗ f).HasFiniteKernel := hS.comp hT
      have : FiniteDimensional 𝕜 (g ∘ₗ f).ker := hcomp
      let φ : (g ∘ₗ f).ker →ₗ[𝕜] g.ker := f.restrict fun x hx ↦ by simpa using hx
      have hker : LinearMap.ker φ =
          LinearMap.range (Submodule.inclusion (LinearMap.ker_le_ker_comp f g)) := by
        ext ⟨x, hx⟩; refine ⟨fun h ↦ ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, fun ⟨⟨a, ha⟩, hax⟩ ↦ ?_⟩
        have hxa : x = a := congrArg Subtype.val hax.symm; exact Subtype.ext (hxa ▸ ha)
      have h1 := φ.finrank_range_add_finrank_ker
      have h2 : Module.finrank 𝕜 (LinearMap.range φ) ≤ Module.finrank 𝕜 g.ker :=
        Submodule.finrank_le _
      have h3 : Module.finrank 𝕜 (LinearMap.ker φ) = Module.finrank 𝕜 f.ker := by
        rw [hker]
        exact (LinearEquiv.ofInjective _ (Submodule.inclusion_injective _)).finrank_eq.symm
      have hle : Module.finrank 𝕜 (g ∘ₗ f).ker ≤
          Module.finrank 𝕜 f.ker + Module.finrank 𝕜 g.ker := by omega
      rw [← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hcomp).ne,
        ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hT).ne,
        ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hS).ne,
        LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_nullity_eq_finrank,
        LinearMap.toNat_nullity_eq_finrank]
      exact_mod_cast hle
    · rw [(LinearMap.nullity_eq_top_iff g).mpr hS, add_top]; exact le_top
  · rw [(LinearMap.nullity_eq_top_iff f).mpr hT, top_add]; exact le_top

/-- Subadditivity of deficiency under composition: $\beta(S T) \le \beta(S) + \beta(T)$. -/
theorem deficiency_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S.comp T).deficiency ≤ S.deficiency + T.deficiency := by
  let f : E →ₗ[𝕜] F := T; let g : F →ₗ[𝕜] G := S
  change (g ∘ₗ f).deficiency ≤ g.deficiency + f.deficiency
  by_cases hT : f.HasFiniteCokernel
  · by_cases hS : g.HasFiniteCokernel
    · have : FiniteDimensional 𝕜 (F ⧸ f.range) := hT; have : FiniteDimensional 𝕜 (G ⧸ g.range) := hS
      have hcomp : (g ∘ₗ f).HasFiniteCokernel := hS.comp hT
      have : FiniteDimensional 𝕜 (G ⧸ (g ∘ₗ f).range) := hcomp
      have aux : f.range ≤ Submodule.comap g (g ∘ₗ f).range := by
        rw [← Submodule.map_le_iff_le_comap, LinearMap.range_comp]
      let f₃ : (F ⧸ f.range) →ₗ[𝕜] G ⧸ (g ∘ₗ f).range := f.range.mapQ (g ∘ₗ f).range g aux
      let f₄ : (G ⧸ (g ∘ₗ f).range) →ₗ[𝕜] G ⧸ g.range :=
        Submodule.factor (LinearMap.range_comp_le_range f g)
      have hker : LinearMap.ker f₄ = LinearMap.range f₃ := by
        change LinearMap.ker ((g ∘ₗ f).range.mapQ g.range LinearMap.id _) = LinearMap.range f₃
        rw [Submodule.ker_mapQ, Submodule.comap_id, Submodule.range_mapQ, LinearMap.range_comp]
      have h1 := f₄.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective _), finrank_top, hker] at h1
      have h2 := LinearMap.finrank_range_le f₃
      have hle : Module.finrank 𝕜 (G ⧸ (g ∘ₗ f).range) ≤
          Module.finrank 𝕜 (G ⧸ g.range) + Module.finrank 𝕜 (F ⧸ f.range) := by omega
      rw [← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hcomp).ne,
        ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hS).ne,
        ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hT).ne,
        LinearMap.toNat_deficiency_eq_finrank, LinearMap.toNat_deficiency_eq_finrank,
        LinearMap.toNat_deficiency_eq_finrank]
      exact_mod_cast hle
    · rw [(LinearMap.deficiency_eq_top_iff g).mpr hS, top_add]; exact le_top
  · rw [(LinearMap.deficiency_eq_top_iff f).mpr hT, add_top]; exact le_top

/-- The *extended Fredholm index* $\mathrm{ind}_{\mathrm{ext}}(T) \in$ `EReal` of $T$:
`(T.index : ℝ)` when both defects are finite, `⊥` when $\alpha(T) < \infty = \beta(T)$, `⊤` when
$\alpha(T) = \infty > \beta(T)$, and `0` when both defects are infinite. -/
def extendedIndex (T : E →L[𝕜] F) : EReal := by
  classical
  exact if FiniteDimensional 𝕜 T.ker then
    if T.range.CoFG then ((T.index : ℝ) : EReal) else ⊥
  else if T.range.CoFG then ⊤ else 0

/-- Definitional unfolding of `ContinuousLinearMap.extendedIndex`. -/
theorem extendedIndex_def (T : E →L[𝕜] F) :
    T.extendedIndex =
      have := Classical.propDecidable
      if FiniteDimensional 𝕜 T.ker then
        if T.range.CoFG then ((T.index : ℝ) : EReal) else ⊥
      else if T.range.CoFG then ⊤ else 0 := by classical rfl

/-- On an operator with finite-dimensional kernel and cokernel, `extendedIndex` agrees with
`(T.index : ℝ)`. -/
theorem extendedIndex_of_finite_ker_coker {T : E →L[𝕜] F}
    (hker : FiniteDimensional 𝕜 T.ker) (hcoker : T.range.CoFG) :
    T.extendedIndex = ((T.index : ℝ) : EReal) := by
  classical simp [extendedIndex_def, hker, hcoker]

/-- On a Fredholm operator, the extended Fredholm index agrees with the integer Fredholm index. -/
@[simp, grind =] theorem extendedIndex_of_isFredholm {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.extendedIndex = ((T.index : ℝ) : EReal) :=
  extendedIndex_of_finite_ker_coker hT.finite_ker hT.finite_coker

/-- The extended Fredholm index equals `-∞` (`⊥`) iff `ker T` is finite-dimensional and
`ran T` has infinite codimension. -/
@[simp, grind =] theorem extendedIndex_eq_bot_iff (T : E →L[𝕜] F) :
    T.extendedIndex = ⊥ ↔ FiniteDimensional 𝕜 T.ker ∧ ¬ T.range.CoFG := by
  classical
  by_cases hk : FiniteDimensional 𝕜 T.ker <;> by_cases hc : T.range.CoFG <;>
    simp [extendedIndex_def, hk, hc]

/-- The extended Fredholm index equals `+∞` (`⊤`) iff `ker T` is infinite-dimensional and
`ran T` has finite codimension. -/
@[simp, grind =] theorem extendedIndex_eq_top_iff (T : E →L[𝕜] F) :
    T.extendedIndex = ⊤ ↔ ¬ FiniteDimensional 𝕜 T.ker ∧ T.range.CoFG := by
  classical
  by_cases hk : FiniteDimensional 𝕜 T.ker <;> by_cases hc : T.range.CoFG <;>
    simp [extendedIndex_def, hk, hc]
end Defs

/-! ### 2. Banach Characterizations, Composition, and Hilbert Adjoint Duality -/

section Banach
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

omit [IsRCLikeNormedField 𝕜] in
private lemma isStrictMap_of_isClosed_range_banach (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) : IsStrictMap T := by
  let : CompleteSpace T.range := hclosed.completeSpace_coe
  rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact T.rangeRestrict.isQuotientMap Set.rangeFactorization_surjective

/-- Over Banach spaces over $\mathbb{R}$ or $\mathbb{C}$, closed range and finite-dimensional
kernel suffice for upper semi-Fredholmness. -/
theorem IsUpperSemiFredholm.of_isClosed_range_of_finite_ker (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) (hker : FiniteDimensional 𝕜 T.ker) :
    T.IsUpperSemiFredholm :=
  have := hker
  ⟨isStrictMap_of_isClosed_range_banach T hclosed, hclosed, hker,
    Submodule.ClosedComplemented.of_finiteDimensional T.ker⟩

/-- Banach-space characterization of $\Phi_+(E, F)$ by closed range and finite kernel. -/
theorem isUpperSemiFredholm_iff_isClosed_range_and_finite_ker (T : E →L[𝕜] F) :
    T.IsUpperSemiFredholm ↔ IsClosed (T.range : Set F) ∧ FiniteDimensional 𝕜 T.ker :=
  ⟨fun h ↦ ⟨h.isClosed_range, h.finite_ker⟩,
    fun ⟨hc, hk⟩ ↦ .of_isClosed_range_of_finite_ker T hc hk⟩

/-- Over Banach spaces over $\mathbb{R}$ or $\mathbb{C}$, finite codimension of the range forces
closed range and strictness, placing $T$ in $\widetilde{\Phi}_-(E, F)$. -/
theorem HasClosedFiniteCoker.of_cofg_range (T : E →L[𝕜] F) (hcoker : T.range.CoFG) :
    T.HasClosedFiniteCoker := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have : FiniteDimensional 𝕜 (F ⧸ T.range) := hcoker
  have hclosed := T.isClosed_range_of_finite_coker
  exact ⟨isStrictMap_of_isClosed_range_banach T hclosed, hclosed, hcoker⟩

/-- Banach-space characterization of $\widetilde{\Phi}_-(E, F)$ by finite-codimension range. -/
theorem hasClosedFiniteCoker_iff_cofg_range (T : E →L[𝕜] F) :
    T.HasClosedFiniteCoker ↔ T.range.CoFG := ⟨fun h ↦ h.finite_coker, .of_cofg_range T⟩

omit [CompleteSpace E] in
private lemma isClosed_range_comp_of_closed_finite_ker {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS_closed : IsClosed (S.range : Set G)) (hS_ker : FiniteDimensional 𝕜 S.ker)
    (hT_closed : IsClosed (T.range : Set F)) :
    IsClosed ((S.comp T).range : Set G) := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have : FiniteDimensional 𝕜 S.ker := hS_ker
  obtain ⟨M, hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional S.ker).exists_isTopCompl
  obtain ⟨C, hC, hbound⟩ := S.exists_norm_le_mul_norm_of_mem hS_closed hM
  have hTM_closed : IsClosed ((T.range ⊓ M : Submodule 𝕜 F) : Set F) :=
    hT_closed.inter hM.isClosed'
  have : CompleteSpace (T.range ⊓ M : Submodule 𝕜 F) := hTM_closed.completeSpace_coe
  let A : (T.range ⊓ M : Submodule 𝕜 F) →L[𝕜] G := S.comp (T.range ⊓ M).subtypeL
  have hanti : AntilipschitzWith (Real.toNNReal C) A :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      simpa [dist_eq_norm, ← map_sub, A, Real.coe_toNNReal C hC.le] using
        hbound ((x : F) - (y : F)) ((T.range ⊓ M).sub_mem x.property y.property).2
  have hSA_closed : IsClosed ((Submodule.map (S : F →ₗ[𝕜] G) (T.range ⊓ M)) : Set G) := by
    convert hanti.isClosed_range A.uniformContinuous using 1; ext z; simp [A]
  let P : T.range →ₗ[𝕜] S.ker := (S.ker.projectionOnto M hM.isCompl).comp T.range.subtype
  have hkerP : LinearMap.ker P = M.comap T.range.subtype := by
    ext ⟨y, hy⟩; simp [P, Submodule.projectionOnto_apply_eq_zero_iff]
  have : Module.Finite 𝕜 (T.range ⧸ (M.comap T.range.subtype)) :=
    hkerP ▸ Module.Finite.equiv (LinearMap.quotKerEquivRange P).symm
  obtain ⟨W₀, hW₀⟩ := (M.comap T.range.subtype).exists_isCompl
  have : FiniteDimensional 𝕜 W₀ := (Submodule.quotientEquivOfIsCompl _ _ hW₀).finiteDimensional
  let W : Submodule 𝕜 F := W₀.map T.range.subtype
  have hTrange : T.range = (T.range ⊓ M) ⊔ W := by
    have htop := congrArg (Submodule.map T.range.subtype) hW₀.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype] at htop
    have h1 : Submodule.map T.range.subtype (M.comap T.range.subtype) = T.range ⊓ M := by
      ext y; simp [and_comm]
    exact (h1 ▸ htop).symm
  have hrange_eq : (S.comp T).range =
      Submodule.map (S : F →ₗ[𝕜] G) (T.range ⊓ M) ⊔ Submodule.map (S : F →ₗ[𝕜] G) W := by
    rw [toLinearMap_comp, LinearMap.range_comp]; conv_lhs => rw [hTrange]
    exact Submodule.map_sup _ _ _
  rw [hrange_eq]; exact Submodule.isClosed_sup_finiteDimensional _ _ hSA_closed

/-- Upper semi-Fredholm operators between Banach spaces over $\mathbb{R}$ or $\mathbb{C}$ are
closed under composition. -/
theorem IsUpperSemiFredholm.comp {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.IsUpperSemiFredholm) (hT : T.IsUpperSemiFredholm) :
    (S.comp T).IsUpperSemiFredholm :=
  .of_isClosed_range_of_finite_ker (S.comp T)
    (isClosed_range_comp_of_closed_finite_ker hS.isClosed_range hS.finite_ker hT.isClosed_range)
    (LinearMap.HasFiniteKernel.comp hS.finite_ker hT.finite_ker)

omit [CompleteSpace F] in
/-- Operators in $\widetilde{\Phi}_-$ between Banach spaces over $\mathbb{R}$ or $\mathbb{C}$ are
closed under composition. -/
theorem HasClosedFiniteCoker.comp {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.HasClosedFiniteCoker) (hT : T.HasClosedFiniteCoker) :
    (S.comp T).HasClosedFiniteCoker :=
  .of_cofg_range (S.comp T) (LinearMap.HasFiniteCokernel.comp hS.finite_coker hT.finite_coker)
end Banach

section Hilbert
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace F] in
private lemma closedComplemented_ker_hilbert (T : E →L[𝕜] F) : T.ker.ClosedComplemented := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  exact ⟨T.ker.orthogonalProjectionOnto, fun x ↦ by simp⟩

omit [CompleteSpace F] in
/-- On Hilbert spaces, $\Phi_-(E, F) = \widetilde{\Phi}_-(E, F)$ via orthogonal complements. -/
theorem isLowerSemiFredholm_iff_hasClosedFiniteCoker (T : E →L[𝕜] F) :
    T.IsLowerSemiFredholm ↔ T.HasClosedFiniteCoker :=
  ⟨IsLowerSemiFredholm.hasClosedFiniteCoker,
    fun h ↦ ⟨h.isStrictMap, h.isClosed_range, h.finite_coker, closedComplemented_ker_hilbert T⟩⟩

/-- On Hilbert spaces, $T \in \Phi_-(E, F)$ iff $\mathrm{ran}\,T$ has finite codimension. -/
theorem isLowerSemiFredholm_iff_cofg_range (T : E →L[𝕜] F) :
    T.IsLowerSemiFredholm ↔ T.range.CoFG :=
  (isLowerSemiFredholm_iff_hasClosedFiniteCoker T).trans (hasClosedFiniteCoker_iff_cofg_range T)

omit [CompleteSpace F] in
/-- Lower semi-Fredholm operators between Hilbert spaces are closed under composition. -/
theorem IsLowerSemiFredholm.comp {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.IsLowerSemiFredholm) (hT : T.IsLowerSemiFredholm) : (S.comp T).IsLowerSemiFredholm :=
  (isLowerSemiFredholm_iff_hasClosedFiniteCoker _).mpr
    (hS.hasClosedFiniteCoker.comp hT.hasClosedFiniteCoker)

/-- For a closed-range operator between Hilbert spaces, $\alpha(T^*) = \beta(T)$. -/
theorem nullity_adjoint_eq_deficiency (T : E →L[𝕜] F) (hclosed : IsClosed (T.range : Set F)) :
    (T†).nullity = T.deficiency := by
  rw [nullity_def, deficiency_def, LinearMap.nullity_def, LinearMap.deficiency_def]
  exact congrArg Cardinal.toENat (T.cokerEquivKerAdjoint hclosed).toLinearEquiv.rank_eq.symm

/-- For a closed-range operator between Hilbert spaces, $\beta(T^*) = \alpha(T)$. -/
theorem deficiency_adjoint_eq_nullity (T : E →L[𝕜] F) (hclosed : IsClosed (T.range : Set F)) :
    (T†).deficiency = T.nullity := by
  rw [deficiency_def, nullity_def, LinearMap.deficiency_def, LinearMap.nullity_def]
  exact congrArg Cardinal.toENat (T.cokerAdjointEquivKer hclosed).toLinearEquiv.rank_eq

/-- Hilbert-space adjoint duality: $T^* \in \Phi_+(F, E) \iff T \in \Phi_-(E, F)$. -/
@[grind =] theorem isUpperSemiFredholm_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsUpperSemiFredholm ↔ T.IsLowerSemiFredholm := by
  rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, isLowerSemiFredholm_iff_cofg_range,
    T.isClosed_range_adjoint_iff]
  refine ⟨fun ⟨hc, hk⟩ ↦ (T.cokerEquivKerAdjoint hc).symm.toLinearEquiv.finiteDimensional,
    fun hcoker ↦ ?_⟩
  have := hcoker; have hc := T.isClosed_range_of_finite_coker
  exact ⟨hc, (T.cokerEquivKerAdjoint hc).toLinearEquiv.finiteDimensional⟩

/-- Hilbert-space adjoint duality: $T^* \in \Phi_-(F, E) \iff T \in \Phi_+(E, F)$. -/
@[grind =] theorem isLowerSemiFredholm_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsLowerSemiFredholm ↔ T.IsUpperSemiFredholm := by
  simpa only [adjoint_adjoint] using (isUpperSemiFredholm_adjoint_iff (T†)).symm

/-- For a closed-range operator between Hilbert spaces, taking the Hilbert-space adjoint negates
the extended Fredholm index:
$\mathrm{ind}_{\mathrm{ext}}(T^*) = -\mathrm{ind}_{\mathrm{ext}}(T)$. -/
theorem extendedIndex_adjoint (T : E →L[𝕜] F) (hclosed : IsClosed (T.range : Set F)) :
    (T†).extendedIndex = -T.extendedIndex := by
  classical
  have hker_iff : FiniteDimensional 𝕜 (LinearMap.ker (T† : F →ₗ[𝕜] E)) ↔ T.range.CoFG :=
    ⟨fun _ ↦ (T.cokerEquivKerAdjoint hclosed).symm.toLinearEquiv.finiteDimensional,
      fun _ ↦ (T.cokerEquivKerAdjoint hclosed).toLinearEquiv.finiteDimensional⟩
  have hcoker_iff : (LinearMap.range (T† : F →ₗ[𝕜] E)).CoFG ↔
      FiniteDimensional 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) :=
    ⟨fun _ ↦ (T.cokerAdjointEquivKer hclosed).toLinearEquiv.finiteDimensional,
      fun _ ↦ (T.cokerAdjointEquivKer hclosed).symm.toLinearEquiv.finiteDimensional⟩
  by_cases hker : FiniteDimensional 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) <;>
    by_cases hcoker : T.range.CoFG
  · have hfred : T.IsFredholm := .of_finite_ker_coker T hker hcoker
    rw [extendedIndex_of_isFredholm hfred, extendedIndex_of_isFredholm hfred.adjoint,
      T.index_adjoint hfred]
    push_cast; rfl
  · rw [(extendedIndex_eq_bot_iff T).mpr ⟨hker, hcoker⟩,
      (extendedIndex_eq_top_iff (T†)).mpr ⟨mt hker_iff.mp hcoker, hcoker_iff.mpr hker⟩,
      EReal.neg_bot]
  · rw [(extendedIndex_eq_top_iff T).mpr ⟨hker, hcoker⟩,
      (extendedIndex_eq_bot_iff (T†)).mpr ⟨hker_iff.mpr hcoker, mt hcoker_iff.mp hker⟩,
      EReal.neg_top]
  · simp [extendedIndex_def, hker, hcoker, mt hker_iff.mp hcoker, mt hcoker_iff.mp hker]
end Hilbert

/-! ### 3. Kato Perturbation Stability, Compact Invariance, and Shift Witnesses -/

section SurjectionInfiniteKer
variable {𝕜 G H : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]

/-- Surjection infinite-kernel stability: if $A_0 \colon G \to H$ is surjective between Banach
spaces over a proper nontrivially normed field with $\dim \ker A_0 = \infty$, then every $A$ close
to $A_0$ in operator norm is surjective with $\dim \ker A = \infty$. -/
theorem exists_pos_surjective_and_not_finiteDimensional_ker
    {A₀ : G →L[𝕜] H} (hsurj : Function.Surjective A₀) (hker : ¬ FiniteDimensional 𝕜 A₀.ker) :
    ∃ δ > 0, ∀ A : G →L[𝕜] H, ‖A - A₀‖ < δ →
      Function.Surjective A ∧ ¬ FiniteDimensional 𝕜 A.ker := by
  obtain ⟨B, v, hB1, hvbound, hvsep⟩ := exists_seq_norm_le_one_le_norm_sub hker
  have hBpos : 0 < B := zero_lt_one.trans hB1
  let R := A₀.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.mpr hsurj)
  have hR : 0 < (R.nnNorm : ℝ) := by
    exact_mod_cast A₀.nonlinearRightInverseOfSurjective_nnNorm_pos
      (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨(16 * B * (R.nnNorm : ℝ))⁻¹, by positivity, fun A hA ↦ ?_⟩
  have hA_lt_inv : ‖A - A₀‖ < (R.nnNorm : ℝ)⁻¹ := hA.trans (inv_strictAnti₀ hR (by nlinarith))
  refine ⟨surjective_of_norm_sub_lt_inv_rightInverse A₀ A R hA_lt_inv, fun hAker ↦ ?_⟩
  have ha : ApproximatesLinearOn (A : G → H) A₀ Set.univ ‖A - A₀‖₊ := fun x _ y _ ↦ by
    have he : A x - A y - A₀ (x - y) = (A - A₀) (x - y) := by simp only [map_sub, sub_apply]; abel
    rw [he]; exact (A - A₀).le_opNorm _
  have hpos_diff : 0 < (R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖ := sub_pos.mpr hA_lt_inv
  have hlift (x : A₀.ker) : ∃ z : A.ker, ‖(x : G) - (z : G)‖ ≤ (1 / (8 * B)) * ‖(x : G)‖ := by
    let h := A (x : G)
    have hh : ‖h‖ ≤ ‖A - A₀‖ * ‖(x : G)‖ := by
      have : h = (A - A₀) (x : G) := by simp [h, show A₀ (x : G) = 0 from x.property]
      rw [this]; exact (A - A₀).le_opNorm _
    let ε := ‖h‖ / ((R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖)
    have hmem : h ∈ Metric.closedBall (A 0) (((R.nnNorm : ℝ)⁻¹ - (‖A - A₀‖₊ : ℝ)) * ε) := by
      rw [map_zero, Metric.mem_closedBall, dist_zero_right, coe_nnNorm]
      exact (mul_div_cancel₀ _ hpos_diff.ne').symm.le
    obtain ⟨y, hy_ball, hy_eq⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse R
      (div_nonneg (norm_nonneg h) hpos_diff.le) (Set.subset_univ _) hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
    refine ⟨⟨(x : G) - y, by rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hy_eq.symm⟩, ?_⟩
    rw [sub_sub_cancel]
    have hdenom : (1 / 2) * (R.nnNorm : ℝ)⁻¹ ≤ (R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖ := by
      have h2 : (16 * B * (R.nnNorm : ℝ))⁻¹ ≤ (16 * 1 * (R.nnNorm : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have h3 : (16 * 1 * (R.nnNorm : ℝ))⁻¹ = (1 / 16) * (R.nnNorm : ℝ)⁻¹ := by ring
      linarith [hA.le, inv_pos.mpr hR]
    calc ‖y‖ ≤ ‖h‖ / ((R.nnNorm : ℝ)⁻¹ - ‖A - A₀‖) := hy_ball
      _ ≤ ((16 * B * (R.nnNorm : ℝ))⁻¹ * ‖(x : G)‖) / ((1 / 2) * (R.nnNorm : ℝ)⁻¹) := by
          gcongr; exact hh.trans (mul_le_mul_of_nonneg_right hA.le (norm_nonneg _))
      _ = (1 / (8 * B)) * ‖(x : G)‖ := by field_simp; ring
  choose z hz using fun n ↦ hlift (v n)
  have hz_close (n : ℕ) : ‖(v n : G) - (z n : G)‖ ≤ 1 / 8 := by
    have hv_coe : ‖(v n : G)‖ ≤ B := hvbound n
    calc ‖(v n : G) - (z n : G)‖ ≤ (1 / (8 * B)) * ‖(v n : G)‖ := hz n
      _ ≤ (1 / (8 * B)) * B := by gcongr
      _ = 1 / 8 := by field_simp
  have hz_sep : Pairwise fun m n ↦ (3 / 4 : ℝ) ≤ ‖z m - z n‖ := fun m n hmn ↦ by
    have hsep : 1 ≤ ‖(v m : G) - (v n : G)‖ := hvsep hmn
    have htri : ‖(v m : G) - (v n : G)‖ ≤
        (‖(v m : G) - (z m : G)‖ + ‖(z m : G) - (z n : G)‖) + ‖(v n : G) - (z n : G)‖ := by
      rw [show (v m : G) - (v n : G) =
          ((v m : G) - (z m : G)) + ((z m : G) - (z n : G)) - ((v n : G) - (z n : G)) by abel]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have hzmzn : ‖z m - z n‖ = ‖(z m : G) - (z n : G)‖ := rfl
    linarith [hz_close m, hz_close n]
  have hz_norm (n : ℕ) : ‖(z n : G)‖ ≤ B + 1 := by
    have htri := norm_sub_le (v n : G) ((v n : G) - (z n : G))
    rw [sub_sub_cancel] at htri
    have hv_coe : ‖(v n : G)‖ ≤ B := hvbound n
    linarith [hz_close n]
  have hz_bdd : Bornology.IsBounded (Set.range z) := Metric.isBounded_range_iff.mpr
    ⟨2 * (B + 1), fun m n ↦ (dist_eq_norm _ _).trans_le
      ((norm_sub_le (z m : G) (z n : G)).trans (by linarith [hz_norm m, hz_norm n]))⟩
  have : ProperSpace A.ker := FiniteDimensional.proper 𝕜 A.ker
  obtain ⟨_, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hz_bdd fun n ↦ Set.mem_range_self n
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (3 / 4) (by positivity)
  have hlt := hN (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hlt
  exact hlt.not_ge (hz_sep (hφ.injective.ne (Nat.succ_ne_self N)))
end SurjectionInfiniteKer

section BanachKatoAndCompact
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private lemma not_finite_strongDual_of_not_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (hV : ¬ FiniteDimensional 𝕜 V) :
    ¬ Module.Finite 𝕜 (V →L[𝕜] 𝕜) := fun hfin ↦ by
  have : Module.Finite 𝕜 (V →L[𝕜] 𝕜) := hfin
  let φ : V →ₗ[𝕜] Module.Dual 𝕜 (V →L[𝕜] 𝕜) :=
    (ContinuousLinearMap.coeLM 𝕜).comp (NormedSpace.inclusionInDoubleDual 𝕜 V).toLinearMap
  have hinj : Function.Injective φ := fun x y hxy ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun f ↦ LinearMap.congr_fun hxy f
  exact hV (Module.Finite.of_injective φ hinj)

private lemma coker_precomp_cofg_of_closed_finite_ker (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) [FiniteDimensional 𝕜 T.ker] :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range.CoFG := by
  let res : (E →L[𝕜] 𝕜) →ₗ[𝕜] (T.ker →L[𝕜] 𝕜) :=
    (ContinuousLinearMap.precomp 𝕜 T.ker.subtypeL : (E →L[𝕜] 𝕜) →L[𝕜] (T.ker →L[𝕜] 𝕜)).toLinearMap
  have heq : (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range =
      LinearMap.ker res := by
    rw [T.range_precomp_eq_orthogonalBilin_ker hclosed]; ext φ
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
      LinearMap.mem_ker, ContinuousLinearMap.ext_iff, res, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply, Subtype.forall]
  have : Module.Finite 𝕜 (T.ker →L[𝕜] 𝕜) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM 𝕜) fun _ _ h ↦ coe_injective h
  rw [Submodule.CoFG, heq]
  exact Module.Finite.equiv (LinearMap.quotKerEquivRange res).symm

omit [CompleteSpace E] [CompleteSpace F] in
private lemma not_finiteDimensional_ker_precomp_of_closed_not_cofg (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) (hcoker : ¬ T.range.CoFG) :
    ¬ FiniteDimensional 𝕜
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker := fun hfin ↦ by
  have := hfin; have : IsClosed (T.range : Set F) := hclosed
  exact not_finite_strongDual_of_not_finiteDimensional hcoker <| Module.Finite.equiv
    ((T.range.quotientDualEquivAnnihilator.toLinearEquiv.trans
      (LinearEquiv.ofEq _ _ T.ker_precomp_eq_orthogonalBilin_range.symm)).symm)

omit [CompleteSpace E] [CompleteSpace F] in
private lemma extendedIndex_add_eq_of_locally_constant {T K : E →L[𝕜] F}
    (hstep : ∀ t₀ : 𝕜, ∃ ε > 0, ∀ B : E →L[𝕜] F, ‖B - (T + t₀ • K)‖ < ε →
      B.extendedIndex = (T + t₀ • K).extendedIndex) :
    (T + K).extendedIndex = T.extendedIndex := by
  have : PreconnectedSpace 𝕜 := ⟨(convex_univ : Convex ℝ (Set.univ : Set 𝕜)).isPreconnected⟩
  have hcont : Continuous fun t : 𝕜 ↦ T + t • K := by fun_prop
  have hloc : IsLocallyConstant fun t : 𝕜 ↦ (T + t • K).extendedIndex := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro t₀
    obtain ⟨ε, hε, hball⟩ := hstep t₀
    filter_upwards [hcont.continuousAt.tendsto (Metric.ball_mem_nhds (T + t₀ • K) hε)] with t ht
    exact hball (T + t • K) (by simpa [dist_eq_norm] using ht)
  simpa using hloc.apply_eq_of_preconnectedSpace (1 : 𝕜) (0 : 𝕜)

/-- Kato small-perturbation stability of $\widetilde{\Phi}_-$: small norm perturbations preserve
$\widetilde{\Phi}_-(E, F)$, do not increase $\beta$, and preserve $\mathrm{ind}_{\mathrm{ext}}$. -/
theorem HasClosedFiniteCoker.exists_pos_norm_sub_lt {T : E →L[𝕜] F}
    (hT : T.HasClosedFiniteCoker) :
    ∃ ε > 0, ∀ B : E →L[𝕜] F, ‖B - T‖ < ε →
      B.HasClosedFiniteCoker ∧ B.deficiency ≤ T.deficiency ∧
        B.extendedIndex = T.extendedIndex := by
  have hcokerT : FiniteDimensional 𝕜 (F ⧸ T.range) := hT.finite_coker
  obtain ⟨W, hW⟩ := T.range.exists_isCompl
  have : FiniteDimensional 𝕜 W := (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let A₀ : E × W →L[𝕜] F := T.coprod W.subtypeL
  have hA₀_surj : Function.Surjective A₀ := LinearMap.range_eq_top.mp <| by
    simpa [A₀, LinearMap.range_coprod] using hW.sup_eq_top
  let R := A₀.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.mpr hA₀_surj)
  have hR : 0 < (R.nnNorm : ℝ) := by
    exact_mod_cast A₀.nonlinearRightInverseOfSurjective_nnNorm_pos
      (LinearMap.range_eq_top.mpr hA₀_surj)
  have hnorm_coprod (B : E →L[𝕜] F) : ‖B.coprod W.subtypeL - A₀‖ ≤ ‖B - T‖ :=
    opNorm_le_bound _ (norm_nonneg _) fun p ↦ by
      simpa [A₀] using ((B - T).le_opNorm p.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hB_def (B : E →L[𝕜] F) (hB : ‖B - T‖ < (R.nnNorm : ℝ)⁻¹) :
      B.HasClosedFiniteCoker ∧ B.deficiency ≤ T.deficiency := by
    have hsurjB : Function.Surjective (B.coprod W.subtypeL) :=
      surjective_of_norm_sub_lt_inv_rightInverse A₀ (B.coprod W.subtypeL) R
        ((hnorm_coprod B).trans_lt hB)
    have hsupB : B.range ⊔ W = ⊤ := by
      have := LinearMap.range_eq_top.mpr hsurjB
      rwa [range_coprod, Submodule.toLinearMap_subtypeL, Submodule.range_subtype] at this
    let q : W →ₗ[𝕜] F ⧸ B.range := B.range.mkQ.comp W.subtype
    have hq_surj : Function.Surjective q := LinearMap.range_eq_top.mp <| by
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_mkQ_eq_top]; exact hsupB
    have hcokerB : B.range.CoFG := Module.Finite.of_surjective q hq_surj
    have : FiniteDimensional 𝕜 (F ⧸ B.range) := hcokerB
    have hle_fin : Module.finrank 𝕜 (F ⧸ B.range) ≤ Module.finrank 𝕜 (F ⧸ T.range) := by
      rw [← finrank_top (R := 𝕜) (M := F ⧸ B.range), ← LinearMap.range_eq_top.mpr hq_surj]
      exact (LinearMap.finrank_range_le q).trans_eq
        (Submodule.quotientEquivOfIsCompl _ _ hW).finrank_eq.symm
    refine ⟨.of_cofg_range B hcokerB, ?_⟩
    rw [deficiency_def, deficiency_def,
      ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hcokerB).ne,
      ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hcokerT).ne,
      LinearMap.toNat_deficiency_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
    exact_mod_cast hle_fin
  by_cases hkerT : FiniteDimensional 𝕜 T.ker
  · have hfredT : T.IsFredholm := .of_finite_ker_coker T hkerT hcokerT
    obtain ⟨ε₁, hε₁, hball₁⟩ := hfredT.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
    refine ⟨min ((R.nnNorm : ℝ)⁻¹) ε₁, lt_min (inv_pos.mpr hR) hε₁, fun B hB ↦ ?_⟩
    obtain ⟨hBcoker, hBdef⟩ := hB_def B (hB.trans_le (min_le_left _ _))
    obtain ⟨hBfred, hBidx⟩ := hball₁ B (hB.trans_le (min_le_right _ _))
    exact ⟨hBcoker, hBdef, by
      rw [extendedIndex_of_isFredholm hBfred, extendedIndex_of_isFredholm hfredT, hBidx]⟩
  · have hA₀_ker : ¬ FiniteDimensional 𝕜 A₀.ker := fun hfin ↦
      hkerT (FiniteDimensional.of_injective (kerCoprodHom T W.subtypeL).toLinearMap
        (kerCoprodHom_injective T W.subtypeL))
    obtain ⟨δ, hδ, hsurj_ker⟩ :=
      exists_pos_surjective_and_not_finiteDimensional_ker hA₀_surj hA₀_ker
    refine ⟨min ((R.nnNorm : ℝ)⁻¹) δ, lt_min (inv_pos.mpr hR) hδ, fun B hB ↦ ?_⟩
    obtain ⟨hBcoker, hBdef⟩ := hB_def B (hB.trans_le (min_le_left _ _))
    have hAB_ker : ¬ FiniteDimensional 𝕜 (B.coprod W.subtypeL).ker :=
      (hsurj_ker (B.coprod W.subtypeL)
        ((hnorm_coprod B).trans_lt (hB.trans_le (min_le_right _ _)))).2
    have hB_ker : ¬ FiniteDimensional 𝕜 B.ker := fun hfin ↦
      hAB_ker (finiteDimensional_ker_coprod B W.subtypeL)
    exact ⟨hBcoker, hBdef, by
      rw [(extendedIndex_eq_top_iff B).mpr ⟨hB_ker, hBcoker.finite_coker⟩,
        (extendedIndex_eq_top_iff T).mpr ⟨hkerT, hcokerT⟩]⟩

/-- The set $\widetilde{\Phi}_-(E, F)$ is open in operator norm. -/
theorem isOpen_setOf_hasClosedFiniteCoker : IsOpen {T : E →L[𝕜] F | T.HasClosedFiniteCoker} :=
  Metric.isOpen_iff.mpr fun _ hT ↦
    let ⟨ε, hε, hball⟩ := hT.exists_pos_norm_sub_lt
    ⟨ε, hε, fun B hB ↦ (hball B (by simpa [dist_eq_norm] using hB)).1⟩

/-- Kato small-perturbation stability of $\Phi_+$: small norm perturbations preserve
$\Phi_+(E, F)$, do not increase $\alpha$, and preserve $\mathrm{ind}_{\mathrm{ext}}$. -/
theorem IsUpperSemiFredholm.exists_pos_norm_sub_lt {T : E →L[𝕜] F}
    (hT : T.IsUpperSemiFredholm) :
    ∃ ε > 0, ∀ B : E →L[𝕜] F, ‖B - T‖ < ε →
      B.IsUpperSemiFredholm ∧ B.nullity ≤ T.nullity ∧
        B.extendedIndex = T.extendedIndex := by
  have hkerT : FiniteDimensional 𝕜 T.ker := hT.finite_ker
  obtain ⟨M, hM⟩ := hT.closedComplemented_ker.exists_isTopCompl
  obtain ⟨C, hC, hbound⟩ := T.exists_norm_le_mul_norm_of_mem hT.isClosed_range hM
  have : CompleteSpace M := hM.isClosed'.completeSpace_coe
  let ε₀ : ℝ := (2 * C)⁻¹
  have hε₀ : 0 < ε₀ := by positivity
  have hB_upper (B : E →L[𝕜] F) (hB : ‖B - T‖ < ε₀) :
      B.IsUpperSemiFredholm ∧ B.nullity ≤ T.nullity := by
    have hBm (x : E) (hx : x ∈ M) : ‖x‖ ≤ (2 * C) * ‖B x‖ := by
      have hdiff : ‖T x - B x‖ ≤ ε₀ * ‖x‖ := by
        rw [show T x - B x = -(B - T) x by simp, norm_neg]
        exact ((B - T).le_opNorm x).trans (mul_le_mul_of_nonneg_right hB.le (norm_nonneg x))
      have htri : ‖T x‖ ≤ ‖B x‖ + ‖T x - B x‖ := by simpa using norm_add_le (B x) (T x - B x)
      have h1 : ‖x‖ ≤ C * ‖B x‖ + C * ε₀ * ‖x‖ := by nlinarith [hbound x hx]
      rw [show C * ε₀ = 1 / 2 by dsimp [ε₀]; field_simp] at h1; linarith
    have hdisj : Disjoint B.ker M := Submodule.disjoint_def.mpr fun x hxB hxM ↦ by
      have h0 := hBm x hxM
      rw [show B x = 0 from hxB, norm_zero, mul_zero] at h0
      exact norm_le_zero_iff.mp h0
    let p : B.ker →ₗ[𝕜] T.ker := (T.ker.projectionOnto M hM.isCompl).comp B.ker.subtype
    have hp_inj : Function.Injective p := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hxB⟩ hpx
      simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.projectionOnto_apply_eq_zero_iff] at hpx
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj x hxB hpx)
    have hkerB : FiniteDimensional 𝕜 B.ker := FiniteDimensional.of_injective p hp_inj
    let A : M →L[𝕜] F := B.comp M.subtypeL
    have hanti : AntilipschitzWith (Real.toNNReal (2 * C)) A :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        simpa [dist_eq_norm, ← map_sub, A, Real.coe_toNNReal (2 * C) (by positivity)] using
          hBm ((x : E) - (y : E)) (M.sub_mem x.property y.property)
    have hBM_closed : IsClosed ((Submodule.map (B : E →ₗ[𝕜] F) M) : Set F) := by
      convert hanti.isClosed_range A.uniformContinuous using 1; ext z; simp [A]
    have hB_closed : IsClosed (B.range : Set F) := by
      rw [← Submodule.map_top (B : E →ₗ[𝕜] F), ← hM.isCompl.symm.sup_eq_top, Submodule.map_sup]
      exact Submodule.isClosed_sup_finiteDimensional _ _ hBM_closed
    refine ⟨.of_isClosed_range_of_finite_ker B hB_closed hkerB, ?_⟩
    rw [nullity_def, nullity_def,
      ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hkerB).ne,
      ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hkerT).ne,
      LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_nullity_eq_finrank]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hp_inj
  by_cases hcokerT : T.range.CoFG
  · have hfredT : T.IsFredholm := .of_finite_ker_coker T hkerT hcokerT
    obtain ⟨ε₁, hε₁, hball₁⟩ := hfredT.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun B hB ↦ ?_⟩
    obtain ⟨hBup, hBnul⟩ := hB_upper B (hB.trans_le (min_le_left _ _))
    obtain ⟨hBfred, hBidx⟩ := hball₁ B (hB.trans_le (min_le_right _ _))
    exact ⟨hBup, hBnul, by
      rw [extendedIndex_of_isFredholm hBfred, extendedIndex_of_isFredholm hfredT, hBidx]⟩
  · have hT'_coker : HasClosedFiniteCoker
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
      .of_cofg_range _ (coker_precomp_cofg_of_closed_finite_ker T hT.isClosed_range)
    have hT'_ker := not_finiteDimensional_ker_precomp_of_closed_not_cofg T hT.isClosed_range hcokerT
    obtain ⟨ε₁, hε₁, hball₁⟩ := hT'_coker.exists_pos_norm_sub_lt
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun B hB ↦ ?_⟩
    obtain ⟨hBup, hBnul⟩ := hB_upper B (hB.trans_le (min_le_left _ _))
    have hnorm_pre : ‖(ContinuousLinearMap.precomp 𝕜 B : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) -
        ContinuousLinearMap.precomp 𝕜 T‖ < ε₁ := by
      rw [show (ContinuousLinearMap.precomp 𝕜 B : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) -
          ContinuousLinearMap.precomp 𝕜 T = ContinuousLinearMap.precomp 𝕜 (B - T) by ext φ x; simp]
      exact (norm_precomp_le (B - T)).trans_lt (hB.trans_le (min_le_right _ _))
    obtain ⟨_, _, hB'_idx⟩ := hball₁ (ContinuousLinearMap.precomp 𝕜 B) hnorm_pre
    have hB'_ker : ¬ FiniteDimensional 𝕜
        (ContinuousLinearMap.precomp 𝕜 B : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker :=
      ((extendedIndex_eq_top_iff _).mp
        (hB'_idx.trans ((extendedIndex_eq_top_iff _).mpr ⟨hT'_ker, hT'_coker.finite_coker⟩))).1
    have hBcoker : ¬ B.range.CoFG := fun hcokerB ↦
      hB'_ker (IsFredholm.of_finite_ker_coker B hBup.finite_ker hcokerB).precomp.finite_ker
    exact ⟨hBup, hBnul, by
      rw [(extendedIndex_eq_bot_iff B).mpr ⟨hBup.finite_ker, hBcoker⟩,
        (extendedIndex_eq_bot_iff T).mpr ⟨hkerT, hcokerT⟩]⟩

/-- The set $\Phi_+(E, F)$ of upper semi-Fredholm operators is open in operator norm. -/
theorem isOpen_setOf_isUpperSemiFredholm : IsOpen {T : E →L[𝕜] F | T.IsUpperSemiFredholm} :=
  Metric.isOpen_iff.mpr fun _ hT ↦
    let ⟨ε, hε, hball⟩ := hT.exists_pos_norm_sub_lt
    ⟨ε, hε, fun B hB ↦ (hball B (by simpa [dist_eq_norm] using hB)).1⟩

/-- Compact perturbation invariance of $\Phi_+$: if $T \in \Phi_+(E, F)$ and $K \in \mathcal{K}(E,
F)$, then $T + K \in \Phi_+(E, F)$. -/
theorem IsUpperSemiFredholm.add_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsUpperSemiFredholm) (hK : IsCompactOperator K) :
    (T + K).IsUpperSemiFredholm := by
  obtain ⟨P, C, hC, _, hPrange, hbound⟩ :=
    T.exists_projection_norm_le hT.isClosed_range hT.closedComplemented_ker
  have hPcomp : IsCompactOperator P :=
    LinearMap.HasFiniteRange.isCompactOperator
      (by rw [LinearMap.HasFiniteRange, hPrange, Submodule.fg_iff_finiteDimensional]
          exact hT.finite_ker)
  let Q₀ : E →L[𝕜] F × E := (inl 𝕜 F E).comp K + (inr 𝕜 F E).comp P
  let D : ℝ := C + 1
  have hD : 0 < D := by positivity
  let Q : E →L[𝕜] F × E := (D : 𝕜) • Q₀
  have hQ₀comp : IsCompactOperator Q₀ := by
    change IsCompactOperator (((inl 𝕜 F E).comp K : E → F × E) + ((inr 𝕜 F E).comp P : E → F × E))
    exact (hK.clm_comp (inl 𝕜 F E)).add (hPcomp.clm_comp (inr 𝕜 F E))
  have hQcomp : IsCompactOperator Q := by simpa [Q] using hQ₀comp.smul (D : 𝕜)
  have hest (x : E) : ‖x‖ ≤ C * ‖(T + K) x‖ + ‖Q x‖ := by
    have hTx : ‖T x‖ ≤ ‖(T + K) x‖ + ‖K x‖ := by
      rw [show T x = (T + K) x - K x by simp]; exact norm_sub_le _ _
    have hQx : Q₀ x = (K x, P x) := by ext <;> simp [Q₀]
    have hKnorm : ‖K x‖ ≤ ‖Q₀ x‖ := hQx ▸ norm_fst_le (K x, P x)
    have hPnorm : ‖P x‖ ≤ ‖Q₀ x‖ := hQx ▸ norm_snd_le (K x, P x)
    rw [show ‖Q x‖ = D * ‖Q₀ x‖ by simp [Q, norm_smul, abs_of_pos hD]]
    calc ‖x‖ ≤ C * (‖(T + K) x‖ + ‖K x‖) + ‖P x‖ := (hbound x).trans (by gcongr)
      _ ≤ C * (‖(T + K) x‖ + ‖Q₀ x‖) + ‖Q₀ x‖ := by gcongr
      _ = C * ‖(T + K) x‖ + D * ‖Q₀ x‖ := by dsimp [D]; ring
  exact .of_isClosed_range_of_finite_ker (T + K)
    ((T + K).isClosed_range_of_compact_estimate hQcomp hest)
    ((T + K).finiteDimensional_ker_of_compact_estimate hQcomp hest)

/-- Compact perturbations preserve the extended Fredholm index on $\Phi_+(E, F)$. -/
theorem extendedIndex_add_of_isUpperSemiFredholm_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsUpperSemiFredholm) (hK : IsCompactOperator K) :
    (T + K).extendedIndex = T.extendedIndex :=
  extendedIndex_add_eq_of_locally_constant fun t₀ ↦
    let ⟨ε, hε, hb⟩ :=
      (hT.add_of_isCompactOperator (by simpa using hK.smul t₀)).exists_pos_norm_sub_lt
    ⟨ε, hε, fun B hB ↦ (hb B hB).2.2⟩

/-- Compact perturbation invariance of $\widetilde{\Phi}_-$: if $T \in \widetilde{\Phi}_-(E, F)$
and $K \in \mathcal{K}(E, F)$, then $T + K \in \widetilde{\Phi}_-(E, F)$. -/
theorem HasClosedFiniteCoker.add_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.HasClosedFiniteCoker) (hK : IsCompactOperator K) :
    (T + K).HasClosedFiniteCoker := by
  have : FiniteDimensional 𝕜 (F ⧸ T.range) := hT.finite_coker
  obtain ⟨W, hW⟩ := T.range.exists_isCompl
  have : FiniteDimensional 𝕜 W := (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let A₀ : E × W →L[𝕜] F := T.coprod W.subtypeL
  let K₀ : E × W →L[𝕜] F := K.comp (fst 𝕜 E W)
  have hA₀_surj : Function.Surjective A₀ := LinearMap.range_eq_top.mp <| by
    simpa [A₀, LinearMap.range_coprod] using hW.sup_eq_top
  have hcofg : (A₀ + K₀).range.CoFG :=
    cofg_range_add_of_surjective_of_isCompactOperator A₀ K₀ hA₀_surj (hK.comp_clm (fst 𝕜 E W))
  have hrange_eq : (A₀ + K₀).range = (T + K).range ⊔ W := by
    have heq : A₀ + K₀ = (T + K).coprod W.subtypeL :=
      ContinuousLinearMap.ext fun ⟨e, w⟩ ↦ by simp [A₀, K₀, add_right_comm]
    rw [heq, range_coprod, Submodule.toLinearMap_subtypeL, Submodule.range_subtype]
  have : FiniteDimensional 𝕜 (F ⧸ ((T + K).range ⊔ W)) := hrange_eq ▸ hcofg
  let q : (F ⧸ (T + K).range) →ₗ[𝕜] F ⧸ ((T + K).range ⊔ W) := Submodule.factor le_sup_left
  have hker_q : LinearMap.ker q = W.map (T + K).range.mkQ := by
    change LinearMap.ker ((T + K).range.mapQ ((T + K).range ⊔ W) LinearMap.id _) = _
    rw [Submodule.ker_mapQ, Submodule.comap_id, Submodule.map_sup, Submodule.mkQ_map_self,
      bot_sup_eq]
  have : FiniteDimensional 𝕜 (LinearMap.ker q) := by rw [hker_q]; infer_instance
  have : FiniteDimensional 𝕜 ((F ⧸ (T + K).range) ⧸ LinearMap.ker q) :=
    (LinearMap.quotKerEquivRange q).symm.finiteDimensional
  exact .of_cofg_range (T + K) (Module.Finite.of_submodule_quotient (LinearMap.ker q))

/-- Compact perturbations preserve the extended Fredholm index on $\widetilde{\Phi}_-(E, F)$. -/
theorem extendedIndex_add_of_hasClosedFiniteCoker_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.HasClosedFiniteCoker) (hK : IsCompactOperator K) :
    (T + K).extendedIndex = T.extendedIndex :=
  extendedIndex_add_eq_of_locally_constant fun t₀ ↦
    let ⟨ε, hε, hb⟩ :=
      (hT.add_of_isCompactOperator (by simpa using hK.smul t₀)).exists_pos_norm_sub_lt
    ⟨ε, hε, fun B hB ↦ (hb B hB).2.2⟩
end BanachKatoAndCompact

section HilbertKatoAndCompact
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Kato small-perturbation stability of $\Phi_-$ on Hilbert spaces. -/
theorem IsLowerSemiFredholm.exists_pos_norm_sub_lt {T : E →L[𝕜] F} (hT : T.IsLowerSemiFredholm) :
    ∃ ε > 0, ∀ B : E →L[𝕜] F, ‖B - T‖ < ε →
      B.IsLowerSemiFredholm ∧ B.deficiency ≤ T.deficiency ∧ B.extendedIndex = T.extendedIndex :=
  let ⟨ε, hε, hb⟩ := hT.hasClosedFiniteCoker.exists_pos_norm_sub_lt
  ⟨ε, hε, fun B hB ↦ ⟨(isLowerSemiFredholm_iff_hasClosedFiniteCoker B).mpr (hb B hB).1,
    (hb B hB).2⟩⟩

/-- The set $\Phi_-(E, F)$ between Hilbert spaces is open in operator norm. -/
theorem isOpen_setOf_isLowerSemiFredholm : IsOpen {T : E →L[𝕜] F | T.IsLowerSemiFredholm} := by
  simpa only [isLowerSemiFredholm_iff_hasClosedFiniteCoker] using
    (isOpen_setOf_hasClosedFiniteCoker (𝕜 := 𝕜) (E := E) (F := F))

/-- Compact perturbation invariance of $\Phi_-$ on Hilbert spaces. -/
theorem IsLowerSemiFredholm.add_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsLowerSemiFredholm) (hK : IsCompactOperator K) : (T + K).IsLowerSemiFredholm :=
  (isLowerSemiFredholm_iff_hasClosedFiniteCoker _).mpr
    (hT.hasClosedFiniteCoker.add_of_isCompactOperator hK)

/-- Compact perturbations preserve the extended Fredholm index on $\Phi_-(E, F)$. -/
theorem extendedIndex_add_of_isLowerSemiFredholm_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsLowerSemiFredholm) (hK : IsCompactOperator K) :
    (T + K).extendedIndex = T.extendedIndex :=
  extendedIndex_add_of_hasClosedFiniteCoker_of_isCompactOperator hT.hasClosedFiniteCoker hK
end HilbertKatoAndCompact

end
public noncomputable section
section ShiftWitness
private def lpDoubleShiftRaw (f : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  match p.2 with | 0 => 0 | j + 1 => f (p.1, j)

private lemma hasSum_lpDoubleShiftRaw (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :
    HasSum (fun p : ℕ × ℕ ↦ ‖lpDoubleShiftRaw f p‖ ^ (2 : ℝ≥0∞).toReal)
      (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hf := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simpa using h
  refine (hinj.hasSum_iff ?_).1 ?_
  · rintro ⟨i, _ | j⟩ h
    · simp [lpDoubleShiftRaw]
    · exfalso; exact h ⟨(i, j), rfl⟩
  · convert hf using 1; ext ⟨i, j⟩; rfl

private def lpDoubleShiftVec (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  ⟨lpDoubleShiftRaw f, memℓp_gen ⟨_, hasSum_lpDoubleShiftRaw f⟩⟩

private lemma lpDoubleShiftVec_apply (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (p : ℕ × ℕ) :
    lpDoubleShiftVec f p = lpDoubleShiftRaw f p := rfl

private def lpDoubleShiftIsometry : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 where
  toFun := lpDoubleShiftVec
  map_add' f g := lp.ext <| funext fun ⟨_, j⟩ ↦ by
    rw [FunLike.coe_add, Pi.add_apply, lpDoubleShiftVec_apply, lpDoubleShiftVec_apply,
      lpDoubleShiftVec_apply]; cases j <;> simp [lpDoubleShiftRaw]
  map_smul' c f := lp.ext <| funext fun ⟨_, j⟩ ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, lpDoubleShiftVec_apply, lpDoubleShiftVec_apply,
      RingHom.id_apply]; cases j <;> simp [lpDoubleShiftRaw]
  norm_map' f := (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
    (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
      ((lp.hasSum_norm (by norm_num) (lpDoubleShiftVec f)).unique (hasSum_lpDoubleShiftRaw f))

/-- The infinite-multiplicity isometric unilateral shift $V(e_{i, j}) = e_{i, j+1}$ on the complex
Hilbert space $\ell^2(\mathbb{N} \times \mathbb{N}; \mathbb{C})$. -/
def lpDoubleShift : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  lpDoubleShiftIsometry.toContinuousLinearMap

/-- Coordinate formula defining `ContinuousLinearMap.lpDoubleShift`. -/
theorem lpDoubleShift_def (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (p : ℕ × ℕ) :
    lpDoubleShift f p = match p.2 with | 0 => 0 | j + 1 => f (p.1, j) := by exact rfl

/-- Every `(i, 0)` coordinate of `lpDoubleShift f` vanishes. -/
@[simp, grind =] theorem lpDoubleShift_apply_zero (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (i : ℕ) :
    lpDoubleShift f (i, 0) = 0 := by rw [lpDoubleShift_def]

/-- The `(i, j + 1)` coordinate of `lpDoubleShift f` equals `f (i, j)`. -/
@[simp, grind =] theorem lpDoubleShift_apply_succ (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (i j : ℕ) :
    lpDoubleShift f (i, j + 1) = f (i, j) := by rw [lpDoubleShift_def]

/-- On elementary basis vectors $e_{i, j}$, `lpDoubleShift` acts as $V(e_{i, j}) = e_{i, j+1}$. -/
@[simp, grind =] theorem lpDoubleShift_single (i j : ℕ) (c : ℂ) :
    lpDoubleShift (lp.single 2 (i, j) c) = lp.single 2 (i, j + 1) c :=
  lp.ext <| funext fun ⟨_, j'⟩ ↦ by cases j' <;> simp [lp.single_apply, Pi.single_apply]

/-- `lpDoubleShift` is isometric on $\ell^2(\mathbb{N} \times \mathbb{N}; \mathbb{C})$. -/
@[simp, grind =] theorem norm_lpDoubleShift_apply (f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :
    ‖lpDoubleShift f‖ = ‖f‖ := lpDoubleShiftIsometry.norm_map f

private lemma isClosed_range_lpDoubleShift :
    IsClosed (lpDoubleShift.range : Set (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) := by
  rw [LinearMap.coe_range]
  exact (AntilipschitzWith.of_le_mul_dist (K := 1) fun f g ↦ by
    simp [dist_eq_norm, ← map_sub]).isClosed_range lpDoubleShift.uniformContinuous

private lemma ker_lpDoubleShift_eq_bot : lpDoubleShift.ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr lpDoubleShiftIsometry.injective

/-- `lpDoubleShift` is upper semi-Fredholm on $\ell^2(\mathbb{N} \times \mathbb{N}; \mathbb{C})$. -/
theorem isUpperSemiFredholm_lpDoubleShift : lpDoubleShift.IsUpperSemiFredholm := by
  refine .of_isClosed_range_of_finite_ker lpDoubleShift isClosed_range_lpDoubleShift ?_
  rw [ker_lpDoubleShift_eq_bot]; infer_instance

private lemma not_cofg_range_lpDoubleShift : ¬ lpDoubleShift.range.CoFG := fun hcofg ↦ by
  have : FiniteDimensional ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ⧸ lpDoubleShift.range) := hcofg
  have : FiniteDimensional ℂ (lpDoubleShift†).ker :=
    (lpDoubleShift.cokerEquivKerAdjoint
      isClosed_range_lpDoubleShift).toLinearEquiv.finiteDimensional
  let b (i : ℕ) : (lpDoubleShift†).ker :=
    ⟨lp.single 2 (i, 0) 1, by
      rw [← lpDoubleShift.orthogonal_range, Submodule.mem_orthogonal]; rintro _ ⟨f, rfl⟩
      change inner ℂ (lpDoubleShift f) (lp.single 2 (i, 0) 1) = 0
      rw [lp.inner_single_right, lpDoubleShift_apply_zero, inner_zero_left]⟩
  let e : (ℕ →₀ ℂ) →ₗ[ℂ] (lpDoubleShift†).ker := Finsupp.linearCombination ℂ b
  have he_eval (u : ℕ →₀ ℂ) (i : ℕ) : (e u : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (i, 0) = u i := by
    induction u using Finsupp.induction_linear with
    | zero => simp [e]
    | add f g hf hg => simp [map_add, hf, hg]
    | single k c =>
      have hsingle : (e (Finsupp.single k c) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) =
          lp.single 2 (k, 0) c := by
        rw [Finsupp.linearCombination_single, Submodule.coe_smul]
        simpa [b] using (lp.single_smul (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (k, 0) c (1 : ℂ)).symm
      rw [hsingle, lp.single_apply, Pi.single_apply, Finsupp.single_apply]
      by_cases hik : i = k <;> simp [hik]
  have hinj : Function.Injective e := fun u v huv ↦ Finsupp.ext fun i ↦
    (he_eval u i).symm.trans
      ((congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ x (i, 0)) (congrArg Subtype.val huv)).trans
        (he_eval v i))
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective e hinj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

/-- `ContinuousLinearMap.lpDoubleShift` is not Fredholm ($V \in \Phi_+ \setminus \Phi$). -/
theorem not_isFredholm_lpDoubleShift : ¬ lpDoubleShift.IsFredholm :=
  fun h ↦ not_cofg_range_lpDoubleShift h.finite_coker

/-- `ContinuousLinearMap.lpDoubleShift` has nullity $\alpha(V) = 0$. -/
@[simp, grind =] theorem nullity_lpDoubleShift : lpDoubleShift.nullity = 0 :=
  (nullity_eq_zero_iff lpDoubleShift).mpr ker_lpDoubleShift_eq_bot

/-- `ContinuousLinearMap.lpDoubleShift` has deficiency $\beta(V) = \infty$. -/
@[simp, grind =] theorem deficiency_lpDoubleShift : lpDoubleShift.deficiency = ⊤ :=
  (deficiency_eq_top_iff lpDoubleShift).mpr not_cofg_range_lpDoubleShift

/-- `ContinuousLinearMap.lpDoubleShift` has extended Fredholm index $-\infty$. -/
@[simp, grind =] theorem extendedIndex_lpDoubleShift : lpDoubleShift.extendedIndex = ⊥ :=
  (extendedIndex_eq_bot_iff lpDoubleShift).mpr
    ⟨isUpperSemiFredholm_lpDoubleShift.finite_ker, not_cofg_range_lpDoubleShift⟩

/-- The Hilbert-space adjoint $V^*$ of `lpDoubleShift` is lower semi-Fredholm. -/
theorem isLowerSemiFredholm_adjoint_lpDoubleShift : (lpDoubleShift†).IsLowerSemiFredholm :=
  (isLowerSemiFredholm_adjoint_iff lpDoubleShift).mpr isUpperSemiFredholm_lpDoubleShift

/-- The Hilbert-space adjoint $V^*$ is not Fredholm ($V^* \in \Phi_- \setminus \Phi$). -/
theorem not_isFredholm_adjoint_lpDoubleShift : ¬ (lpDoubleShift†).IsFredholm :=
  fun h ↦ not_isFredholm_lpDoubleShift (by simpa using h.adjoint)

/-- The Hilbert-space adjoint $V^*$ has nullity $\alpha(V^*) = \infty$. -/
@[simp, grind =] theorem nullity_adjoint_lpDoubleShift : (lpDoubleShift†).nullity = ⊤ := by
  rw [nullity_adjoint_eq_deficiency lpDoubleShift isClosed_range_lpDoubleShift,
    deficiency_lpDoubleShift]

/-- The Hilbert-space adjoint $V^*$ has deficiency $\beta(V^*) = 0$. -/
@[simp, grind =] theorem deficiency_adjoint_lpDoubleShift : (lpDoubleShift†).deficiency = 0 := by
  rw [deficiency_adjoint_eq_nullity lpDoubleShift isClosed_range_lpDoubleShift,
    nullity_lpDoubleShift]

/-- The Hilbert-space adjoint $V^*$ has extended Fredholm index $+\infty$. -/
@[simp, grind =] theorem extendedIndex_adjoint_lpDoubleShift : (lpDoubleShift†).extendedIndex = ⊤ :=
  by rw [extendedIndex_adjoint lpDoubleShift isClosed_range_lpDoubleShift,
    extendedIndex_lpDoubleShift, EReal.neg_bot]
end ShiftWitness
end
end ContinuousLinearMap
