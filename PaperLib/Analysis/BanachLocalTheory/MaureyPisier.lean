module

public import PaperLib.Analysis.BanachLocalTheory.TypeCotype
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp

import PaperLib.Analysis.BanachLocalTheory.ComplexDvoretzky
import PaperLib.Analysis.BanachLocalTheory.KrivineSpreading
import PaperLib.Analysis.BanachLocalTheory.PisierEndpoints
import PaperLib.Analysis.BanachLocalTheory.StableType

/-!
# Rademacher Type/Cotype Indices and the Maurey--Pisier Theorem

This module develops the optimal Rademacher type and cotype indices `typeIndex E ∈ [1, 2]` and
`cotypeIndex E ∈ [2, ∞]` under standard Lean axioms, characterizes finite representability of
`ℓ_p(ℕ, 𝕜)` via
finite-dimensional `PiLp p` embeddings across `1 ≤ p ≤ ∞`, proves base cases in Lean with standard
axioms and
hypothesis-sharpness counterexamples, and proves the canonical Maurey--Pisier theorem
together with its consequences.

## Main declarations

- `TauCeti.typeIndex`, `TauCeti.cotypeIndex`, `TauCeti.typeIndex_def`, `TauCeti.cotypeIndex_def`:
  optimal Rademacher type/cotype indices and core order/attainment API (`one_le_typeIndex`,
  `typeIndex_le_two`, `two_le_cotypeIndex`, `exists_hasType_of_lt_typeIndex`,
  `exists_hasCotype_of_cotypeIndex_lt`, `one_lt_typeIndex_iff`, `cotypeIndex_lt_top_iff`).
- `TauCeti.HasType.of_finitelyRepresentable`, `TauCeti.HasCotype.of_finitelyRepresentable`,
  `TauCeti.typeIndex_le_of_finitelyRepresentable`,
  `TauCeti.cotypeIndex_le_of_finitelyRepresentable`,
  `TauCeti.typeIndex_eq_of_continuousLinearEquiv`,
  `TauCeti.cotypeIndex_eq_of_continuousLinearEquiv`: finite representability inheritance and
  topological isomorphism invariance.
- `TauCeti.typeIndex_of_innerProductSpace`, `TauCeti.cotypeIndex_of_innerProductSpace`,
  `TauCeti.HasType.le_of_lp_rclike`, `TauCeti.HasCotype.le_of_lp_rclike`,
  `TauCeti.not_hasCotype_lp_top_rclike`, `TauCeti.typeIndex_lp`, `TauCeti.cotypeIndex_lp`,
  `TauCeti.cotypeIndex_lp_top`: exact evaluations on inner product spaces and `ℓ_r(ℕ, 𝕜)`.
- `TauCeti.finitelyRepresentable_lp_iff`: finite `PiLp p` characterization across `1 ≤ p ≤ ∞`.
- `TauCeti.finitelyRepresentable_lp_two_of_innerProductSpace`,
  `TauCeti.finitelyRepresentable_lp_typeIndex_of_innerProductSpace`,
  `TauCeti.finitelyRepresentable_lp_cotypeIndex_of_innerProductSpace`,
  `TauCeti.finitelyRepresentable_lp_typeIndex_lp`,
  `TauCeti.finitelyRepresentable_lp_cotypeIndex_lp`: proved under standard Lean axioms, base-case
  witnesses.
- `TauCeti.not_finitelyRepresentable_lp_of_finiteDimensional`,
  `TauCeti.not_finitelyRepresentable_lp_typeIndex_euclideanSpace_two`,
  `TauCeti.not_finitelyRepresentable_lp_cotypeIndex_euclideanSpace_two`,
  `TauCeti.not_finitelyRepresentable_lp_of_lt_typeIndex`,
  `TauCeti.not_finitelyRepresentable_lp_of_cotypeIndex_lt`,
  `TauCeti.not_finitelyRepresentable_lp_one_lp_two`,
  `TauCeti.not_finitelyRepresentable_lp_top_lp_two`: sharpness under standard Lean axioms
  counterexamples.
- `TauCeti.maurey_pisier_finitelyRepresentable`: canonical Maurey--Pisier theorem and its
  consequences (`finitelyRepresentable_lp_typeIndex`,
  `finitelyRepresentable_lp_cotypeIndex`, `exists_piLp_typeIndex_embedding`,
  `exists_piLp_cotypeIndex_embedding`,
  `exists_nontrivial_type_iff_not_finitelyRepresentable_lp_one`,
  `exists_finite_cotype_iff_not_finitelyRepresentable_lp_top`,
  `typeIndex_eq_sInf_finitelyRepresentable`, `cotypeIndex_eq_sSup_finitelyRepresentable`,
  `krivine_exists_finitelyRepresentable_lp`).
-/

public section

noncomputable section

open Filter Finset Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### Section 1: Rademacher type and cotype indices (proved under standard Lean axioms) -/

section TypeCotypeIndex

variable (E : Type*) [SeminormedAddCommGroup E]

/-- The **Rademacher type index** `p(E) ∈ [1, 2]` of a seminormed abelian group `E`, defined as the
supremum of all exponents `p ∈ [1, 2]` for which `E` has Rademacher type `p`. -/
def typeIndex : ℝ≥0∞ := sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, HasType E p C}

/-- The **Rademacher cotype index** `q(E) ∈ [2, ∞]` of a seminormed abelian group `E`, defined as
the infimum of all exponents `q ∈ [2, ∞]` for which `E` has Rademacher cotype `q`. -/
def cotypeIndex : ℝ≥0∞ := sInf {q : ℝ≥0∞ | 2 ≤ q ∧ ∃ C : ℝ≥0, HasCotype E q C}

/-- Defining formula for `typeIndex`. -/
theorem typeIndex_def :
    typeIndex E = sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, HasType E p C} := (rfl)

/-- Defining formula for `cotypeIndex`. -/
theorem cotypeIndex_def :
    cotypeIndex E = sInf {q : ℝ≥0∞ | 2 ≤ q ∧ ∃ C : ℝ≥0, HasCotype E q C} := (rfl)

/-- Every seminormed abelian group has Rademacher type index at least `1`. -/
theorem one_le_typeIndex : 1 ≤ typeIndex E := le_sSup ⟨le_rfl, one_le_two, 1, hasType_one E⟩

/-- Every seminormed abelian group has Rademacher type index at most `2`. -/
theorem typeIndex_le_two : typeIndex E ≤ 2 := sSup_le fun _ hp ↦ hp.2.1

/-- The Rademacher type index is always nonzero. -/
theorem typeIndex_ne_zero : typeIndex E ≠ 0 := (zero_lt_one.trans_le (one_le_typeIndex E)).ne'

/-- The Rademacher type index is always finite. -/
theorem typeIndex_ne_top : typeIndex E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofNat_ne_top (typeIndex_le_two E)

/-- Every seminormed abelian group has Rademacher cotype index at least `2`. -/
theorem two_le_cotypeIndex : 2 ≤ cotypeIndex E := le_sInf fun _ hq ↦ hq.1

/-- Every seminormed abelian group has Rademacher cotype index at least `1`. -/
theorem one_le_cotypeIndex : 1 ≤ cotypeIndex E := one_le_two.trans (two_le_cotypeIndex E)

/-- The Rademacher cotype index is always nonzero. -/
theorem cotypeIndex_ne_zero : cotypeIndex E ≠ 0 :=
  (zero_lt_one.trans_le (one_le_cotypeIndex E)).ne'

/-- Typeclass fact recording `1 ≤ typeIndex E` for `lp` and `PiLp` instances. -/
instance instFactOneLeTypeIndex : Fact (1 ≤ typeIndex E) := ⟨one_le_typeIndex E⟩

/-- Typeclass fact recording `1 ≤ cotypeIndex E` for `lp` and `PiLp` instances. -/
instance instFactOneLeCotypeIndex : Fact (1 ≤ cotypeIndex E) := ⟨one_le_cotypeIndex E⟩

variable {E}

/-- Any Rademacher type exponent `p ∈ [1, 2]` of `E` is bounded above by `typeIndex E`. -/
theorem HasType.le_typeIndex {p : ℝ≥0∞} {C : ℝ≥0} (h : HasType E p C)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) : p ≤ typeIndex E := le_sSup ⟨hp₁, hp₂, C, h⟩

/-- Any Rademacher cotype exponent `q ≥ 2` of `E` bounds `cotypeIndex E` from above. -/
theorem HasCotype.cotypeIndex_le {q : ℝ≥0∞} {C : ℝ≥0} (h : HasCotype E q C)
    (hq₂ : 2 ≤ q) : cotypeIndex E ≤ q := sInf_le ⟨hq₂, C, h⟩

/-- Every exponent `p ∈ [1, typeIndex E)` is achieved as a Rademacher type of `E`. -/
theorem exists_hasType_of_lt_typeIndex {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp : p < typeIndex E) :
    ∃ C : ℝ≥0, HasType E p C := by
  obtain ⟨_, ⟨_, _, C, hC⟩, hpp'⟩ := lt_sSup_iff.1 hp
  exact ⟨C, hC.mono_exponent hp₁ hpp'.le⟩

/-- Every exponent `q > cotypeIndex E` is achieved as a Rademacher cotype of `E`. -/
theorem exists_hasCotype_of_cotypeIndex_lt {q : ℝ≥0∞} (hq : cotypeIndex E < q) :
    ∃ C : ℝ≥0, HasCotype E q C := by
  obtain ⟨_, ⟨hq'₂, C, hC⟩, hq'q⟩ := sInf_lt_iff.1 hq
  exact ⟨C, hC.mono_exponent (one_le_two.trans hq'₂) hq'q.le⟩

/-- `E` has `1 < typeIndex E` iff `E` has nontrivial Rademacher type `p ∈ (1, 2]`. -/
theorem one_lt_typeIndex_iff :
    1 < typeIndex E ↔ ∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, HasType E p C :=
  ⟨fun h ↦ let ⟨p, ⟨_, hp₂, hC⟩, hp₁⟩ := lt_sSup_iff.1 h; ⟨p, hp₁, hp₂, hC⟩,
   fun ⟨_, hp₁, hp₂, _, hC⟩ ↦ hp₁.trans_le (hC.le_typeIndex hp₁.le hp₂)⟩

/-- `E` has `cotypeIndex E < ∞` iff `E` has finite Rademacher cotype `q ∈ [2, ∞)`. -/
theorem cotypeIndex_lt_top_iff :
    cotypeIndex E < ∞ ↔ ∃ q : ℝ≥0∞, 2 ≤ q ∧ q ≠ ∞ ∧ ∃ C : ℝ≥0, HasCotype E q C :=
  ⟨fun h ↦ let ⟨q, ⟨hq₂, hC⟩, hq_top⟩ := sInf_lt_iff.1 h; ⟨q, hq₂, hq_top.ne, hC⟩,
   fun ⟨_, hq₂, hq_top, _, hC⟩ ↦ (hC.cotypeIndex_le hq₂).trans_lt (lt_top_iff_ne_top.2 hq_top)⟩

end TypeCotypeIndex

/-! ### Finite representability inheritance and isomorphism invariance -/

section Inheritance

private lemma le_of_forall_one_sub_mul_le_one_add_mul {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * a ≤ (1 + ε) * b) : a ≤ b := by
  by_contra! hlt
  have hsum_pos : 0 < a + b := by linarith
  set ε : ℝ := min ((a - b) / (2 * (a + b))) (1 / 2)
  have hε0 : 0 < ε := lt_min (div_pos (by linarith) (by positivity)) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_le : ε * (a + b) ≤ (a - b) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hsum_pos.le).trans_eq
      (by field_simp [hsum_pos.ne'])
  linarith [h ε hε0 hε1]

private lemma rademacherSecondMoment_subtype {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Submodule 𝕜 E) {n : ℕ} (y : Fin n → S) :
    rademacherSecondMoment y = rademacherSecondMoment (fun i ↦ (y i : E)) := by
  have h1 := rademacherSecondMoment_le_mul_map S.subtypeₗᵢ (K := 1) (fun _ ↦ by simp) y
  have h2 := rademacherSecondMoment_map_le S.subtypeₗᵢ (M := 1) (fun _ ↦ by simp) y
  simp only [one_mul, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at h1 h2
  exact le_antisymm h1 h2

private lemma norm_toLp_subtype {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Submodule 𝕜 E) {p : ℝ≥0∞} {n : ℕ}
    (y : Fin n → S) : ‖WithLp.toLp p y‖ = ‖WithLp.toLp p (fun i ↦ (y i : E))‖ :=
  le_antisymm (PiLp.norm_mono fun i ↦ (Submodule.norm_coe (y i)).le)
    (PiLp.norm_mono fun i ↦ (Submodule.norm_coe (y i)).ge)

private lemma mul_cancel_one_sub {ε C a b : ℝ} (h1ε : 0 < 1 - ε)
    (h : a ≤ (1 - ε)⁻¹ * C * (1 + ε) * b) : (1 - ε) * a ≤ (1 + ε) * (C * b) :=
  (mul_le_mul_of_nonneg_left h h1ε.le).trans_eq (by field_simp [h1ε.ne'])

section FRInheritance

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_span_map_bounds {n : ℕ} (y : Fin n → E) (hFR : FinitelyRepresentable 𝕜 E F)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range y)
    ∃ (T : S →L[𝕜] F) (K M : ℝ≥0), (K : ℝ) = (1 - ε)⁻¹ ∧ (M : ℝ) = 1 + ε ∧
      (∀ x : S, ‖x‖ ≤ (K : ℝ) * ‖T x‖) ∧ (∀ x : S, ‖T x‖ ≤ (M : ℝ) * ‖x‖) := by
  intro S
  have hS : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  obtain ⟨T, hT⟩ := hFR.exists_continuousLinearMap S hε0
  refine ⟨T, ⟨(1 - ε)⁻¹, inv_nonneg.2 (sub_pos.2 hε1).le⟩, ⟨1 + ε, by linarith⟩, rfl, rfl,
    fun x ↦ ?_, fun x ↦ (hT x).2⟩
  change ‖x‖ ≤ (1 - ε)⁻¹ * ‖T x‖; rw [le_inv_mul_iff₀ (sub_pos.2 hε1)]; exact (hT x).1

/-- **Finite representability inheritance of Rademacher type.** If `E` is finitely representable in
`F` and `F` has Rademacher type `p` (`1 ≤ p`) with constant `C`, then `E` has Rademacher type `p`
with the exact same constant `C`. -/
theorem HasType.of_finitelyRepresentable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
    (hFR : FinitelyRepresentable 𝕜 E F) (hF : HasType F p C) : HasType E p C := by
  rw [hasType_iff]
  intro n y
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range y)
  let yS : Fin n → S := fun i ↦ ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine le_of_forall_one_sub_mul_le_one_add_mul
    (mul_nonneg C.coe_nonneg (PiLp.norm_nonneg' _)) fun ε hε0 hε1 ↦ ?_
  obtain ⟨T, K, M, hK_eq, hM_eq, hK, hM⟩ := exists_span_map_bounds y hFR hε0 hε1
  have hS_type := hasType_iff.1 (hF.of_map T hK hM) n yS
  have hyS : (fun i ↦ (yS i : E)) = y := rfl
  have hKM : ((K * C * M : ℝ≥0) : ℝ) = (1 - ε)⁻¹ * (C : ℝ) * (1 + ε) := by
    rw [NNReal.coe_mul, NNReal.coe_mul, hK_eq, hM_eq]
  rw [rademacherSecondMoment_subtype S yS, norm_toLp_subtype S yS, hyS, hKM] at hS_type
  exact mul_cancel_one_sub (sub_pos.2 hε1) hS_type

/-- **Finite representability inheritance of Rademacher cotype.** If `E` is finitely representable
in `F` and `F` has Rademacher cotype `q` (`1 ≤ q`) with constant `C`, then `E` has Rademacher
cotype `q` with the exact same constant `C`. -/
theorem HasCotype.of_finitelyRepresentable {q : ℝ≥0∞} [Fact (1 ≤ q)] {C : ℝ≥0}
    (hFR : FinitelyRepresentable 𝕜 E F) (hF : HasCotype F q C) : HasCotype E q C := by
  rw [hasCotype_iff]
  intro n y
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range y)
  let yS : Fin n → S := fun i ↦ ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine le_of_forall_one_sub_mul_le_one_add_mul
    (mul_nonneg C.coe_nonneg (rademacherSecondMoment_nonneg y)) fun ε hε0 hε1 ↦ ?_
  obtain ⟨T, K, M, hK_eq, hM_eq, hK, hM⟩ := exists_span_map_bounds y hFR hε0 hε1
  have hS_cotype := hasCotype_iff.1 (hF.of_map T hK hM) n yS
  have hyS : (fun i ↦ (yS i : E)) = y := rfl
  have hKM : ((K * C * M : ℝ≥0) : ℝ) = (1 - ε)⁻¹ * (C : ℝ) * (1 + ε) := by
    rw [NNReal.coe_mul, NNReal.coe_mul, hK_eq, hM_eq]
  rw [rademacherSecondMoment_subtype S yS, norm_toLp_subtype S yS, hyS, hKM] at hS_cotype
  exact mul_cancel_one_sub (sub_pos.2 hε1) hS_cotype

/-- Finite representability reverses the Rademacher type index: `typeIndex F ≤ typeIndex E`. -/
theorem typeIndex_le_of_finitelyRepresentable
    (hFR : FinitelyRepresentable 𝕜 E F) : typeIndex F ≤ typeIndex E :=
  sSup_le_sSup fun p ⟨hp₁, hp₂, C, hC⟩ ↦ by
    have : Fact (1 ≤ p) := ⟨hp₁⟩; exact ⟨hp₁, hp₂, C, hC.of_finitelyRepresentable hFR⟩

/-- Finite representability preserves order on the Rademacher cotype index:
`cotypeIndex E ≤ cotypeIndex F`. -/
theorem cotypeIndex_le_of_finitelyRepresentable
    (hFR : FinitelyRepresentable 𝕜 E F) : cotypeIndex E ≤ cotypeIndex F :=
  sInf_le_sInf fun q ⟨hq₂, C, hC⟩ ↦ by
    have : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
    exact ⟨hq₂, C, hC.of_finitelyRepresentable hFR⟩

end FRInheritance

section EquivInvariance

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Rademacher type index is invariant under continuous linear equivalences. -/
theorem typeIndex_eq_of_continuousLinearEquiv (U : E ≃L[𝕜] F) : typeIndex E = typeIndex F := by
  refine congrArg sSup (Set.ext fun p ↦ ⟨?_, ?_⟩)
  · rintro ⟨hp₁, hp₂, _, hC⟩
    have : Fact (1 ≤ p) := ⟨hp₁⟩; exact ⟨hp₁, hp₂, _, hC.of_continuousLinearEquiv U.symm⟩
  · rintro ⟨hp₁, hp₂, _, hC⟩
    have : Fact (1 ≤ p) := ⟨hp₁⟩; exact ⟨hp₁, hp₂, _, hC.of_continuousLinearEquiv U⟩

/-- The Rademacher cotype index is invariant under continuous linear equivalences. -/
theorem cotypeIndex_eq_of_continuousLinearEquiv (U : E ≃L[𝕜] F) :
    cotypeIndex E = cotypeIndex F := by
  refine congrArg sInf (Set.ext fun q ↦ ⟨?_, ?_⟩)
  · rintro ⟨hq₂, _, hC⟩
    have : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
    exact ⟨hq₂, _, hC.of_continuousLinearEquiv U.symm⟩
  · rintro ⟨hq₂, _, hC⟩
    have : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
    exact ⟨hq₂, _, hC.of_continuousLinearEquiv U⟩

end EquivInvariance

end Inheritance

/-! ### Exact evaluations on inner product spaces and `lp (fun _ : ℕ ↦ 𝕜) r` -/

section Evaluations

/-- Every inner product space over `ℝ` or `ℂ` has Rademacher type index `2`. -/
theorem typeIndex_of_innerProductSpace (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : typeIndex H = 2 :=
  le_antisymm (typeIndex_le_two H)
    ((hasType_two_of_innerProductSpace 𝕜 H).le_typeIndex one_le_two le_rfl)

/-- Every inner product space over `ℝ` or `ℂ` has Rademacher cotype index `2`. -/
theorem cotypeIndex_of_innerProductSpace (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : cotypeIndex H = 2 :=
  le_antisymm ((hasCotype_two_of_innerProductSpace 𝕜 H).cotypeIndex_le le_rfl)
    (two_le_cotypeIndex H)

private lemma memℓp_ofReal (𝕜 : Type*) [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (x : lp (fun _ : ℕ ↦ ℝ) r) : Memℓp (fun n : ℕ ↦ (x n : 𝕜)) r := by
  have hnorm : ∀ n, ‖(x n : 𝕜)‖ = ‖x n‖ := fun n ↦ by rw [RCLike.norm_ofReal, Real.norm_eq_abs]
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [memℓp_infty_iff]
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (lp.memℓp x)
    exact ⟨C, by rintro _ ⟨n, rfl⟩; dsimp only; rw [hnorm n]; exact hC ⟨n, rfl⟩⟩
  · have hr_pos : 0 < r.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top
    rw [memℓp_gen_iff hr_pos]; simpa [hnorm] using (memℓp_gen_iff hr_pos).1 (lp.memℓp x)

private def lpOfRealLinearIsometry (𝕜 : Type*) [RCLike 𝕜] (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    lp (fun _ : ℕ ↦ ℝ) r →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ 𝕜) r where
  toFun x := ⟨fun n ↦ (x n : 𝕜), memℓp_ofReal 𝕜 x⟩
  map_add' x y := by ext n; change ((x n + y n : ℝ) : 𝕜) = (x n : 𝕜) + (y n : 𝕜); simp
  map_smul' c x := by
    ext n; change ((c * x n : ℝ) : 𝕜) = c • (x n : 𝕜); simp [Algebra.smul_def]
  norm_map' x := by
    have hnorm : ∀ n, ‖(x n : 𝕜)‖ = ‖x n‖ := fun n ↦ by rw [RCLike.norm_ofReal, Real.norm_eq_abs]
    rcases eq_or_ne r ∞ with rfl | hr_top
    · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]; congr 1; funext n; exact hnorm n
    · have hr_pos : 0 < r.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top
      rw [lp.norm_eq_tsum_rpow hr_pos, lp.norm_eq_tsum_rpow hr_pos]
      congr 2; funext n; change ‖(x n : 𝕜)‖ ^ r.toReal = ‖x n‖ ^ r.toReal; rw [hnorm n]

/-- **Sharpness of Rademacher type on `ℓ_r(ℕ, 𝕜)`.** For `1 ≤ r < ∞` and `1 ≤ p`, if
`lp (fun _ : ℕ ↦ 𝕜) r` has Rademacher type `p`, then `p ≤ r`. -/
theorem HasType.le_of_lp_rclike {𝕜 : Type*} [RCLike 𝕜] {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)]
    {C : ℝ≥0} (hr : r ≠ ∞) (h : HasType (lp (fun _ : ℕ ↦ 𝕜) r) p C) : p ≤ r :=
  (h.of_linearIsometry (lpOfRealLinearIsometry 𝕜 r)).le_of_lp hr

/-- **Sharpness of Rademacher cotype on `ℓ_r(ℕ, 𝕜)`.** For `1 ≤ r < ∞` and `1 ≤ q`, if
`lp (fun _ : ℕ ↦ 𝕜) r` has Rademacher cotype `q`, then `r ≤ q`. -/
theorem HasCotype.le_of_lp_rclike {𝕜 : Type*} [RCLike 𝕜] {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    {C : ℝ≥0} (hr : r ≠ ∞) (h : HasCotype (lp (fun _ : ℕ ↦ 𝕜) r) q C) : r ≤ q :=
  (h.of_linearIsometry (lpOfRealLinearIsometry 𝕜 r)).le_of_lp hr

/-- **Failure of finite Rademacher cotype on `ℓ_∞(ℕ, 𝕜)`.** For every finite `q ∈ [1, ∞)` and
constant `C`, `lp (fun _ : ℕ ↦ 𝕜) ∞` does not have Rademacher cotype `q`. -/
theorem not_hasCotype_lp_top_rclike {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (C : ℝ≥0) : ¬HasCotype (lp (fun _ : ℕ ↦ 𝕜) ∞) q C := fun h ↦
  not_hasCotype_lp_top hq C (h.of_linearIsometry (lpOfRealLinearIsometry 𝕜 ∞))

/-- For `1 ≤ r ≤ 2`, the Rademacher type index of `lp (fun _ : ℕ ↦ 𝕜) r` equals `r`. -/
theorem typeIndex_lp (𝕜 : Type*) [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 2) :
    typeIndex (lp (fun _ : ℕ ↦ 𝕜) r) = r := by
  refine le_antisymm (sSup_le fun p ⟨hp₁, _, _, hC⟩ ↦ ?_)
    ((hasType_lp (𝕜 := 𝕜) (κ := ℕ) hr).le_typeIndex Fact.out hr)
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  exact hC.le_of_lp_rclike (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hr)

/-- For `2 ≤ r < ∞`, the Rademacher cotype index of `lp (fun _ : ℕ ↦ 𝕜) r` equals `r`. -/
theorem cotypeIndex_lp (𝕜 : Type*) [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr₂ : 2 ≤ r) (hr_top : r ≠ ∞) : cotypeIndex (lp (fun _ : ℕ ↦ 𝕜) r) = r := by
  refine le_antisymm ((hasCotype_lp (𝕜 := 𝕜) (κ := ℕ) hr₂ hr_top).cotypeIndex_le hr₂)
    (le_sInf fun q ⟨hq₂, _, hC⟩ ↦ ?_)
  have : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
  exact hC.le_of_lp_rclike hr_top

/-- The Rademacher cotype index of `lp (fun _ : ℕ ↦ 𝕜) ∞` equals `∞`. -/
theorem cotypeIndex_lp_top (𝕜 : Type*) [RCLike 𝕜] :
    cotypeIndex (lp (fun _ : ℕ ↦ 𝕜) ∞) = ∞ := by
  refine eq_top_iff.2 (le_sInf fun q ⟨hq₂, C, hC⟩ ↦ ?_)
  have : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
  by_contra! hlt
  exact not_hasCotype_lp_top_rclike hlt.ne C hC

end Evaluations

/-! ### Finite-dimensional `PiLp p` characterization of finite representability of `ℓ_p` -/

section PiLpCharacterization

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memℓp_lpFinEmbed {n : ℕ} (x : PiLp p (fun _ : Fin n ↦ 𝕜)) :
    Memℓp (fun k : ℕ ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0) p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memℓp_infty_iff]
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < n
    · simp only [dite_eq_left, hk]; exact PiLp.norm_apply_le x ⟨k, hk⟩
    · simp [hk, norm_nonneg]
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    rw [memℓp_gen_iff hp_pos]
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
    have hnot : ¬k < n := by simpa [Finset.mem_range] using hk
    simp [hnot, Real.zero_rpow hp_pos.ne']

variable (𝕜 p) in
private def lpFinEmbed (n : ℕ) :
    PiLp p (fun _ : Fin n ↦ 𝕜) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p where
  toFun x := ⟨fun k ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0, memℓp_lpFinEmbed x⟩
  map_add' x y := by
    ext k
    change (if hk : k < n then (x + y).ofLp ⟨k, hk⟩ else 0) =
      (if hk : k < n then x.ofLp ⟨k, hk⟩ else 0) + (if hk : k < n then y.ofLp ⟨k, hk⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    ext k
    change (if hk : k < n then (c • x).ofLp ⟨k, hk⟩ else 0) =
      c • (if hk : k < n then x.ofLp ⟨k, hk⟩ else 0)
    split_ifs <;> simp
  norm_map' x := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦ ?_) ?_
      · change ‖if hk : k < n then x.ofLp ⟨k, hk⟩ else 0‖ ≤ ‖x‖
        by_cases hk : k < n
        · simp only [dite_eq_left, hk]; exact PiLp.norm_apply_le x ⟨k, hk⟩
        · simp [hk, norm_nonneg]
      · rw [PiLp.norm_eq_ciSup]
        rcases isEmpty_or_nonempty (Fin n) with hn | hn
        · simp [norm_nonneg]
        · exact ciSup_le fun i ↦ by
            simpa [i.isLt] using lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero
              (⟨fun k ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0, memℓp_lpFinEmbed x⟩ :
                lp (fun _ : ℕ ↦ 𝕜) ∞) (i : ℕ)
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      rw [lp.norm_eq_tsum_rpow hp_pos, PiLp.norm_eq_sum hp_pos]
      congr 1
      rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ ?_, ← Fin.sum_univ_eq_sum_range _ n]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      · have hnot : ¬k < n := by simpa [Finset.mem_range] using hk
        simp [hnot, Real.zero_rpow hp_pos.ne']

private lemma piLp_trunc_rpow (hp_top : p ≠ ∞) (N : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖WithLp.toLp p (fun i : Fin N ↦ f (i : ℕ))‖ ^ p.toReal =
      ∑ k ∈ Finset.range N, ‖f k‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  rw [PiLp.norm_eq_sum hp_pos,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    Fin.sum_univ_eq_sum_range (fun k ↦ ‖f k‖ ^ p.toReal) N]

variable (𝕜 p) in
private def lpTruncLM (N : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] PiLp p (fun _ : Fin N ↦ 𝕜) where
  toFun f := WithLp.toLp p (fun i : Fin N ↦ f (i : ℕ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma norm_lpTruncLM_le (N : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖lpTruncLM 𝕜 p N f‖ ≤ ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · simp [norm_nonneg]
    · exact ciSup_le fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f (i : ℕ)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).1 ?_
    exact (piLp_trunc_rpow hp_top N f).trans_le (lp.sum_rpow_le_norm_rpow hp_pos f (Finset.range N))

variable (𝕜 p) in
private def lpTrunc (N : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] PiLp p (fun _ : Fin N ↦ 𝕜) :=
  (lpTruncLM 𝕜 p N).mkContinuous 1 fun f ↦ by simpa [one_mul] using norm_lpTruncLM_le N f

private lemma norm_lpTrunc_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (f : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖lpTrunc 𝕜 p N₁ f‖ ≤ ‖lpTrunc 𝕜 p N₂ f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin N₁) with h1 | h1
    · simp [norm_nonneg]
    · exact ciSup_le fun i ↦ PiLp.norm_apply_le (lpTrunc 𝕜 ∞ N₂ f) ⟨i.val, i.isLt.trans_le hN⟩
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).1 ?_
    change ‖WithLp.toLp p (fun i : Fin N₁ ↦ f (i : ℕ))‖ ^ p.toReal ≤
      ‖WithLp.toLp p (fun i : Fin N₂ ↦ f (i : ℕ))‖ ^ p.toReal
    rw [piLp_trunc_rpow hp_top N₁ f, piLp_trunc_rpow hp_top N₂ f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

private lemma exists_lt_norm_lpTrunc (f : lp (fun _ : ℕ ↦ 𝕜) p) {c : ℝ} (hc : c < ‖f‖) :
    ∃ N : ℕ, c < ‖lpTrunc 𝕜 p N f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lp.norm_eq_ciSup] at hc
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖f k‖) :=
      ⟨‖f‖, by rintro _ ⟨k, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero f k⟩
    obtain ⟨k, hk⟩ := (lt_ciSup_iff hbdd).1 hc
    exact ⟨k + 1, hk.trans_le
      (PiLp.norm_apply_le (lpTrunc 𝕜 ∞ (k + 1) f) ⟨k, Nat.lt_succ_self k⟩)⟩
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    by_cases hc0 : c < 0
    · exact ⟨0, hc0.trans_le (norm_nonneg _)⟩
    · push Not at hc0
      have hhas : HasSum (fun k : ℕ ↦ ‖f k‖ ^ p.toReal) (‖f‖ ^ p.toReal) := by
        rw [lp.norm_rpow_eq_tsum hp_pos]; exact ((lp.memℓp f).summable hp_pos).hasSum
      obtain ⟨N, hN⟩ :=
        (hhas.tendsto_sum_nat.eventually (Ioi_mem_nhds (Real.rpow_lt_rpow hc0 hc hp_pos))).exists
      refine ⟨N, (Real.rpow_lt_rpow_iff hc0 (norm_nonneg _) hp_pos).1 ?_⟩
      change c ^ p.toReal < ‖WithLp.toLp p (fun i : Fin N ↦ f (i : ℕ))‖ ^ p.toReal
      rwa [piLp_trunc_rpow hp_top N f]

private lemma exists_lpTrunc_lower_bound (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
    [FiniteDimensional 𝕜 S] {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ x : S, (1 - δ) * ‖x‖ ≤ ‖lpTrunc 𝕜 p N x‖ := by
  have hη : 0 < δ / 3 := by positivity
  obtain ⟨t, ht_cov⟩ := (isCompact_sphere (0 : S) 1).elim_finite_subcover
    (fun y : Metric.sphere (0 : S) 1 ↦ Metric.ball y.val (δ / 3))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hη⟩)
  have hN_each : ∀ y : Metric.sphere (0 : S) 1, ∃ N : ℕ, 1 - δ / 3 < ‖lpTrunc 𝕜 p N y.val‖ :=
    fun y ↦ exists_lt_norm_lpTrunc (y.val : lp (fun _ : ℕ ↦ 𝕜) p) <| by
      rw [Submodule.norm_coe, mem_sphere_zero_iff_norm.1 y.property]; linarith
  choose N_of hN_of using hN_each
  set N : ℕ := ∑ z ∈ t, N_of z with hN_def
  refine ⟨N, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let u : S := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, RCLike.norm_ofReal]
      rw [abs_of_pos (inv_pos.2 hx_pos), inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨y, hyt, huy⟩ := Set.mem_iUnion₂.1 (ht_cov (mem_sphere_zero_iff_norm.2 hu_norm))
    have hle_N : N_of y ≤ N := by
      rw [hN_def]; exact Finset.single_le_sum (f := N_of) (fun _ _ ↦ Nat.zero_le _) hyt
    have hy_trunc : 1 - δ / 3 < ‖lpTrunc 𝕜 p N y.val‖ :=
      (hN_of y).trans_le (norm_lpTrunc_mono hle_N (y.val : lp (fun _ : ℕ ↦ 𝕜) p))
    have hdiff : ‖lpTrunc 𝕜 p N ((u : lp (fun _ : ℕ ↦ 𝕜) p) - y.val)‖ < δ / 3 := by
      have hdist : ‖u - y.val‖ < δ / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using huy
      exact (norm_lpTruncLM_le N _).trans_lt
        (by simpa [Submodule.coe_sub] using (Submodule.norm_coe (u - y.val)).trans_lt hdist)
    have hu_trunc : 1 - δ ≤ ‖lpTrunc 𝕜 p N u‖ := by
      have htri := norm_sub_norm_le (lpTrunc 𝕜 p N y.val) (lpTrunc 𝕜 p N u)
      rw [norm_sub_rev, ← map_sub] at htri; linarith
    have hscale : ‖lpTrunc 𝕜 p N u‖ = ‖x‖⁻¹ * ‖lpTrunc 𝕜 p N x‖ := by
      change ‖lpTrunc 𝕜 p N (((‖x‖⁻¹ : ℝ) : 𝕜) • (x : lp (fun _ : ℕ ↦ 𝕜) p))‖ = _
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hx_pos)]
    rwa [hscale, ← div_eq_inv_mul, le_div_iff₀ hx_pos] at hu_trunc

/-- **Finite-dimensional `PiLp p` characterization of finite representability of `ℓ_p(ℕ, 𝕜)`.**
For `𝕜 ∈ {ℝ, ℂ}`, `1 ≤ p ≤ ∞`, and a normed `𝕜`-space `X`, `lp (fun _ : ℕ ↦ 𝕜) p` is finitely
representable in `X` iff every `PiLp p (fun _ : Fin n ↦ 𝕜)` embeds into `X` with distortion
`1 ± ε` for all `ε > 0`. -/
theorem finitelyRepresentable_lp_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) X ↔
      ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
        ∃ T : PiLp p (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
          ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  constructor
  · intro hFR n ε hε
    let j := lpFinEmbed 𝕜 p n
    let S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := LinearMap.range j.toLinearMap
    have hS : FiniteDimensional 𝕜 S := LinearMap.finiteDimensional_range j.toLinearMap
    obtain ⟨T₀, hT₀⟩ := hFR.exists_continuousLinearMap S hε
    let jR : PiLp p (fun _ : Fin n ↦ 𝕜) →L[𝕜] S :=
      j.toContinuousLinearMap.codRestrict S fun x ↦ LinearMap.mem_range_self _ x
    refine ⟨T₀.comp jR, fun x ↦ ?_⟩
    have hjx : ‖jR x‖ = ‖x‖ := j.norm_map x
    simpa [ContinuousLinearMap.comp_apply, hjx] using hT₀ (jR x)
  · intro hPi
    refine finitelyRepresentable_of_forall_lt_one fun S hS ε hε0 hε1 ↦ ?_
    have hδ0 : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := exists_lpTrunc_lower_bound S hδ0
    obtain ⟨U, hU⟩ := hPi N hδ0
    refine ⟨U.comp ((lpTrunc 𝕜 p N).comp S.subtypeL), fun x ↦ ?_⟩
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have h1 := (hU (lpTrunc 𝕜 p N x)).1; have h2 := (hU (lpTrunc 𝕜 p N x)).2
    have hlow := hN x; have hx := norm_nonneg x; have htr := norm_nonneg (lpTrunc 𝕜 p N x)
    have hup : ‖lpTrunc 𝕜 p N x‖ ≤ ‖x‖ :=
      (norm_lpTruncLM_le N (x : lp (fun _ : ℕ ↦ 𝕜) p)).trans_eq (Submodule.norm_coe x)
    constructor <;> nlinarith

end PiLpCharacterization

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section StandardAxiomsWitnesses

private lemma finitelyRepresentable_lp_congr {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : p = q) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) X ↔
      FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) X := by subst h; rfl

private lemma exists_submodule_finrank_eq_of_not_finiteDimensional {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hX : ¬FiniteDimensional 𝕜 X) (n : ℕ) :
    ∃ M : Submodule 𝕜 X, FiniteDimensional 𝕜 M ∧ Module.finrank 𝕜 M = n := by
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 X := by
    refine Cardinal.natCast_lt_aleph0.le.trans ?_
    by_contra! hlt
    exact hX (Module.rank_lt_aleph0_iff.mp hlt)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  refine ⟨Submodule.span 𝕜 (Set.range f),
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f), ?_⟩
  rw [finrank_span_eq_card hf, Fintype.card_fin]

section InnerProductBaseCases

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Base case (under standard Lean axioms) (inner product spaces).** Every infinite-dimensional
inner product space
`H` over `ℝ` or `ℂ` has `lp (fun _ : ℕ ↦ 𝕜) 2` finitely representable in it. -/
theorem finitelyRepresentable_lp_two_of_innerProductSpace (hH : ¬FiniteDimensional 𝕜 H) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H := by
  rw [finitelyRepresentable_lp_iff]
  intro n ε hε
  obtain ⟨M, hM_fin, hM_dim⟩ := exists_submodule_finrank_eq_of_not_finiteDimensional hH n
  let b : OrthonormalBasis (Fin n) 𝕜 M := (stdOrthonormalBasis 𝕜 M).reindex (finCongr hM_dim)
  refine ⟨M.subtypeL.comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap, fun x ↦ ?_⟩
  have hnorm : ‖(M.subtypeL.comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap) x‖ =
      ‖x‖ := by simp [Submodule.norm_coe]
  rw [hnorm]; constructor <;> nlinarith [norm_nonneg x]

/-- standard Lean axioms Maurey--Pisier type-index base case for infinite-dimensional inner
product spaces. -/
theorem finitelyRepresentable_lp_typeIndex_of_innerProductSpace (hH : ¬FiniteDimensional 𝕜 H) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (typeIndex H)) H :=
  (finitelyRepresentable_lp_congr (typeIndex_of_innerProductSpace 𝕜 H)).2
    (finitelyRepresentable_lp_two_of_innerProductSpace hH)

/-- standard Lean axioms Maurey--Pisier cotype-index base case for infinite-dimensional inner
product spaces. -/
theorem finitelyRepresentable_lp_cotypeIndex_of_innerProductSpace (hH : ¬FiniteDimensional 𝕜 H) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (cotypeIndex H)) H :=
  (finitelyRepresentable_lp_congr (cotypeIndex_of_innerProductSpace 𝕜 H)).2
    (finitelyRepresentable_lp_two_of_innerProductSpace hH)

end InnerProductBaseCases

/-- standard Lean axioms Maurey--Pisier type-index base case for `ℓ_r(ℕ, 𝕜)` (`1 ≤ r ≤ 2`). -/
theorem finitelyRepresentable_lp_typeIndex_lp {𝕜 : Type*} [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≤ 2) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (typeIndex (lp (fun _ : ℕ ↦ 𝕜) r)))
      (lp (fun _ : ℕ ↦ 𝕜) r) :=
  (finitelyRepresentable_lp_congr (typeIndex_lp 𝕜 hr)).2 (FinitelyRepresentable.refl 𝕜 _)

/-- standard Lean axioms Maurey--Pisier cotype-index base case for `ℓ_r(ℕ, 𝕜)` (`2 ≤ r ≤ ∞`).
-/
theorem finitelyRepresentable_lp_cotypeIndex_lp {𝕜 : Type*} [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr₂ : 2 ≤ r) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (cotypeIndex (lp (fun _ : ℕ ↦ 𝕜) r)))
      (lp (fun _ : ℕ ↦ 𝕜) r) := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact (finitelyRepresentable_lp_congr (cotypeIndex_lp_top 𝕜)).2 (FinitelyRepresentable.refl 𝕜 _)
  · exact (finitelyRepresentable_lp_congr (cotypeIndex_lp 𝕜 hr₂ hr_top)).2
      (FinitelyRepresentable.refl 𝕜 _)

/-- **Hypothesis-sharpness counterexample (infinite-dimensionality is essential).** No sequence
space `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) is finitely representable in a finite-dimensional
normed space `F` over `ℝ` or `ℂ`. -/
theorem not_finitelyRepresentable_lp_of_finiteDimensional {𝕜 F : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] :
    ¬FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) F := by
  intro hFR
  obtain ⟨T, hT⟩ := finitelyRepresentable_lp_iff.1 hFR (Module.finrank 𝕜 F + 1)
    (ε := 1 / 2) (by norm_num)
  have hinj : Function.Injective (T : PiLp p (fun _ : Fin (Module.finrank 𝕜 F + 1) ↦ 𝕜) →ₗ[𝕜] F) :=
    (injective_iff_map_eq_zero T).2 fun x hx ↦ norm_eq_zero.1 <| by
      have h1 := (hT x).1; rw [hx, norm_zero] at h1; nlinarith [norm_nonneg x]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hdom : Module.finrank 𝕜 (PiLp p (fun _ : Fin (Module.finrank 𝕜 F + 1) ↦ 𝕜)) =
      Module.finrank 𝕜 F + 1 := by
    rw [(WithLp.linearEquiv p 𝕜 (Fin (Module.finrank 𝕜 F + 1) → 𝕜)).finrank_eq]; simp
  omega

/-- Concrete `[Nontrivial]` counterexample: `EuclideanSpace ℝ (Fin 2)` fails Maurey--Pisier for
`typeIndex`. -/
theorem not_finitelyRepresentable_lp_typeIndex_euclideanSpace_two :
    ¬FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) (typeIndex (EuclideanSpace ℝ (Fin 2))))
      (EuclideanSpace ℝ (Fin 2)) := not_finitelyRepresentable_lp_of_finiteDimensional

/-- Concrete `[Nontrivial]` counterexample: `EuclideanSpace ℝ (Fin 2)` fails Maurey--Pisier for
`cotypeIndex`. -/
theorem not_finitelyRepresentable_lp_cotypeIndex_euclideanSpace_two :
    ¬FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) (cotypeIndex (EuclideanSpace ℝ (Fin 2))))
      (EuclideanSpace ℝ (Fin 2)) := not_finitelyRepresentable_lp_of_finiteDimensional

/-- **Hypothesis-sharpness counterexample (type exponent optimality).** No sequence space
`lp (fun _ : ℕ ↦ 𝕜) p` with `1 ≤ p < typeIndex X` is finitely representable in `X`. -/
theorem not_finitelyRepresentable_lp_of_lt_typeIndex {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < typeIndex X) :
    ¬FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) X := fun hFR ↦ by
  have hle := typeIndex_le_of_finitelyRepresentable hFR
  rw [typeIndex_lp 𝕜 (hp.le.trans (typeIndex_le_two X))] at hle
  exact not_lt_of_ge hle hp

/-- **Hypothesis-sharpness counterexample (cotype exponent optimality).** No sequence space
`lp (fun _ : ℕ ↦ 𝕜) q` with `cotypeIndex X < q` is finitely representable in `X`. -/
theorem not_finitelyRepresentable_lp_of_cotypeIndex_lt {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : cotypeIndex X < q) :
    ¬FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) X := fun hFR ↦ by
  have hle := cotypeIndex_le_of_finitelyRepresentable hFR
  have hq₂ : 2 ≤ q := (two_le_cotypeIndex X).trans hq.le
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [cotypeIndex_lp_top 𝕜] at hle; exact not_lt_of_ge hle hq
  · rw [cotypeIndex_lp 𝕜 hq₂ hq_top] at hle; exact not_lt_of_ge hle hq

/-- Concrete `[Nontrivial]` separation witness: `ℓ₁(ℕ, ℝ)` is not finitely representable in
`ℓ₂(ℕ, ℝ)`. -/
theorem not_finitelyRepresentable_lp_one_lp_two :
    ¬FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2) :=
  not_finitelyRepresentable_lp_of_lt_typeIndex (by rw [typeIndex_lp ℝ le_rfl]; norm_num)

/-- Concrete `[Nontrivial]` separation witness: `ℓ_∞(ℕ, ℝ)` is not finitely representable in
`ℓ₂(ℕ, ℝ)`. -/
theorem not_finitelyRepresentable_lp_top_lp_two :
    ¬FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) (lp (fun _ : ℕ ↦ ℝ) 2) :=
  not_finitelyRepresentable_lp_of_cotypeIndex_lt
    (by rw [cotypeIndex_lp ℝ le_rfl ENNReal.ofNat_ne_top]; exact ENNReal.ofNat_lt_top)

end StandardAxiomsWitnesses

/-! ### Section 2: Canonical Maurey--Pisier theorem and corollaries -/

section MaureyPisier

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Maurey--Pisier theorem (1976).** For every infinite-dimensional normed space `X` over `ℝ` or
`ℂ`, both `lp (fun _ : ℕ ↦ 𝕜) (typeIndex X)` and `lp (fun _ : ℕ ↦ 𝕜) (cotypeIndex X)` are finitely
representable in `X`. -/
theorem maurey_pisier_finitelyRepresentable (hX : ¬FiniteDimensional 𝕜 X) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (typeIndex X)) X ∧
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (cotypeIndex X)) X := by
  have : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hX inferInstance
  constructor
  · rcases eq_or_lt_of_le (one_le_typeIndex X) with hp1 | hp1
    · refine (finitelyRepresentable_lp_congr hp1.symm).2 (finitelyRepresentable_lp_iff.2 ?_)
      refine exists_piLp_one_embedding_of_no_nontrivial_type fun p hp_gt hp_le ⟨C, hC⟩ ↦ ?_
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp_gt.le
      have h2 : ENNReal.ofReal p ≤ 2 := by
        simpa using ENNReal.ofReal_le_ofReal hp_le
      have hle : ENNReal.ofReal p ≤ 1 := by
        simpa [hp1.symm] using hC.le_typeIndex h1 h2
      have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < p)).2 hp_gt
      exact not_lt_of_ge hle hlt
    · rcases eq_or_lt_of_le (typeIndex_le_two X) with hp2 | hp2
      · refine (finitelyRepresentable_lp_congr hp2).2 (finitelyRepresentable_lp_iff.2 ?_)
        intro n ε hε
        exact exists_almost_euclidean_embedding_rclike hX n hε
      · set p₀ : ℝ := (typeIndex X).toReal
        have hp₀_eq : ENNReal.ofReal p₀ = typeIndex X := ENNReal.ofReal_toReal (typeIndex_ne_top X)
        have hp₀_gt1 : 1 < p₀ := by
          have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (typeIndex_ne_top X)).2 hp1
          simpa [p₀] using this
        have hp₀_lt2 : p₀ < 2 := by
          have := (ENNReal.toReal_lt_toReal (typeIndex_ne_top X) ENNReal.ofNat_ne_top).2 hp2
          simpa [p₀] using this
        have : Fact (1 ≤ ENNReal.ofReal p₀) := ⟨ENNReal.one_le_ofReal.2 hp₀_gt1.le⟩
        refine (finitelyRepresentable_lp_congr hp₀_eq.symm).2 (finitelyRepresentable_lp_iff.2 ?_)
        refine exists_piLp_embedding_of_approx hp₀_gt1.le fun δ hδ ↦ ?_
        set r : ℝ := min (p₀ + δ / 2) ((p₀ + 2) / 2)
        have hr_gt : p₀ < r := lt_min (by linarith) (by linarith)
        have hr_lt2 : r < 2 := (min_le_right _ _).trans_lt (by linarith)
        have hr_gt1 : 1 < r := hp₀_gt1.trans hr_gt
        have hr_abs : |r - p₀| < δ := by
          rw [abs_of_pos (sub_pos.2 hr_gt)]
          have : r ≤ p₀ + δ / 2 := min_le_left _ _
          linarith
        refine ⟨r, hr_gt1.le, hr_abs, exists_piLp_embedding_of_not_hasType hr_gt1 hr_lt2 ?_⟩
        rintro ⟨C, hC⟩
        have hle := hC.le_typeIndex (ENNReal.one_le_ofReal.2 hr_gt1.le)
          (by simpa using ENNReal.ofReal_le_ofReal hr_lt2.le)
        rw [← hp₀_eq] at hle
        exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r)).2 hr_gt)
  · rcases eq_or_lt_of_le (two_le_cotypeIndex X) with hq2 | hq2
    · refine (finitelyRepresentable_lp_congr hq2.symm).2 (finitelyRepresentable_lp_iff.2 ?_)
      intro n ε hε
      exact exists_almost_euclidean_embedding_rclike hX n hε
    · rcases eq_or_ne (cotypeIndex X) ∞ with hqtop | hqtop
      · refine (finitelyRepresentable_lp_congr hqtop).2 (finitelyRepresentable_lp_iff.2 ?_)
        refine exists_piLp_top_embedding_of_no_finite_cotype fun q hq_ge ⟨C, hC⟩ ↦ ?_
        have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
          simpa using ENNReal.ofReal_le_ofReal hq_ge
        have hle := hC.cotypeIndex_le h2
        rw [hqtop] at hle
        exact ENNReal.ofReal_ne_top (top_unique hle)
      · set q₀ : ℝ := (cotypeIndex X).toReal
        have hq₀_eq : ENNReal.ofReal q₀ = cotypeIndex X := ENNReal.ofReal_toReal hqtop
        have hq₀_gt2 : 2 < q₀ := by
          have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).2 hq2
          simpa [q₀] using this
        have : Fact (1 ≤ ENNReal.ofReal q₀) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
        refine (finitelyRepresentable_lp_congr hq₀_eq.symm).2 (finitelyRepresentable_lp_iff.2 ?_)
        refine exists_piLp_embedding_of_interior_cotype hq₀_gt2 ?_ ?_
        · intro r hr2 hr_lt ⟨C, hC⟩
          have hle := hC.cotypeIndex_le (by simpa using ENNReal.ofReal_le_ofReal hr2)
          rw [← hq₀_eq] at hle
          exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < q₀)).2 hr_lt)
        · intro r hr_gt
          refine exists_hasCotype_of_cotypeIndex_lt ?_
          rw [← hq₀_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r)).2 hr_gt

/-- `ℓ_{typeIndex X}(ℕ, 𝕜)` is finitely representable in any infinite-dimensional normed space
`X`. -/
theorem finitelyRepresentable_lp_typeIndex (hX : ¬FiniteDimensional 𝕜 X) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (typeIndex X)) X :=
  (maurey_pisier_finitelyRepresentable hX).1

/-- `ℓ_{cotypeIndex X}(ℕ, 𝕜)` is finitely representable in any infinite-dimensional normed space
`X`. -/
theorem finitelyRepresentable_lp_cotypeIndex (hX : ¬FiniteDimensional 𝕜 X) :
    FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (cotypeIndex X)) X :=
  (maurey_pisier_finitelyRepresentable hX).2

/-- Every infinite-dimensional normed space `X` over `ℝ` or `ℂ` admits `(1 ± ε)`-embeddings of
`PiLp (typeIndex X) (fun _ : Fin n ↦ 𝕜)` for every `n : ℕ` and `ε > 0`. -/
theorem exists_piLp_typeIndex_embedding (hX : ¬FiniteDimensional 𝕜 X) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : PiLp (typeIndex X) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ :=
  finitelyRepresentable_lp_iff.1 (finitelyRepresentable_lp_typeIndex hX) n hε

/-- Every infinite-dimensional normed space `X` over `ℝ` or `ℂ` admits `(1 ± ε)`-embeddings of
`PiLp (cotypeIndex X) (fun _ : Fin n ↦ 𝕜)` for every `n : ℕ` and `ε > 0`. -/
theorem exists_piLp_cotypeIndex_embedding (hX : ¬FiniteDimensional 𝕜 X) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : PiLp (cotypeIndex X) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ :=
  finitelyRepresentable_lp_iff.1 (finitelyRepresentable_lp_cotypeIndex hX) n hε

private def finiteDimEquivEuclideanSpace [FiniteDimensional 𝕜 X] :
    X ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 X)) :=
  ((Module.finBasis 𝕜 X).equivFun.trans
    (WithLp.linearEquiv 2 𝕜 (Fin (Module.finrank 𝕜 X) → 𝕜)).symm).toContinuousLinearEquiv

/-- **Nontrivial-type dichotomy.** A normed space `X` over `ℝ` or `ℂ` has nontrivial Rademacher
type (`p > 1`) iff `ℓ₁(ℕ, 𝕜)` is not finitely representable in `X`. -/
theorem exists_nontrivial_type_iff_not_finitelyRepresentable_lp_one :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, HasType X p C) ↔
      ¬FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X := by
  constructor
  · exact fun h ↦ not_finitelyRepresentable_lp_of_lt_typeIndex (one_lt_typeIndex_iff.2 h)
  · intro hnot
    by_cases hfin : FiniteDimensional 𝕜 X
    · exact ⟨2, by norm_num, le_rfl, _,
        (hasType_two_of_innerProductSpace 𝕜 _).of_continuousLinearEquiv
          (finiteDimEquivEuclideanSpace (𝕜 := 𝕜) (X := X))⟩
    · refine one_lt_typeIndex_iff.1 ?_
      by_contra! hle
      have heq : typeIndex X = 1 := le_antisymm hle (one_le_typeIndex X)
      exact hnot ((finitelyRepresentable_lp_congr heq).1 (finitelyRepresentable_lp_typeIndex hfin))

/-- **Finite-cotype dichotomy.** A normed space `X` over `ℝ` or `ℂ` has finite Rademacher cotype
(`q < ∞`) iff `ℓ_∞(ℕ, 𝕜)` is not finitely representable in `X`. -/
theorem exists_finite_cotype_iff_not_finitelyRepresentable_lp_top :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q ≠ ∞ ∧ ∃ C : ℝ≥0, HasCotype X q C) ↔
      ¬FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) X := by
  constructor
  · exact fun h ↦ not_finitelyRepresentable_lp_of_cotypeIndex_lt (cotypeIndex_lt_top_iff.2 h)
  · intro hnot
    by_cases hfin : FiniteDimensional 𝕜 X
    · exact ⟨2, le_rfl, ENNReal.ofNat_ne_top, _,
        (hasCotype_two_of_innerProductSpace 𝕜 _).of_continuousLinearEquiv
          (finiteDimEquivEuclideanSpace (𝕜 := 𝕜) (X := X))⟩
    · refine cotypeIndex_lt_top_iff.1 ?_
      by_contra! hle
      have heq : cotypeIndex X = ∞ := eq_top_iff.2 hle
      exact hnot
        ((finitelyRepresentable_lp_congr heq).1 (finitelyRepresentable_lp_cotypeIndex hfin))

/-- **Extremal finite-representability formula for `typeIndex`.** For every infinite-dimensional
normed space `X` over `ℝ` or `ℂ`, `typeIndex X` is the infimum of all `p ∈ [1, 2]` such that
`ℓ_p(ℕ, 𝕜)` is finitely representable in `X`. -/
theorem typeIndex_eq_sInf_finitelyRepresentable (hX : ¬FiniteDimensional 𝕜 X) :
    typeIndex X =
      sInf {p : ℝ≥0∞ | ∃ (hp : 1 ≤ p), p ≤ 2 ∧
        have : Fact (1 ≤ p) := ⟨hp⟩
        FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) X} := by
  refine le_antisymm (le_sInf fun p ⟨hp₁, hp₂, hFR⟩ ↦ ?_)
    (sInf_le ⟨one_le_typeIndex X, typeIndex_le_two X, finitelyRepresentable_lp_typeIndex hX⟩)
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hle := typeIndex_le_of_finitelyRepresentable hFR
  rwa [typeIndex_lp 𝕜 hp₂] at hle

/-- **Extremal finite-representability formula for `cotypeIndex`.** For every infinite-dimensional
normed space `X` over `ℝ` or `ℂ`, `cotypeIndex X` is the supremum of all `q ∈ [2, ∞]` such that
`ℓ_q(ℕ, 𝕜)` is finitely representable in `X`. -/
theorem cotypeIndex_eq_sSup_finitelyRepresentable (hX : ¬FiniteDimensional 𝕜 X) :
    cotypeIndex X =
      sSup {q : ℝ≥0∞ | ∃ (hq : 2 ≤ q),
        have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
        FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) X} := by
  refine le_antisymm
    (le_sSup ⟨two_le_cotypeIndex X, finitelyRepresentable_lp_cotypeIndex hX⟩)
    (sSup_le fun q ⟨hq₂, hFR⟩ ↦ ?_)
  have : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
  have hle := cotypeIndex_le_of_finitelyRepresentable hFR
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rwa [cotypeIndex_lp_top 𝕜] at hle
  · rwa [cotypeIndex_lp 𝕜 hq₂ hq_top] at hle

/-- **Krivine's theorem (finite representability of some `ℓ_p`).** Every infinite-dimensional
normed space `X` over `ℝ` or `ℂ` has `lp (fun _ : ℕ ↦ 𝕜) p` finitely representable in it for some
`p ∈ [1, ∞]`. -/
theorem krivine_exists_finitelyRepresentable_lp (hX : ¬FiniteDimensional 𝕜 X) :
    ∃ p : ℝ≥0∞, ∃ hp : 1 ≤ p,
      have : Fact (1 ≤ p) := ⟨hp⟩
      FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) X :=
  ⟨typeIndex X, one_le_typeIndex X, finitelyRepresentable_lp_typeIndex hX⟩

end MaureyPisier

end TauCeti

end
