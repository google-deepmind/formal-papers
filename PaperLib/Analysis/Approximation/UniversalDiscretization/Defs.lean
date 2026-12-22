module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Universal Sampling Discretization of Sparse Function Systems

Foundational definitions, structural equivalences, measurable system transfer lemmas,
unconditional $1$-sparse exponential concentration bounds, and sample-complexity lower bounds for
universal $L_p$-sampling discretization of finite-dimensional sparse coordinate subspaces.

## Main declarations

* `PaperLib.MeasureTheory.subspaceOfSupport`, `PaperLib.MeasureTheory.sparseSubspacesEq`,
  `PaperLib.MeasureTheory.sparseSubspaces`, `PaperLib.MeasureTheory.sparseSet`: coordinate
  subspaces $V_J(\mathcal{D})$, $u$-term subspace collections, and $u$-sparse sets
  $\Sigma_u(\mathcal{D})$.
* `PaperLib.MeasureTheory.IsLpUniversalDiscretization`,
  `PaperLib.MeasureTheory.IsSparseLpUniversalDiscretization`,
  `PaperLib.MeasureTheory.IsSparseEpsLpUniversalDiscretization`: standard ($1/2$-precision) and
  $\varepsilon$-precision universal $L_p$-sampling discretization predicates, together with
  `PaperLib.MeasureTheory.IsSparseEpsLpUniversalDiscretization.exists_usd_of_five_mul_le`.
* `PaperLib.MeasureTheory.minDiscretizationSamples`,
  `PaperLib.MeasureTheory.sparseMinDiscretizationSamples`: minimal universal discretization sample
  complexity $m(\mathcal{X}, p)$ and $m(\mathcal{X}_u(\mathcal{D}), p)$.
* `PaperLib.MeasureTheory.IsUniformlyBoundedSystem`, `PaperLib.MeasureTheory.IsOrthonormalSystem`,
  `PaperLib.MeasureTheory.IsRieszSystem`, `PaperLib.MeasureTheory.IsBesselSystem`: function system
  conditions and orthonormal $\implies$ Riesz $\implies$ Bessel hierarchy.
* `PaperLib.MeasureTheory.IsBesselSystem.memLp_two`,
  `PaperLib.MeasureTheory.IsBesselSystem.aestronglyMeasurable`,
  `PaperLib.MeasureTheory.IsBesselSystem.aemeasurable`,
  `PaperLib.MeasureTheory.exists_measurable_null_modification`,
  `PaperLib.MeasureTheory.exists_measurable_subtype_transfer`: automatic $\mu$-a.e. measurability
  and random/deterministic measurable transfer lemmas.
* `PaperLib.MeasureTheory.random_one_sparse_eps_lp_discretization`,
  `PaperLib.MeasureTheory.random_one_sparse_lp_discretization`: unconditional standard Lean axioms
  $1$-sparse random discretization concentration bounds for uniformly bounded Bessel systems
  ($1 \le p \le 2$).
* `PaperLib.MeasureTheory.not_isSparseEpsLpUniversalDiscretization_of_lt_sparsity`,
  `PaperLib.MeasureTheory.not_isSparseLpUniversalDiscretization_of_lt_sparsity`,
  `PaperLib.MeasureTheory.IsBesselSystem.one_le_of_isUniformlyBoundedSystem`,
  `PaperLib.MeasureTheory.not_isBesselSystem_of_lt_one`: rank-nullity sample-complexity lower bound
  ($m < u$) and Bessel constant threshold sharpness ($K \ge 1$).
* `PaperLib.MeasureTheory.exists_of_ofReal_pos_le_measure_pi`,
  `PaperLib.MeasureTheory.besselL2SampleConst`,
  `PaperLib.MeasureTheory.besselL2SampleConst_thresholds`,
  `PaperLib.MeasureTheory.haviv_regev_log_cube_le`: probabilistic node extraction and logarithmic
  sample-threshold comparison helpers.
-/

public section

noncomputable section

open MeasureTheory

namespace PaperLib.MeasureTheory

open scoped ENNReal

universe w

/-! ### 1. Coordinate subspaces and $u$-term approximants -/

section SparseSubspaces

variable {I X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Finite-dimensional coordinate subspace $V_J(\mathcal{D})$ spanned by `D` on `J : Finset I`. -/
@[expose] def subspaceOfSupport (D : I → X) (J : Finset I) : Submodule ℂ X :=
  Submodule.span ℂ (D '' (J : Set I))

lemma subspaceOfSupport_def (D : I → X) (J : Finset I) :
    subspaceOfSupport D J = Submodule.span ℂ (D '' (J : Set I)) := rfl

lemma mem_subspaceOfSupport_of_mem {D : I → X} {J : Finset I} {j : I} (hj : j ∈ J) :
    D j ∈ subspaceOfSupport D J :=
  Submodule.subset_span ⟨j, hj, rfl⟩

lemma subspaceOfSupport_mono (D : I → X) {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂) :
    subspaceOfSupport D J₁ ≤ subspaceOfSupport D J₂ :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

@[simp, grind =]
lemma subspaceOfSupport_empty (D : I → X) : subspaceOfSupport D (∅ : Finset I) = ⊥ := by
  simp [subspaceOfSupport]

lemma sum_smul_mem_subspaceOfSupport (D : I → X) (J : Finset I) (c : I → ℂ) :
    (∑ j ∈ J, c j • D j) ∈ subspaceOfSupport D J :=
  Submodule.sum_mem _ fun _ hj ↦ Submodule.smul_mem _ _ (mem_subspaceOfSupport_of_mem hj)

lemma mem_subspaceOfSupport_iff_exists_sum {D : I → X} {J : Finset I} {x : X} :
    x ∈ subspaceOfSupport D J ↔ ∃ c : I → ℂ, ∑ j ∈ J, c j • D j = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ sum_smul_mem_subspaceOfSupport D J c⟩
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨j, hj, rfl⟩
    exact ⟨fun i ↦ if i = j then 1 else 0, by simp [Finset.sum_ite_eq', Finset.mem_coe.mp hj]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, rfl⟩; rcases ih₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ ih =>
    rcases ih with ⟨c, rfl⟩
    exact ⟨fun j ↦ a * c j, by simp [Finset.smul_sum, mul_smul]⟩

/-- Collection $\mathcal{X}_v^{=}(\mathcal{D})$ of coordinate subspaces with `|J| = v`. -/
@[expose] def sparseSubspacesEq (D : I → X) (v : ℕ) : Set (Submodule ℂ X) :=
  {V | ∃ J : Finset I, J.card = v ∧ V = subspaceOfSupport D J}

lemma sparseSubspacesEq_def (D : I → X) (v : ℕ) :
    sparseSubspacesEq D v = {V | ∃ J : Finset I, J.card = v ∧ V = subspaceOfSupport D J} := rfl

@[grind =]
lemma mem_sparseSubspacesEq_iff {D : I → X} {v : ℕ} {V : Submodule ℂ X} :
    V ∈ sparseSubspacesEq D v ↔ ∃ J : Finset I, J.card = v ∧ V = subspaceOfSupport D J := Iff.rfl

/-- Collection $\mathcal{X}_v(\mathcal{D})$ of coordinate subspaces with `|J| ≤ v`. -/
@[expose] def sparseSubspaces (D : I → X) (v : ℕ) : Set (Submodule ℂ X) :=
  {V | ∃ J : Finset I, J.card ≤ v ∧ V = subspaceOfSupport D J}

lemma sparseSubspaces_def (D : I → X) (v : ℕ) :
    sparseSubspaces D v = {V | ∃ J : Finset I, J.card ≤ v ∧ V = subspaceOfSupport D J} := rfl

@[grind =]
lemma mem_sparseSubspaces_iff {D : I → X} {v : ℕ} {V : Submodule ℂ X} :
    V ∈ sparseSubspaces D v ↔ ∃ J : Finset I, J.card ≤ v ∧ V = subspaceOfSupport D J := Iff.rfl

/-- Set $\Sigma_v(\mathcal{D}) := \bigcup_{|J| \le v} V_J(\mathcal{D})$ of $v$-term approximants. -/
@[expose] def sparseSet (D : I → X) (v : ℕ) : Set X :=
  ⋃ (J : Finset I) (_ : J.card ≤ v), (subspaceOfSupport D J : Set X)

lemma sparseSet_def (D : I → X) (v : ℕ) :
    sparseSet D v = ⋃ (J : Finset I) (_ : J.card ≤ v), (subspaceOfSupport D J : Set X) := rfl

@[grind =]
lemma mem_sparseSet_iff {D : I → X} {v : ℕ} {x : X} :
    x ∈ sparseSet D v ↔ ∃ J : Finset I, J.card ≤ v ∧ x ∈ subspaceOfSupport D J := by
  simp [sparseSet]

lemma mem_sparseSet_iff_exists_sum {D : I → X} {v : ℕ} {x : X} :
    x ∈ sparseSet D v ↔
      ∃ (J : Finset I) (c : I → ℂ), J.card ≤ v ∧ ∑ j ∈ J, c j • D j = x := by
  rw [mem_sparseSet_iff]
  refine ⟨fun ⟨J, hJ, hx⟩ ↦ ?_, fun ⟨J, c, hJ, hsum⟩ ↦ ⟨J, hJ, hsum ▸
    sum_smul_mem_subspaceOfSupport D J c⟩⟩
  rcases mem_subspaceOfSupport_iff_exists_sum.mp hx with ⟨c, rfl⟩
  exact ⟨J, c, hJ, rfl⟩

lemma sum_smul_mem_sparseSet {D : I → X} {J : Finset I} {v : ℕ}
    (hJ : J.card ≤ v) (c : I → ℂ) : (∑ j ∈ J, c j • D j) ∈ sparseSet D v :=
  mem_sparseSet_iff.mpr ⟨J, hJ, sum_smul_mem_subspaceOfSupport D J c⟩

lemma sparseSet_eq_biUnion_sparseSubspaces (D : I → X) (v : ℕ) :
    sparseSet D v = ⋃ V ∈ sparseSubspaces D v, (V : Set X) := by
  ext x; simp only [mem_sparseSet_iff, Set.mem_iUnion, SetLike.mem_coe, mem_sparseSubspaces_iff]
  exact ⟨fun ⟨J, hJ, hx⟩ ↦ ⟨_, ⟨J, hJ, rfl⟩, hx⟩, fun ⟨_, ⟨J, hJ, rfl⟩, hx⟩ ↦ ⟨J, hJ, hx⟩⟩

/-- When `I` has a subset of size `v`, $\Sigma_v(\mathcal{D})$ equals the exact-$v$ union. -/
lemma sparseSet_eq_biUnion_sparseSubspacesEq (D : I → X) {v : ℕ}
    (hv : ∃ S : Finset I, S.card = v) :
    sparseSet D v = ⋃ V ∈ sparseSubspacesEq D v, (V : Set X) := by
  classical
  rcases hv with ⟨S, hS⟩
  ext x; simp only [mem_sparseSet_iff, Set.mem_iUnion, SetLike.mem_coe, mem_sparseSubspacesEq_iff]
  refine ⟨fun ⟨J, hJ, hx⟩ ↦ ?_, fun ⟨_, ⟨J, hJ, rfl⟩, hx⟩ ↦ ⟨J, hJ.le, hx⟩⟩
  have hcard : v - J.card ≤ (S \ J).card := by
    have hsub : S ⊆ J ∪ (S \ J) := fun a ha ↦ Finset.mem_union.mpr
      (if h : a ∈ J then Or.inl h else Or.inr (Finset.mem_sdiff.mpr ⟨ha, h⟩))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le J (S \ J))
    omega
  rcases Finset.exists_subset_card_eq hcard with ⟨T, hT_sub, hT_card⟩
  have hdisj : Disjoint J T :=
    Finset.disjoint_left.mpr fun a haJ haT ↦ (Finset.mem_sdiff.mp (hT_sub haT)).2 haJ
  refine ⟨subspaceOfSupport D (J ∪ T), ⟨J ∪ T, ?_, rfl⟩,
    subspaceOfSupport_mono D Finset.subset_union_left hx⟩
  rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega

@[simp, grind =]
lemma sparseSet_zero (D : I → X) : sparseSet D 0 = {0} := by
  ext x; simp [mem_sparseSet_iff]

lemma zero_mem_sparseSet (D : I → X) (v : ℕ) : (0 : X) ∈ sparseSet D v :=
  mem_sparseSet_iff.mpr ⟨∅, by simp, Submodule.zero_mem _⟩

lemma mem_sparseSet_of_one_le {D : I → X} {v : ℕ} (hv : 1 ≤ v) (j : I) : D j ∈ sparseSet D v :=
  mem_sparseSet_iff.mpr ⟨{j}, by simpa using hv, mem_subspaceOfSupport_of_mem (by simp)⟩

lemma neg_mem_sparseSet {D : I → X} {v : ℕ} {g : X} (hg : g ∈ sparseSet D v) :
    -g ∈ sparseSet D v := by
  rcases mem_sparseSet_iff.mp hg with ⟨J, hJ, hgJ⟩
  exact mem_sparseSet_iff.mpr ⟨J, hJ, Submodule.neg_mem _ hgJ⟩

lemma smul_mem_sparseSet {D : I → X} {v : ℕ} (c : ℂ) {g : X} (hg : g ∈ sparseSet D v) :
    c • g ∈ sparseSet D v := by
  rcases mem_sparseSet_iff.mp hg with ⟨J, hJ, hgJ⟩
  exact mem_sparseSet_iff.mpr ⟨J, hJ, Submodule.smul_mem _ c hgJ⟩

lemma sparseSet_mono (D : I → X) {u v : ℕ} (h : u ≤ v) : sparseSet D u ⊆ sparseSet D v :=
  fun _ hx ↦ let ⟨J, hJ, hxJ⟩ := mem_sparseSet_iff.mp hx; mem_sparseSet_iff.mpr ⟨J, hJ.trans h, hxJ⟩

lemma add_mem_sparseSet {D : I → X} {u v : ℕ} {g h : X}
    (hg : g ∈ sparseSet D u) (hh : h ∈ sparseSet D v) : g + h ∈ sparseSet D (u + v) := by
  classical
  rcases mem_sparseSet_iff.mp hg with ⟨J₁, hJ₁, hgJ₁⟩
  rcases mem_sparseSet_iff.mp hh with ⟨J₂, hJ₂, hhJ₂⟩
  exact mem_sparseSet_iff.mpr ⟨J₁ ∪ J₂, (Finset.card_union_le J₁ J₂).trans (Nat.add_le_add hJ₁ hJ₂),
    Submodule.add_mem _ (subspaceOfSupport_mono D Finset.subset_union_left hgJ₁)
      (subspaceOfSupport_mono D Finset.subset_union_right hhJ₂)⟩

lemma sub_mem_sparseSet {D : I → X} {u v : ℕ} {g h : X}
    (hg : g ∈ sparseSet D u) (hh : h ∈ sparseSet D v) : g - h ∈ sparseSet D (u + v) :=
  sub_eq_add_neg g h ▸ add_mem_sparseSet hg (neg_mem_sparseSet hh)

@[simp, grind =]
lemma sparseSubspaces_min_card [Fintype I] (D : I → X) (u : ℕ) :
    sparseSubspaces D (min u (Fintype.card I)) = sparseSubspaces D u := by
  ext V; simp only [mem_sparseSubspaces_iff]
  exact exists_congr fun J ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ h.trans (Nat.min_le_left u _), fun h ↦ Nat.le_min.mpr ⟨h, J.card_le_univ⟩⟩

@[simp, grind =]
lemma sparseSet_min_card [Fintype I] (D : I → X) (u : ℕ) :
    sparseSet D (min u (Fintype.card I)) = sparseSet D u := by
  ext x; simp only [mem_sparseSet_iff]
  exact exists_congr fun J ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ h.trans (Nat.min_le_left u _), fun h ↦ Nat.le_min.mpr ⟨h, J.card_le_univ⟩⟩

end SparseSubspaces

/-! ### 2. Universal $L_p$-sampling discretization, saturation, and cyclic repetition -/

section UniversalDiscretization

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- Universal $L_p$-sampling discretization ($L_p$-usd) for a subspace collection `X`. -/
@[expose] def IsLpUniversalDiscretization {m : ℕ} (μ : Measure Ω) (p : ℝ)
    (X : Set (Submodule ℂ (Ω → ℂ))) (ξ : Fin m → Ω) : Prop :=
  m ≠ 0 ∧ ∀ V ∈ X, ∀ f ∈ V,
    (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
      (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
    (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
      (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p

lemma isLpUniversalDiscretization_def {m : ℕ} (μ : Measure Ω) (p : ℝ)
    (X : Set (Submodule ℂ (Ω → ℂ))) (ξ : Fin m → Ω) :
    IsLpUniversalDiscretization μ p X ξ =
      (m ≠ 0 ∧ ∀ V ∈ X, ∀ f ∈ V,
        (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
          (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p) := rfl

@[grind =]
lemma isLpUniversalDiscretization_iff {m : ℕ} {μ : Measure Ω} {p : ℝ}
    {X : Set (Submodule ℂ (Ω → ℂ))} {ξ : Fin m → Ω} :
    IsLpUniversalDiscretization μ p X ξ ↔
      m ≠ 0 ∧ ∀ V ∈ X, ∀ f ∈ V,
        (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
          (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p := Iff.rfl

/-- Sparse universal $L_p$-sampling discretization ($L_p$-usd) for `sparseSet D u`. -/
@[expose] def IsSparseLpUniversalDiscretization {m : ℕ} (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) : Prop :=
  m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
    (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
      (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
    (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
      (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p

lemma isSparseLpUniversalDiscretization_def {m : ℕ} (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) :
    IsSparseLpUniversalDiscretization μ p D u ξ =
      (m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
        (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
          (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p) := rfl

@[grind =]
lemma isSparseLpUniversalDiscretization_iff {m : ℕ} {μ : Measure Ω} {p : ℝ}
    {D : I → (Ω → ℂ)} {u : ℕ} {ξ : Fin m → Ω} :
    IsSparseLpUniversalDiscretization μ p D u ξ ↔
      m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
        (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
          (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p := Iff.rfl

lemma isLpUniversalDiscretization_sparseSubspaces_iff {m : ℕ} (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) :
    IsLpUniversalDiscretization μ p (sparseSubspaces D u) ξ ↔
      IsSparseLpUniversalDiscretization μ p D u ξ := by
  simp only [isLpUniversalDiscretization_iff, isSparseLpUniversalDiscretization_iff,
    sparseSet_eq_biUnion_sparseSubspaces, Set.mem_iUnion, SetLike.mem_coe, forall_exists_index]
  exact and_congr_right' ⟨fun h f V hV hf ↦ h V hV f hf, fun h V hV f hf ↦ h f V hV hf⟩

lemma isSparseLpUniversalDiscretization_min_card_iff [Fintype I] {m : ℕ}
    (μ : Measure Ω) (p : ℝ) (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) :
    IsSparseLpUniversalDiscretization μ p D (min u (Fintype.card I)) ξ ↔
      IsSparseLpUniversalDiscretization μ p D u ξ := by
  simp only [isSparseLpUniversalDiscretization_iff, sparseSet_min_card]

lemma IsSparseLpUniversalDiscretization.anti_sparsity {m u₁ u₂ : ℕ}
    {μ : Measure Ω} {p : ℝ} {D : I → (Ω → ℂ)} {ξ : Fin m → Ω}
    (hu : u₁ ≤ u₂) (h : IsSparseLpUniversalDiscretization μ p D u₂ ξ) :
    IsSparseLpUniversalDiscretization μ p D u₁ ξ :=
  ⟨h.1, fun f hf ↦ h.2 f (sparseSet_mono D hu hf)⟩

/-- $\varepsilon$-precision sparse universal $L_p$-sampling discretization for `sparseSet D u`. -/
@[expose] def IsSparseEpsLpUniversalDiscretization {m : ℕ} (μ : Measure Ω) (p ε : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) : Prop :=
  m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
    (1 - ε) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
      (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
    (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
      (1 + ε) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p

lemma isSparseEpsLpUniversalDiscretization_def {m : ℕ} (μ : Measure Ω) (p ε : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) :
    IsSparseEpsLpUniversalDiscretization μ p ε D u ξ =
      (m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
        (1 - ε) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
          (1 + ε) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p) := rfl

@[grind =]
lemma isSparseEpsLpUniversalDiscretization_iff {m : ℕ} {μ : Measure Ω} {p ε : ℝ}
    {D : I → (Ω → ℂ)} {u : ℕ} {ξ : Fin m → Ω} :
    IsSparseEpsLpUniversalDiscretization μ p ε D u ξ ↔
      m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
        (1 - ε) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
          (1 + ε) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p := Iff.rfl

lemma isSparseEpsLpUniversalDiscretization_half_iff {m : ℕ} (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) :
    IsSparseEpsLpUniversalDiscretization μ p (1 / 2) D u ξ ↔
      IsSparseLpUniversalDiscretization μ p D u ξ := by
  simp only [isSparseEpsLpUniversalDiscretization_iff, isSparseLpUniversalDiscretization_iff]
  norm_num

lemma isSparseEpsLpUniversalDiscretization_min_card_iff [Fintype I] {m : ℕ}
    (μ : Measure Ω) (p ε : ℝ) (D : I → (Ω → ℂ)) (u : ℕ) (ξ : Fin m → Ω) :
    IsSparseEpsLpUniversalDiscretization μ p ε D (min u (Fintype.card I)) ξ ↔
      IsSparseEpsLpUniversalDiscretization μ p ε D u ξ := by
  simp only [isSparseEpsLpUniversalDiscretization_iff, sparseSet_min_card]

lemma IsSparseEpsLpUniversalDiscretization.mono_eps {m : ℕ} {μ : Measure Ω} {p ε₁ ε₂ : ℝ}
    {D : I → (Ω → ℂ)} {u : ℕ} {ξ : Fin m → Ω}
    (hε : ε₁ ≤ ε₂) (h : IsSparseEpsLpUniversalDiscretization μ p ε₁ D u ξ) :
    IsSparseEpsLpUniversalDiscretization μ p ε₂ D u ξ := by
  refine ⟨h.1, fun f hf ↦ ?_⟩
  have hL : 0 ≤ MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p :=
    Real.rpow_nonneg lpNorm_nonneg p
  rcases h.2 f hf with ⟨hlo, hhi⟩
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hL).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hL)⟩

lemma IsSparseEpsLpUniversalDiscretization.anti_sparsity {m u₁ u₂ : ℕ}
    {μ : Measure Ω} {p ε : ℝ} {D : I → (Ω → ℂ)} {ξ : Fin m → Ω}
    (hu : u₁ ≤ u₂) (h : IsSparseEpsLpUniversalDiscretization μ p ε D u₂ ξ) :
    IsSparseEpsLpUniversalDiscretization μ p ε D u₁ ξ :=
  ⟨h.1, fun f hf ↦ h.2 f (sparseSet_mono D hu hf)⟩

private lemma sum_comp_mod_bounds {m₀ m : ℕ} (hm₀ : 0 < m₀) (g : Fin m₀ → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    ((m / m₀ : ℕ) : ℝ) * (∑ i : Fin m₀, g i) ≤
      ∑ j : Fin m, g ⟨j.val % m₀, Nat.mod_lt j.val hm₀⟩ ∧
    ∑ j : Fin m, g ⟨j.val % m₀, Nat.mod_lt j.val hm₀⟩ ≤
      ((m / m₀ + 1 : ℕ) : ℝ) * (∑ i : Fin m₀, g i) := by
  let φ : Fin m → Fin m₀ := fun j ↦ ⟨j.val % m₀, Nat.mod_lt j.val hm₀⟩
  have hfib : ∑ j : Fin m, g (φ j) =
      ∑ i : Fin m₀, ((Finset.univ.filter fun j : Fin m ↦ φ j = i).card : ℝ) * g i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ congrArg g (Finset.mem_filter.mp hj).2,
      Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ i : Fin m₀,
      m / m₀ ≤ (Finset.univ.filter fun j : Fin m ↦ φ j = i).card ∧
      (Finset.univ.filter fun j : Fin m ↦ φ j = i).card ≤ m / m₀ + 1 := fun i ↦ by
    constructor
    · let f₁ : Fin (m / m₀) → Fin m := fun k ↦
        ⟨k.val * m₀ + i.val, by nlinarith [Nat.mul_le_mul_right m₀ k.isLt, Nat.div_mul_le_self m m₀,
          i.isLt]⟩
      have hinj₁ : Function.Injective f₁ := fun _ _ h ↦
        Fin.ext (Nat.eq_of_mul_eq_mul_right hm₀ (Nat.add_right_cancel (congrArg Fin.val h)))
      have hsub : Finset.univ.map ⟨f₁, hinj₁⟩ ⊆ Finset.univ.filter (fun j : Fin m ↦ φ j = i) := by
        intro j hj; rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (Nat.mul_add_mod_of_lt i.isLt)⟩
      simpa [Finset.card_map] using Finset.card_le_card hsub
    · let s := Finset.univ.filter (fun j : Fin m ↦ φ j = i)
      let f₂ : s → Fin (m / m₀ + 1) := fun j ↦
        ⟨j.val.val / m₀, (Nat.div_lt_iff_lt_mul hm₀).mpr
          (lt_of_lt_of_le j.val.isLt (by rw [mul_comm]; exact (Nat.lt_mul_div_succ m hm₀).le))⟩
      have hinj₂ : Function.Injective f₂ := fun j₁ j₂ h ↦ Subtype.ext (Fin.ext (by
        have hq : j₁.val.val / m₀ = j₂.val.val / m₀ := congrArg Fin.val h
        have hr : j₁.val.val % m₀ = j₂.val.val % m₀ :=
          (congrArg Fin.val (Finset.mem_filter.mp j₁.property).2).trans
            (congrArg Fin.val (Finset.mem_filter.mp j₂.property).2).symm
        rw [← Nat.div_add_mod j₁.val.val m₀, hq, hr, Nat.div_add_mod]))
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f₂ hinj₂
  rw [hfib, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard i).1) (hg i),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard i).2) (hg i)⟩

/-- Cyclic block repetition upgrades $(1/4)$-precision $L_p$-usd of size `m₀` to standard
$(1/2)$-precision $L_p$-usd of any size `m ≥ 5 * m₀`. -/
lemma IsSparseEpsLpUniversalDiscretization.exists_usd_of_five_mul_le {m₀ m u : ℕ}
    {μ : Measure Ω} {p : ℝ} {D : I → (Ω → ℂ)} {ξ₀ : Fin m₀ → Ω}
    (hξ₀ : IsSparseEpsLpUniversalDiscretization μ p (1 / 4) D u ξ₀) (hm : 5 * m₀ ≤ m) :
    ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ := by
  have hm₀ : 0 < m₀ := Nat.pos_of_ne_zero hξ₀.1
  have hm_pos : 0 < m := by omega
  let ξ : Fin m → Ω := fun j ↦ ξ₀ ⟨j.val % m₀, Nat.mod_lt j.val hm₀⟩
  refine ⟨ξ, hm_pos.ne', fun f hf ↦ ?_⟩
  have hq5 : (5 : ℝ) ≤ ((m / m₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.le_div_iff_mul_le hm₀).mpr hm
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hqm₀_le : ((m / m₀ : ℕ) : ℝ) * m₀ ≤ m := by exact_mod_cast Nat.div_mul_le_self m m₀
  have hm_le_qm₀ : (m : ℝ) ≤ (((m / m₀ : ℕ) : ℝ) + 1) * m₀ := by
    exact_mod_cast (by rw [mul_comm]; exact (Nat.lt_mul_div_succ m hm₀).le : m ≤ (m / m₀ + 1) * m₀)
  have hsum_b := sum_comp_mod_bounds (m := m) hm₀ (fun i ↦ ‖f (ξ₀ i)‖ ^ p)
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  set S : ℝ := ∑ i : Fin m₀, ‖f (ξ₀ i)‖ ^ p
  set L : ℝ := MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p
  have hL0 : 0 ≤ L := Real.rpow_nonneg lpNorm_nonneg p
  rcases hξ₀.2 f hf with ⟨hlow₀, hhigh₀⟩
  have hS_low : (3 / 4 : ℝ) * m₀ * L ≤ S := by
    have h1 := mul_le_mul_of_nonneg_left (show (3 / 4 : ℝ) * L ≤ (1 / (m₀ : ℝ)) * S by linarith)
      hm₀_pos.le
    rw [one_div, mul_inv_cancel_left₀ hm₀_pos.ne'] at h1; linarith
  have hS_high : S ≤ (5 / 4 : ℝ) * m₀ * L := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 / (m₀ : ℝ)) * S ≤ (5 / 4 : ℝ) * L by linarith)
      hm₀_pos.le
    rw [one_div, mul_inv_cancel_left₀ hm₀_pos.ne'] at h1; linarith
  have hsum_low : (1 / 2 : ℝ) * m * L ≤ ∑ j : Fin m, ‖f (ξ j)‖ ^ p := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_le_qm₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)) hL0
    have h2 : (1 / 2 : ℝ) * ((((m / m₀ : ℕ) : ℝ) + 1) * m₀) * L ≤
        ((m / m₀ : ℕ) : ℝ) * ((3 / 4 : ℝ) * m₀ * L) := by nlinarith
    exact (h1.trans (h2.trans (mul_le_mul_of_nonneg_left hS_low (Nat.cast_nonneg _)))).trans
      hsum_b.1
  have hsum_high : ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤ (3 / 2 : ℝ) * m * L := by
    have hsum_b2 : ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤ (((m / m₀ : ℕ) : ℝ) + 1) * S := by
      simpa [Nat.cast_add, Nat.cast_one] using hsum_b.2
    have h1 : (((m / m₀ : ℕ) : ℝ) + 1) * S ≤ (((m / m₀ : ℕ) : ℝ) + 1) * ((5 / 4 : ℝ) * m₀ * L) :=
      mul_le_mul_of_nonneg_left hS_high (by positivity)
    have h2 : (((m / m₀ : ℕ) : ℝ) + 1) * ((5 / 4 : ℝ) * m₀ * L) ≤
        (3 / 2 : ℝ) * (((m / m₀ : ℕ) : ℝ) * m₀) * L := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqm₀_le (by norm_num : (0 : ℝ) ≤ 3 / 2)) hL0
    exact hsum_b2.trans (h1.trans (h2.trans h3))
  refine ⟨?_, ?_⟩
  · rw [one_div (m : ℝ), le_inv_mul_iff₀ hm_rpos]; linarith
  · rw [one_div (m : ℝ), inv_mul_le_iff₀ hm_rpos]; linarith

/-- Minimal universal discretization sample complexity $m(\mathcal{X}, p)$. -/
@[expose] def minDiscretizationSamples (μ : Measure Ω) (p : ℝ)
    (X : Set (Submodule ℂ (Ω → ℂ))) : ℕ :=
  sInf {m : ℕ | ∃ ξ : Fin m → Ω, IsLpUniversalDiscretization μ p X ξ}

lemma minDiscretizationSamples_def (μ : Measure Ω) (p : ℝ) (X : Set (Submodule ℂ (Ω → ℂ))) :
    minDiscretizationSamples μ p X =
      sInf {m : ℕ | ∃ ξ : Fin m → Ω, IsLpUniversalDiscretization μ p X ξ} := rfl

lemma minDiscretizationSamples_le {m : ℕ} {μ : Measure Ω} {p : ℝ}
    {X : Set (Submodule ℂ (Ω → ℂ))} {ξ : Fin m → Ω}
    (h : IsLpUniversalDiscretization μ p X ξ) : minDiscretizationSamples μ p X ≤ m :=
  Nat.sInf_le ⟨ξ, h⟩

/-- Minimal $u$-sparse universal discretization sample complexity. -/
@[expose] def sparseMinDiscretizationSamples (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ}

lemma sparseMinDiscretizationSamples_def (μ : Measure Ω) (p : ℝ) (D : I → (Ω → ℂ)) (u : ℕ) :
    sparseMinDiscretizationSamples μ p D u =
      sInf {m : ℕ | ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ} := rfl

lemma minDiscretizationSamples_sparseSubspaces (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) :
    minDiscretizationSamples μ p (sparseSubspaces D u) =
      sparseMinDiscretizationSamples μ p D u := by
  simp only [minDiscretizationSamples_def, sparseMinDiscretizationSamples_def,
    isLpUniversalDiscretization_sparseSubspaces_iff]

lemma sparseMinDiscretizationSamples_le {m : ℕ} {μ : Measure Ω} {p : ℝ}
    {D : I → (Ω → ℂ)} {u : ℕ} {ξ : Fin m → Ω}
    (h : IsSparseLpUniversalDiscretization μ p D u ξ) :
    sparseMinDiscretizationSamples μ p D u ≤ m :=
  Nat.sInf_le ⟨ξ, h⟩

@[simp, grind =]
lemma sparseMinDiscretizationSamples_min_card [Fintype I]
    (μ : Measure Ω) (p : ℝ) (D : I → (Ω → ℂ)) (u : ℕ) :
    sparseMinDiscretizationSamples μ p D (min u (Fintype.card I)) =
      sparseMinDiscretizationSamples μ p D u := by
  simp only [sparseMinDiscretizationSamples_def, isSparseLpUniversalDiscretization_min_card_iff]

lemma sparseMinDiscretizationSamples_pos_iff (μ : Measure Ω) (p : ℝ)
    (D : I → (Ω → ℂ)) (u : ℕ) :
    0 < sparseMinDiscretizationSamples μ p D u ↔
      ∃ m : ℕ, ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ := by
  let S : Set ℕ := {m : ℕ | ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ}
  change 0 < sInf S ↔ S.Nonempty
  refine ⟨fun hpos ↦ ?_, fun hne ↦ let ⟨_, hξ⟩ := Nat.sInf_mem hne; Nat.pos_of_ne_zero hξ.1⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at hpos
  exact lt_irrefl 0 hpos

lemma exists_usd_sparseMinDiscretizationSamples {μ : Measure Ω} {p : ℝ}
    {D : I → (Ω → ℂ)} {u : ℕ}
    (h : ∃ m : ℕ, ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ) :
    ∃ ξ : Fin (sparseMinDiscretizationSamples μ p D u) → Ω,
      IsSparseLpUniversalDiscretization μ p D u ξ :=
  Nat.sInf_mem (s := {m : ℕ | ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ}) h

lemma exists_usd_of_sparseMinDiscretizationSamples_le {μ : Measure Ω} {p : ℝ}
    {D : I → (Ω → ℂ)} {u m : ℕ}
    (hpos : 0 < sparseMinDiscretizationSamples μ p D u)
    (hle : sparseMinDiscretizationSamples μ p D u ≤ m) :
    ∃ m₀ : ℕ, m₀ ≤ m ∧ ∃ ξ : Fin m₀ → Ω, IsSparseLpUniversalDiscretization μ p D u ξ :=
  ⟨sparseMinDiscretizationSamples μ p D u, hle,
    exists_usd_sparseMinDiscretizationSamples
      ((sparseMinDiscretizationSamples_pos_iff μ p D u).mp hpos)⟩

end UniversalDiscretization

/-! ### 3. Function system conditions and the orthonormal–Riesz–Bessel hierarchy -/

section SystemConditions

variable {Ω I : Type*}

/-- Uniformly bounded system (`‖Ψ i x‖ ≤ 1` everywhere on `I × Ω`). -/
@[expose] def IsUniformlyBoundedSystem (Ψ : I → (Ω → ℂ)) : Prop := ∀ i x, ‖Ψ i x‖ ≤ 1

lemma isUniformlyBoundedSystem_def (Ψ : I → (Ω → ℂ)) :
    IsUniformlyBoundedSystem Ψ = ∀ i x, ‖Ψ i x‖ ≤ 1 := rfl

@[grind =]
lemma isUniformlyBoundedSystem_iff {Ψ : I → (Ω → ℂ)} :
    IsUniformlyBoundedSystem Ψ ↔ ∀ i x, ‖Ψ i x‖ ≤ 1 := Iff.rfl

variable [MeasurableSpace Ω]

lemma IsUniformlyBoundedSystem.lpNorm_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ : I → (Ω → ℂ)} (hΨ : IsUniformlyBoundedSystem Ψ) (i : I) (p : ℝ≥0∞) :
    MeasureTheory.lpNorm (Ψ i) p μ ≤ 1 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · refine (lpNorm_mono_real (memLp_const (1 : ℝ)) (hΨ i)).trans ?_
    rw [lpNorm_const hp0 (IsProbabilityMeasure.ne_zero μ)]; simp [Measure.real]

/-- Orthonormal system in $L_2(\Omega, \mu)$ satisfying finite Parseval identities. -/
@[expose] def IsOrthonormalSystem (μ : Measure Ω) (Ψ : I → (Ω → ℂ)) : Prop :=
  ∀ (J : Finset I) (a : I → ℂ),
    MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 = ∑ j ∈ J, ‖a j‖ ^ 2

lemma isOrthonormalSystem_def (μ : Measure Ω) (Ψ : I → (Ω → ℂ)) :
    IsOrthonormalSystem μ Ψ = ∀ (J : Finset I) (a : I → ℂ),
      MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 = ∑ j ∈ J, ‖a j‖ ^ 2 := rfl

@[grind =]
lemma isOrthonormalSystem_iff {μ : Measure Ω} {Ψ : I → (Ω → ℂ)} :
    IsOrthonormalSystem μ Ψ ↔ ∀ (J : Finset I) (a : I → ℂ),
      MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 = ∑ j ∈ J, ‖a j‖ ^ 2 := Iff.rfl

lemma IsOrthonormalSystem.lpNorm_sum_eq {μ : Measure Ω} {Ψ : I → (Ω → ℂ)}
    (h : IsOrthonormalSystem μ Ψ) (J : Finset I) (a : I → ℂ) :
    MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ = Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2) := by
  rw [← Real.sqrt_sq lpNorm_nonneg, h J a]

/-- Riesz system in $L_2(\Omega, \mu)$ with constants `0 < R₁ ≤ R₂`. -/
@[expose] def IsRieszSystem (μ : Measure Ω) (Ψ : I → (Ω → ℂ)) (R₁ R₂ : ℝ) : Prop :=
  0 < R₁ ∧ R₁ ≤ R₂ ∧ ∀ (J : Finset I) (a : I → ℂ),
    R₁ * Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2) ≤ MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ∧
    MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ≤ R₂ * Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2)

lemma isRieszSystem_def (μ : Measure Ω) (Ψ : I → (Ω → ℂ)) (R₁ R₂ : ℝ) :
    IsRieszSystem μ Ψ R₁ R₂ = (0 < R₁ ∧ R₁ ≤ R₂ ∧ ∀ (J : Finset I) (a : I → ℂ),
      R₁ * Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2) ≤ MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ∧
      MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ≤ R₂ * Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2)) := rfl

@[grind =]
lemma isRieszSystem_iff {μ : Measure Ω} {Ψ : I → (Ω → ℂ)} {R₁ R₂ : ℝ} :
    IsRieszSystem μ Ψ R₁ R₂ ↔ 0 < R₁ ∧ R₁ ≤ R₂ ∧ ∀ (J : Finset I) (a : I → ℂ),
      R₁ * Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2) ≤ MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ∧
      MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ≤ R₂ * Real.sqrt (∑ j ∈ J, ‖a j‖ ^ 2) :=
  Iff.rfl

lemma IsRieszSystem.sq_lower_bound {μ : Measure Ω} {Ψ : I → (Ω → ℂ)} {R₁ R₂ : ℝ}
    (h : IsRieszSystem μ Ψ R₁ R₂) (J : Finset I) (a : I → ℂ) :
    R₁ ^ 2 * ∑ j ∈ J, ‖a j‖ ^ 2 ≤ MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 := by
  rcases h with ⟨hR₁, _, hR⟩
  have hsq := pow_le_pow_left₀ (by positivity) (hR J a).1 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

lemma IsRieszSystem.sq_upper_bound {μ : Measure Ω} {Ψ : I → (Ω → ℂ)} {R₁ R₂ : ℝ}
    (h : IsRieszSystem μ Ψ R₁ R₂) (J : Finset I) (a : I → ℂ) :
    MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 ≤ R₂ ^ 2 * ∑ j ∈ J, ‖a j‖ ^ 2 := by
  rcases h with ⟨_, _, hR⟩
  have hsq := pow_le_pow_left₀ lpNorm_nonneg (hR J a).2 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

/-- Synthesis Bessel system in $L_2(\Omega, \mu)$ with constant `K > 0`. -/
@[expose] def IsBesselSystem (μ : Measure Ω) (Ψ : I → (Ω → ℂ)) (K : ℝ) : Prop :=
  0 < K ∧ ∀ (J : Finset I) (a : I → ℂ),
    ∑ j ∈ J, ‖a j‖ ^ 2 ≤ K * MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2

lemma isBesselSystem_def (μ : Measure Ω) (Ψ : I → (Ω → ℂ)) (K : ℝ) :
    IsBesselSystem μ Ψ K = (0 < K ∧ ∀ (J : Finset I) (a : I → ℂ),
      ∑ j ∈ J, ‖a j‖ ^ 2 ≤ K * MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2) := rfl

@[grind =]
lemma isBesselSystem_iff {μ : Measure Ω} {Ψ : I → (Ω → ℂ)} {K : ℝ} :
    IsBesselSystem μ Ψ K ↔ 0 < K ∧ ∀ (J : Finset I) (a : I → ℂ),
      ∑ j ∈ J, ‖a j‖ ^ 2 ≤ K * MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 := Iff.rfl

lemma IsOrthonormalSystem.isRieszSystem {μ : Measure Ω} {Ψ : I → (Ω → ℂ)}
    (h : IsOrthonormalSystem μ Ψ) : IsRieszSystem μ Ψ 1 1 :=
  ⟨zero_lt_one, le_rfl, fun J a ↦ by rw [one_mul, h.lpNorm_sum_eq J a]; exact ⟨le_rfl, le_rfl⟩⟩

lemma IsRieszSystem.isBesselSystem {μ : Measure Ω} {Ψ : I → (Ω → ℂ)} {R₁ R₂ : ℝ}
    (h : IsRieszSystem μ Ψ R₁ R₂) : IsBesselSystem μ Ψ (R₁⁻¹ ^ 2) := by
  have hR₁ : 0 < R₁ := h.1
  refine ⟨by positivity, fun J a ↦ ?_⟩
  calc
    ∑ j ∈ J, ‖a j‖ ^ 2 = R₁⁻¹ ^ 2 * (R₁ ^ 2 * ∑ j ∈ J, ‖a j‖ ^ 2) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR₁.ne', one_pow, one_mul]
    _ ≤ R₁⁻¹ ^ 2 * MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 :=
      mul_le_mul_of_nonneg_left (h.sq_lower_bound J a) (by positivity)

lemma IsOrthonormalSystem.isBesselSystem {μ : Measure Ω} {Ψ : I → (Ω → ℂ)}
    (h : IsOrthonormalSystem μ Ψ) : IsBesselSystem μ Ψ 1 := by
  simpa using h.isRieszSystem.isBesselSystem

end SystemConditions

/-! ### 4. Automatic $\mu$-a.e. measurability and measurable system transfer -/

section MeasurableTransfer

/-- Every atom of a Bessel system automatically belongs to $\mathcal{L}_2(\Omega, \mu)$. -/
lemma IsBesselSystem.memLp_two {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : I → Ω → ℂ} {K : ℝ} (hB : IsBesselSystem μ D K) (i : I) : MemLp (D i) 2 μ := by
  by_contra hnot
  have h1 := hB.2 {i} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, norm_one, one_pow, one_smul, lpNorm_of_not_memLp hnot,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
  linarith

lemma IsBesselSystem.aestronglyMeasurable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : I → Ω → ℂ} {K : ℝ} (hB : IsBesselSystem μ D K) (i : I) :
    AEStronglyMeasurable (D i) μ :=
  (hB.memLp_two i).aestronglyMeasurable

lemma IsBesselSystem.aemeasurable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : I → Ω → ℂ} {K : ℝ} (hB : IsBesselSystem μ D K) (i : I) : AEMeasurable (D i) μ :=
  (hB.memLp_two i).aemeasurable

lemma IsBesselSystem.memLp_of_isUniformlyBoundedSystem {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {D : I → Ω → ℂ} {K : ℝ}
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K) (i : I) (q : ℝ≥0∞) :
    MemLp (D i) q μ :=
  MemLp.of_bound (hB.aestronglyMeasurable i) 1 (Filter.Eventually.of_forall (hD i))

lemma IsBesselSystem.memLp_sparseSet {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {D : I → Ω → ℂ} {K : ℝ}
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K)
    {u : ℕ} {f : Ω → ℂ} (hf : f ∈ sparseSet D u) (q : ℝ≥0∞) : MemLp f q μ := by
  rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, c, _, rfl⟩
  exact Finset.sum_induction _ (fun g ↦ MemLp g q μ) (fun _ _ ↦ MemLp.add) MemLp.zero
    fun j _ ↦ (hB.memLp_of_isUniformlyBoundedSystem hD j q).const_smul (c j)

private lemma exists_null_set_for_bessel {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Countable I] {D : I → Ω → ℂ} {K : ℝ} (hB : IsBesselSystem μ D K) :
    ∃ (g : I → Ω → ℂ) (N_bad : Set Ω),
      (∀ i, Measurable (g i)) ∧ MeasurableSet N_bad ∧ μ N_bad = 0 ∧
      ∀ (i : I) {x : Ω}, x ∉ N_bad → D i x = g i x := by
  let g : I → Ω → ℂ := fun i ↦ (hB.aemeasurable i).mk (D i)
  let N_i : I → Set Ω := fun i ↦ toMeasurable μ {x : Ω | D i x ≠ g i x}
  refine ⟨g, ⋃ i : I, N_i i, fun i ↦ (hB.aemeasurable i).measurable_mk,
    MeasurableSet.iUnion fun i ↦ measurableSet_toMeasurable μ _,
    measure_iUnion_null fun i ↦ by rw [measure_toMeasurable]; exact (hB.aemeasurable i).ae_eq_mk,
    fun i x hx ↦ not_ne_iff.mp fun hne ↦
      hx (Set.mem_iUnion.mpr ⟨i, subset_toMeasurable μ _ hne⟩)⟩

/-- Random discretization null-set modification lemma for countable uniformly bounded Bessel
systems on a probability space `(Ω, μ)`. -/
theorem exists_measurable_null_modification {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable I]
    {D : I → Ω → ℂ} {K : ℝ} (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K) :
    ∃ D' : I → Ω → ℂ,
      (∀ i, Measurable (D' i)) ∧ (∀ i, D' i =ᵐ[μ] D i) ∧
      IsUniformlyBoundedSystem D' ∧ IsBesselSystem μ D' K ∧
      (∀ R₁ R₂, IsRieszSystem μ D R₁ R₂ → IsRieszSystem μ D' R₁ R₂) ∧
      (IsOrthonormalSystem μ D → IsOrthonormalSystem μ D') ∧
      (∀ (p ε : ℝ) (u m : ℕ),
        (Measure.pi fun _ : Fin m ↦ μ)
          {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D' u ξ} ≤
        (Measure.pi fun _ : Fin m ↦ μ)
          {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D u ξ}) ∧
      (∀ (p : ℝ) (u m : ℕ),
        (Measure.pi fun _ : Fin m ↦ μ)
          {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D' u ξ} ≤
        (Measure.pi fun _ : Fin m ↦ μ)
          {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ}) := by
  classical
  rcases exists_null_set_for_bessel μ hB with ⟨g, N_bad, hg_meas, hN_meas, hN_null, hDg⟩
  let D' : I → Ω → ℂ := fun i ↦ N_badᶜ.indicator (g i)
  have hD'_eq : ∀ (i : I) {x : Ω}, x ∉ N_bad → D' i x = D i x := fun i x hx ↦ by
    simp only [D', Set.indicator_of_mem (show x ∈ N_badᶜ from hx), (hDg i hx).symm]
  have hD'_ae : ∀ i, D' i =ᵐ[μ] D i := fun i ↦ by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx using hD'_eq i hx
  have hsum_lp : ∀ (J : Finset I) (a : I → ℂ) (q : ℝ≥0∞),
      MeasureTheory.lpNorm (∑ j ∈ J, a j • D' j) q μ =
        MeasureTheory.lpNorm (∑ j ∈ J, a j • D j) q μ := fun J a q ↦ by
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hD'_eq j hx]
  have heps_le : ∀ (p ε : ℝ) (u m : ℕ),
      (Measure.pi fun _ : Fin m ↦ μ)
        {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D' u ξ} ≤
      (Measure.pi fun _ : Fin m ↦ μ)
        {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D u ξ} := by
    intro p ε u m
    let μ_pi := Measure.pi fun _ : Fin m ↦ μ
    let G_m : Set (Fin m → Ω) := Set.univ.pi fun _ : Fin m ↦ N_badᶜ
    have hGm_meas : MeasurableSet G_m := MeasurableSet.univ_pi fun _ ↦ hN_meas.compl
    have hN_one : μ N_badᶜ = 1 := by
      rw [measure_compl hN_meas (measure_ne_top μ _), hN_null, measure_univ, tsub_zero]
    have hGm_compl_zero : μ_pi G_mᶜ = 0 := by
      rw [measure_compl hGm_meas (measure_ne_top μ_pi _),
        show μ_pi G_m = 1 by simp [μ_pi, G_m, Measure.pi_pi, hN_one], measure_univ, tsub_self]
    let A' := {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D' u ξ}
    let A := {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D u ξ}
    have hsub : A' ∩ G_m ⊆ A := by
      rintro ξ ⟨hξ', hξG⟩
      refine ⟨hξ'.1, fun f hf ↦ ?_⟩
      rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, c, hJ, rfl⟩
      have heval : ∀ j : Fin m, (∑ k ∈ J, c k • D' k) (ξ j) = (∑ k ∈ J, c k • D k) (ξ j) :=
        fun j ↦ by
          simp only [Finset.sum_apply, Pi.smul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hD'_eq k (hξG j (Set.mem_univ j))]
      simpa only [hsum_lp J c (ENNReal.ofReal p), heval] using
        hξ'.2 (∑ k ∈ J, c k • D' k) (sum_smul_mem_sparseSet hJ c)
    calc
      μ_pi A' ≤ μ_pi ((A' ∩ G_m) ∪ G_mᶜ) :=
        measure_mono fun ξ hξ ↦ if hg : ξ ∈ G_m then Or.inl ⟨hξ, hg⟩ else Or.inr hg
      _ ≤ μ_pi (A' ∩ G_m) + μ_pi G_mᶜ := measure_union_le _ _
      _ = μ_pi (A' ∩ G_m) := by rw [hGm_compl_zero, add_zero]
      _ ≤ μ_pi A := measure_mono hsub
  refine ⟨D', fun i ↦ (hg_meas i).indicator hN_meas.compl, hD'_ae, ?_,
    ⟨hB.1, fun J a ↦ hsum_lp J a 2 ▸ hB.2 J a⟩,
    fun R₁ R₂ hR ↦ ⟨hR.1, hR.2.1, fun J a ↦ hsum_lp J a 2 ▸ hR.2.2 J a⟩,
    fun hO J a ↦ hsum_lp J a 2 ▸ hO J a, heps_le,
    fun p u m ↦ by
      simpa only [isSparseEpsLpUniversalDiscretization_half_iff] using heps_le p (1 / 2) u m⟩
  intro i x
  by_cases hx : x ∈ N_bad
  · simp [D', Set.indicator_of_notMem (fun hc : x ∈ N_badᶜ ↦ hc hx)]
  · rw [hD'_eq i hx]; exact hD i x

/-- Universe-preserving deterministic full-measure subtype transfer lemma for countable uniformly
bounded Bessel systems on a probability space `(Ω, μ)` (`Ω : Type w`). -/
theorem exists_measurable_subtype_transfer {Ω : Type w} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {I : Type*} [Countable I]
    {D : I → Ω → ℂ} {K : ℝ} (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K) :
    ∃ (G : Type w) (_ : MeasurableSpace G) (μ_G : Measure G)
      (_ : IsProbabilityMeasure μ_G) (ι : G → Ω),
      (∀ i, Measurable (fun y ↦ D i (ι y))) ∧
      IsUniformlyBoundedSystem (fun i y ↦ D i (ι y)) ∧
      IsBesselSystem μ_G (fun i y ↦ D i (ι y)) K ∧
      (∀ R₁ R₂, IsRieszSystem μ D R₁ R₂ → IsRieszSystem μ_G (fun i y ↦ D i (ι y)) R₁ R₂) ∧
      (IsOrthonormalSystem μ D → IsOrthonormalSystem μ_G (fun i y ↦ D i (ι y))) ∧
      (∀ (p ε : ℝ) (u m : ℕ) (ξ_G : Fin m → G),
        IsSparseEpsLpUniversalDiscretization μ_G p ε (fun i y ↦ D i (ι y)) u ξ_G →
          IsSparseEpsLpUniversalDiscretization μ p ε D u (fun j ↦ ι (ξ_G j))) ∧
      (∀ (p : ℝ) (u m : ℕ) (ξ_G : Fin m → G),
        IsSparseLpUniversalDiscretization μ_G p (fun i y ↦ D i (ι y)) u ξ_G →
          IsSparseLpUniversalDiscretization μ p D u (fun j ↦ ι (ξ_G j))) := by
  rcases exists_null_set_for_bessel μ hB with ⟨g, N_bad, hg_meas, hN_meas, hN_null, hDg⟩
  let S : Set Ω := N_badᶜ
  have hS_meas : MeasurableSet S := hN_meas.compl
  let G : Type w := S
  let hemb : MeasurableEmbedding (Subtype.val : G → Ω) := MeasurableEmbedding.subtypeVal hS_meas
  let μ_G : Measure G := Measure.comap Subtype.val μ
  have hS_ae : ∀ᵐ x ∂μ, x ∈ S := compl_mem_ae_iff.mpr hN_null
  have hmap_eq : Measure.map (Subtype.val : G → Ω) μ_G = μ := by
    rw [map_comap_subtypeVal hS_meas, Measure.restrict_eq_self_of_ae_mem hS_ae]
  have hprob_G : IsProbabilityMeasure μ_G := ⟨by
    rw [show μ_G Set.univ = (Measure.map (Subtype.val : G → Ω) μ_G) Set.univ by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ],
      hmap_eq, measure_univ]⟩
  have hlp_comp : ∀ (h : Ω → ℂ) (q : ℝ≥0∞),
      MeasureTheory.lpNorm (fun y : G ↦ h y.val) q μ_G = MeasureTheory.lpNorm h q μ := fun h q ↦ by
    change (eLpNorm (h ∘ (Subtype.val : G → Ω)) q μ_G).toReal = (eLpNorm h q μ).toReal
    rw [← hemb.eLpNorm_map_measure, hmap_eq]
  have hsum_lp : ∀ (J : Finset I) (a : I → ℂ) (q : ℝ≥0∞),
      MeasureTheory.lpNorm (∑ j ∈ J, a j • (fun y : G ↦ D j y.val)) q μ_G =
        MeasureTheory.lpNorm (∑ j ∈ J, a j • D j) q μ := fun J a q ↦ by
    rw [show (∑ j ∈ J, a j • (fun y : G ↦ D j y.val)) = fun y : G ↦ (∑ j ∈ J, a j • D j) y.val by
      ext y; simp [Finset.sum_apply], hlp_comp]
  have heps_tr : ∀ (p ε : ℝ) (u m : ℕ) (ξ_G : Fin m → G),
      IsSparseEpsLpUniversalDiscretization μ_G p ε (fun i (y : G) ↦ D i y.val) u ξ_G →
        IsSparseEpsLpUniversalDiscretization μ p ε D u (fun j ↦ (ξ_G j).val) := by
    intro p ε u m ξ_G hξ
    refine ⟨hξ.1, fun f hf ↦ ?_⟩
    rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, c, hJ, rfl⟩
    have heval : ∀ j : Fin m,
        (∑ k ∈ J, c k • (fun y : G ↦ D k y.val)) (ξ_G j) = (∑ k ∈ J, c k • D k) (ξ_G j).val :=
      fun _ ↦ by simp [Finset.sum_apply]
    simpa only [hsum_lp J c (ENNReal.ofReal p), heval] using
      hξ.2 _ (sum_smul_mem_sparseSet hJ c)
  refine ⟨G, inferInstance, μ_G, hprob_G, Subtype.val, ?_, fun i y ↦ hD i y.val,
    ⟨hB.1, fun J a ↦ hsum_lp J a 2 ▸ hB.2 J a⟩,
    fun R₁ R₂ hR ↦ ⟨hR.1, hR.2.1, fun J a ↦ hsum_lp J a 2 ▸ hR.2.2 J a⟩,
    fun hO J a ↦ hsum_lp J a 2 ▸ hO J a, heps_tr, fun p u m ξ_G hξ ↦ ?_⟩
  · intro i
    rw [show (fun y : G ↦ D i y.val) = (fun y : G ↦ g i y.val) from funext fun y ↦ hDg i y.property]
    exact (hg_meas i).comp measurable_subtypeVal
  · rw [← isSparseEpsLpUniversalDiscretization_half_iff] at hξ ⊢
    exact heps_tr p (1 / 2) u m ξ_G hξ

end MeasurableTransfer

/-! ### 5. Unconditional concentration for $1$-sparse Bessel systems -/

section OneSparseConcentration

private lemma exp_le_one_add_add_sq {z : ℝ} (hz : z ≤ 1 / 2) : Real.exp z ≤ 1 + z + z ^ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹)
      hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul; linarith
  let g : ℝ → ℝ := fun x ↦ 1 + x + x * x - Real.exp x
  let g' : ℝ → ℝ := fun x ↦ 1 + 2 * x - Real.exp x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hd := (((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).fun_add
      ((hasDerivAt_id x).fun_mul (hasDerivAt_id x))).fun_sub (Real.hasDerivAt_exp x)
    exact hd.congr_deriv (by dsimp [g']; ring)
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (2 - Real.exp x) x := fun x ↦ by
    have hd := ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 2)).fun_sub
      (Real.hasDerivAt_exp x)
    exact hd.congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Set.Iic (1 / 2 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
      (fun x _ ↦ (hg'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg'_deriv x).hasDerivWithinAt)
      fun x hx ↦ by linarith [Real.exp_le_exp.mpr (interior_subset hx)]
  suffices 0 ≤ g z by dsimp [g] at this; nlinarith
  rcases le_or_gt 0 z with hz0 | hz0
  · have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) fun x hx ↦ by
          have hxm := interior_subset hx
          have h0 := hg'_mono (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2)) hxm.2 hxm.1
          simp only [g', mul_zero, add_zero, Real.exp_zero, sub_self] at h0; exact h0
    simpa [g] using hg_mono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz⟩ hz0
  · have hg_anti : AntitoneOn g (Set.Iic (0 : ℝ)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) fun x hx ↦ by
          have hx0 : x ≤ 0 := interior_subset hx
          have h0 := hg'_mono (hx0.trans (by norm_num)) (by norm_num) hx0
          simp only [g', mul_zero, add_zero, Real.exp_zero, sub_self] at h0; exact h0
    simpa [g] using hg_anti hz0.le (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hz0.le

private lemma measure_pi_sum_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {μ_h ε K : ℝ} (m : ℕ)
    (hY_meas : Measurable Y) (hY_abs : ∀ x, |Y x| ≤ 1)
    (hY_mean : ∫ x, Y x ∂μ = 0) (hY_sq : ∫ x, (Y x) ^ 2 ∂μ ≤ μ_h)
    (hμ_lo : K⁻¹ ≤ μ_h) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin m ↦ μ)
      {ξ : Fin m → Ω | ε * (m : ℝ) * μ_h ≤ ∑ j : Fin m, Y (ξ j)} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) := by
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 / 2 := by dsimp [t]; linarith
  have hY_int : Integrable Y μ := Integrable.of_bound hY_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simpa using hY_abs x)
  have hY_sq_int : Integrable (fun x ↦ (Y x) ^ 2) μ :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (hY_abs x))
  have hexp_int : Integrable (fun x ↦ Real.exp (t * Y x)) μ :=
    Integrable.of_bound ((hY_meas.const_mul t).exp).aestronglyMeasurable (Real.exp 1)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [(le_abs_self (Y x)).trans (hY_abs x)]))
  have hmgf_one : ∫ x, Real.exp (t * Y x) ∂μ ≤ Real.exp (t ^ 2 * μ_h) := by
    have hpt : ∀ x, Real.exp (t * Y x) ≤ (1 + t * Y x) + t ^ 2 * (Y x) ^ 2 := fun x ↦ by
      have htz : t * Y x ≤ 1 / 2 := by nlinarith [(le_abs_self (Y x)).trans (hY_abs x)]
      linarith [exp_le_one_add_add_sq htz, show (t * Y x) ^ 2 = t ^ 2 * (Y x) ^ 2 by ring]
    have h1_int : Integrable (fun x ↦ 1 + t * Y x) μ :=
      (integrable_const (1 : ℝ)).add (hY_int.const_mul t)
    have h2_int : Integrable (fun x ↦ t ^ 2 * (Y x) ^ 2) μ := hY_sq_int.const_mul (t ^ 2)
    calc
      ∫ x, Real.exp (t * Y x) ∂μ
        ≤ ∫ x, (1 + t * Y x) + t ^ 2 * (Y x) ^ 2 ∂μ :=
          integral_mono hexp_int (h1_int.add h2_int) hpt
      _ = (∫ _ : Ω, (1 : ℝ) ∂μ) + t * (∫ x, Y x ∂μ) + t ^ 2 * (∫ x, (Y x) ^ 2 ∂μ) := by
          rw [integral_add (f := fun x ↦ 1 + t * Y x) (g := fun x ↦ t ^ 2 * (Y x) ^ 2)
              h1_int h2_int,
            integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ t * Y x)
              (integrable_const 1) (hY_int.const_mul t), integral_const_mul, integral_const_mul]
      _ = 1 + t ^ 2 * (∫ x, (Y x) ^ 2 ∂μ) := by simp [hY_mean, Measure.real]
      _ ≤ 1 + t ^ 2 * μ_h := by gcongr
      _ ≤ Real.exp (t ^ 2 * μ_h) := by linarith [Real.add_one_le_exp (t ^ 2 * μ_h)]
  let F : (Fin m → Ω) → ℝ := fun ξ ↦ Real.exp (t * ∑ j : Fin m, Y (ξ j))
  have hF_prod : F = fun ξ ↦ ∏ j : Fin m, Real.exp (t * Y (ξ j)) := by
    ext ξ; simp only [F, Finset.mul_sum, Real.exp_sum]
  have hF_int : Integrable F (Measure.pi fun _ : Fin m ↦ μ) := by
    rw [hF_prod]; exact Integrable.fintype_prod fun _ ↦ hexp_int
  have hF_integral : ∫ ξ, F ξ ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      Real.exp ((m : ℝ) * (t ^ 2 * μ_h)) := by
    rw [hF_prod]; dsimp only
    rw [integral_fintype_prod_eq_pow (f := fun x ↦ Real.exp (t * Y x)), Fintype.card_fin]
    exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_one m).trans_eq
      (Real.exp_natCast_mul m _).symm
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ
  let S' := {ξ : Fin m → Ω | Real.exp (t * (ε * (m : ℝ) * μ_h)) ≤ F ξ}
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ξ ↦ (Real.exp_pos _).le) hF_int
    (Real.exp (t * (ε * (m : ℝ) * μ_h)))).trans hF_integral
  have hreal_le : μ_pi.real S' ≤ Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K)) := by
    have hdiv : μ_pi.real S' ≤ Real.exp ((m : ℝ) * (t ^ 2 * μ_h) - t * (ε * (m : ℝ) * μ_h)) := by
      rw [Real.exp_sub]; exact (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (ε ^ 2 * (m : ℝ) / 4) * K⁻¹ ≤ (ε ^ 2 * (m : ℝ) / 4) * μ_h :=
      mul_le_mul_of_nonneg_left hμ_lo (by positivity)
    have heq1 : (m : ℝ) * (t ^ 2 * μ_h) - t * (ε * (m : ℝ) * μ_h) =
        -((ε ^ 2 * (m : ℝ) / 4) * μ_h) := by dsimp [t]; ring
    have heq2 : -((ε ^ 2 * (m : ℝ) / 4) * K⁻¹) = -ε ^ 2 * (m : ℝ) / (4 * K) := by ring
    linarith
  calc
    μ_pi {ξ : Fin m → Ω | ε * (m : ℝ) * μ_h ≤ ∑ j : Fin m, Y (ξ j)}
      ≤ μ_pi S' :=
        measure_mono fun ξ hξ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ ht_pos.le)
    _ = ENNReal.ofReal (μ_pi.real S') := (ENNReal.ofReal_toReal (measure_ne_top μ_pi S')).symm
    _ ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) := ENNReal.ofReal_le_ofReal hreal_le

/-- Unconditional random $\varepsilon$-precision $L_p$-universal discretization bound for $1$-sparse
uniformly bounded Bessel systems ($1 \le p \le 2$, $0 < \varepsilon < 1$, $K \ge 1$, $m \ge 1$). -/
theorem random_one_sparse_eps_lp_discretization {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype I]
    {p ε K : ℝ} {m : ℕ} {D : I → Ω → ℂ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K) :
    ENNReal.ofReal (1 - 2 * (Fintype.card I : ℝ) * Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) ≤
      (Measure.pi fun _ : Fin m ↦ μ)
        {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D 1 ξ} := by
  rcases exists_measurable_null_modification μ hD hB with
    ⟨D', hD'_meas, _, hD'_ub, hB', _, _, heps_mod, _⟩
  refine le_trans ?_ (heps_mod p ε 1 m)
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let h : I → Ω → ℝ := fun i x ↦ ‖D' i x‖ ^ p
  let μ_h : I → ℝ := fun i ↦ MeasureTheory.lpNorm (D' i) (ENNReal.ofReal p) μ ^ p
  let E_hi : I → Set (Fin m → Ω) := fun i ↦
    {ξ | ε * (m : ℝ) * μ_h i ≤ ∑ j : Fin m, (h i (ξ j) - μ_h i)}
  let E_lo : I → Set (Fin m → Ω) := fun i ↦
    {ξ | ε * (m : ℝ) * μ_h i ≤ ∑ j : Fin m, (μ_h i - h i (ξ j))}
  let B : Set (Fin m → Ω) := ⋃ i : I, (E_hi i ∪ E_lo i)
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦ (hD'_meas i).norm.pow_const p
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun i ↦
    (measurableSet_Ici.preimage (Finset.measurable_sum Finset.univ fun j _ ↦
      ((hh_meas i).comp (measurable_pi_apply j)).sub measurable_const)).union
    (measurableSet_Ici.preimage (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.sub ((hh_meas i).comp (measurable_pi_apply j))))
  have hcompl_sub : Bᶜ ⊆ {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D' 1 ξ} := by
    intro ξ hξB
    refine ⟨by omega, fun f hf ↦ ?_⟩
    rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, c, hJ, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ with hJ0 | hJ1
    · rw [Finset.card_eq_zero.mp hJ0]; simp [Real.zero_rpow hp_pos.ne']
    · rcases Finset.card_eq_one.mp hJ1 with ⟨i, rfl⟩
      simp only [Finset.sum_singleton]
      have hnot_hi : ¬ (ε * (m : ℝ) * μ_h i ≤ ∑ j : Fin m, (h i (ξ j) - μ_h i)) :=
        fun hmem ↦ hξB (Set.mem_iUnion.mpr ⟨i, Or.inl hmem⟩)
      have hnot_lo : ¬ (ε * (m : ℝ) * μ_h i ≤ ∑ j : Fin m, (μ_h i - h i (ξ j))) :=
        fun hmem ↦ hξB (Set.mem_iUnion.mpr ⟨i, Or.inr hmem⟩)
      have hhi_lt : (∑ j : Fin m, h i (ξ j)) - (m : ℝ) * μ_h i < ε * (m : ℝ) * μ_h i := by
        simpa [Finset.sum_sub_distrib, Finset.sum_const] using not_le.mp hnot_hi
      have hlo_lt : (m : ℝ) * μ_h i - ∑ j : Fin m, h i (ξ j) < ε * (m : ℝ) * μ_h i := by
        simpa [Finset.sum_sub_distrib, Finset.sum_const] using not_le.mp hnot_lo
      have hatom_lo : (1 - ε) * μ_h i ≤ (1 / (m : ℝ)) * ∑ j : Fin m, h i (ξ j) := by
        rw [one_div, le_inv_mul_iff₀ hm_pos_r]; linarith
      have hatom_hi : (1 / (m : ℝ)) * ∑ j : Fin m, h i (ξ j) ≤ (1 + ε) * μ_h i := by
        rw [one_div, inv_mul_le_iff₀ hm_pos_r]; linarith
      have hscale_lp : MeasureTheory.lpNorm (c i • D' i) (ENNReal.ofReal p) μ ^ p =
          ‖c i‖ ^ p * μ_h i := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.mul_rpow (norm_nonneg _) lpNorm_nonneg]
      have hscale_emp : (1 / (m : ℝ)) * ∑ j : Fin m, ‖(c i • D' i) (ξ j)‖ ^ p =
          ‖c i‖ ^ p * ((1 / (m : ℝ)) * ∑ j : Fin m, h i (ξ j)) := by
        have hpt : ∀ j : Fin m, ‖(c i • D' i) (ξ j)‖ ^ p = ‖c i‖ ^ p * h i (ξ j) := fun j ↦ by
          simp only [Pi.smul_apply, norm_smul, h, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        simp_rw [hpt, ← Finset.mul_sum]; ring
      rw [hscale_lp, hscale_emp]
      have hc0 : 0 ≤ ‖c i‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hatom_lo hc0],
        by linarith [mul_le_mul_of_nonneg_left hatom_hi hc0]⟩
  have hE_bound : ∀ i : I, μ_pi (E_hi i ∪ E_lo i) ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) := by
    intro i
    have hμh_eq : μ_h i = ∫ x, h i x ∂μ := by
      have hlp := lpNorm_eq_integral_norm_rpow_toReal (μ := μ)
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
        (hD'_meas i).aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hp_pos.le] at hlp
      dsimp [μ_h, h]
      rw [hlp, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    have hh_nonneg : ∀ x, 0 ≤ h i x := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hh_le_one : ∀ x, h i x ≤ 1 :=
      fun x ↦ Real.rpow_le_one (norm_nonneg _) (hD'_ub i x) hp_pos.le
    have hh_int : Integrable (h i) μ := Integrable.of_bound (hh_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hh_nonneg x)]; exact hh_le_one x)
    have hμh_nonneg : 0 ≤ μ_h i := Real.rpow_nonneg lpNorm_nonneg p
    have hμh_le_one : μ_h i ≤ 1 :=
      Real.rpow_le_one lpNorm_nonneg (hD'_ub.lpNorm_le_one i _) hp_pos.le
    have hμh_ge : K⁻¹ ≤ μ_h i := by
      have hB1 := hB'.2 {i} (fun _ ↦ 1)
      simp only [Finset.sum_singleton, norm_one, one_pow, one_smul] at hB1
      have hKinv : K⁻¹ ≤ MeasureTheory.lpNorm (D' i) 2 μ ^ 2 :=
        (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hK)).mpr hB1
      have hl2_eq : MeasureTheory.lpNorm (D' i) 2 μ ^ 2 = ∫ x, ‖D' i x‖ ^ (2 : ℝ) ∂μ := by
        have hlp2 := lpNorm_eq_integral_norm_rpow_toReal (μ := μ) two_ne_zero
          ENNReal.ofNat_ne_top (hD'_meas i).aestronglyMeasurable
        simp only [ENNReal.toReal_ofNat] at hlp2
        rw [hlp2, ← Real.rpow_two,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) 2)]; norm_num
      have h2_int : Integrable (fun x ↦ ‖D' i x‖ ^ (2 : ℝ)) μ :=
        Integrable.of_bound ((hD'_meas i).norm.pow_const (2 : ℝ)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2)]
            exact Real.rpow_le_one (norm_nonneg _) (hD'_ub i x) zero_le_two)
      exact hKinv.trans (by
        rw [hl2_eq, hμh_eq]
        exact integral_mono h2_int hh_int fun x ↦
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hD'_ub i x) hp_pos.le hp2)
    have hvar : ∫ x, (h i x - μ_h i) ^ 2 ∂μ ≤ μ_h i := by
      have hh2_int : Integrable (fun x ↦ (h i x) ^ 2) μ :=
        Integrable.of_bound ((hh_meas i).pow_const 2).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hh_nonneg x) (hh_le_one x))
      have hsub_int : Integrable (fun x ↦ h i x - 2 * μ_h i * h i x) μ :=
        hh_int.sub (hh_int.const_mul (2 * μ_h i))
      have hdiff_int : Integrable (fun x ↦ (h i x - μ_h i) ^ 2) μ := by
        rw [show (fun x ↦ (h i x - μ_h i) ^ 2) =
          fun x ↦ (h i x ^ 2 - 2 * μ_h i * h i x) + (μ_h i) ^ 2 by ext x; ring]
        exact (hh2_int.sub (hh_int.const_mul _)).add (integrable_const _)
      calc
        ∫ x, (h i x - μ_h i) ^ 2 ∂μ
          ≤ ∫ x, (h i x - 2 * μ_h i * h i x) + (μ_h i) ^ 2 ∂μ :=
            integral_mono hdiff_int (hsub_int.add (integrable_const _))
              fun x ↦ by nlinarith [hh_nonneg x, hh_le_one x]
        _ = (∫ x, h i x ∂μ) - 2 * μ_h i * (∫ x, h i x ∂μ) + (μ_h i) ^ 2 := by
            rw [integral_add (f := fun x ↦ h i x - 2 * μ_h i * h i x) (g := fun _ ↦ (μ_h i) ^ 2)
              hsub_int (integrable_const _),
              integral_sub (f := h i) (g := fun x ↦ 2 * μ_h i * h i x) hh_int
                (hh_int.const_mul _), integral_const_mul]
            simp [Measure.real]
        _ = μ_h i - (μ_h i) ^ 2 := by rw [← hμh_eq]; ring
        _ ≤ μ_h i := by nlinarith [sq_nonneg (μ_h i)]
    have habs : ∀ x, |h i x - μ_h i| ≤ 1 := fun x ↦
      abs_le.mpr ⟨by linarith [hh_nonneg x, hμh_le_one], by linarith [hh_le_one x, hμh_nonneg]⟩
    have htail_hi := measure_pi_sum_tail_le (Y := fun x ↦ h i x - μ_h i) μ m
      ((hh_meas i).sub measurable_const) habs
      (by rw [integral_sub (f := h i) (g := fun _ ↦ μ_h i) hh_int (integrable_const _), ← hμh_eq];
          simp [Measure.real])
      hvar hμh_ge hε0 hε1
    have htail_lo := measure_pi_sum_tail_le (Y := fun x ↦ μ_h i - h i x) μ m
      (measurable_const.sub (hh_meas i))
      (fun x ↦ by rw [abs_sub_comm]; exact habs x)
      (by rw [integral_sub (f := fun _ ↦ μ_h i) (g := h i) (integrable_const _) hh_int, ← hμh_eq];
          simp [Measure.real])
      (by rwa [show (fun x ↦ (μ_h i - h i x) ^ 2) = fun x ↦ (h i x - μ_h i) ^ 2 by ext x; ring])
      hμh_ge hε0 hε1
    calc
      μ_pi (E_hi i ∪ E_lo i) ≤ μ_pi (E_hi i) + μ_pi (E_lo i) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) +
            ENNReal.ofReal (Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) := add_le_add htail_hi htail_lo
      _ = ENNReal.ofReal (2 * Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) := by
            rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  let r : ℝ := 2 * (Fintype.card I : ℝ) * Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))
  have hB_le : μ_pi B ≤ ENNReal.ofReal r := by
    calc
      μ_pi B ≤ ∑ i : I, μ_pi (E_hi i ∪ E_lo i) := measure_iUnion_fintype_le μ_pi _
      _ ≤ ∑ _i : I, ENNReal.ofReal (2 * Real.exp (-ε ^ 2 * (m : ℝ) / (4 * K))) :=
        Finset.sum_le_sum fun i _ ↦ hE_bound i
      _ = ENNReal.ofReal r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; dsimp [r]; ring_nf
  calc
    ENNReal.ofReal (1 - r) = 1 - ENNReal.ofReal r := by
      simpa using ENNReal.ofReal_sub 1 (by positivity : 0 ≤ r)
    _ ≤ 1 - μ_pi B := tsub_le_tsub_left hB_le 1
    _ = μ_pi Bᶜ := by rw [measure_compl hB_meas (measure_ne_top μ_pi _), measure_univ]
    _ ≤ μ_pi {ξ : Fin m → Ω | IsSparseEpsLpUniversalDiscretization μ p ε D' 1 ξ} :=
      measure_mono hcompl_sub

/-- Specialization of `random_one_sparse_eps_lp_discretization` to standard ($\varepsilon = 1/2$)
universal $L_p$-discretization. -/
theorem random_one_sparse_lp_discretization {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype I]
    {p K : ℝ} {m : ℕ} {D : I → Ω → ℂ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K) :
    ENNReal.ofReal (1 - 2 * (Fintype.card I : ℝ) * Real.exp (-(m : ℝ) / (16 * K))) ≤
      (Measure.pi fun _ : Fin m ↦ μ)
        {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D 1 ξ} := by
  have h := random_one_sparse_eps_lp_discretization μ hp1 hp2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hK hm hD hB
  have hexp : -(1 / 2 : ℝ) ^ 2 * (m : ℝ) / (4 * K) = -(m : ℝ) / (16 * K) := by ring
  simpa only [isSparseEpsLpUniversalDiscretization_half_iff, hexp] using h

end OneSparseConcentration

/-! ### 6. Hypothesis-sharpness lower bounds and sample-threshold helpers -/

section SharpnessAndHelpers

/-- Rank-nullity sample-complexity lower bound: when `m < u ≤ Fintype.card I`, no `m`-tuple can
provide $\varepsilon$-precision universal $L_p$-discretization (`0 < p`, `ε < 1`) for a uniformly
bounded Bessel system `D`. -/
theorem not_isSparseEpsLpUniversalDiscretization_of_lt_sparsity {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I]
    {D : I → Ω → ℂ} {K p ε : ℝ} {m u : ℕ}
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K)
    (hp : 0 < p) (hε : ε < 1) (hmu : m < u) (hu : u ≤ Fintype.card I)
    (ξ : Fin m → Ω) : ¬ IsSparseEpsLpUniversalDiscretization μ p ε D u ξ := by
  classical
  intro hξ
  rcases Finset.exists_subset_card_eq (by simpa using hu : u ≤ (Finset.univ : Finset I).card) with
    ⟨J, _, hJ_card⟩
  let L : (J → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun c k ↦ ∑ j : J, c j * D j.val (ξ k)
      map_add' := fun c₁ c₂ ↦ by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext k; simp [Finset.mul_sum, mul_assoc] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe, hJ_card, Fintype.card_fin] at hle; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)) with ⟨c₀, hc₀_ker, hc₀_ne⟩
  let a : I → ℂ := fun i ↦ if hi : i ∈ J then c₀ ⟨i, hi⟩ else 0
  let f : Ω → ℂ := ∑ i ∈ J, a i • D i
  have hf_mem : f ∈ sparseSet D u := sum_smul_mem_sparseSet hJ_card.le a
  have hf_eval : ∀ k : Fin m, f (ξ k) = 0 := fun k ↦ by
    calc
      f (ξ k) = ∑ j : J, a j.val * D j.val (ξ k) := by
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (Finset.sum_coe_sort J fun i ↦ a i * D i (ξ k)).symm
      _ = ∑ j : J, c₀ j * D j.val (ξ k) := Finset.sum_congr rfl fun j _ ↦ by simp [a, j.property]
      _ = L c₀ k := rfl
      _ = 0 := congrFun (LinearMap.mem_ker.mp hc₀_ker) k
  have hemp_zero : (1 / (m : ℝ)) * ∑ k : Fin m, ‖f (ξ k)‖ ^ p = 0 := by
    simp [hf_eval, Real.zero_rpow hp.ne']
  have hc₀_ex : ∃ j₀ : J, c₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hc₀_ne (funext hall)
  rcases hc₀_ex with ⟨j₀, hj₀⟩
  have hsum_pos : 0 < ∑ i ∈ J, ‖a i‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀.val, j₀.property, by
      simp only [a, j₀.property, ↓reduceDIte]; exact pow_pos (norm_pos_iff.mpr hj₀) 2⟩
  have hl2_pos : 0 < K * MeasureTheory.lpNorm f 2 μ ^ 2 := hsum_pos.trans_le (hB.2 J a)
  have hl2_ne : MeasureTheory.lpNorm f 2 μ ≠ 0 := fun h0 ↦ by simp [h0] at hl2_pos
  have hnot_ae0 : ¬ (f =ᵐ[μ] 0) := fun hae ↦
    hl2_ne ((congrArg ENNReal.toReal (eLpNorm_congr_ae hae)).trans (lpNorm_zero 2 μ))
  have hf_memLp : MemLp f (ENNReal.ofReal p) μ :=
    hB.memLp_sparseSet hD hf_mem (ENNReal.ofReal p)
  have hlp_ne : MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ≠ 0 := fun h0 ↦
    hnot_ae0 ((lpNorm_eq_zero hf_memLp (ENNReal.ofReal_pos.mpr hp).ne').mp h0)
  have hlp_pos : 0 < MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p :=
    Real.rpow_pos_of_pos (lpNorm_nonneg.lt_of_ne' hlp_ne) p
  have hlo := (hξ.2 f hf_mem).1
  rw [hemp_zero] at hlo
  linarith [mul_pos (by linarith : 0 < 1 - ε) hlp_pos]

theorem not_isSparseLpUniversalDiscretization_of_lt_sparsity {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I]
    {D : I → Ω → ℂ} {K p : ℝ} {m u : ℕ}
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K)
    (hp : 0 < p) (hmu : m < u) (hu : u ≤ Fintype.card I)
    (ξ : Fin m → Ω) : ¬ IsSparseLpUniversalDiscretization μ p D u ξ := by
  rw [← isSparseEpsLpUniversalDiscretization_half_iff]
  exact not_isSparseEpsLpUniversalDiscretization_of_lt_sparsity hD hB hp (by norm_num) hmu hu ξ

theorem le_sparseMinDiscretizationSamples_of_pos {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I]
    {D : I → Ω → ℂ} {K p : ℝ} {u : ℕ}
    (hD : IsUniformlyBoundedSystem D) (hB : IsBesselSystem μ D K)
    (hp : 0 < p) (hu : u ≤ Fintype.card I)
    (hpos : 0 < sparseMinDiscretizationSamples μ p D u) :
    u ≤ sparseMinDiscretizationSamples μ p D u := by
  by_contra hlt
  rcases exists_usd_sparseMinDiscretizationSamples
    ((sparseMinDiscretizationSamples_pos_iff μ p D u).mp hpos) with ⟨ξ, hξ⟩
  exact not_isSparseLpUniversalDiscretization_of_lt_sparsity hD hB hp (not_le.mp hlt) hu ξ hξ

/-- Sharpness of the Bessel constant threshold $K \ge 1$ on probability spaces. -/
theorem IsBesselSystem.one_le_of_isUniformlyBoundedSystem {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Nonempty I]
    {D : I → Ω → ℂ} {K : ℝ}
    (hB : IsBesselSystem μ D K) (hD : IsUniformlyBoundedSystem D) : 1 ≤ K := by
  rcases ‹Nonempty I› with ⟨i₀⟩
  have h1 := hB.2 {i₀} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, norm_one, one_pow, one_smul] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (pow_le_one₀ lpNorm_nonneg (hD.lpNorm_le_one i₀ 2)) hB.1.le).trans_eq (mul_one K))

theorem not_isBesselSystem_of_lt_one {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Nonempty I]
    {D : I → Ω → ℂ} {K : ℝ}
    (hD : IsUniformlyBoundedSystem D) (hK : K < 1) : ¬ IsBesselSystem μ D K :=
  fun hB ↦ not_le_of_gt hK (hB.one_le_of_isUniformlyBoundedSystem hD)

/-- Probabilistic node extraction helper from positive `Measure.pi` outer measure. -/
theorem exists_of_ofReal_pos_le_measure_pi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {P : (Fin m → Ω) → Prop} {r : ℝ}
    (hr : 0 < r) (hle : ENNReal.ofReal r ≤ (Measure.pi fun _ : Fin m ↦ μ) {ξ | P ξ}) :
    ∃ ξ : Fin m → Ω, P ξ :=
  nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.mpr hr).trans_le hle).ne'

/-- Cardinality-independent sample-complexity constant for Bessel $L_2$-universal discretization. -/
@[expose] def besselL2SampleConst (C c K : ℝ) : ℝ :=
  let A := Real.log (2 * K) / Real.log 2 + 1
  let B := (Real.log 2)⁻¹
  max (B ^ 4) (max (C * K * B * A ^ 2 * (A + B)) (2 * K * A ^ 2 * B / c))

lemma besselL2SampleConst_def (C c K : ℝ) :
    besselL2SampleConst C c K =
      let A := Real.log (2 * K) / Real.log 2 + 1
      let B := (Real.log 2)⁻¹
      max (B ^ 4) (max (C * K * B * A ^ 2 * (A + B)) (2 * K * A ^ 2 * B / c)) := rfl

lemma besselL2SampleConst_pos (C c K : ℝ) : 0 < besselL2SampleConst C c K :=
  (pow_pos (inv_pos.mpr (Real.log_pos one_lt_two)) 4).trans_le (le_max_left _ _)

/-- Algebraic threshold reduction for `besselL2SampleConst`. -/
theorem besselL2SampleConst_thresholds {I : Type*} [Fintype I]
    {C c K : ℝ} {u m : ℕ}
    (hC : 1 < C) (hc : 0 < c) (hK : 1 ≤ K) (hu1 : 1 ≤ u) (huN : u ≤ Fintype.card I)
    (hm_bound : besselL2SampleConst C c K * (u : ℝ) *
      (Real.log (max 2 (Fintype.card I))) ^ 4 ≤ (m : ℝ)) :
    1 ≤ m ∧
      C * K * (u : ℝ) * max 1 (Real.log (Fintype.card I)) *
        (Real.log (2 * K * (u : ℝ))) ^ 2 *
        (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I)))) ≤ (m : ℝ) ∧
      0 < 1 - 2 * Real.exp (-(c * (m : ℝ)) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2)) := by
  set N : ℕ := Fintype.card I
  set L : ℝ := Real.log (max 2 (N : ℝ))
  set A : ℝ := Real.log (2 * K) / Real.log 2 + 1
  set B : ℝ := (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_pos : 0 < B := inv_pos.mpr hlog2_pos
  have hone_le_B : 1 ≤ B :=
    (one_le_inv₀ hlog2_pos).mpr (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
  have hlog2_le_L : Real.log 2 ≤ L := Real.log_le_log zero_lt_two (le_max_left 2 (N : ℝ))
  have hL_pos : 0 < L := hlog2_pos.trans_le hlog2_le_L
  have hone_le_BL : 1 ≤ B * L :=
    (inv_mul_cancel₀ hlog2_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog2_le_L hB_pos.le)
  have hu_pos_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hN_pos_r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (hu1.trans huN)
  have hmax_le_BL : max 1 (Real.log (N : ℝ)) ≤ B * L :=
    max_le hone_le_BL ((Real.log_le_log (zero_lt_one.trans_le hN_pos_r)
      (le_max_right 2 (N : ℝ))).trans (le_mul_of_one_le_left hL_pos.le hone_le_B))
  have hmax_ge_one : (1 : ℝ) ≤ max 1 (Real.log (N : ℝ)) := le_max_left 1 _
  have hlog_max_nonneg : 0 ≤ Real.log (max 1 (Real.log (N : ℝ))) := Real.log_nonneg hmax_ge_one
  have hlog_max_le_BL : Real.log (max 1 (Real.log (N : ℝ))) ≤ B * L := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hmax_ge_one)]
  have hlog2K_pos : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlog2Ku_pos : 0 < Real.log (2 * K * (u : ℝ)) := Real.log_pos (by nlinarith)
  have hlog2Ku_le_AL : Real.log (2 * K * (u : ℝ)) ≤ A * L := by
    have hsplit : Real.log (2 * K * (u : ℝ)) = Real.log (2 * K) + Real.log (u : ℝ) :=
      Real.log_mul (by positivity) (by positivity)
    have hlogu_le : Real.log (u : ℝ) ≤ L :=
      Real.log_le_log (by positivity) ((Nat.cast_le.mpr huN).trans (le_max_right 2 (N : ℝ)))
    have hlog2K_le : Real.log (2 * K) ≤ (Real.log (2 * K) / Real.log 2) * L := by
      calc
        Real.log (2 * K) = (Real.log (2 * K) / Real.log 2) * Real.log 2 :=
          (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ (Real.log (2 * K) / Real.log 2) * L :=
          mul_le_mul_of_nonneg_left hlog2_le_L (div_nonneg hlog2K_pos.le hlog2_pos.le)
    dsimp [A]; linarith
  have hsq_le : (Real.log (2 * K * (u : ℝ))) ^ 2 ≤ A ^ 2 * L ^ 2 :=
    (pow_le_pow_left₀ hlog2Ku_pos.le hlog2Ku_le_AL 2).trans_eq (by ring)
  have hm_ge_one : 1 ≤ m := Nat.one_le_cast.mp <|
    (one_le_mul_of_one_le_of_one_le hu_pos_r (one_le_pow₀ hone_le_BL (n := 4))).trans <|
      (show (u : ℝ) * (B * L) ^ 4 = B ^ 4 * (u : ℝ) * L ^ 4 by ring).trans_le <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (by positivity)).trans hm_bound
  have hthresh : C * K * (u : ℝ) * max 1 (Real.log (N : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2 *
      (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (N : ℝ)))) ≤ (m : ℝ) := by
    have hconst : C * K * B * A ^ 2 * (A + B) ≤ besselL2SampleConst C c K :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc
      C * K * (u : ℝ) * max 1 (Real.log (N : ℝ)) * (Real.log (2 * K * (u : ℝ))) ^ 2 *
          (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (N : ℝ))))
        ≤ C * K * (u : ℝ) * (B * L) * (A ^ 2 * L ^ 2) * ((A + B) * L) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmax_le_BL (by positivity))
            hsq_le (by positivity) (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = (C * K * B * A ^ 2 * (A + B)) * (u : ℝ) * L ^ 4 := by ring
      _ ≤ besselL2SampleConst C c K * (u : ℝ) * L ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity))
          (by positivity)
      _ ≤ (m : ℝ) := hm_bound
  refine ⟨hm_ge_one, hthresh, ?_⟩
  set D_den : ℝ := K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2
  have hD_pos : 0 < D_den := by dsimp [D_den]; positivity
  have hBL2 : 1 ≤ B ^ 2 * L ^ 2 := (one_le_pow₀ hone_le_BL (n := 2)).trans_eq (by ring)
  have hlog2_D_le : Real.log 2 * D_den ≤ (K * A ^ 2 * B) * (u : ℝ) * L ^ 4 := by
    calc
      Real.log 2 * D_den ≤ Real.log 2 * K * (u : ℝ) * (A ^ 2 * L ^ 2) * 1 := by
        dsimp [D_den]; rw [mul_one, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ ≤ Real.log 2 * K * (u : ℝ) * (A ^ 2 * L ^ 2) * (B ^ 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hBL2 (by positivity)
      _ = (Real.log 2 * B) * ((K * A ^ 2 * B) * (u : ℝ) * L ^ 4) := by ring
      _ = (K * A ^ 2 * B) * (u : ℝ) * L ^ 4 := by
        rw [show Real.log 2 * B = 1 from mul_inv_cancel₀ hlog2_pos.ne', one_mul]
  have hconst : 2 * K * A ^ 2 * B / c ≤ besselL2SampleConst C c K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hcm_ge : 2 * ((K * A ^ 2 * B) * (u : ℝ) * L ^ 4) ≤ c * (m : ℝ) := by
    calc
      2 * ((K * A ^ 2 * B) * (u : ℝ) * L ^ 4)
        = c * ((2 * K * A ^ 2 * B / c) * (u : ℝ) * L ^ 4) := by field_simp
      _ ≤ c * (besselL2SampleConst C c K * (u : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)) hc.le
      _ ≤ c * (m : ℝ) := mul_le_mul_of_nonneg_left hm_bound hc.le
  have hpos_term : 0 < (K * A ^ 2 * B) * (u : ℝ) * L ^ 4 := by positivity
  have hneg_lt : -(c * (m : ℝ)) / D_den < -Real.log 2 := by
    rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hD_pos]; linarith
  have hexp_lt : Real.exp (-(c * (m : ℝ)) / D_den) < (2 : ℝ)⁻¹ :=
    (Real.exp_lt_exp.mpr hneg_lt).trans_eq (by rw [Real.exp_neg, Real.exp_log zero_lt_two])
  linarith

/-- Cubic-logarithmic comparison helper for Bourgain / Haviv–Regev $L_2$-discretization. -/
theorem haviv_regev_log_cube_le {C_hr : ℝ} {u N : ℕ}
    (hC : 0 ≤ C_hr) (hu1 : 1 ≤ u) (huN : u ≤ N) :
    C_hr * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 * Real.log (max 2 (N : ℝ)) ≤
      4 * C_hr * (u : ℝ) * (Real.log (max 2 (N : ℝ))) ^ 3 := by
  set M : ℝ := max 2 (N : ℝ)
  have h2_le_M : 2 ≤ M := le_max_left 2 (N : ℝ)
  have hu_le_M : (u : ℝ) ≤ M := (Nat.cast_le.mpr huN).trans (le_max_right 2 (N : ℝ))
  have hu_ge_one : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hlog2u_nonneg : 0 ≤ Real.log (2 * (u : ℝ)) := Real.log_nonneg (by linarith)
  have hlog2u_le : Real.log (2 * (u : ℝ)) ≤ 2 * Real.log M := by
    calc
      Real.log (2 * (u : ℝ)) ≤ Real.log (M ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log M := by rw [Real.log_pow]; ring
  have hsq_le : (Real.log (2 * (u : ℝ))) ^ 2 ≤ 4 * (Real.log M) ^ 2 :=
    (pow_le_pow_left₀ hlog2u_nonneg hlog2u_le 2).trans_eq (by ring)
  calc
    C_hr * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 * Real.log M
      ≤ C_hr * (u : ℝ) * (4 * (Real.log M) ^ 2) * Real.log M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
          (Real.log_nonneg (by linarith))
    _ = 4 * C_hr * (u : ℝ) * (Real.log M) ^ 3 := by ring

end SharpnessAndHelpers

end PaperLib.MeasureTheory

end
