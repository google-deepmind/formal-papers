module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Sequential Convergence, $T$-Contractions, and $T$-Contractive Mappings

Reusable Layer 3 fixed-point infrastructure for sequentially and subsequentially convergent maps
between topological spaces, $T$-contractions and $T$-contractive mappings valued in pseudometric
and metric spaces, the Beiranvand--Moradi--Omid--Pazandeh fixed-point theorems for
$T$-contractions and compact-domain $T$-contractive mappings, iterate lifting for fixed points
and orbit convergence, and separating witnesses on $\mathbb{R}$ and $[0, 1]$.

## Main declarations

- `IsSequentiallyConvergent`, `IsSubsequentiallyConvergent`,
  `IsSequentiallyConvergent.isSubsequentiallyConvergent`, `isSequentiallyConvergent_id`,
  `isSubsequentiallyConvergent_id`, `IsSequentiallyConvergent.comp`,
  `IsSubsequentiallyConvergent.comp_left`, `isSubsequentiallyConvergent_of_seqCompactSpace`,
  `isSequentiallyConvergent_of_continuous_injective`,
  `not_isSequentiallyConvergent_const_zero_unitInterval`: sequential and subsequential convergence.
- `IsTContractionWith`, `IsTContraction`, `IsTContractive`, `isTContractionWith_id_iff`,
  `isTContractive_id_iff`, `isTContraction_iff_exists_pos`, `ContractingWith.isTContractionWith`,
  `IsTContractionWith.isTContractive`, `IsTContractive.dist_le`: $T$-contractions and
  $T$-contractive mappings.
- `IsTContractionWith.dist_le_add_div_one_sub`, `IsTContractionWith.dist_iterate_succ_le`,
  `IsTContractionWith.dist_iterate_le_add_pow`, `IsTContractionWith.cauchySeq_comp_iterate`,
  `IsTContractionWith.eq_of_isFixedPt`, `IsTContractionWith.existsUnique_fixedPt`,
  `IsTContractionWith.fixedPoint`, `IsTContractionWith.tendsto_iterate_of_isSequentiallyConvergent`,
  `IsTContraction.existsUnique_fixedPt`, `IsTContraction.fixedPoint`,
  `IsTContraction.tendsto_iterate_of_isSequentiallyConvergent`: Beiranvand--Moradi--Omid--Pazandeh
  fixed-point theorem for $T$-contractions.
- `IsTContractive.continuous_of_seqCompactSpace`,
  `IsTContractive.existsUnique_fixedPt_of_compactSpace`,
  `IsTContractive.fixedPoint`, `IsTContractive.tendsto_iterate_of_compactSpace`:
  automatic continuity, fixed points, and orbit convergence for $T$-contractive mappings.
- `Function.existsUnique_isFixedPt_of_iterate`, `Function.tendsto_iterate_of_iterate`,
  `IsTContractionWith.existsUnique_fixedPt_of_iterate`,
  `IsTContractive.existsUnique_fixedPt_of_iterate_of_compactSpace`, `isTContractionWith_id_half`,
  `not_isTContraction_id`, `tContractionWitnessT`, `tContractionWitnessS`,
  `exists_nontrivial_isTContraction`, `exists_not_isTContraction`: iterate lifting and witnesses.

## References

* A. Beiranvand, S. Moradi, M. Omid, H. Pazandeh, *Two Fixed-Point Theorems For Special
  Mappings*, arXiv:0903.1504 (2009) (source licensed under CC BY 3.0).
-/

@[expose] public section

section SequentialConvergence

open Filter Set
open scoped Topology

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $T : X \to Y$ is *sequentially convergent* if every sequence $(y_n)$ in $X$ with
$(T(y_n))$ convergent in $Y$ converges in $X$. -/
def IsSequentiallyConvergent (T : X → Y) : Prop :=
  ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) → ∃ w : X, Tendsto y atTop (𝓝 w)

/-- Explicit unfolding characterization of `IsSequentiallyConvergent T`. -/
lemma isSequentiallyConvergent_def (T : X → Y) : IsSequentiallyConvergent T ↔
    ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) →
      ∃ w : X, Tendsto y atTop (𝓝 w) := Iff.rfl

/-- Characterization of `IsSequentiallyConvergent T`. -/
@[grind =]
lemma isSequentiallyConvergent_iff {T : X → Y} : IsSequentiallyConvergent T ↔
    ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) →
      ∃ w : X, Tendsto y atTop (𝓝 w) := Iff.rfl

/-- A map $T : X \to Y$ is *subsequentially convergent* if every sequence $(y_n)$ in $X$ with
$(T(y_n))$ convergent in $Y$ admits a convergent subsequence in $X$. -/
def IsSubsequentiallyConvergent (T : X → Y) : Prop :=
  ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) →
    ∃ (w : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 w)

/-- Explicit unfolding characterization of `IsSubsequentiallyConvergent T`. -/
lemma isSubsequentiallyConvergent_def (T : X → Y) : IsSubsequentiallyConvergent T ↔
    ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) →
      ∃ (w : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 w) := Iff.rfl

/-- Characterization of `IsSubsequentiallyConvergent T`. -/
@[grind =]
lemma isSubsequentiallyConvergent_iff {T : X → Y} : IsSubsequentiallyConvergent T ↔
    ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) →
      ∃ (w : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 w) := Iff.rfl

/-- Applying sequential convergence of $T$ to a sequence whose $T$-images converge. -/
theorem IsSequentiallyConvergent.tendsto {T : X → Y} (hT : IsSequentiallyConvergent T)
    {y : ℕ → X} {z : Y} (hy : Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) :
    ∃ w : X, Tendsto y atTop (𝓝 w) := hT y ⟨z, hy⟩

/-- Applying subsequential convergence of $T$ to a sequence whose $T$-images converge. -/
theorem IsSubsequentiallyConvergent.tendsto_subseq {T : X → Y} (hT : IsSubsequentiallyConvergent T)
    {y : ℕ → X} {z : Y} (hy : Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) :
    ∃ (w : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 w) := hT y ⟨z, hy⟩

/-- Every sequentially convergent map is subsequentially convergent. -/
theorem IsSequentiallyConvergent.isSubsequentiallyConvergent {T : X → Y}
    (hT : IsSequentiallyConvergent T) : IsSubsequentiallyConvergent T := fun y hy ↦
  let ⟨w, hw⟩ := hT y hy; ⟨w, id, strictMono_id, hw⟩

end Definitions

/-- The identity map on any topological space is sequentially convergent. -/
@[simp] theorem isSequentiallyConvergent_id {X : Type*} [TopologicalSpace X] :
    IsSequentiallyConvergent (id : X → X) := fun _ ⟨z, hz⟩ ↦ ⟨z, hz⟩

/-- The identity map on any topological space is subsequentially convergent. -/
@[simp] theorem isSubsequentiallyConvergent_id {X : Type*} [TopologicalSpace X] :
    IsSubsequentiallyConvergent (id : X → X) :=
  isSequentiallyConvergent_id.isSubsequentiallyConvergent

section Composition

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T₁ : Y → Z} {T₂ : X → Y}

/-- Composition of sequentially convergent maps is sequentially convergent. -/
theorem IsSequentiallyConvergent.comp (h₁ : IsSequentiallyConvergent T₁)
    (h₂ : IsSequentiallyConvergent T₂) : IsSequentiallyConvergent (T₁ ∘ T₂) := fun y ⟨z, hz⟩ ↦
  let ⟨w', hw'⟩ := h₁ (T₂ ∘ y) ⟨z, hz⟩; h₂ y ⟨w', hw'⟩

/-- Composition of subsequentially convergent maps is subsequentially convergent. -/
theorem IsSubsequentiallyConvergent.comp (h₁ : IsSubsequentiallyConvergent T₁)
    (h₂ : IsSubsequentiallyConvergent T₂) : IsSubsequentiallyConvergent (T₁ ∘ T₂) := fun y ⟨z, hz⟩ ↦
  let ⟨w', φ, hφ, hφ_lim⟩ := h₁ (T₂ ∘ y) ⟨z, hz⟩
  let ⟨w, ψ, hψ, hψ_lim⟩ := h₂ (y ∘ φ) ⟨w', hφ_lim⟩
  ⟨w, φ ∘ ψ, hφ.comp hψ, hψ_lim⟩

/-- Left composition of a subsequentially convergent map with a sequentially convergent map. -/
theorem IsSubsequentiallyConvergent.comp_left (h₂ : IsSubsequentiallyConvergent T₂)
    (h₁ : IsSequentiallyConvergent T₁) : IsSubsequentiallyConvergent (T₁ ∘ T₂) :=
  h₁.isSubsequentiallyConvergent.comp h₂

/-- Right composition of a subsequentially convergent map with a sequentially convergent map. -/
theorem IsSubsequentiallyConvergent.comp_right (h₁ : IsSubsequentiallyConvergent T₁)
    (h₂ : IsSequentiallyConvergent T₂) : IsSubsequentiallyConvergent (T₁ ∘ T₂) :=
  h₁.comp h₂.isSubsequentiallyConvergent

end Composition

/-- Every map out of a sequentially compact space is subsequentially convergent. -/
theorem isSubsequentiallyConvergent_of_seqCompactSpace {X Y : Type*} [TopologicalSpace X]
    [SeqCompactSpace X] [TopologicalSpace Y] (T : X → Y) : IsSubsequentiallyConvergent T :=
  fun y _ ↦ SeqCompactSpace.tendsto_subseq y

/-- Every continuous injective map from a sequentially compact space into a Hausdorff space is
sequentially convergent. -/
theorem isSequentiallyConvergent_of_continuous_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeqCompactSpace X] [T2Space Y] {T : X → Y} (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) : IsSequentiallyConvergent T := by
  intro y ⟨z, hz⟩
  obtain ⟨w, χ, hχ, hχ_lim⟩ := SeqCompactSpace.tendsto_subseq y
  have hTw : T w = z :=
    tendsto_nhds_unique ((hT_cont.tendsto w).comp hχ_lim) (hz.comp hχ.tendsto_atTop)
  refine ⟨w, ?_⟩
  by_contra hnot
  rw [(nhds_basis_opens w).tendsto_right_iff] at hnot
  push Not at hnot
  obtain ⟨U, ⟨hwU, hU_open⟩, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hψ_mem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨w', φ, hφ, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq (y ∘ ψ)
  have hw'_mem : w' ∈ Uᶜ := hU_open.isClosed_compl.mem_of_tendsto hφ_lim
    (Eventually.of_forall fun k ↦ hψ_mem (φ k))
  have hne : w' ≠ w := fun heq ↦ hw'_mem (heq ▸ hwU)
  have hTw' : T w' = z :=
    tendsto_nhds_unique ((hT_cont.tendsto w').comp hφ_lim) (hz.comp (hψ.comp hφ).tendsto_atTop)
  exact hne (hT_inj (hTw'.trans hTw.symm))

/-- Sharpness witness for injectivity in `isSequentiallyConvergent_of_continuous_injective`: the
constant map $x \mapsto 0$ on `unitInterval` ($[0, 1]$) is continuous yet not sequentially
convergent. -/
theorem not_isSequentiallyConvergent_const_zero_unitInterval :
    ¬ IsSequentiallyConvergent (fun _ : unitInterval ↦ (0 : unitInterval)) := by
  intro h
  let y : ℕ → unitInterval := fun n ↦ if Even n then 0 else 1
  obtain ⟨w, hw⟩ := h y ⟨0, tendsto_const_nhds⟩
  have h0 : Tendsto (fun k : ℕ ↦ y (2 * k)) atTop (𝓝 w) :=
    hw.comp (tendsto_atTop_mono (fun k : ℕ ↦ by dsimp; omega) tendsto_id)
  have h1 : Tendsto (fun k : ℕ ↦ y (2 * k + 1)) atTop (𝓝 w) :=
    hw.comp (tendsto_atTop_mono (fun k : ℕ ↦ by dsimp; omega) tendsto_id)
  have hy0 : (fun k : ℕ ↦ y (2 * k)) = fun _ ↦ (0 : unitInterval) := by ext k; simp [y]
  have hy1 : (fun k : ℕ ↦ y (2 * k + 1)) = fun _ ↦ (1 : unitInterval) := by ext k; simp [y]
  rw [hy0] at h0; rw [hy1] at h1
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds h0).trans
    (tendsto_nhds_unique tendsto_const_nhds h1).symm)

/-- There exists a nontrivial compact metric space admitting a continuous self-map that fails to be
sequentially convergent. -/
theorem exists_continuous_not_isSequentiallyConvergent_compactSpace :
    ∃ (X : Type) (m : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧ ∃ T : X → X,
      @Continuous X X m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace T ∧
      ¬ @IsSequentiallyConvergent X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace T :=
  ⟨unitInterval, inferInstance, inferInstance, inferInstance, fun _ ↦ 0, continuous_const,
    not_isSequentiallyConvergent_const_zero_unitInterval⟩

end SequentialConvergence

section TContractionDefs

open Function
open scoped NNReal

section PseudoMetricDefs

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- A map $S : X \to X$ is a *$T$-contraction with constant $k$* if $0 \le k < 1$ and
$d(T(Sx), T(Sy)) \le k \, d(Tx, Ty)$ for all $x, y \in X$. -/
def IsTContractionWith (k : ℝ) (T : X → Y) (S : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y)

/-- Explicit unfolding characterization of `IsTContractionWith k T S`. -/
lemma isTContractionWith_def (k : ℝ) (T : X → Y) (S : X → X) : IsTContractionWith k T S ↔
    0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y) := Iff.rfl

/-- Characterization of `IsTContractionWith k T S`. -/
@[grind =]
lemma isTContractionWith_iff {k : ℝ} {T : X → Y} {S : X → X} : IsTContractionWith k T S ↔
    0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y) := Iff.rfl

/-- A map $S : X \to X$ is a *$T$-contraction* if `IsTContractionWith k T S` for some $k$. -/
def IsTContraction (T : X → Y) (S : X → X) : Prop := ∃ k : ℝ, IsTContractionWith k T S

/-- Explicit unfolding characterization of `IsTContraction T S`. -/
lemma isTContraction_def (T : X → Y) (S : X → X) :
    IsTContraction T S ↔ ∃ k : ℝ, IsTContractionWith k T S := Iff.rfl

/-- Characterization of `IsTContraction T S`. -/
@[grind =]
lemma isTContraction_iff {T : X → Y} {S : X → X} :
    IsTContraction T S ↔ ∃ k : ℝ, IsTContractionWith k T S := Iff.rfl

/-- A map $S : X \to X$ is *$T$-contractive* if $d(T(Sx), T(Sy)) < d(Tx, Ty)$ whenever
$Tx \ne Ty$. -/
def IsTContractive (T : X → Y) (S : X → X) : Prop :=
  ∀ ⦃x y : X⦄, T x ≠ T y → dist (T (S x)) (T (S y)) < dist (T x) (T y)

/-- Explicit unfolding characterization of `IsTContractive T S`. -/
lemma isTContractive_def (T : X → Y) (S : X → X) :
    IsTContractive T S ↔ ∀ ⦃x y : X⦄, T x ≠ T y → dist (T (S x)) (T (S y)) < dist (T x) (T y) :=
  Iff.rfl

/-- Characterization of `IsTContractive T S`. -/
@[grind =]
lemma isTContractive_iff {T : X → Y} {S : X → X} :
    IsTContractive T S ↔ ∀ ⦃x y : X⦄, T x ≠ T y → dist (T (S x)) (T (S y)) < dist (T x) (T y) :=
  Iff.rfl

end PseudoMetricDefs

namespace IsTContractionWith

variable {X Y : Type*} [PseudoMetricSpace Y] {k : ℝ} {T : X → Y} {S : X → X}

/-- Nonnegativity of the contraction constant $k \ge 0$. -/
theorem nonneg (h : IsTContractionWith k T S) : 0 ≤ k := h.1

/-- Strict sub-unit bound $k < 1$ on the contraction constant. -/
theorem lt_one (h : IsTContractionWith k T S) : k < 1 := h.2.1

/-- Positivity of $1 - k$. -/
theorem one_sub_pos (h : IsTContractionWith k T S) : 0 < 1 - k := sub_pos.mpr h.lt_one

/-- Contractive estimate $d(T(Sx), T(Sy)) \le k \, d(Tx, Ty)$ for all $x, y \in X$. -/
theorem dist_le_mul (h : IsTContractionWith k T S) (x y : X) :
    dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y) := h.2.2 x y

/-- Nonexpansiveness in $T$-distance: $d(T(Sx), T(Sy)) \le d(Tx, Ty)$. -/
theorem dist_le (h : IsTContractionWith k T S) (x y : X) :
    dist (T (S x)) (T (S y)) ≤ dist (T x) (T y) :=
  (h.dist_le_mul x y).trans (mul_le_of_le_one_left dist_nonneg h.lt_one.le)

/-- Forgetting the constant $k$ turns `IsTContractionWith k T S` into `IsTContraction T S`. -/
theorem isTContraction (h : IsTContractionWith k T S) : IsTContraction T S := ⟨k, h⟩

end IsTContractionWith

/-- When $T = \mathrm{id}$, `IsTContractionWith k id S` reduces to the Banach $k$-contraction
inequality on $X$. -/
@[simp] theorem isTContractionWith_id_iff {X : Type*} [PseudoMetricSpace X] {k : ℝ} {S : X → X} :
    IsTContractionWith k (id : X → X) S ↔
      0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * dist x y := Iff.rfl

/-- When $T = \mathrm{id}$, `IsTContraction id S` reduces to existence of $k \in [0, 1)$. -/
@[simp] theorem isTContraction_id_iff {X : Type*} [PseudoMetricSpace X] {S : X → X} :
    IsTContraction (id : X → X) S ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * dist x y := Iff.rfl

/-- When $T = \mathrm{id}$, `IsTContractive id S` reduces to strict contractivity on $X$. -/
@[simp] theorem isTContractive_id_iff {X : Type*} [PseudoMetricSpace X] {S : X → X} :
    IsTContractive (id : X → X) S ↔ ∀ ⦃x y : X⦄, x ≠ y → dist (S x) (S y) < dist x y := Iff.rfl

/-- Allowing $k = 0$ in `IsTContraction` is equivalent to requiring $k \in (0, 1)$. -/
theorem isTContraction_iff_exists_pos {X Y : Type*} [PseudoMetricSpace Y] {T : X → Y}
    {S : X → X} :
    IsTContraction T S ↔
      ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y) := by
  constructor
  · rintro ⟨k, hk0, hk1, hdist⟩
    exact ⟨(k + 1) / 2, by linarith, by linarith, fun x y ↦
      (hdist x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
  · rintro ⟨k, hk0, hk1, hdist⟩; exact ⟨k, hk0.le, hk1, hdist⟩

/-- Every Banach `ContractingWith` map on a metric space is an $\mathrm{id}$-contraction. -/
theorem _root_.ContractingWith.isTContractionWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {S : X → X} (hS : ContractingWith K S) : IsTContractionWith (K : ℝ) (id : X → X) S :=
  ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hS.1, fun x y ↦ hS.toLipschitzWith.dist_le_mul x y⟩

/-- Every Banach `ContractingWith` map on a metric space satisfies `IsTContraction id S`. -/
theorem _root_.ContractingWith.isTContraction {X : Type*} [MetricSpace X] {K : ℝ≥0} {S : X → X}
    (hS : ContractingWith K S) : IsTContraction (id : X → X) S :=
  hS.isTContractionWith.isTContraction

/-- Every $T$-contraction valued in a metric space is $T$-contractive. -/
theorem IsTContractionWith.isTContractive {X Y : Type*} [MetricSpace Y] {k : ℝ} {T : X → Y}
    {S : X → X} (h : IsTContractionWith k T S) : IsTContractive T S := fun x y hxy ↦
  calc dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y) := h.dist_le_mul x y
    _ < 1 * dist (T x) (T y) := mul_lt_mul_of_pos_right h.lt_one (dist_pos.mpr hxy)
    _ = dist (T x) (T y) := one_mul _

/-- Every `IsTContraction` valued in a metric space is `IsTContractive`. -/
theorem IsTContraction.isTContractive {X Y : Type*} [MetricSpace Y] {T : X → Y} {S : X → X}
    (h : IsTContraction T S) : IsTContractive T S := let ⟨_, hk⟩ := h; hk.isTContractive

/-- When $T$ is injective, any $T$-contractive map is nonexpansive in $T$-distance. -/
theorem IsTContractive.dist_le {X Y : Type*} [PseudoMetricSpace Y] {T : X → Y} {S : X → X}
    (h : IsTContractive T S) (hT : Function.Injective T) (x y : X) :
    dist (T (S x)) (T (S y)) ≤ dist (T x) (T y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (h (hT.ne hxy)).le

end TContractionDefs

section TContractionFixedPoint

open Filter Function
open scoped Topology

namespace IsTContractionWith

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace Y] {k : ℝ} {T : X → Y} {S : X → X}

/-- Two-point estimate: $d(Tx_1, Tx_2) \le (d(Tx_1, T(Sx_1)) + d(T(Sx_2), Tx_2)) / (1 - k)$. -/
theorem dist_le_add_div_one_sub (h : IsTContractionWith k T S) (x₁ x₂ : X) :
    dist (T x₁) (T x₂) ≤ (dist (T x₁) (T (S x₁)) + dist (T (S x₂)) (T x₂)) / (1 - k) := by
  rw [le_div_iff₀ h.one_sub_pos]
  have htri := dist_triangle4 (T x₁) (T (S x₁)) (T (S x₂)) (T x₂)
  linarith [h.dist_le_mul x₁ x₂]

/-- Geometric $n$-step estimate: $d(T(S^{[n]} x), T(S^{[n]} y)) \le k^n d(Tx, Ty)$. -/
theorem dist_iterate_le_pow_mul (h : IsTContractionWith k T S) (x y : X) (n : ℕ) :
    dist (T (S^[n] x)) (T (S^[n] y)) ≤ k ^ n * dist (T x) (T y) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ih h.nonneg)

/-- Consecutive step decay: $d(T(S^{[n]} x_0), T(S^{[n+1]} x_0)) \le k^n d(T x_0, T(S x_0))$. -/
theorem dist_iterate_succ_le (h : IsTContractionWith k T S) (x₀ : X) (n : ℕ) :
    dist (T (S^[n] x₀)) (T (S^[n + 1] x₀)) ≤ k ^ n * dist (T x₀) (T (S x₀)) := by
  simpa only [iterate_succ_apply] using h.dist_iterate_le_pow_mul x₀ (S x₀) n

/-- Double-index $T$-distance bound between iterates of $S$. -/
theorem dist_iterate_le_add_pow (h : IsTContractionWith k T S) (x₀ : X) (n m : ℕ) :
    dist (T (S^[n] x₀)) (T (S^[m] x₀)) ≤ (k ^ n + k ^ m) / (1 - k) * dist (T x₀) (T (S x₀)) := by
  have hsn := h.dist_iterate_succ_le x₀ n
  rw [iterate_succ_apply'] at hsn
  have hsm := h.dist_iterate_succ_le x₀ m
  rw [iterate_succ_apply', dist_comm] at hsm
  calc dist (T (S^[n] x₀)) (T (S^[m] x₀))
      ≤ (dist (T (S^[n] x₀)) (T (S (S^[n] x₀))) + dist (T (S (S^[m] x₀))) (T (S^[m] x₀))) /
          (1 - k) := h.dist_le_add_div_one_sub (S^[n] x₀) (S^[m] x₀)
    _ ≤ (k ^ n * dist (T x₀) (T (S x₀)) + k ^ m * dist (T x₀) (T (S x₀))) / (1 - k) :=
        div_le_div_of_nonneg_right (add_le_add hsn hsm) h.one_sub_pos.le
    _ = (k ^ n + k ^ m) / (1 - k) * dist (T x₀) (T (S x₀)) := by ring

/-- The $T$-image orbit $(T(S^{[n]} x_0))_{n \ge 0}$ is Cauchy in $Y$. -/
theorem cauchySeq_comp_iterate (h : IsTContractionWith k T S) (x₀ : X) :
    CauchySeq (fun n ↦ T (S^[n] x₀)) := by
  refine cauchySeq_of_le_geometric k (dist (T x₀) (T (S x₀))) h.lt_one fun n ↦ ?_
  simpa only [iterate_succ_apply', mul_comm] using h.dist_iterate_succ_le x₀ n

end PseudoMetric

section Metric

variable {X Y : Type*} [MetricSpace Y] {k : ℝ} {T : X → Y} {S : X → X}

/-- If $T$ is injective into a metric space, a $T$-contraction admits at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsTContractionWith k T S) (hT_inj : Function.Injective T) {p q : X}
    (hp : IsFixedPt S p) (hq : IsFixedPt S q) : p = q := by
  have hle : dist (T p) (T q) ≤ k * dist (T p) (T q) := by
    calc dist (T p) (T q) = dist (T (S p)) (T (S q)) := by rw [hp.eq, hq.eq]
      _ ≤ k * dist (T p) (T q) := h.dist_le_mul p q
  exact hT_inj (dist_eq_zero.mp (le_antisymm
    (by nlinarith [h.lt_one, dist_nonneg (x := T p) (y := T q)]) dist_nonneg))

/-- The fixed-point set of a $T$-contraction (for injective $T$) is a subsingleton. -/
theorem subsingleton_fixedPoints (h : IsTContractionWith k T S) (hT_inj : Function.Injective T) :
    (fixedPoints S).Subsingleton := fun _ hp _ hq ↦ h.eq_of_isFixedPt hT_inj hp hq

/-- If $T$ is injective, continuous, and sequentially convergent, every Picard orbit converges to
any fixed point $p$ of $S$. -/
theorem tendsto_iterate_of_isFixedPt [TopologicalSpace X] (h : IsTContractionWith k T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_seq : IsSequentiallyConvergent T) {p : X} (hp : IsFixedPt S p) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 p) := by
  have hTlim : Tendsto (fun n ↦ T (S^[n] x₀)) atTop (𝓝 (T p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (g := fun n ↦ k ^ n * dist (T x₀) (T p))
      (fun n ↦ ?_) ?_
    · simpa only [(hp.iterate n).eq] using h.dist_iterate_le_pow_mul x₀ p n
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one).mul_const _
  obtain ⟨w, hw⟩ := hT_seq.tendsto hTlim
  have hTw : T w = T p := tendsto_nhds_unique ((hT_cont.tendsto w).comp hw) hTlim
  exact (hT_inj hTw) ▸ hw

section Complete

variable [TopologicalSpace X] [CompleteSpace Y] [Nonempty X]

/-- **Beiranvand--Moradi--Omid--Pazandeh Fixed-Point Theorem for $T$-Contractions**: let $X$ be a
nonempty topological space, $(Y, d)$ a complete metric space, $T : X \to Y$ injective, continuous,
and subsequentially convergent, and $S : X \to X$ a continuous $T$-contraction. Then $S$ admits a
unique fixed point in $X$. -/
theorem existsUnique_fixedPt (h : IsTContractionWith k T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    ∃! x : X, IsFixedPt S x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_comp_iterate x₀)
  obtain ⟨w, φ, hφ, hφ_lim⟩ := hT_sub.tendsto_subseq hz
  have hTw : T w = z :=
    tendsto_nhds_unique ((hT_cont.tendsto w).comp hφ_lim) (hz.comp hφ.tendsto_atTop)
  have hTSw_lim : Tendsto (fun k ↦ T (S^[φ k + 1] x₀)) atTop (𝓝 (T (S w))) := by
    simpa only [Function.comp_def, iterate_succ_apply'] using
      ((hT_cont.comp hS_cont).tendsto w).comp hφ_lim
  have hTSw : T (S w) = z :=
    tendsto_nhds_unique hTSw_lim (hz.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
  have hfp : IsFixedPt S w := hT_inj (hTSw.trans hTw.symm)
  exact ⟨w, hfp, fun y hy ↦ h.eq_of_isFixedPt hT_inj hy hfp⟩

/-- Distinguished unique fixed point of a continuous $T$-contraction. -/
noncomputable def fixedPoint (h : IsTContractionWith k T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    X := (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose

/-- Explicit definition of `IsTContractionWith.fixedPoint`. -/
lemma fixedPoint_def (h : IsTContractionWith k T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    h.fixedPoint hT_inj hT_cont hT_sub hS_cont =
      (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose := rfl

/-- `IsTContractionWith.fixedPoint` is a fixed point of $S$. -/
theorem isFixedPt_fixedPoint (h : IsTContractionWith k T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    IsFixedPt S (h.fixedPoint hT_inj hT_cont hT_sub hS_cont) :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose_spec.1

/-- Uniqueness characterization of `IsTContractionWith.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsTContractionWith k T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S)
    {q : X} (hq : IsFixedPt S q) : q = h.fixedPoint hT_inj hT_cont hT_sub hS_cont :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose_spec.2 q hq

/-- The fixed-point set of a continuous $T$-contraction is `{h.fixedPoint ...}`. -/
theorem fixedPoints_eq_singleton (h : IsTContractionWith k T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    fixedPoints S = {h.fixedPoint hT_inj hT_cont hT_sub hS_cont} := Set.ext fun _ ↦
  ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hT_inj hT_cont hT_sub hS_cont hq,
    fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint hT_inj hT_cont hT_sub hS_cont⟩

/-- If $T$ is sequentially convergent, every Picard orbit converges to `fixedPoint`. -/
theorem tendsto_iterate_of_isSequentiallyConvergent (h : IsTContractionWith k T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_seq : IsSequentiallyConvergent T) (hS_cont : Continuous S) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop
      (𝓝 (h.fixedPoint hT_inj hT_cont hT_seq.isSubsequentiallyConvergent hS_cont)) :=
  h.tendsto_iterate_of_isFixedPt hT_inj hT_cont hT_seq
    (h.isFixedPt_fixedPoint hT_inj hT_cont hT_seq.isSubsequentiallyConvergent hS_cont) x₀

end Complete

end Metric

end IsTContractionWith

namespace IsTContraction

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace Y] {T : X → Y} {S : X → X}

/-- Nonexpansiveness in $T$-distance for a $T$-contraction. -/
theorem dist_le (h : IsTContraction T S) (x y : X) :
    dist (T (S x)) (T (S y)) ≤ dist (T x) (T y) := let ⟨_, hk⟩ := h; hk.dist_le x y

/-- The $T$-image orbit $(T(S^{[n]} x_0))_{n \ge 0}$ is Cauchy in $Y$. -/
theorem cauchySeq_comp_iterate (h : IsTContraction T S) (x₀ : X) :
    CauchySeq (fun n ↦ T (S^[n] x₀)) := let ⟨_, hk⟩ := h; hk.cauchySeq_comp_iterate x₀

end PseudoMetric

section Metric

variable {X Y : Type*} [MetricSpace Y] {T : X → Y} {S : X → X}

/-- If $T$ is injective into a metric space, a $T$-contraction admits at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsTContraction T S) (hT_inj : Function.Injective T) {p q : X}
    (hp : IsFixedPt S p) (hq : IsFixedPt S q) : p = q :=
  let ⟨_, hk⟩ := h; hk.eq_of_isFixedPt hT_inj hp hq

/-- The fixed-point set of a $T$-contraction (for injective $T$) is a subsingleton. -/
theorem subsingleton_fixedPoints (h : IsTContraction T S) (hT_inj : Function.Injective T) :
    (fixedPoints S).Subsingleton := fun _ hp _ hq ↦ h.eq_of_isFixedPt hT_inj hp hq

/-- Orbit convergence to any fixed point when $T$ is sequentially convergent. -/
theorem tendsto_iterate_of_isFixedPt [TopologicalSpace X] (h : IsTContraction T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_seq : IsSequentiallyConvergent T) {p : X} (hp : IsFixedPt S p) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 p) :=
  let ⟨_, hk⟩ := h; hk.tendsto_iterate_of_isFixedPt hT_inj hT_cont hT_seq hp x₀

section Complete

variable [TopologicalSpace X] [CompleteSpace Y] [Nonempty X]

/-- **Beiranvand--Moradi--Omid--Pazandeh Fixed-Point Theorem** (existential constant form). -/
theorem existsUnique_fixedPt (h : IsTContraction T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    ∃! x : X, IsFixedPt S x :=
  let ⟨_, hk⟩ := h; hk.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont

/-- Distinguished unique fixed point of a continuous $T$-contraction. -/
noncomputable def fixedPoint (h : IsTContraction T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    X := (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose

/-- Explicit definition of `IsTContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsTContraction T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    h.fixedPoint hT_inj hT_cont hT_sub hS_cont =
      (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose := rfl

/-- `IsTContraction.fixedPoint` is a fixed point of $S$. -/
theorem isFixedPt_fixedPoint (h : IsTContraction T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    IsFixedPt S (h.fixedPoint hT_inj hT_cont hT_sub hS_cont) :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose_spec.1

/-- Uniqueness characterization of `IsTContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsTContraction T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S)
    {q : X} (hq : IsFixedPt S q) : q = h.fixedPoint hT_inj hT_cont hT_sub hS_cont :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hS_cont).choose_spec.2 q hq

/-- The fixed-point set of a continuous $T$-contraction is `{h.fixedPoint ...}`. -/
theorem fixedPoints_eq_singleton (h : IsTContraction T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) (hS_cont : Continuous S) :
    fixedPoints S = {h.fixedPoint hT_inj hT_cont hT_sub hS_cont} := Set.ext fun _ ↦
  ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hT_inj hT_cont hT_sub hS_cont hq,
    fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint hT_inj hT_cont hT_sub hS_cont⟩

/-- Orbit convergence to `IsTContraction.fixedPoint` when $T$ is sequentially convergent. -/
theorem tendsto_iterate_of_isSequentiallyConvergent (h : IsTContraction T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_seq : IsSequentiallyConvergent T) (hS_cont : Continuous S) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop
      (𝓝 (h.fixedPoint hT_inj hT_cont hT_seq.isSubsequentiallyConvergent hS_cont)) :=
  h.tendsto_iterate_of_isFixedPt hT_inj hT_cont hT_seq
    (h.isFixedPt_fixedPoint hT_inj hT_cont hT_seq.isSubsequentiallyConvergent hS_cont) x₀

end Complete

end Metric

end IsTContraction

end TContractionFixedPoint

section TContractiveFixedPoint

open Filter Function
open scoped Topology

namespace IsTContractive

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace Y] {T : X → Y} {S : X → X}

/-- If $T$ is injective, a $T$-contractive self-map admits at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsTContractive T S) (hT_inj : Function.Injective T) {p q : X}
    (hp : IsFixedPt S p) (hq : IsFixedPt S q) : p = q := by
  by_contra hpq
  have hlt := h (hT_inj.ne hpq)
  rw [hp.eq, hq.eq] at hlt
  exact lt_irrefl _ hlt

/-- If $T$ is injective, the fixed-point set of a $T$-contractive map is a subsingleton. -/
theorem subsingleton_fixedPoints (h : IsTContractive T S) (hT_inj : Function.Injective T) :
    (fixedPoints S).Subsingleton := fun _ hp _ hq ↦ h.eq_of_isFixedPt hT_inj hp hq

private lemma tendsto_of_dist_comp_tendsto_zero [TopologicalSpace X] [SeqCompactSpace X]
    (h : IsTContractive T S) (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    {u : ℕ → X} {x : X} (hdist : Tendsto (fun n ↦ dist (T (u n)) (T x)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  by_contra hnot
  rw [(nhds_basis_opens x).tendsto_right_iff] at hnot
  push Not at hnot
  obtain ⟨U, ⟨hxU, hU_open⟩, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hψ_mem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨w, χ, hχ, hχ_lim⟩ := SeqCompactSpace.tendsto_subseq (u ∘ ψ)
  have hw_mem : w ∈ Uᶜ := hU_open.isClosed_compl.mem_of_tendsto hχ_lim
    (Eventually.of_forall fun k ↦ hψ_mem (χ k))
  have hne : w ≠ x := fun heq ↦ hw_mem (heq ▸ hxU)
  have hlim_dist : Tendsto (fun k ↦ dist (T (u (ψ (χ k)))) (T x)) atTop (𝓝 (dist (T w) (T x))) :=
    ((hT_cont.tendsto w).comp hχ_lim).dist tendsto_const_nhds
  have hzero : dist (T w) (T x) = 0 :=
    tendsto_nhds_unique hlim_dist (hdist.comp (hψ.comp hχ).tendsto_atTop)
  have hlt := h (hT_inj.ne hne)
  linarith [dist_nonneg (x := T (S w)) (y := T (S x))]

/-- Automatic continuity of $T$-contractive mappings on sequentially compact spaces: if $X$ is
sequential and sequentially compact and $T : X \to Y$ is continuous and injective, then $S$ is
continuous. -/
theorem continuous_of_seqCompactSpace [TopologicalSpace X] [SequentialSpace X] [SeqCompactSpace X]
    (h : IsTContractive T S) (hT_inj : Function.Injective T) (hT_cont : Continuous T) :
    Continuous S := by
  refine SeqContinuous.continuous fun u x hu ↦ ?_
  have hTu : Tendsto (fun n ↦ dist (T (u n)) (T x)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hT_cont.tendsto x).comp hu)
  have hTSu : Tendsto (fun n ↦ dist (T (S (u n))) (T (S x))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ h.dist_le hT_inj (u n) x) hTu
  exact h.tendsto_of_dist_comp_tendsto_zero hT_inj hT_cont hTSu

end PseudoMetric

section Compact

variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
  [Nonempty X] [PseudoMetricSpace Y] {T : X → Y} {S : X → X}

/-- **Beiranvand--Moradi--Omid--Pazandeh Fixed-Point Theorem for $T$-Contractive Mappings**: let
$X$ be a nonempty first-countable compact space, $Y$ a pseudometric space, and $T : X \to Y$
continuous and injective. Every $T$-contractive self-map $S : X \to X$ admits a unique fixed
point. -/
theorem existsUnique_fixedPt_of_compactSpace (h : IsTContractive T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T) : ∃! x : X, IsFixedPt S x := by
  have hS_cont : Continuous S := h.continuous_of_seqCompactSpace hT_inj hT_cont
  have hφ_cont : Continuous (fun y : X ↦ dist (T (S y)) (T y)) :=
    (hT_cont.comp hS_cont).dist hT_cont
  obtain ⟨x, _, hx_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hφ_cont.continuousOn
  have hfp : IsFixedPt S x := by
    by_contra hne
    exact not_lt_of_ge (hx_min (Set.mem_univ (S x))) (h (hT_inj.ne hne))
  exact ⟨x, hfp, fun y hy ↦ h.eq_of_isFixedPt hT_inj hy hfp⟩

/-- Distinguished unique fixed point of a $T$-contractive map on a compact space. -/
noncomputable def fixedPoint (h : IsTContractive T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T) : X :=
  (h.existsUnique_fixedPt_of_compactSpace hT_inj hT_cont).choose

/-- Explicit definition of `IsTContractive.fixedPoint`. -/
lemma fixedPoint_def (h : IsTContractive T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) :
    h.fixedPoint hT_inj hT_cont =
      (h.existsUnique_fixedPt_of_compactSpace hT_inj hT_cont).choose := rfl

/-- `IsTContractive.fixedPoint` is a fixed point of $S$. -/
theorem isFixedPt_fixedPoint (h : IsTContractive T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T) :
    IsFixedPt S (h.fixedPoint hT_inj hT_cont) :=
  (h.existsUnique_fixedPt_of_compactSpace hT_inj hT_cont).choose_spec.1

/-- Uniqueness characterization of `IsTContractive.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsTContractive T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T) {q : X} (hq : IsFixedPt S q) :
    q = h.fixedPoint hT_inj hT_cont :=
  (h.existsUnique_fixedPt_of_compactSpace hT_inj hT_cont).choose_spec.2 q hq

/-- The fixed-point set of a $T$-contractive map on a compact space is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsTContractive T S)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T) :
    fixedPoints S = {h.fixedPoint hT_inj hT_cont} := Set.ext fun _ ↦
  ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hT_inj hT_cont hq,
    fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint hT_inj hT_cont⟩

/-- Every Picard orbit of a $T$-contractive map on a nonempty first-countable compact space
converges to `IsTContractive.fixedPoint`. -/
theorem tendsto_iterate_of_compactSpace (h : IsTContractive T S) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 (h.fixedPoint hT_inj hT_cont)) := by
  let x := h.fixedPoint hT_inj hT_cont
  have hx : IsFixedPt S x := h.isFixedPt_fixedPoint hT_inj hT_cont
  have hS_cont : Continuous S := h.continuous_of_seqCompactSpace hT_inj hT_cont
  let a : ℕ → ℝ := fun n ↦ dist (T (S^[n] x₀)) (T x)
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    simpa only [a, iterate_succ_apply', hx.eq] using h.dist_le hT_inj (S^[n] x₀) x
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n, a n)) :=
    tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  obtain ⟨w, φ, hφ, hw⟩ := CompactSpace.tendsto_subseq (fun n ↦ S^[n] x₀)
  have hsub0 : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (dist (T w) (T x))) :=
    ((hT_cont.tendsto w).comp hw).dist tendsto_const_nhds
  have hsub1 : Tendsto (fun k ↦ a (φ k + 1)) atTop (𝓝 (dist (T (S w)) (T x))) := by
    have hTSw : Tendsto (fun k ↦ T (S (S^[φ k] x₀))) atTop (𝓝 (T (S w))) :=
      ((hT_cont.comp hS_cont).tendsto w).comp hw
    simpa only [a, iterate_succ_apply'] using hTSw.dist tendsto_const_nhds
  have hL0 : dist (T w) (T x) = ⨅ n, a n :=
    tendsto_nhds_unique hsub0 (ha_lim.comp hφ.tendsto_atTop)
  have hL1 : dist (T (S w)) (T x) = ⨅ n, a n :=
    tendsto_nhds_unique hsub1 (ha_lim.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
  have hwx : w = x := by
    by_contra hne; have hlt := h (hT_inj.ne hne); rw [hx.eq] at hlt; linarith
  exact h.tendsto_of_dist_comp_tendsto_zero hT_inj hT_cont (by simpa [← hL0, hwx] using ha_lim)

end Compact

end IsTContractive

end TContractiveFixedPoint

section IterateAndWitnesses

open Filter Function
open scoped Topology NNReal

/-- If $S^{[n]}$ has a unique fixed point, then $S$ has the same unique fixed point. -/
theorem Function.existsUnique_isFixedPt_of_iterate {X : Type*} {S : X → X} {n : ℕ}
    (h : ∃! x : X, IsFixedPt (S^[n]) x) : ∃! x : X, IsFixedPt S x := by
  obtain ⟨x, hx, huniq⟩ := h
  have hSx : IsFixedPt (S^[n]) (S x) := by
    rw [IsFixedPt, ← iterate_succ_apply, iterate_succ_apply', hx.eq]
  exact ⟨x, huniq (S x) hSx, fun y hy ↦ huniq y (hy.iterate n)⟩

/-- If $n > 0$ and every orbit of $S^{[n]}$ converges to $x$, every orbit of $S$ converges to $x$.
-/
theorem Function.tendsto_iterate_of_iterate {X : Type*} [TopologicalSpace X] {S : X → X} {n : ℕ}
    (hn : 0 < n) {x : X} (hconv : ∀ y : X, Tendsto (fun k ↦ (S^[n])^[k] y) atTop (𝓝 x))
    (x₀ : X) : Tendsto (fun m ↦ S^[m] x₀) atTop (𝓝 x) := by
  rw [tendsto_atTop']
  intro U hU
  have hrem : ∀ r : Fin n, ∃ K : ℕ, ∀ k ≥ K, (S^[n])^[k] (S^[r.val] x₀) ∈ U := fun r ↦
    (tendsto_atTop'.mp (hconv (S^[r.val] x₀))) U hU
  choose K hK using hrem
  refine ⟨n * Finset.univ.sup K, fun m hm ↦ ?_⟩
  have hdiv : Finset.univ.sup K ≤ m / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by simpa only [Nat.mul_comm] using hm)
  have hmem := hK ⟨m % n, Nat.mod_lt m hn⟩ (m / n)
    ((Finset.le_sup (Finset.mem_univ ⟨m % n, Nat.mod_lt m hn⟩)).trans hdiv)
  rwa [← iterate_mul, ← iterate_add_apply, Nat.div_add_mod] at hmem

/-- Iterate-lifting fixed-point theorem for $T$-contractions. -/
theorem IsTContractionWith.existsUnique_fixedPt_of_iterate {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty X] {n : ℕ} {k : ℝ} {T : X → Y} {S : X → X}
    (h : IsTContractionWith k T (S^[n])) (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_sub : IsSubsequentiallyConvergent T) (hSn_cont : Continuous (S^[n])) :
    ∃! x : X, IsFixedPt S x :=
  Function.existsUnique_isFixedPt_of_iterate (h.existsUnique_fixedPt hT_inj hT_cont hT_sub hSn_cont)

/-- Iterate-lifting fixed-point theorem for `IsTContraction`. -/
theorem IsTContraction.existsUnique_fixedPt_of_iterate {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty X] {n : ℕ} {T : X → Y} {S : X → X}
    (h : IsTContraction T (S^[n])) (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_sub : IsSubsequentiallyConvergent T) (hSn_cont : Continuous (S^[n])) :
    ∃! x : X, IsFixedPt S x :=
  let ⟨_, hk⟩ := h; hk.existsUnique_fixedPt_of_iterate hT_inj hT_cont hT_sub hSn_cont

/-- Iterate-lifting fixed-point theorem for $T$-contractive mappings on compact spaces. -/
theorem IsTContractive.existsUnique_fixedPt_of_iterate_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] {n : ℕ} {T : X → Y} {S : X → X} (h : IsTContractive T (S^[n]))
    (hT_inj : Function.Injective T) (hT_cont : Continuous T) : ∃! x : X, IsFixedPt S x :=
  Function.existsUnique_isFixedPt_of_iterate
    (h.existsUnique_fixedPt_of_compactSpace hT_inj hT_cont)

/-- Positive witness on $\mathbb{R}$: $x \mapsto x / 2$ is an $\mathrm{id}$-contraction ($k = 1/2$).
-/
theorem isTContractionWith_id_half :
    IsTContractionWith (1 / 2) (id : ℝ → ℝ) (fun x : ℝ ↦ x / 2) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [id_eq, Real.dist_eq]
  rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Positive witness on $\mathbb{R}$: $x \mapsto x / 2$ is an $\mathrm{id}$-contraction. -/
theorem isTContraction_id_half : IsTContraction (id : ℝ → ℝ) (fun x : ℝ ↦ x / 2) :=
  isTContractionWith_id_half.isTContraction

/-- Positive witness on $\mathbb{R}$: $x \mapsto x / 2$ is $\mathrm{id}$-contractive. -/
theorem isTContractive_id_half : IsTContractive (id : ℝ → ℝ) (fun x : ℝ ↦ x / 2) :=
  isTContractionWith_id_half.isTContractive

/-- Negative witness on $\mathbb{R}$: $\mathrm{id}$ is not an $\mathrm{id}$-contraction ($k$). -/
theorem not_isTContractionWith_id (k : ℝ) : ¬ IsTContractionWith k (id : ℝ → ℝ) (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt injective_id (isFixedPt_id 0) (isFixedPt_id 1))

/-- Negative witness on $\mathbb{R}$: $\mathrm{id}$ is not an $\mathrm{id}$-contraction. -/
theorem not_isTContraction_id : ¬ IsTContraction (id : ℝ → ℝ) (id : ℝ → ℝ) :=
  fun ⟨k, hk⟩ ↦ not_isTContractionWith_id k hk

/-- Negative witness on $\mathbb{R}$: $\mathrm{id}$ is not $\mathrm{id}$-contractive. -/
theorem not_isTContractive_id : ¬ IsTContractive (id : ℝ → ℝ) (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt injective_id (isFixedPt_id 0) (isFixedPt_id 1))

private lemma continuous_piecewise_linear_zero (a b : ℝ) :
    Continuous (fun x : ℝ ↦ if x ≤ 0 then a * x else b * x) :=
  Continuous.if (fun x hx ↦ by
    change x ∈ frontier (Set.Iic 0) at hx; rw [frontier_Iic] at hx; subst hx; norm_num)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id)

/-- Piecewise linear homeomorphism $T(x) = x$ ($x \le 0$), $4x$ ($x > 0$) on $\mathbb{R}$. -/
noncomputable def tContractionWitnessT (x : ℝ) : ℝ := if x ≤ 0 then x else 4 * x

/-- Explicit unfolding formula for `tContractionWitnessT`. -/
lemma tContractionWitnessT_def :
    tContractionWitnessT = fun x : ℝ ↦ if x ≤ 0 then x else 4 * x := rfl

/-- Evaluation formula for `tContractionWitnessT x`. -/
@[simp, grind =] lemma tContractionWitnessT_apply (x : ℝ) :
    tContractionWitnessT x = if x ≤ 0 then x else 4 * x := rfl

/-- Piecewise linear self-map $S(x) = -x / 8$ ($x \le 0$), $-2x$ ($x > 0$) on $\mathbb{R}$. -/
noncomputable def tContractionWitnessS (x : ℝ) : ℝ := if x ≤ 0 then -x / 8 else -2 * x

/-- Explicit unfolding formula for `tContractionWitnessS`. -/
lemma tContractionWitnessS_def :
    tContractionWitnessS = fun x : ℝ ↦ if x ≤ 0 then -x / 8 else -2 * x := rfl

/-- Evaluation formula for `tContractionWitnessS x`. -/
@[simp, grind =] lemma tContractionWitnessS_apply (x : ℝ) :
    tContractionWitnessS x = if x ≤ 0 then -x / 8 else -2 * x := rfl

private lemma tContractionWitnessT_comp_S (x : ℝ) :
    tContractionWitnessT (tContractionWitnessS x) = -(tContractionWitnessT x) / 2 := by
  rw [tContractionWitnessS_apply, tContractionWitnessT_apply, tContractionWitnessT_apply]
  split_ifs <;> linarith

private lemma tContractionWitnessT_injective : Injective tContractionWitnessT := by
  intro x y hxy; rw [tContractionWitnessT_apply, tContractionWitnessT_apply] at hxy
  split_ifs at hxy <;> linarith

private lemma tContractionWitnessT_continuous : Continuous tContractionWitnessT := by
  simpa only [tContractionWitnessT_def, one_mul] using continuous_piecewise_linear_zero 1 4

private lemma tContractionWitnessS_continuous : Continuous tContractionWitnessS := by
  rw [tContractionWitnessS_def, show (fun x : ℝ ↦ if x ≤ 0 then -x / 8 else -2 * x) =
    fun x : ℝ ↦ if x ≤ 0 then (-1 / 8) * x else (-2) * x by funext x; split_ifs <;> ring]
  exact continuous_piecewise_linear_zero (-1 / 8) (-2)

private lemma tContractionWitnessT_seqConv : IsSequentiallyConvergent tContractionWitnessT := by
  intro y ⟨z, hz⟩
  let invT : ℝ → ℝ := fun u ↦ if u ≤ 0 then 1 * u else (1 / 4) * u
  have hinvT_cont : Continuous invT := continuous_piecewise_linear_zero 1 (1 / 4)
  have hleft : ∀ x : ℝ, invT (tContractionWitnessT x) = x := fun x ↦ by
    change (if tContractionWitnessT x ≤ 0 then 1 * tContractionWitnessT x else
      (1 / 4) * tContractionWitnessT x) = x
    rw [tContractionWitnessT_apply]; split_ifs <;> linarith
  refine ⟨invT z, ?_⟩
  simpa only [Function.comp_def, hleft] using (hinvT_cont.tendsto z).comp hz

/-- `tContractionWitnessS` is a `tContractionWitnessT`-contraction on $\mathbb{R}$ ($k = 1/2$). -/
theorem isTContractionWith_tContractionWitness :
    IsTContractionWith (1 / 2) tContractionWitnessT tContractionWitnessS := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [tContractionWitnessT_comp_S, tContractionWitnessT_comp_S, Real.dist_eq, Real.dist_eq,
    show -(tContractionWitnessT x) / 2 - -(tContractionWitnessT y) / 2 =
      (-1 / 2 : ℝ) * (tContractionWitnessT x - tContractionWitnessT y) by ring,
    abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
  norm_num

/-- `tContractionWitnessS` is not a Banach contraction (`ContractingWith`) on $\mathbb{R}$. -/
theorem not_contractingWith_tContractionWitnessS (K : ℝ≥0) :
    ¬ ContractingWith K tContractionWitnessS := by
  intro hK
  have h10 := hK.dist_le_mul 1 0
  have hKlt : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
  norm_num [tContractionWitnessS_apply, Real.dist_eq] at h10; linarith

/-- Non-vacuity witness: there exists a `Nontrivial` complete metric space with a continuous
injective sequentially convergent map $T$ and a continuous $T$-contraction $S$. -/
theorem exists_nontrivial_isTContraction :
    ∃ (X Y : Type) (mX : MetricSpace X) (mY : MetricSpace Y) (T : X → Y) (S : X → X),
      Nontrivial X ∧ Nontrivial Y ∧ @CompleteSpace X mX.toUniformSpace ∧
        @CompleteSpace Y mY.toUniformSpace ∧ Injective T ∧
        @Continuous X Y mX.toUniformSpace.toTopologicalSpace
          mY.toUniformSpace.toTopologicalSpace T ∧
        @IsSequentiallyConvergent X Y mX.toUniformSpace.toTopologicalSpace
          mY.toUniformSpace.toTopologicalSpace T ∧
        @Continuous X X mX.toUniformSpace.toTopologicalSpace
          mX.toUniformSpace.toTopologicalSpace S ∧
        @IsTContraction X Y mY.toPseudoMetricSpace T S :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, id, fun x ↦ x / 2, inferInstance, inferInstance,
    inferInstance, inferInstance, injective_id, continuous_id, isSequentiallyConvergent_id,
    continuous_id.div_const 2, isTContraction_id_half⟩

/-- Non-tautology witness: there exists a self-mapping on $\mathbb{R}$ that fails to be an
$\mathrm{id}$-contraction. -/
theorem exists_not_isTContraction : ∃ S : ℝ → ℝ, ¬ IsTContraction (id : ℝ → ℝ) S :=
  ⟨id, not_isTContraction_id⟩

/-- Separating witness: there exists a `Nontrivial` complete metric space with a continuous
injective sequentially convergent map $T$ and a continuous $T$-contraction $S$ that is not a
Banach contraction (`ContractingWith`) for any $K \in \mathbb{R}_{\ge 0}$. -/
theorem exists_nontrivial_isTContraction_not_contractingWith :
    ∃ (X : Type) (m : MetricSpace X) (T S : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧ Injective T ∧
        @Continuous X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace T ∧
        @IsSequentiallyConvergent X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace T ∧
        @Continuous X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace S ∧
        @IsTContraction X X m.toPseudoMetricSpace T S ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K S :=
  ⟨ℝ, inferInstance, tContractionWitnessT, tContractionWitnessS, inferInstance, inferInstance,
    tContractionWitnessT_injective, tContractionWitnessT_continuous, tContractionWitnessT_seqConv,
    tContractionWitnessS_continuous, isTContractionWith_tContractionWitness.isTContraction,
    not_contractingWith_tContractionWitnessS⟩

end IterateAndWitnesses
