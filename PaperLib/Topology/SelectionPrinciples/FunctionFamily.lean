module

public import PaperLib.Topology.SelectionPrinciples.Covers
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable Function Families, Zero-Accumulation Properties, and Sublevel Covers

Theory connecting set families $\mathcal{A} \subseteq \mathcal{P}(X)$ to $\mathcal{A}$-measurable
and upper $\mathcal{A}$-semimeasurable real functions, Bukovský's zero-accumulation properties
$(\mathcal{O}_{\mathbf{0}})$, $(\Omega_{\mathbf{0}})$, $(\Gamma_{\mathbf{0}})$, strict absolute
sublevel covers $\mathcal{U}^\varepsilon(F)$, and sharp uniform-or-cover dichotomies.

## Main declarations

- `Topology.HasEmptyAndUniv`, `Topology.openSets`, `Topology.measurableSets`,
  `MeasureTheory.IsSetAlgebra.hasEmptyAndUniv`, `Topology.prodZeroBasicNhds`,
  `Topology.mem_nhds_zero_pi_iff`, `Topology.nonnegFuns`, `Topology.absFunFamily`,
  `Topology.continuousRealFuns`, `Topology.upperSemicontinuousRealFuns`,
  `Topology.nonnegUpperSemicontinuousRealFuns`.
- `Topology.IsOpenRealInterval`, `Topology.IsFamilyMeasurable`, `Topology.familyMeasurableFuns`,
  `Topology.IsUpperFamilySemimeasurable`, `Topology.upperFamilySemimeasurableFuns`,
  `Topology.natCylinderSet`, `Topology.IsNatSeqFamilyMeasurable`, `Topology.realOpenBoxSet`,
  `Topology.IsRealSeqFamilyMeasurable`, `Topology.complIndicatorFun`, and canonical
  `openSets`/`measurableSets` bridges to `Continuous`, `UpperSemicontinuous`, and `Measurable`.
- `Topology.HasOZeroProp`, `Topology.HasOmegaZeroProp`, `Topology.HasGammaZeroProp`,
  `Topology.strictAbsSublevelSet`, `Topology.strictAbsSublevelCover`,
  `Topology.TendstoUniformlyToZero`, uniform-or-cover characterizations, and vanishing-radius
  dichotomies.
-/

public section

namespace Topology

variable {X : Type*}

/-! ### Set-family axioms, product neighborhoods, and function spaces -/

/-- A set family $\mathcal{A} \subseteq \mathcal{P}(X)$ containing both $\emptyset$ and $X$. -/
def HasEmptyAndUniv (𝒜 : Set (Set X)) : Prop := ∅ ∈ 𝒜 ∧ Set.univ ∈ 𝒜

theorem hasEmptyAndUniv_def (𝒜 : Set (Set X)) :
    HasEmptyAndUniv 𝒜 = (∅ ∈ 𝒜 ∧ Set.univ ∈ 𝒜) := by rfl

@[simp, grind =] theorem hasEmptyAndUniv_iff {𝒜 : Set (Set X)} :
    HasEmptyAndUniv 𝒜 ↔ ∅ ∈ 𝒜 ∧ Set.univ ∈ 𝒜 := by rfl

/-- The family of all open subsets of a topological space $X$. -/
def openSets (X : Type*) [TopologicalSpace X] : Set (Set X) := {U | IsOpen U}

theorem openSets_def (X : Type*) [TopologicalSpace X] : openSets X = {U | IsOpen U} := by rfl

@[simp, grind =] theorem mem_openSets_iff [TopologicalSpace X] {U : Set X} :
    U ∈ openSets X ↔ IsOpen U := by rfl

/-- The family of all measurable subsets of a measurable space $X$. -/
def measurableSets (X : Type*) [MeasurableSpace X] : Set (Set X) := {s | MeasurableSet s}

theorem measurableSets_def (X : Type*) [MeasurableSpace X] :
    measurableSets X = {s | MeasurableSet s} := by rfl

@[simp, grind =] theorem mem_measurableSets_iff [MeasurableSpace X] {s : Set X} :
    s ∈ measurableSets X ↔ MeasurableSet s := by rfl

/-- Every set algebra contains `∅` and `Set.univ`. -/
theorem _root_.MeasureTheory.IsSetAlgebra.hasEmptyAndUniv {𝒜 : Set (Set X)}
    (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) : HasEmptyAndUniv 𝒜 := ⟨h𝒜.empty_mem, h𝒜.univ_mem⟩

/-- The measurable subsets of a measurable space form a set algebra. -/
theorem isSetAlgebra_measurableSets (X : Type*) [MeasurableSpace X] :
    MeasureTheory.IsSetAlgebra (measurableSets X) where
  empty_mem := MeasurableSet.empty
  compl_mem _ hs := hs.compl
  union_mem _ _ hs ht := hs.union ht

/-- The open subsets of a topological space contain `∅` and `Set.univ`. -/
theorem hasEmptyAndUniv_openSets (X : Type*) [TopologicalSpace X] :
    HasEmptyAndUniv (openSets X) := ⟨isOpen_empty, isOpen_univ⟩

/-- The measurable subsets of a measurable space contain `∅` and `Set.univ`. -/
theorem hasEmptyAndUniv_measurableSets (X : Type*) [MeasurableSpace X] :
    HasEmptyAndUniv (measurableSets X) := (isSetAlgebra_measurableSets X).hasEmptyAndUniv

/-- Basic product neighborhood $\{h \in \mathbb{R}^X \mid \forall x \in A,\; |h(x)| < \varepsilon\}$
of `0`. -/
def prodZeroBasicNhds (A : Finset X) (ε : ℝ) : Set (X → ℝ) := {h | ∀ x ∈ A, |h x| < ε}

theorem prodZeroBasicNhds_def (A : Finset X) (ε : ℝ) :
    prodZeroBasicNhds A ε = {h | ∀ x ∈ A, |h x| < ε} := by rfl

@[simp, grind =] theorem mem_prodZeroBasicNhds_iff {A : Finset X} {ε : ℝ} {h : X → ℝ} :
    h ∈ prodZeroBasicNhds A ε ↔ ∀ x ∈ A, |h x| < ε := by rfl

/-- For every finite set $A \subseteq X$ and $\varepsilon > 0$, `prodZeroBasicNhds A ε` is a
neighborhood of `0` in `X → ℝ`. -/
theorem prodZeroBasicNhds_mem_nhds (A : Finset X) {ε : ℝ} (hε : 0 < ε) :
    prodZeroBasicNhds A ε ∈ nhds (0 : X → ℝ) := by
  rw [nhds_pi, Filter.mem_pi]
  exact ⟨(A : Set X), A.finite_toSet, fun _ ↦ Metric.ball (0 : ℝ) ε,
    fun _ ↦ Metric.ball_mem_nhds 0 hε, fun h hh x hx ↦ by simpa [Real.dist_eq] using hh x hx⟩

/-- Neighborhoods of `0` in `X → ℝ` are generated by `prodZeroBasicNhds A ε` ($\varepsilon > 0$). -/
theorem mem_nhds_zero_pi_iff {S : Set (X → ℝ)} :
    S ∈ nhds (0 : X → ℝ) ↔ ∃ (A : Finset X) (ε : ℝ), 0 < ε ∧ prodZeroBasicNhds A ε ⊆ S := by
  refine ⟨fun hS ↦ ?_, fun ⟨A, ε, hε, hsub⟩ ↦
    Filter.mem_of_superset (prodZeroBasicNhds_mem_nhds A hε) hsub⟩
  rw [nhds_pi, Filter.mem_pi] at hS
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hS
  choose r hr_pos hr_sub using fun x : X ↦ Metric.mem_nhds_iff.mp (ht x)
  let A : Finset X := hIfin.toFinset
  by_cases hA : A.Nonempty
  · refine ⟨A, A.inf' hA r, (Finset.lt_inf'_iff hA).mpr fun x _ ↦ hr_pos x, fun h hh ↦ hsub ?_⟩
    intro x hxI; have hxA := hIfin.mem_toFinset.mpr hxI
    exact hr_sub x (by simpa [Real.dist_eq] using lt_of_lt_of_le (hh x hxA) (Finset.inf'_le r hxA))
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    refine ⟨∅, 1, zero_lt_one, fun _ _ ↦ hsub fun x hxI ↦ ?_⟩
    exact absurd (hA ▸ hIfin.mem_toFinset.mpr hxI) (Finset.notMem_empty x)

/-- The subfamily $F^+ = \{f \in F \mid \forall x,\; 0 \le f(x)\}$ of non-negative functions. -/
def nonnegFuns (F : Set (X → ℝ)) : Set (X → ℝ) := {f ∈ F | ∀ x, 0 ≤ f x}

theorem nonnegFuns_def (F : Set (X → ℝ)) : nonnegFuns F = {f ∈ F | ∀ x, 0 ≤ f x} := by rfl

@[simp, grind =] theorem mem_nonnegFuns_iff {F : Set (X → ℝ)} {f : X → ℝ} :
    f ∈ nonnegFuns F ↔ f ∈ F ∧ ∀ x, 0 ≤ f x := by rfl

/-- The family $|F| = \{|f| \mid f \in F\}$ of pointwise absolute values. -/
def absFunFamily (F : Set (X → ℝ)) : Set (X → ℝ) := (fun f x ↦ |f x|) '' F

theorem absFunFamily_def (F : Set (X → ℝ)) : absFunFamily F = (fun f x ↦ |f x|) '' F := by rfl

@[simp, grind =] theorem mem_absFunFamily_iff {F : Set (X → ℝ)} {g : X → ℝ} :
    g ∈ absFunFamily F ↔ ∃ f ∈ F, (fun x ↦ |f x|) = g := by rfl

/-- The space $\mathrm{C}_p(X)$ of continuous real functions on $X$. -/
def continuousRealFuns (X : Type*) [TopologicalSpace X] : Set (X → ℝ) := {f | Continuous f}

theorem continuousRealFuns_def (X : Type*) [TopologicalSpace X] :
    continuousRealFuns X = {f | Continuous f} := by rfl

@[simp, grind =] theorem mem_continuousRealFuns_iff [TopologicalSpace X] {f : X → ℝ} :
    f ∈ continuousRealFuns X ↔ Continuous f := by rfl

/-- The space $\mathrm{USC}_p(X)$ of upper semicontinuous real functions on $X$. -/
def upperSemicontinuousRealFuns (X : Type*) [TopologicalSpace X] : Set (X → ℝ) :=
  {f | UpperSemicontinuous f}

theorem upperSemicontinuousRealFuns_def (X : Type*) [TopologicalSpace X] :
    upperSemicontinuousRealFuns X = {f | UpperSemicontinuous f} := by rfl

@[simp, grind =] theorem mem_upperSemicontinuousRealFuns_iff [TopologicalSpace X] {f : X → ℝ} :
    f ∈ upperSemicontinuousRealFuns X ↔ UpperSemicontinuous f := by rfl

/-- The space $\mathrm{USC}_p(X)^+$ of non-negative upper semicontinuous real functions on $X$. -/
def nonnegUpperSemicontinuousRealFuns (X : Type*) [TopologicalSpace X] : Set (X → ℝ) :=
  nonnegFuns (upperSemicontinuousRealFuns X)

theorem nonnegUpperSemicontinuousRealFuns_def (X : Type*) [TopologicalSpace X] :
    nonnegUpperSemicontinuousRealFuns X = nonnegFuns (upperSemicontinuousRealFuns X) := by rfl

@[simp, grind =] theorem mem_nonnegUpperSemicontinuousRealFuns_iff [TopologicalSpace X]
    {f : X → ℝ} :
    f ∈ nonnegUpperSemicontinuousRealFuns X ↔ UpperSemicontinuous f ∧ ∀ x, 0 ≤ f x := by rfl

/-! ### $\mathcal{A}$-measurable and upper $\mathcal{A}$-semimeasurable functions -/

/-- An **open real interval** is $\mathbb{R}$, $(-\infty, b)$, $(a, +\infty)$, or $(a, b)$. -/
def IsOpenRealInterval (I : Set ℝ) : Prop :=
  I = Set.univ ∨ (∃ b : ℝ, I = Set.Iio b) ∨ (∃ a : ℝ, I = Set.Ioi a) ∨ (∃ a b : ℝ, I = Set.Ioo a b)

theorem isOpenRealInterval_def (I : Set ℝ) :
    IsOpenRealInterval I = (I = Set.univ ∨ (∃ b : ℝ, I = Set.Iio b) ∨
      (∃ a : ℝ, I = Set.Ioi a) ∨ (∃ a b : ℝ, I = Set.Ioo a b)) := by rfl

@[simp, grind =] theorem isOpenRealInterval_iff {I : Set ℝ} :
    IsOpenRealInterval I ↔ I = Set.univ ∨ (∃ b : ℝ, I = Set.Iio b) ∨
      (∃ a : ℝ, I = Set.Ioi a) ∨ (∃ a b : ℝ, I = Set.Ioo a b) := by rfl

/-- Every open real interval is open in $\mathbb{R}$. -/
theorem IsOpenRealInterval.isOpen {I : Set ℝ} (h : IsOpenRealInterval I) : IsOpen I := by
  rcases h with rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]

/-- Every open real interval is Borel measurable in $\mathbb{R}$. -/
theorem IsOpenRealInterval.measurableSet {I : Set ℝ} (h : IsOpenRealInterval I) :
    MeasurableSet I := h.isOpen.measurableSet

/-- A function $f : X \to \mathbb{R}$ is **$\mathcal{A}$-measurable** if $f^{-1}(I) \in
\mathcal{A}$ for every open real interval $I$. -/
def IsFamilyMeasurable (𝒜 : Set (Set X)) (f : X → ℝ) : Prop :=
  ∀ I : Set ℝ, IsOpenRealInterval I → f ⁻¹' I ∈ 𝒜

theorem isFamilyMeasurable_def (𝒜 : Set (Set X)) (f : X → ℝ) :
    IsFamilyMeasurable 𝒜 f = (∀ I : Set ℝ, IsOpenRealInterval I → f ⁻¹' I ∈ 𝒜) := by rfl

@[simp, grind =] theorem isFamilyMeasurable_iff {𝒜 : Set (Set X)} {f : X → ℝ} :
    IsFamilyMeasurable 𝒜 f ↔ ∀ I : Set ℝ, IsOpenRealInterval I → f ⁻¹' I ∈ 𝒜 := by rfl

/-- The family $\mathrm{M}_p(X, \mathcal{A})$ of $\mathcal{A}$-measurable real functions. -/
def familyMeasurableFuns (𝒜 : Set (Set X)) : Set (X → ℝ) := {f | IsFamilyMeasurable 𝒜 f}

theorem familyMeasurableFuns_def (𝒜 : Set (Set X)) :
    familyMeasurableFuns 𝒜 = {f | IsFamilyMeasurable 𝒜 f} := by rfl

@[simp, grind =] theorem mem_familyMeasurableFuns_iff {𝒜 : Set (Set X)} {f : X → ℝ} :
    f ∈ familyMeasurableFuns 𝒜 ↔ IsFamilyMeasurable 𝒜 f := by rfl

/-- A function $f : X \to \mathbb{R}$ is **upper $\mathcal{A}$-semimeasurable** if
$f^{-1}((-\infty, b)) \in \mathcal{A}$ for every $b \in \mathbb{R}$. -/
def IsUpperFamilySemimeasurable (𝒜 : Set (Set X)) (f : X → ℝ) : Prop :=
  ∀ b : ℝ, f ⁻¹' Set.Iio b ∈ 𝒜

theorem isUpperFamilySemimeasurable_def (𝒜 : Set (Set X)) (f : X → ℝ) :
    IsUpperFamilySemimeasurable 𝒜 f = (∀ b : ℝ, f ⁻¹' Set.Iio b ∈ 𝒜) := by rfl

@[simp, grind =] theorem isUpperFamilySemimeasurable_iff {𝒜 : Set (Set X)} {f : X → ℝ} :
    IsUpperFamilySemimeasurable 𝒜 f ↔ ∀ b : ℝ, f ⁻¹' Set.Iio b ∈ 𝒜 := by rfl

/-- Every $\mathcal{A}$-measurable function is upper $\mathcal{A}$-semimeasurable. -/
theorem IsFamilyMeasurable.isUpperFamilySemimeasurable {𝒜 : Set (Set X)} {f : X → ℝ}
    (hf : IsFamilyMeasurable 𝒜 f) : IsUpperFamilySemimeasurable 𝒜 f :=
  fun b ↦ hf (Set.Iio b) (Or.inr (Or.inl ⟨b, rfl⟩))

/-- The family $\mathrm{USM}_p(X, \mathcal{A})$ of upper $\mathcal{A}$-semimeasurable functions. -/
def upperFamilySemimeasurableFuns (𝒜 : Set (Set X)) : Set (X → ℝ) :=
  {f | IsUpperFamilySemimeasurable 𝒜 f}

theorem upperFamilySemimeasurableFuns_def (𝒜 : Set (Set X)) :
    upperFamilySemimeasurableFuns 𝒜 = {f | IsUpperFamilySemimeasurable 𝒜 f} := by rfl

@[simp, grind =] theorem mem_upperFamilySemimeasurableFuns_iff {𝒜 : Set (Set X)} {f : X → ℝ} :
    f ∈ upperFamilySemimeasurableFuns 𝒜 ↔ IsUpperFamilySemimeasurable 𝒜 f := by rfl

/-- The family $\mathrm{USM}_p(X, \mathcal{A})^+$ of non-negative upper
$\mathcal{A}$-semimeasurable functions. -/
def nonnegUpperFamilySemimeasurableFuns (𝒜 : Set (Set X)) : Set (X → ℝ) :=
  nonnegFuns (upperFamilySemimeasurableFuns 𝒜)

theorem nonnegUpperFamilySemimeasurableFuns_def (𝒜 : Set (Set X)) :
    nonnegUpperFamilySemimeasurableFuns 𝒜 = nonnegFuns (upperFamilySemimeasurableFuns 𝒜) := by rfl

@[simp, grind =] theorem mem_nonnegUpperFamilySemimeasurableFuns_iff {𝒜 : Set (Set X)}
    {f : X → ℝ} :
    f ∈ nonnegUpperFamilySemimeasurableFuns 𝒜 ↔
      IsUpperFamilySemimeasurable 𝒜 f ∧ ∀ x, 0 ≤ f x := by rfl

/-- Basic cylinder $\{\alpha \in \mathbb{N}^{\mathbb{N}} \mid \forall k \in A,\;
\alpha(k) = \beta(k)\}$. -/
def natCylinderSet (A : Finset ℕ) (β : ℕ → ℕ) : Set (ℕ → ℕ) := {α | ∀ k ∈ A, α k = β k}

theorem natCylinderSet_def (A : Finset ℕ) (β : ℕ → ℕ) :
    natCylinderSet A β = {α | ∀ k ∈ A, α k = β k} := by rfl

@[simp, grind =] theorem mem_natCylinderSet_iff {A : Finset ℕ} {β α : ℕ → ℕ} :
    α ∈ natCylinderSet A β ↔ ∀ k ∈ A, α k = β k := by rfl

/-- $\mathcal{A}$-measurability of a map $f : X \to \mathbb{N}^{\mathbb{N}}$. -/
def IsNatSeqFamilyMeasurable (𝒜 : Set (Set X)) (f : X → ℕ → ℕ) : Prop :=
  ∀ (A : Finset ℕ) (β : ℕ → ℕ), f ⁻¹' natCylinderSet A β ∈ 𝒜

theorem isNatSeqFamilyMeasurable_def (𝒜 : Set (Set X)) (f : X → ℕ → ℕ) :
    IsNatSeqFamilyMeasurable 𝒜 f =
      (∀ (A : Finset ℕ) (β : ℕ → ℕ), f ⁻¹' natCylinderSet A β ∈ 𝒜) := by rfl

@[simp, grind =] theorem isNatSeqFamilyMeasurable_iff {𝒜 : Set (Set X)} {f : X → ℕ → ℕ} :
    IsNatSeqFamilyMeasurable 𝒜 f ↔
      ∀ (A : Finset ℕ) (β : ℕ → ℕ), f ⁻¹' natCylinderSet A β ∈ 𝒜 := by rfl

/-- Basic box $\{\alpha \in \mathbb{R}^{\mathbb{N}} \mid \forall k \in A,\; \alpha(k) \in U_k\}$. -/
def realOpenBoxSet (A : Finset ℕ) (U : ℕ → Set ℝ) : Set (ℕ → ℝ) := {α | ∀ k ∈ A, α k ∈ U k}

theorem realOpenBoxSet_def (A : Finset ℕ) (U : ℕ → Set ℝ) :
    realOpenBoxSet A U = {α | ∀ k ∈ A, α k ∈ U k} := by rfl

@[simp, grind =] theorem mem_realOpenBoxSet_iff {A : Finset ℕ} {U : ℕ → Set ℝ} {α : ℕ → ℝ} :
    α ∈ realOpenBoxSet A U ↔ ∀ k ∈ A, α k ∈ U k := by rfl

/-- $\mathcal{A}$-measurability of a map $f : X \to \mathbb{R}^{\mathbb{N}}$. -/
def IsRealSeqFamilyMeasurable (𝒜 : Set (Set X)) (f : X → ℕ → ℝ) : Prop :=
  ∀ (A : Finset ℕ) (U : ℕ → Set ℝ),
    (∀ k ∈ A, IsOpenRealInterval (U k)) → f ⁻¹' realOpenBoxSet A U ∈ 𝒜

theorem isRealSeqFamilyMeasurable_def (𝒜 : Set (Set X)) (f : X → ℕ → ℝ) :
    IsRealSeqFamilyMeasurable 𝒜 f =
      (∀ (A : Finset ℕ) (U : ℕ → Set ℝ),
        (∀ k ∈ A, IsOpenRealInterval (U k)) → f ⁻¹' realOpenBoxSet A U ∈ 𝒜) := by rfl

@[simp, grind =] theorem isRealSeqFamilyMeasurable_iff {𝒜 : Set (Set X)} {f : X → ℕ → ℝ} :
    IsRealSeqFamilyMeasurable 𝒜 f ↔
      ∀ (A : Finset ℕ) (U : ℕ → Set ℝ),
        (∀ k ∈ A, IsOpenRealInterval (U k)) → f ⁻¹' realOpenBoxSet A U ∈ 𝒜 := by rfl

/-! ### Canonical bridges to continuity, semicontinuity, and measurability -/

private lemma preimage_natCylinderSet_eq (f : X → ℕ → ℕ) (A : Finset ℕ) (β : ℕ → ℕ) :
    f ⁻¹' natCylinderSet A β = ⋂ k ∈ A, (fun x ↦ f x k) ⁻¹' {β k} := by ext x; simp

private lemma preimage_realOpenBoxSet_eq (f : X → ℕ → ℝ) (A : Finset ℕ) (U : ℕ → Set ℝ) :
    f ⁻¹' realOpenBoxSet A U = ⋂ k ∈ A, (fun x ↦ f x k) ⁻¹' U k := by ext x; simp

/-- `openSets`-measurability of $f : X \to \mathbb{R}$ coincides with continuity. -/
theorem isFamilyMeasurable_openSets_iff [TopologicalSpace X] {f : X → ℝ} :
    IsFamilyMeasurable (openSets X) f ↔ Continuous f := by
  refine ⟨fun hf ↦ continuous_def.mpr fun s hs ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_,
    fun hf I hI ↦ hf.isOpen_preimage I hI.isOpen⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  exact Filter.mem_of_superset
    ((hf _ (Or.inr (Or.inr (Or.inr ⟨f x - ε, f x + ε, rfl⟩)))).mem_nhds
      ⟨by linarith, by linarith⟩) fun y hy ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Upper `openSets`-semimeasurability coincides with upper semicontinuity. -/
theorem isUpperFamilySemimeasurable_openSets_iff [TopologicalSpace X] {f : X → ℝ} :
    IsUpperFamilySemimeasurable (openSets X) f ↔ UpperSemicontinuous f :=
  upperSemicontinuous_iff_isOpen_preimage.symm

/-- $\mathrm{M}_p(X, \mathcal{T}) = \mathrm{C}_p(X)$. -/
theorem familyMeasurableFuns_openSets (X : Type*) [TopologicalSpace X] :
    familyMeasurableFuns (openSets X) = continuousRealFuns X := by
  ext f; exact isFamilyMeasurable_openSets_iff

/-- $\mathrm{USM}_p(X, \mathcal{T}) = \mathrm{USC}_p(X)$. -/
theorem upperFamilySemimeasurableFuns_openSets (X : Type*) [TopologicalSpace X] :
    upperFamilySemimeasurableFuns (openSets X) = upperSemicontinuousRealFuns X := by
  ext f; exact isUpperFamilySemimeasurable_openSets_iff

/-- Upper `measurableSets`-semimeasurability coincides with Borel measurability. -/
theorem isUpperFamilySemimeasurable_measurableSets_iff [MeasurableSpace X] {f : X → ℝ} :
    IsUpperFamilySemimeasurable (measurableSets X) f ↔ Measurable f :=
  ⟨fun hf ↦ measurable_of_Iio hf, fun hf _ ↦ hf measurableSet_Iio⟩

/-- `measurableSets`-measurability coincides with Borel measurability. -/
theorem isFamilyMeasurable_measurableSets_iff [MeasurableSpace X] {f : X → ℝ} :
    IsFamilyMeasurable (measurableSets X) f ↔ Measurable f :=
  ⟨fun hf ↦ isUpperFamilySemimeasurable_measurableSets_iff.mp hf.isUpperFamilySemimeasurable,
    fun hf _ hI ↦ hf hI.measurableSet⟩

/-- `measurableSets`-measurability of $f : X \to \mathbb{N}^{\mathbb{N}}$ is `Measurable f`. -/
theorem isNatSeqFamilyMeasurable_measurableSets_iff [MeasurableSpace X] {f : X → ℕ → ℕ} :
    IsNatSeqFamilyMeasurable (measurableSets X) f ↔ Measurable f := by
  refine ⟨fun hf ↦ measurable_pi_iff.mpr fun k ↦ measurable_to_countable' fun m ↦ ?_,
    fun hf A β ↦ (preimage_natCylinderSet_eq f A β).symm ▸ Finset.measurableSet_biInter A
      fun k _ ↦ (measurable_pi_iff.mp hf k) (measurableSet_singleton (β k))⟩
  have h := hf {k} (fun _ ↦ m); rwa [preimage_natCylinderSet_eq, Finset.set_biInter_singleton] at h

/-- `measurableSets`-measurability of $f : X \to \mathbb{R}^{\mathbb{N}}$ is `Measurable f`. -/
theorem isRealSeqFamilyMeasurable_measurableSets_iff [MeasurableSpace X] {f : X → ℕ → ℝ} :
    IsRealSeqFamilyMeasurable (measurableSets X) f ↔ Measurable f := by
  refine ⟨fun hf ↦ measurable_pi_iff.mpr fun k ↦ measurable_of_Iio fun b ↦ ?_,
    fun hf A U hU ↦ (preimage_realOpenBoxSet_eq f A U).symm ▸ Finset.measurableSet_biInter A
      fun k hk ↦ (measurable_pi_iff.mp hf k) (hU k hk).measurableSet⟩
  have h := hf {k} (fun _ ↦ Set.Iio b) (fun _ _ ↦ Or.inr (Or.inl ⟨b, rfl⟩))
  rwa [preimage_realOpenBoxSet_eq, Finset.set_biInter_singleton] at h

/-- `openSets`-measurability of $f : X \to \mathbb{N}^{\mathbb{N}}$ is `Continuous f`. -/
theorem isNatSeqFamilyMeasurable_openSets_iff [TopologicalSpace X] {f : X → ℕ → ℕ} :
    IsNatSeqFamilyMeasurable (openSets X) f ↔ Continuous f := by
  refine ⟨fun hf ↦ continuous_pi_iff.mpr fun k ↦ continuous_discrete_rng.mpr fun m ↦ ?_,
    fun hf A β ↦ (preimage_natCylinderSet_eq f A β).symm ▸ A.finite_toSet.isOpen_biInter
      fun k _ ↦ (continuous_pi_iff.mp hf k).isOpen_preimage {β k} (isOpen_discrete _)⟩
  have h := hf {k} (fun _ ↦ m); rwa [preimage_natCylinderSet_eq, Finset.set_biInter_singleton] at h

/-- `openSets`-measurability of $f : X \to \mathbb{R}^{\mathbb{N}}$ is `Continuous f`. -/
theorem isRealSeqFamilyMeasurable_openSets_iff [TopologicalSpace X] {f : X → ℕ → ℝ} :
    IsRealSeqFamilyMeasurable (openSets X) f ↔ Continuous f := by
  refine ⟨fun hf ↦ continuous_pi_iff.mpr fun k ↦ isFamilyMeasurable_openSets_iff.mp fun I hI ↦ ?_,
    fun hf A U hU ↦ (preimage_realOpenBoxSet_eq f A U).symm ▸ A.finite_toSet.isOpen_biInter
      fun k hk ↦ (continuous_pi_iff.mp hf k).isOpen_preimage (U k) (hU k hk).isOpen⟩
  have h := hf {k} (fun _ ↦ I) (fun _ _ ↦ hI)
  rwa [preimage_realOpenBoxSet_eq, Finset.set_biInter_singleton] at h

/-! ### Complement indicator functions -/

/-- The complement indicator function $f_U : X \to \mathbb{R}$ taking $0$ on $U$ and $1$ outside. -/
noncomputable def complIndicatorFun (U : Set X) (x : X) : ℝ := by
  classical exact if x ∈ U then 0 else 1

theorem complIndicatorFun_def (U : Set X) (x : X) [Decidable (x ∈ U)] :
    complIndicatorFun U x = if x ∈ U then 0 else 1 := by
  by_cases hx : x ∈ U <;> simp [complIndicatorFun, hx]

@[simp, grind =] theorem complIndicatorFun_apply_of_mem {U : Set X} {x : X} (hx : x ∈ U) :
    complIndicatorFun U x = 0 := by simp [complIndicatorFun, hx]

@[simp, grind =] theorem complIndicatorFun_apply_of_notMem {U : Set X} {x : X} (hx : x ∉ U) :
    complIndicatorFun U x = 1 := by simp [complIndicatorFun, hx]

@[simp, grind =] theorem complIndicatorFun_eq_zero_iff {U : Set X} {x : X} :
    complIndicatorFun U x = 0 ↔ x ∈ U := by by_cases hx : x ∈ U <;> simp [hx]

/-- `complIndicatorFun U` is everywhere non-negative. -/
theorem complIndicatorFun_nonneg (U : Set X) (x : X) : 0 ≤ complIndicatorFun U x := by
  by_cases hx : x ∈ U <;> simp [hx]

/-- The map $U \mapsto f_U$ is injective on $\mathcal{P}(X)$. -/
theorem complIndicatorFun_injective : Function.Injective (complIndicatorFun (X := X)) := by
  intro U V h; ext x
  rw [← complIndicatorFun_eq_zero_iff (U := U), h, complIndicatorFun_eq_zero_iff]

@[simp, grind =] theorem complIndicatorFun_eq_zero_fun_iff {U : Set X} :
    complIndicatorFun U = 0 ↔ U = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun x ↦
    complIndicatorFun_eq_zero_iff.mp (congrFun h x), fun h ↦ ?_⟩
  subst h; ext x; simp

/-- If $\emptyset, X \in \mathcal{A}$ and $U \in \mathcal{A}$, then `complIndicatorFun U` is upper
$\mathcal{A}$-semimeasurable. -/
theorem isUpperFamilySemimeasurable_complIndicatorFun {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : HasEmptyAndUniv 𝒜) (hU : U ∈ 𝒜) :
    IsUpperFamilySemimeasurable 𝒜 (complIndicatorFun U) := fun b ↦ by
  by_cases hb0 : b ≤ 0
  · convert h𝒜.1; exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      not_lt_of_ge (hb0.trans (complIndicatorFun_nonneg U x)) hx
  · push Not at hb0
    by_cases hb1 : b ≤ 1
    · convert hU; ext x; by_cases hx : x ∈ U <;> simp [hx, hb0, hb1]
    · push Not at hb1
      convert h𝒜.2; ext x; by_cases hx : x ∈ U <;> simp [hx, hb0, hb1]

/-- If $\mathcal{A}$ is a set algebra and $U \in \mathcal{A}$, then `complIndicatorFun U` is
$\mathcal{A}$-measurable. -/
theorem isFamilyMeasurable_complIndicatorFun {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) (hU : U ∈ 𝒜) :
    IsFamilyMeasurable 𝒜 (complIndicatorFun U) := fun I _ ↦ by
  by_cases h0 : (0 : ℝ) ∈ I <;> by_cases h1 : (1 : ℝ) ∈ I
  · convert h𝒜.univ_mem; ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]
  · convert hU; ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]
  · convert h𝒜.compl_mem hU; ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]
  · convert h𝒜.empty_mem; ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]

/-- If $U$ is measurable, then `complIndicatorFun U` is measurable. -/
theorem measurable_complIndicatorFun [MeasurableSpace X] {U : Set X} (hU : MeasurableSet U) :
    Measurable (complIndicatorFun U) :=
  isFamilyMeasurable_measurableSets_iff.mp
    (isFamilyMeasurable_complIndicatorFun (isSetAlgebra_measurableSets X) hU)

/-! ### Zero-accumulation properties and strict absolute sublevel covers -/

/-- Property $(\mathcal{O}_{\mathbf{0}})$: $\mathbf{0} \notin F$ and
$0 \in \overline{\{f(x) \mid f \in F\}}$ for every $x \in X$. -/
def HasOZeroProp (F : Set (X → ℝ)) : Prop :=
  (0 : X → ℝ) ∉ F ∧ ∀ x : X, (0 : ℝ) ∈ closure ((fun f : X → ℝ ↦ f x) '' F)

theorem hasOZeroProp_def (F : Set (X → ℝ)) :
    HasOZeroProp F = ((0 : X → ℝ) ∉ F ∧
      ∀ x : X, (0 : ℝ) ∈ closure ((fun f : X → ℝ ↦ f x) '' F)) := by rfl

@[simp, grind =] theorem hasOZeroProp_iff {F : Set (X → ℝ)} :
    HasOZeroProp F ↔ (0 : X → ℝ) ∉ F ∧
      ∀ x : X, (0 : ℝ) ∈ closure ((fun f : X → ℝ ↦ f x) '' F) := by rfl

/-- Property $(\Omega_{\mathbf{0}})$: $\mathbf{0} \notin F$ and $\mathbf{0} \in \overline{F}$. -/
def HasOmegaZeroProp (F : Set (X → ℝ)) : Prop := (0 : X → ℝ) ∉ F ∧ (0 : X → ℝ) ∈ closure F

theorem hasOmegaZeroProp_def (F : Set (X → ℝ)) :
    HasOmegaZeroProp F = ((0 : X → ℝ) ∉ F ∧ (0 : X → ℝ) ∈ closure F) := by rfl

@[simp, grind =] theorem hasOmegaZeroProp_iff {F : Set (X → ℝ)} :
    HasOmegaZeroProp F ↔ (0 : X → ℝ) ∉ F ∧ (0 : X → ℝ) ∈ closure F := by rfl

/-- Property $(\Gamma_{\mathbf{0}})$: $\mathbf{0} \notin F$, $F$ is infinite, and
$\{f \in F \mid |f(x)| \ge \varepsilon\}$ is finite for every $x \in X$ and $\varepsilon > 0$. -/
def HasGammaZeroProp (F : Set (X → ℝ)) : Prop :=
  (0 : X → ℝ) ∉ F ∧ F.Infinite ∧ ∀ (x : X) (ε : ℝ), 0 < ε → {f ∈ F | ε ≤ |f x|}.Finite

theorem hasGammaZeroProp_def (F : Set (X → ℝ)) :
    HasGammaZeroProp F = ((0 : X → ℝ) ∉ F ∧ F.Infinite ∧
      ∀ (x : X) (ε : ℝ), 0 < ε → {f ∈ F | ε ≤ |f x|}.Finite) := by rfl

@[simp, grind =] theorem hasGammaZeroProp_iff {F : Set (X → ℝ)} :
    HasGammaZeroProp F ↔ (0 : X → ℝ) ∉ F ∧ F.Infinite ∧
      ∀ (x : X) (ε : ℝ), 0 < ε → {f ∈ F | ε ≤ |f x|}.Finite := by rfl

/-- Subfamilies of $F$ with $(\mathcal{O}_{\mathbf{0}})$. -/
def oZeroSubfamilies (F : Set (X → ℝ)) : Set (Set (X → ℝ)) := {H | H ⊆ F ∧ HasOZeroProp H}

theorem oZeroSubfamilies_def (F : Set (X → ℝ)) :
    oZeroSubfamilies F = {H | H ⊆ F ∧ HasOZeroProp H} := by rfl

@[simp, grind =] theorem mem_oZeroSubfamilies_iff {F H : Set (X → ℝ)} :
    H ∈ oZeroSubfamilies F ↔ H ⊆ F ∧ HasOZeroProp H := by rfl

/-- Subfamilies of $F$ with $(\Omega_{\mathbf{0}})$. -/
def omegaZeroSubfamilies (F : Set (X → ℝ)) : Set (Set (X → ℝ)) := {H | H ⊆ F ∧ HasOmegaZeroProp H}

theorem omegaZeroSubfamilies_def (F : Set (X → ℝ)) :
    omegaZeroSubfamilies F = {H | H ⊆ F ∧ HasOmegaZeroProp H} := by rfl

@[simp, grind =] theorem mem_omegaZeroSubfamilies_iff {F H : Set (X → ℝ)} :
    H ∈ omegaZeroSubfamilies F ↔ H ⊆ F ∧ HasOmegaZeroProp H := by rfl

/-- Subfamilies of $F$ with $(\Gamma_{\mathbf{0}})$. -/
def gammaZeroSubfamilies (F : Set (X → ℝ)) : Set (Set (X → ℝ)) := {H | H ⊆ F ∧ HasGammaZeroProp H}

theorem gammaZeroSubfamilies_def (F : Set (X → ℝ)) :
    gammaZeroSubfamilies F = {H | H ⊆ F ∧ HasGammaZeroProp H} := by rfl

@[simp, grind =] theorem mem_gammaZeroSubfamilies_iff {F H : Set (X → ℝ)} :
    H ∈ gammaZeroSubfamilies F ↔ H ⊆ F ∧ HasGammaZeroProp H := by rfl

/-- Pointwise $\varepsilon$-characterization of $(\mathcal{O}_{\mathbf{0}})$. -/
theorem hasOZeroProp_iff_forall_pos {F : Set (X → ℝ)} :
    HasOZeroProp F ↔ (0 : X → ℝ) ∉ F ∧ ∀ (x : X) (ε : ℝ), 0 < ε → ∃ f ∈ F, |f x| < ε := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Metric.mem_closure_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨_, ⟨f, hf, rfl⟩, hd⟩ := h ε hε; exact ⟨f, hf, by simpa [Real.dist_eq] using hd⟩
  · obtain ⟨f, hf, hl⟩ := h ε hε; exact ⟨f x, ⟨f, hf, rfl⟩, by simpa [Real.dist_eq] using hl⟩

/-- Product-neighborhood characterization of $(\Omega_{\mathbf{0}})$. -/
theorem hasOmegaZeroProp_iff_forall_finset {F : Set (X → ℝ)} :
    HasOmegaZeroProp F ↔
      (0 : X → ℝ) ∉ F ∧ ∀ (A : Finset X) (ε : ℝ), 0 < ε → ∃ f ∈ F, ∀ x ∈ A, |f x| < ε := by
  refine and_congr_right fun _ ↦ ?_
  rw [mem_closure_iff_nhds]
  refine ⟨fun h A ε hε ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨f, hfS, hfF⟩ := h _ (prodZeroBasicNhds_mem_nhds A hε); exact ⟨f, hfF, hfS⟩
  · obtain ⟨A, ε, hε, hsub⟩ := mem_nhds_zero_pi_iff.mp hS
    obtain ⟨f, hfF, hfA⟩ := h A ε hε; exact ⟨f, hsub hfA, hfF⟩

/-- Every family with $(\Gamma_{\mathbf{0}})$ has $(\Omega_{\mathbf{0}})$. -/
theorem HasGammaZeroProp.hasOmegaZeroProp {F : Set (X → ℝ)} (h : HasGammaZeroProp F) :
    HasOmegaZeroProp F := by
  refine hasOmegaZeroProp_iff_forall_finset.mpr ⟨h.1, fun A ε hε ↦ ?_⟩
  obtain ⟨f, hfF, hfnot⟩ := (h.2.1.sdiff (A.finite_toSet.biUnion fun x _ ↦ h.2.2 x ε hε)).nonempty
  exact ⟨f, hfF, fun x hx ↦ lt_of_not_ge fun hge ↦ hfnot (Set.mem_biUnion hx ⟨hfF, hge⟩)⟩

/-- Every family with $(\Omega_{\mathbf{0}})$ has $(\mathcal{O}_{\mathbf{0}})$. -/
theorem HasOmegaZeroProp.hasOZeroProp {F : Set (X → ℝ)} (h : HasOmegaZeroProp F) :
    HasOZeroProp F := by
  obtain ⟨h0, hall⟩ := hasOmegaZeroProp_iff_forall_finset.mp h
  refine hasOZeroProp_iff_forall_pos.mpr ⟨h0, fun x ε hε ↦ ?_⟩
  obtain ⟨f, hf, hlt⟩ := hall {x} ε hε; exact ⟨f, hf, hlt x (Finset.mem_singleton_self x)⟩

/-- Every family with $(\Omega_{\mathbf{0}})$ is infinite. -/
theorem HasOmegaZeroProp.infinite {F : Set (X → ℝ)} (h : HasOmegaZeroProp F) : F.Infinite :=
  fun hfin ↦ h.1 (hfin.isClosed.closure_eq ▸ h.2)

private lemma zero_notMem_absFunFamily_iff {F : Set (X → ℝ)} :
    (0 : X → ℝ) ∉ absFunFamily F ↔ (0 : X → ℝ) ∉ F := by
  refine ⟨fun h h0 ↦ h ⟨0, h0, by ext x; simp⟩, fun h ⟨f, hf, hEq⟩ ↦ ?_⟩
  have hf0 : f = 0 := by ext x; exact abs_eq_zero.mp (congrFun hEq x)
  exact h (hf0 ▸ hf)

/-- Property $(\mathcal{O}_{\mathbf{0}})$ is invariant under pointwise absolute values. -/
theorem hasOZeroProp_absFunFamily_iff {F : Set (X → ℝ)} :
    HasOZeroProp (absFunFamily F) ↔ HasOZeroProp F := by
  rw [hasOZeroProp_iff_forall_pos, hasOZeroProp_iff_forall_pos, zero_notMem_absFunFamily_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun ⟨_, ⟨f, hf, rfl⟩, hlt⟩ ↦ ⟨f, hf, by simpa [abs_abs] using hlt⟩,
      fun ⟨f, hf, hlt⟩ ↦ ⟨fun y ↦ |f y|, ⟨f, hf, rfl⟩, by simpa [abs_abs] using hlt⟩⟩

/-- Property $(\Omega_{\mathbf{0}})$ is invariant under pointwise absolute values. -/
theorem hasOmegaZeroProp_absFunFamily_iff {F : Set (X → ℝ)} :
    HasOmegaZeroProp (absFunFamily F) ↔ HasOmegaZeroProp F := by
  rw [hasOmegaZeroProp_iff_forall_finset, hasOmegaZeroProp_iff_forall_finset,
    zero_notMem_absFunFamily_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun ⟨_, ⟨f, hf, rfl⟩, hlt⟩ ↦
      ⟨f, hf, fun x hx ↦ by simpa [abs_abs] using hlt x hx⟩, fun ⟨f, hf, hlt⟩ ↦
      ⟨fun y ↦ |f y|, ⟨f, hf, rfl⟩, fun x hx ↦ by simpa [abs_abs] using hlt x hx⟩⟩

/-- If $F$ has $(\Gamma_{\mathbf{0}})$, then $|F|$ has $(\Gamma_{\mathbf{0}})$. -/
theorem HasGammaZeroProp.absFunFamily {F : Set (X → ℝ)} (h : HasGammaZeroProp F) :
    HasGammaZeroProp (Topology.absFunFamily F) := by
  have homega := hasOmegaZeroProp_absFunFamily_iff.mpr h.hasOmegaZeroProp
  refine ⟨homega.1, homega.infinite, fun x ε hε ↦
    ((h.2.2 x ε hε).image (fun f y ↦ |f y|)).subset ?_⟩
  rintro _ ⟨⟨f, hf, rfl⟩, hge⟩; exact ⟨f, ⟨hf, by simpa [abs_abs] using hge⟩, rfl⟩

/-- Sharp characterization of $(\Gamma_{\mathbf{0}})$ via $|F|$: $F$ has $(\Gamma_{\mathbf{0}})$
iff $|F|$ has $(\Gamma_{\mathbf{0}})$ and every fiber of $f \mapsto |f|$ over $|F|$ is finite. -/
theorem hasGammaZeroProp_iff_absFunFamily_and_finite_fibers {F : Set (X → ℝ)} :
    HasGammaZeroProp F ↔
      HasGammaZeroProp (absFunFamily F) ∧
        ∀ g ∈ absFunFamily F, {f ∈ F | (fun x ↦ |f x|) = g}.Finite := by
  refine ⟨fun h ↦ ⟨h.absFunFamily, fun g hg ↦ ?_⟩, fun ⟨habs, hfib⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, g x ≠ 0 := by
      by_contra hall; push Not at hall; exact h.absFunFamily.1 ((funext hall : g = 0) ▸ hg)
    obtain ⟨f₀, _, rfl⟩ := hg
    exact (h.2.2 x |f₀ x| (abs_pos.mpr (abs_ne_zero.mp hx))).subset
      fun f hf ↦ ⟨hf.1, (congrFun hf.2 x).ge⟩
  · refine ⟨zero_notMem_absFunFamily_iff.mp habs.1, fun hfin ↦ habs.2.1 (hfin.image _),
      fun x ε hε ↦ ((habs.2.2 x ε hε).biUnion fun g hg ↦ hfib g hg.1).subset fun f hf ↦ ?_⟩
    exact Set.mem_biUnion ⟨⟨f, hf.1, rfl⟩, by simpa [abs_abs] using hf.2⟩ ⟨hf.1, rfl⟩

/-- The strict absolute sublevel set $U_f^\varepsilon = \{x \in X \mid |f(x)| < \varepsilon\}$. -/
def strictAbsSublevelSet (f : X → ℝ) (ε : ℝ) : Set X := {x | |f x| < ε}

theorem strictAbsSublevelSet_def (f : X → ℝ) (ε : ℝ) :
    strictAbsSublevelSet f ε = {x | |f x| < ε} := by rfl

@[simp, grind =] theorem mem_strictAbsSublevelSet_iff {f : X → ℝ} {ε : ℝ} {x : X} :
    x ∈ strictAbsSublevelSet f ε ↔ |f x| < ε := by rfl

/-- The family $\mathcal{U}^\varepsilon(F) = \{U_f^\varepsilon \mid f \in F\}$. -/
def strictAbsSublevelCover (F : Set (X → ℝ)) (ε : ℝ) : Set (Set X) :=
  (fun f ↦ strictAbsSublevelSet f ε) '' F

theorem strictAbsSublevelCover_def (F : Set (X → ℝ)) (ε : ℝ) :
    strictAbsSublevelCover F ε = (fun f ↦ strictAbsSublevelSet f ε) '' F := by rfl

@[simp, grind =] theorem mem_strictAbsSublevelCover_iff {F : Set (X → ℝ)} {ε : ℝ} {U : Set X} :
    U ∈ strictAbsSublevelCover F ε ↔ ∃ f ∈ F, strictAbsSublevelSet f ε = U := by rfl

/-- Strict absolute sublevel sets are monotone in the radius. -/
theorem strictAbsSublevelSet_mono {f : X → ℝ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    strictAbsSublevelSet f ε₁ ⊆ strictAbsSublevelSet f ε₂ := fun _ hx ↦ lt_of_lt_of_le hx h

/-- If $f$ is $\mathcal{A}$-measurable, then $U_f^\varepsilon \in \mathcal{A}$. -/
theorem strictAbsSublevelSet_mem_of_isFamilyMeasurable {𝒜 : Set (Set X)} {f : X → ℝ}
    (hf : IsFamilyMeasurable 𝒜 f) (ε : ℝ) : strictAbsSublevelSet f ε ∈ 𝒜 := by
  have heq : strictAbsSublevelSet f ε = f ⁻¹' Set.Ioo (-ε) ε := by ext x; simp [abs_lt]
  exact heq ▸ hf (Set.Ioo (-ε) ε) (Or.inr (Or.inr (Or.inr ⟨-ε, ε, rfl⟩)))

/-- If $f$ is non-negative and upper $\mathcal{A}$-semimeasurable, then
$U_f^\varepsilon \in \mathcal{A}$. -/
theorem strictAbsSublevelSet_mem_of_isUpperFamilySemimeasurable_nonneg {𝒜 : Set (Set X)}
    {f : X → ℝ} (hf : IsUpperFamilySemimeasurable 𝒜 f) (hnn : ∀ x, 0 ≤ f x) (ε : ℝ) :
    strictAbsSublevelSet f ε ∈ 𝒜 := by
  have heq : strictAbsSublevelSet f ε = f ⁻¹' Set.Iio ε := by ext x; simp [abs_of_nonneg (hnn x)]
  exact heq ▸ hf ε

/-- For $\varepsilon_1 \le \varepsilon_2$, $\mathcal{U}^{\varepsilon_1}(F)$ refines
$\mathcal{U}^{\varepsilon_2}(F)$. -/
theorem strictAbsSublevelCover_refinement_of_le (F : Set (X → ℝ)) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    IsRefinement (strictAbsSublevelCover F ε₁) (strictAbsSublevelCover F ε₂) := by
  rw [isRefinement_iff]; rintro _ ⟨f, hf, rfl⟩
  exact ⟨strictAbsSublevelSet f ε₂, ⟨f, hf, rfl⟩, strictAbsSublevelSet_mono h⟩

/-- For $0 < \varepsilon \le 1$, $U_{f_U}^\varepsilon = U$. -/
theorem strictAbsSublevelSet_complIndicatorFun (U : Set X) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    strictAbsSublevelSet (complIndicatorFun U) ε = U := by
  ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]

/-- For $0 < \varepsilon \le 1$, `strictAbsSublevelCover (complIndicatorFun '' 𝒰) ε = 𝒰`. -/
theorem strictAbsSublevelCover_image_complIndicatorFun (𝒰 : Set (Set X)) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1) : strictAbsSublevelCover (complIndicatorFun '' 𝒰) ε = 𝒰 := by
  ext U; refine ⟨?_, fun hU ↦ ⟨complIndicatorFun U, ⟨U, hU, rfl⟩,
    strictAbsSublevelSet_complIndicatorFun U h0 h1⟩⟩
  rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩; simpa [strictAbsSublevelSet_complIndicatorFun V h0 h1] using hV

/-! ### Sharp uniform-or-cover characterizations and vanishing-radius dichotomies -/

/-- Uniform convergence of a sequence $u : \mathbb{N} \to (X \to \mathbb{R})$ to `0`. -/
def TendstoUniformlyToZero (u : ℕ → X → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x : X, |u n x| < ε

theorem tendstoUniformlyToZero_def (u : ℕ → X → ℝ) :
    TendstoUniformlyToZero u = (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x : X, |u n x| < ε) := by rfl

@[simp, grind =] theorem tendstoUniformlyToZero_iff {u : ℕ → X → ℝ} :
    TendstoUniformlyToZero u ↔ ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x : X, |u n x| < ε := by rfl

private lemma tendstoUniformlyToZero_of_inv_bound {u : ℕ → X → ℝ}
    (h : ∀ n : ℕ, ∀ x : X, |u n x| < 1 / (n + 1 : ℝ)) : TendstoUniformlyToZero u := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ lt_trans (h n x) ?_⟩
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)) hN

private lemma abs_lt_of_sublevel_eq_univ {f : X → ℝ} {ε : ℝ}
    (hEq : strictAbsSublevelSet f ε = Set.univ) (x : X) : |f x| < ε := by
  have hx : x ∈ strictAbsSublevelSet f ε := by rw [hEq]; trivial
  exact hx

private lemma sublevel_eq_univ_of_le {f : X → ℝ} {ε δ : ℝ} (hεδ : ε ≤ δ)
    (hEq : strictAbsSublevelSet f ε = Set.univ) : strictAbsSublevelSet f δ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ lt_of_lt_of_le (abs_lt_of_sublevel_eq_univ hEq x) hεδ

private lemma univ_notMem_strictAbsSublevelCover_of_le {F : Set (X → ℝ)} {ε δ : ℝ}
    (hεδ : ε ≤ δ) (hδ : Set.univ ∉ strictAbsSublevelCover F δ) :
    Set.univ ∉ strictAbsSublevelCover F ε :=
  fun ⟨f, hf, hEq⟩ ↦ hδ ⟨f, hf, sublevel_eq_univ_of_le hεδ hEq⟩

private lemma exists_uniform_seq_or_univ_notMem_sublevel (F : Set (X → ℝ)) :
    (∃ u : ℕ → X → ℝ, (∀ n, u n ∈ F) ∧ TendstoUniformlyToZero u) ∨
      (∃ δ > 0, ∀ ε, 0 < ε → ε < δ → Set.univ ∉ strictAbsSublevelCover F ε) := by
  by_cases h : ∃ δ > 0, Set.univ ∉ strictAbsSublevelCover F δ
  · obtain ⟨δ, hδ, hnot⟩ := h
    exact Or.inr ⟨δ, hδ, fun ε _ hεδ ↦ univ_notMem_strictAbsSublevelCover_of_le hεδ.le hnot⟩
  · push Not at h
    have hex : ∀ n : ℕ, ∃ f ∈ F, ∀ x : X, |f x| < 1 / (n + 1 : ℝ) := fun n ↦ by
      obtain ⟨f, hf, hEq⟩ := h (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨f, hf, abs_lt_of_sublevel_eq_univ hEq⟩
    choose u huF hubound using hex
    exact Or.inl ⟨u, huF, tendstoUniformlyToZero_of_inv_bound hubound⟩

/-- Sharp characterization of $(\mathcal{O}_{\mathbf{0}})$ when $\mathbf{0} \notin F$. -/
theorem hasOZeroProp_iff_uniform_or_strictAbsSublevelCover {F : Set (X → ℝ)}
    (h0 : (0 : X → ℝ) ∉ F) :
    HasOZeroProp F ↔
      (∃ u : ℕ → X → ℝ, (∀ n, u n ∈ F) ∧ TendstoUniformlyToZero u) ∨
      (∃ δ > 0, ∀ ε, 0 < ε → ε < δ → IsProperCover (strictAbsSublevelCover F ε)) := by
  refine ⟨fun hF ↦ ?_, fun h ↦ hasOZeroProp_iff_forall_pos.mpr ⟨h0, fun x ε hε ↦ ?_⟩⟩
  · rcases exists_uniform_seq_or_univ_notMem_sublevel F with hunif | ⟨δ, hδ, hnot⟩
    · exact Or.inl hunif
    · refine Or.inr ⟨δ, hδ, fun ε hε hεδ ↦
        isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, hnot ε hε hεδ⟩⟩
      obtain ⟨f, hf, hlt⟩ := (hasOZeroProp_iff_forall_pos.mp hF).2 x ε hε
      exact Set.mem_sUnion.mpr ⟨strictAbsSublevelSet f ε, ⟨f, hf, rfl⟩, hlt⟩
  · rcases h with ⟨u, huF, hunif⟩ | ⟨δ, hδ, hcov⟩
    · obtain ⟨n, hn⟩ := (hunif ε hε).exists; exact ⟨u n, huF n, hn x⟩
    · obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := (hcov (min ε (δ / 2)) (lt_min hε (half_pos hδ))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))).exists_mem x
      exact ⟨f, hf, lt_of_lt_of_le hlt (min_le_left _ _)⟩

/-- Sharp characterization of $(\Omega_{\mathbf{0}})$ when $\mathbf{0} \notin F$. -/
theorem hasOmegaZeroProp_iff_uniform_or_strictAbsSublevelCover {F : Set (X → ℝ)}
    (h0 : (0 : X → ℝ) ∉ F) :
    HasOmegaZeroProp F ↔
      (∃ u : ℕ → X → ℝ, (∀ n, u n ∈ F) ∧ TendstoUniformlyToZero u) ∨
      (∃ δ > 0, ∀ ε, 0 < ε → ε < δ → IsOmegaCover (strictAbsSublevelCover F ε)) := by
  refine ⟨fun hF ↦ ?_, fun h ↦ hasOmegaZeroProp_iff_forall_finset.mpr ⟨h0, fun A ε hε ↦ ?_⟩⟩
  · rcases exists_uniform_seq_or_univ_notMem_sublevel F with hunif | ⟨δ, hδ, hnot⟩
    · exact Or.inl hunif
    · refine Or.inr ⟨δ, hδ, fun ε hε hεδ ↦ isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
        ⟨isUnrestrictedOmegaCover_iff.mpr fun A ↦ ?_, hnot ε hε hεδ⟩⟩
      obtain ⟨f, hf, hlt⟩ := (hasOmegaZeroProp_iff_forall_finset.mp hF).2 A ε hε
      exact ⟨strictAbsSublevelSet f ε, ⟨f, hf, rfl⟩, fun x hx ↦ hlt x hx⟩
  · rcases h with ⟨u, huF, hunif⟩ | ⟨δ, hδ, hcov⟩
    · obtain ⟨n, hn⟩ := (hunif ε hε).exists; exact ⟨u n, huF n, fun x _ ↦ hn x⟩
    · obtain ⟨_, ⟨f, hf, rfl⟩, hsub⟩ := (isOmegaCover_iff.mp (hcov (min ε (δ / 2))
        (lt_min hε (half_pos hδ)) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))).2 A
      exact ⟨f, hf, fun x hx ↦ lt_of_lt_of_le (hsub hx) (min_le_left _ _)⟩

private lemma exists_injective_uniform_seq_of_forall_pos {F : Set (X → ℝ)} (h0 : (0 : X → ℝ) ∉ F)
    (hall : ∀ ε > 0, ∃ f ∈ F, ∀ x : X, |f x| < ε) :
    ∃ u : ℕ → X → ℝ, Function.Injective u ∧ (∀ n, u n ∈ F) ∧ TendstoUniformlyToZero u := by
  let P (n : ℕ) (p : (X → ℝ) × ℝ) : Prop :=
    p.1 ∈ F ∧ 0 < p.2 ∧ (∃ x : X, p.2 ≤ |p.1 x|) ∧ ∀ x : X, |p.1 x| < 1 / (n + 1 : ℝ)
  have hmk : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ p : (X → ℝ) × ℝ, P n p ∧ ∀ x : X, |p.1 x| < ε := fun n ε hε ↦ by
    obtain ⟨f, hfF, hflt⟩ := hall (min (1 / (n + 1 : ℝ)) ε) (lt_min (by positivity) hε)
    obtain ⟨x₀, hx₀⟩ : ∃ x : X, f x ≠ 0 := by
      by_contra hnone; push Not at hnone; exact h0 ((funext hnone : f = 0) ▸ hfF)
    exact ⟨(f, |f x₀|), ⟨hfF, abs_pos.mpr hx₀, ⟨x₀, le_rfl⟩,
      fun x ↦ lt_of_lt_of_le (hflt x) (min_le_left _ _)⟩,
      fun x ↦ lt_of_lt_of_le (hflt x) (min_le_right _ _)⟩
  obtain ⟨p₀, hp₀, _⟩ := hmk 0 1 zero_lt_one
  have hstep : ∀ (n : ℕ) (q : {p : (X → ℝ) × ℝ // P n p}),
      ∃ q' : {p : (X → ℝ) × ℝ // P (n + 1) p}, ∀ x : X, |q'.val.1 x| < q.val.2 := fun n q ↦
    let ⟨p', hp', hlt⟩ := hmk (n + 1) q.val.2 q.property.2.1; ⟨⟨p', hp'⟩, hlt⟩
  choose Fstep hFstep using hstep
  let G : (n : ℕ) → {p : (X → ℝ) × ℝ // P n p} := Nat.rec ⟨p₀, hp₀⟩ Fstep
  have hr_anti : ∀ ⦃m n : ℕ⦄, m < n → (G n).val.2 < (G m).val.2 ∧
      ∀ x : X, |(G n).val.1 x| < (G m).val.2 := fun m n hmn ↦ by
    induction hmn with
    | refl =>
      obtain ⟨x, hx⟩ := (G (m + 1)).property.2.2.1
      exact ⟨lt_of_le_of_lt hx (hFstep m (G m) x), hFstep m (G m)⟩
    | @step k _ ih =>
      obtain ⟨x, hx⟩ := (G (k + 1)).property.2.2.1
      exact ⟨lt_trans (lt_of_le_of_lt hx (hFstep k (G k) x)) ih.1,
        fun y ↦ lt_trans (hFstep k (G k) y) ih.1⟩
  have hne : ∀ {a b : ℕ}, a < b → (G a).val.1 ≠ (G b).val.1 := fun {a b} hlt hab ↦ by
    obtain ⟨x, hx⟩ := (G a).property.2.2.1; have hEq : (G a).val.1 x = (G b).val.1 x :=
        congrFun hab x
    exact absurd (hEq.symm ▸ (hr_anti hlt).2 x) (not_lt_of_ge hx)
  refine ⟨fun n ↦ (G n).val.1, fun a b hab ↦ ?_, fun n ↦ (G n).property.1,
    tendstoUniformlyToZero_of_inv_bound fun n ↦ (G n).property.2.2.2⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (hne h)
  · rfl
  · exact absurd hab.symm (hne h)

private lemma finite_sublevel_fiber_of_not_univ {F : Set (X → ℝ)} (hF : HasGammaZeroProp F)
    {ε : ℝ} (hε : 0 < ε) {U : Set X} (hU : U ≠ Set.univ) :
    {g ∈ F | strictAbsSublevelSet g ε = U}.Finite := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ∉ U := by
    by_contra hall; push Not at hall; exact hU (Set.eq_univ_iff_forall.mpr hall)
  exact (hF.2.2 x ε hε).subset fun g hg ↦ ⟨hg.1, le_of_not_gt fun hlt ↦ hx (hg.2 ▸ hlt)⟩

private lemma finite_notMem_sublevelCover {F : Set (X → ℝ)} (hF : HasGammaZeroProp F)
    {ε : ℝ} (hε : 0 < ε) (x : X) : {U ∈ strictAbsSublevelCover F ε | x ∉ U}.Finite := by
  refine ((hF.2.2 x ε hε).image (fun f ↦ strictAbsSublevelSet f ε)).subset ?_
  rintro _ ⟨⟨f, hf, rfl⟩, hx⟩; exact ⟨f, ⟨hf, le_of_not_gt hx⟩, rfl⟩

/-- Forward dichotomy for $(\Gamma_{\mathbf{0}})$: either $F$ contains an injective sequence
converging uniformly to `0`, or for all sufficiently small $\varepsilon > 0$ the cover
$\mathcal{U}^\varepsilon(F)$ is a $\gamma$-cover with finite fibers. -/
theorem HasGammaZeroProp.uniform_or_strictAbsSublevelCover {F : Set (X → ℝ)}
    (hF : HasGammaZeroProp F) :
    (∃ u : ℕ → X → ℝ, Function.Injective u ∧ (∀ n, u n ∈ F) ∧ TendstoUniformlyToZero u) ∨
      (∃ δ > 0, ∀ ε, 0 < ε → ε < δ → IsGammaCover (strictAbsSublevelCover F ε) ∧
        ∀ f ∈ F, {g ∈ F | strictAbsSublevelSet g ε = strictAbsSublevelSet f ε}.Finite) := by
  by_cases h : ∃ δ > 0, Set.univ ∉ strictAbsSublevelCover F δ
  · obtain ⟨δ, hδ, hnot⟩ := h
    refine Or.inr ⟨δ, hδ, fun ε hε hεδ ↦ ?_⟩
    have hnotε := univ_notMem_strictAbsSublevelCover_of_le hεδ.le hnot
    have hfib : ∀ U ∈ strictAbsSublevelCover F ε, {g ∈ F | strictAbsSublevelSet g ε = U}.Finite :=
      fun U hU ↦ finite_sublevel_fiber_of_not_univ hF hε (fun hEq ↦ hnotε (hEq ▸ hU))
    have hinf : (strictAbsSublevelCover F ε).Infinite := fun hfin ↦ hF.2.1 <|
      (hfin.biUnion hfib).subset fun g hg ↦ Set.mem_biUnion ⟨g, hg, rfl⟩ ⟨hg, rfl⟩
    exact ⟨isGammaCover_iff_isUnrestrictedGammaCover.mpr
      ⟨isUnrestrictedGammaCover_iff.mpr ⟨hinf, finite_notMem_sublevelCover hF hε⟩, hnotε⟩,
      fun f hf ↦ hfib _ ⟨f, hf, rfl⟩⟩
  · push Not at h
    exact Or.inl (exists_injective_uniform_seq_of_forall_pos hF.1 fun ε hε ↦
      let ⟨f, hf, hEq⟩ := h ε hε; ⟨f, hf, abs_lt_of_sublevel_eq_univ hEq⟩)

/-- Sharp characterization of $(\Gamma_{\mathbf{0}})$ when $\mathbf{0} \notin F$ via
$\mathcal{U}^\varepsilon(F) \setminus \{X\}$. -/
theorem hasGammaZeroProp_iff_uniform_or_strictAbsSublevelCover_diff_univ {F : Set (X → ℝ)}
    (h0 : (0 : X → ℝ) ∉ F) :
    HasGammaZeroProp F ↔
      (F.Infinite ∧ ∀ ε > 0, {f ∈ F | ∃ x : X, ε ≤ |f x|}.Finite) ∨
      (∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
        IsGammaCover (strictAbsSublevelCover F ε \ {Set.univ}) ∧
          ∀ U ∈ strictAbsSublevelCover F ε \ {Set.univ},
            {f ∈ F | strictAbsSublevelSet f ε = U}.Finite) := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · by_cases hunif : ∀ ε > 0, {f ∈ F | ∃ x : X, ε ≤ |f x|}.Finite
    · exact Or.inl ⟨hF.2.1, hunif⟩
    · push Not at hunif; obtain ⟨δ, hδ, hδinf⟩ := hunif
      refine Or.inr ⟨δ, hδ, fun ε hε hεδ ↦ ?_⟩
      have hfib : ∀ U ∈ strictAbsSublevelCover F ε \ {Set.univ},
          {f ∈ F | strictAbsSublevelSet f ε = U}.Finite :=
        fun U hU ↦ finite_sublevel_fiber_of_not_univ hF hε hU.2
      have hFbad : {f ∈ F | ∃ x : X, ε ≤ |f x|}.Infinite :=
        hδinf.mono fun f (hf : f ∈ {f ∈ F | ∃ x : X, δ ≤ |f x|}) ↦
          ⟨hf.1, let ⟨x, hx⟩ := hf.2; ⟨x, hεδ.le.trans hx⟩⟩
      have hinf : (strictAbsSublevelCover F ε \ {Set.univ}).Infinite := fun hfin ↦ hFbad <|
        (hfin.biUnion hfib).subset fun f ⟨hf, x, hx⟩ ↦ Set.mem_biUnion
          ⟨⟨f, hf, rfl⟩, fun hEq ↦ not_lt_of_ge hx (abs_lt_of_sublevel_eq_univ hEq x)⟩ ⟨hf, rfl⟩
      exact ⟨isGammaCover_iff_isUnrestrictedGammaCover.mpr ⟨isUnrestrictedGammaCover_iff.mpr
        ⟨hinf, fun x ↦ (finite_notMem_sublevelCover hF hε x).subset fun _ hU ↦ ⟨hU.1.1, hU.2⟩⟩,
        fun hu ↦ hu.2 rfl⟩, hfib⟩
  · rintro (⟨hinf, hunif⟩ | ⟨δ, hδ, hcov⟩)
    · exact ⟨h0, hinf, fun x ε hε ↦ (hunif ε hε).subset fun f ⟨hf, hx⟩ ↦ ⟨hf, x, hx⟩⟩
    · refine ⟨h0, fun hfin ↦ (isGammaCover_iff.mp (hcov (δ / 2) (half_pos hδ)
        (half_lt_self hδ)).1).2.1 ((hfin.image _).subset Set.sdiff_subset), fun x ε hε ↦ ?_⟩
      obtain ⟨hgam, hfib⟩ := hcov (min ε (δ / 2)) (lt_min hε (half_pos hδ))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
      refine (((isGammaCover_iff.mp hgam).2.2 x).biUnion fun U hU ↦ hfib U hU.1).subset
        fun f ⟨hf, hfx⟩ ↦ ?_
      have hnotx : x ∉ strictAbsSublevelSet f (min ε (δ / 2)) :=
        not_lt_of_ge ((min_le_left _ _).trans hfx)
      exact Set.mem_biUnion
        ⟨⟨⟨f, hf, rfl⟩, fun hEq ↦ hnotx (abs_lt_of_sublevel_eq_univ hEq x)⟩, hnotx⟩ ⟨hf, rfl⟩

/-- Unconditional sufficiency of uniform family convergence for $(\Gamma_{\mathbf{0}})$ when
$\mathbf{0} \notin F$. -/
theorem hasGammaZeroProp_of_countable_uniform {F : Set (X → ℝ)} (h0 : (0 : X → ℝ) ∉ F)
    (hinf : F.Infinite) (hunif : ∀ ε > 0, {f ∈ F | ∃ x : X, ε ≤ |f x|}.Finite) :
    HasGammaZeroProp F :=
  (hasGammaZeroProp_iff_uniform_or_strictAbsSublevelCover_diff_univ h0).mpr (Or.inl ⟨hinf, hunif⟩)

/-- Unconditional sufficiency of small-radius $\gamma$-covers with finite fibers for
$(\Gamma_{\mathbf{0}})$ when $\mathbf{0} \notin F$. -/
theorem hasGammaZeroProp_of_strictAbsSublevelCover_gamma {F : Set (X → ℝ)} (h0 : (0 : X → ℝ) ∉ F)
    (hgam : ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → IsGammaCover (strictAbsSublevelCover F ε) ∧
      ∀ f ∈ F, {g ∈ F | strictAbsSublevelSet g ε = strictAbsSublevelSet f ε}.Finite) :
    HasGammaZeroProp F := by
  obtain ⟨δ, hδ, hcov⟩ := hgam
  refine (hasGammaZeroProp_iff_uniform_or_strictAbsSublevelCover_diff_univ h0).mpr
    (Or.inr ⟨δ, hδ, fun ε hε hεδ ↦ ?_⟩)
  obtain ⟨hγ, hfib⟩ := hcov ε hε hεδ
  rw [Set.sdiff_singleton_eq_self (isProperCover_iff.mp (isGammaCover_iff.mp hγ).1).2]
  exact ⟨hγ, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hfib f hf⟩

private lemma exists_uniform_subseq_or_forall_not_univ {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    {f : ℕ → X → ℝ} (hnot_univ : ∀ n, strictAbsSublevelSet (f n) (ε n) ≠ Set.univ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyToZero (f ∘ φ)) ∨
      (∃ δ > 0, ∀ n : ℕ, strictAbsSublevelSet (f n) δ ≠ Set.univ) := by
  by_cases h : ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, strictAbsSublevelSet (f n) δ ≠ Set.univ
  · obtain ⟨δ, hδ, N, hN⟩ := h
    let S : Finset ℕ := Finset.range N
    let δ' : ℝ := if hS : S.Nonempty then min δ (S.inf' hS ε) else δ
    have hδ'_pos : 0 < δ' := by
      dsimp only [δ']; split_ifs with hS
      exacts [lt_min hδ ((Finset.lt_inf'_iff hS).mpr fun n _ ↦ hε_pos n), hδ]
    have hδ'_le : δ' ≤ δ := by dsimp only [δ']; split_ifs; exacts [min_le_left _ _, le_rfl]
    refine Or.inr ⟨δ', hδ'_pos, fun n hEq ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact hN n hn (sublevel_eq_univ_of_le hδ'_le hEq)
    · have hnS : n ∈ S := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have hS : S.Nonempty := ⟨n, hnS⟩
      exact hnot_univ n (sublevel_eq_univ_of_le (by
        simp only [δ', hS, ↓reduceDIte]; exact (min_le_right _ _).trans (Finset.inf'_le ε hnS)) hEq)
  · push Not at h
    have hex : ∀ (k m : ℕ), ∃ n ≥ m, ∀ x : X, |f n x| < 1 / (k + 1 : ℝ) := fun k m ↦
      let ⟨n, hnm, hEq⟩ := h (1 / (k + 1 : ℝ)) (by positivity) m
      ⟨n, hnm, abs_lt_of_sublevel_eq_univ hEq⟩
    choose g hg_ge hg_bound using hex
    let φ : ℕ → ℕ := Nat.rec (g 0 0) fun k prev ↦ g (k + 1) (prev + 1)
    refine Or.inl ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hg_ge (k + 1) (φ k + 1)),
      tendstoUniformlyToZero_of_inv_bound fun k ↦ by
        cases k with | zero => exact hg_bound 0 0 | succ k => exact hg_bound (k + 1) (φ k + 1)⟩

private lemma eventually_lt_of_tendsto_zero {ε : ℕ → ℝ}
    (hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop, ε n < η := hε_zero.eventually (isOpen_Iio.mem_nhds hη)

/-- Vanishing-radius dichotomy for large sublevel covers. -/
theorem uniform_subseq_or_isProperCover_of_isLargeCover_sublevel {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0)) {f : ℕ → X → ℝ}
    (hlarge : IsLargeCover (Set.range fun n ↦ strictAbsSublevelSet (f n) (ε n))) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyToZero (f ∘ φ)) ∨
      (∃ δ > 0, ∀ η, 0 < η → η < δ → IsProperCover (strictAbsSublevelCover (Set.range f) η)) := by
  rcases exists_uniform_subseq_or_forall_not_univ hε_pos (fun n hEq ↦
    (isProperCover_iff.mp hlarge.isProperCover).2 ⟨n, hEq⟩) with hunif | ⟨δ, hδ, hδ_not⟩
  · exact Or.inl hunif
  · refine Or.inr ⟨δ, hδ, fun η hη hηδ ↦
      isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun ⟨_, ⟨n, rfl⟩, hEq⟩ ↦
        hδ_not n (sublevel_eq_univ_of_le hηδ.le hEq)⟩⟩
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (eventually_lt_of_tendsto_zero hε_zero hη)
    obtain ⟨_, ⟨⟨n, rfl⟩, hnotℱ⟩, hxU⟩ :=
      (hlarge.diff_finite ((Set.finite_Iio M).image _)).isProperCover.exists_mem x
    exact Set.mem_sUnion.mpr ⟨strictAbsSublevelSet (f n) η, ⟨f n, ⟨n, rfl⟩, rfl⟩,
      strictAbsSublevelSet_mono (hM n (le_of_not_gt fun hlt ↦ hnotℱ ⟨n, hlt, rfl⟩)).le hxU⟩

/-- Vanishing-radius dichotomy for $\omega$-sublevel covers. -/
theorem uniform_subseq_or_isOmegaCover_of_isOmegaCover_sublevel {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0)) {f : ℕ → X → ℝ}
    (homega : IsOmegaCover (Set.range fun n ↦ strictAbsSublevelSet (f n) (ε n))) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyToZero (f ∘ φ)) ∨
      (∃ δ > 0, ∀ η, 0 < η → η < δ → IsOmegaCover (strictAbsSublevelCover (Set.range f) η)) := by
  rcases exists_uniform_subseq_or_forall_not_univ hε_pos (fun n hEq ↦
    (isProperCover_iff.mp (isOmegaCover_iff.mp homega).1).2 ⟨n, hEq⟩) with hunif | ⟨δ, hδ, hδ_not⟩
  · exact Or.inl hunif
  · refine Or.inr ⟨δ, hδ, fun η hη hηδ ↦ isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
      ⟨isUnrestrictedOmegaCover_iff.mpr fun A ↦ ?_, fun ⟨_, ⟨n, rfl⟩, hEq⟩ ↦
        hδ_not n (sublevel_eq_univ_of_le hηδ.le hEq)⟩⟩
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (eventually_lt_of_tendsto_zero hε_zero hη)
    obtain ⟨_, ⟨⟨n, rfl⟩, hnotℱ⟩, hAU⟩ :=
      (isOmegaCover_iff.mp (homega.diff_finite ((Set.finite_Iio M).image _))).2 A
    exact ⟨strictAbsSublevelSet (f n) η, ⟨f n, ⟨n, rfl⟩, rfl⟩,
      hAU.trans (strictAbsSublevelSet_mono (hM n (le_of_not_gt fun hlt ↦ hnotℱ ⟨n, hlt, rfl⟩)).le)⟩

/-- Sharp vanishing-radius dichotomy under pointwise eventual sublevel membership. -/
theorem uniform_subseq_or_isGammaCover_of_eventually_mem_sublevel {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0)) {f : ℕ → X → ℝ}
    (hnot_univ : ∀ n, strictAbsSublevelSet (f n) (ε n) ≠ Set.univ)
    (hevt : ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ strictAbsSublevelSet (f n) (ε n)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyToZero (f ∘ φ)) ∨
      (∃ δ > 0, ∀ η, 0 < η → η < δ → IsGammaCover (strictAbsSublevelCover (Set.range f) η)) := by
  rcases exists_uniform_subseq_or_forall_not_univ hε_pos hnot_univ with hunif | ⟨δ, hδ, hδ_not⟩
  · exact Or.inl hunif
  · refine Or.inr ⟨δ, hδ, fun η hη hηδ ↦ ?_⟩
    have hrng : strictAbsSublevelCover (Set.range f) η =
        Set.range (fun n ↦ strictAbsSublevelSet (f n) η) := by ext U; simp
    rw [hrng]
    exact isGammaCover_range_of_eventually_mem
      (fun n hEq ↦ hδ_not n (sublevel_eq_univ_of_le hηδ.le hEq)) fun x ↦
      ((eventually_lt_of_tendsto_zero hε_zero hη).and (hevt x)).mono fun _ ⟨hεn, hxn⟩ ↦
        strictAbsSublevelSet_mono hεn.le hxn

/-- Sharp vanishing-radius dichotomy for $\gamma$-sublevel covers with finite index fibers. -/
theorem uniform_subseq_or_isGammaCover_of_isGammaCover_sublevel_finite_fibers {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0)) {f : ℕ → X → ℝ}
    (hgam : IsGammaCover (Set.range fun n ↦ strictAbsSublevelSet (f n) (ε n)))
    (hfib : ∀ U ∈ Set.range (fun n ↦ strictAbsSublevelSet (f n) (ε n)),
      {n : ℕ | strictAbsSublevelSet (f n) (ε n) = U}.Finite) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyToZero (f ∘ φ)) ∨
      (∃ δ > 0, ∀ η, 0 < η → η < δ → IsGammaCover (strictAbsSublevelCover (Set.range f) η)) := by
  refine uniform_subseq_or_isGammaCover_of_eventually_mem_sublevel hε_pos hε_zero
    (fun n hEq ↦ (isProperCover_iff.mp (isGammaCover_iff.mp hgam).1).2 ⟨n, hEq⟩) fun x ↦ ?_
  have hfin : {n : ℕ | x ∉ strictAbsSublevelSet (f n) (ε n)}.Finite :=
    (((isGammaCover_iff.mp hgam).2.2 x).biUnion fun U hU ↦ hfib U hU.1).subset
      fun n hn ↦ Set.mem_biUnion ⟨⟨n, rfl⟩, hn⟩ rfl
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  simpa [Set.compl_ofPred] using hfin

/-! ### Non-vacuity and sharpness witnesses on `ℕ` and `ℝ` -/

private lemma hasGammaZeroProp_invConst_range :
    HasGammaZeroProp (Set.range (fun n : ℕ ↦ fun _ : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ))) := by
  let u : ℕ → ℕ → ℝ := fun n _ ↦ 1 / (n + 1 : ℝ)
  have hu_inj : Function.Injective u := fun a b hab ↦ by
    have h1 : (a + 1 : ℝ) = (b + 1 : ℝ) := by simpa [u] using congrArg Inv.inv (congrFun hab 0)
    exact_mod_cast add_right_cancel h1
  refine hasGammaZeroProp_of_countable_uniform
    (fun ⟨n, hn⟩ ↦ absurd (congrFun hn 0) (by positivity))
    (Set.infinite_range_of_injective hu_inj) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ((Set.finite_Iio N).image u).subset fun _ ⟨⟨n, hEq⟩, _, hx⟩ ↦ ?_
  subst hEq; refine ⟨n, Nat.lt_of_not_ge fun hge ↦ not_lt_of_ge hx ?_, rfl⟩
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hge 1)) hN

/-- Non-vacuity witness on $\mathbb{N}$: the constant functions $(n + 1)^{-1}$ satisfy
$(\Gamma_{\mathbf{0}})$. -/
theorem exists_hasGammaZeroProp_nat : ∃ F : Set (ℕ → ℝ), HasGammaZeroProp F :=
  ⟨_, hasGammaZeroProp_invConst_range⟩

/-- Strictness witness on $\mathbb{N}$: complement indicators of finite sets satisfy
$(\Omega_{\mathbf{0}})$ but not $(\Gamma_{\mathbf{0}})$. -/
theorem exists_hasOmegaZeroProp_not_hasGammaZeroProp_nat :
    ∃ F : Set (ℕ → ℝ), HasOmegaZeroProp F ∧ ¬ HasGammaZeroProp F := by
  let F : Set (ℕ → ℝ) := complIndicatorFun '' {s : Set ℕ | s.Finite}
  have h0 : (0 : ℕ → ℝ) ∉ F := fun ⟨U, hU, hEq⟩ ↦
    Set.infinite_univ (complIndicatorFun_eq_zero_fun_iff.mp hEq ▸ hU)
  refine ⟨F, hasOmegaZeroProp_iff_forall_finset.mpr ⟨h0, fun A ε hε ↦
    ⟨complIndicatorFun (A : Set ℕ), ⟨(A : Set ℕ), A.finite_toSet, rfl⟩,
      fun x hx ↦ by simp [hx, hε]⟩⟩, fun hgam ↦ ?_⟩
  have hinj : Function.Injective (fun n : ℕ ↦ complIndicatorFun ({n + 1} : Set ℕ)) :=
    fun a b hab ↦ Nat.succ.inj (Set.singleton_eq_singleton_iff.mp (complIndicatorFun_injective hab))
  exact (Set.infinite_range_of_injective hinj) ((hgam.2.2 0 1 zero_lt_one).subset
    fun _ ⟨n, hEq⟩ ↦ hEq ▸ ⟨⟨{n + 1}, Set.finite_singleton _, rfl⟩, by simp⟩)

/-- Strictness witness on $\mathbb{N}$: complement indicators of singletons satisfy
$(\mathcal{O}_{\mathbf{0}})$ but not $(\Omega_{\mathbf{0}})$, and `∅` fails
$(\mathcal{O}_{\mathbf{0}})$. -/
theorem exists_hasOZeroProp_not_hasOmegaZeroProp_nat :
    (∃ F : Set (ℕ → ℝ), HasOZeroProp F ∧ ¬ HasOmegaZeroProp F) ∧
      (∃ F : Set (ℕ → ℝ), ¬ HasOZeroProp F) := by
  let F : Set (ℕ → ℝ) := Set.range fun n : ℕ ↦ complIndicatorFun ({n} : Set ℕ)
  have h0 : (0 : ℕ → ℝ) ∉ F := fun ⟨n, hEq⟩ ↦ by
    have : n + 1 ∈ ({n} : Set ℕ) := (complIndicatorFun_eq_zero_fun_iff.mp hEq) ▸ Set.mem_univ _
    simp at this
  refine ⟨⟨F, hasOZeroProp_iff_forall_pos.mpr ⟨h0, fun x ε hε ↦
    ⟨complIndicatorFun ({x} : Set ℕ), ⟨x, rfl⟩, by simp [hε]⟩⟩, fun homega ↦ ?_⟩,
    ⟨∅, fun ho ↦ let ⟨_, hf, _⟩ := (hasOZeroProp_iff_forall_pos.mp ho).2 0 1 zero_lt_one; hf⟩⟩
  obtain ⟨_, ⟨n, rfl⟩, hlt⟩ := (hasOmegaZeroProp_iff_forall_finset.mp homega).2 {0, 1} 1 zero_lt_one
  by_cases hn : n = 0
  · subst hn; exact absurd (hlt 1 (by simp)) (by simp)
  · exact absurd (hlt 0 (by simp)) (by simp [Ne.symm hn])

/-- Sharpness witness on $\mathbb{N}$: a family $F$ with $|F|$ satisfying $(\Gamma_{\mathbf{0}})$
while $F$ itself fails $(\Gamma_{\mathbf{0}})$. -/
theorem exists_absFunFamily_hasGammaZeroProp_not_hasGammaZeroProp_nat :
    ∃ F : Set (ℕ → ℝ), HasGammaZeroProp (absFunFamily F) ∧ ¬ HasGammaZeroProp F := by
  let u : ℕ → ℕ → ℝ := fun n _ ↦ 1 / (n + 1 : ℝ)
  let s : ℕ → ℕ → ℝ := fun n x ↦ if x = n then 1 else -1
  let F : Set (ℕ → ℝ) := Set.range u ∪ Set.range s
  have hs_inj : Function.Injective s := fun a b hab ↦ by
    by_contra hne; have hEq : s a a = s b a := congrFun hab a; simp [s, hne] at hEq; norm_num at hEq
  have habs_eq : absFunFamily F = Set.range u := by
    ext g; refine ⟨?_, fun ⟨n, hEq⟩ ↦ ⟨u n, Or.inl ⟨n, rfl⟩,
      hEq ▸ funext fun _ ↦ abs_of_pos (by positivity)⟩⟩
    rintro ⟨_, ⟨n, rfl⟩ | ⟨n, rfl⟩, rfl⟩
    · exact ⟨n, funext fun _ ↦ (abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).symm⟩
    · exact ⟨0, funext fun x ↦ by by_cases hx : x = n <;> simp [s, u, hx]⟩
  refine ⟨F, habs_eq ▸ hasGammaZeroProp_invConst_range, fun hgam ↦
    (Set.infinite_range_of_injective hs_inj) ((hgam.2.2 0 1 zero_lt_one).subset ?_)⟩
  rintro _ ⟨n, rfl⟩; exact ⟨Or.inr ⟨n, rfl⟩, by by_cases h : (0 : ℕ) = n <;> simp [s, h]⟩

/-- Non-vacuity and strictness witness on $\mathbb{R}$: `complIndicatorFun (Set.Iio 0)` is upper
semicontinuous (`openSets`-semimeasurable) but not continuous (`openSets`-measurable). -/
theorem exists_upperSemicontinuous_not_continuous_real :
    ∃ f : ℝ → ℝ, IsUpperFamilySemimeasurable (openSets ℝ) f ∧
      ¬ IsFamilyMeasurable (openSets ℝ) f := by
  refine ⟨complIndicatorFun (Set.Iio (0 : ℝ)),
    isUpperFamilySemimeasurable_complIndicatorFun (hasEmptyAndUniv_openSets ℝ)
      (mem_openSets_iff.mpr isOpen_Iio), fun hmeas ↦ ?_⟩
  have hpre : complIndicatorFun (Set.Iio (0 : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ) = Set.Ici 0 := by
    ext x; by_cases hx : x < 0
    · simp [Set.mem_Iio, hx, not_le.mpr hx]
    · simp [Set.mem_Iio, hx, le_of_not_gt hx]; norm_num
  have hopen : IsOpen (Set.Ici (0 : ℝ)) :=
    hpre ▸ hmeas _ (Or.inr (Or.inr (Or.inl ⟨1 / 2, rfl⟩)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 le_rfl
  have hmem : -(ε / 2) ∈ Set.Ici (0 : ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  linarith [Set.mem_Ici.mp hmem]

end Topology

end
