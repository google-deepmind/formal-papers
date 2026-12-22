module

public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.NovikovSeparation

/-!
# Upper and Lower Semi-Analytic Functions and Parametric Optimization

This module develops the Bertsekas–Shreve calculus of upper and lower semi-analytic functions on
measurable and standard Borel spaces, extended upper semi-analytic functions on product subdomains
$X \times Y \subseteq X \times Z$, and parametric optimization over projection-analytic domains.

## Main declarations

- `PaperLib.MeasureTheory.UpperSemianalytic`, `PaperLib.MeasureTheory.LowerSemianalytic`,
  `PaperLib.MeasureTheory.UpperSemianalyticSubdomain`: semi-analytic and extended semi-analytic
  functions.
- `PaperLib.MeasureTheory.Measurable.upperSemianalytic`,
  `PaperLib.MeasureTheory.Measurable.lowerSemianalytic`,
  `PaperLib.MeasureTheory.upperSemianalytic_real_iff_rat`,
  `PaperLib.MeasureTheory.upperSemianalytic_ereal_iff_real`,
  `PaperLib.MeasureTheory.upperSemianalyticSubdomain_iff_upperSemianalytic`,
  `PaperLib.MeasureTheory.UpperSemianalyticSubdomain.isBorelAnalytic`,
  `PaperLib.MeasureTheory.measurable_real_iff_upperSemianalytic_and_lowerSemianalytic`,
  `PaperLib.MeasureTheory.measurable_ereal_iff_upperSemianalytic_and_lowerSemianalytic`:
  measurability embeddings, threshold equivalences, subdomain compatibility, automatic analyticity
  of $Y$, and Souslin's function measurability criterion.
- `PaperLib.MeasureTheory.UpperSemianalytic.max`,
  `PaperLib.MeasureTheory.UpperSemianalytic.iSup_ereal`,
  `PaperLib.MeasureTheory.UpperSemianalytic.add`,
  `PaperLib.MeasureTheory.UpperSemianalytic.add_ereal`,
  `PaperLib.MeasureTheory.UpperSemianalytic.mul_pos_of_measurable`,
  `PaperLib.MeasureTheory.UpperSemianalytic.div_neg_of_measurable`,
  `PaperLib.MeasureTheory.UpperSemianalyticSubdomain.dite_bot`,
  `PaperLib.MeasureTheory.UpperSemianalytic.dite_real_of_measurableSet`:
  lattice, countable-extremum, algebraic, Borel-scaling, division, and piecewise closure laws.
- `PaperLib.MeasureTheory.UpperSemianalytic.biSup_ereal`,
  `PaperLib.MeasureTheory.LowerSemianalytic.biInf_ereal`,
  `PaperLib.MeasureTheory.UpperSemianalytic.sSup_image_real`,
  `PaperLib.MeasureTheory.LowerSemianalytic.sInf_image_real`: parametric suprema and infima.
- `PaperLib.MeasureTheory.upperSemianalytic_indicator_one_iff`,
  `PaperLib.MeasureTheory.lowerSemianalytic_indicator_one_iff`,
  `PaperLib.MeasureTheory.exists_not_upperSemianalytic_real`: indicator criteria and witnesses on
  $\mathbb{R}$.

## References

* Eugenio Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Set Function

section Definitions

/-- A function $f : X \to \beta$ is *upper semi-analytic* if every strict superlevel set
$\{x \in X \mid c < f(x)\}$ is projection-analytic (`PaperLib.MeasureTheory.IsBorelAnalytic`). -/
@[expose]
def UpperSemianalytic {X β : Type*} [MeasurableSpace X] [Preorder β] (f : X → β) : Prop :=
  ∀ c : β, IsBorelAnalytic {x : X | c < f x}

/-- Definitional formula for `PaperLib.MeasureTheory.UpperSemianalytic`. -/
lemma upperSemianalytic_def {X β : Type*} [MeasurableSpace X] [Preorder β] (f : X → β) :
    UpperSemianalytic f = ∀ c : β, IsBorelAnalytic {x : X | c < f x} := rfl

/-- Strict superlevel characterization of `PaperLib.MeasureTheory.UpperSemianalytic`. -/
@[grind =]
lemma upperSemianalytic_iff {X β : Type*} [MeasurableSpace X] [Preorder β] {f : X → β} :
    UpperSemianalytic f ↔ ∀ c : β, IsBorelAnalytic {x : X | c < f x} := Iff.rfl

/-- A function $f : X \to \beta$ is *lower semi-analytic* if every strict sublevel set
$\{x \in X \mid f(x) < c\}$ is projection-analytic (`PaperLib.MeasureTheory.IsBorelAnalytic`). -/
@[expose]
def LowerSemianalytic {X β : Type*} [MeasurableSpace X] [Preorder β] (f : X → β) : Prop :=
  ∀ c : β, IsBorelAnalytic {x : X | f x < c}

/-- Definitional formula for `PaperLib.MeasureTheory.LowerSemianalytic`. -/
lemma lowerSemianalytic_def {X β : Type*} [MeasurableSpace X] [Preorder β] (f : X → β) :
    LowerSemianalytic f = ∀ c : β, IsBorelAnalytic {x : X | f x < c} := rfl

/-- Strict sublevel characterization of `PaperLib.MeasureTheory.LowerSemianalytic`. -/
@[grind =]
lemma lowerSemianalytic_iff {X β : Type*} [MeasurableSpace X] [Preorder β] {f : X → β} :
    LowerSemianalytic f ↔ ∀ c : β, IsBorelAnalytic {x : X | f x < c} := Iff.rfl

/-- Given $Y \subseteq Z$, $f : X \times Y \to \beta$ is *extended upper semi-analytic* relative to
$X \times Z$ if every ambient strict superlevel set
$\{(x, z) \in X \times Z \mid z \in Y \text{ and } c < f(x, z)\}$ is projection-analytic. -/
@[expose]
def UpperSemianalyticSubdomain {X Z β : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Preorder β] (Y : Set Z) (f : X × Y → β) : Prop :=
  ∀ c : β, IsBorelAnalytic {p : X × Z | ∃ hy : p.2 ∈ Y, c < f (p.1, ⟨p.2, hy⟩)}

/-- Definitional formula for `PaperLib.MeasureTheory.UpperSemianalyticSubdomain`. -/
lemma upperSemianalyticSubdomain_def {X Z β : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Preorder β] (Y : Set Z) (f : X × Y → β) :
    UpperSemianalyticSubdomain Y f =
      ∀ c : β, IsBorelAnalytic {p : X × Z | ∃ hy : p.2 ∈ Y, c < f (p.1, ⟨p.2, hy⟩)} := rfl

/-- Ambient strict superlevel characterization of
`PaperLib.MeasureTheory.UpperSemianalyticSubdomain`. -/
@[grind =]
lemma upperSemianalyticSubdomain_iff {X Z β : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Preorder β] {Y : Set Z} {f : X × Y → β} :
    UpperSemianalyticSubdomain Y f ↔
      ∀ c : β, IsBorelAnalytic {p : X × Z | ∃ hy : p.2 ∈ Y, c < f (p.1, ⟨p.2, hy⟩)} := Iff.rfl

/-- Order-dual characterization of `PaperLib.MeasureTheory.LowerSemianalytic`. -/
theorem lowerSemianalytic_iff_upperSemianalytic_toDual {X β : Type*} [MeasurableSpace X]
    [Preorder β] {f : X → β} :
    LowerSemianalytic f ↔ UpperSemianalytic (OrderDual.toDual ∘ f) :=
  ⟨fun hf c ↦ hf (OrderDual.ofDual c), fun hf c ↦ hf (OrderDual.toDual c)⟩

/-- Order-dual characterization of `PaperLib.MeasureTheory.UpperSemianalytic`. -/
theorem upperSemianalytic_iff_lowerSemianalytic_toDual {X β : Type*} [MeasurableSpace X]
    [Preorder β] {f : X → β} :
    UpperSemianalytic f ↔ LowerSemianalytic (OrderDual.toDual ∘ f) :=
  ⟨fun hf c ↦ hf (OrderDual.ofDual c), fun hf c ↦ hf (OrderDual.toDual c)⟩

end Definitions

section MeasurableSpaceGeneral

variable {X : Type*} [MeasurableSpace X]

/-- Negating an upper semi-analytic real-valued function yields a lower semi-analytic function. -/
theorem UpperSemianalytic.neg_real {f : X → ℝ} (hf : UpperSemianalytic f) :
    LowerSemianalytic (-f) := fun c ↦ by convert hf (-c) using 1; ext x; simp [neg_lt]

/-- Negating a lower semi-analytic real-valued function yields an upper semi-analytic function. -/
theorem LowerSemianalytic.neg_real {f : X → ℝ} (hf : LowerSemianalytic f) :
    UpperSemianalytic (-f) := fun c ↦ by convert hf (-c) using 1; ext x; simp [lt_neg]

/-- Negation $-f : X \to \mathbb{R}$ is upper semi-analytic iff $f$ is lower semi-analytic. -/
@[grind =]
theorem upperSemianalytic_neg_real_iff {f : X → ℝ} :
    UpperSemianalytic (-f) ↔ LowerSemianalytic f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg_real, LowerSemianalytic.neg_real⟩

/-- Negation $-f : X \to \mathbb{R}$ is lower semi-analytic iff $f$ is upper semi-analytic. -/
@[grind =]
theorem lowerSemianalytic_neg_real_iff {f : X → ℝ} :
    LowerSemianalytic (-f) ↔ UpperSemianalytic f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg_real, UpperSemianalytic.neg_real⟩

/-- Negating an upper semi-analytic extended-real function yields a lower semi-analytic function. -/
theorem UpperSemianalytic.neg_ereal {f : X → EReal} (hf : UpperSemianalytic f) :
    LowerSemianalytic (-f) := fun c ↦ by convert hf (-c) using 1; ext x; exact EReal.neg_lt_comm

/-- Negating a lower semi-analytic extended-real function yields an upper semi-analytic function. -/
theorem LowerSemianalytic.neg_ereal {f : X → EReal} (hf : LowerSemianalytic f) :
    UpperSemianalytic (-f) := fun c ↦ by convert hf (-c) using 1; ext x; exact EReal.lt_neg_comm

/-- Negation $-f : X \to [-\infty, \infty]$ is upper semi-analytic iff $f$ is lower. -/
@[grind =]
theorem upperSemianalytic_neg_ereal_iff {f : X → EReal} :
    UpperSemianalytic (-f) ↔ LowerSemianalytic f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg_ereal, LowerSemianalytic.neg_ereal⟩

/-- Negation $-f : X \to [-\infty, \infty]$ is lower semi-analytic iff $f$ is upper. -/
@[grind =]
theorem lowerSemianalytic_neg_ereal_iff {f : X → EReal} :
    LowerSemianalytic (-f) ↔ UpperSemianalytic f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg_ereal, UpperSemianalytic.neg_ereal⟩

/-- Non-strict sublevel sets of an upper semi-analytic map into a linear order are coanalytic. -/
theorem UpperSemianalytic.isBorelCoanalytic_le {β : Type*} [LinearOrder β] {f : X → β}
    (hf : UpperSemianalytic f) (c : β) : IsBorelCoanalytic {x : X | f x ≤ c} := by
  rw [isBorelCoanalytic_iff]; convert hf c using 1; ext x; simp

/-- Non-strict superlevel sets of a lower semi-analytic map into a linear order are coanalytic. -/
theorem LowerSemianalytic.isBorelCoanalytic_ge {β : Type*} [LinearOrder β] {f : X → β}
    (hf : LowerSemianalytic f) (c : β) : IsBorelCoanalytic {x : X | c ≤ f x} := by
  rw [isBorelCoanalytic_iff]; convert hf c using 1; ext x; simp

/-- `EReal` coercion of $f : X \to \mathbb{R}$ is upper semi-analytic iff $f$ is. -/
theorem upperSemianalytic_coe_real_iff {f : X → ℝ} :
    UpperSemianalytic (fun x ↦ (f x : EReal)) ↔ UpperSemianalytic f := by
  refine ⟨fun hf c ↦ by simpa [EReal.coe_lt_coe_iff] using hf c, fun hf c ↦ ?_⟩
  induction c with
  | bot => simpa using IsBorelAnalytic.univ (X := X)
  | coe γ => simpa [EReal.coe_lt_coe_iff] using hf γ
  | top => simpa using IsBorelAnalytic.empty (X := X)

/-- `EReal` coercion of $f : X \to \mathbb{R}$ is lower semi-analytic iff $f$ is. -/
theorem lowerSemianalytic_coe_real_iff {f : X → ℝ} :
    LowerSemianalytic (fun x ↦ (f x : EReal)) ↔ LowerSemianalytic f := by
  have hneg : -(fun x ↦ (f x : EReal)) = fun x ↦ ((-f x : ℝ) : EReal) :=
    funext fun x ↦ (EReal.coe_neg (f x)).symm
  rw [← upperSemianalytic_neg_ereal_iff, hneg, upperSemianalytic_coe_real_iff,
    ← Pi.neg_def, upperSemianalytic_neg_real_iff]

/-- Applying `EReal.toReal` to a finite upper semi-analytic function preserves upper
semi-analyticity. -/
theorem UpperSemianalytic.toReal {f : X → EReal} (hf : UpperSemianalytic f)
    (hbot : ∀ x, f x ≠ ⊥) (htop : ∀ x, f x ≠ ⊤) :
    UpperSemianalytic (fun x ↦ (f x).toReal) := fun c ↦ by
  convert hf c using 1; ext x; simp [← EReal.coe_lt_coe_iff, EReal.coe_toReal (htop x) (hbot x)]

/-- Applying `EReal.toReal` to a finite lower semi-analytic function preserves lower
semi-analyticity. -/
theorem LowerSemianalytic.toReal {f : X → EReal} (hf : LowerSemianalytic f)
    (hbot : ∀ x, f x ≠ ⊥) (htop : ∀ x, f x ≠ ⊤) :
    LowerSemianalytic (fun x ↦ (f x).toReal) := fun c ↦ by
  convert hf c using 1; ext x; simp [← EReal.coe_lt_coe_iff, EReal.coe_toReal (htop x) (hbot x)]

/-- Every measurable map into an order-topological space with measurable open sets is upper
semi-analytic. -/
theorem Measurable.upperSemianalytic {β : Type*} [Preorder β] [TopologicalSpace β]
    [OrderTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] {f : X → β}
    (hf : Measurable f) : UpperSemianalytic f :=
  fun c ↦ MeasurableSet.isBorelAnalytic (hf (isOpen_lt' c).measurableSet)

/-- Every measurable map into an order-topological space with measurable open sets is lower
semi-analytic. -/
theorem Measurable.lowerSemianalytic {β : Type*} [Preorder β] [TopologicalSpace β]
    [OrderTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] {f : X → β}
    (hf : Measurable f) : LowerSemianalytic f :=
  fun c ↦ MeasurableSet.isBorelAnalytic (hf (isOpen_gt' c).measurableSet)

/-- Every constant function $x \mapsto b$ into a preordered type $\beta$ is upper semi-analytic. -/
theorem upperSemianalytic_const {β : Type*} [Preorder β] (b : β) :
    UpperSemianalytic (fun _ : X ↦ b) := fun c ↦ by
  by_cases h : c < b
  · simpa [h] using IsBorelAnalytic.univ (X := X)
  · simpa [h] using IsBorelAnalytic.empty (X := X)

/-- Every constant function $x \mapsto b$ into a preordered type $\beta$ is lower semi-analytic. -/
theorem lowerSemianalytic_const {β : Type*} [Preorder β] (b : β) :
    LowerSemianalytic (fun _ : X ↦ b) := fun c ↦ by
  by_cases h : b < c
  · simpa [h] using IsBorelAnalytic.univ (X := X)
  · simpa [h] using IsBorelAnalytic.empty (X := X)

/-- Precomposing an upper semi-analytic function with a measurable map preserves upper
semi-analyticity. -/
theorem UpperSemianalytic.comp_measurable {Y β : Type*} [MeasurableSpace Y] [Preorder β]
    {f : Y → β} {g : X → Y} (hf : UpperSemianalytic f) (hg : Measurable g) :
    UpperSemianalytic (f ∘ g) := fun c ↦ (hf c).preimage hg

/-- Precomposing a lower semi-analytic function with a measurable map preserves lower
semi-analyticity. -/
theorem LowerSemianalytic.comp_measurable {Y β : Type*} [MeasurableSpace Y] [Preorder β]
    {f : Y → β} {g : X → Y} (hf : LowerSemianalytic f) (hg : Measurable g) :
    LowerSemianalytic (f ∘ g) := fun c ↦ (hf c).preimage hg

/-- An extended-real map $g : X \times Y \to [-\infty, \infty]$ is extended upper semi-analytic iff
its $-\infty$-extension outside $X \times Y$ is upper semi-analytic on $X \times Z$. -/
theorem upperSemianalyticSubdomain_ereal_iff_dite_bot {Z : Type*} [MeasurableSpace Z]
    {Y : Set Z} [DecidablePred (· ∈ Y)] {g : X × Y → EReal} :
    UpperSemianalyticSubdomain Y g ↔
      UpperSemianalytic (fun p : X × Z ↦ if hy : p.2 ∈ Y then g (p.1, ⟨p.2, hy⟩) else ⊥) := by
  refine forall_congr' fun c ↦ ?_
  suffices h : {p : X × Z | ∃ hy : p.2 ∈ Y, c < g (p.1, ⟨p.2, hy⟩)} =
      {p : X × Z | c < if hy : p.2 ∈ Y then g (p.1, ⟨p.2, hy⟩) else ⊥} by rw [h]
  ext p; by_cases hy : p.2 ∈ Y <;> simp [hy]

end MeasurableSpaceGeneral

section StandardBorelSingle

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Rational-threshold characterization of upper semi-analyticity for $f : X \to \mathbb{R}$. -/
theorem upperSemianalytic_real_iff_rat {f : X → ℝ} :
    UpperSemianalytic f ↔ ∀ q : ℚ, IsBorelAnalytic {x : X | (q : ℝ) < f x} := by
  refine ⟨fun hf q ↦ hf q, fun h c ↦ ?_⟩
  have heq : {x : X | c < f x} = ⋃ q : {q : ℚ // c < (q : ℝ)}, {x : X | (q.val : ℝ) < f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun hx ↦ let ⟨q, hcq, hqf⟩ := exists_rat_btwn hx; ⟨q, hcq, hqf⟩,
      fun ⟨_, hcq, hqf⟩ ↦ hcq.trans hqf⟩
  exact heq ▸ IsBorelAnalytic.iUnion fun q ↦ h q.val

/-- Rational-threshold characterization of lower semi-analyticity for $f : X \to \mathbb{R}$. -/
theorem lowerSemianalytic_real_iff_rat {f : X → ℝ} :
    LowerSemianalytic f ↔ ∀ q : ℚ, IsBorelAnalytic {x : X | f x < (q : ℝ)} := by
  rw [← upperSemianalytic_neg_real_iff, upperSemianalytic_real_iff_rat]
  exact ⟨fun h q ↦ by convert h (-q) using 1; ext x; simp,
    fun h q ↦ by convert h (-q) using 1; ext x; simp [lt_neg]⟩

/-- Real-threshold characterization of upper semi-analyticity for $f : X \to [-\infty, \infty]$. -/
theorem upperSemianalytic_ereal_iff_real {f : X → EReal} :
    UpperSemianalytic f ↔ ∀ γ : ℝ, IsBorelAnalytic {x : X | (γ : EReal) < f x} := by
  refine ⟨fun hf γ ↦ hf γ, fun h c ↦ ?_⟩
  induction c with
  | bot =>
    have heq : {x : X | (⊥ : EReal) < f x} = ⋃ n : ℕ, {x : X | ((-(n : ℝ) : ℝ) : EReal) < f x} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ (EReal.bot_lt_coe _).trans hn⟩
      rcases eq_or_ne (f x) ⊤ with htop | hntop
      · exact ⟨0, by simp [htop]⟩
      · lift f x to ℝ using ⟨hntop, hx.ne'⟩ with r
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        exact ⟨n, EReal.coe_lt_coe_iff.mpr (neg_lt.mp hn)⟩
    exact heq ▸ IsBorelAnalytic.iUnion fun n ↦ h (-(n : ℝ))
  | coe γ => exact h γ
  | top => simpa using IsBorelAnalytic.empty (X := X)

/-- Real-threshold characterization of lower semi-analyticity for $f : X \to [-\infty, \infty]$. -/
theorem lowerSemianalytic_ereal_iff_real {f : X → EReal} :
    LowerSemianalytic f ↔ ∀ γ : ℝ, IsBorelAnalytic {x : X | f x < (γ : EReal)} := by
  rw [← upperSemianalytic_neg_ereal_iff, upperSemianalytic_ereal_iff_real]
  exact ⟨fun h γ ↦ by convert h (-γ) using 1; ext x; simp [EReal.coe_neg],
    fun h γ ↦ by convert h (-γ) using 1; ext x; simp [EReal.coe_neg, EReal.lt_neg_comm]⟩

/-- Rational-threshold characterization of upper semi-analyticity for $f : X \to [-\infty,
\infty]$. -/
theorem upperSemianalytic_ereal_iff_rat {f : X → EReal} :
    UpperSemianalytic f ↔ ∀ q : ℚ, IsBorelAnalytic {x : X | ((q : ℝ) : EReal) < f x} := by
  rw [upperSemianalytic_ereal_iff_real]
  refine ⟨fun h q ↦ h q, fun h γ ↦ ?_⟩
  have heq : {x : X | (γ : EReal) < f x} =
      ⋃ q : {q : ℚ // γ < (q : ℝ)}, {x : X | ((q.val : ℝ) : EReal) < f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    rw [EReal.lt_iff_exists_rat_btwn]; simp only [EReal.coe_lt_coe_iff, exists_prop]
  exact heq ▸ IsBorelAnalytic.iUnion fun q ↦ h q.val

/-- Rational-threshold characterization of lower semi-analyticity for $f : X \to [-\infty,
\infty]$. -/
theorem lowerSemianalytic_ereal_iff_rat {f : X → EReal} :
    LowerSemianalytic f ↔ ∀ q : ℚ, IsBorelAnalytic {x : X | f x < ((q : ℝ) : EReal)} := by
  rw [← upperSemianalytic_neg_ereal_iff, upperSemianalytic_ereal_iff_rat]
  exact ⟨fun h q ↦ by convert h (-q) using 1; ext x; simp [EReal.coe_neg],
    fun h q ↦ by convert h (-q) using 1; ext x; simp [EReal.coe_neg, EReal.lt_neg_comm]⟩

/-- Non-strict superlevel sets of an upper semi-analytic map into a second-countable linearly
ordered topological space are projection-analytic. -/
theorem UpperSemianalytic.isBorelAnalytic_ge {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] {f : X → β} (hf : UpperSemianalytic f) (c : β) :
    IsBorelAnalytic {x : X | c ≤ f x} := by
  by_cases hgap : ∃ b < c, Set.Ioo b c = ∅
  · rcases hgap with ⟨b, hbc, hempty⟩
    have heq : {x : X | c ≤ f x} = {x : X | b < f x} := by
      ext x; simp only [mem_ofPred_eq]
      refine ⟨fun hcf ↦ hbc.trans_le hcf, fun hbf ↦ ?_⟩
      by_contra hlt
      exact (Set.eq_empty_iff_forall_notMem.mp hempty (f x)) ⟨hbf, not_le.mp hlt⟩
    exact heq ▸ hf b
  · push Not at hgap
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Iio c)
    have hD_cnt : Countable D := hD_count.to_subtype
    have heq : {x : X | c ≤ f x} = ⋂ d : D, {x : X | (d.val : β) < f x} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hcf d ↦ d.val.property.trans_le hcf, fun hall ↦ ?_⟩
      by_contra hlt
      have hopen : IsOpen ((Subtype.val : Set.Iio c → β) ⁻¹' Set.Ioo (f x) c) :=
        isOpen_Ioo.preimage continuous_subtypeVal
      have hne : ((Subtype.val : Set.Iio c → β) ⁻¹' Set.Ioo (f x) c).Nonempty :=
        let ⟨b, hfb, hbc⟩ := hgap (f x) (not_le.mp hlt); ⟨⟨b, hbc⟩, hfb, hbc⟩
      rcases hD_dense.inter_open_nonempty _ hopen hne with ⟨y, ⟨hfy, _⟩, hyD⟩
      exact (hall ⟨y, hyD⟩).not_gt hfy
    exact heq ▸ IsBorelAnalytic.iInter fun d ↦ hf d.val

/-- Non-strict sublevel sets of a lower semi-analytic map into a second-countable linearly ordered
topological space are projection-analytic. -/
theorem LowerSemianalytic.isBorelAnalytic_le {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] {f : X → β} (hf : LowerSemianalytic f) (c : β) :
    IsBorelAnalytic {x : X | f x ≤ c} :=
  (lowerSemianalytic_iff_upperSemianalytic_toDual.mp hf).isBorelAnalytic_ge (OrderDual.toDual c)

/-- Non-strict superlevel characterization of upper semi-analyticity for $f : X \to \mathbb{R}$. -/
theorem upperSemianalytic_real_iff_forall_le {f : X → ℝ} :
    UpperSemianalytic f ↔ ∀ γ : ℝ, IsBorelAnalytic {x : X | γ ≤ f x} := by
  refine ⟨fun hf γ ↦ hf.isBorelAnalytic_ge γ, fun h γ ↦ ?_⟩
  have heq : {x : X | γ < f x} = ⋃ n : ℕ, {x : X | γ + 1 / ((n : ℝ) + 1) ≤ f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨n, by linarith⟩,
      fun ⟨n, hn⟩ ↦ ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact heq ▸ IsBorelAnalytic.iUnion fun n ↦ h _

/-- Non-strict sublevel characterization of lower semi-analyticity for $f : X \to \mathbb{R}$. -/
theorem lowerSemianalytic_real_iff_forall_le {f : X → ℝ} :
    LowerSemianalytic f ↔ ∀ γ : ℝ, IsBorelAnalytic {x : X | f x ≤ γ} := by
  rw [← upperSemianalytic_neg_real_iff, upperSemianalytic_real_iff_forall_le]
  exact ⟨fun h γ ↦ by convert h (-γ) using 1; ext x; simp,
    fun h γ ↦ by convert h (-γ) using 1; ext x; simp [le_neg]⟩

/-- Finite non-strict superlevel characterization of upper semi-analyticity into `EReal`. -/
theorem upperSemianalytic_ereal_iff_forall_coe_le {f : X → EReal} :
    UpperSemianalytic f ↔ ∀ γ : ℝ, IsBorelAnalytic {x : X | (γ : EReal) ≤ f x} := by
  refine ⟨fun hf γ ↦ hf.isBorelAnalytic_ge γ,
    fun h ↦ upperSemianalytic_ereal_iff_real.mpr fun γ ↦ ?_⟩
  have heq : {x : X | (γ : EReal) < f x} =
      ⋃ n : ℕ, {x : X | (((γ + 1 / ((n : ℝ) + 1) : ℝ) : EReal)) ≤ f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    induction hx : f x with
    | bot => simp
    | coe r =>
      simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
      refine ⟨fun hlt ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    | top => exact ⟨fun _ ↦ ⟨0, le_top⟩, fun _ ↦ EReal.coe_lt_top _⟩
  exact heq ▸ IsBorelAnalytic.iUnion fun n ↦ h _

/-- Finite non-strict sublevel characterization of lower semi-analyticity into `EReal`. -/
theorem lowerSemianalytic_ereal_iff_forall_coe_le {f : X → EReal} :
    LowerSemianalytic f ↔ ∀ γ : ℝ, IsBorelAnalytic {x : X | f x ≤ (γ : EReal)} := by
  rw [← upperSemianalytic_neg_ereal_iff, upperSemianalytic_ereal_iff_forall_coe_le]
  exact ⟨fun h γ ↦ by convert h (-γ) using 1; ext x; simp [EReal.coe_neg],
    fun h γ ↦ by convert h (-γ) using 1; ext x; rw [mem_ofPred_eq, mem_ofPred_eq, Pi.neg_apply,
      EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]⟩

/-- Full non-strict superlevel characterization of upper semi-analyticity into `EReal`. -/
theorem upperSemianalytic_ereal_iff_forall_le {f : X → EReal} :
    UpperSemianalytic f ↔ ∀ c : EReal, IsBorelAnalytic {x : X | c ≤ f x} :=
  ⟨fun hf c ↦ hf.isBorelAnalytic_ge c,
    fun h ↦ upperSemianalytic_ereal_iff_forall_coe_le.mpr fun γ ↦ h γ⟩

/-- Full non-strict sublevel characterization of lower semi-analyticity into `EReal`. -/
theorem lowerSemianalytic_ereal_iff_forall_le {f : X → EReal} :
    LowerSemianalytic f ↔ ∀ c : EReal, IsBorelAnalytic {x : X | f x ≤ c} :=
  ⟨fun hf c ↦ hf.isBorelAnalytic_le c,
    fun h ↦ lowerSemianalytic_ereal_iff_forall_coe_le.mpr fun γ ↦ h γ⟩

/-- **Souslin's measurability criterion for real-valued functions**: $f : X \to \mathbb{R}$ is Borel
measurable iff it is both upper and lower semi-analytic. -/
theorem measurable_real_iff_upperSemianalytic_and_lowerSemianalytic {f : X → ℝ} :
    Measurable f ↔ UpperSemianalytic f ∧ LowerSemianalytic f := by
  refine ⟨fun hf ↦ ⟨Measurable.upperSemianalytic hf, Measurable.lowerSemianalytic hf⟩,
    fun ⟨hu, hl⟩ ↦ ?_⟩
  refine measurable_of_Ioi fun c ↦ measurableSet_iff_isBorelAnalytic_and_isBorelCoanalytic.mpr ?_
  exact ⟨hu c, isBorelCoanalytic_iff.mpr (by convert hl.isBorelAnalytic_le c using 1; ext x; simp)⟩

/-- **Souslin's measurability criterion for extended-real functions**: $f : X \to [-\infty, \infty]$
is Borel measurable iff it is both upper and lower semi-analytic. -/
theorem measurable_ereal_iff_upperSemianalytic_and_lowerSemianalytic {f : X → EReal} :
    Measurable f ↔ UpperSemianalytic f ∧ LowerSemianalytic f := by
  refine ⟨fun hf ↦ ⟨Measurable.upperSemianalytic hf, Measurable.lowerSemianalytic hf⟩,
    fun ⟨hu, hl⟩ ↦ ?_⟩
  refine measurable_of_Ioi fun c ↦ measurableSet_iff_isBorelAnalytic_and_isBorelCoanalytic.mpr ?_
  exact ⟨hu c, isBorelCoanalytic_iff.mpr (by convert hl.isBorelAnalytic_le c using 1; ext x; simp)⟩

/-- Pointwise maximum of two upper semi-analytic functions into a linear order. -/
theorem UpperSemianalytic.max {β : Type*} [LinearOrder β] {f g : X → β}
    (hf : UpperSemianalytic f) (hg : UpperSemianalytic g) :
    UpperSemianalytic (fun x ↦ Max.max (f x) (g x)) := fun c ↦ by
  convert (hf c).union (hg c) using 1; ext x; simp

/-- Pointwise minimum of two upper semi-analytic functions into a linear order. -/
theorem UpperSemianalytic.min {β : Type*} [LinearOrder β] {f g : X → β}
    (hf : UpperSemianalytic f) (hg : UpperSemianalytic g) :
    UpperSemianalytic (fun x ↦ Min.min (f x) (g x)) := fun c ↦ by
  convert (hf c).inter (hg c) using 1; ext x; simp

/-- Pointwise maximum of two lower semi-analytic functions into a linear order. -/
theorem LowerSemianalytic.max {β : Type*} [LinearOrder β] {f g : X → β}
    (hf : LowerSemianalytic f) (hg : LowerSemianalytic g) :
    LowerSemianalytic (fun x ↦ Max.max (f x) (g x)) := fun c ↦ by
  convert (hf c).inter (hg c) using 1; ext x; simp

/-- Pointwise minimum of two lower semi-analytic functions into a linear order. -/
theorem LowerSemianalytic.min {β : Type*} [LinearOrder β] {f g : X → β}
    (hf : LowerSemianalytic f) (hg : LowerSemianalytic g) :
    LowerSemianalytic (fun x ↦ Min.min (f x) (g x)) := fun c ↦ by
  convert (hf c).union (hg c) using 1; ext x; simp

/-- Countable supremum of upper semi-analytic extended-real functions. -/
theorem UpperSemianalytic.iSup_ereal {ι : Type*} [Countable ι] {f : ι → X → EReal}
    (hf : ∀ i, UpperSemianalytic (f i)) : UpperSemianalytic (fun x ↦ ⨆ i, f i x) := fun c ↦ by
  convert IsBorelAnalytic.iUnion fun i ↦ hf i c using 1; ext x; simp [lt_iSup_iff]

/-- Countable infimum of upper semi-analytic extended-real functions. -/
theorem UpperSemianalytic.iInf_ereal {ι : Type*} [Countable ι] {f : ι → X → EReal}
    (hf : ∀ i, UpperSemianalytic (f i)) : UpperSemianalytic (fun x ↦ ⨅ i, f i x) := by
  refine upperSemianalytic_ereal_iff_forall_le.mpr fun c ↦ ?_
  convert IsBorelAnalytic.iInter fun i ↦ (hf i).isBorelAnalytic_ge c using 1
  ext x; simp [le_iInf_iff]

/-- Countable infimum of lower semi-analytic extended-real functions. -/
theorem LowerSemianalytic.iInf_ereal {ι : Type*} [Countable ι] {f : ι → X → EReal}
    (hf : ∀ i, LowerSemianalytic (f i)) : LowerSemianalytic (fun x ↦ ⨅ i, f i x) := fun c ↦ by
  convert IsBorelAnalytic.iUnion fun i ↦ hf i c using 1; ext x; simp [iInf_lt_iff]

/-- Countable supremum of lower semi-analytic extended-real functions. -/
theorem LowerSemianalytic.iSup_ereal {ι : Type*} [Countable ι] {f : ι → X → EReal}
    (hf : ∀ i, LowerSemianalytic (f i)) : LowerSemianalytic (fun x ↦ ⨆ i, f i x) := by
  refine lowerSemianalytic_ereal_iff_forall_le.mpr fun c ↦ ?_
  convert IsBorelAnalytic.iInter fun i ↦ (hf i).isBorelAnalytic_le c using 1
  ext x; simp [iSup_le_iff]

/-- Sum of two upper semi-analytic real-valued functions. -/
theorem UpperSemianalytic.add {u₁ u₂ : X → ℝ}
    (hu₁ : UpperSemianalytic u₁) (hu₂ : UpperSemianalytic u₂) :
    UpperSemianalytic (u₁ + u₂) := fun γ ↦ by
  have heq : {x : X | γ < (u₁ + u₂) x} =
      ⋃ q : ℚ, {x : X | (q : ℝ) < u₁ x} ∩ {x : X | γ - (q : ℝ) < u₂ x} := by
    ext x; simp only [Pi.add_apply, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨q, hq₁, hq₂⟩ ↦ by linarith⟩
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlt)
    exact ⟨q, hq₂, by linarith⟩
  exact heq ▸ IsBorelAnalytic.iUnion fun q ↦ (hu₁ q).inter (hu₂ (γ - q))

/-- Sum of two lower semi-analytic real-valued functions. -/
theorem LowerSemianalytic.add {l₁ l₂ : X → ℝ}
    (hl₁ : LowerSemianalytic l₁) (hl₂ : LowerSemianalytic l₂) : LowerSemianalytic (l₁ + l₂) := by
  rw [← upperSemianalytic_neg_real_iff, neg_add]; exact hl₁.neg_real.add hl₂.neg_real

/-- Difference of an upper semi-analytic and a lower semi-analytic real-valued function. -/
theorem UpperSemianalytic.sub {u l : X → ℝ}
    (hu : UpperSemianalytic u) (hl : LowerSemianalytic l) : UpperSemianalytic (u - l) :=
  sub_eq_add_neg u l ▸ hu.add hl.neg_real

/-- Difference of a lower semi-analytic and an upper semi-analytic real-valued function. -/
theorem LowerSemianalytic.sub {l u : X → ℝ}
    (hl : LowerSemianalytic l) (hu : UpperSemianalytic u) : LowerSemianalytic (l - u) :=
  sub_eq_add_neg l u ▸ hl.add hu.neg_real

/-- On a standard Borel space $X$, under `EReal`'s $-\infty$-absorbing addition
($\top + \bot = \bot + \top = \bot$), the sum of two upper semi-analytic extended-real functions is
upper semi-analytic. -/
theorem UpperSemianalytic.add_ereal {u₁ u₂ : X → EReal}
    (hu₁ : UpperSemianalytic u₁) (hu₂ : UpperSemianalytic u₂) :
    UpperSemianalytic (fun x ↦ u₁ x + u₂ x) := by
  refine upperSemianalytic_ereal_iff_real.mpr fun γ ↦ ?_
  have heq : {x : X | (γ : EReal) < u₁ x + u₂ x} =
      ⋃ q : ℚ, {x : X | ((q : ℝ) : EReal) < u₁ x} ∩
        {x : X | ((γ - (q : ℝ) : ℝ) : EReal) < u₂ x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    induction hx₁ : u₁ x with
    | bot => simp
    | coe r₁ =>
      induction hx₂ : u₂ x with
      | bot => simp
      | coe r₂ =>
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; simp only [EReal.coe_lt_coe_iff]
        refine ⟨fun hlt ↦ ?_, fun ⟨q, hq₁, hq₂⟩ ↦ by linarith⟩
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlt)
        exact ⟨q, hq₂, by linarith⟩
      | top =>
        rw [EReal.coe_add_top]; simp only [EReal.coe_lt_top, EReal.coe_lt_coe_iff, and_true]
        exact ⟨fun _ ↦ exists_rat_lt r₁, fun _ ↦ trivial⟩
    | top =>
      induction hx₂ : u₂ x with
      | bot => simp
      | coe r₂ =>
        rw [EReal.top_add_coe]; simp only [EReal.coe_lt_top, EReal.coe_lt_coe_iff, true_and]
        refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
        obtain ⟨q, hq⟩ := exists_rat_gt (γ - r₂)
        exact ⟨q, by linarith⟩
      | top =>
        exact ⟨fun _ ↦ ⟨0, EReal.coe_lt_top _, EReal.coe_lt_top _⟩, fun _ ↦ EReal.coe_lt_top _⟩
  exact heq ▸ IsBorelAnalytic.iUnion fun q ↦
    (hu₁ ((q : ℝ) : EReal)).inter (hu₂ ((γ - (q : ℝ) : ℝ) : EReal))

/-- Multiplying an upper semi-analytic real-valued function by a nonnegative measurable function
preserves upper semi-analyticity. -/
theorem UpperSemianalytic.mul_nonneg_of_measurable {c u : X → ℝ} (hc : Measurable c)
    (hc_nonneg : ∀ x, 0 ≤ c x) (hu : UpperSemianalytic u) :
    UpperSemianalytic (fun x ↦ c x * u x) := fun γ ↦ by
  have heq : {x : X | γ < c x * u x} =
      ({x : X | c x = 0} ∩ {_x : X | γ < 0}) ∪
        ⋃ q : ℚ, ({x : X | 0 < c x ∧ γ < c x * (q : ℝ)} ∩ {x : X | (q : ℝ) < u x}) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
    rcases (hc_nonneg x).eq_or_lt with hc0 | hcpos
    · simp [← hc0]
    · refine ⟨fun hlt ↦ ?_, ?_⟩
      · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn ((div_lt_iff₀' hcpos).mpr hlt)
        exact Or.inr ⟨q, ⟨hcpos, (div_lt_iff₀' hcpos).mp hq₁⟩, hq₂⟩
      · rintro (⟨hc0, _⟩ | ⟨q, ⟨_, hγq⟩, hqu⟩)
        · exact absurd hc0 hcpos.ne'
        · exact hγq.trans (mul_lt_mul_of_pos_left hqu hcpos)
  rw [heq]
  have hzero : MeasurableSet ({x : X | c x = 0} ∩ {_x : X | γ < 0}) :=
    (hc (measurableSet_singleton 0)).inter (_root_.MeasurableSet.const (γ < 0))
  refine (MeasurableSet.isBorelAnalytic hzero).union (IsBorelAnalytic.iUnion fun q ↦ ?_)
  exact (MeasurableSet.isBorelAnalytic
    ((hc measurableSet_Ioi).inter ((hc.mul measurable_const) measurableSet_Ioi))).inter (hu q)

/-- Multiplying a lower semi-analytic function by a nonnegative measurable function preserves lower
semi-analyticity. -/
theorem LowerSemianalytic.mul_nonneg_of_measurable {c l : X → ℝ} (hc : Measurable c)
    (hc_nonneg : ∀ x, 0 ≤ c x) (hl : LowerSemianalytic l) :
    LowerSemianalytic (fun x ↦ c x * l x) := by
  convert (hl.neg_real.mul_nonneg_of_measurable hc hc_nonneg).neg_real using 1; ext x; simp

/-- Multiplying an upper semi-analytic function by a nonpositive measurable function yields a lower
semi-analytic function. -/
theorem UpperSemianalytic.mul_nonpos_of_measurable {c u : X → ℝ} (hc : Measurable c)
    (hc_nonpos : ∀ x, c x ≤ 0) (hu : UpperSemianalytic u) :
    LowerSemianalytic (fun x ↦ c x * u x) := by
  have h := hu.mul_nonneg_of_measurable hc.neg fun x ↦ neg_nonneg.mpr (hc_nonpos x)
  convert h.neg_real using 1; ext x; simp

/-- Multiplying a lower semi-analytic function by a nonpositive measurable function yields an upper
semi-analytic function. -/
theorem LowerSemianalytic.mul_nonpos_of_measurable {c l : X → ℝ} (hc : Measurable c)
    (hc_nonpos : ∀ x, c x ≤ 0) (hl : LowerSemianalytic l) :
    UpperSemianalytic (fun x ↦ c x * l x) := by
  have h := hl.mul_nonneg_of_measurable hc.neg fun x ↦ neg_nonneg.mpr (hc_nonpos x)
  convert h.neg_real using 1; ext x; simp

/-- Scaling an upper semi-analytic function by a strictly positive measurable function preserves
upper semi-analyticity. -/
theorem UpperSemianalytic.mul_pos_of_measurable {c u : X → ℝ} (hc : Measurable c)
    (hc_pos : ∀ x, 0 < c x) (hu : UpperSemianalytic u) : UpperSemianalytic (fun x ↦ c x * u x) :=
  hu.mul_nonneg_of_measurable hc fun x ↦ (hc_pos x).le

/-- Scaling a lower semi-analytic function by a strictly positive measurable function preserves
lower semi-analyticity. -/
theorem LowerSemianalytic.mul_pos_of_measurable {c l : X → ℝ} (hc : Measurable c)
    (hc_pos : ∀ x, 0 < c x) (hl : LowerSemianalytic l) : LowerSemianalytic (fun x ↦ c x * l x) :=
  hl.mul_nonneg_of_measurable hc fun x ↦ (hc_pos x).le

/-- Scaling an upper semi-analytic function by a strictly negative measurable function yields a
lower semi-analytic function. -/
theorem UpperSemianalytic.mul_neg_of_measurable {c u : X → ℝ} (hc : Measurable c)
    (hc_neg : ∀ x, c x < 0) (hu : UpperSemianalytic u) : LowerSemianalytic (fun x ↦ c x * u x) :=
  hu.mul_nonpos_of_measurable hc fun x ↦ (hc_neg x).le

/-- Scaling a lower semi-analytic function by a strictly negative measurable function yields an
upper semi-analytic function. -/
theorem LowerSemianalytic.mul_neg_of_measurable {c l : X → ℝ} (hc : Measurable c)
    (hc_neg : ∀ x, c x < 0) (hl : LowerSemianalytic l) : UpperSemianalytic (fun x ↦ c x * l x) :=
  hl.mul_nonpos_of_measurable hc fun x ↦ (hc_neg x).le

/-- Dividing an upper semi-analytic function by a strictly positive measurable function preserves
upper semi-analyticity. -/
theorem UpperSemianalytic.div_pos_of_measurable {u c : X → ℝ} (hc : Measurable c)
    (hc_pos : ∀ x, 0 < c x) (hu : UpperSemianalytic u) : UpperSemianalytic (fun x ↦ u x / c x) := by
  convert hu.mul_pos_of_measurable hc.inv (fun x ↦ inv_pos.mpr (hc_pos x)) using 1
  ext x; exact div_eq_inv_mul (u x) (c x)

/-- Dividing an upper semi-analytic function by a strictly negative measurable function yields a
lower semi-analytic function. -/
theorem UpperSemianalytic.div_neg_of_measurable {u c : X → ℝ} (hc : Measurable c)
    (hc_neg : ∀ x, c x < 0) (hu : UpperSemianalytic u) : LowerSemianalytic (fun x ↦ u x / c x) := by
  convert hu.mul_neg_of_measurable hc.inv (fun x ↦ inv_lt_zero.mpr (hc_neg x)) using 1
  ext x; exact div_eq_inv_mul (u x) (c x)

/-- Dividing a lower semi-analytic function by a strictly positive measurable function preserves
lower semi-analyticity. -/
theorem LowerSemianalytic.div_pos_of_measurable {l c : X → ℝ} (hc : Measurable c)
    (hc_pos : ∀ x, 0 < c x) (hl : LowerSemianalytic l) : LowerSemianalytic (fun x ↦ l x / c x) := by
  convert hl.mul_pos_of_measurable hc.inv (fun x ↦ inv_pos.mpr (hc_pos x)) using 1
  ext x; exact div_eq_inv_mul (l x) (c x)

/-- Dividing a lower semi-analytic function by a strictly negative measurable function yields an
upper semi-analytic function. -/
theorem LowerSemianalytic.div_neg_of_measurable {l c : X → ℝ} (hc : Measurable c)
    (hc_neg : ∀ x, c x < 0) (hl : LowerSemianalytic l) : UpperSemianalytic (fun x ↦ l x / c x) := by
  convert hl.mul_neg_of_measurable hc.inv (fun x ↦ inv_lt_zero.mpr (hc_neg x)) using 1
  ext x; exact div_eq_inv_mul (l x) (c x)

/-- Extending an upper semi-analytic function $u : X \to [-\infty, \infty]$ by $-\infty$ outside a
projection-analytic set $S \subseteq X$ preserves upper semi-analyticity. -/
theorem UpperSemianalytic.ite_bot {S : Set X} [DecidablePred (· ∈ S)] (hS : IsBorelAnalytic S)
    {u : X → EReal} (hu : UpperSemianalytic u) :
    UpperSemianalytic (fun x ↦ if x ∈ S then u x else ⊥) := fun c ↦ by
  convert hS.inter (hu c) using 1; ext x; by_cases hx : x ∈ S <;> simp [hx]

/-- Extending a lower semi-analytic function $l : X \to [-\infty, \infty]$ by $+\infty$ outside a
projection-analytic set $S \subseteq X$ preserves lower semi-analyticity. -/
theorem LowerSemianalytic.ite_top {S : Set X} [DecidablePred (· ∈ S)] (hS : IsBorelAnalytic S)
    {l : X → EReal} (hl : LowerSemianalytic l) :
    LowerSemianalytic (fun x ↦ if x ∈ S then l x else ⊤) := fun c ↦ by
  convert hS.inter (hl c) using 1; ext x; by_cases hx : x ∈ S <;> simp [hx]

/-- Extending a real-valued upper semi-analytic function by $-\infty$ outside a projection-analytic
set $S \subseteq X$ yields an upper semi-analytic extended-real function. -/
theorem UpperSemianalytic.ite_coe_bot {S : Set X} [DecidablePred (· ∈ S)] (hS : IsBorelAnalytic S)
    {u : X → ℝ} (hu : UpperSemianalytic u) :
    UpperSemianalytic (fun x ↦ if x ∈ S then (u x : EReal) else ⊥) :=
  (upperSemianalytic_coe_real_iff.mpr hu).ite_bot hS

/-- Extending a real-valued lower semi-analytic function by $+\infty$ outside a projection-analytic
set $S \subseteq X$ yields a lower semi-analytic extended-real function. -/
theorem LowerSemianalytic.ite_coe_top {S : Set X} [DecidablePred (· ∈ S)] (hS : IsBorelAnalytic S)
    {l : X → ℝ} (hl : LowerSemianalytic l) :
    LowerSemianalytic (fun x ↦ if x ∈ S then (l x : EReal) else ⊤) :=
  (lowerSemianalytic_coe_real_iff.mpr hl).ite_top hS

/-- Extending a real-valued upper semi-analytic function by $-\infty$ outside a measurable set
$S \subseteq X$ yields an upper semi-analytic extended-real function. -/
theorem UpperSemianalytic.ite_coe_bot_of_measurableSet {S : Set X} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {u : X → ℝ} (hu : UpperSemianalytic u) :
    UpperSemianalytic (fun x ↦ if x ∈ S then (u x : EReal) else ⊥) :=
  hu.ite_coe_bot (MeasurableSet.isBorelAnalytic hS)

/-- Extending a real-valued lower semi-analytic function by $+\infty$ outside a measurable set
$S \subseteq X$ yields a lower semi-analytic extended-real function. -/
theorem LowerSemianalytic.ite_coe_top_of_measurableSet {S : Set X} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {l : X → ℝ} (hl : LowerSemianalytic l) :
    LowerSemianalytic (fun x ↦ if x ∈ S then (l x : EReal) else ⊤) :=
  hl.ite_coe_top (MeasurableSet.isBorelAnalytic hS)

/-- Scaling an upper semi-analytic real-valued function $u$ by a measurable factor $c > 0$ on a
measurable set $S \subseteq X$ and extending by $-\infty$ outside $S$ is upper semi-analytic. -/
theorem UpperSemianalytic.ite_coe_bot_of_measurable_pos {S : Set X} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {c : X → ℝ} (hc : Measurable c) (hc_pos : ∀ x ∈ S, 0 < c x)
    {u : X → ℝ} (hu : UpperSemianalytic u) :
    UpperSemianalytic (fun x ↦ if x ∈ S then ((c x * u x : ℝ) : EReal) else ⊥) := by
  let c' : X → ℝ := fun x ↦ if x ∈ S then c x else 1
  have hc' : Measurable c' := _root_.Measurable.ite hS hc measurable_const
  have hc'_pos : ∀ x, 0 < c' x := fun x ↦ by
    dsimp only [c']; split_ifs with hx; exacts [hc_pos x hx, zero_lt_one]
  convert (hu.mul_pos_of_measurable hc' hc'_pos).ite_coe_bot_of_measurableSet hS using 1
  ext x; by_cases hx : x ∈ S <;> simp [c', hx]

/-- Piecewise gluing of two upper semi-analytic functions across a measurable set preserves upper
semi-analyticity. -/
theorem UpperSemianalytic.ite_of_measurableSet {β : Type*} [Preorder β] {S : Set X}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {f g : X → β}
    (hf : UpperSemianalytic f) (hg : UpperSemianalytic g) :
    UpperSemianalytic (fun x ↦ if x ∈ S then f x else g x) := fun c ↦ by
  convert ((MeasurableSet.isBorelAnalytic hS).inter (hf c)).union
    ((MeasurableSet.isBorelAnalytic hS.compl).inter (hg c)) using 1
  ext x; by_cases hx : x ∈ S <;> simp [hx]

/-- Piecewise gluing of two lower semi-analytic functions across a measurable set preserves lower
semi-analyticity. -/
theorem LowerSemianalytic.ite_of_measurableSet {β : Type*} [Preorder β] {S : Set X}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {f g : X → β}
    (hf : LowerSemianalytic f) (hg : LowerSemianalytic g) :
    LowerSemianalytic (fun x ↦ if x ∈ S then f x else g x) := fun c ↦ by
  convert ((MeasurableSet.isBorelAnalytic hS).inter (hf c)).union
    ((MeasurableSet.isBorelAnalytic hS.compl).inter (hg c)) using 1
  ext x; by_cases hx : x ∈ S <;> simp [hx]

end StandardBorelSingle

section StandardBorelProduct

variable {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **Measurable subdomain compatibility**: when $Y \subseteq Z$ is measurable, $f : X \times Y \to
\beta$ is extended upper semi-analytic iff it is upper semi-analytic on $X \times Y$. -/
theorem upperSemianalyticSubdomain_iff_upperSemianalytic {β : Type*} [Preorder β] {Y : Set Z}
    (hY : MeasurableSet Y) {f : X × Y → β} :
    UpperSemianalyticSubdomain Y f ↔ UpperSemianalytic f := by
  have hSBY : StandardBorelSpace Y := hY.standardBorel
  have he : MeasurableEmbedding (fun p : X × Y ↦ (p.1, p.2.val)) :=
    _root_.MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hY)
  refine forall_congr' fun c ↦ ?_
  have himg : (fun p : X × Y ↦ (p.1, p.2.val)) '' {q : X × Y | c < f q} =
      {p : X × Z | ∃ hy : p.2 ∈ Y, c < f (p.1, ⟨p.2, hy⟩)} := by
    ext ⟨x, z⟩; simp only [mem_image, mem_ofPred_eq, Prod.exists, Subtype.exists]
    exact ⟨fun ⟨_, _, hz', hcf, hxz⟩ ↦ by cases hxz; exact ⟨hz', hcf⟩,
      fun ⟨hz, hcf⟩ ↦ ⟨x, z, hz, hcf, rfl⟩⟩
  rw [← himg, MeasurableEmbedding.isBorelAnalytic_image_iff he]

/-- Rational-threshold characterization of extended upper semi-analyticity into $\mathbb{R}$. -/
theorem upperSemianalyticSubdomain_real_iff_rat {Y : Set Z} {f : X × Y → ℝ} :
    UpperSemianalyticSubdomain Y f ↔
      ∀ q : ℚ, IsBorelAnalytic {p : X × Z | ∃ hy : p.2 ∈ Y, (q : ℝ) < f (p.1, ⟨p.2, hy⟩)} := by
  refine ⟨fun hf q ↦ hf q, fun h c ↦ ?_⟩
  have heq : {p : X × Z | ∃ hy : p.2 ∈ Y, c < f (p.1, ⟨p.2, hy⟩)} =
      ⋃ q : {q : ℚ // c < (q : ℝ)},
        {p : X × Z | ∃ hy : p.2 ∈ Y, (q.val : ℝ) < f (p.1, ⟨p.2, hy⟩)} := by
    ext p; simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨hy, hcf⟩ ↦ let ⟨q, hcq, hqf⟩ := exists_rat_btwn hcf; ⟨q, hcq, hy, hqf⟩,
      fun ⟨_, hcq, hy, hqf⟩ ↦ ⟨hy, hcq.trans hqf⟩⟩
  exact heq ▸ IsBorelAnalytic.iUnion fun q ↦ h q.val

/-- **Automatic analyticity of the subdomain**: if $X$ is nonempty and $f : X \times Y \to
\mathbb{R}$ is extended upper semi-analytic, then $Y \subseteq Z$ is projection-analytic. -/
theorem UpperSemianalyticSubdomain.isBorelAnalytic [Nonempty X] {Y : Set Z} {f : X × Y → ℝ}
    (hf : UpperSemianalyticSubdomain Y f) : IsBorelAnalytic Y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hXY := IsBorelAnalytic.iUnion fun n : ℕ ↦ hf (-(n : ℝ))
  convert hXY.preimage (measurable_const (a := x₀).prodMk measurable_id) using 1
  ext z; simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_gt (-f (x₀, ⟨z, hy⟩)); ⟨n, hy, neg_lt.mp hn⟩,
    fun ⟨_, hy, _⟩ ↦ hy⟩

/-- Extending an extended upper semi-analytic map $f : X \times Y \to \mathbb{R}$ by $-\infty$
outside $X \times Y$ yields an upper semi-analytic map on $X \times Z$. -/
theorem UpperSemianalyticSubdomain.dite_bot {Y : Set Z} [DecidablePred (· ∈ Y)] {f : X × Y → ℝ}
    (hf : UpperSemianalyticSubdomain Y f) :
    UpperSemianalytic
      (fun p : X × Z ↦ if hy : p.2 ∈ Y then (f (p.1, ⟨p.2, hy⟩) : EReal) else ⊥) := by
  refine upperSemianalytic_ereal_iff_real.mpr fun γ ↦ ?_
  convert hf γ using 1; ext p; by_cases hy : p.2 ∈ Y <;> simp [hy]

/-- Gluing an upper semi-analytic map $f : X \times Y \to \mathbb{R}$ on measurable $Y \subseteq Z$
with an upper semi-analytic map $g : X \times Z \to \mathbb{R}$ outside $X \times Y$. -/
theorem UpperSemianalytic.dite_real_of_measurableSet {Y : Set Z} [DecidablePred (· ∈ Y)]
    (hY : MeasurableSet Y) {f : X × Y → ℝ} (hf : UpperSemianalytic f) {g : X × Z → ℝ}
    (hg : UpperSemianalytic g) :
    UpperSemianalytic (fun p : X × Z ↦ if hy : p.2 ∈ Y then f (p.1, ⟨p.2, hy⟩) else g p) := by
  have hf_sub := (upperSemianalyticSubdomain_iff_upperSemianalytic hY).mpr hf
  refine fun c ↦ ?_
  convert (hf_sub c).union
    ((MeasurableSet.isBorelAnalytic (_root_.MeasurableSet.univ.prod hY.compl)).inter (hg c))
    using 1
  ext p; by_cases hy : p.2 ∈ Y <;> simp [hy]

/-- Gluing a lower semi-analytic map $f : X \times Y \to \mathbb{R}$ on measurable $Y \subseteq Z$
with a lower semi-analytic map $g : X \times Z \to \mathbb{R}$ outside $X \times Y$. -/
theorem LowerSemianalytic.dite_real_of_measurableSet {Y : Set Z} [DecidablePred (· ∈ Y)]
    (hY : MeasurableSet Y) {f : X × Y → ℝ} (hf : LowerSemianalytic f) {g : X × Z → ℝ}
    (hg : LowerSemianalytic g) :
    LowerSemianalytic (fun p : X × Z ↦ if hy : p.2 ∈ Y then f (p.1, ⟨p.2, hy⟩) else g p) := by
  rw [← upperSemianalytic_neg_real_iff]
  convert UpperSemianalytic.dite_real_of_measurableSet hY hf.neg_real hg.neg_real using 1
  ext p; by_cases hy : p.2 ∈ Y <;> simp [hy]

/-- **Parametric supremum over an analytic domain**: if $A \subseteq Z$ is projection-analytic and
$u : X \times Z \to [-\infty, \infty]$ is upper semi-analytic, then $x \mapsto \sup_{z \in A}
u(x, z)$ is upper semi-analytic on $X$. -/
theorem UpperSemianalytic.biSup_ereal {A : Set Z} (hA : IsBorelAnalytic A) {u : X × Z → EReal}
    (hu : UpperSemianalytic u) : UpperSemianalytic (fun x : X ↦ ⨆ z ∈ A, u (x, z)) := fun c ↦ by
  convert ((hu c).inter (IsBorelAnalytic.univ.prod hA)).fst_image using 1
  ext x; simp only [mem_ofPred_eq, lt_iSup_iff, mem_image, mem_inter_iff, mem_prod, mem_univ,
    true_and, Prod.exists]
  exact ⟨fun ⟨z, hzA, hcu⟩ ↦ ⟨x, z, ⟨hcu, hzA⟩, rfl⟩, fun ⟨_, z, ⟨hcu, hzA⟩, rfl⟩ ↦ ⟨z, hzA, hcu⟩⟩

/-- Unconstrained supremum $x \mapsto \sup_{z \in Z} u(x, z)$ of an upper semi-analytic function. -/
theorem UpperSemianalytic.iSup_prod_ereal {u : X × Z → EReal} (hu : UpperSemianalytic u) :
    UpperSemianalytic (fun x : X ↦ ⨆ z : Z, u (x, z)) := by
  simpa using hu.biSup_ereal IsBorelAnalytic.univ

/-- Parametric supremum $x \mapsto \sup_{y \in Y} u(x, y)$ of an extended upper semi-analytic map
$u : X \times Y \to [-\infty, \infty]$. -/
theorem UpperSemianalyticSubdomain.iSup_ereal {Y : Set Z} {u : X × Y → EReal}
    (hu : UpperSemianalyticSubdomain Y u) :
    UpperSemianalytic (fun x : X ↦ ⨆ y : Y, u (x, y)) := fun c ↦ by
  convert (hu c).fst_image using 1
  ext x; simp only [mem_ofPred_eq, lt_iSup_iff, Subtype.exists, mem_image, Prod.exists]
  exact ⟨fun ⟨z, hz, hcu⟩ ↦ ⟨x, z, ⟨hz, hcu⟩, rfl⟩, fun ⟨_, z, ⟨hz, hcu⟩, rfl⟩ ↦ ⟨z, hz, hcu⟩⟩

/-- **Parametric infimum over an analytic domain**: if $A \subseteq Z$ is projection-analytic and
$l : X \times Z \to [-\infty, \infty]$ is lower semi-analytic, then $x \mapsto \inf_{z \in A}
l(x, z)$ is lower semi-analytic on $X$. -/
theorem LowerSemianalytic.biInf_ereal {A : Set Z} (hA : IsBorelAnalytic A) {l : X × Z → EReal}
    (hl : LowerSemianalytic l) : LowerSemianalytic (fun x : X ↦ ⨅ z ∈ A, l (x, z)) := fun c ↦ by
  convert ((hl c).inter (IsBorelAnalytic.univ.prod hA)).fst_image using 1
  ext x; simp only [mem_ofPred_eq, iInf_lt_iff, mem_image, mem_inter_iff, mem_prod, mem_univ,
    true_and, Prod.exists]
  exact ⟨fun ⟨z, hzA, hlc⟩ ↦ ⟨x, z, ⟨hlc, hzA⟩, rfl⟩, fun ⟨_, z, ⟨hlc, hzA⟩, rfl⟩ ↦ ⟨z, hzA, hlc⟩⟩

/-- Unconstrained infimum $x \mapsto \inf_{z \in Z} l(x, z)$ of a lower semi-analytic function. -/
theorem LowerSemianalytic.iInf_prod_ereal {l : X × Z → EReal} (hl : LowerSemianalytic l) :
    LowerSemianalytic (fun x : X ↦ ⨅ z : Z, l (x, z)) := by
  simpa using hl.biInf_ereal IsBorelAnalytic.univ

/-- **Real-valued parametric supremum**: if $A \subseteq Z$ is nonempty and projection-analytic and
$u(x, \cdot)$ is bounded above on $A$ for every $x$, then $x \mapsto \sup (u(x, \cdot) '' A)$ is
upper semi-analytic. -/
theorem UpperSemianalytic.sSup_image_real {A : Set Z} (hA : IsBorelAnalytic A) (hAne : A.Nonempty)
    {u : X × Z → ℝ} (hu : UpperSemianalytic u)
    (hbdd : ∀ x : X, BddAbove ((fun z ↦ u (x, z)) '' A)) :
    UpperSemianalytic (fun x : X ↦ sSup ((fun z ↦ u (x, z)) '' A)) := fun c ↦ by
  convert ((hu c).inter (IsBorelAnalytic.univ.prod hA)).fst_image using 1
  ext x; simp only [mem_ofPred_eq, lt_csSup_iff (hbdd x) (hAne.image _), mem_image, mem_inter_iff,
    mem_prod, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨_, ⟨z, hzA, rfl⟩, hcu⟩ ↦ ⟨x, z, ⟨hcu, hzA⟩, rfl⟩,
    fun ⟨_, z, ⟨hcu, hzA⟩, rfl⟩ ↦ ⟨u (x, z), ⟨z, hzA, rfl⟩, hcu⟩⟩

/-- **Real-valued parametric infimum**: if $A \subseteq Z$ is nonempty and projection-analytic and
$l(x, \cdot)$ is bounded below on $A$ for every $x$, then $x \mapsto \inf (l(x, \cdot) '' A)$ is
lower semi-analytic. -/
theorem LowerSemianalytic.sInf_image_real {A : Set Z} (hA : IsBorelAnalytic A) (hAne : A.Nonempty)
    {l : X × Z → ℝ} (hl : LowerSemianalytic l)
    (hbdd : ∀ x : X, BddBelow ((fun z ↦ l (x, z)) '' A)) :
    LowerSemianalytic (fun x : X ↦ sInf ((fun z ↦ l (x, z)) '' A)) := fun c ↦ by
  convert ((hl c).inter (IsBorelAnalytic.univ.prod hA)).fst_image using 1
  ext x; simp only [mem_ofPred_eq, csInf_lt_iff (hbdd x) (hAne.image _), mem_image, mem_inter_iff,
    mem_prod, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨_, ⟨z, hzA, rfl⟩, hlc⟩ ↦ ⟨x, z, ⟨hlc, hzA⟩, rfl⟩,
    fun ⟨_, z, ⟨hlc, hzA⟩, rfl⟩ ↦ ⟨l (x, z), ⟨z, hzA, rfl⟩, hlc⟩⟩

end StandardBorelProduct

section PolishSubdomainAndWitnesses

/-- Polish specialization of
`PaperLib.MeasureTheory.UpperSemianalyticSubdomain.isBorelAnalytic`. -/
theorem UpperSemianalyticSubdomain.analyticSet {X Z : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {Y : Set Z} {f : X × Y → ℝ} (hf : UpperSemianalyticSubdomain Y f) :
    AnalyticSet Y := isBorelAnalytic_iff_analyticSet.mp hf.isBorelAnalytic

/-- The real indicator $\mathbf{1}_A : X \to \mathbb{R}$ is upper semi-analytic iff $A$ is
projection-analytic. -/
theorem upperSemianalytic_indicator_one_iff {X : Type*} [MeasurableSpace X] {A : Set X} :
    UpperSemianalytic (A.indicator (1 : X → ℝ)) ↔ IsBorelAnalytic A := by
  refine ⟨fun h ↦ by convert h 0 using 1; ext x; by_cases hx : x ∈ A <;> simp [hx], fun hA c ↦ ?_⟩
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · convert IsBorelAnalytic.univ (X := X) using 1
    ext x; by_cases hx : x ∈ A <;> simp [hx, hc0, hc0.trans zero_lt_one]
  · convert hA using 1; ext x; by_cases hx : x ∈ A <;> simp [hx]
  · rcases lt_or_ge c 1 with hc1 | hc1
    · convert hA using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, hc1, hc0.not_gt]
    · convert IsBorelAnalytic.empty (X := X) using 1
      ext x; by_cases hx : x ∈ A <;> simp [hx, hc1, (zero_lt_one.trans_le hc1).le]

/-- The real indicator $\mathbf{1}_A : X \to \mathbb{R}$ is lower semi-analytic iff $A$ is
projection-coanalytic. -/
theorem lowerSemianalytic_indicator_one_iff {X : Type*} [MeasurableSpace X] {A : Set X} :
    LowerSemianalytic (A.indicator (1 : X → ℝ)) ↔ IsBorelCoanalytic A := by
  rw [isBorelCoanalytic_iff]
  refine ⟨fun h ↦ by convert h 1 using 1; ext x; by_cases hx : x ∈ A <;> simp [hx], fun hAc c ↦ ?_⟩
  rcases le_or_gt c 0 with hc0 | hc0
  · convert IsBorelAnalytic.empty (X := X) using 1
    ext x; by_cases hx : x ∈ A <;> simp [hx, hc0, hc0.trans zero_lt_one.le]
  · rcases le_or_gt c 1 with hc1 | hc1
    · convert hAc using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, hc0, hc1]
    · convert IsBorelAnalytic.univ (X := X) using 1
      ext x; by_cases hx : x ∈ A <;> simp [hx, hc1, zero_lt_one.trans hc1]

/-- Negative witness on $\mathbb{R}$: there exists a non-upper-semi-analytic map $\mathbb{R} \to
\mathbb{R}$. -/
theorem exists_not_upperSemianalytic_real : ∃ f : ℝ → ℝ, ¬ UpperSemianalytic f :=
  let ⟨A, hA⟩ := exists_not_isBorelAnalytic_real
  ⟨A.indicator 1, fun hf ↦ hA (upperSemianalytic_indicator_one_iff.mp hf)⟩

/-- Negative witness on $\mathbb{R}$: there exists a non-lower-semi-analytic map $\mathbb{R} \to
\mathbb{R}$. -/
theorem exists_not_lowerSemianalytic_real : ∃ f : ℝ → ℝ, ¬ LowerSemianalytic f :=
  let ⟨C, hC⟩ := exists_not_isBorelCoanalytic_real
  ⟨C.indicator 1, fun hf ↦ hC (lowerSemianalytic_indicator_one_iff.mp hf)⟩

/-- Positive witness on $\mathbb{R}$: $\mathbf{1}_{[a, b]} : \mathbb{R} \to \mathbb{R}$ is upper
semi-analytic. -/
theorem upperSemianalytic_Icc_indicator_real {a b : ℝ} :
    UpperSemianalytic ((Set.Icc a b).indicator (1 : ℝ → ℝ)) :=
  upperSemianalytic_indicator_one_iff.mpr isBorelAnalytic_Icc_real

/-- Positive witness on $\mathbb{R}$: $\mathbf{1}_{[a, b]} : \mathbb{R} \to \mathbb{R}$ is lower
semi-analytic. -/
theorem lowerSemianalytic_Icc_indicator_real {a b : ℝ} :
    LowerSemianalytic ((Set.Icc a b).indicator (1 : ℝ → ℝ)) :=
  lowerSemianalytic_indicator_one_iff.mpr
    (MeasurableSet.isBorelCoanalytic isClosed_Icc.measurableSet)

/-- Positive witness on $\mathbb{R}$: $\mathbf{1}_{\mathbb{Q}} : \mathbb{R} \to \mathbb{R}$ is both
upper and lower semi-analytic. -/
theorem upperSemianalytic_and_lowerSemianalytic_rat_indicator_real :
    UpperSemianalytic ((Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ)) ∧
      LowerSemianalytic ((Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ)) := by
  have hmeas : MeasurableSet (Set.range ((↑) : ℚ → ℝ)) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet
  exact ⟨upperSemianalytic_indicator_one_iff.mpr (MeasurableSet.isBorelAnalytic hmeas),
    lowerSemianalytic_indicator_one_iff.mpr (MeasurableSet.isBorelCoanalytic hmeas)⟩

/-- For an analytic non-measurable set $A \subseteq X$ in a standard Borel space, $\mathbf{1}_A$ is
upper semi-analytic without being lower semi-analytic. -/
theorem upperSemianalytic_and_not_lowerSemianalytic_indicator_one
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {A : Set X}
    (hA : IsBorelAnalytic A) (hnot : ¬ MeasurableSet A) :
    UpperSemianalytic (A.indicator (1 : X → ℝ)) ∧
      ¬ LowerSemianalytic (A.indicator (1 : X → ℝ)) :=
  ⟨upperSemianalytic_indicator_one_iff.mpr hA, fun hl ↦
    hnot (measurableSet_iff_isBorelAnalytic_and_isBorelCoanalytic.mpr
      ⟨hA, lowerSemianalytic_indicator_one_iff.mp hl⟩)⟩

/-- For an analytic non-measurable set $A \subseteq X$ in a standard Borel space, $-\mathbf{1}_A$
is lower semi-analytic without being upper semi-analytic. -/
theorem lowerSemianalytic_and_not_upperSemianalytic_neg_indicator_one
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {A : Set X}
    (hA : IsBorelAnalytic A) (hnot : ¬ MeasurableSet A) :
    LowerSemianalytic (-A.indicator (1 : X → ℝ)) ∧
      ¬ UpperSemianalytic (-A.indicator (1 : X → ℝ)) := by
  rw [lowerSemianalytic_neg_real_iff, upperSemianalytic_neg_real_iff]
  exact upperSemianalytic_and_not_lowerSemianalytic_indicator_one hA hnot

end PolishSubdomainAndWitnesses

end PaperLib.MeasureTheory
