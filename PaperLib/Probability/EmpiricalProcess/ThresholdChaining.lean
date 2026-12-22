module

public import PaperLib.Probability.EmpiricalProcess.Chaining

/-!
# Binary Chains, Linear-Order Threshold Indicators, and Dimension-Free Dudley Chaining

Dimension-free empirical $L^2(\hat{P}_x)$ covering bounds, empirical Rademacher chaining bounds,
and uniform expected empirical discrepancy bounds of order $O(|\kappa|^{-1/2})$ for binary
$\{0, 1\}$-valued pointwise chains and linear-order threshold indicator classes.

## Main declarations

- `ProbabilityTheory.IsBinaryChain`: predicate for $\{0, 1\}$-valued pointwise totally ordered
  function classes $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$, with `_def`,
  `isBinaryChain_iff`, closure under `0`/`1` insertion and subsets, and inclusion chains of
  subsets.
- `ProbabilityTheory.linearOrderUpsetIndicator`, `ProbabilityTheory.linearOrderDownsetIndicator`:
  strict upset $\mathbf{1}_{\{y < \cdot\}}$ and downset $\mathbf{1}_{\{\cdot < y\}}$ indicator
  maps induced by an explicit `LinearOrder α`, with `_def`, `@[simp]` evaluation lemmas,
  monotonicity, and binary-chain witnesses (plus `Set.Iic`, `Set.Iio`, `Set.Ioi` chain lemmas).
- `ProbabilityTheory.coveringNumber_toEmpiricalL2_le_of_isBinaryChain`,
  `ProbabilityTheory.coveringNumber_toEmpiricalL2_binaryChain_dyadic_le`,
  `ProbabilityTheory.coveringNumber_toEmpiricalL2_binaryChain_le`:
  dimension-free empirical $L^2(\hat{P}_x)$ covering bounds in `ℕ∞`,
  $N(r, \mathcal{F}, d_{2, x}) \le \lfloor 1 / r^2 \rfloor + 1$ and
  $N(2^{-k}, \mathcal{F}, d_{2, x}) \le 2^{2k} + 1$, for arbitrary binary chains.
- `ProbabilityTheory.sum_dyadic_sqrt_log_binaryChain_le`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_binaryChain`,
  `ProbabilityTheory.IsBinaryChain.absEmpiricalRademacherComplexity_le`,
  `ProbabilityTheory.absPopulationRademacherComplexity_le_of_binaryChain`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_le_of_binaryChain`,
  `ProbabilityTheory.IsBinaryChain.integral_empiricalSupDiscrepancy_le_of_countable`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_linearOrderUpset_le`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_linearOrderDownset_le`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_Iic_le`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_real_Iic_le`:
  dimension-free $24 / \sqrt{|\kappa|}$ Rademacher and $48 / \sqrt{|\kappa|}$ uniform discrepancy
  bounds via dyadic Dudley chaining.
- `ProbabilityTheory.exists_nontrivial_binaryChain_separation`: `[Nontrivial]` positive threshold
  chain witness on `Fin 3` and negative unchained binary-family separation witness on `Fin 2`.

## References

* Paul Colinot, Alantha Newman, *Elections, Fractional Dichromatic Number and Domination in
  Tournaments and Digraphs*, arXiv:2609.35186 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Binary Chains and Linear-Order Threshold Indicators -/

section BinaryChainDefs
variable {α : Type*}

/-- A function class $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ is a *binary chain* if
every $f \in \mathcal{F}$ takes values in $\{0, 1\}$ and $\mathcal{F}$ is pointwise totally ordered
($f \le g$ or $g \le f$ for all $f, g \in \mathcal{F}$). -/
@[expose] def IsBinaryChain (ℱ : Set (α → ℝ)) : Prop :=
  (∀ f ∈ ℱ, ∀ a : α, f a = 0 ∨ f a = 1) ∧ ∀ f ∈ ℱ, ∀ g ∈ ℱ, f ≤ g ∨ g ≤ f

/-- Definitional expansion of `IsBinaryChain`. -/
lemma isBinaryChain_def (ℱ : Set (α → ℝ)) :
    IsBinaryChain ℱ =
      ((∀ f ∈ ℱ, ∀ a : α, f a = 0 ∨ f a = 1) ∧ ∀ f ∈ ℱ, ∀ g ∈ ℱ, f ≤ g ∨ g ≤ f) := rfl

/-- Characterization of `IsBinaryChain`. -/
theorem isBinaryChain_iff {ℱ : Set (α → ℝ)} :
    IsBinaryChain ℱ ↔
      (∀ f ∈ ℱ, ∀ a : α, f a = 0 ∨ f a = 1) ∧ ∀ f ∈ ℱ, ∀ g ∈ ℱ, f ≤ g ∨ g ≤ f :=
  Iff.rfl

/-- Every function in a binary chain takes values in $\{0, 1\}$. -/
theorem IsBinaryChain.zero_or_one {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) {f : α → ℝ}
    (hf : f ∈ ℱ) (a : α) : f a = 0 ∨ f a = 1 :=
  hℱ.1 f hf a

/-- Any two functions in a binary chain are comparable pointwise. -/
theorem IsBinaryChain.le_or_ge {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) {f g : α → ℝ}
    (hf : f ∈ ℱ) (hg : g ∈ ℱ) : f ≤ g ∨ g ≤ f :=
  hℱ.2 f hf g hg

/-- Every function in a binary chain is pointwise nonnegative. -/
theorem IsBinaryChain.nonneg {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) {f : α → ℝ}
    (hf : f ∈ ℱ) (a : α) : 0 ≤ f a := by
  rcases hℱ.zero_or_one hf a with h0 | h1 <;> linarith

/-- Every function in a binary chain is pointwise bounded above by $1$. -/
theorem IsBinaryChain.le_one {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) {f : α → ℝ}
    (hf : f ∈ ℱ) (a : α) : f a ≤ 1 := by
  rcases hℱ.zero_or_one hf a with h0 | h1 <;> linarith

/-- Every function in a binary chain satisfies $|f(a)| \le 1$. -/
theorem IsBinaryChain.abs_le_one {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) {f : α → ℝ}
    (hf : f ∈ ℱ) (a : α) : |f a| ≤ 1 :=
  (abs_of_nonneg (hℱ.nonneg hf a)).trans_le (hℱ.le_one hf a)

/-- Every function in a binary chain satisfies pairwise oscillation $|f(a) - f(b)| \le 1$. -/
theorem IsBinaryChain.abs_sub_le_one {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) {f : α → ℝ}
    (hf : f ∈ ℱ) (a b : α) : |f a - f b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hℱ.nonneg hf a, hℱ.le_one hf b],
    by linarith [hℱ.le_one hf a, hℱ.nonneg hf b]⟩

/-- Passing to a subclass $\mathcal{F} \subseteq \mathcal{G}$ preserves `IsBinaryChain`. -/
theorem IsBinaryChain.mono {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (h𝒢 : IsBinaryChain 𝒢) :
    IsBinaryChain ℱ :=
  ⟨fun f hf ↦ h𝒢.1 f (hsub hf), fun f hf g hg ↦ h𝒢.2 f (hsub hf) g (hsub hg)⟩

/-- The empty class is a binary chain. -/
theorem isBinaryChain_empty : IsBinaryChain (∅ : Set (α → ℝ)) := by simp [isBinaryChain_iff]

/-- Every $\{0, 1\}$-valued singleton class is a binary chain. -/
theorem isBinaryChain_singleton {f : α → ℝ} (hf : ∀ a : α, f a = 0 ∨ f a = 1) :
    IsBinaryChain ({f} : Set (α → ℝ)) := by
  simp only [isBinaryChain_iff, mem_singleton_iff, forall_eq]
  exact ⟨hf, Or.inl le_rfl⟩

/-- Inserting the zero function preserves `IsBinaryChain`. -/
theorem IsBinaryChain.insert_zero {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) :
    IsBinaryChain (insert (0 : α → ℝ) ℱ) := by
  refine ⟨?_, ?_⟩
  · rintro f (rfl | hf) a; · exact Or.inl rfl
    exact hℱ.zero_or_one hf a
  · rintro f (rfl | hf) g (rfl | hg)
    · exact Or.inl le_rfl
    · exact Or.inl fun a ↦ hℱ.nonneg hg a
    · exact Or.inr fun a ↦ hℱ.nonneg hf a
    · exact hℱ.le_or_ge hf hg

/-- Inserting the constant-one function preserves `IsBinaryChain`. -/
theorem IsBinaryChain.insert_one {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) :
    IsBinaryChain (insert (1 : α → ℝ) ℱ) := by
  refine ⟨?_, ?_⟩
  · rintro f (rfl | hf) a; · exact Or.inr rfl
    exact hℱ.zero_or_one hf a
  · rintro f (rfl | hf) g (rfl | hg)
    · exact Or.inl le_rfl
    · exact Or.inr fun a ↦ hℱ.le_one hg a
    · exact Or.inl fun a ↦ hℱ.le_one hf a
    · exact hℱ.le_or_ge hf hg

/-- The indicator class of any inclusion chain of subsets is a binary chain. -/
theorem isBinaryChain_image_indicator_of_chain {𝒞 : Set (Set α)}
    (hchain : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) :
    IsBinaryChain ((fun C : Set α ↦ C.indicator (1 : α → ℝ)) '' 𝒞) := by
  classical
  refine ⟨by rintro _ ⟨C, _, rfl⟩ a; by_cases ha : a ∈ C <;> simp [ha], ?_⟩
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
  rcases hchain C₁ hC₁ C₂ hC₂ with hsub | hsub
  · exact Or.inl (Set.indicator_le_indicator_of_subset hsub fun _ ↦ zero_le_one)
  · exact Or.inr (Set.indicator_le_indicator_of_subset hsub fun _ ↦ zero_le_one)

end BinaryChainDefs

section LinearOrderThresholdIndicators
variable {α : Type*}

/-- Strict upset threshold indicator $\mathbf{1}_{\{y < a\}}$ relative to a linear order `r` on
$\alpha$. -/
@[expose] def linearOrderUpsetIndicator (r : LinearOrder α) (y a : α) : ℝ :=
  let _ := Classical.propDecidable
  if @LT.lt α r.toLT y a then 1 else 0

/-- Definitional expansion of `linearOrderUpsetIndicator`. -/
lemma linearOrderUpsetIndicator_def (r : LinearOrder α) (y a : α) :
    linearOrderUpsetIndicator r y a =
      (let _ := Classical.propDecidable; if @LT.lt α r.toLT y a then 1 else 0) := rfl

/-- Evaluation of `linearOrderUpsetIndicator` when $y < a$ under `r`. -/
@[simp] theorem linearOrderUpsetIndicator_of_lt {r : LinearOrder α} {y a : α}
    (h : @LT.lt α r.toLT y a) : linearOrderUpsetIndicator r y a = 1 := by
  let _ := r
  simp [linearOrderUpsetIndicator_def, h]

/-- Evaluation of `linearOrderUpsetIndicator` when $a \le y$ under `r`. -/
@[simp] theorem linearOrderUpsetIndicator_of_le {r : LinearOrder α} {y a : α}
    (h : @LE.le α r.toLE a y) : linearOrderUpsetIndicator r y a = 0 := by
  let _ := r
  simp [linearOrderUpsetIndicator_def, not_lt_of_ge h]

/-- Diagonal evaluation of `linearOrderUpsetIndicator` vanishes. -/
theorem linearOrderUpsetIndicator_self (r : LinearOrder α) (y : α) :
    linearOrderUpsetIndicator r y y = 0 :=
  linearOrderUpsetIndicator_of_le (r.le_refl y)

/-- `linearOrderUpsetIndicator` takes values only in $\{0, 1\}$. -/
theorem linearOrderUpsetIndicator_zero_or_one (r : LinearOrder α) (y a : α) :
    linearOrderUpsetIndicator r y a = 0 ∨ linearOrderUpsetIndicator r y a = 1 := by
  let _ := r
  rcases lt_or_ge y a with hlt | hle
  · exact Or.inr (linearOrderUpsetIndicator_of_lt hlt)
  · exact Or.inl (linearOrderUpsetIndicator_of_le hle)

/-- `linearOrderUpsetIndicator` is antitone in the threshold parameter $y$. -/
theorem linearOrderUpsetIndicator_antitone (r : LinearOrder α) {y₁ y₂ : α}
    (h : @LE.le α r.toLE y₁ y₂) :
    linearOrderUpsetIndicator r y₂ ≤ linearOrderUpsetIndicator r y₁ := by
  let _ := r
  intro a
  rcases lt_or_ge y₂ a with hlt2 | hle2
  · rw [linearOrderUpsetIndicator_of_lt hlt2,
      linearOrderUpsetIndicator_of_lt (lt_of_le_of_lt h hlt2)]
  · rw [linearOrderUpsetIndicator_of_le hle2]
    rcases linearOrderUpsetIndicator_zero_or_one r y₁ a with h0 | h1 <;> linarith

/-- Any two upset threshold indicators under a common linear order are comparable pointwise. -/
theorem linearOrderUpsetIndicator_le_or_ge (r : LinearOrder α) (y₁ y₂ : α) :
    linearOrderUpsetIndicator r y₁ ≤ linearOrderUpsetIndicator r y₂ ∨
      linearOrderUpsetIndicator r y₂ ≤ linearOrderUpsetIndicator r y₁ := by
  let _ := r
  rcases le_total y₁ y₂ with h12 | h21
  · exact Or.inr (linearOrderUpsetIndicator_antitone r h12)
  · exact Or.inl (linearOrderUpsetIndicator_antitone r h21)

/-- The range of `linearOrderUpsetIndicator r` forms a binary chain. -/
theorem isBinaryChain_range_linearOrderUpsetIndicator (r : LinearOrder α) :
    IsBinaryChain (Set.range (linearOrderUpsetIndicator r)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ a
    exact linearOrderUpsetIndicator_zero_or_one r y a
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    exact linearOrderUpsetIndicator_le_or_ge r y₁ y₂

/-- Strict downset threshold indicator $\mathbf{1}_{\{a < y\}}$ relative to a linear order `r` on
$\alpha$. -/
@[expose] def linearOrderDownsetIndicator (r : LinearOrder α) (y a : α) : ℝ :=
  let _ := Classical.propDecidable
  if @LT.lt α r.toLT a y then 1 else 0

/-- Definitional expansion of `linearOrderDownsetIndicator`. -/
lemma linearOrderDownsetIndicator_def (r : LinearOrder α) (y a : α) :
    linearOrderDownsetIndicator r y a =
      (let _ := Classical.propDecidable; if @LT.lt α r.toLT a y then 1 else 0) := rfl

/-- Evaluation of `linearOrderDownsetIndicator` when $a < y$ under `r`. -/
@[simp] theorem linearOrderDownsetIndicator_of_lt {r : LinearOrder α} {y a : α}
    (h : @LT.lt α r.toLT a y) : linearOrderDownsetIndicator r y a = 1 := by
  let _ := r
  simp [linearOrderDownsetIndicator_def, h]

/-- Evaluation of `linearOrderDownsetIndicator` when $y \le a$ under `r`. -/
@[simp] theorem linearOrderDownsetIndicator_of_le {r : LinearOrder α} {y a : α}
    (h : @LE.le α r.toLE y a) : linearOrderDownsetIndicator r y a = 0 := by
  let _ := r
  simp [linearOrderDownsetIndicator_def, not_lt_of_ge h]

/-- Diagonal evaluation of `linearOrderDownsetIndicator` vanishes. -/
theorem linearOrderDownsetIndicator_self (r : LinearOrder α) (y : α) :
    linearOrderDownsetIndicator r y y = 0 :=
  linearOrderDownsetIndicator_of_le (r.le_refl y)

/-- `linearOrderDownsetIndicator` takes values only in $\{0, 1\}$. -/
theorem linearOrderDownsetIndicator_zero_or_one (r : LinearOrder α) (y a : α) :
    linearOrderDownsetIndicator r y a = 0 ∨ linearOrderDownsetIndicator r y a = 1 := by
  let _ := r
  rcases lt_or_ge a y with hlt | hle
  · exact Or.inr (linearOrderDownsetIndicator_of_lt hlt)
  · exact Or.inl (linearOrderDownsetIndicator_of_le hle)

/-- `linearOrderDownsetIndicator` is monotone in the threshold parameter $y$. -/
theorem linearOrderDownsetIndicator_monotone (r : LinearOrder α) {y₁ y₂ : α}
    (h : @LE.le α r.toLE y₁ y₂) :
    linearOrderDownsetIndicator r y₁ ≤ linearOrderDownsetIndicator r y₂ := by
  let _ := r
  intro a
  rcases lt_or_ge a y₁ with hlt1 | hle1
  · rw [linearOrderDownsetIndicator_of_lt hlt1,
      linearOrderDownsetIndicator_of_lt (lt_of_lt_of_le hlt1 h)]
  · rw [linearOrderDownsetIndicator_of_le hle1]
    rcases linearOrderDownsetIndicator_zero_or_one r y₂ a with h0 | h1 <;> linarith

/-- Any two downset threshold indicators under a common linear order are comparable pointwise. -/
theorem linearOrderDownsetIndicator_le_or_ge (r : LinearOrder α) (y₁ y₂ : α) :
    linearOrderDownsetIndicator r y₁ ≤ linearOrderDownsetIndicator r y₂ ∨
      linearOrderDownsetIndicator r y₂ ≤ linearOrderDownsetIndicator r y₁ := by
  let _ := r
  rcases le_total y₁ y₂ with h12 | h21
  · exact Or.inl (linearOrderDownsetIndicator_monotone r h12)
  · exact Or.inr (linearOrderDownsetIndicator_monotone r h21)

/-- The range of `linearOrderDownsetIndicator r` forms a binary chain. -/
theorem isBinaryChain_range_linearOrderDownsetIndicator (r : LinearOrder α) :
    IsBinaryChain (Set.range (linearOrderDownsetIndicator r)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ a
    exact linearOrderDownsetIndicator_zero_or_one r y a
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    exact linearOrderDownsetIndicator_le_or_ge r y₁ y₂

private lemma isBinaryChain_range_indicator_of_chain {S : α → Set α}
    (hS : ∀ y₁ y₂ : α, S y₁ ⊆ S y₂ ∨ S y₂ ⊆ S y₁) :
    IsBinaryChain (Set.range fun y : α ↦ (S y).indicator (1 : α → ℝ)) := by
  rw [← Set.image_univ]
  simpa only [Set.image_image] using isBinaryChain_image_indicator_of_chain (𝒞 := S '' Set.univ)
    (by rintro _ ⟨y₁, _, rfl⟩ _ ⟨y₂, _, rfl⟩; exact hS y₁ y₂)

/-- Closed left half-ray indicators $\mathbf{1}_{(-\infty, y]}$ on any linear order form a binary
chain. -/
theorem isBinaryChain_range_indicator_Iic [LinearOrder α] :
    IsBinaryChain (Set.range fun y : α ↦ (Set.Iic y).indicator (1 : α → ℝ)) :=
  isBinaryChain_range_indicator_of_chain fun y₁ y₂ ↦
    (le_total y₁ y₂).imp Set.Iic_subset_Iic.mpr Set.Iic_subset_Iic.mpr

/-- Open left half-ray indicators $\mathbf{1}_{(-\infty, y)}$ on any linear order form a binary
chain. -/
theorem isBinaryChain_range_indicator_Iio [LinearOrder α] :
    IsBinaryChain (Set.range fun y : α ↦ (Set.Iio y).indicator (1 : α → ℝ)) :=
  isBinaryChain_range_indicator_of_chain fun y₁ y₂ ↦
    (le_total y₁ y₂).imp Set.Iio_subset_Iio Set.Iio_subset_Iio

/-- Open right half-ray indicators $\mathbf{1}_{(y, \infty)}$ on any linear order form a binary
chain. -/
theorem isBinaryChain_range_indicator_Ioi [LinearOrder α] :
    IsBinaryChain (Set.range fun y : α ↦ (Set.Ioi y).indicator (1 : α → ℝ)) :=
  isBinaryChain_range_indicator_of_chain fun y₁ y₂ ↦
    (le_total y₁ y₂).symm.imp Set.Ioi_subset_Ioi Set.Ioi_subset_Ioi

end LinearOrderThresholdIndicators

/-! ### 2. Empirical $L^2(\hat{P}_x)$ Covering Bounds for Binary Chains -/

section CoveringBounds
variable {α κ : Type*} [Fintype κ]

/-- A $\{0, 1\}$-valued (in fact, nonnegative) function has nonnegative empirical expectation. -/
theorem empiricalExpectation_nonneg_of_binary (x : κ → α) {f : α → ℝ}
    (hf : ∀ a : α, f a = 0 ∨ f a = 1) : 0 ≤ empiricalExpectation x f := by
  refine (empiricalExpectation_zero x).symm.trans_le (empiricalExpectation_mono fun i ↦ ?_)
  change (0 : ℝ) ≤ f (x i)
  rcases hf (x i) with h0 | h1 <;> linarith

/-- Every $\{0, 1\}$-valued function has empirical expectation at most $1$. -/
theorem empiricalExpectation_le_one_of_binary (x : κ → α) {f : α → ℝ}
    (hf : ∀ a : α, f a = 0 ∨ f a = 1) : empiricalExpectation x f ≤ 1 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  · simpa only [empiricalExpectation_const] using
      empiricalExpectation_mono (x := x) (g := fun _ : α ↦ (1 : ℝ)) fun i ↦ by
        rcases hf (x i) with h0 | h1 <;> linarith

/-- Along a comparable pair of $\{0, 1\}$-valued functions, squared empirical $L^2(\hat{P}_x)$
distance equals the absolute difference of empirical expectations:
$d_{2, x}(f, g)^2 = |\hat{P}_x(f) - \hat{P}_x(g)|$. -/
theorem empiricalL2Dist_sq_eq_abs_sub_empiricalExpectation (x : κ → α) {f g : α → ℝ}
    (hf : ∀ a : α, f a = 0 ∨ f a = 1) (hg : ∀ a : α, g a = 0 ∨ g a = 1)
    (hcmp : f ≤ g ∨ g ≤ f) :
    empiricalL2Dist x f g ^ 2 = |empiricalExpectation x f - empiricalExpectation x g| := by
  rw [empiricalL2Dist_sq]
  rcases hcmp with hle | hle
  · have hfun : (fun a ↦ (f a - g a) ^ 2) = fun a ↦ g a - f a := by
      ext a
      have hle_a : f a ≤ g a := hle a
      rcases hf a with hfa | hfa <;> rcases hg a with hga | hga <;>
        simp [hfa, hga] at hle_a ⊢; norm_num at hle_a
    have hemp_le : empiricalExpectation x f ≤ empiricalExpectation x g :=
      empiricalExpectation_mono fun i ↦ hle (x i)
    rw [hfun, empiricalExpectation_sub, abs_of_nonpos (sub_nonpos.mpr hemp_le), neg_sub]
  · have hfun : (fun a ↦ (f a - g a) ^ 2) = fun a ↦ f a - g a := by
      ext a
      have hle_a : g a ≤ f a := hle a
      rcases hf a with hfa | hfa <;> rcases hg a with hga | hga <;>
        simp [hfa, hga] at hle_a ⊢; norm_num at hle_a
    have hemp_le : empiricalExpectation x g ≤ empiricalExpectation x f :=
      empiricalExpectation_mono fun i ↦ hle (x i)
    rw [hfun, empiricalExpectation_sub, abs_of_nonneg (sub_nonneg.mpr hemp_le)]

/-- Every binary chain has empirical $L^2(\hat{P}_x)$ diameter at most $1$. -/
theorem empiricalL2Dist_le_one_of_binaryChain (x : κ → α) {ℱ : Set (α → ℝ)}
    (hℱ : IsBinaryChain ℱ) {f g : α → ℝ} (hf : f ∈ ℱ) (hg : g ∈ ℱ) :
    empiricalL2Dist x f g ≤ 1 := by
  have hsq : empiricalL2Dist x f g ^ 2 ≤ 1 := by
    rw [empiricalL2Dist_sq_eq_abs_sub_empiricalExpectation x
      (hℱ.zero_or_one hf) (hℱ.zero_or_one hg) (hℱ.le_or_ge hf hg)]
    have hf0 := empiricalExpectation_nonneg_of_binary x (hℱ.zero_or_one hf)
    have hf1 := empiricalExpectation_le_one_of_binary x (hℱ.zero_or_one hf)
    have hg0 := empiricalExpectation_nonneg_of_binary x (hℱ.zero_or_one hg)
    have hg1 := empiricalExpectation_le_one_of_binary x (hℱ.zero_or_one hg)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (empiricalL2Dist_nonneg x f g), Real.sqrt_one] at hsqrt

/-- **Empirical $L^2(\hat{P}_x)$ covering bound for arbitrary binary chains**: for any binary chain
$\mathcal{F} \subseteq (\alpha \to \mathbb{R})$, sample $x : \kappa \to \alpha$, and radius
$r > 0$,
$$N\bigl(r, \mathcal{F}, d_{2, x}\bigr) \le \lfloor 1 / r^2 \rfloor + 1$$
in `ℕ∞` (in particular, the covering number is finite). -/
theorem coveringNumber_toEmpiricalL2_le_of_isBinaryChain (x : κ → α) {ℱ : Set (α → ℝ)}
    (hℱ : IsBinaryChain ℱ) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (toEmpiricalL2 x '' ℱ) ≤
      ((Nat.floor (1 / (r : ℝ) ^ 2) + 1 : ℕ) : ℕ∞) := by
  classical
  let δ : ℝ := (r : ℝ) ^ 2
  have hr_pos : (0 : ℝ) < r := hr
  have hδ : 0 < δ := sq_pos_of_pos hr_pos
  let m : ℕ := Nat.floor (1 / δ)
  let B : Fin (m + 1) → Set (α → ℝ) := fun j ↦
    {f ∈ ℱ | Nat.floor (empiricalExpectation x f / δ) = j.val}
  let Cfin : Finset (EmpiricalL2 x) :=
    (Finset.univ : Finset (Fin (m + 1))).biUnion fun j ↦
      if h : (B j).Nonempty then {toEmpiricalL2 x h.some} else ∅
  have hC_sub : (Cfin : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' ℱ := by
    intro u hu; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    split_ifs at hj with hne
    · rw [Finset.mem_singleton.mp hj]; exact mem_image_of_mem _ hne.some_mem.1
    · simp at hj
  have hC_cov : Metric.IsCover r (toEmpiricalL2 x '' ℱ) (Cfin : Set (EmpiricalL2 x)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨f, hf, rfl⟩
    have hf0 : 0 ≤ empiricalExpectation x f / δ :=
      div_nonneg (empiricalExpectation_nonneg_of_binary x (hℱ.zero_or_one hf)) hδ.le
    have hf1 : empiricalExpectation x f / δ ≤ 1 / δ :=
      div_le_div_of_nonneg_right (empiricalExpectation_le_one_of_binary x (hℱ.zero_or_one hf)) hδ.le
    let j : Fin (m + 1) :=
      ⟨Nat.floor (empiricalExpectation x f / δ), Nat.lt_succ_of_le (Nat.floor_mono hf1)⟩
    have hj_ne : (B j).Nonempty := ⟨f, hf, rfl⟩
    let g : α → ℝ := hj_ne.some
    have hg_mem : g ∈ B j := hj_ne.some_mem
    have hg_ℱ : g ∈ ℱ := hg_mem.1
    have hg0 : 0 ≤ empiricalExpectation x g / δ :=
      div_nonneg (empiricalExpectation_nonneg_of_binary x (hℱ.zero_or_one hg_ℱ)) hδ.le
    have hfl_f : (j.val : ℝ) ≤ empiricalExpectation x f / δ := Nat.floor_le hf0
    have hce_f : empiricalExpectation x f / δ < (j.val : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_g : (j.val : ℝ) ≤ empiricalExpectation x g / δ := by
      simpa only [hg_mem.2] using Nat.floor_le hg0
    have hce_g : empiricalExpectation x g / δ < (j.val : ℝ) + 1 := by
      simpa only [hg_mem.2] using Nat.lt_floor_add_one (empiricalExpectation x g / δ)
    have hdiff_div : |empiricalExpectation x f / δ - empiricalExpectation x g / δ| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff : |empiricalExpectation x f - empiricalExpectation x g| ≤ δ := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_le_one hδ] at hdiff_div; exact hdiff_div
    have hdist_sq : dist (toEmpiricalL2 x f) (toEmpiricalL2 x g) ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [dist_toEmpiricalL2, empiricalL2Dist_sq_eq_abs_sub_empiricalExpectation x
        (hℱ.zero_or_one hf) (hℱ.zero_or_one hg_ℱ) (hℱ.le_or_ge hf hg_ℱ)]
      exact hdiff
    have hdist : dist (toEmpiricalL2 x f) (toEmpiricalL2 x g) ≤ r := by
      have hsqrt := Real.sqrt_le_sqrt hdist_sq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr_pos.le] at hsqrt
    exact mem_iUnion₂.mpr ⟨toEmpiricalL2 x g,
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hj_ne, g]⟩),
      Metric.mem_closedBall.mpr hdist⟩
  refine (hC_cov.coveringNumber_le_encard hC_sub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  refine Nat.cast_le.mpr (Finset.card_biUnion_le.trans ?_)
  have hcard_j : ∀ j : Fin (m + 1),
      (if h : (B j).Nonempty then ({toEmpiricalL2 x h.some} : Finset (EmpiricalL2 x))
        else ∅).card ≤ 1 := fun j ↦ by split_ifs <;> simp
  exact (Finset.sum_le_sum fun j _ ↦ hcard_j j).trans_eq (by simp [m, δ])

/-- **Empirical $L^2(\hat{P}_x)$ covering bound for finite binary chains**:
$N(r, \mathcal{F}, d_{2, x}) \le \lfloor 1 / r^2 \rfloor + 1$ in `ℕ∞` for $r > 0$. -/
theorem coveringNumber_toEmpiricalL2_binaryChain_le (x : κ → α) {ℱ : Finset (α → ℝ)}
    (hℱ : IsBinaryChain (ℱ : Set (α → ℝ))) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (toEmpiricalL2 x '' (ℱ : Set (α → ℝ))) ≤
      ((Nat.floor (1 / (r : ℝ) ^ 2) + 1 : ℕ) : ℕ∞) :=
  coveringNumber_toEmpiricalL2_le_of_isBinaryChain x hℱ hr

/-- **Dyadic empirical $L^2(\hat{P}_x)$ covering bound for arbitrary binary chains**:
$N(2^{-k}, \mathcal{F}, d_{2, x}) \le 2^{2k} + 1$ in `ℕ∞` for every $k \in \mathbb{N}$. -/
theorem coveringNumber_toEmpiricalL2_binaryChain_dyadic_le (x : κ → α) {ℱ : Set (α → ℝ)}
    (hℱ : IsBinaryChain ℱ) (k : ℕ) :
    Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k)) (toEmpiricalL2 x '' ℱ) ≤
      ((2 ^ (2 * k) + 1 : ℕ) : ℕ∞) := by
  have hcov := coveringNumber_toEmpiricalL2_le_of_isBinaryChain x hℱ
    (Real.toNNReal_pos.mpr (by positivity) : (0 : ℝ≥0) < Real.toNNReal (1 / 2 ^ k))
  have hcoe : (Real.toNNReal (1 / (2 : ℝ) ^ k) : ℝ) = 1 / (2 : ℝ) ^ k :=
    Real.coe_toNNReal _ (by positivity)
  have hinv : 1 / ((Real.toNNReal (1 / (2 : ℝ) ^ k) : ℝ) ^ 2) = ((2 ^ (2 * k) : ℕ) : ℝ) := by
    rw [hcoe]; push_cast; rw [one_div_pow, one_div_one_div, ← pow_mul, mul_comm k 2]
  rwa [hinv, Nat.floor_natCast] at hcov

end CoveringBounds

/-! ### 3. Dimension-Free Rademacher and Uniform Discrepancy Bounds -/

section ThresholdChainingBounds

private lemma sum_Icc_add_two_div_two_pow (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 2) / 2 ^ k) = 4 - ((K : ℝ) + 4) / 2 ^ K := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; push_cast; rw [pow_succ]; ring

/-- Elementary dyadic entropy sum bound $\sum_{k=1}^K 2^{-k} \sqrt{\log(2(2^{2k} + 1))} \le 4$. -/
theorem sum_dyadic_sqrt_log_binaryChain_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 / 2 ^ k : ℝ) * √(Real.log (2 * ((2 ^ (2 * k) + 1 : ℕ) : ℝ)))) ≤
      4 := by
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (1 / 2 ^ k : ℝ) * √(Real.log (2 * ((2 ^ (2 * k) + 1 : ℕ) : ℝ))) ≤ ((k : ℝ) + 2) / 2 ^ k := by
    intro k _
    have hpow_le : 2 * ((2 ^ (2 * k) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      push_cast; rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, pow_succ, pow_succ]; linarith
    have hlog_le : Real.log (2 * ((2 ^ (2 * k) + 1 : ℕ) : ℝ)) ≤ ((k : ℝ) + 2) ^ 2 := by
      have h1 : Real.log (2 * ((2 ^ (2 * k) + 1 : ℕ) : ℝ)) ≤ Real.log ((2 : ℝ) ^ (2 * k + 2)) :=
        Real.log_le_log (by positivity) hpow_le
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
      have h2 : Real.log ((2 : ℝ) ^ (2 * k + 2)) = ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 :=
        Real.log_pow 2 (2 * k + 2)
      have h3 : ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((2 * k + 2 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      have h4 : ((2 * k + 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
        push_cast; nlinarith [sq_nonneg (k : ℝ)]
      linarith
    calc (1 / 2 ^ k : ℝ) * √(Real.log (2 * ((2 ^ (2 * k) + 1 : ℕ) : ℝ)))
        ≤ (1 / 2 ^ k : ℝ) * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_sq (by positivity))) (by positivity)
      _ = ((k : ℝ) + 2) / 2 ^ k := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_Icc_add_two_div_two_pow]; linarith [show 0 ≤ ((K : ℝ) + 4) / 2 ^ K by positivity]

private lemma le_of_dyadic_rem_limit {I B C : ℝ}
    (hstep : ∀ K : ℕ, I ≤ B + C * (1 / 2 : ℝ) ^ K) : I ≤ B :=
  ge_of_tendsto (f := fun K : ℕ ↦ B + C * (1 / 2 : ℝ) ^ K)
    (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C))
    (Eventually.of_forall hstep)

private lemma expect_sup'_abs_normalizedRademacher_le_of_binaryChain_zero_mem
    {α κ : Type*} [Fintype κ] (x : κ → α)
    {ℱ₀ : Finset (α → ℝ)} (h0 : 0 ∈ ℱ₀) (hℱ₀ : IsBinaryChain (ℱ₀ : Set (α → ℝ))) :
    let _ := Classical.decEq κ
    𝔼 ε : κ → ℤˣ, ℱ₀.sup' ⟨0, h0⟩
      (fun f ↦ |normalizedRademacherProcess x f (fun i ↦ ((ε i : ℤ) : ℝ))|) ≤ 24 := by
  intro _
  let μ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure
  let Z : EmpiricalL2 x → (κ → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u)
  have hZ : IsSubgaussianIncrementProcess Z 1 μ :=
    isSubgaussianIncrementProcess_normalizedRademacherProcess x
  have hℱ₀_ne : ℱ₀.Nonempty := ⟨0, h0⟩
  let S : Finset (EmpiricalL2 x) := ℱ₀.map (toEmpiricalL2 x).toEmbedding
  have hS : S.Nonempty := hℱ₀_ne.map
  have hS_coe : (S : Set (EmpiricalL2 x)) = toEmpiricalL2 x '' (ℱ₀ : Set (α → ℝ)) := by
    simp [S]
  have ht₀ : (0 : EmpiricalL2 x) ∈ S := Finset.mem_map.mpr ⟨0, h0, rfl⟩
  have hdiam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1 := by
    intro u hu v hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
    simp only [Equiv.toEmbedding_apply, dist_toEmpiricalL2]
    exact empiricalL2Dist_le_one_of_binaryChain x hℱ₀ hf hg
  have hbr := integral_pi_rademacherMeasure_eq_expect (κ := κ)
    (fun ω ↦ S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|))
  dsimp only at hbr
  have hsup_eq : ∀ ε : κ → ℤˣ,
      S.sup' hS (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) =
        ℱ₀.sup' hℱ₀_ne (fun f ↦ |normalizedRademacherProcess x f (fun i ↦ ((ε i : ℤ) : ℝ))|) :=
    fun ε ↦ le_antisymm (Finset.sup'_le hS _ fun u hu ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu
      simpa only [Z, toEmpiricalL2_symm_zero, normalizedRademacherProcess_zero, sub_zero,
        Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
        Finset.le_sup' (fun g ↦ |normalizedRademacherProcess x g (fun i ↦ ((ε i : ℤ) : ℝ))|) hf)
      (Finset.sup'_le hℱ₀_ne _ fun f hf ↦ by
        have hmem : toEmpiricalL2 x f ∈ S := Finset.mem_map.mpr ⟨f, hf, rfl⟩
        simpa only [Z, toEmpiricalL2_symm_zero, normalizedRademacherProcess_zero, sub_zero,
          Equiv.symm_apply_apply] using Finset.le_sup' (s := S)
          (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) hmem)
  refine le_of_dyadic_rem_limit (C := √(2 * Real.log (2 * S.card))) fun K ↦ ?_
  have hdud := hZ.integral_sup'_abs_sub_le_dyadicSum hS ht₀ zero_lt_one hdiam K
  rw [NNReal.coe_one, mul_one, one_mul, hbr] at hdud
  simp_rw [hsup_eq] at hdud
  have hsum_le : (∑ k ∈ Finset.Icc 1 K, (1 / 2 ^ k : ℝ) * √(Real.log (2 *
      ((Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k)) (S : Set (EmpiricalL2 x))).toNat : ℝ))))
      ≤ 4 := by
    refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (by positivity)).trans (sum_dyadic_sqrt_log_binaryChain_le K)
    have hcov_pos : 0 < (Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k))
        (S : Set (EmpiricalL2 x))).toNat := by
      have hpos : 0 < Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k)) (S : Set (EmpiricalL2 x)) :=
        Metric.coveringNumber_pos_iff.mpr (Finset.coe_nonempty.mpr hS)
      have htop : Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k)) (S : Set (EmpiricalL2 x)) ≠ ⊤ :=
        ((Metric.coveringNumber_le_encard_self _).trans_lt
          (Set.encard_lt_top_iff.mpr S.finite_toSet)).ne
      exact Nat.pos_of_ne_zero fun h0_nat ↦
        hpos.ne' ((ENat.natCast_toNat htop).symm.trans (congrArg Nat.cast h0_nat))
    have hcov_le : (Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k))
        (S : Set (EmpiricalL2 x))).toNat ≤ 2 ^ (2 * k) + 1 := by
      rw [hS_coe]
      exact ENat.toNat_le_of_le_natCast
        (coveringNumber_toEmpiricalL2_binaryChain_dyadic_le x hℱ₀ k)
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hcov_le) zero_le_two)
  refine hdud.trans ?_
  have h1 : 6 * (∑ k ∈ Finset.Icc 1 K, (1 / 2 ^ k : ℝ) * √(Real.log (2 *
      ((Metric.coveringNumber (Real.toNNReal (1 / 2 ^ k))
        (S : Set (EmpiricalL2 x))).toNat : ℝ)))) ≤ 24 := by linarith
  have h2 : (1 / 2 ^ K : ℝ) * √(2 * Real.log (2 * S.card)) =
      √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K := by rw [one_div_pow]; ring
  linarith

/-- **Dimension-free empirical Rademacher chaining bound for finite binary chains**:
for every finite binary chain $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$, nonempty finite
index type $\kappa$, and sample $x : \kappa \to \alpha$,
$$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{F}) \le \frac{24}{\sqrt{|\kappa|}}.$$ -/
theorem absEmpiricalRademacherComplexity_le_of_binaryChain {α κ : Type*} [Fintype κ] [Nonempty κ]
    {ℱ : Finset (α → ℝ)} (hℱ : IsBinaryChain (ℱ : Set (α → ℝ))) (x : κ → α) :
    absEmpiricalRademacherComplexity (ℱ : Set (α → ℝ)) x ≤ 24 / √(Fintype.card κ : ℝ) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · simp only [Finset.coe_empty, absEmpiricalRademacherComplexity_empty]; positivity
  let ℱ₀ : Finset (α → ℝ) := insert 0 ℱ
  have hℱ₀_bin : IsBinaryChain (ℱ₀ : Set (α → ℝ)) := by
    simpa only [ℱ₀, Finset.coe_insert] using hℱ.insert_zero
  have hℱ₀_rad : absEmpiricalRademacherComplexity (ℱ₀ : Set (α → ℝ)) x ≤
      24 / √(Fintype.card κ : ℝ) := by
    have hexp := expect_sup'_abs_normalizedRademacher_le_of_binaryChain_zero_mem x
      (Finset.mem_insert_self 0 ℱ) hℱ₀_bin
    dsimp only at hexp
    have hpos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
    have hinv_eq : ((Fintype.card κ : ℕ) : ℝ)⁻¹ =
        (√(Fintype.card κ : ℝ))⁻¹ * (√(Fintype.card κ : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    have hcard_norm : ∀ (f : α → ℝ) (ε : κ → ℤˣ),
        |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)| =
          (√(Fintype.card κ : ℝ))⁻¹ * |normalizedRademacherProcess x f (fun i ↦ ((ε i : ℤ) : ℝ))| :=
      fun f ε ↦ by
        rw [hinv_eq, mul_assoc, ← normalizedRademacherProcess_def, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hℱ₀_ne : ℱ₀.Nonempty := ⟨0, Finset.mem_insert_self 0 ℱ⟩
    rw [absEmpiricalRademacherComplexity_def]
    refine (Finset.expect_congr rfl fun _ _ ↦
      (Finset.sup'_eq_csSup_image ℱ₀ hℱ₀_ne _).symm).trans_le ?_
    simp_rw [hcard_norm, ← Finset.mul₀_sup' (inv_nonneg.mpr (Real.sqrt_nonneg _)) _ ℱ₀ hℱ₀_ne,
      ← Finset.mul_expect]
    exact (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
      (by ring)
  refine (absEmpiricalRademacherComplexity_mono (Finset.coe_subset.mpr (Finset.subset_insert 0 ℱ))
    ⟨1, fun g hg i ↦ hℱ₀_bin.abs_le_one (Finset.mem_coe.mpr hg) (x i)⟩).trans hℱ₀_rad

/-- **Dimension-free empirical Rademacher chaining bound for arbitrary binary chains**:
for every (possibly infinite or uncountable) binary chain $\mathcal{F} \subseteq (\alpha \to
\mathbb{R})$, nonempty finite index type $\kappa$, and sample $x : \kappa \to \alpha$,
$$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{F}) \le \frac{24}{\sqrt{|\kappa|}}.$$ -/
theorem IsBinaryChain.absEmpiricalRademacherComplexity_le {α κ : Type*} [Fintype κ] [Nonempty κ]
    {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) (x : κ → α) :
    absEmpiricalRademacherComplexity ℱ x ≤ 24 / √(Fintype.card κ : ℝ) := by
  classical
  let eval : (α → ℝ) → (κ → ℝ) := fun f i ↦ f (x i)
  let B : Finset (κ → ℝ) :=
    (Finset.univ : Finset κ).powerset.image fun s i ↦ if i ∈ s then (1 : ℝ) else 0
  have hfin : (eval '' ℱ).Finite := B.finite_toSet.subset (by
    rintro _ ⟨f, hf, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Finset.univ.filter fun i ↦ f (x i) = 1,
      Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩)
    ext i; rcases hℱ.zero_or_one hf (x i) with h0 | h1
    · simp [eval, h0]
    · simp [eval, h1])
  let E : Finset (κ → ℝ) := hfin.toFinset
  have hex : ∀ v ∈ E, ∃ f ∈ ℱ, eval f = v := fun v hv ↦ hfin.mem_toFinset.mp hv
  let repE : ∀ v : κ → ℝ, v ∈ E → α → ℝ := fun v hv ↦ (hex v hv).choose
  let ℱ₀ : Finset (α → ℝ) := E.attach.image fun v ↦ repE v.val v.property
  have hℱ₀_sub : (ℱ₀ : Set (α → ℝ)) ⊆ ℱ := fun f hf ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    exact (hex v.val v.property).choose_spec.1
  have himg_eq : eval '' (ℱ₀ : Set (α → ℝ)) = eval '' ℱ := by
    refine Subset.antisymm (image_mono hℱ₀_sub) fun v hv ↦ ?_
    have hvE : v ∈ E := hfin.mem_toFinset.mpr hv
    exact ⟨repE v hvE, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v, hvE⟩,
      Finset.mem_attach E _, rfl⟩), (hex v hvE).choose_spec.2⟩
  rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, ← himg_eq,
    ← absEmpiricalRademacherComplexity_eq_absRademacherComplexity]
  exact absEmpiricalRademacherComplexity_le_of_binaryChain (hℱ.mono hℱ₀_sub) x

/-- **Dimension-free population Rademacher chaining bound** for finite measurable binary chains. -/
theorem absPopulationRademacherComplexity_le_of_binaryChain {α κ : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {ℱ : Finset (α → ℝ)} (hℱ : IsBinaryChain (ℱ : Set (α → ℝ)))
    (hm : ∀ f ∈ ℱ, Measurable f) :
    absPopulationRademacherComplexity κ P (ℱ : Set (α → ℝ)) ≤ 24 / √(Fintype.card κ : ℝ) := by
  have hi : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm f hf).aestronglyMeasurable 1
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hℱ.abs_le_one (Finset.mem_coe.mpr hf) a))
  rw [absPopulationRademacherComplexity_def]
  refine (integral_mono (integrable_absEmpiricalRademacherComplexity_finset P hm hi)
    (integrable_const _) fun x ↦ absEmpiricalRademacherComplexity_le_of_binaryChain hℱ x).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- **Dimension-free expected empirical discrepancy bound for finite binary chains**:
$$\mathbb{E}_{P^{\otimes \kappa}}\bigl[\|\hat{P}_X - P\|_{\mathcal{F}}\bigr] \le
\frac{48}{\sqrt{|\kappa|}}.$$ -/
theorem integral_empiricalSupDiscrepancy_le_of_binaryChain {α κ : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {ℱ : Finset (α → ℝ)} (hℱ : IsBinaryChain (ℱ : Set (α → ℝ)))
    (hm : ∀ f ∈ ℱ, Measurable f) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x ∂Measure.pi (fun _ : κ ↦ P) ≤
      48 / √(Fintype.card κ : ℝ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · simp only [Finset.coe_empty, empiricalSupDiscrepancy_empty, integral_zero]; positivity
  have hi : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm f hf).aestronglyMeasurable 1
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hℱ.abs_le_one (Finset.mem_coe.mpr hf) a))
  refine (integral_empiricalSupDiscrepancy_finset_le P hℱ_ne hm hi).trans ?_
  calc 2 * absPopulationRademacherComplexity κ P (ℱ : Set (α → ℝ))
      ≤ 2 * (24 / √(Fintype.card κ : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (absPopulationRademacherComplexity_le_of_binaryChain P hℱ hm) zero_le_two
    _ = 48 / √(Fintype.card κ : ℝ) := by ring

/-- **Dimension-free expected empirical discrepancy bound for countable measurable binary chains**:
$$\mathbb{E}_{P^{\otimes \kappa}}\bigl[\|\hat{P}_X - P\|_{\mathcal{F}}\bigr] \le
\frac{48}{\sqrt{|\kappa|}}.$$ -/
theorem IsBinaryChain.integral_empiricalSupDiscrepancy_le_of_countable {α κ : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {ℱ : Set (α → ℝ)} (hℱ : IsBinaryChain ℱ) (hcount : ℱ.Countable)
    (hm : ∀ f ∈ ℱ, Measurable f) :
    ∫ x : κ → α, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : κ ↦ P) ≤
      48 / √(Fintype.card κ : ℝ) := by
  refine (integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P hcount hm zero_le_one
    (fun _ hf a ↦ hℱ.abs_le_one hf a)).trans ?_
  rw [absPopulationRademacherComplexity_def]
  have hint_rad := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := κ) P hcount hm
    zero_le_one (fun _ hf a ↦ hℱ.abs_le_one hf a)
  have hpop : ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi (fun _ : κ ↦ P) ≤
      24 / √(Fintype.card κ : ℝ) := by
    refine (integral_mono hint_rad (integrable_const _) fun x ↦
      hℱ.absEmpiricalRademacherComplexity_le x).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  exact (mul_le_mul_of_nonneg_left hpop zero_le_two).trans_eq (by ring)

private lemma integral_empiricalSupDiscrepancy_range_of_binaryChain {α κ : Type*}
    [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {g : α → α → ℝ} (hg : IsBinaryChain (Set.range g)) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (Set.range g) x
        ∂Measure.pi (fun _ : κ ↦ P) ≤ 48 / √(Fintype.card κ : ℝ) := by
  classical
  let _ := Fintype.ofFinite α
  let ℱ : Finset (α → ℝ) := Finset.univ.image g
  have hcoe : (ℱ : Set (α → ℝ)) = Set.range g := by simp [ℱ]
  have hne : ℱ.Nonempty := Finset.univ_nonempty.image g
  have hbin : IsBinaryChain (ℱ : Set (α → ℝ)) := by rwa [hcoe]
  have hm : ∀ f ∈ ℱ, Measurable f := fun _ _ ↦ Measurable.of_discrete
  have hi : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm f hf).aestronglyMeasurable 1
      (ae_of_all P fun a ↦
        (Real.norm_eq_abs _).trans_le (hbin.abs_le_one (Finset.mem_coe.mpr hf) a))
  rw [← hcoe]
  refine (integral_empiricalSupDiscrepancy_finset_le P hne hm hi).trans ?_
  exact (mul_le_mul_of_nonneg_left (absPopulationRademacherComplexity_le_of_binaryChain P hbin hm)
    zero_le_two).trans_eq (by ring)

/-- **Dimension-free expected empirical discrepancy over linear-order upset indicators** on a
finite measurable singleton space $(\alpha, P)$ with arbitrary linear order `r`. -/
theorem integral_empiricalSupDiscrepancy_linearOrderUpset_le {α κ : Type*}
    [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ] (r : LinearOrder α) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (Set.range (linearOrderUpsetIndicator r)) x
        ∂Measure.pi (fun _ : κ ↦ P) ≤ 48 / √(Fintype.card κ : ℝ) :=
  integral_empiricalSupDiscrepancy_range_of_binaryChain P
    (isBinaryChain_range_linearOrderUpsetIndicator r)

/-- **Dimension-free expected empirical discrepancy over linear-order downset indicators** on a
finite measurable singleton space $(\alpha, P)$ with arbitrary linear order `r`. -/
theorem integral_empiricalSupDiscrepancy_linearOrderDownset_le {α κ : Type*}
    [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ] (r : LinearOrder α) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (Set.range (linearOrderDownsetIndicator r)) x
        ∂Measure.pi (fun _ : κ ↦ P) ≤ 48 / √(Fintype.card κ : ℝ) :=
  integral_empiricalSupDiscrepancy_range_of_binaryChain P
    (isBinaryChain_range_linearOrderDownsetIndicator r)

/-- **Dimension-free expected empirical discrepancy over closed left half-rays**
$\{\mathbf{1}_{(-\infty, y]} : y \in \alpha\}$ on a finite linearly ordered space $(\alpha, P)$. -/
theorem integral_empiricalSupDiscrepancy_Iic_le {α κ : Type*}
    [Finite α] [Nonempty α] [LinearOrder α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ] :
    ∫ x : κ → α,
        empiricalSupDiscrepancy P (Set.range fun y : α ↦ (Set.Iic y).indicator (1 : α → ℝ)) x
        ∂Measure.pi (fun _ : κ ↦ P) ≤ 48 / √(Fintype.card κ : ℝ) :=
  integral_empiricalSupDiscrepancy_range_of_binaryChain P isBinaryChain_range_indicator_Iic

private noncomputable def ratSeqDecreasingAbove (y : ℝ) :
    ∀ n : ℕ, {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) < y + 1 / ((n : ℝ) + 1)}
  | 0 =>
    let h := exists_rat_btwn (lt_add_one y)
    ⟨h.choose, h.choose_spec.1, by linarith [h.choose_spec.2]⟩
  | n + 1 =>
    let prev := ratSeqDecreasingAbove y n
    let h := exists_rat_btwn (lt_min prev.property.1 (lt_add_of_pos_right y (by positivity :
      (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))))
    ⟨h.choose, h.choose_spec.1, lt_of_lt_of_le h.choose_spec.2 (min_le_right _ _)⟩

private lemma ratSeqDecreasingAbove_strictAnti (y : ℝ) :
    StrictAnti (fun n ↦ (ratSeqDecreasingAbove y n : ℚ)) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hlt := (exists_rat_btwn (lt_min (ratSeqDecreasingAbove y n).property.1
      (lt_add_of_pos_right y (by positivity :
        (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))))).choose_spec.2
    exact Rat.cast_lt.mp (lt_of_lt_of_le hlt (min_le_left _ _))

private lemma ratSeqDecreasingAbove_lt_add (y : ℝ) (n : ℕ) :
    ((ratSeqDecreasingAbove y n : ℚ) : ℝ) < y + 1 / ((n : ℝ) + 1) :=
  (ratSeqDecreasingAbove y n).property.2

/-- **Dimension-free expected empirical discrepancy over real closed left half-rays**:
for every Borel probability measure $P$ on $\mathbb{R}$ and nonempty finite index type $\kappa$,
$$\mathbb{E}_{P^{\otimes \kappa}}\!\left[\sup_{y \in \mathbb{R}}
\bigl|\hat{P}_X(-\infty, y] - P(-\infty, y]\bigr|\right] \le \frac{48}{\sqrt{|\kappa|}}.$$ -/
theorem integral_empiricalSupDiscrepancy_real_Iic_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∫ x : κ → ℝ,
        empiricalSupDiscrepancy P (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) x
        ∂Measure.pi (fun _ : κ ↦ P) ≤ 48 / √(Fintype.card κ : ℝ) := by
  let ℱ : Set (ℝ → ℝ) := Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)
  let ℱℚ : Set (ℝ → ℝ) := Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)
  have hℱ_bin : IsBinaryChain ℱ := isBinaryChain_range_indicator_Iic
  have hℱℚ_sub : ℱℚ ⊆ ℱ := by rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩
  have hℱℚ_meas : ∀ f ∈ ℱℚ, Measurable f := by
    rintro _ ⟨q, rfl⟩; exact measurable_one.indicator measurableSet_Iic
  have hbdd_ℱ : ∀ x : κ → ℝ,
      BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱ) := fun x ↦
    ⟨1, by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact abs_empiricalExpectation_sub_integral_le_of_osc P
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (fun a b ↦ hℱ_bin.abs_sub_le_one ⟨y, rfl⟩ a b) x⟩
  have hbdd_ℱℚ : ∀ x : κ → ℝ,
      BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱℚ) := fun x ↦
    (hbdd_ℱ x).mono (Set.image_mono hℱℚ_sub)
  have heq_disc : ∀ x : κ → ℝ, empiricalSupDiscrepancy P ℱ x = empiricalSupDiscrepancy P ℱℚ x := by
    intro x
    refine le_antisymm ?_ (empiricalSupDiscrepancy_mono hℱℚ_sub (hbdd_ℱ x))
    rw [empiricalSupDiscrepancy_le_iff (empiricalSupDiscrepancy_nonneg P ℱℚ x) (hbdd_ℱ x)]
    rintro _ ⟨y, rfl⟩
    let q : ℕ → ℚ := fun n ↦ (ratSeqDecreasingAbove y n : ℚ)
    have hq_gt : ∀ n : ℕ, y < (q n : ℝ) := fun n ↦ (ratSeqDecreasingAbove y n).property.1
    have hq_anti : Antitone (fun n ↦ (q n : ℝ)) := fun m n hmn ↦
      Rat.cast_le.mpr ((ratSeqDecreasingAbove_strictAnti y).antitone hmn)
    have h_inter : (⋂ n : ℕ, Set.Iic (q n : ℝ)) = Set.Iic y := by
      ext a; simp only [Set.mem_iInter, Set.mem_Iic]
      refine ⟨fun ha ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun ha n ↦ ha.trans (hq_gt n).le⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact (ha N).trans (by linarith [ratSeqDecreasingAbove_lt_add y N])
    have htend_emp : Tendsto
        (fun n ↦ empiricalExpectation x ((Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ)))
        atTop (𝓝 (empiricalExpectation x ((Set.Iic y).indicator (1 : ℝ → ℝ)))) := by
      refine tendsto_const_nhds.congr' ?_
      have hcoord : ∀ i : κ, ∀ᶠ n : ℕ in atTop,
          (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) (x i) =
            (Set.Iic y).indicator (1 : ℝ → ℝ) (x i) := fun i ↦ by
        rcases le_or_gt (x i) y with hxy | hyx
        · exact Eventually.of_forall fun n ↦ by
            rw [Set.indicator_of_mem (hxy.trans (hq_gt n).le), Set.indicator_of_mem hxy]
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hyx)
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have hq_lt_x : (q n : ℝ) < x i := (ratSeqDecreasingAbove_lt_add y n).trans_le <| by
            have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
            linarith
          rw [Set.indicator_of_notMem (not_le.mpr hq_lt_x),
            Set.indicator_of_notMem (not_le.mpr hyx)]
      filter_upwards [(Filter.eventually_all.mpr hcoord)] with n hn
      rw [empiricalExpectation_def, empiricalExpectation_def]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (hn i).symm)
    have htend_int : Tendsto
        (fun n ↦ ∫ a, (Set.Iic (q n : ℝ)).indicator (1 : ℝ → ℝ) a ∂P)
        atTop (𝓝 (∫ a, (Set.Iic y).indicator (1 : ℝ → ℝ) a ∂P)) := by
      simp_rw [integral_indicator_one measurableSet_Iic, measureReal_def]
      have hmeas_tend : Tendsto (P ∘ fun n : ℕ ↦ Set.Iic (q n : ℝ)) atTop
          (𝓝 (P (Set.Iic y))) := by
        simpa only [h_inter] using tendsto_measure_iInter_atTop
          (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
          (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (hq_anti hmn)) ⟨0, measure_ne_top P _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top P (Set.Iic y))).comp hmeas_tend
    exact le_of_tendsto ((htend_emp.sub htend_int).abs)
      (Eventually.of_forall fun n ↦ abs_sub_le_empiricalSupDiscrepancy (hbdd_ℱℚ x) ⟨q n, rfl⟩)
  have hint_eq : (∫ x : κ → ℝ, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : κ ↦ P)) =
      ∫ x : κ → ℝ, empiricalSupDiscrepancy P ℱℚ x ∂Measure.pi (fun _ : κ ↦ P) :=
    integral_congr_ae (ae_of_all _ heq_disc)
  rw [show (Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ)) = ℱ from rfl, hint_eq]
  exact (hℱ_bin.mono hℱℚ_sub).integral_empiricalSupDiscrepancy_le_of_countable P
    (Set.countable_range _) hℱℚ_meas

end ThresholdChainingBounds

/-! ### 4. `[Nontrivial]` Positive and Negative Separation Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive and negative separation witness for binary chains and threshold
indicators:
1. On `Fin 3` (`Nontrivial`), the linear-order downset indicator class `ℱ_chain` forms a binary
   chain with nontrivial empirical $L^2$ covering number $> 1$ at $r = 1/2$ and bounded by $5$, and
   satisfies the dimension-free $24 / \sqrt{3}$ Rademacher chaining bound.
2. On `Fin 2` (`Nontrivial`), the pair `{e₀, e₁}` of distinct coordinate indicators is
   $\{0, 1\}$-valued yet fails `IsBinaryChain` and violates
   $d_{2, x}(f, g)^2 = |\hat{P}_x(f) - \hat{P}_x(g)|$. -/
theorem exists_nontrivial_binaryChain_separation :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧
      (∃ ℱ_pos : Finset (Fin 3 → ℝ),
        IsBinaryChain (ℱ_pos : Set (Fin 3 → ℝ)) ∧
        (1 : ℕ∞) < Metric.coveringNumber (Real.toNNReal (1 / 2))
          (toEmpiricalL2 (id : Fin 3 → Fin 3) '' (ℱ_pos : Set (Fin 3 → ℝ))) ∧
        Metric.coveringNumber (Real.toNNReal (1 / 2))
          (toEmpiricalL2 (id : Fin 3 → Fin 3) '' (ℱ_pos : Set (Fin 3 → ℝ))) ≤ (5 : ℕ∞) ∧
        0 < absEmpiricalRademacherComplexity (ℱ_pos : Set (Fin 3 → ℝ)) (id : Fin 3 → Fin 3) ∧
        absEmpiricalRademacherComplexity (ℱ_pos : Set (Fin 3 → ℝ)) (id : Fin 3 → Fin 3) ≤
          24 / √(Fintype.card (Fin 3) : ℝ)) ∧
      (∃ ℱ_neg : Finset (Fin 2 → ℝ),
        (∀ f ∈ ℱ_neg, ∀ a : Fin 2, f a = 0 ∨ f a = 1) ∧
        ¬ IsBinaryChain (ℱ_neg : Set (Fin 2 → ℝ)) ∧
        ∃ f ∈ ℱ_neg, ∃ g ∈ ℱ_neg,
          empiricalL2Dist (id : Fin 2 → Fin 2) f g ^ 2 ≠
            |empiricalExpectation (id : Fin 2 → Fin 2) f -
              empiricalExpectation (id : Fin 2 → Fin 2) g|) := by
  classical
  let r3 : LinearOrder (Fin 3) := inferInstance
  let ℱ_pos : Finset (Fin 3 → ℝ) := Finset.univ.image (linearOrderDownsetIndicator r3)
  have hpos_coe : (ℱ_pos : Set (Fin 3 → ℝ)) = Set.range (linearOrderDownsetIndicator r3) := by
    simp [ℱ_pos]
  have hpos_bin : IsBinaryChain (ℱ_pos : Set (Fin 3 → ℝ)) :=
    hpos_coe ▸ isBinaryChain_range_linearOrderDownsetIndicator r3
  let rhalf : ℝ≥0 := Real.toNNReal (1 / 2)
  have hcov_le : Metric.coveringNumber rhalf
      (toEmpiricalL2 (id : Fin 3 → Fin 3) '' (ℱ_pos : Set (Fin 3 → ℝ))) ≤ (5 : ℕ∞) := by
    refine (coveringNumber_toEmpiricalL2_binaryChain_le (id : Fin 3 → Fin 3) hpos_bin
      (Real.toNNReal_pos.mpr (by norm_num) : (0 : ℝ≥0) < rhalf)).trans ?_
    have hfl : Nat.floor (1 / (rhalf : ℝ) ^ 2) + 1 = 5 := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    exact_mod_cast hfl.le
  have hcov_gt : (1 : ℕ∞) < Metric.coveringNumber rhalf
      (toEmpiricalL2 (id : Fin 3 → Fin 3) '' (ℱ_pos : Set (Fin 3 → ℝ))) := by
    by_contra! hle
    let A : Set (EmpiricalL2 (id : Fin 3 → Fin 3)) :=
      toEmpiricalL2 (id : Fin 3 → Fin 3) '' (ℱ_pos : Set (Fin 3 → ℝ))
    have htop : Metric.coveringNumber rhalf A ≠ ⊤ :=
      ((Metric.coveringNumber_le_encard_self A).trans_lt
        (Set.encard_lt_top_iff.mpr ((ℱ_pos.finite_toSet).image _))).ne
    have hcov_le_one : Metric.coveringNumber rhalf A ≤ 1 := hle
    have hA_ne : A.Nonempty := ⟨toEmpiricalL2 id (linearOrderDownsetIndicator r3 0),
      mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))⟩
    have hcov_eq : Metric.coveringNumber rhalf A = 1 :=
      le_antisymm hcov_le_one (Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr hA_ne))
    obtain ⟨C, hC_sub, _, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber htop
    rw [hcov_eq] at hC_card
    obtain ⟨c, rfl⟩ := Set.encard_eq_one.mp hC_card
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC_cov
    have hd : ∀ z : Fin 3,
        dist (toEmpiricalL2 (id : Fin 3 → Fin 3) (linearOrderDownsetIndicator r3 z)) c ≤
          (1 / 2 : ℝ) := fun z ↦ by
      have hmem := hC_cov (mem_image_of_mem _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ z))))
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
        Metric.mem_closedBall] at hmem
      rwa [Real.coe_toNNReal _ (by norm_num)] at hmem
    obtain ⟨f, hf, rfl⟩ := hC_sub (Set.mem_singleton c)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    have hsq_le : ∀ z : Fin 3,
        empiricalL2Dist (id : Fin 3 → Fin 3)
          (linearOrderDownsetIndicator r3 z) (linearOrderDownsetIndicator r3 y) ^ 2 ≤ 1 / 4 :=
      fun z ↦ (pow_le_pow_left₀ (empiricalL2Dist_nonneg _ _ _)
        (by simpa only [dist_toEmpiricalL2] using hd z) 2).trans_eq (by norm_num)
    have heval : ∀ y i : Fin 3,
        linearOrderDownsetIndicator r3 y i = if i.val < y.val then 1 else 0 := fun y i ↦ by
      rw [linearOrderDownsetIndicator_def]
      by_cases hlt : i.val < y.val <;> simp [hlt, Fin.lt_def, r3]
    fin_cases y
    · have h := hsq_le 1
      rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_three] at h
      simp only [Fin.isValue, id_eq, heval] at h; norm_num at h
    · have h := hsq_le 0
      rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_three] at h
      simp only [Fin.isValue, id_eq, heval] at h; norm_num at h
    · have h := hsq_le 0
      rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_three] at h
      simp only [Fin.isValue, id_eq, heval] at h; norm_num at h
  have hrad_pos : 0 < absEmpiricalRademacherComplexity (ℱ_pos : Set (Fin 3 → ℝ))
      (id : Fin 3 → Fin 3) := by
    have hmem1 : linearOrderDownsetIndicator r3 1 ∈ (ℱ_pos : Set (Fin 3 → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
    refine lt_of_lt_of_le ?_ (absEmpiricalRademacherComplexity_mono
      (Set.singleton_subset_iff.mpr hmem1)
      ⟨1, fun f hf i ↦ hpos_bin.abs_le_one hf i⟩ (x := (id : Fin 3 → Fin 3)))
    rw [absEmpiricalRademacherComplexity_def]
    simp only [Set.image_singleton, csSup_singleton, Fintype.card_fin, Nat.cast_ofNat,
      Fin.sum_univ_three, id_eq]
    have hterm : ∀ ε : Fin 3 → ℤˣ,
        |(3 : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * linearOrderDownsetIndicator r3 1 0 +
          ((ε 1 : ℤ) : ℝ) * linearOrderDownsetIndicator r3 1 1 +
          ((ε 2 : ℤ) : ℝ) * linearOrderDownsetIndicator r3 1 2)| = 1 / 3 := fun ε ↦ by
      rw [linearOrderDownsetIndicator_of_lt (by decide : (0 : Fin 3) < 1),
        linearOrderDownsetIndicator_self r3 1,
        linearOrderDownsetIndicator_of_le (by decide : (1 : Fin 3) ≤ 2),
        mul_one, mul_zero, mul_zero, add_zero, add_zero, abs_mul]
      rcases Int.units_eq_one_or (ε 0) with hε | hε <;> simp [hε]
    rw [Finset.expect_congr rfl fun ε _ ↦ hterm ε]; simp [Finset.expect_const]
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let ℱ_neg : Finset (Fin 2 → ℝ) := {e₀, e₁}
  have hneg_bin : ∀ f ∈ ℱ_neg, ∀ a : Fin 2, f a = 0 ∨ f a = 1 := fun f hf a ↦ by
    simp only [ℱ_neg, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> fin_cases a <;> simp [e₀, e₁]
  have hneg_not_chain : ¬ IsBinaryChain (ℱ_neg : Set (Fin 2 → ℝ)) := fun hc ↦ by
    rcases hc.le_or_ge (by simp [ℱ_neg] : e₀ ∈ (ℱ_neg : Set (Fin 2 → ℝ)))
        (by simp [ℱ_neg] : e₁ ∈ (ℱ_neg : Set (Fin 2 → ℝ))) with h01 | h10
    · have h := h01 0; norm_num [e₀, e₁] at h
    · have h := h10 1; norm_num [e₀, e₁] at h
  have hneg_dist : empiricalL2Dist (id : Fin 2 → Fin 2) e₀ e₁ ^ 2 ≠
      |empiricalExpectation (id : Fin 2 → Fin 2) e₀ -
        empiricalExpectation (id : Fin 2 → Fin 2) e₁| := by
    rw [empiricalL2Dist_sq, empiricalExpectation_def, empiricalExpectation_def,
      empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]; norm_num [e₀, e₁]
  refine ⟨inferInstance, inferInstance,
    ⟨ℱ_pos, hpos_bin, hcov_gt, hcov_le, hrad_pos,
      absEmpiricalRademacherComplexity_le_of_binaryChain hpos_bin id⟩,
    ⟨ℱ_neg, hneg_bin, hneg_not_chain, e₀, by simp [ℱ_neg], e₁, by simp [ℱ_neg], hneg_dist⟩⟩
end Witnesses
end ProbabilityTheory
