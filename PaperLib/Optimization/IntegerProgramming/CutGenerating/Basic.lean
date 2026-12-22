module

public import PaperLib.Analysis.Subadditive.Basic
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Foundations of Pure-Integer Cut-Generating Functions

Foundational theory of pure-integer cut-generating functions (CGFs) on affine lattices
$b + \mathbb{Z}^\iota$ and truncated affine lattices $b + \mathbb{Z}_+^\iota$:

1. **Lattices, feasible sets, and scalar helpers**: `intCastVec`,
   `natCastVec`, `affineLattice`, `truncatedAffineLattice`, `integerFeasibleSet`, `scalarLift`,
   `scalarConst`.
2. **CGF hierarchy**: `IsCutGeneratingFunction`,
   `ValidLinearIneq`, `IsMinimalCGF`, `IsStronglyMinimalCGF`, `IsExtremeCGF`,
   `IsExtremeContinuousCGF`.
3. **Gomory–Johnson and Cornuéjols–Yıldız characterizations** (
 ): `isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF`,
   `isStronglyMinimalCGF_affineLattice_iff`, `periodic_intCastVec_of_subadditive`,
   `isStronglyMinimalCGF_truncatedAffineLattice_iff`, and convexity/unit-bound corollaries.
4. **Hamel-basis obstruction, ambient extremality, and Gomory tent**
: `not_isExtremeCGF_affineLattice`,
   `not_isExtremeCGF_truncatedAffineLattice`, conic non-domination for `IsExtremeContinuousCGF` and
   sign-constrained `Set.extremePoints ℝ`, `gomoryTent`, and `[Nontrivial]` witnesses on
   $\mathrm{Fin}\, 2 \to \mathbb{R}$.
-/

public section

namespace PaperLib.Optimization.CutGenerating

open Filter Set
open scoped Pointwise Topology

/-! ### 1. Lattices, feasible sets, and scalar helpers -/

section Lattices

variable {ι : Type*}

/-- Coordinatewise integer embedding $\mathbb{Z}^\iota \to \mathbb{R}^\iota$. -/
def intCastVec (z : ι → ℤ) : ι → ℝ := fun i ↦ (z i : ℝ)

lemma intCastVec_def (z : ι → ℤ) : intCastVec z = fun i ↦ (z i : ℝ) := by rfl

@[simp, grind =] lemma intCastVec_apply (z : ι → ℤ) (i : ι) : intCastVec z i = (z i : ℝ) := by rfl

@[simp] lemma intCastVec_zero : intCastVec (0 : ι → ℤ) = 0 := by ext i; simp

@[simp] lemma intCastVec_add (z₁ z₂ : ι → ℤ) :
    intCastVec (z₁ + z₂) = intCastVec z₁ + intCastVec z₂ := by ext i; simp

@[simp] lemma intCastVec_neg (z : ι → ℤ) : intCastVec (-z) = -intCastVec z := by ext i; simp

@[simp] lemma intCastVec_sub (z₁ z₂ : ι → ℤ) :
    intCastVec (z₁ - z₂) = intCastVec z₁ - intCastVec z₂ := by ext i; simp

/-- `intCastVec` is injective. -/
theorem intCastVec_injective : Function.Injective (intCastVec : (ι → ℤ) → (ι → ℝ)) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h i

/-- Coordinatewise natural-number embedding $\mathbb{N}^\iota \to \mathbb{R}^\iota$. -/
def natCastVec (z : ι → ℕ) : ι → ℝ := fun i ↦ (z i : ℝ)

lemma natCastVec_def (z : ι → ℕ) : natCastVec z = fun i ↦ (z i : ℝ) := by rfl

@[simp, grind =] lemma natCastVec_apply (z : ι → ℕ) (i : ι) : natCastVec z i = (z i : ℝ) := by rfl

@[simp] lemma natCastVec_zero : natCastVec (0 : ι → ℕ) = 0 := by ext i; simp

@[simp] lemma natCastVec_add (z₁ z₂ : ι → ℕ) :
    natCastVec (z₁ + z₂) = natCastVec z₁ + natCastVec z₂ := by ext i; simp

lemma natCastVec_eq_intCastVec (z : ι → ℕ) :
    natCastVec z = intCastVec (fun i ↦ (z i : ℤ)) := by ext i; simp

/-- The affine lattice $b + \mathbb{Z}^\iota \subseteq \mathbb{R}^\iota$. -/
def affineLattice (b : ι → ℝ) : Set (ι → ℝ) := {x | ∃ z : ι → ℤ, x = b + intCastVec z}

lemma affineLattice_def (b : ι → ℝ) :
    affineLattice b = {x | ∃ z : ι → ℤ, x = b + intCastVec z} := by rfl

@[grind =] lemma mem_affineLattice_iff {b x : ι → ℝ} :
    x ∈ affineLattice b ↔ ∃ z : ι → ℤ, x = b + intCastVec z := Iff.rfl

lemma self_mem_affineLattice (b : ι → ℝ) : b ∈ affineLattice b := ⟨0, by simp⟩

/-- The affine lattice $b + \mathbb{Z}^\iota$ equals `b +ᵥ Set.range intCastVec`. -/
theorem affineLattice_eq_vadd_range_intCastVec (b : ι → ℝ) :
    affineLattice b = b +ᵥ Set.range (intCastVec : (ι → ℤ) → (ι → ℝ)) := by
  ext x; simp only [mem_affineLattice_iff, Set.mem_vadd_set, Set.mem_range, vadd_eq_add]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨intCastVec z, ⟨z, rfl⟩, hz.symm⟩, fun ⟨_, ⟨z, rfl⟩, h⟩ ↦ ⟨z, h.symm⟩⟩

/-- $0 \notin b + \mathbb{Z}^\iota$ if and only if $b \notin \mathbb{Z}^\iota$. -/
theorem zero_notMem_affineLattice_iff {b : ι → ℝ} :
    (0 : ι → ℝ) ∉ affineLattice b ↔ b ∉ Set.range (intCastVec : (ι → ℤ) → (ι → ℝ)) := by
  simp only [mem_affineLattice_iff, Set.mem_range, not_exists]
  exact ⟨fun h z hz ↦ h (-z) (by rw [← hz, intCastVec_neg, add_neg_cancel]),
    fun h z hz ↦ h (-z) (by rw [intCastVec_neg]; exact (eq_neg_of_add_eq_zero_left hz.symm).symm)⟩

/-- Shifting $b$ by an integer vector leaves `affineLattice b` unchanged. -/
theorem affineLattice_eq_of_sub_mem_range_intCastVec {b b' : ι → ℝ}
    (h : b' - b ∈ Set.range (intCastVec : (ι → ℤ) → (ι → ℝ))) :
    affineLattice b' = affineLattice b := by
  rcases h with ⟨w, hw⟩; have hb' : b' = b + intCastVec w := eq_add_of_sub_eq' hw.symm
  ext x; simp only [mem_affineLattice_iff, hb']
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨w + z, by rw [hz, add_assoc, intCastVec_add]⟩,
    fun ⟨z, hz⟩ ↦ ⟨z - w, by rw [hz, intCastVec_sub, add_assoc, add_sub_cancel]⟩⟩

/-- The truncated affine lattice $b + \mathbb{Z}_+^\iota \subseteq \mathbb{R}^\iota$. -/
def truncatedAffineLattice (b : ι → ℝ) : Set (ι → ℝ) := {x | ∃ z : ι → ℕ, x = b + natCastVec z}

lemma truncatedAffineLattice_def (b : ι → ℝ) :
    truncatedAffineLattice b = {x | ∃ z : ι → ℕ, x = b + natCastVec z} := by rfl

@[grind =] lemma mem_truncatedAffineLattice_iff {b x : ι → ℝ} :
    x ∈ truncatedAffineLattice b ↔ ∃ z : ι → ℕ, x = b + natCastVec z := Iff.rfl

lemma self_mem_truncatedAffineLattice (b : ι → ℝ) : b ∈ truncatedAffineLattice b :=
  ⟨0, by simp⟩

/-- Every truncated affine lattice is contained in the corresponding affine lattice. -/
theorem truncatedAffineLattice_subset_affineLattice (b : ι → ℝ) :
    truncatedAffineLattice b ⊆ affineLattice b := fun _ ⟨z, hz⟩ ↦
  ⟨fun i ↦ (z i : ℤ), by rw [hz, natCastVec_eq_intCastVec]⟩

/-- If $b \notin \mathbb{Z}^\iota$, then $0 \notin b + \mathbb{Z}_+^\iota$. -/
theorem zero_notMem_truncatedAffineLattice_of_notMem_range_intCastVec {b : ι → ℝ}
    (hb : b ∉ Set.range (intCastVec : (ι → ℤ) → (ι → ℝ))) :
    (0 : ι → ℝ) ∉ truncatedAffineLattice b :=
  fun h ↦ (zero_notMem_affineLattice_iff.mpr hb) (truncatedAffineLattice_subset_affineLattice b h)

/-- The pure-integer feasible set $Q_0(S; r) = \{y \in \mathbb{N}^k \mid \sum y_i r_i \in S\}$. -/
def integerFeasibleSet (S : Set (ι → ℝ)) {k : ℕ} (r : Fin k → ι → ℝ) : Set (Fin k → ℕ) :=
  {y | (∑ i, (y i : ℝ) • r i) ∈ S}

lemma integerFeasibleSet_def (S : Set (ι → ℝ)) {k : ℕ} (r : Fin k → ι → ℝ) :
    integerFeasibleSet S r = {y | (∑ i, (y i : ℝ) • r i) ∈ S} := by rfl

@[simp, grind =] lemma mem_integerFeasibleSet_iff {S : Set (ι → ℝ)} {k : ℕ} {r : Fin k → ι → ℝ}
    {y : Fin k → ℕ} : y ∈ integerFeasibleSet S r ↔ (∑ i, (y i : ℝ) • r i) ∈ S := Iff.rfl

end Lattices

section ScalarHelpers

/-- Lift $\varphi : \mathbb{R} \to \mathbb{R}$ to $(\mathrm{Fin}\, 1 \to \mathbb{R}) \to
\mathbb{R}$ via coordinate `0`. -/
def scalarLift (φ : ℝ → ℝ) : (Fin 1 → ℝ) → ℝ := fun x ↦ φ (x 0)

lemma scalarLift_def (φ : ℝ → ℝ) : scalarLift φ = fun x ↦ φ (x 0) := by rfl

@[simp, grind =] lemma scalarLift_apply (φ : ℝ → ℝ) (x : Fin 1 → ℝ) :
    scalarLift φ x = φ (x 0) := by rfl

/-- The constant vector $i \mapsto b$ in $\mathrm{Fin}\, 1 \to \mathbb{R}$. -/
def scalarConst (b : ℝ) : Fin 1 → ℝ := fun _ ↦ b

lemma scalarConst_def (b : ℝ) : scalarConst b = fun _ ↦ b := by rfl

@[simp, grind =] lemma scalarConst_apply (b : ℝ) (i : Fin 1) : scalarConst b i = b := by rfl

lemma scalarLift_scalarConst (φ : ℝ → ℝ) (x : ℝ) :
    scalarLift φ (scalarConst x) = φ x := by rfl

/-- `scalarLift φ` is continuous if and only if `φ` is continuous. -/
theorem continuous_scalarLift_iff {φ : ℝ → ℝ} : Continuous (scalarLift φ) ↔ Continuous φ :=
  ⟨fun h ↦ h.comp (continuous_pi fun _ ↦ continuous_id), fun h ↦ h.comp (continuous_apply 0)⟩

/-- `scalarLift φ` is subadditive if and only if `φ` is subadditive. -/
theorem subadditive_scalarLift_iff {φ : ℝ → ℝ} : Subadditive (scalarLift φ) ↔ Subadditive φ :=
  ⟨fun h x y ↦ h (scalarConst x) (scalarConst y), fun h x y ↦ h (x 0) (y 0)⟩

/-- `scalarConst b` avoids `Set.range intCastVec` if and only if $b \notin \mathbb{Z}$. -/
theorem scalarConst_notMem_range_intCastVec_iff {b : ℝ} :
    scalarConst b ∉ Set.range (intCastVec : (Fin 1 → ℤ) → (Fin 1 → ℝ)) ↔
      b ∉ Set.range (Int.cast : ℤ → ℝ) := by
  simp only [Set.mem_range, not_exists]
  exact ⟨fun h z hz ↦ h (fun _ ↦ z) (funext fun _ ↦ hz), fun h z hz ↦ h (z 0) (congrFun hz 0)⟩

/-- `scalarConst b ≤ 0` if and only if $b \le 0$. -/
theorem scalarConst_le_zero_iff {b : ℝ} : scalarConst b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end ScalarHelpers

/-! ### 2. Cut-generating functions, valid linear inequalities, minimality, and extremality -/

section Hierarchy

variable {ι : Type*}

/-- A cut-generating function (CGF) for $S \subseteq \mathbb{R}^\iota$. -/
def IsCutGeneratingFunction (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → ι → ℝ) (y : Fin k → ℕ),
    y ∈ integerFeasibleSet S r → 1 ≤ ∑ i, (y i : ℝ) * π (r i)

lemma isCutGeneratingFunction_def (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) :
    IsCutGeneratingFunction S π = ∀ (k : ℕ) (r : Fin k → ι → ℝ) (y : Fin k → ℕ),
      y ∈ integerFeasibleSet S r → 1 ≤ ∑ i, (y i : ℝ) * π (r i) := by rfl

@[grind =] lemma isCutGeneratingFunction_iff {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ} :
    IsCutGeneratingFunction S π ↔ ∀ (k : ℕ) (r : Fin k → ι → ℝ) (y : Fin k → ℕ),
      y ∈ integerFeasibleSet S r → 1 ≤ ∑ i, (y i : ℝ) * π (r i) := Iff.rfl

/-- Every CGF for $S$ satisfies $\pi(s) \ge 1$ for all $s \in S$. -/
theorem IsCutGeneratingFunction.one_le_of_mem {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hπ : IsCutGeneratingFunction S π) {s : ι → ℝ} (hs : s ∈ S) : 1 ≤ π s := by
  simpa using hπ 1 (fun _ ↦ s) (fun _ ↦ 1) (by simpa using hs)

/-- If $S$ admits a CGF, then $0 \notin S$. -/
theorem IsCutGeneratingFunction.zero_notMem {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hπ : IsCutGeneratingFunction S π) : (0 : ι → ℝ) ∉ S := fun h0 ↦ by
  have h := hπ 0 Fin.elim0 Fin.elim0 (by simpa using h0); norm_num at h

/-- Pointwise dominance preserves `IsCutGeneratingFunction`. -/
theorem IsCutGeneratingFunction.mono {S : Set (ι → ℝ)} {π π' : (ι → ℝ) → ℝ}
    (hπ : IsCutGeneratingFunction S π) (hle : ∀ r, π r ≤ π' r) :
    IsCutGeneratingFunction S π' := fun k r y hy ↦ (hπ k r y hy).trans <|
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle (r i)) (Nat.cast_nonneg _)

/-- Shrinking $S$ preserves `IsCutGeneratingFunction`. -/
theorem IsCutGeneratingFunction.anti_set {S T : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hπ : IsCutGeneratingFunction T π) (hST : S ⊆ T) :
    IsCutGeneratingFunction S π := fun k r y hy ↦ hπ k r y (hST hy)

/-- Scaling a CGF by $c \ge 1$ yields a CGF. -/
theorem IsCutGeneratingFunction.smul_of_one_le {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hπ : IsCutGeneratingFunction S π) {c : ℝ} (hc : 1 ≤ c) :
    IsCutGeneratingFunction S (fun r ↦ c * π r) := fun k r y hy ↦ by
  have hsum : (∑ i, (y i : ℝ) * (c * π (r i))) = c * ∑ i, (y i : ℝ) * π (r i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; nlinarith [hπ k r y hy]

/-- The set of cut-generating functions for $S$ is convex. -/
theorem convex_setOf_isCutGeneratingFunction (S : Set (ι → ℝ)) :
    Convex ℝ {π : (ι → ℝ) → ℝ | IsCutGeneratingFunction S π} := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab k r y hy
  have hsum : (∑ i, (y i : ℝ) * (a • π₁ + b • π₂) (r i)) =
      a * (∑ i, (y i : ℝ) * π₁ (r i)) + b * (∑ i, (y i : ℝ) * π₂ (r i)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; nlinarith [h₁ k r y hy, h₂ k r y hy]

private lemma IsCutGeneratingFunction.one_le_add_sub {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hπ : IsCutGeneratingFunction S π) {b : ι → ℝ} (hb : b ∈ S) (r : ι → ℝ) :
    1 ≤ π r + π (b - r) := by
  have h := hπ 2 ![r, b - r] ![1, 1] (by
    simp only [mem_integerFeasibleSet_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_one, one_smul, add_sub_cancel]; exact hb)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_one, one_mul] using h

/-- A linear inequality $\alpha \cdot s \ge \alpha_0$ valid for every $s \in S$. -/
def ValidLinearIneq [Fintype ι] (S : Set (ι → ℝ)) (α : ι → ℝ) (α₀ : ℝ) : Prop :=
  ∀ s ∈ S, α₀ ≤ dotProduct α s

lemma validLinearIneq_def [Fintype ι] (S : Set (ι → ℝ)) (α : ι → ℝ) (α₀ : ℝ) :
    ValidLinearIneq S α α₀ = ∀ s ∈ S, α₀ ≤ dotProduct α s := by rfl

@[grind =] lemma validLinearIneq_iff [Fintype ι] {S : Set (ι → ℝ)} {α : ι → ℝ} {α₀ : ℝ} :
    ValidLinearIneq S α α₀ ↔ ∀ s ∈ S, α₀ ≤ dotProduct α s := Iff.rfl

private lemma nonneg_of_valid_nat_shift [Fintype ι] [DecidableEq ι] {S : Set (ι → ℝ)}
    {b α : ι → ℝ} {α₀ : ℝ} (h : ValidLinearIneq S α α₀) {j : ι}
    (hmem : ∀ m : ℕ, b + (m : ℝ) • (Pi.single j (1 : ℝ) : ι → ℝ) ∈ S) : 0 ≤ α j := by
  by_contra hneg; push Not at hneg
  obtain ⟨m, hm⟩ := exists_nat_gt ((dotProduct α b - α₀) / (-α j))
  have hv := h _ (hmem m)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
    show dotProduct α (Pi.single j 1) = α j by simp [dotProduct, Pi.single_apply]] at hv
  have hmul := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hm; rw [mul_neg] at hmul; linarith

/-- Valid linear inequalities on $b + \mathbb{Z}^\iota$ satisfy $\alpha = 0$ and
$\alpha_0 \le 0$. -/
theorem validLinearIneq_affineLattice_iff [Fintype ι] {b α : ι → ℝ} {α₀ : ℝ} :
    ValidLinearIneq (affineLattice b) α α₀ ↔ α = 0 ∧ α₀ ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hα₀⟩ s _ ↦ by simpa [hα] using hα₀⟩
  classical
  have hα : α = 0 := funext fun j ↦ by
    simp only [Pi.zero_apply]
    refine le_antisymm ?_ (nonneg_of_valid_nat_shift (b := b) h fun m ↦
      ⟨Pi.single j (m : ℤ), by ext l; simp [Pi.single_apply]⟩)
    have hneg : ValidLinearIneq (affineLattice (-b)) (-α) α₀ := fun _ ⟨z, hz⟩ ↦ by
      have hv := h _ ⟨-z, rfl⟩
      have hdot : dotProduct (-α) (-b + intCastVec z) = dotProduct α (b + intCastVec (-z)) := by
        simp only [dotProduct, Pi.neg_apply, Pi.add_apply, intCastVec_apply, Int.cast_neg]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simpa [hz, hdot] using hv
    have hle := nonneg_of_valid_nat_shift (b := -b) hneg (j := j) fun m ↦
      ⟨Pi.single j (m : ℤ), by ext l; simp [Pi.single_apply]⟩
    simpa using hle
  subst hα; exact ⟨rfl, by simpa using h b (self_mem_affineLattice b)⟩

/-- Valid linear inequalities for $b + \mathbb{Z}_+^\iota$ satisfy $\alpha \ge 0$ and
$\alpha_0 \le \alpha \cdot b$. -/
theorem validLinearIneq_truncatedAffineLattice_iff [Fintype ι] {b α : ι → ℝ} {α₀ : ℝ} :
    ValidLinearIneq (truncatedAffineLattice b) α α₀ ↔
      (∀ i, 0 ≤ α i) ∧ α₀ ≤ dotProduct α b := by
  classical
  refine ⟨fun h ↦ ⟨fun j ↦ nonneg_of_valid_nat_shift (b := b) h fun m ↦
      ⟨Pi.single j m, by ext l; simp [Pi.single_apply]⟩,
    h b (self_mem_truncatedAffineLattice b)⟩, ?_⟩
  rintro ⟨hα, hα₀⟩ _ ⟨z, rfl⟩
  rw [dotProduct_add]
  have hnn : 0 ≤ dotProduct α (natCastVec z) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (Nat.cast_nonneg (z i))
  linarith

/-- Conic combination of a CGF with a valid linear inequality yields a CGF when $\beta \ge 0$ and
$\beta + \alpha_0 \ge 1$. -/
theorem IsCutGeneratingFunction.linear_combination [Fintype ι] {S : Set (ι → ℝ)}
    {π : (ι → ℝ) → ℝ} (hπ : IsCutGeneratingFunction S π) {β : ℝ} (hβ : 0 ≤ β)
    {α : ι → ℝ} {α₀ : ℝ} (hα : ValidLinearIneq S α α₀) (h1 : 1 ≤ β + α₀) :
    IsCutGeneratingFunction S (fun r ↦ β * π r + dotProduct α r) := fun k r y hy ↦ by
  have hlin : (∑ i, (y i : ℝ) * dotProduct α (r i)) = dotProduct α (∑ i, (y i : ℝ) • r i) := by
    rw [dotProduct_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  have hsum : (∑ i, (y i : ℝ) * (β * π (r i) + dotProduct α (r i))) =
      β * (∑ i, (y i : ℝ) * π (r i)) + dotProduct α (∑ i, (y i : ℝ) • r i) := by
    rw [← hlin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; nlinarith [hπ k r y hy, hα _ hy]

/-- A CGF $\pi$ for $S$ is minimal if no distinct CGF $\pi'$ satisfies $\pi' \le \pi$. -/
def IsMinimalCGF (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) : Prop :=
  IsCutGeneratingFunction S π ∧ ∀ π', IsCutGeneratingFunction S π' → (∀ r, π' r ≤ π r) → π' = π

lemma isMinimalCGF_def (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) :
    IsMinimalCGF S π = (IsCutGeneratingFunction S π ∧
      ∀ π', IsCutGeneratingFunction S π' → (∀ r, π' r ≤ π r) → π' = π) := by rfl

@[grind =] lemma isMinimalCGF_iff {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ} :
    IsMinimalCGF S π ↔ IsCutGeneratingFunction S π ∧
      ∀ π', IsCutGeneratingFunction S π' → (∀ r, π' r ≤ π r) → π' = π := Iff.rfl

theorem IsMinimalCGF.isCutGeneratingFunction {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (h : IsMinimalCGF S π) : IsCutGeneratingFunction S π := h.1

/-- Left midpoint factor of a minimal CGF is minimal. -/
theorem IsMinimalCGF.of_midpoint_left {S : Set (ι → ℝ)} {π π₁ π₂ : (ι → ℝ) → ℝ}
    (hmin : IsMinimalCGF S π) (h₁ : IsCutGeneratingFunction S π₁)
    (h₂ : IsCutGeneratingFunction S π₂) (hmid : ∀ r, π r = (π₁ r + π₂ r) / 2) :
    IsMinimalCGF S π₁ := by
  refine ⟨h₁, fun π' hπ' hle ↦ ?_⟩
  have havg_eq : (fun r ↦ (π' r + π₂ r) / 2) = (1 / 2 : ℝ) • π' + (1 / 2 : ℝ) • π₂ := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have havg : IsCutGeneratingFunction S (fun r ↦ (π' r + π₂ r) / 2) := by
    rw [havg_eq]
    exact convex_setOf_isCutGeneratingFunction S hπ' h₂ (by norm_num) (by norm_num) (by norm_num)
  have heq := hmin.2 _ havg fun r ↦ by linarith [hmid r, hle r]
  ext r; linarith [congrFun heq r, hmid r]

/-- Right midpoint factor of a minimal CGF is minimal. -/
theorem IsMinimalCGF.of_midpoint_right {S : Set (ι → ℝ)} {π π₁ π₂ : (ι → ℝ) → ℝ}
    (hmin : IsMinimalCGF S π) (h₁ : IsCutGeneratingFunction S π₁)
    (h₂ : IsCutGeneratingFunction S π₂) (hmid : ∀ r, π r = (π₁ r + π₂ r) / 2) :
    IsMinimalCGF S π₂ := hmin.of_midpoint_left h₂ h₁ fun r ↦ by linarith [hmid r]

private lemma sum_eq_mul_add_filter_ne {k : ℕ} [DecidableEq (ι → ℝ)] (r : Fin k → ι → ℝ)
    (y : Fin k → ℕ) (u : ι → ℝ) {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : (ι → ℝ) → M) :
    (∑ i, (y i : ℝ) • g (r i)) =
      ((∑ i ∈ Finset.univ.filter (fun i ↦ r i = u), y i : ℕ) : ℝ) • g u +
        ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≠ u), (y i : ℝ) • g (r i) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ r i = u)]
  congr 1; simp only [Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

private lemma sum_ite_eq_filter_ne {k : ℕ} [DecidableEq (ι → ℝ)] (r : Fin k → ι → ℝ)
    (y : Fin k → ℕ) (u : ι → ℝ) {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : (ι → ℝ) → M) :
    (∑ i, ((if r i = u then 0 else y i : ℕ) : ℝ) • g (r i)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≠ u), (y i : ℝ) • g (r i) := by
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all

/-- Every minimal CGF on any target set $S$ is subadditive. -/
theorem IsMinimalCGF.subadditive {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hmin : IsMinimalCGF S π) : Subadditive π := by
  classical
  intro r₁ r₂; by_contra hlt; push Not at hlt
  let u := r₁ + r₂
  let π' : (ι → ℝ) → ℝ := fun r ↦ if r = u then π r₁ + π r₂ else π r
  have hcgf' : IsCutGeneratingFunction S π' := fun k r y hy ↦ by
    let m : ℕ := ∑ i ∈ Finset.univ.filter (fun i ↦ r i = u), y i
    let y₀ : Fin k → ℕ := fun i ↦ if r i = u then 0 else y i
    let r' : Fin (k + 2) → ι → ℝ := Fin.snoc (Fin.snoc r r₁) r₂
    let y' : Fin (k + 2) → ℕ := Fin.snoc (Fin.snoc y₀ m) m
    have hvec : (∑ j, (y' j : ℝ) • r' j) = ∑ i, (y i : ℝ) • r i := by
      have h1 := sum_ite_eq_filter_ne r y u id
      have h2 := sum_eq_mul_add_filter_ne r y u id
      simp only [id_eq] at h1 h2
      simp only [Fin.sum_univ_castSucc, r', y', y₀, Fin.snoc_castSucc, Fin.snoc_last]
      rw [h1, h2, add_assoc, ← smul_add, add_comm]
    have hval : (∑ j, (y' j : ℝ) * π (r' j)) = ∑ i, (y i : ℝ) * π' (r i) := by
      have h1 := sum_ite_eq_filter_ne r y u π
      have h2 := sum_eq_mul_add_filter_ne r y u π'
      simp only [smul_eq_mul] at h1 h2
      simp only [Fin.sum_univ_castSucc, r', y', y₀, Fin.snoc_castSucc, Fin.snoc_last]
      rw [h1, h2, add_assoc, ← mul_add, add_comm]
      have hJ : (∑ i ∈ Finset.univ.filter (fun i ↦ r i ≠ u), (y i : ℝ) * π (r i)) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≠ u), (y i : ℝ) * π' (r i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [π', (Finset.mem_filter.mp hi).2]
      simp [π', m, hJ]
    rw [← hval]; exact hmin.1 (k + 2) r' y' (by simpa [hvec] using hy)
  have heq := congrFun (hmin.2 π' hcgf' fun r ↦ by
    dsimp only [π']; split_ifs with hr; exacts [hr ▸ hlt.le, le_rfl]) u
  simp only [π', ↓reduceIte] at heq; linarith

/-- Every minimal CGF vanishes at the origin. -/
theorem IsMinimalCGF.map_zero {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (hmin : IsMinimalCGF S π) : π 0 = 0 := by
  classical
  refine le_antisymm ?_ hmin.subadditive.map_zero_nonneg
  by_contra hpos; push Not at hpos
  let π' : (ι → ℝ) → ℝ := fun r ↦ if r = 0 then 0 else π r
  have hcgf' : IsCutGeneratingFunction S π' := fun k r y hy ↦ by
    let y' : Fin k → ℕ := fun i ↦ if r i = 0 then 0 else y i
    have hvec : (∑ i, (y' i : ℝ) • r i) = ∑ i, (y i : ℝ) • r i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [y']; split_ifs with hr <;> simp [hr]
    have hval : (∑ i, (y' i : ℝ) * π (r i)) = ∑ i, (y i : ℝ) * π' (r i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [y', π']; split_ifs <;> simp
    rw [← hval]; exact hmin.1 k r y' (by simpa [hvec] using hy)
  have heq := congrFun (hmin.2 π' hcgf' fun r ↦ by
    dsimp only [π']; split_ifs with hr; exacts [hr ▸ hpos.le, le_rfl]) 0
  simp only [π', ↓reduceIte] at heq; linarith

/-- A CGF $\pi$ for $S$ is strongly minimal if no distinct CGF $\pi'$, $\beta \ge 0$, and valid
linear inequality $(\alpha, \alpha_0)$ satisfy $\beta \pi'(r) + \alpha \cdot r \le \pi(r)$ for all
$r$ and $\beta + \alpha_0 \ge 1$. -/
def IsStronglyMinimalCGF [Fintype ι] (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) : Prop :=
  IsCutGeneratingFunction S π ∧
    ∀ π' β α α₀, IsCutGeneratingFunction S π' → 0 ≤ β → ValidLinearIneq S α α₀ →
      (∀ r, β * π' r + dotProduct α r ≤ π r) → 1 ≤ β + α₀ → π' = π

lemma isStronglyMinimalCGF_def [Fintype ι] (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) :
    IsStronglyMinimalCGF S π = (IsCutGeneratingFunction S π ∧
      ∀ π' β α α₀, IsCutGeneratingFunction S π' → 0 ≤ β → ValidLinearIneq S α α₀ →
        (∀ r, β * π' r + dotProduct α r ≤ π r) → 1 ≤ β + α₀ → π' = π) := by rfl

@[grind =] lemma isStronglyMinimalCGF_iff [Fintype ι] {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ} :
    IsStronglyMinimalCGF S π ↔ IsCutGeneratingFunction S π ∧
      ∀ π' β α α₀, IsCutGeneratingFunction S π' → 0 ≤ β → ValidLinearIneq S α α₀ →
        (∀ r, β * π' r + dotProduct α r ≤ π r) → 1 ≤ β + α₀ → π' = π := Iff.rfl

theorem IsStronglyMinimalCGF.isCutGeneratingFunction [Fintype ι] {S : Set (ι → ℝ)}
    {π : (ι → ℝ) → ℝ} (h : IsStronglyMinimalCGF S π) : IsCutGeneratingFunction S π := h.1

/-- Every strongly minimal CGF is minimal. -/
theorem IsStronglyMinimalCGF.isMinimalCGF [Fintype ι] {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ}
    (h : IsStronglyMinimalCGF S π) : IsMinimalCGF S π :=
  ⟨h.1, fun π' hπ' hle ↦ h.2 π' 1 0 0 hπ' zero_le_one (fun _ _ ↦ by simp)
    (fun r ↦ by simpa using hle r) (by norm_num)⟩

/-- Unconstrained midpoint extremality for cut-generating functions on $S$. -/
def IsExtremeCGF (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) : Prop :=
  IsCutGeneratingFunction S π ∧
    ∀ π₁ π₂, IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
      (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂

lemma isExtremeCGF_def (S : Set (ι → ℝ)) (π : (ι → ℝ) → ℝ) :
    IsExtremeCGF S π = (IsCutGeneratingFunction S π ∧
      ∀ π₁ π₂, IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
        (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂) := by rfl

@[grind =] lemma isExtremeCGF_iff {S : Set (ι → ℝ)} {π : (ι → ℝ) → ℝ} :
    IsExtremeCGF S π ↔ IsCutGeneratingFunction S π ∧
      ∀ π₁ π₂, IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
        (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂ := Iff.rfl

/-- Continuous midpoint extremality for cut-generating functions on $S$. -/
def IsExtremeContinuousCGF [TopologicalSpace (ι → ℝ)] (S : Set (ι → ℝ))
    (π : (ι → ℝ) → ℝ) : Prop :=
  Continuous π ∧ IsCutGeneratingFunction S π ∧
    ∀ π₁ π₂, Continuous π₁ → Continuous π₂ →
      IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
      (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂

lemma isExtremeContinuousCGF_def [TopologicalSpace (ι → ℝ)] (S : Set (ι → ℝ))
    (π : (ι → ℝ) → ℝ) :
    IsExtremeContinuousCGF S π = (Continuous π ∧ IsCutGeneratingFunction S π ∧
      ∀ π₁ π₂, Continuous π₁ → Continuous π₂ →
        IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
        (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂) := by rfl

@[grind =] lemma isExtremeContinuousCGF_iff [TopologicalSpace (ι → ℝ)] {S : Set (ι → ℝ)}
    {π : (ι → ℝ) → ℝ} :
    IsExtremeContinuousCGF S π ↔ Continuous π ∧ IsCutGeneratingFunction S π ∧
      ∀ π₁ π₂, Continuous π₁ → Continuous π₂ →
        IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
        (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂ := Iff.rfl

end Hierarchy

/-! ### 3. Gomory–Johnson and Cornuéjols–Yıldız characterizations -/

section Characterizations

private lemma subadditive_map_sum_natCast_smul_le {ι κ : Type*} {π : (ι → ℝ) → ℝ}
    (hsub : Subadditive π) (h0 : π 0 = 0) (s : Finset κ) (y : κ → ℕ) (r : κ → ι → ℝ) :
    π (∑ i ∈ s, (y i : ℝ) • r i) ≤ ∑ i ∈ s, (y i : ℝ) * π (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_le : π ((y a : ℝ) • r a) ≤ (y a : ℝ) * π (r a) := by
      rcases Nat.eq_zero_or_pos (y a) with hy0 | hypos
      · simp [hy0, h0]
      · exact hsub.map_natCast_smul_le hypos (r a)
    linarith [hsub ((y a : ℝ) • r a) (∑ i ∈ s, (y i : ℝ) • r i)]

/-- Any subadditive function $\pi : \mathbb{R}^\iota \to \mathbb{R}$ vanishing on
$\mathbb{Z}^\iota$ is periodic modulo $\mathbb{Z}^\iota$. -/
theorem periodic_intCastVec_of_subadditive {ι : Type*} {π : (ι → ℝ) → ℝ}
    (hz : ∀ z : ι → ℤ, π (intCastVec z) = 0) (hsub : Subadditive π)
    (r : ι → ℝ) (z : ι → ℤ) : π (r + intCastVec z) = π r := by
  refine le_antisymm (by linarith [hsub r (intCastVec z), hz z]) ?_
  have hsub' := hsub (r + intCastVec z) (intCastVec (-z))
  rw [add_assoc, ← intCastVec_add, add_neg_cancel, intCastVec_zero, add_zero] at hsub'
  linarith [hz (-z)]

private lemma map_le_zero_of_isMinimalCGF_sub_nsmul {ι : Type*} {S : Set (ι → ℝ)}
    {π : (ι → ℝ) → ℝ} (hmin : IsMinimalCGF S π) {v : ι → ℝ}
    (hshift : ∀ s ∈ S, ∀ m : ℕ, s - (m : ℝ) • v ∈ S) : π v ≤ 0 := by
  classical
  by_contra hpos; push Not at hpos
  let π' : (ι → ℝ) → ℝ := fun r ↦ if r = v then 0 else π r
  have hcgf' : IsCutGeneratingFunction S π' := fun k r y hy ↦ by
    let y' : Fin k → ℕ := fun i ↦ if r i = v then 0 else y i
    have hvec : (∑ i, (y' i : ℝ) • r i) = (∑ i, (y i : ℝ) • r i) -
        ((∑ i ∈ Finset.univ.filter (fun i ↦ r i = v), y i : ℕ) : ℝ) • v := by
      have h1 := sum_ite_eq_filter_ne r y v id
      have h2 := sum_eq_mul_add_filter_ne r y v id
      simp only [id_eq] at h1 h2; rw [h1, h2, add_sub_cancel_left]
    have hval : (∑ i, (y' i : ℝ) * π (r i)) = ∑ i, (y i : ℝ) * π' (r i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [y', π']; split_ifs <;> simp
    rw [← hval]; exact hmin.1 k r y' (by rw [mem_integerFeasibleSet_iff, hvec]; exact hshift _ hy _)
  have heq := congrFun (hmin.2 π' hcgf' fun r ↦ by
    dsimp only [π']; split_ifs with hr; exacts [hr ▸ hpos.le, le_rfl]) v
  simp only [π', ↓reduceIte] at heq; linarith

private lemma map_intCastVec_eq_zero_of_isMinimalCGF_affineLattice {ι : Type*} {b : ι → ℝ}
    {π : (ι → ℝ) → ℝ} (hmin : IsMinimalCGF (affineLattice b) π) (z : ι → ℤ) :
    π (intCastVec z) = 0 := by
  have hle : ∀ w : ι → ℤ, π (intCastVec w) ≤ 0 := fun w ↦
    map_le_zero_of_isMinimalCGF_sub_nsmul hmin fun _ ⟨u, hu⟩ m ↦
      ⟨fun j ↦ u j - (m : ℤ) * w j, by ext j; simp [hu]; ring⟩
  have hsum := hmin.subadditive (intCastVec z) (intCastVec (-z))
  rw [← intCastVec_add, add_neg_cancel, intCastVec_zero, hmin.map_zero] at hsum
  linarith [hle z, hle (-z)]

private lemma nonneg_of_continuous_isMinimalCGF_affineLattice {ι : Type*} [Finite ι]
    {b : ι → ℝ} {π : (ι → ℝ) → ℝ} (hcont : Continuous π)
    (hmin : IsMinimalCGF (affineLattice b) π) (r : ι → ℝ) : 0 ≤ π r := by
  let _ := Fintype.ofFinite ι; let e := Fintype.equivFin ι
  have hnn := Subadditive.nonneg_of_continuous_of_intPeriodic_pi
    (hcont.comp (continuous_pi fun i ↦ continuous_apply (e i)))
    (fun x y ↦ hmin.subadditive (x ∘ e) (y ∘ e))
    (fun k x ↦ periodic_intCastVec_of_subadditive
      (map_intCastVec_eq_zero_of_isMinimalCGF_affineLattice hmin) hmin.subadditive (x ∘ e) (k ∘ e))
    (r ∘ e.symm)
  simpa [show (r ∘ e.symm) ∘ e = r from funext fun i ↦ by simp] using hnn

/-- On $b + \mathbb{Z}^\iota$, strong minimality and minimality coincide for nonnegative
functions. -/
theorem isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF_of_nonneg {ι : Type*} [Fintype ι]
    {b : ι → ℝ} {π : (ι → ℝ) → ℝ} (hnn : ∀ r, 0 ≤ π r) :
    IsStronglyMinimalCGF (affineLattice b) π ↔ IsMinimalCGF (affineLattice b) π := by
  refine ⟨IsStronglyMinimalCGF.isMinimalCGF, fun hmin ↦ ⟨hmin.1, ?_⟩⟩
  intro π' β α α₀ hπ' _ hα hle h1
  rcases validLinearIneq_affineLattice_iff.mp hα with ⟨rfl, hα₀⟩
  have hfeq : (fun r ↦ β * π' r) = π :=
    hmin.2 _ (hπ'.smul_of_one_le (by linarith)) fun r ↦ by simpa using hle r
  exact hmin.2 π' hπ' fun r ↦ by have hr := congrFun hfeq r; nlinarith [hnn r]

/-- Over any finite index type $\iota$, strong minimality and minimality coincide for continuous
functions on an affine lattice $b + \mathbb{Z}^\iota$. -/
theorem isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF {ι : Type*} [Fintype ι]
    {b : ι → ℝ} {π : (ι → ℝ) → ℝ} (hcont : Continuous π) :
    IsStronglyMinimalCGF (affineLattice b) π ↔ IsMinimalCGF (affineLattice b) π :=
  ⟨IsStronglyMinimalCGF.isMinimalCGF, fun hmin ↦
    (isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF_of_nonneg
      (nonneg_of_continuous_isMinimalCGF_affineLattice hcont hmin)).mpr hmin⟩

private lemma exists_dotProduct_le_of_continuous_subadditive {ι : Type*} [Fintype ι]
    {π : (ι → ℝ) → ℝ} (hcont : Continuous π) (hsub : Subadditive π) (h0 : π 0 = 0) :
    ∃ α : ι → ℝ, ∀ r : ι → ℝ, dotProduct α r ≤ π r := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.tendsto_nhds_nhds.mp (h0 ▸ hcont.continuousAt.tendsto) 1 zero_lt_one
  let C : ℝ := 1 / δ
  have hupper : ∀ x : ι → ℝ, π x ≤ C * ‖x‖ + 1 := fun x ↦ by
    let n : ℕ := ⌊‖x‖ / δ⌋₊ + 1
    have hn : (0 : ℝ) < n := by positivity
    have hlt : ‖x‖ / δ < n := by simpa [n] using Nat.lt_floor_add_one (‖x‖ / δ)
    have hle : (n : ℝ) ≤ ‖x‖ / δ + 1 := by
      have := Nat.floor_le (div_nonneg (norm_nonneg x) hδ.le); dsimp only [n]; push_cast; linarith
    have hdist : dist ((n : ℝ)⁻¹ • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_lt_iff₀ hn]; linarith [(div_lt_iff₀ hδ).mp hlt]
    have hπ1 : π ((n : ℝ)⁻¹ • x) ≤ 1 := by
      have := hball hdist; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans this.le
    calc π x ≤ (n : ℝ) * π ((n : ℝ)⁻¹ • x) := hsub.le_natCast_mul_map_inv_smul (Nat.succ_pos _) x
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hπ1 hn.le
      _ ≤ C * ‖x‖ + 1 := by dsimp only [C]; rw [one_div_mul_eq_div]; linarith
  have hu : ∀ x : ι → ℝ, Subadditive (fun n : ℕ ↦ π ((n : ℝ) • x)) := fun x m n ↦ by
    dsimp only; rw [Nat.cast_add, add_smul]; exact hsub _ _
  have hbdd : ∀ x, BddBelow (range fun n : ℕ ↦ π ((n : ℝ) • x) / (n : ℝ)) := fun x ↦ by
    refine ⟨-(C * ‖x‖ + 1), ?_⟩; rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, div_zero]; have : 0 ≤ C := by positivity
      nlinarith [norm_nonneg x]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hadd := hsub ((n : ℝ) • x) (-((n : ℝ) • x)); rw [add_neg_cancel, h0] at hadd
      have hneg := hupper (-((n : ℝ) • x))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hn'.le] at hneg
      rw [le_div_iff₀ hn']; nlinarith [norm_nonneg x]
  let p : (ι → ℝ) → ℝ := fun x ↦ (hu x).lim
  have htend : ∀ x, Tendsto (fun n : ℕ ↦ π ((n : ℝ) • x) / (n : ℝ)) atTop (𝓝 (p x)) :=
    fun x ↦ (hu x).tendsto_lim (hbdd x)
  have hp_sub : Subadditive p := fun x y ↦
    le_of_tendsto_of_tendsto (htend (x + y)) ((htend x).add (htend y)) <|
      Eventually.of_forall fun n ↦ by
        dsimp only; rw [smul_add, ← add_div]
        exact div_le_div_of_nonneg_right (hsub _ _) (Nat.cast_nonneg n)
  have hp_norm : ∀ x, p x ≤ C * ‖x‖ := fun x ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ C * ‖x‖ + 1 / (n : ℝ)) atTop (𝓝 (C * ‖x‖)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto_of_tendsto (htend x) hlim ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hup := hupper ((n : ℝ) • x); rw [norm_smul, Real.norm_of_nonneg hn'.le] at hup
    rw [div_le_iff₀ hn']; field_simp [hn'.ne']; linarith
  have hp_nat : ∀ (a : ℕ) (x : ι → ℝ), 1 ≤ a → p ((a : ℝ) • x) = (a : ℝ) * p x := fun a x ha ↦ by
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hsub_t := ((htend x).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦
      hk.trans (Nat.le_mul_of_pos_left k ha)⟩)).const_mul (a : ℝ)
    refine tendsto_nhds_unique (htend ((a : ℝ) • x)) (hsub_t.congr' <|
      (eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    dsimp only [Function.comp_apply]; rw [Nat.cast_mul, smul_smul, mul_comm (k : ℝ) (a : ℝ)]
    field_simp [ha'.ne', hk'.ne']
  have hp_cont : Continuous p :=
    (lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
      change |p x - p y| ≤ C * ‖x - y‖; rw [abs_sub_le_iff]
      exact ⟨(hp_sub.sub_le x y).trans (hp_norm (x - y)),
        (hp_sub.sub_le y x).trans ((hp_norm (y - x)).trans_eq (by rw [norm_sub_rev]))⟩ :
      LipschitzWith ⟨C, by positivity⟩ p).continuous
  have hp_hom : ∀ (c : ℝ), 0 < c → ∀ x, p (c • x) = c * p x := fun c hc x ↦ by
    have hcl : IsClosed {t : ℝ | p (t • x) = t * p x} :=
      isClosed_eq (hp_cont.comp (continuous_id.smul continuous_const))
        (continuous_id.mul continuous_const)
    have hmem : c ∈ closure {t : ℝ | p (t • x) = t * p x} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c < c + ε by linarith)
      have hq : (0 : ℚ) < q := by exact_mod_cast hc.trans hq1
      let a : ℕ := q.num.toNat
      have ha1 : 1 ≤ a := by have := Rat.num_pos.mpr hq; omega
      have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
      have hq_num : (a : ℝ) = q.num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le
      have hq_eq : (q : ℝ) = (a : ℝ) / q.den := by rw [Rat.cast_def, hq_num]
      have hrat : p ((q : ℝ) • x) = (q : ℝ) * p x := by
        have hmul : (q.den : ℝ) * p ((q : ℝ) • x) = (a : ℝ) * p x := by
          rw [← hp_nat q.den ((q : ℝ) • x) q.den_pos, smul_smul, hq_eq,
            mul_div_cancel₀ _ hden.ne', hp_nat a x ha1]
        conv_rhs => rw [hq_eq]
        rw [div_mul_eq_mul_div, eq_div_iff hden.ne', mul_comm, hmul]
      exact ⟨(q : ℝ), hrat, by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq1)]; linarith⟩
    exact show c ∈ {t : ℝ | p (t • x) = t * p x} from hcl.closure_eq ▸ hmem
  let f0 : (ι → ℝ) →ₗ.[ℝ] ℝ := (0 : (ι → ℝ) →ₗ[ℝ] ℝ).toPMap ⊥
  obtain ⟨ℓ, _, hℓ⟩ := exists_extension_of_le_sublinear f0 p hp_hom hp_sub fun ⟨x, hx⟩ ↦ by
    have hx0 : x = 0 := by simpa [f0] using hx
    have hp0 : p 0 = 0 := by have h2 := hp_hom 2 two_pos 0; rw [smul_zero] at h2; linarith
    subst hx0; simp [f0, hp0]
  classical
  refine ⟨fun j ↦ ℓ (Pi.single j 1), fun r ↦ ?_⟩
  have hdot : dotProduct (fun j ↦ ℓ (Pi.single j 1)) r = ℓ r := by
    conv_rhs => rw [pi_eq_sum_univ' r]
    simp only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hdot]; exact (hℓ r).trans (by simpa using (hu r).lim_le_div (hbdd r) one_ne_zero)

private lemma symmetry_of_linear_lower_bound {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    {b α : ι → ℝ} {π : (ι → ℝ) → ℝ} (hbS : b ∈ S) (hmin : IsMinimalCGF S π)
    (hα_le : ∀ r, dotProduct α r ≤ π r) (hαb : dotProduct α b ≤ 0)
    (hshift : ∀ s ∈ S, 0 ≤ dotProduct α (s - b) ∧ π (b - s) ≤ 0)
    (r₀ : ι → ℝ) : π r₀ + π (b - r₀) = 1 := by
  refine le_antisymm ?_ (hmin.1.one_le_add_sub hbS r₀)
  by_contra hgt; push Not at hgt
  let ψ : (ι → ℝ) → ℝ := fun r ↦ π r - dotProduct α r
  have hstep : ∀ u : ι → ℝ, 0 < ψ u → 1 < π u + π (b - u) → False := fun u hu_pos hu_gt ↦ by
    classical
    let δ : ℝ := π u + π (b - u) - 1
    have hden : 0 < 1 + δ - dotProduct α b := by dsimp only [δ]; linarith
    let c : ℝ := (1 - dotProduct α b) / (1 + δ - dotProduct α b)
    have hc_pos : 0 < c := div_pos (by linarith) hden
    have hc_lt : c < 1 := (div_lt_one hden).mpr (by dsimp only [δ]; linarith)
    let π' : (ι → ℝ) → ℝ := fun r ↦ if r = u then c * ψ u + dotProduct α u else π r
    have hcgf' : IsCutGeneratingFunction S π' := fun k r y hy ↦ by
      let J := Finset.univ.filter fun i : Fin k ↦ r i ≠ u
      let m : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r i = u), y i
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have heq : (∑ i, (y i : ℝ) * π' (r i)) = ∑ i, (y i : ℝ) * π (r i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : r i = u
            · simp [(Finset.sum_eq_zero_iff.mp hm0) i
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
            · simp [π', hi]
        rw [heq]; exact hmin.1 k r y hy
      · set s := ∑ i, (y i : ℝ) • r i; set w := ∑ i ∈ J, (y i : ℝ) • r i
        have hsplit : (m : ℝ) • u + w = s := (sum_eq_mul_add_filter_ne r y u id).symm
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
        have hdecomp : b - u = (((m - 1 : ℕ) : ℝ) • u + w) + (b - s) := by
          have hmu : (m : ℝ) • u = ((m - 1 : ℕ) : ℝ) • u + u := by rw [← hm1, add_smul, one_smul]
          ext j; have := congrFun hsplit j; have := congrFun hmu j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *; linarith
        have hπ_bu : π (b - u) ≤ ((m - 1 : ℕ) : ℝ) * π u + ∑ i ∈ J, (y i : ℝ) * π (r i) := by
          have h1 := hmin.subadditive (((m - 1 : ℕ) : ℝ) • u + w) (b - s); rw [← hdecomp] at h1
          have h3 : π (((m - 1 : ℕ) : ℝ) • u) ≤ ((m - 1 : ℕ) : ℝ) * π u := by
            rcases Nat.eq_zero_or_pos (m - 1) with hm' | hm'
            · simp [hm', hmin.map_zero]
            · exact hmin.subadditive.map_natCast_smul_le hm' u
          linarith [hmin.subadditive (((m - 1 : ℕ) : ℝ) • u) w,
            subadditive_map_sum_natCast_smul_le hmin.subadditive hmin.map_zero J y r,
            (hshift s hy).2]
        have hα_s : dotProduct α s = (m : ℝ) * dotProduct α u +
            ∑ i ∈ J, (y i : ℝ) * dotProduct α (r i) := by
          rw [← hsplit, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]
        have hJ_dec : (∑ i ∈ J, (y i : ℝ) * π (r i)) =
            (∑ i ∈ J, (y i : ℝ) * ψ (r i)) + ∑ i ∈ J, (y i : ℝ) * dotProduct α (r i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ψ]; ring
        have hsum_eval : (∑ i, (y i : ℝ) * π' (r i)) = c * ((m : ℝ) * ψ u) +
            (∑ i ∈ J, (y i : ℝ) * ψ (r i)) + dotProduct α (s - b) + dotProduct α b := by
          have hsp := sum_eq_mul_add_filter_ne r y u π'; simp only [smul_eq_mul] at hsp
          have hJ_v : (∑ i ∈ J, (y i : ℝ) * π' (r i)) = ∑ i ∈ J, (y i : ℝ) * π (r i) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [π', (Finset.mem_filter.mp hi).2]
          rw [hsp, show π' u = c * ψ u + dotProduct α u from by simp [π'], hJ_v, hJ_dec,
            dotProduct_sub]; linarith
        have hJ_nn : 0 ≤ ∑ i ∈ J, (y i : ℝ) * ψ (r i) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hα_le (r i)))
        have hlow_ψ : 1 + δ - dotProduct α b ≤
            (m : ℝ) * ψ u + (∑ i ∈ J, (y i : ℝ) * ψ (r i)) + dotProduct α (s - b) := by
          have hmul : ((m - 1 : ℕ) : ℝ) * π u + π u = (m : ℝ) * π u := by rw [← hm1]; ring
          rw [dotProduct_sub]; dsimp only [δ, ψ] at *; linarith
        rw [hsum_eval]
        have hcm : c * (1 + δ - dotProduct α b) = 1 - dotProduct α b := div_mul_cancel₀ _ hden.ne'
        nlinarith [mul_le_mul_of_nonneg_left hlow_ψ hc_pos.le, (hshift s hy).1]
    have heq := congrFun (hmin.2 π' hcgf' fun r ↦ by
      dsimp only [π']; split_ifs with hr
      · subst hr; dsimp only [ψ]; nlinarith
      · exact le_rfl) u
    simp only [π', ↓reduceIte] at heq; dsimp only [ψ] at heq hu_pos; nlinarith
  have hsum_ψ : 0 < ψ r₀ + ψ (b - r₀) := by
    have : dotProduct α r₀ + dotProduct α (b - r₀) = dotProduct α b := by
      rw [← dotProduct_add, add_sub_cancel]
    dsimp only [ψ]; linarith
  rcases lt_or_ge 0 (ψ r₀) with hpos | hnp
  · exact hstep r₀ hpos hgt
  · exact hstep (b - r₀) (by linarith) (by simpa [sub_sub_cancel, add_comm] using hgt)

/-- **Gomory–Johnson characterization of continuous strongly minimal CGFs on an affine lattice**:
a continuous function $\pi : \mathbb{R}^\iota \to \mathbb{R}$ is strongly minimal for
$b + \mathbb{Z}^\iota$ if and only if $\pi$ is nonnegative, vanishes on $\mathbb{Z}^\iota$, is
subadditive, and satisfies $\pi(r) + \pi(b - r) = 1$ for all $r$. -/
theorem isStronglyMinimalCGF_affineLattice_iff {ι : Type*} [Fintype ι] {b : ι → ℝ}
    {π : (ι → ℝ) → ℝ} (hcont : Continuous π) :
    IsStronglyMinimalCGF (affineLattice b) π ↔
      (∀ r, 0 ≤ π r) ∧ (∀ z : ι → ℤ, π (intCastVec z) = 0) ∧
        Subadditive π ∧ (∀ r, π r + π (b - r) = 1) := by
  constructor
  · intro hsm
    have hmin := hsm.isMinimalCGF
    have hnn := nonneg_of_continuous_isMinimalCGF_affineLattice hcont hmin
    have hz := map_intCastVec_eq_zero_of_isMinimalCGF_affineLattice hmin
    refine ⟨hnn, hz, hmin.subadditive, symmetry_of_linear_lower_bound (self_mem_affineLattice b)
      hmin (α := 0) (fun r ↦ by simpa using hnn r) (by simp) ?_⟩
    rintro _ ⟨z, rfl⟩
    refine ⟨by simp, by rw [show b - (b + intCastVec z) = intCastVec (-z) by
      rw [intCastVec_neg]; abel, hz (-z)]⟩
  · rintro ⟨hnn, hz, hsub, hsym⟩
    have h0 : π 0 = 0 := by simpa using hz 0
    have hπb : π b = 1 := by simpa [h0] using hsym 0
    have hcgf : IsCutGeneratingFunction (affineLattice b) π := fun k r y ⟨z, hz_eq⟩ ↦ by
      have hle := subadditive_map_sum_natCast_smul_le hsub h0 Finset.univ y r
      rw [hz_eq, periodic_intCastVec_of_subadditive hz hsub b z, hπb] at hle; exact hle
    refine (isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF_of_nonneg hnn).mpr
      ⟨hcgf, fun π' hπ' hle ↦ funext fun r ↦ by
        linarith [hπ'.one_le_add_sub (self_mem_affineLattice b) r, hle r, hle (b - r), hsym r]⟩

/-- Every continuous strongly minimal CGF on $b + \mathbb{Z}^\iota$ is nonnegative. -/
theorem nonneg_of_isStronglyMinimalCGF_affineLattice {ι : Type*} [Fintype ι] {b : ι → ℝ}
    {π : (ι → ℝ) → ℝ} (hcont : Continuous π) (hsm : IsStronglyMinimalCGF (affineLattice b) π)
    (r : ι → ℝ) : 0 ≤ π r := ((isStronglyMinimalCGF_affineLattice_iff hcont).mp hsm).1 r

/-- Every strongly minimal CGF on $b + \mathbb{Z}^\iota$ vanishes at $0$. -/
theorem map_zero_of_isStronglyMinimalCGF_affineLattice {ι : Type*} [Fintype ι] {b : ι → ℝ}
    {π : (ι → ℝ) → ℝ} (hsm : IsStronglyMinimalCGF (affineLattice b) π) : π 0 = 0 :=
  hsm.isMinimalCGF.map_zero

/-- Every continuous strongly minimal CGF on $b + \mathbb{Z}^\iota$ satisfies $\pi(r) \le 1$. -/
theorem le_one_of_isStronglyMinimalCGF_affineLattice {ι : Type*} [Fintype ι] {b : ι → ℝ}
    {π : (ι → ℝ) → ℝ} (hcont : Continuous π) (hsm : IsStronglyMinimalCGF (affineLattice b) π)
    (r : ι → ℝ) : π r ≤ 1 := by
  rcases (isStronglyMinimalCGF_affineLattice_iff hcont).mp hsm with ⟨hnn, _, _, hsym⟩
  linarith [hnn (b - r), hsym r]

/-- The set of continuous strongly minimal CGFs on $b + \mathbb{Z}^\iota$ is convex. -/
theorem convex_setOf_isStronglyMinimalCGF_affineLattice {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    Convex ℝ {π : (ι → ℝ) → ℝ | Continuous π ∧ IsStronglyMinimalCGF (affineLattice b) π} := by
  intro π₁ ⟨hc₁, h₁⟩ π₂ ⟨hc₂, h₂⟩ a c ha hc hac
  have hcont : Continuous (a • π₁ + c • π₂) :=
    (continuous_const.smul hc₁).add (continuous_const.smul hc₂)
  rcases (isStronglyMinimalCGF_affineLattice_iff hc₁).mp h₁ with ⟨hnn₁, hz₁, hsub₁, hsym₁⟩
  rcases (isStronglyMinimalCGF_affineLattice_iff hc₂).mp h₂ with ⟨hnn₂, hz₂, hsub₂, hsym₂⟩
  refine ⟨hcont, (isStronglyMinimalCGF_affineLattice_iff hcont).mpr
    ⟨fun r ↦ add_nonneg (mul_nonneg ha (hnn₁ r)) (mul_nonneg hc (hnn₂ r)),
     fun z ↦ by simp [hz₁ z, hz₂ z],
     (hsub₁.smul_of_nonneg ha).add (hsub₂.smul_of_nonneg hc),
     fun r ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hsym₁ r, hsym₂ r]⟩⟩

private lemma map_neg_single_eq_zero_of_isStronglyMinimalCGF_truncated {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ι → ℝ} (hb : b ≤ 0) {π : (ι → ℝ) → ℝ}
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice b) π) (j : ι) :
    π (-Pi.single j 1) = 0 := by
  have hle : π (-Pi.single j 1) ≤ 0 :=
    map_le_zero_of_isMinimalCGF_sub_nsmul hsm.isMinimalCGF fun _ ⟨u, hu⟩ m ↦
      ⟨u + Pi.single j m, by
        ext l; simp only [hu, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply, natCastVec_apply, Pi.single_apply, Nat.cast_add]
        by_cases hlj : l = j; · simp [hlj]; ring
        · simp [hlj]⟩
  refine le_antisymm hle ?_
  by_contra hneg; push Not at hneg
  let c := -π (-Pi.single j 1); have hc : 0 < c := neg_pos.mpr hneg
  let α : ι → ℝ := Pi.single j c; let α₀ := c * b j; let β := 1 - c * b j
  have hβ : 0 < β := by
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (hb j); dsimp only [β]; linarith
  let π' : (ι → ℝ) → ℝ := fun r ↦ (π r - dotProduct α r) / β
  have hα_val : ValidLinearIneq (truncatedAffineLattice b) α α₀ :=
    validLinearIneq_truncatedAffineLattice_iff.mpr
      ⟨fun i ↦ by dsimp only [α]; by_cases hi : i = j <;> simp [hi, hc.le],
       by simp [α, α₀, dotProduct, Pi.single_apply]⟩
  have hcgf' : IsCutGeneratingFunction (truncatedAffineLattice b) π' := fun k r y ⟨z, hz⟩ ↦ by
    have hval' : 1 ≤ (∑ i, (y i : ℝ) * π (r i)) + (z j : ℝ) * π (-Pi.single j 1) := by
      have h := hsm.1 (k + 1) (Fin.snoc r (-Pi.single j 1)) (Fin.snoc y (z j))
        ⟨fun l ↦ if l = j then 0 else z l, by
          rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, hz]
          ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
            natCastVec_apply, Pi.single_apply]; by_cases hlj : l = j <;> simp [hlj]⟩
      rw [Fin.sum_univ_castSucc] at h; simpa using h
    have hdot_sum : (∑ i, (y i : ℝ) * dotProduct α (r i)) = c * (b j + (z j : ℝ)) := by
      have h1 : (∑ i, (y i : ℝ) * dotProduct α (r i)) = dotProduct α (∑ i, (y i : ℝ) • r i) := by
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]
      rw [h1, hz]; simp [α, dotProduct, Pi.single_apply]
    have hsum' : (∑ i, (y i : ℝ) * π' (r i)) =
        ((∑ i, (y i : ℝ) * π (r i)) - c * (b j + (z j : ℝ))) / β := by
      rw [← hdot_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [π']; ring
    rw [hsum', one_le_div hβ]; dsimp only [β, c] at hval' ⊢; linarith
  have heq := congrFun (hsm.2 π' β α α₀ hcgf' hβ.le hα_val
    (fun r ↦ by dsimp only [π']; rw [mul_div_cancel₀ _ hβ.ne']; linarith)
    (by dsimp only [β, α₀]; linarith)) (-Pi.single j 1)
  have hdot_e : dotProduct α (-Pi.single j 1) = -c := by simp [α, dotProduct, Pi.single_apply]
  dsimp only [π'] at heq; rw [hdot_e, show π (-Pi.single j 1) - -c = 0 by dsimp only [c]; ring,
    zero_div] at heq; linarith

private lemma map_neg_natCastVec_nonpos {ι : Type*} [Finite ι] [DecidableEq ι] {π : (ι → ℝ) → ℝ}
    (h0 : π 0 = 0) (he : ∀ i : ι, π (-Pi.single i 1) = 0) (hsub : Subadditive π) (z : ι → ℕ) :
    π (-natCastVec z) ≤ 0 := by
  let _ := Fintype.ofFinite ι
  have hrew : -natCastVec z = ∑ j : ι, (z j : ℝ) • (-Pi.single j 1) := by
    ext l; simp [Pi.single_apply, Finset.sum_neg_distrib]
  rw [hrew]
  exact (subadditive_map_sum_natCast_smul_le hsub h0 Finset.univ z _).trans_eq (by simp [he])

/-- **Cornuéjols–Yıldız characterization of continuous strongly minimal CGFs on a truncated affine
lattice**: for $b \le 0$, a continuous function $\pi : \mathbb{R}^\iota \to \mathbb{R}$ is
strongly minimal for $b + \mathbb{Z}_+^\iota$ if and only if $\pi(0) = 0$, $\pi(-e_i) = 0$ for all
$i \in \iota$, $\pi$ is subadditive, and $\pi(r) + \pi(b - r) = 1$ for all $r$. -/
theorem isStronglyMinimalCGF_truncatedAffineLattice_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ} (hb : b ≤ 0) {π : (ι → ℝ) → ℝ} (hcont : Continuous π) :
    IsStronglyMinimalCGF (truncatedAffineLattice b) π ↔
      π 0 = 0 ∧ (∀ i : ι, π (-Pi.single i 1) = 0) ∧
        Subadditive π ∧ (∀ r, π r + π (b - r) = 1) := by
  constructor
  · intro hsm
    have hmin := hsm.isMinimalCGF; have hsub := hmin.subadditive; have h0 := hmin.map_zero
    have he := map_neg_single_eq_zero_of_isStronglyMinimalCGF_truncated hb hsm
    obtain ⟨α, hα_le⟩ := exists_dotProduct_le_of_continuous_subadditive hcont hsub h0
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
      have hj := hα_le (-Pi.single j 1); rw [he j] at hj
      have : dotProduct α (-Pi.single j 1) = -α j := by simp [dotProduct, Pi.single_apply]
      linarith
    have hαb : dotProduct α b ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα_nn j) (hb j)
    refine ⟨h0, he, hsub, symmetry_of_linear_lower_bound (self_mem_truncatedAffineLattice b) hmin
      hα_le hαb ?_⟩
    rintro _ ⟨z, rfl⟩
    refine ⟨by rw [add_sub_cancel_left]; exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hα_nn j) (Nat.cast_nonneg _),
      by rw [show b - (b + natCastVec z) = -natCastVec z by abel]
         exact map_neg_natCastVec_nonpos h0 he hsub z⟩
  · rintro ⟨h0, he, hsub, hsym⟩
    have hπb : π b = 1 := by simpa [h0] using hsym 0
    have hcgf : IsCutGeneratingFunction (truncatedAffineLattice b) π := fun k r y ⟨z, hz⟩ ↦ by
      have hstep := hsub (∑ i, (y i : ℝ) • r i) (-natCastVec z)
      rw [show (∑ i, (y i : ℝ) • r i) + (-natCastVec z) = b by rw [hz]; abel, hπb] at hstep
      linarith [subadditive_map_sum_natCast_smul_le hsub h0 Finset.univ y r,
        map_neg_natCastVec_nonpos h0 he hsub z]
    refine ⟨hcgf, fun π' β α α₀ hπ' hβ hα hle h1 ↦ ?_⟩
    let f : (ι → ℝ) → ℝ := fun r ↦ β * π' r + dotProduct α r
    have hf_eq : ∀ r, f r = π r := fun r ↦ by
      linarith [(hπ'.linear_combination hβ hα h1).one_le_add_sub
        (self_mem_truncatedAffineLattice b) r, hle r, hle (b - r), hsym r]
    rcases validLinearIneq_truncatedAffineLattice_iff.mp hα with ⟨hα_nn, hα₀_le⟩
    have hβ_sum : β + dotProduct α b = 1 := by
      have hfb : β * π' b + dotProduct α b = 1 := by simpa [f, hπb] using hf_eq b
      nlinarith [hπ'.one_le_of_mem (self_mem_truncatedAffineLattice b)]
    have hα_zero : α = 0 := funext fun j ↦ by
      simp only [Pi.zero_apply]
      have hmem : b + Pi.single j 1 ∈ truncatedAffineLattice b :=
        ⟨Pi.single j 1, by ext l; simp [Pi.single_apply]⟩
      have hπ_ej : π (b + Pi.single j 1) = 1 := by
        have h := hsym (-Pi.single j 1); rw [he j, zero_add, sub_neg_eq_add] at h; exact h
      have hfej := hf_eq (b + Pi.single j 1)
      have hdot_ej : dotProduct α (b + Pi.single j 1) = dotProduct α b + α j := by
        rw [dotProduct_add]; congr 1; simp [dotProduct, Pi.single_apply]
      dsimp only [f] at hfej; rw [hπ_ej, hdot_ej] at hfej
      exact le_antisymm (by nlinarith [hπ'.one_le_of_mem hmem]) (hα_nn j)
    subst hα_zero; have hβ1 : β = 1 := by simpa using hβ_sum
    subst hβ1; ext r; simpa [f] using hf_eq r

end Characterizations

/-! ### 4. Hamel-basis obstruction and ambient extremality non-domination -/

section HamelAndExtremality

private lemma exists_ratLinear_vanish_one_and (b₀ : ℝ) :
    ∃ η : ℝ →ₗ[ℚ] ℝ, η 1 = 0 ∧ η b₀ = 0 ∧ ∃ v : ℝ, η v ≠ 0 := by
  let W : Submodule ℚ ℝ := Submodule.span ℚ ({(1 : ℝ), b₀} : Set ℝ)
  have hW_ct : (W : Set ℝ).Countable :=
    (countable_range (fun p : ℚ × ℚ ↦ p.1 • (1 : ℝ) + p.2 • b₀)).mono fun x hx ↦ by
      rcases Submodule.mem_span_pair.mp hx with ⟨a, c, rfl⟩; exact ⟨(a, c), rfl⟩
  have ⟨v, hv⟩ : ∃ v : ℝ, v ∉ (W : Set ℝ) := by
    by_contra! hall
    exact not_countable_univ_iff.mpr inferInstance (hW_ct.mono fun x _ ↦ hall x)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ
    (show Submodule.Quotient.mk (p := W) v ≠ 0 from
      fun h ↦ hv ((Submodule.Quotient.mk_eq_zero W).mp h))
  refine ⟨(Algebra.linearMap ℚ ℝ).comp (φ.comp W.mkQ), ?_, ?_, v, by simp [hφ]⟩
  · simp [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (by simp : (1 : ℝ) ∈ _))]
  · simp [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (by simp : b₀ ∈ _))]

private lemma not_isExtremeCGF_of_subset_affineLattice {ι : Type*} [Nonempty ι]
    {S : Set (ι → ℝ)} {b : ι → ℝ} (hS : S ⊆ affineLattice b) (π : (ι → ℝ) → ℝ) :
    ¬ IsExtremeCGF S π := by
  rintro ⟨hcgf, hext⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨η, hη1, hηb, v, hv⟩ := exists_ratLinear_vanish_one_and (b i₀)
  have hη_sum : ∀ {k : ℕ} (r : Fin k → ι → ℝ) (y : Fin k → ℕ),
      y ∈ integerFeasibleSet S r → (∑ i, (y i : ℝ) * η (r i i₀)) = 0 := fun r y hy ↦ by
    rcases hS hy with ⟨z, hz⟩
    have hcoord : (∑ i, (y i : ℝ) * r i i₀) = b i₀ + (z i₀ : ℝ) := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz i₀
    have hlin : (∑ i, (y i : ℝ) * η (r i i₀)) = η (∑ i, (y i : ℝ) * r i i₀) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        simpa only [Rat.smul_def, Rat.cast_natCast] using (η.map_smul (y i : ℚ) (r i i₀)).symm
    have hηz : η (z i₀ : ℝ) = 0 := by
      rw [show (z i₀ : ℝ) = (z i₀ : ℚ) • (1 : ℝ) by rw [Rat.smul_def]; simp,
        η.map_smul, hη1, smul_zero]
    rw [hlin, hcoord, map_add, hηb, hηz, add_zero]
  have hpert : ∀ s : ℝ, IsCutGeneratingFunction S (fun r ↦ π r + s * η (r i₀)) :=
    fun s k r y hy ↦ by
      have hsum : (∑ i, (y i : ℝ) * (π (r i) + s * η (r i i₀))) =
          (∑ i, (y i : ℝ) * π (r i)) + s * ∑ i, (y i : ℝ) * η (r i i₀) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum, hη_sum r y hy, mul_zero, add_zero]; exact hcgf k r y hy
  have heq := congrFun (hext _ _ (hpert 1) (hpert (-1)) fun r ↦ by ring) (fun _ ↦ v)
  exact hv (by linarith)

/-- **Hamel-basis obstruction on affine lattices**: for every nonempty $\iota$, $b \in
\mathbb{R}^\iota$, and $\pi$, $\pi$ fails unconstrained `IsExtremeCGF (affineLattice b) π`. -/
theorem not_isExtremeCGF_affineLattice {ι : Type*} [Nonempty ι] (b : ι → ℝ) (π : (ι → ℝ) → ℝ) :
    ¬ IsExtremeCGF (affineLattice b) π := not_isExtremeCGF_of_subset_affineLattice Subset.rfl π

/-- **Hamel-basis obstruction on truncated affine lattices**: for every nonempty $\iota$,
$b \in \mathbb{R}^\iota$, and $\pi$, $\pi$ fails unconstrained
`IsExtremeCGF (truncatedAffineLattice b) π`. -/
theorem not_isExtremeCGF_truncatedAffineLattice {ι : Type*} [Nonempty ι] (b : ι → ℝ)
    (π : (ι → ℝ) → ℝ) : ¬ IsExtremeCGF (truncatedAffineLattice b) π :=
  not_isExtremeCGF_of_subset_affineLattice (truncatedAffineLattice_subset_affineLattice b) π

private lemma eq_of_ambient_midpoint_rigidity {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    {b : ι → ℝ} (hb_mem : b ∈ S) {P : ((ι → ℝ) → ℝ) → Prop} {π π' : (ι → ℝ) → ℝ}
    (hPπ : P π) (hcgf : IsCutGeneratingFunction S π)
    (hext : ∀ π₁ π₂, P π₁ → P π₂ → IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
      (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂)
    (hπ' : IsCutGeneratingFunction S π') {β : ℝ} (hβ : 0 ≤ β) {α : ι → ℝ} {α₀ : ℝ}
    (hP_lin : ∀ {γ c : ℝ}, 0 ≤ γ → 0 ≤ c → P (fun r ↦ γ * π' r + dotProduct (c • α) r))
    (hP_dom : ∀ {f g : (ι → ℝ) → ℝ}, P f → P g → (∀ r, f r ≤ g r) → P (fun r ↦ 2 * g r - f r))
    (hα₀_np : α₀ ≤ 0) (hα : ValidLinearIneq S α α₀)
    (h1 : 1 ≤ β + α₀) (hle : ∀ r, β * π' r + dotProduct α r ≤ π r)
    (hno_neg_α₀ : α₀ < 0 → (∀ r, dotProduct α r = α₀ * π' r) → False) : π' = π := by
  have hextL : ∀ π₁ π₂, P π₁ → P π₂ → IsCutGeneratingFunction S π₁ →
      IsCutGeneratingFunction S π₂ → (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π :=
    fun π₁ π₂ h₁p h₂p h₁c h₂c hmid ↦
      funext fun r ↦ by linarith [congrFun (hext π₁ π₂ h₁p h₂p h₁c h₂c hmid) r, hmid r]
  have hβ1 : 1 ≤ β := by linarith
  let f : (ι → ℝ) → ℝ := fun r ↦ β * π' r + dotProduct α r
  have hPf : P f := by simpa only [one_smul] using hP_lin hβ zero_le_one
  have hf_eq : f = π := hextL f (fun r ↦ 2 * π r - f r) hPf (hP_dom hPf hPπ hle)
    (hπ'.linear_combination hβ hα h1) (hcgf.mono fun r ↦ by linarith [hle r]) fun r ↦ by ring
  let δ : ℝ := 1 / (2 * (1 + |α₀|))
  have hdenom : 0 < 2 * (1 + |α₀|) := by positivity
  have hδ_pos : 0 < δ := div_pos zero_lt_one hdenom
  have hδ_abs : δ * |α₀| ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hdenom two_pos]
    linarith [abs_nonneg α₀]
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ hdenom two_pos]; linarith [abs_nonneg α₀]
  have habs_δα : |δ * α₀| = δ * |α₀| := by rw [abs_mul, abs_of_pos hδ_pos]
  have hβ₁ : 0 ≤ β + δ * α₀ := by linarith [neg_abs_le (δ * α₀)]
  have hβ₂ : 0 ≤ β - δ * α₀ := by linarith [le_abs_self (δ * α₀)]
  have hαs : ∀ t : ℝ, 0 ≤ t → ValidLinearIneq S (t • α) (t * α₀) := fun t ht s hs ↦ by
    rw [smul_dotProduct, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hα s hs) ht
  have heq₁ := hextL
    (fun r ↦ (β + δ * α₀) * π' r + dotProduct ((1 - δ) • α) r)
    (fun r ↦ (β - δ * α₀) * π' r + dotProduct ((1 + δ) • α) r)
    (hP_lin hβ₁ (by linarith)) (hP_lin hβ₂ (by linarith))
    (hπ'.linear_combination hβ₁ (hαs _ (by linarith)) (by linarith))
    (hπ'.linear_combination hβ₂ (hαs _ (by linarith)) (by linarith)) fun r ↦ by
      have hr := (congrFun hf_eq r).symm; dsimp only [f] at hr
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; linarith
  have hprop : ∀ r, dotProduct α r = α₀ * π' r := fun r ↦ by
    have hr1 := congrFun heq₁ r; have hr2 := congrFun hf_eq r; dsimp only [f] at hr2
    rw [smul_dotProduct, smul_eq_mul] at hr1
    rcases mul_eq_zero.mp (by linarith : δ * (α₀ * π' r - dotProduct α r) = 0) with h0 | hsub <;>
      linarith
  rcases eq_or_lt_of_le hα₀_np with rfl | hα₀_neg
  · classical
    have hα_zero : α = 0 := funext fun j ↦ by simpa using hprop (Pi.single j 1)
    subst hα_zero
    have hf_eq' : (fun r ↦ β * π' r) = π := funext fun r ↦ by simpa [f] using congrFun hf_eq r
    by_contra hne
    have hβ_gt : 1 < β := lt_of_le_of_ne hβ1 fun h ↦ hne (by subst h; simpa using hf_eq')
    let η := (β - 1) / 2
    have heq_η := congrFun (hextL (fun r ↦ (β - η) * π' r) (fun r ↦ (β + η) * π' r)
      (by simpa using hP_lin (γ := β - η) (c := 0) (by dsimp only [η]; linarith) le_rfl)
      (by simpa using hP_lin (γ := β + η) (c := 0) (by dsimp only [η]; linarith) le_rfl)
      (hπ'.smul_of_one_le (by dsimp only [η]; linarith))
      (hπ'.smul_of_one_le (by dsimp only [η]; linarith))
      fun r ↦ by linarith [(congrFun hf_eq' r).symm]) b
    have hfb := congrFun hf_eq' b; dsimp only [η] at heq_η
    nlinarith [hπ'.one_le_of_mem hb_mem]
  · exact False.elim (hno_neg_α₀ hα₀_neg hprop)

private lemma truncated_no_neg_alpha0 {ι : Type*} [Fintype ι] {b α : ι → ℝ} {α₀ : ℝ}
    {π' : (ι → ℝ) → ℝ} (hπ' : IsCutGeneratingFunction (truncatedAffineLattice b) π')
    (hα_nn : ∀ i, 0 ≤ α i) (hα₀_neg : α₀ < 0) (hprop : ∀ r, dotProduct α r = α₀ * π' r) :
    False := by
  by_cases hα0 : α = 0
  · subst hα0; have hb_eq := hprop b; simp only [zero_dotProduct] at hb_eq
    nlinarith [hπ'.one_le_of_mem (self_mem_truncatedAffineLattice b)]
  · have ⟨j, hj⟩ : ∃ j, 0 < α j := by
      by_contra! hall; exact hα0 (funext fun j ↦ le_antisymm (hall j) (hα_nn j))
    obtain ⟨m, hm⟩ := exists_nat_gt ((α₀ - dotProduct α b) / α j)
    classical
    let s := b + natCastVec (Pi.single j m)
    have hdot : dotProduct α s = dotProduct α b + (m : ℝ) * α j := by
      dsimp only [s]; rw [dotProduct_add]; congr 1; simp [dotProduct, Pi.single_apply, mul_comm]
    nlinarith [hprop s, hπ'.one_le_of_mem (⟨Pi.single j m, rfl⟩ : s ∈ truncatedAffineLattice b),
      (div_lt_iff₀ hj).mp hm]

private lemma midpoint_eq_of_mem_extremePoints {ι : Type*} {S : Set (ι → ℝ)}
    {P : ((ι → ℝ) → ℝ) → Prop} {π : (ι → ℝ) → ℝ}
    (hπ : π ∈ Set.extremePoints ℝ {f | P f ∧ IsCutGeneratingFunction S f}) :
    ∀ π₁ π₂, P π₁ → P π₂ → IsCutGeneratingFunction S π₁ → IsCutGeneratingFunction S π₂ →
      (∀ r, π r = (π₁ r + π₂ r) / 2) → π₁ = π₂ := fun π₁ π₂ h₁p h₂p h₁c h₂c hmid ↦ by
  have heq₁ : π₁ = π := (mem_extremePoints_iff_left.mp hπ).2 π₁ ⟨h₁p, h₁c⟩ π₂ ⟨h₂p, h₂c⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      funext fun r ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hmid r]⟩
  ext r; linarith [congrFun heq₁ r, hmid r]

/-- Strong-minimality conic non-domination for `IsExtremeContinuousCGF` on
$b + \mathbb{Z}^\iota$. -/
theorem eq_of_isExtremeContinuousCGF_affineLattice {ι : Type*} [Fintype ι]
    {b : ι → ℝ} {π π' : (ι → ℝ) → ℝ}
    (hπ : IsExtremeContinuousCGF (affineLattice b) π)
    (hcont' : Continuous π') (hπ' : IsCutGeneratingFunction (affineLattice b) π')
    {β : ℝ} (hβ : 0 ≤ β) {α : ι → ℝ} {α₀ : ℝ}
    (hα : ValidLinearIneq (affineLattice b) α α₀)
    (h1 : 1 ≤ β + α₀) (hle : ∀ r, β * π' r + dotProduct α r ≤ π r) : π' = π := by
  rcases hπ with ⟨hcont, hcgf, hext⟩
  rcases validLinearIneq_affineLattice_iff.mp hα with ⟨rfl, hα₀⟩
  exact eq_of_ambient_midpoint_rigidity (self_mem_affineLattice b) (P := Continuous) hcont hcgf
    hext hπ' hβ
    (fun _ _ ↦ (continuous_const.mul hcont').add (continuous_const.dotProduct continuous_id))
    (fun hf hg _ ↦ (continuous_const.mul hg).sub hf) hα₀ hα h1 hle
    fun _ hprop ↦ by
      have hb_eq := hprop b; simp only [zero_dotProduct] at hb_eq
      nlinarith [hπ'.one_le_of_mem (self_mem_affineLattice b)]

/-- Strong-minimality conic non-domination in the cone of nonnegative CGFs on
$b + \mathbb{Z}^\iota$. -/
theorem eq_of_mem_extremePoints_nonneg_affineLattice {ι : Type*} [Fintype ι]
    {b : ι → ℝ} {π π' : (ι → ℝ) → ℝ}
    (hπ : π ∈ Set.extremePoints ℝ
      {f : (ι → ℝ) → ℝ | (∀ r, 0 ≤ f r) ∧ IsCutGeneratingFunction (affineLattice b) f})
    (hnn' : ∀ r, 0 ≤ π' r) (hπ' : IsCutGeneratingFunction (affineLattice b) π')
    {β : ℝ} (hβ : 0 ≤ β) {α : ι → ℝ} {α₀ : ℝ}
    (hα : ValidLinearIneq (affineLattice b) α α₀)
    (h1 : 1 ≤ β + α₀) (hle : ∀ r, β * π' r + dotProduct α r ≤ π r) : π' = π := by
  rcases validLinearIneq_affineLattice_iff.mp hα with ⟨rfl, hα₀⟩
  exact eq_of_ambient_midpoint_rigidity (self_mem_affineLattice b) (P := fun f ↦ ∀ r, 0 ≤ f r)
    hπ.1.1 hπ.1.2 (midpoint_eq_of_mem_extremePoints hπ) hπ' hβ
    (fun hγ _ r ↦ by simpa using mul_nonneg hγ (hnn' r))
    (fun _ hg hfg r ↦ by linarith [hg r, hfg r]) hα₀ hα h1 hle
    fun _ hprop ↦ by
      have hb_eq := hprop b; simp only [zero_dotProduct] at hb_eq
      nlinarith [hπ'.one_le_of_mem (self_mem_affineLattice b)]

/-- Strong-minimality conic non-domination for `IsExtremeContinuousCGF` on a truncated affine
lattice $b + \mathbb{Z}_+^\iota$ with $b \le 0$. -/
theorem eq_of_isExtremeContinuousCGF_truncatedAffineLattice {ι : Type*} [Fintype ι]
    {b : ι → ℝ} (hb : b ≤ 0) {π π' : (ι → ℝ) → ℝ}
    (hπ : IsExtremeContinuousCGF (truncatedAffineLattice b) π)
    (hcont' : Continuous π') (hπ' : IsCutGeneratingFunction (truncatedAffineLattice b) π')
    {β : ℝ} (hβ : 0 ≤ β) {α : ι → ℝ} {α₀ : ℝ}
    (hα : ValidLinearIneq (truncatedAffineLattice b) α α₀)
    (h1 : 1 ≤ β + α₀) (hle : ∀ r, β * π' r + dotProduct α r ≤ π r) : π' = π := by
  rcases hπ with ⟨hcont, hcgf, hext⟩
  rcases validLinearIneq_truncatedAffineLattice_iff.mp hα with ⟨hα_nn, hα₀_le⟩
  exact eq_of_ambient_midpoint_rigidity (self_mem_truncatedAffineLattice b) (P := Continuous)
    hcont hcgf hext hπ' hβ
    (fun _ _ ↦ (continuous_const.mul hcont').add (continuous_const.dotProduct continuous_id))
    (fun hf hg _ ↦ (continuous_const.mul hg).sub hf)
    (hα₀_le.trans (Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα_nn j) (hb j)))
    hα h1 hle (truncated_no_neg_alpha0 hπ' hα_nn)

/-- Strong-minimality conic non-domination in the cone of $\mathbb{R}_+$-nonnegative CGFs on a
truncated affine lattice $b + \mathbb{Z}_+^\iota$ with $b \le 0$. -/
theorem eq_of_mem_extremePoints_nonnegOnNonneg_truncatedAffineLattice {ι : Type*} [Fintype ι]
    {b : ι → ℝ} (hb : b ≤ 0) {π π' : (ι → ℝ) → ℝ}
    (hπ : π ∈ Set.extremePoints ℝ {f : (ι → ℝ) → ℝ | (∀ r, (∀ i, 0 ≤ r i) → 0 ≤ f r) ∧
      IsCutGeneratingFunction (truncatedAffineLattice b) f})
    (hnn' : ∀ r, (∀ i, 0 ≤ r i) → 0 ≤ π' r)
    (hπ' : IsCutGeneratingFunction (truncatedAffineLattice b) π')
    {β : ℝ} (hβ : 0 ≤ β) {α : ι → ℝ} {α₀ : ℝ}
    (hα : ValidLinearIneq (truncatedAffineLattice b) α α₀)
    (h1 : 1 ≤ β + α₀) (hle : ∀ r, β * π' r + dotProduct α r ≤ π r) : π' = π := by
  rcases validLinearIneq_truncatedAffineLattice_iff.mp hα with ⟨hα_nn, hα₀_le⟩
  exact eq_of_ambient_midpoint_rigidity (self_mem_truncatedAffineLattice b)
    (P := fun f ↦ ∀ r, (∀ i, 0 ≤ r i) → 0 ≤ f r) hπ.1.1 hπ.1.2
    (midpoint_eq_of_mem_extremePoints hπ) hπ' hβ
    (fun hγ hc r hr ↦ add_nonneg (mul_nonneg hγ (hnn' r hr))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg hc (hα_nn i)) (hr i)))
    (fun _ hg hfg r hr ↦ by linarith [hg r hr, hfg r])
    (hα₀_le.trans (Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα_nn j) (hb j)))
    hα h1 hle (truncated_no_neg_alpha0 hπ' hα_nn)

end HamelAndExtremality

/-! ### 5. The Gomory tent function and nontrivial separation witnesses -/

section GomoryTent

/-- The symmetric 1-periodic Gomory tent function $\tau(x) = 2 \min(\{x\}, 1 - \{x\})$. -/
noncomputable def gomoryTent (x : ℝ) : ℝ := 2 * min (Int.fract x) (1 - Int.fract x)

lemma gomoryTent_def (x : ℝ) : gomoryTent x = 2 * min (Int.fract x) (1 - Int.fract x) := by rfl

@[simp, grind =] lemma gomoryTent_apply (x : ℝ) :
    gomoryTent x = 2 * min (Int.fract x) (1 - Int.fract x) := by rfl

lemma gomoryTent_intCast (z : ℤ) : gomoryTent (z : ℝ) = 0 := by simp [gomoryTent]

lemma gomoryTent_zero : gomoryTent 0 = 0 := by simp

lemma gomoryTent_neg_one : gomoryTent (-1) = 0 := by simpa using gomoryTent_intCast (-1)

/-- `gomoryTent` is $1$-periodic. -/
theorem gomoryTent_periodic_one : Function.Periodic gomoryTent 1 := fun x ↦ by simp [gomoryTent]

/-- `gomoryTent` is everywhere nonnegative. -/
theorem gomoryTent_nonneg (x : ℝ) : 0 ≤ gomoryTent x :=
  mul_nonneg zero_le_two (le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le))

/-- `gomoryTent` is everywhere bounded above by $1$. -/
theorem gomoryTent_le_one (x : ℝ) : gomoryTent x ≤ 1 := by
  rw [gomoryTent_apply]
  rcases le_total (Int.fract x) (1 / 2) with h | h
  · linarith [min_le_left (Int.fract x) (1 - Int.fract x)]
  · linarith [min_le_right (Int.fract x) (1 - Int.fract x)]

private lemma min_fract_le_abs_sub_int (x : ℝ) (z : ℤ) :
    min (Int.fract x) (1 - Int.fract x) ≤ |x - z| := by
  have hfl := Int.fract_add_floor x
  rcases le_or_gt z ⌊x⌋ with hz | hz
  · have : (z : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith [Int.fract_nonneg x])]
    exact (min_le_left _ _).trans (by linarith)
  · have : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz
    rw [abs_of_nonpos (by linarith [Int.fract_lt_one x])]
    exact (min_le_right _ _).trans (by linarith)

/-- `gomoryTent` is subadditive on $\mathbb{R}$. -/
theorem subadditive_gomoryTent : Subadditive gomoryTent := fun x y ↦ by
  have hex : ∀ t : ℝ, ∃ z : ℤ, min (Int.fract t) (1 - Int.fract t) = |t - z| := fun t ↦ by
    have hfl := Int.fract_add_floor t
    rcases le_total (Int.fract t) (1 - Int.fract t) with h | h
    · exact ⟨⌊t⌋, by rw [min_eq_left h, abs_of_nonneg (by linarith [Int.fract_nonneg t])]; linarith⟩
    · exact ⟨⌊t⌋ + 1, by
        rw [min_eq_right h, Int.cast_add, Int.cast_one,
          abs_of_nonpos (by linarith [Int.fract_lt_one t])]; linarith⟩
  obtain ⟨z₁, hz₁⟩ := hex x; obtain ⟨z₂, hz₂⟩ := hex y
  have htri : |x + y - ((z₁ + z₂ : ℤ) : ℝ)| ≤ |x - z₁| + |y - z₂| := by
    rw [show x + y - ((z₁ + z₂ : ℤ) : ℝ) = (x - z₁) + (y - z₂) by push_cast; ring]
    exact abs_add_le _ _
  rw [gomoryTent_apply, gomoryTent_apply, gomoryTent_apply]
  linarith [min_fract_le_abs_sub_int (x + y) (z₁ + z₂)]

/-- `gomoryTent` is continuous on $\mathbb{R}$. -/
theorem continuous_gomoryTent : Continuous gomoryTent :=
  (lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, NNReal.coe_ofNat, abs_sub_le_iff]
    have hbd : ∀ t : ℝ, gomoryTent t ≤ 2 * |t| := fun t ↦ by
      have := min_fract_le_abs_sub_int t 0; simp only [Int.cast_zero, sub_zero] at this
      rw [gomoryTent_apply]; linarith
    exact ⟨(subadditive_gomoryTent.sub_le x y).trans (hbd (x - y)),
      (subadditive_gomoryTent.sub_le y x).trans ((hbd (y - x)).trans_eq (by rw [abs_sub_comm]))⟩ :
    LipschitzWith 2 gomoryTent).continuous

/-- Symmetry identity for `gomoryTent` with shift $b = -1/2$. -/
theorem gomoryTent_add_neg_half_sub (x : ℝ) : gomoryTent x + gomoryTent (-1 / 2 - x) = 1 := by
  have hfl := Int.fract_add_floor x
  have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x
  rcases lt_trichotomy (Int.fract x) (1 / 2) with hlt | heq | hgt
  · have hfr : Int.fract (-1 / 2 - x) = 1 / 2 - Int.fract x := by
      rw [show -1 / 2 - x = (1 / 2 - Int.fract x) + ((-(⌊x⌋ + 1) : ℤ) : ℝ) by push_cast; linarith,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [gomoryTent_apply, gomoryTent_apply, hfr, min_eq_left (by linarith),
      min_eq_left (by linarith)]; ring
  · rw [show -1 / 2 - x = ((-(⌊x⌋ + 1) : ℤ) : ℝ) by push_cast; linarith,
      gomoryTent_intCast, add_zero, gomoryTent_apply, heq]; norm_num
  · have hfr : Int.fract (-1 / 2 - x) = 3 / 2 - Int.fract x := by
      rw [show -1 / 2 - x = (3 / 2 - Int.fract x) + ((-(⌊x⌋ + 2) : ℤ) : ℝ) by push_cast; linarith,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [gomoryTent_apply, gomoryTent_apply, hfr, min_eq_right (by linarith),
      min_eq_right (by linarith)]; ring

/-- The lifted Gomory tent is strongly minimal on $-1/2 + \mathbb{Z}^1$. -/
theorem isStronglyMinimalCGF_affineLattice_gomoryTent :
    IsStronglyMinimalCGF (affineLattice (scalarConst (-1 / 2))) (scalarLift gomoryTent) :=
  (isStronglyMinimalCGF_affineLattice_iff
    (continuous_scalarLift_iff.mpr continuous_gomoryTent)).mpr
    ⟨fun r ↦ gomoryTent_nonneg (r 0), fun z ↦ gomoryTent_intCast (z 0),
     subadditive_scalarLift_iff.mpr subadditive_gomoryTent,
     fun r ↦ gomoryTent_add_neg_half_sub (r 0)⟩

/-- The lifted Gomory tent is strongly minimal on $-1/2 + \mathbb{Z}_+^1$. -/
theorem isStronglyMinimalCGF_truncatedAffineLattice_gomoryTent :
    IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst (-1 / 2)))
      (scalarLift gomoryTent) :=
  (isStronglyMinimalCGF_truncatedAffineLattice_iff (scalarConst_le_zero_iff.mpr (by norm_num))
    (continuous_scalarLift_iff.mpr continuous_gomoryTent)).mpr
    ⟨gomoryTent_zero, fun i ↦ by fin_cases i; simpa using gomoryTent_neg_one,
     subadditive_scalarLift_iff.mpr subadditive_gomoryTent,
     fun r ↦ gomoryTent_add_neg_half_sub (r 0)⟩

private lemma linear_on_Icc_zero_half_of_additive {f : ℝ → ℝ} (hcont : Continuous f)
    (hf0 : f 0 = 0) (hfhalf : f (1 / 2) = 1)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 / 2 → f (x + y) = f x + f y)
    (x : ℝ) (hx0 : 0 ≤ x) (hxh : x ≤ 1 / 2) : f x = 2 * x := by
  have hmul : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → (n : ℝ) * t ≤ 1 / 2 →
      f ((n : ℝ) * t) = (n : ℝ) * f t := fun n t ht hnt ↦ by
    induction n with
    | zero => simp [hf0]
    | succ k ih =>
      have hnt' : (k : ℝ) * t + t ≤ 1 / 2 := by push_cast at hnt; linarith
      rw [show ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t by push_cast; ring,
        hadd _ _ (mul_nonneg (Nat.cast_nonneg k) ht) ht hnt', ih (by linarith)]; push_cast; ring
  have hgrid : ∀ (n k : ℕ), 0 < n → k ≤ n →
      f ((k : ℝ) / (2 * (n : ℝ))) = 2 * ((k : ℝ) / (2 * (n : ℝ))) := fun n k hn hkn ↦ by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hunit : f (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by
      have h1 := hmul n (1 / (2 * (n : ℝ))) (by positivity) (by field_simp [hn'.ne']; linarith)
      rw [show (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 by field_simp [hn'.ne'], hfhalf] at h1
      rw [eq_div_iff hn'.ne']; linarith
    have hk_le : (k : ℝ) * (1 / (2 * (n : ℝ))) ≤ 1 / 2 := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h3 := hmul k (1 / (2 * (n : ℝ))) (by positivity) hk_le
    rw [mul_one_div] at h3; rw [h3, hunit]; field_simp [hn'.ne']
  have hcl : IsClosed {t : ℝ | f t = 2 * t} :=
    isClosed_eq hcont (continuous_const.mul continuous_id)
  have hmem : x ∈ closure {t : ℝ | f t = 2 * t} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ε))
    let N := n + 1; let k := ⌊2 * (N : ℝ) * x⌋₊
    have hk_lo : (k : ℝ) ≤ 2 * (N : ℝ) * x := Nat.floor_le (by positivity)
    have hk_hi : 2 * (N : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨(k : ℝ) / (2 * (N : ℝ)),
      hgrid N k (Nat.succ_pos n) (Nat.floor_le_of_le (by nlinarith)), ?_⟩
    have hnn : 0 ≤ x - (k : ℝ) / (2 * (N : ℝ)) :=
      sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
    rw [Real.dist_eq, abs_of_nonneg hnn]
    have hstep : 1 / (2 * (N : ℝ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / (2 * ε) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
      linarith [(div_lt_iff₀ (by positivity)).mp h1]
    have hdiff : x - (k : ℝ) / (2 * (N : ℝ)) < 1 / (2 * (N : ℝ)) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]; linarith
    linarith
  exact show x ∈ {t : ℝ | f t = 2 * t} from hcl.closure_eq ▸ hmem

/-- The lifted Gomory tent is extreme in `IsExtremeContinuousCGF` on $-1/2 + \mathbb{Z}^1$. -/
theorem isExtremeContinuousCGF_affineLattice_gomoryTent :
    IsExtremeContinuousCGF (affineLattice (scalarConst (-1 / 2))) (scalarLift gomoryTent) := by
  have hsm := isStronglyMinimalCGF_affineLattice_gomoryTent
  refine ⟨continuous_scalarLift_iff.mpr continuous_gomoryTent, hsm.1,
    fun π₁ π₂ hc₁ hc₂ h₁ h₂ hmid ↦ ?_⟩
  rcases (isStronglyMinimalCGF_affineLattice_iff hc₁).mp
    ((isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF hc₁).mpr
      (hsm.isMinimalCGF.of_midpoint_left h₁ h₂ hmid)) with ⟨_, hz₁, hsub₁, hsym₁⟩
  rcases (isStronglyMinimalCGF_affineLattice_iff hc₂).mp
    ((isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF hc₂).mpr
      (hsm.isMinimalCGF.of_midpoint_right h₁ h₂ hmid)) with ⟨_, _, hsub₂, _⟩
  let f₁ : ℝ → ℝ := fun x ↦ π₁ (scalarConst x); let f₂ : ℝ → ℝ := fun x ↦ π₂ (scalarConst x)
  have hf₁_cont : Continuous f₁ := hc₁.comp (continuous_pi fun _ ↦ continuous_id)
  have hf₁_0 : f₁ 0 = 0 := by
    simpa [f₁, show scalarConst 0 = intCastVec 0 by ext i; simp] using hz₁ 0
  have hf₁_per : ∀ x (z : ℤ), f₁ (x + z) = f₁ x := fun x z ↦ by
    simpa [f₁, show scalarConst x + intCastVec (fun _ : Fin 1 ↦ z) = scalarConst (x + z) by
      ext i; simp] using periodic_intCastVec_of_subadditive hz₁ hsub₁ (scalarConst x) (fun _ ↦ z)
  have hf₁_nh : f₁ (-1 / 2) = 1 := by
    have := hsym₁ 0; rw [sub_zero, show π₁ 0 = 0 by simpa using hz₁ 0] at this
    dsimp only [f₁]; linarith
  have hf₁_h : f₁ (1 / 2) = 1 := by have := hf₁_per (-1 / 2) 1; norm_num at this; linarith
  have hmid_sc : ∀ t, gomoryTent t = (f₁ t + f₂ t) / 2 := fun t ↦ by
    simpa [f₁, f₂] using hmid (scalarConst t)
  have hgt_pos : ∀ t, 0 ≤ t → t ≤ 1 / 2 → gomoryTent t = 2 * t := fun t ht0 hth ↦ by
    rw [gomoryTent_apply, Int.fract_eq_self.mpr ⟨ht0, by linarith⟩, min_eq_left (by linarith)]
  have hgt_neg : ∀ t, 0 ≤ t → t ≤ 1 / 2 → gomoryTent (-t) = 2 * t := fun t ht0 hth ↦ by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · rw [gomoryTent_apply, show Int.fract (-t) = 1 - t by
        rw [show -t = (1 - t) + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩], min_eq_right (by linarith)]; ring
  have hpos_eq := linear_on_Icc_zero_half_of_additive hf₁_cont hf₁_0 hf₁_h fun x y hx hy hxy ↦ by
    have h1s : f₁ (x + y) ≤ f₁ x + f₁ y := hsub₁ (scalarConst x) (scalarConst y)
    have h2s : f₂ (x + y) ≤ f₂ x + f₂ y := hsub₂ (scalarConst x) (scalarConst y)
    linarith [hgt_pos x hx (by linarith), hgt_pos y hy (by linarith),
      hgt_pos (x + y) (by linarith) hxy, hmid_sc x, hmid_sc y, hmid_sc (x + y)]
  have hneg_eq := linear_on_Icc_zero_half_of_additive (f := fun t ↦ f₁ (-t))
    (hf₁_cont.comp continuous_neg) (by simpa using hf₁_0)
    (by convert hf₁_nh using 2; norm_num) fun x y hx hy hxy ↦ by
      have ha : scalarConst (-(x + y)) = scalarConst (-x) + scalarConst (-y) := by
        ext i; simp; ring
      have h1s : f₁ (-(x + y)) ≤ f₁ (-x) + f₁ (-y) := by dsimp only [f₁]; rw [ha]; exact hsub₁ _ _
      have h2s : f₂ (-(x + y)) ≤ f₂ (-x) + f₂ (-y) := by dsimp only [f₂]; rw [ha]; exact hsub₂ _ _
      linarith [hgt_neg x hx (by linarith), hgt_neg y hy (by linarith),
        hgt_neg (x + y) (by linarith) hxy, hmid_sc (-x), hmid_sc (-y), hmid_sc (-(x + y))]
  have hπ₁_eq : π₁ = scalarLift gomoryTent := funext fun r ↦ by
    rw [show r = scalarConst (r 0) from funext fun i ↦ by fin_cases i; rfl, scalarLift_scalarConst]
    change f₁ (r 0) = gomoryTent (r 0)
    have hfx : f₁ (r 0) = f₁ (Int.fract (r 0)) := by
      have := hf₁_per (Int.fract (r 0)) ⌊r 0⌋; rwa [Int.fract_add_floor] at this
    rw [hfx, gomoryTent_apply]
    rcases le_total (Int.fract (r 0)) (1 / 2) with h | h
    · rw [min_eq_left (by linarith)]; exact hpos_eq _ (Int.fract_nonneg _) h
    · rw [min_eq_right (by linarith)]
      rw [show f₁ (Int.fract (r 0)) = f₁ (-(1 - Int.fract (r 0))) by
        simpa [show -(1 - Int.fract (r 0)) + (1 : ℤ) = Int.fract (r 0) by push_cast; ring] using
          hf₁_per (-(1 - Int.fract (r 0))) 1]
      exact hneg_eq _ (sub_nonneg.mpr (Int.fract_lt_one _).le) (by linarith)
  ext r; linarith [congrFun hπ₁_eq r, hmid r]

private lemma fin2_neg_half_witness :
    let b : Fin 2 → ℝ := ![-1 / 2, 0]
    let π : (Fin 2 → ℝ) → ℝ := fun r ↦ gomoryTent (r 0)
    b ∉ Set.range (intCastVec : (Fin 2 → ℤ) → (Fin 2 → ℝ)) ∧
      IsStronglyMinimalCGF (affineLattice b) π ∧
      IsExtremeContinuousCGF (affineLattice b) π := by
  let b : Fin 2 → ℝ := ![-1 / 2, 0]; let π : (Fin 2 → ℝ) → ℝ := fun r ↦ gomoryTent (r 0)
  have hb : b ∉ Set.range (intCastVec : (Fin 2 → ℤ) → (Fin 2 → ℝ)) := fun ⟨z, hz⟩ ↦ by
    have hz0 := congrFun hz 0; simp only [intCastVec_apply, b, Matrix.cons_val_zero] at hz0
    have : (2 : ℤ) * z 0 = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z 0 : ℝ) = -1)
    omega
  have hcont : Continuous π := continuous_gomoryTent.comp (continuous_apply (0 : Fin 2))
  have hsm : IsStronglyMinimalCGF (affineLattice b) π :=
    (isStronglyMinimalCGF_affineLattice_iff hcont).mpr
      ⟨fun r ↦ gomoryTent_nonneg (r 0), fun z ↦ gomoryTent_intCast (z 0),
       fun r₁ r₂ ↦ subadditive_gomoryTent (r₁ 0) (r₂ 0),
       fun r ↦ by
         change gomoryTent (r 0) + gomoryTent ((b - r) 0) = 1
         simpa [b] using gomoryTent_add_neg_half_sub (r 0)⟩
  refine ⟨hb, hsm, hcont, hsm.1, fun π₁ π₂ hc₁ hc₂ h₁ h₂ hmid ↦ ?_⟩
  have hm₁ := hsm.isMinimalCGF.of_midpoint_left h₁ h₂ hmid
  have hnn₁ := nonneg_of_isStronglyMinimalCGF_affineLattice hc₁
    ((isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF hc₁).mpr hm₁)
  have hnn₂ := nonneg_of_isStronglyMinimalCGF_affineLattice hc₂
    ((isStronglyMinimalCGF_affineLattice_iff_isMinimalCGF hc₂).mpr
      (hsm.isMinimalCGF.of_midpoint_right h₁ h₂ hmid))
  have hslice : ∀ {g : (Fin 2 → ℝ) → ℝ}, IsCutGeneratingFunction (affineLattice b) g →
      IsCutGeneratingFunction (affineLattice (scalarConst (-1 / 2))) (fun u ↦ g ![u 0, 0]) :=
    fun hg k r y ⟨z, hz⟩ ↦ hg k (fun m ↦ ![r m 0, 0]) y ⟨![z 0, 0], by
      have hz0 := congrFun hz 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, scalarConst_apply,
        Pi.add_apply, intCastVec_apply] at hz0
      ext j; fin_cases j
      · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply, b] using hz0
      · simp [Finset.sum_apply, intCastVec_apply, b]⟩
  have hc_emb : Continuous (fun u : Fin 1 → ℝ ↦ (![u 0, 0] : Fin 2 → ℝ)) :=
    continuous_pi fun j ↦ by fin_cases j; exacts [continuous_apply 0, continuous_const]
  have heq_sl := isExtremeContinuousCGF_affineLattice_gomoryTent.2.2
    (fun u ↦ π₁ ![u 0, 0]) (fun u ↦ π₂ ![u 0, 0])
    (hc₁.comp hc_emb) (hc₂.comp hc_emb) (hslice h₁) (hslice h₂) (fun u ↦ hmid ![u 0, 0])
  have heq₁ : π₁ = π := funext fun r ↦ by
    have horth : ∀ t : ℝ, π₁ ![0, t] = 0 := fun t ↦ by
      have hm := hmid ![0, t]; simp only [Matrix.cons_val_zero, gomoryTent_zero] at hm
      linarith [hnn₁ ![0, t], hnn₂ ![0, t]]
    have hr0 : π₁ ![r 0, 0] = gomoryTent (r 0) := by
      have h12 := congrFun heq_sl (scalarConst (r 0)); simp only [scalarConst_apply] at h12
      have hm := hmid ![r 0, 0]; dsimp only [π, Matrix.cons_val_zero] at hm; linarith
    have h1 := hm₁.subadditive ![r 0, 0] ![0, r 1]
    have h2 := hm₁.subadditive r ![0, -r 1]
    rw [show (![r 0, 0] : Fin 2 → ℝ) + ![0, r 1] = r by ext j; fin_cases j <;> simp] at h1
    rw [show r + ![0, -r 1] = ![r 0, 0] by ext j; fin_cases j <;> simp] at h2
    exact le_antisymm (by linarith [hr0, horth (r 1)]) (by linarith [hr0, horth (-r 1)])
  ext r; linarith [congrFun heq₁ r, hmid r]

/-- `[Nontrivial]` separation witness for `IsCutGeneratingFunction` on $\mathrm{Fin}\, 2 \to
\mathbb{R}$. -/
theorem exists_isCutGeneratingFunction_and_not_fin2 :
    ∃ (b : Fin 2 → ℝ) (π₁ π₂ : (Fin 2 → ℝ) → ℝ),
      b ∉ Set.range (intCastVec : (Fin 2 → ℤ) → (Fin 2 → ℝ)) ∧
      IsCutGeneratingFunction (affineLattice b) π₁ ∧
      ¬ IsCutGeneratingFunction (affineLattice b) π₂ := by
  obtain ⟨hb, hsm, _⟩ := fin2_neg_half_witness
  exact ⟨![-1 / 2, 0], fun r ↦ gomoryTent (r 0), fun _ ↦ 0, hb, hsm.1,
    fun h0 ↦ by linarith [h0.one_le_of_mem (self_mem_affineLattice ![-1 / 2, 0])]⟩

/-- `[Nontrivial]` separation witness for `IsStronglyMinimalCGF` on $\mathrm{Fin}\, 2 \to
\mathbb{R}$. -/
theorem exists_isStronglyMinimalCGF_and_not_fin2 :
    ∃ (b : Fin 2 → ℝ) (π₁ π₂ : (Fin 2 → ℝ) → ℝ),
      b ∉ Set.range (intCastVec : (Fin 2 → ℤ) → (Fin 2 → ℝ)) ∧
      IsStronglyMinimalCGF (affineLattice b) π₁ ∧
      IsCutGeneratingFunction (affineLattice b) π₂ ∧
      ¬ IsStronglyMinimalCGF (affineLattice b) π₂ := by
  obtain ⟨hb, hsm, _⟩ := fin2_neg_half_witness
  refine ⟨![-1 / 2, 0], fun r ↦ gomoryTent (r 0), fun _ ↦ 2, hb, hsm,
    hsm.1.mono fun r ↦ (gomoryTent_le_one (r 0)).trans (by norm_num), fun hsm₂ ↦ ?_⟩
  have h0 := map_zero_of_isStronglyMinimalCGF_affineLattice hsm₂; norm_num at h0

/-- `[Nontrivial]` separation witness for `IsExtremeContinuousCGF` on $\mathrm{Fin}\, 2 \to
\mathbb{R}$. -/
theorem exists_isExtremeContinuousCGF_and_not_fin2 :
    ∃ (b : Fin 2 → ℝ) (π₁ π₂ : (Fin 2 → ℝ) → ℝ),
      b ∉ Set.range (intCastVec : (Fin 2 → ℤ) → (Fin 2 → ℝ)) ∧
      IsExtremeContinuousCGF (affineLattice b) π₁ ∧
      Continuous π₂ ∧
      IsCutGeneratingFunction (affineLattice b) π₂ ∧
      ¬ IsExtremeContinuousCGF (affineLattice b) π₂ := by
  obtain ⟨hb, hsm, hext⟩ := fin2_neg_half_witness
  refine ⟨![-1 / 2, 0], fun r ↦ gomoryTent (r 0), fun _ ↦ 2, hb, hext, continuous_const,
    hsm.1.mono fun r ↦ (gomoryTent_le_one (r 0)).trans (by norm_num), fun h2ext ↦ ?_⟩
  have h13 := congrFun (h2ext.2.2 (fun _ ↦ 1) (fun _ ↦ 3) continuous_const continuous_const
    (hsm.1.mono fun r ↦ gomoryTent_le_one (r 0))
    (hsm.1.mono fun r ↦ (gomoryTent_le_one (r 0)).trans (by norm_num))
    fun _ ↦ by norm_num) 0
  norm_num at h13

end GomoryTent

end PaperLib.Optimization.CutGenerating
