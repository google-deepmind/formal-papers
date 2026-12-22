module

public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Radon

/-!
# Vapnik–Chervonenkis Dimension of Euclidean Halfspaces and Affine Function Classes

Extended-integer Vapnik–Chervonenkis dimension `ProbabilityTheory.vcDim` on general set families,
exact VC dimensions `d + 1` for open and closed affine halfspaces and `d` for open linear
halfspaces on `EuclideanSpace ℝ (Fin d)`, dyadic threshold classifier reduction to Pollard
pseudo-shattering, exact pseudo-dimension `d + 1` for affine linear functions on
`EuclideanSpace ℝ (Fin d)`, and concrete `ℝ²` separation witnesses.

## Main declarations

- `ProbabilityTheory.vcDim`, `ProbabilityTheory.vcDim_def`,
  `ProbabilityTheory.le_vcDim_of_shattersSet`, `ProbabilityTheory.vcDim_le_iff_hasVCDimLe`,
  `ProbabilityTheory.vcDim_eq_top_iff`, `ProbabilityTheory.vcDim_mono`,
  `ProbabilityTheory.vcDim_empty`, `ProbabilityTheory.vcDim_singleton`,
  `ProbabilityTheory.vcDim_closedLeftHalfRays`, `ProbabilityTheory.vcDim_univ_int`,
  `ProbabilityTheory.pseudoDim_eq_vcDim_subgraphClass`: extended-integer VC dimension, basic
  evaluations, and subgraph-class bridge to `ProbabilityTheory.pseudoDim`.
- `ProbabilityTheory.openAffineHalfspace`, `ProbabilityTheory.closedAffineHalfspace`,
  `ProbabilityTheory.openAffineHalfspaces`, `ProbabilityTheory.closedAffineHalfspaces`,
  `ProbabilityTheory.openLinearHalfspace`, `ProbabilityTheory.openLinearHalfspaces`:
  affine and homogeneous halfspaces on `EuclideanSpace ℝ (Fin d)` together with convexity of both
  halfspaces and their complements.
- `ProbabilityTheory.not_shattersSet_of_convex_compl`,
  `ProbabilityTheory.hasVCDimLe_of_convex_compl`,
  `ProbabilityTheory.not_shattersSet_openAffineHalfspaces_of_card_eq`,
  `ProbabilityTheory.not_shattersSet_closedAffineHalfspaces_of_card_eq`,
  `ProbabilityTheory.hasVCDimLe_openAffineHalfspaces`,
  `ProbabilityTheory.hasVCDimLe_closedAffineHalfspaces`,
  `ProbabilityTheory.hasVCDimLe_openLinearHalfspaces`: Radon partition upper bounds for convex
  halfspace families and linear-dependence upper bound for homogeneous halfspaces.
- `ProbabilityTheory.affineSimplexVertices`, `ProbabilityTheory.affineSimplexFinset`,
  `ProbabilityTheory.shattersSet_openAffineHalfspaces_affineSimplex`,
  `ProbabilityTheory.shattersSet_closedAffineHalfspaces_affineSimplex`,
  `ProbabilityTheory.vcDim_openAffineHalfspaces`,
  `ProbabilityTheory.vcDim_closedAffineHalfspaces`,
  `ProbabilityTheory.vcDim_openAffineHalfspaces_two`,
  `ProbabilityTheory.vcDim_openLinearHalfspaces`: simplex shattering lower bounds, exact VC
  dimensions `d + 1` and `d`, and Sauer–Shelah growth corollaries.
- `ProbabilityTheory.dyadicThreshold`, `ProbabilityTheory.dyadicThresholdSet`,
  `ProbabilityTheory.dyadicThreshold_shatters_iff_pseudoShatters`,
  `ProbabilityTheory.dyadicThreshold_shatters_iff_shattersSet_subgraphClass`,
  `ProbabilityTheory.affineLinearRealClass`,
  `ProbabilityTheory.hasPseudoDimLe_affineLinearRealClass`,
  `ProbabilityTheory.pseudoShatters_affineLinearRealClass`,
  `ProbabilityTheory.pseudoDim_affineLinearRealClass`: dyadic threshold classifiers and exact
  pseudo-dimension `d + 1` of affine linear functions via Radon partitioning.
- `ProbabilityTheory.shattersSet_openAffineHalfspaces_two_triangle`,
  `ProbabilityTheory.shattersSet_closedAffineHalfspaces_two_triangle`,
  `ProbabilityTheory.not_shattersSet_openAffineHalfspaces_two_four`,
  `ProbabilityTheory.not_shattersSet_closedAffineHalfspaces_two_four`,
  `ProbabilityTheory.exists_nontrivial_halfspace_vcDim_separation`: concrete 2D triangle
  shattering, 4-point Radon non-shattering, and separation between linear and affine halfspaces.

## References

* Subhrajit Sinha, Umesh Vaidya, Enoch Yeung, *On Few Shot Learning of Dynamical Systems: A
  Koopman Operator Theoretic Approach*, arXiv:2103.04221 (2021) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Module Real Set
open scoped BigOperators InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Extended-Integer Vapnik–Chervonenkis Dimension -/

section VCDim
variable {α : Type*}

/-- Extended-integer Vapnik–Chervonenkis dimension $\mathrm{VCdim}(\mathcal{C}) \in
\mathbb{N}_\infty$ of a set family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$, defined as the
supremum of cardinalities of finite subsets shattered by $\mathcal{C}$. -/
def vcDim (𝒞 : Set (Set α)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) ''
    { m : ℕ | ∃ S : Finset α, S.card = m ∧ ShattersSet 𝒞 (S : Set α) })

/-- Definitional expansion of `vcDim`. -/
lemma vcDim_def (𝒞 : Set (Set α)) :
    vcDim 𝒞 = sSup ((Nat.cast : ℕ → ℕ∞) ''
      { m : ℕ | ∃ S : Finset α, S.card = m ∧ ShattersSet 𝒞 (S : Set α) }) := by
  rfl

/-- Any finite subset $S$ shattered by $\mathcal{C}$ witnesses
$|S| \le \mathrm{VCdim}(\mathcal{C})$. -/
theorem le_vcDim_of_shattersSet {𝒞 : Set (Set α)} {S : Finset α}
    (h : ShattersSet 𝒞 (S : Set α)) : (S.card : ℕ∞) ≤ vcDim 𝒞 :=
  le_sSup ⟨S.card, ⟨S, rfl, h⟩, rfl⟩

/-- Exact equivalence between `vcDim 𝒞 ≤ d` and `HasVCDimLe 𝒞 d`. -/
theorem vcDim_le_iff_hasVCDimLe {𝒞 : Set (Set α)} {d : ℕ} :
    vcDim 𝒞 ≤ (d : ℕ∞) ↔ HasVCDimLe 𝒞 d := by
  refine ⟨fun hle ↦ hasVCDimLe_iff.mpr fun S hcard hshat ↦ ?_,
    fun hvc ↦ sSup_le ?_⟩
  · have hsucc : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) :=
      hcard ▸ (le_vcDim_of_shattersSet hshat).trans hle
    exact Nat.not_succ_le_self d (Nat.cast_le.mp hsucc)
  · rintro _ ⟨m, ⟨S, rfl, hshat⟩, rfl⟩
    by_contra! hgt
    exact hasVCDimLe_iff_forall_card_gt.mp hvc S (Nat.cast_lt.mp hgt) hshat

/-- Infinite VC dimension characterization: `vcDim 𝒞 = ⊤` iff `HasVCDimLe 𝒞 d` fails for every
$d \in \mathbb{N}$. -/
theorem vcDim_eq_top_iff {𝒞 : Set (Set α)} :
    vcDim 𝒞 = ⊤ ↔ ∀ d : ℕ, ¬ HasVCDimLe 𝒞 d := by
  refine ⟨fun htop d hvc ↦ ?_, fun hnot ↦ ?_⟩
  · have hle : (⊤ : ℕ∞) ≤ (d : ℕ∞) := htop ▸ vcDim_le_iff_hasVCDimLe.mpr hvc
    exact (ENat.natCast_lt_top d).not_ge hle
  · by_contra hne
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
    exact hnot d (vcDim_le_iff_hasVCDimLe.mp hd.symm.le)

/-- Monotonicity of `vcDim` under inclusion $\mathcal{C} \subseteq \mathcal{D}$. -/
theorem vcDim_mono {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) : vcDim 𝒞 ≤ vcDim 𝒟 :=
  sSup_le_sSup fun _ ⟨m, ⟨S, hcard, hshat⟩, hEq⟩ ↦ ⟨m, ⟨S, hcard, hshat.mono_left hsub⟩, hEq⟩

/-- The empty set family has VC dimension $0$. -/
@[simp, grind =] theorem vcDim_empty : vcDim (∅ : Set (Set α)) = 0 :=
  le_antisymm (vcDim_le_iff_hasVCDimLe.mpr (hasVCDimLe_empty 0)) bot_le

/-- Every singleton set family $\{C\}$ has VC dimension $0$. -/
@[simp, grind =] theorem vcDim_singleton (C : Set α) : vcDim ({C} : Set (Set α)) = 0 :=
  le_antisymm (vcDim_le_iff_hasVCDimLe.mpr (hasVCDimLe_singleton C 0)) bot_le

/-- Exact VC dimension of closed left half-rays on $\mathbb{R}$:
$\mathrm{VCdim}(\{(-\infty, t] : t \in \mathbb{R}\}) = 1$. -/
@[simp] theorem vcDim_closedLeftHalfRays : vcDim closedLeftHalfRays = 1 := by
  refine le_antisymm (vcDim_le_iff_hasVCDimLe.mpr hasVCDimLe_closedLeftHalfRays_one) ?_
  have hshat : ShattersSet closedLeftHalfRays (({(0 : ℝ)} : Finset ℝ) : Set ℝ) := by
    simpa using shattersSet_closedLeftHalfRays_singleton 0
  simpa using le_vcDim_of_shattersSet hshat

/-- The full powerset $\mathcal{P}(\mathbb{Z})$ has infinite VC dimension ($\top$). -/
@[simp] theorem vcDim_univ_int : vcDim (Set.univ : Set (Set ℤ)) = ⊤ :=
  vcDim_eq_top_iff.mpr not_hasVCDimLe_univ_int

/-- Pseudo-dimension of $\mathcal{F}$ equals the VC dimension of its strict subgraph class
`subgraphClass ℱ`. -/
theorem pseudoDim_eq_vcDim_subgraphClass (ℱ : Set (α → ℝ)) :
    pseudoDim ℱ = vcDim (subgraphClass ℱ) := by
  have hiff : ∀ d : ℕ, pseudoDim ℱ ≤ (d : ℕ∞) ↔ vcDim (subgraphClass ℱ) ≤ (d : ℕ∞) := fun d ↦ by
    rw [pseudoDim_le_iff_hasPseudoDimLe, hasPseudoDimLe_def, ← vcDim_le_iff_hasVCDimLe]
  rcases eq_or_ne (pseudoDim ℱ) ⊤ with htop | hne
  · refine htop.trans (Eq.symm ?_)
    by_contra hne2
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne2
    have hle := (hiff d).mpr hd.symm.le
    rw [htop] at hle
    exact (ENat.natCast_lt_top d).not_ge hle
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hne2 : vcDim (subgraphClass ℱ) ≠ ⊤ := fun htop ↦ by
      have hle := (hiff m).mp hm.symm.le
      rw [htop] at hle
      exact (ENat.natCast_lt_top m).not_ge hle
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne2
    have hmn : m ≤ n := Nat.cast_le.mp (hm ▸ (hiff n).mpr hn.symm.le)
    have hnm : n ≤ m := Nat.cast_le.mp (hn ▸ (hiff m).mp hm.symm.le)
    rw [← hm, ← hn, le_antisymm hmn hnm]
end VCDim

/-! ### 2. Affine and Linear Halfspaces on `EuclideanSpace ℝ (Fin d)` -/

section HalfspaceDefs

/-- Open affine halfspace $\{x \in \mathbb{R}^d : \langle w, x \rangle + b > 0\}$. -/
def openAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | 0 < ⟪w, x⟫_ℝ + b }

/-- Definitional expansion of `openAffineHalfspace`. -/
lemma openAffineHalfspace_def (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    openAffineHalfspace d w b = { x | 0 < ⟪w, x⟫_ℝ + b } := by
  rfl

/-- Membership characterization for `openAffineHalfspace`. -/
@[simp, grind =] theorem mem_openAffineHalfspace_iff {d : ℕ} {w x : EuclideanSpace ℝ (Fin d)}
    {b : ℝ} : x ∈ openAffineHalfspace d w b ↔ 0 < ⟪w, x⟫_ℝ + b :=
  Iff.rfl

private lemma isLinearMap_inner_right {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫_ℝ) where
  map_add := inner_add_right w
  map_smul _ _ := real_inner_smul_right _ _ _

/-- Every open affine halfspace is topologically open. -/
theorem isOpen_openAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsOpen (openAffineHalfspace d w b) :=
  isOpen_lt continuous_const (((innerSL ℝ w).continuous).add continuous_const)

/-- Every open affine halfspace is Borel measurable. -/
theorem measurableSet_openAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    MeasurableSet (openAffineHalfspace d w b) :=
  (isOpen_openAffineHalfspace d w b).measurableSet

/-- Every open affine halfspace is convex over $\mathbb{R}$. -/
theorem convex_openAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Convex ℝ (openAffineHalfspace d w b) := by
  have heq : openAffineHalfspace d w b = { x : EuclideanSpace ℝ (Fin d) | -b < ⟪w, x⟫_ℝ } := by
    ext x
    simp only [mem_openAffineHalfspace_iff, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact convex_halfSpace_gt (isLinearMap_inner_right w) (-b)

/-- The complement of every open affine halfspace is convex over $\mathbb{R}$. -/
theorem convex_openAffineHalfspace_compl (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Convex ℝ (openAffineHalfspace d w b)ᶜ := by
  have heq : (openAffineHalfspace d w b)ᶜ = { x : EuclideanSpace ℝ (Fin d) | ⟪w, x⟫_ℝ ≤ -b } := by
    ext x; simp only [mem_compl_iff, mem_openAffineHalfspace_iff, not_lt, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact convex_halfSpace_le (isLinearMap_inner_right w) (-b)

/-- Closed affine halfspace $\{x \in \mathbb{R}^d : \langle w, x \rangle + b \ge 0\}$. -/
def closedAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | 0 ≤ ⟪w, x⟫_ℝ + b }

/-- Definitional expansion of `closedAffineHalfspace`. -/
lemma closedAffineHalfspace_def (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    closedAffineHalfspace d w b = { x | 0 ≤ ⟪w, x⟫_ℝ + b } := by
  rfl

/-- Membership characterization for `closedAffineHalfspace`. -/
@[simp, grind =] theorem mem_closedAffineHalfspace_iff {d : ℕ} {w x : EuclideanSpace ℝ (Fin d)}
    {b : ℝ} : x ∈ closedAffineHalfspace d w b ↔ 0 ≤ ⟪w, x⟫_ℝ + b :=
  Iff.rfl

/-- Every closed affine halfspace is topologically closed. -/
theorem isClosed_closedAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsClosed (closedAffineHalfspace d w b) :=
  isClosed_le continuous_const (((innerSL ℝ w).continuous).add continuous_const)

/-- Every closed affine halfspace is Borel measurable. -/
theorem measurableSet_closedAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    MeasurableSet (closedAffineHalfspace d w b) :=
  (isClosed_closedAffineHalfspace d w b).measurableSet

/-- Every closed affine halfspace is convex over $\mathbb{R}$. -/
theorem convex_closedAffineHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Convex ℝ (closedAffineHalfspace d w b) := by
  have heq : closedAffineHalfspace d w b = { x : EuclideanSpace ℝ (Fin d) | -b ≤ ⟪w, x⟫_ℝ } := by
    ext x
    simp only [mem_closedAffineHalfspace_iff, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact convex_halfSpace_ge (isLinearMap_inner_right w) (-b)

/-- The complement of every closed affine halfspace is convex over $\mathbb{R}$. -/
theorem convex_closedAffineHalfspace_compl (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Convex ℝ (closedAffineHalfspace d w b)ᶜ := by
  have heq : (closedAffineHalfspace d w b)ᶜ = { x : EuclideanSpace ℝ (Fin d) | ⟪w, x⟫_ℝ < -b } := by
    ext x; simp only [mem_compl_iff, mem_closedAffineHalfspace_iff, not_le, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact convex_halfSpace_lt (isLinearMap_inner_right w) (-b)

/-- Family of all open affine halfspaces in `EuclideanSpace ℝ (Fin d)`. -/
def openAffineHalfspaces (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  { H | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), openAffineHalfspace d w b = H }

/-- Definitional expansion of `openAffineHalfspaces`. -/
lemma openAffineHalfspaces_def (d : ℕ) :
    openAffineHalfspaces d =
      { H | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), openAffineHalfspace d w b = H } := by
  rfl

/-- Membership characterization for `openAffineHalfspaces`. -/
@[simp, grind =] theorem mem_openAffineHalfspaces_iff {d : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin d))} :
    H ∈ openAffineHalfspaces d ↔ ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      openAffineHalfspace d w b = H :=
  Iff.rfl

/-- `openAffineHalfspaces d` is nonempty for every $d \in \mathbb{N}$. -/
theorem openAffineHalfspaces_nonempty (d : ℕ) : (openAffineHalfspaces d).Nonempty :=
  ⟨openAffineHalfspace d 0 0, 0, 0, rfl⟩

/-- Family of all closed affine halfspaces in `EuclideanSpace ℝ (Fin d)`. -/
def closedAffineHalfspaces (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  { H | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), closedAffineHalfspace d w b = H }

/-- Definitional expansion of `closedAffineHalfspaces`. -/
lemma closedAffineHalfspaces_def (d : ℕ) :
    closedAffineHalfspaces d =
      { H | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), closedAffineHalfspace d w b = H } := by
  rfl

/-- Membership characterization for `closedAffineHalfspaces`. -/
@[simp, grind =] theorem mem_closedAffineHalfspaces_iff {d : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin d))} :
    H ∈ closedAffineHalfspaces d ↔ ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      closedAffineHalfspace d w b = H :=
  Iff.rfl

/-- `closedAffineHalfspaces d` is nonempty for every $d \in \mathbb{N}$. -/
theorem closedAffineHalfspaces_nonempty (d : ℕ) : (closedAffineHalfspaces d).Nonempty :=
  ⟨closedAffineHalfspace d 0 0, 0, 0, rfl⟩

/-- Homogeneous open linear halfspace $\{x \in \mathbb{R}^d : \langle w, x \rangle > 0\}$. -/
def openLinearHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  openAffineHalfspace d w 0

/-- Definitional expansion of `openLinearHalfspace`. -/
lemma openLinearHalfspace_def (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    openLinearHalfspace d w = openAffineHalfspace d w 0 := by
  rfl

/-- Membership characterization for `openLinearHalfspace`. -/
@[simp, grind =] theorem mem_openLinearHalfspace_iff {d : ℕ} {w x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openLinearHalfspace d w ↔ 0 < ⟪w, x⟫_ℝ := by
  rw [openLinearHalfspace_def, mem_openAffineHalfspace_iff, add_zero]

/-- Every homogeneous open linear halfspace is convex over $\mathbb{R}$. -/
theorem convex_openLinearHalfspace (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (openLinearHalfspace d w) :=
  convex_openAffineHalfspace d w 0

/-- The complement of every homogeneous open linear halfspace is convex over $\mathbb{R}$. -/
theorem convex_openLinearHalfspace_compl (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (openLinearHalfspace d w)ᶜ :=
  convex_openAffineHalfspace_compl d w 0

/-- Family of all homogeneous open linear halfspaces in `EuclideanSpace ℝ (Fin d)`. -/
def openLinearHalfspaces (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  Set.range (openLinearHalfspace d)

/-- Definitional expansion of `openLinearHalfspaces`. -/
lemma openLinearHalfspaces_def (d : ℕ) :
    openLinearHalfspaces d = Set.range (openLinearHalfspace d) := by
  rfl

/-- Membership characterization for `openLinearHalfspaces`. -/
@[simp, grind =] theorem mem_openLinearHalfspaces_iff {d : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin d))} :
    H ∈ openLinearHalfspaces d ↔ ∃ w : EuclideanSpace ℝ (Fin d), openLinearHalfspace d w = H :=
  Iff.rfl

/-- Every homogeneous open linear halfspace is an open affine halfspace. -/
theorem openLinearHalfspaces_subset_openAffineHalfspaces (d : ℕ) :
    openLinearHalfspaces d ⊆ openAffineHalfspaces d := by
  rintro H ⟨w, rfl⟩
  exact ⟨w, 0, rfl⟩

end HalfspaceDefs

/-! ### 3. Radon Partition Upper Bounds and Simplex Lower Bounds -/

section RadonAndSimplex

/-- **Radon non-shattering theorem**: in a finite-dimensional real vector space $E$ of dimension
$d$, no family $\mathcal{C}$ of convex sets with convex complements can shatter a subset $S$ of
cardinality $d + 2$. -/
theorem not_shattersSet_of_convex_compl {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {𝒞 : Set (Set E)} (hconv : ∀ H ∈ 𝒞, Convex ℝ H ∧ Convex ℝ Hᶜ)
    {S : Finset E} (hcard : S.card = Module.finrank ℝ E + 2) :
    ¬ ShattersSet 𝒞 (S : Set E) := by
  intro hshat
  let e : Fin (Module.finrank ℝ E + 2) ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let f : Fin (Module.finrank ℝ E + 2) → E := fun i ↦ (e i).val
  have hinj : Function.Injective f := fun _ _ hij ↦ e.injective (Subtype.ext hij)
  have hfin_le : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  have hdep : ¬ AffineIndependent ℝ f :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ f (Fintype.card_fin _)).mp hfin_le
  obtain ⟨I, p, hpI, hpIc⟩ := Convex.radon_partition hdep
  have hfI_sub : f '' I ⊆ (S : Set E) := by
    rintro _ ⟨i, _, rfl⟩
    exact (e i).property
  obtain ⟨H, hH_mem, hSH⟩ := (shattersSet_iff.mp hshat) hfI_sub
  obtain ⟨hH, hHc⟩ := hconv H hH_mem
  have hp_in_H : p ∈ H :=
    (convexHull_min (hSH ▸ inter_subset_right) hH) hpI
  have hfIc_sub_Hc : f '' Iᶜ ⊆ Hᶜ := by
    rintro _ ⟨j, hj, rfl⟩ hjH
    have hj_in_S : f j ∈ (S : Set E) := (e j).property
    have hj_in_fI : f j ∈ f '' I := hSH ▸ ⟨hj_in_S, hjH⟩
    obtain ⟨i, hi, heq⟩ := hj_in_fI
    exact hj (hinj heq ▸ hi)
  have hp_not_H : p ∈ Hᶜ :=
    (convexHull_min hfIc_sub_Hc hHc) hpIc
  exact hp_not_H hp_in_H

/-- Any family of convex sets with convex complements in a finite-dimensional real vector space $E$
has VC dimension at most $\dim_{\mathbb{R}}(E) + 1$. -/
theorem hasVCDimLe_of_convex_compl {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {𝒞 : Set (Set E)} (hconv : ∀ H ∈ 𝒞, Convex ℝ H ∧ Convex ℝ Hᶜ) :
    HasVCDimLe 𝒞 (Module.finrank ℝ E + 1) :=
  hasVCDimLe_iff.mpr fun _ hcard ↦ not_shattersSet_of_convex_compl hconv hcard

/-- Radon non-shattering for open affine halfspaces: no $(d + 2)$-point subset of
`EuclideanSpace ℝ (Fin d)` is shattered by `openAffineHalfspaces d`. -/
theorem not_shattersSet_openAffineHalfspaces_of_card_eq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hcard : S.card = d + 2) :
    ¬ ShattersSet (openAffineHalfspaces d) (S : Set (EuclideanSpace ℝ (Fin d))) := by
  refine not_shattersSet_of_convex_compl ?_ (by simpa [finrank_euclideanSpace_fin] using hcard)
  rintro _ ⟨w, b, rfl⟩
  exact ⟨convex_openAffineHalfspace d w b, convex_openAffineHalfspace_compl d w b⟩

/-- Radon non-shattering for closed affine halfspaces: no $(d + 2)$-point subset of
`EuclideanSpace ℝ (Fin d)` is shattered by `closedAffineHalfspaces d`. -/
theorem not_shattersSet_closedAffineHalfspaces_of_card_eq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hcard : S.card = d + 2) :
    ¬ ShattersSet (closedAffineHalfspaces d) (S : Set (EuclideanSpace ℝ (Fin d))) := by
  refine not_shattersSet_of_convex_compl ?_ (by simpa [finrank_euclideanSpace_fin] using hcard)
  rintro _ ⟨w, b, rfl⟩
  exact ⟨convex_closedAffineHalfspace d w b, convex_closedAffineHalfspace_compl d w b⟩

/-- `openAffineHalfspaces d` has VC dimension at most $d + 1$. -/
theorem hasVCDimLe_openAffineHalfspaces (d : ℕ) :
    HasVCDimLe (openAffineHalfspaces d) (d + 1) :=
  hasVCDimLe_iff.mpr fun _ hcard ↦ not_shattersSet_openAffineHalfspaces_of_card_eq hcard

/-- `closedAffineHalfspaces d` has VC dimension at most $d + 1$. -/
theorem hasVCDimLe_closedAffineHalfspaces (d : ℕ) :
    HasVCDimLe (closedAffineHalfspaces d) (d + 1) :=
  hasVCDimLe_iff.mpr fun _ hcard ↦ not_shattersSet_closedAffineHalfspaces_of_card_eq hcard

/-- No $(d + 1)$-point subset of `EuclideanSpace ℝ (Fin d)` is shattered by homogeneous open
linear halfspaces `openLinearHalfspaces d`. -/
theorem not_shattersSet_openLinearHalfspaces_of_card_eq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hcard : S.card = d + 1) :
    ¬ ShattersSet (openLinearHalfspaces d) (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  intro hshat
  let e : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).val
  have hinj : Function.Injective x := fun _ _ hij ↦ e.injective (Subtype.ext hij)
  have hnot_indep : ¬ LinearIndependent ℝ x := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    omega
  obtain ⟨c₀, hc₀_sum, i₀, hc₀_ne⟩ := Fintype.not_linearIndependent_iff.mp hnot_indep
  let c : Fin (d + 1) → ℝ := if 0 < c₀ i₀ then c₀ else -c₀
  have hc_sum : ∑ i : Fin (d + 1), c i • x i = 0 := by
    dsimp [c]
    split_ifs
    · exact hc₀_sum
    · simp [hc₀_sum]
  have hc_pos : 0 < c i₀ := by
    dsimp [c]
    split_ifs with h
    · exact h
    · rcases lt_or_gt_of_ne hc₀_ne with hlt | hgt
      · simpa using neg_pos.mpr hlt
      · exact (h hgt).elim
  let I : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ 0 < c i
  have hi₀_I : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hc_pos⟩
  let T : Set (EuclideanSpace ℝ (Fin d)) := x '' (I : Set (Fin (d + 1)))
  have hT_sub : T ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨i, _, rfl⟩
    exact (e i).property
  obtain ⟨H, hH_mem, hSH⟩ := (shattersSet_iff.mp hshat) hT_sub
  obtain ⟨w, rfl⟩ := mem_openLinearHalfspaces_iff.mp hH_mem
  have hterm_pos : 0 < c i₀ * ⟪w, x i₀⟫_ℝ := by
    have hi₀_T : x i₀ ∈ T := ⟨i₀, hi₀_I, rfl⟩
    have hi₀_H : x i₀ ∈ openLinearHalfspace d w := (hSH ▸ hi₀_T).2
    exact mul_pos hc_pos (mem_openLinearHalfspace_iff.mp hi₀_H)
  have hterm_nonneg : ∀ i : Fin (d + 1), 0 ≤ c i * ⟪w, x i⟫_ℝ := fun i ↦ by
    by_cases hi : i ∈ I
    · have hc_i : 0 < c i := (Finset.mem_filter.mp hi).2
      have hi_T : x i ∈ T := ⟨i, hi, rfl⟩
      have hi_H : x i ∈ openLinearHalfspace d w := (hSH ▸ hi_T).2
      exact (mul_pos hc_i (mem_openLinearHalfspace_iff.mp hi_H)).le
    · have hc_i : c i ≤ 0 :=
        not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      have hi_not_T : x i ∉ T := by
        rintro ⟨j, hj, heq⟩
        exact hi (hinj heq ▸ hj)
      have hi_not_H : x i ∉ openLinearHalfspace d w := fun hmem ↦
        hi_not_T (hSH ▸ ⟨(e i).property, hmem⟩)
      have hinner_le : ⟪w, x i⟫_ℝ ≤ 0 := not_lt.mp (mem_openLinearHalfspace_iff.not.mp hi_not_H)
      exact mul_nonneg_of_nonpos_of_nonpos hc_i hinner_le
  have hsum_pos : 0 < ∑ i : Fin (d + 1), c i * ⟪w, x i⟫_ℝ :=
    Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  have hsum_zero : ∑ i : Fin (d + 1), c i * ⟪w, x i⟫_ℝ = 0 := by
    calc
      ∑ i : Fin (d + 1), c i * ⟪w, x i⟫_ℝ
          = ∑ i : Fin (d + 1), ⟪w, c i • x i⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_right]
      _ = ⟪w, ∑ i : Fin (d + 1), c i • x i⟫_ℝ := (inner_sum _ _ _).symm
      _ = ⟪w, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by rw [hc_sum]
      _ = 0 := inner_zero_right w
  linarith

/-- Homogeneous open linear halfspaces `openLinearHalfspaces d` have VC dimension at most $d$. -/
theorem hasVCDimLe_openLinearHalfspaces (d : ℕ) :
    HasVCDimLe (openLinearHalfspaces d) d :=
  hasVCDimLe_iff.mpr fun _ hcard ↦ not_shattersSet_openLinearHalfspaces_of_card_eq hcard

/-- Standard $(d + 1)$-vertex affine simplex in `EuclideanSpace ℝ (Fin d)`, mapping
`Fin.castSucc i` to the $i$-th standard unit basis vector $e_i$ and `Fin.last d` to $0$. -/
def affineSimplexVertices (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.lastCases 0 fun i ↦ EuclideanSpace.single i (1 : ℝ)

/-- Definitional expansion of `affineSimplexVertices`. -/
lemma affineSimplexVertices_def (d : ℕ) :
    affineSimplexVertices d = Fin.lastCases 0 (fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- On embedded indices `Fin.castSucc i`, `affineSimplexVertices d` evaluates to
`EuclideanSpace.single i 1`. -/
@[simp, grind =] theorem affineSimplexVertices_castSucc (d : ℕ) (i : Fin d) :
    affineSimplexVertices d (Fin.castSucc i) = EuclideanSpace.single i (1 : ℝ) := by
  simp [affineSimplexVertices_def]

/-- At `Fin.last d`, `affineSimplexVertices d` evaluates to `0`. -/
@[simp, grind =] theorem affineSimplexVertices_last (d : ℕ) :
    affineSimplexVertices d (Fin.last d) = 0 := by
  simp [affineSimplexVertices_def]

private lemma single_one_ne_zero {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
  intro heq
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) heq
  simp at h

private lemma single_one_injective (d : ℕ) :
    Function.Injective (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  intro i j heq
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) heq
  by_cases hij : i = j
  · exact hij
  · simp [hij] at h

/-- The $(d + 1)$ vertices of `affineSimplexVertices d` are pairwise distinct. -/
theorem affineSimplexVertices_injective (d : ℕ) :
    Function.Injective (affineSimplexVertices d) := by
  intro j₁ j₂ heq
  induction j₁ using Fin.lastCases with
  | last =>
    induction j₂ using Fin.lastCases with
    | last => rfl
    | cast i₂ =>
      simp only [affineSimplexVertices_last, affineSimplexVertices_castSucc] at heq
      exact (single_one_ne_zero i₂ heq.symm).elim
  | cast i₁ =>
    induction j₂ using Fin.lastCases with
    | last =>
      simp only [affineSimplexVertices_castSucc, affineSimplexVertices_last] at heq
      exact (single_one_ne_zero i₁ heq).elim
    | cast i₂ =>
      simp only [affineSimplexVertices_castSucc] at heq
      rw [single_one_injective d heq]

/-- Finite vertex set of the standard $(d + 1)$-point affine simplex in
`EuclideanSpace ℝ (Fin d)`. -/
def affineSimplexFinset (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.map ⟨affineSimplexVertices d, affineSimplexVertices_injective d⟩

/-- Definitional expansion of `affineSimplexFinset`. -/
lemma affineSimplexFinset_def (d : ℕ) :
    affineSimplexFinset d =
      Finset.univ.map ⟨affineSimplexVertices d, affineSimplexVertices_injective d⟩ := by
  rfl

/-- Membership characterization for `affineSimplexFinset`. -/
@[simp, grind =] theorem mem_affineSimplexFinset_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ affineSimplexFinset d ↔ ∃ j : Fin (d + 1), affineSimplexVertices d j = x := by
  simp [affineSimplexFinset_def]

/-- Coercion of `affineSimplexFinset d` to `Set` equals `Set.range (affineSimplexVertices d)`. -/
@[simp] theorem coe_affineSimplexFinset (d : ℕ) :
    (affineSimplexFinset d : Set (EuclideanSpace ℝ (Fin d))) =
      Set.range (affineSimplexVertices d) := by
  ext x; simp

/-- `affineSimplexFinset d` has exact cardinality $d + 1$. -/
@[simp, grind =] theorem card_affineSimplexFinset (d : ℕ) :
    (affineSimplexFinset d).card = d + 1 := by
  simp [affineSimplexFinset_def]

/-- Every Boolean labeling `γ : Fin (d + 1) → Bool` of the standard $(d + 1)$-simplex vertices
is separated with strict margin $1 / 2$ by an explicit affine functional $x \mapsto \langle w, x
\rangle + b$. -/
theorem exists_inner_add_margin_affineSimplexVertices (d : ℕ) (γ : Fin (d + 1) → Bool) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ∀ j : Fin (d + 1),
      (γ j = true → (1 / 2 : ℝ) ≤ ⟪w, affineSimplexVertices d j⟫_ℝ + b) ∧
        (γ j = false → ⟪w, affineSimplexVertices d j⟫_ℝ + b ≤ -(1 / 2 : ℝ)) := by
  let c : Fin d → ℝ := fun i ↦ if γ (Fin.castSucc i) then 1 else -1
  let w : EuclideanSpace ℝ (Fin d) := ∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ)
  let b : ℝ := if γ (Fin.last d) then 1 / 2 else -(1 / 2)
  refine ⟨w, b, fun j ↦ ?_⟩
  have hdot : ∀ k : Fin d, ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = c k := fun k ↦ by
    dsimp [w]
    rw [sum_inner]
    simp_rw [real_inner_smul_left, EuclideanSpace.inner_single_right, one_mul]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp
  induction j using Fin.lastCases with
  | last =>
    simp only [affineSimplexVertices_last, inner_zero_right, zero_add]
    cases h : γ (Fin.last d) <;> simp [b, h]
  | cast k =>
    simp only [affineSimplexVertices_castSucc, hdot k]
    cases hk : γ (Fin.castSucc k) <;> cases hl : γ (Fin.last d) <;>
      simp [c, b, hk, hl] <;> norm_num

/-- Both open and closed affine halfspaces shatter the $(d + 1)$-vertex simplex
`affineSimplexFinset d`. -/
theorem shattersSet_openAffineHalfspaces_affineSimplex (d : ℕ) :
    ShattersSet (openAffineHalfspaces d)
      (affineSimplexFinset d : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [shattersSet_iff]
  intro T hT
  let γ : Fin (d + 1) → Bool := fun j ↦ decide (affineSimplexVertices d j ∈ T)
  obtain ⟨w, b, hmargin⟩ := exists_inner_add_margin_affineSimplexVertices d γ
  refine ⟨openAffineHalfspace d w b, ⟨w, b, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxH⟩
    obtain ⟨j, rfl⟩ := (coe_affineSimplexFinset d ▸ hxS)
    by_contra hnot
    have hγ : γ j = false := decide_eq_false hnot
    have hle := (hmargin j).2 hγ
    linarith [mem_openAffineHalfspace_iff.mp hxH]
  · intro x hxT
    have hxS : x ∈ (affineSimplexFinset d : Set (EuclideanSpace ℝ (Fin d))) := hT hxT
    obtain ⟨j, rfl⟩ := (coe_affineSimplexFinset d ▸ hxS)
    have hγ : γ j = true := decide_eq_true hxT
    have hge := (hmargin j).1 hγ
    exact ⟨hxS, mem_openAffineHalfspace_iff.mpr (by linarith)⟩

/-- Closed affine halfspaces shatter the $(d + 1)$-vertex simplex `affineSimplexFinset d`. -/
theorem shattersSet_closedAffineHalfspaces_affineSimplex (d : ℕ) :
    ShattersSet (closedAffineHalfspaces d)
      (affineSimplexFinset d : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [shattersSet_iff]
  intro T hT
  let γ : Fin (d + 1) → Bool := fun j ↦ decide (affineSimplexVertices d j ∈ T)
  obtain ⟨w, b, hmargin⟩ := exists_inner_add_margin_affineSimplexVertices d γ
  refine ⟨closedAffineHalfspace d w b, ⟨w, b, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxH⟩
    obtain ⟨j, rfl⟩ := (coe_affineSimplexFinset d ▸ hxS)
    by_contra hnot
    have hγ : γ j = false := decide_eq_false hnot
    have hle := (hmargin j).2 hγ
    linarith [mem_closedAffineHalfspace_iff.mp hxH]
  · intro x hxT
    have hxS : x ∈ (affineSimplexFinset d : Set (EuclideanSpace ℝ (Fin d))) := hT hxT
    obtain ⟨j, rfl⟩ := (coe_affineSimplexFinset d ▸ hxS)
    have hγ : γ j = true := decide_eq_true hxT
    have hge := (hmargin j).1 hγ
    exact ⟨hxS, mem_closedAffineHalfspace_iff.mpr (by linarith)⟩

/-- `openAffineHalfspaces d` does not have VC dimension at most $d$. -/
theorem not_hasVCDimLe_openAffineHalfspaces (d : ℕ) :
    ¬ HasVCDimLe (openAffineHalfspaces d) d := fun h ↦
  (hasVCDimLe_iff.mp h) (affineSimplexFinset d) (card_affineSimplexFinset d)
    (shattersSet_openAffineHalfspaces_affineSimplex d)

/-- `closedAffineHalfspaces d` does not have VC dimension at most $d$. -/
theorem not_hasVCDimLe_closedAffineHalfspaces (d : ℕ) :
    ¬ HasVCDimLe (closedAffineHalfspaces d) d := fun h ↦
  (hasVCDimLe_iff.mp h) (affineSimplexFinset d) (card_affineSimplexFinset d)
    (shattersSet_closedAffineHalfspaces_affineSimplex d)

/-- Exact VC dimension of open affine halfspaces in `EuclideanSpace ℝ (Fin d)`:
$\mathrm{VCdim}(\mathrm{openAffineHalfspaces}(d)) = d + 1$. -/
@[simp] theorem vcDim_openAffineHalfspaces (d : ℕ) :
    vcDim (openAffineHalfspaces d) = d + 1 := by
  refine le_antisymm (vcDim_le_iff_hasVCDimLe.mpr (hasVCDimLe_openAffineHalfspaces d)) ?_
  have hle := le_vcDim_of_shattersSet (shattersSet_openAffineHalfspaces_affineSimplex d)
  simpa using hle

/-- Exact VC dimension of closed affine halfspaces in `EuclideanSpace ℝ (Fin d)`:
$\mathrm{VCdim}(\mathrm{closedAffineHalfspaces}(d)) = d + 1$. -/
@[simp] theorem vcDim_closedAffineHalfspaces (d : ℕ) :
    vcDim (closedAffineHalfspaces d) = d + 1 := by
  refine le_antisymm (vcDim_le_iff_hasVCDimLe.mpr (hasVCDimLe_closedAffineHalfspaces d)) ?_
  have hle := le_vcDim_of_shattersSet (shattersSet_closedAffineHalfspaces_affineSimplex d)
  simpa using hle

/-- Planar specialization: $\mathrm{VCdim}(\mathrm{openAffineHalfspaces}(2)) = 3$. -/
theorem vcDim_openAffineHalfspaces_two : vcDim (openAffineHalfspaces 2) = 3 := by
  rw [vcDim_openAffineHalfspaces]
  rfl

/-- Finite set of standard unit basis vectors $\{e_0, \dots, e_{d-1}\}$ in
`EuclideanSpace ℝ (Fin d)`. -/
def unitBasisFinset (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)

/-- Definitional expansion of `unitBasisFinset`. -/
lemma unitBasisFinset_def (d : ℕ) :
    unitBasisFinset d = Finset.univ.image (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- Membership characterization for `unitBasisFinset`. -/
@[simp, grind =] theorem mem_unitBasisFinset_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitBasisFinset d ↔ ∃ i : Fin d, EuclideanSpace.single i (1 : ℝ) = x := by
  simp [unitBasisFinset_def]

/-- Coercion of `unitBasisFinset d` to `Set` equals the range of standard unit vectors. -/
@[simp] theorem coe_unitBasisFinset (d : ℕ) :
    (unitBasisFinset d : Set (EuclideanSpace ℝ (Fin d))) =
      Set.range (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  ext x; simp

/-- `unitBasisFinset d` has cardinality $d$. -/
@[simp, grind =] theorem card_unitBasisFinset (d : ℕ) : (unitBasisFinset d).card = d := by
  rw [unitBasisFinset_def, Finset.card_image_of_injective _ (single_one_injective d),
    Finset.card_fin]

/-- Homogeneous open linear halfspaces `openLinearHalfspaces d` shatter the $d$ standard unit
basis vectors `unitBasisFinset d`. -/
theorem shattersSet_openLinearHalfspaces_unitBasis (d : ℕ) :
    ShattersSet (openLinearHalfspaces d) (unitBasisFinset d : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [shattersSet_iff]
  intro T hT
  let w : EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin d, (if EuclideanSpace.single i (1 : ℝ) ∈ T then (1 : ℝ) else -1) •
      EuclideanSpace.single i (1 : ℝ)
  have hdot : ∀ k : Fin d, ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      if EuclideanSpace.single k (1 : ℝ) ∈ T then 1 else -1 := fun k ↦ by
    dsimp [w]
    rw [sum_inner]
    simp_rw [real_inner_smul_left, EuclideanSpace.inner_single_right, one_mul]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp
  refine ⟨openLinearHalfspace d w, ⟨w, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxH⟩
    obtain ⟨k, rfl⟩ := (coe_unitBasisFinset d ▸ hxS)
    have hpos : 0 < ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := mem_openLinearHalfspace_iff.mp hxH
    rw [hdot k] at hpos
    by_contra hnot
    change EuclideanSpace.single k (1 : ℝ) ∉ T at hnot
    split_ifs at hpos
    linarith
  · intro x hxT
    have hxS : x ∈ (unitBasisFinset d : Set (EuclideanSpace ℝ (Fin d))) := hT hxT
    obtain ⟨k, rfl⟩ := (coe_unitBasisFinset d ▸ hxS)
    refine ⟨hxS, mem_openLinearHalfspace_iff.mpr ?_⟩
    rw [hdot k]
    change EuclideanSpace.single k (1 : ℝ) ∈ T at hxT
    split_ifs
    exact zero_lt_one

/-- Exact VC dimension of homogeneous open linear halfspaces in `EuclideanSpace ℝ (Fin d)`:
$\mathrm{VCdim}(\mathrm{openLinearHalfspaces}(d)) = d$. -/
@[simp] theorem vcDim_openLinearHalfspaces (d : ℕ) :
    vcDim (openLinearHalfspaces d) = d := by
  refine le_antisymm (vcDim_le_iff_hasVCDimLe.mpr (hasVCDimLe_openLinearHalfspaces d)) ?_
  have hle := le_vcDim_of_shattersSet (shattersSet_openLinearHalfspaces_unitBasis d)
  simpa using hle

/-- Sauer–Shelah polynomial growth bound for open affine halfspaces:
$\Pi_{\mathrm{openAffineHalfspaces}(d)}(n) \le (n + 1)^{d + 1}$. -/
theorem growthFunction_openAffineHalfspaces_le (d n : ℕ) :
    growthFunction (openAffineHalfspaces d) n ≤ (n + 1) ^ (d + 1) :=
  (hasVCDimLe_openAffineHalfspaces d).growthFunction_le_add_one_pow n

/-- Sauer–Shelah polynomial growth bound for closed affine halfspaces:
$\Pi_{\mathrm{closedAffineHalfspaces}(d)}(n) \le (n + 1)^{d + 1}$. -/
theorem growthFunction_closedAffineHalfspaces_le (d n : ℕ) :
    growthFunction (closedAffineHalfspaces d) n ≤ (n + 1) ^ (d + 1) :=
  (hasVCDimLe_closedAffineHalfspaces d).growthFunction_le_add_one_pow n

end RadonAndSimplex

/-! ### 4. Dyadic Threshold Classifiers and Pseudo-Dimension of Affine Linear Functions -/

section DyadicAndAffinePseudoDim

/-- Dyadic threshold classifier $\mathrm{sgn}_{>}(f(x) - y) \in \{-1, +1\}$ taking value $1$ when
$y < f(x)$ and $-1$ otherwise. -/
def dyadicThreshold {α : Type*} (f : α → ℝ) (y : ℝ) (x : α) : ℝ :=
  if y < f x then 1 else -1

/-- Definitional expansion of `dyadicThreshold`. -/
lemma dyadicThreshold_def {α : Type*} (f : α → ℝ) (y : ℝ) (x : α) :
    dyadicThreshold f y x = if y < f x then 1 else -1 := by
  rfl

/-- `dyadicThreshold f y x = 1` iff $y < f(x)$. -/
@[simp, grind =] theorem dyadicThreshold_eq_one_iff {α : Type*} {f : α → ℝ} {y : ℝ} {x : α} :
    dyadicThreshold f y x = 1 ↔ y < f x := by
  rw [dyadicThreshold_def]
  split_ifs with h
  · simp [h]
  · simp [h]; norm_num

/-- `dyadicThreshold f y x = -1` iff $f(x) \le y$. -/
@[simp, grind =] theorem dyadicThreshold_eq_neg_one_iff {α : Type*} {f : α → ℝ} {y : ℝ}
    {x : α} : dyadicThreshold f y x = -1 ↔ f x ≤ y := by
  rw [dyadicThreshold_def]
  split_ifs with h
  · exact iff_of_false (by norm_num) (not_le.mpr h)
  · exact iff_of_true rfl (not_lt.mp h)

/-- Boolean realization characterization for `dyadicThreshold`. -/
theorem dyadicThreshold_eq_ite_bool {α : Type*} {f : α → ℝ} {y : ℝ} {x : α} {b : Bool} :
    (dyadicThreshold f y x = if b then 1 else -1) ↔ (y < f x ↔ b = true) := by
  cases b <;> simp

/-- Superlevel set $\{x \in \alpha : y < f(x)\}$ cut out by the dyadic threshold classifier. -/
def dyadicThresholdSet {α : Type*} (f : α → ℝ) (y : ℝ) : Set α :=
  { x | y < f x }

/-- Definitional expansion of `dyadicThresholdSet`. -/
lemma dyadicThresholdSet_def {α : Type*} (f : α → ℝ) (y : ℝ) :
    dyadicThresholdSet f y = { x | y < f x } := by
  rfl

/-- Membership characterization for `dyadicThresholdSet`. -/
@[simp, grind =] theorem mem_dyadicThresholdSet_iff {α : Type*} {f : α → ℝ} {y : ℝ} {x : α} :
    x ∈ dyadicThresholdSet f y ↔ y < f x :=
  Iff.rfl

/-- Realizing all Boolean sign patterns via `dyadicThreshold` on $(x, y)$ is equivalent to
Pollard pseudo-shattering `PseudoShatters ℱ x y`. -/
theorem dyadicThreshold_shatters_iff_pseudoShatters {α : Type*} {m : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin m → α} {y : Fin m → ℝ} :
    (∀ γ : Fin m → Bool, ∃ f ∈ ℱ,
      (fun i ↦ dyadicThreshold f (y i) (x i)) = fun i ↦ if γ i then 1 else -1) ↔
      PseudoShatters ℱ x y := by
  rw [pseudoShatters_iff]
  refine ⟨fun h γ ↦ ?_, fun h γ ↦ ?_⟩
  · obtain ⟨f, hf, hEq⟩ := h γ
    refine ⟨f, hf, fun i ↦ ?_⟩
    exact dyadicThreshold_eq_ite_bool.mp (congrFun hEq i)
  · obtain ⟨f, hf, hiff⟩ := h γ
    refine ⟨f, hf, funext fun i ↦ ?_⟩
    exact dyadicThreshold_eq_ite_bool.mpr (hiff i)

/-- Realizing all Boolean sign patterns via `dyadicThreshold` on $(x, y)$ is equivalent to pair
injectivity together with `ShattersSet (subgraphClass ℱ) (Set.range fun i ↦ (x i, y i))`. -/
theorem dyadicThreshold_shatters_iff_shattersSet_subgraphClass {α : Type*} {m : ℕ}
    {ℱ : Set (α → ℝ)} {x : Fin m → α} {y : Fin m → ℝ} :
    (∀ γ : Fin m → Bool, ∃ f ∈ ℱ,
      (fun i ↦ dyadicThreshold f (y i) (x i)) = fun i ↦ if γ i then 1 else -1) ↔
      Function.Injective (fun i ↦ (x i, y i)) ∧
        ShattersSet (subgraphClass ℱ) (Set.range fun i ↦ (x i, y i)) :=
  dyadicThreshold_shatters_iff_pseudoShatters.trans pseudoShatters_iff_shattersSet_subgraphClass

/-- Pair-injective specialization of `dyadicThreshold_shatters_iff_shattersSet_subgraphClass`. -/
theorem dyadicThreshold_shatters_iff_shattersSet_subgraphClass_of_injective {α : Type*} {m : ℕ}
    {ℱ : Set (α → ℝ)} {x : Fin m → α} {y : Fin m → ℝ}
    (hinj : Function.Injective (fun i ↦ (x i, y i))) :
    (∀ γ : Fin m → Bool, ∃ f ∈ ℱ,
      (fun i ↦ dyadicThreshold f (y i) (x i)) = fun i ↦ if γ i then 1 else -1) ↔
      ShattersSet (subgraphClass ℱ) (Set.range fun i ↦ (x i, y i)) := by
  rw [dyadicThreshold_shatters_iff_shattersSet_subgraphClass, and_iff_right hinj]

/-- Class of affine linear real-valued functions $\{x \mapsto \langle w, x \rangle + b\}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def affineLinearRealClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = fun x ↦ ⟪w, x⟫_ℝ + b }

/-- Definitional expansion of `affineLinearRealClass`. -/
lemma affineLinearRealClass_def (d : ℕ) :
    affineLinearRealClass d =
      { f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = fun x ↦ ⟪w, x⟫_ℝ + b } := by
  rfl

/-- Membership characterization for `affineLinearRealClass`. -/
@[simp, grind =] theorem mem_affineLinearRealClass_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ affineLinearRealClass d ↔
      ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = fun x ↦ ⟪w, x⟫_ℝ + b :=
  Iff.rfl

/-- The dyadic threshold set of an affine functional $x \mapsto \langle w, x \rangle + b$ at
level $y$ is the shifted open affine halfspace `openAffineHalfspace d w (b - y)`. -/
theorem dyadicThresholdSet_affine_eq_openAffineHalfspace (d : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (b y : ℝ) :
    dyadicThresholdSet (fun x ↦ ⟪w, x⟫_ℝ + b) y = openAffineHalfspace d w (b - y) := by
  ext x
  simp only [mem_dyadicThresholdSet_iff, mem_openAffineHalfspace_iff]
  constructor <;> intro h <;> linarith

private lemma exists_weights_of_mem_convexHull_image {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {x : ι → E} {S : Set ι} {p : E}
    (hp : p ∈ convexHull ℝ (x '' S)) :
    ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, i ∉ S → α i = 0) ∧
      ∑ i : ι, α i = 1 ∧ ∑ i : ι, α i • x i = p := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hp
  obtain ⟨κ, _, w, z, hw₀, hw₁, hzS, hsum⟩ := hp
  choose g hgS hgx using fun k ↦ hzS k
  let α : ι → ℝ := fun i ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ g k = i), w k
  refine ⟨α, fun i ↦ Finset.sum_nonneg fun k _ ↦ hw₀ k, fun i hi ↦ ?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hgi : g k = i := (Finset.mem_filter.mp hk).2
    exact (hi (hgi ▸ hgS k)).elim
  · dsimp [α]
    rw [Finset.sum_fiberwise (Finset.univ : Finset κ) g w]
    exact hw₁
  · calc
      ∑ i : ι, α i • x i
          = ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ g k = i), w k • x i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [α]; rw [Finset.sum_smul]
      _ = ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ g k = i), w k • z k := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            rw [← (Finset.mem_filter.mp hk).2, hgx k]
      _ = ∑ k : κ, w k • z k := Finset.sum_fiberwise (Finset.univ : Finset κ) g (fun k ↦ w k • z k)
      _ = p := hsum

private lemma weighted_strict_lt_of_weights {ι : Type*} [Fintype ι] {α : ι → ℝ} {u v : ι → ℝ}
    (hα₀ : ∀ i, 0 ≤ α i) (hα₁ : ∑ i : ι, α i = 1) (hlt : ∀ i, α i ≠ 0 → u i < v i) :
    ∑ i : ι, α i * u i < ∑ i : ι, α i * v i := by
  have hex : ∃ i₀ : ι, 0 < α i₀ := by
    by_contra! hall
    have h0 : ∑ i : ι, α i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hα₀ i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : α i = 0
    · simp [hi]
    · exact (mul_lt_mul_of_pos_left (hlt i hi) (lt_of_le_of_ne (hα₀ i) (Ne.symm hi))).le
  · exact mul_lt_mul_of_pos_left (hlt i₀ hi₀.ne') hi₀

private lemma weighted_le_of_weights {ι : Type*} [Fintype ι] {α : ι → ℝ} {u v : ι → ℝ}
    (hα₀ : ∀ i, 0 ≤ α i) (hle : ∀ i, α i ≠ 0 → u i ≤ v i) :
    ∑ i : ι, α i * u i ≤ ∑ i : ι, α i * v i := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : α i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (hle i hi) (hα₀ i)

/-- **Radon upper bound for affine linear functions**: `affineLinearRealClass d` has
pseudo-dimension at most $d + 1$. -/
theorem hasPseudoDimLe_affineLinearRealClass (d : ℕ) :
    HasPseudoDimLe (affineLinearRealClass d) (d + 1) := by
  classical
  rw [hasPseudoDimLe_iff]
  intro x y hshat
  have hfin_le : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤ d :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hdep : ¬ AffineIndependent ℝ x :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ x (Fintype.card_fin (d + 2))).mp hfin_le
  obtain ⟨I, p, hpI, hpIc⟩ := Convex.radon_partition hdep
  obtain ⟨α, hα₀, hα_supp, hα₁, hαp⟩ := exists_weights_of_mem_convexHull_image hpI
  obtain ⟨β, hβ₀, hβ_supp, hβ₁, hβp⟩ := exists_weights_of_mem_convexHull_image hpIc
  let yA : ℝ := ∑ i : Fin (d + 2), α i * y i
  let yB : ℝ := ∑ i : Fin (d + 2), β i * y i
  have heval_sum (γw : Fin (d + 2) → ℝ) (hγ₁ : ∑ i, γw i = 1) (hγp : ∑ i, γw i • x i = p)
      (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
      ∑ i : Fin (d + 2), γw i * (⟪w, x i⟫_ℝ + b) = ⟪w, p⟫_ℝ + b := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ₁, one_mul]
    congr 1
    calc
      ∑ i : Fin (d + 2), γw i * ⟪w, x i⟫_ℝ
          = ∑ i : Fin (d + 2), ⟪w, γw i • x i⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_right]
      _ = ⟪w, ∑ i : Fin (d + 2), γw i • x i⟫_ℝ := (inner_sum _ _ _).symm
      _ = ⟪w, p⟫_ℝ := by rw [hγp]
  rcases le_total yA yB with hy | hy
  · obtain ⟨f, hf, hiff⟩ := (pseudoShatters_iff.mp hshat) fun i ↦ decide (i ∉ I)
    obtain ⟨w, b, rfl⟩ := mem_affineLinearRealClass_iff.mp hf
    have hupper : ⟪w, p⟫_ℝ + b ≤ yA := by
      rw [← heval_sum α hα₁ hαp w b]
      refine weighted_le_of_weights hα₀ fun i hi ↦ ?_
      have hiI : i ∈ I := by_contra fun hnot ↦ hi (hα_supp i hnot)
      have hnot_lt := (hiff i).not.mpr (by simp [hiI])
      exact not_lt.mp hnot_lt
    have hlower : yB < ⟪w, p⟫_ℝ + b := by
      rw [← heval_sum β hβ₁ hβp w b]
      refine weighted_strict_lt_of_weights hβ₀ hβ₁ fun i hi ↦ ?_
      have hiIc : i ∈ Iᶜ := by_contra fun hnot ↦ hi (hβ_supp i hnot)
      exact (hiff i).mpr (by simpa using hiIc)
    linarith
  · obtain ⟨f, hf, hiff⟩ := (pseudoShatters_iff.mp hshat) fun i ↦ decide (i ∈ I)
    obtain ⟨w, b, rfl⟩ := mem_affineLinearRealClass_iff.mp hf
    have hlower : yA < ⟪w, p⟫_ℝ + b := by
      rw [← heval_sum α hα₁ hαp w b]
      refine weighted_strict_lt_of_weights hα₀ hα₁ fun i hi ↦ ?_
      have hiI : i ∈ I := by_contra fun hnot ↦ hi (hα_supp i hnot)
      exact (hiff i).mpr (decide_eq_true hiI)
    have hupper : ⟪w, p⟫_ℝ + b ≤ yB := by
      rw [← heval_sum β hβ₁ hβp w b]
      refine weighted_le_of_weights hβ₀ fun i hi ↦ ?_
      have hiIc : i ∈ Iᶜ := by_contra fun hnot ↦ hi (hβ_supp i hnot)
      have hnot_lt := (hiff i).not.mpr (by simpa using hiIc)
      exact not_lt.mp hnot_lt
    linarith

/-- `affineLinearRealClass d` pseudo-shatters `affineSimplexVertices d` at threshold `0`. -/
theorem pseudoShatters_affineLinearRealClass (d : ℕ) :
    PseudoShatters (affineLinearRealClass d) (affineSimplexVertices d) 0 := by
  rw [pseudoShatters_iff]
  intro γ
  obtain ⟨w, b, hmargin⟩ := exists_inner_add_margin_affineSimplexVertices d γ
  refine ⟨fun x ↦ ⟪w, x⟫_ℝ + b, ⟨w, b, rfl⟩, fun j ↦ ?_⟩
  constructor
  · intro hpos
    by_contra hfalse
    have hγ : γ j = false := Bool.eq_false_iff.mpr hfalse
    linarith [(hmargin j).2 hγ, show (0 : Fin (d + 1) → ℝ) j = 0 from rfl]
  · intro htrue
    linarith [(hmargin j).1 htrue, show (0 : Fin (d + 1) → ℝ) j = 0 from rfl]

/-- `affineLinearRealClass d` does not have pseudo-dimension at most $d$. -/
theorem not_hasPseudoDimLe_affineLinearRealClass (d : ℕ) :
    ¬ HasPseudoDimLe (affineLinearRealClass d) d := fun h ↦
  (hasPseudoDimLe_iff.mp h) (affineSimplexVertices d) 0 (pseudoShatters_affineLinearRealClass d)

/-- Exact pseudo-dimension of affine linear functions on `EuclideanSpace ℝ (Fin d)`:
$\mathrm{Pdim}(\mathrm{affineLinearRealClass}(d)) = d + 1$. -/
@[simp] theorem pseudoDim_affineLinearRealClass (d : ℕ) :
    pseudoDim (affineLinearRealClass d) = d + 1 :=
  le_antisymm (pseudoDim_le_iff_hasPseudoDimLe.mpr (hasPseudoDimLe_affineLinearRealClass d))
    (le_pseudoDim_of_pseudoShatters (pseudoShatters_affineLinearRealClass d))

end DyadicAndAffinePseudoDim

/-! ### 5. Nontrivial Witnesses on `ℝ²` -/

section PlanarWitnesses

private lemma affineSimplexFinset_two_eq :
    (affineSimplexFinset 2 : Set (EuclideanSpace ℝ (Fin 2))) =
      {!₂[(1 : ℝ), 0], !₂[0, 1], !₂[0, 0]} := by
  ext x
  simp only [coe_affineSimplexFinset, Set.mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; ext i; fin_cases i <;> rfl
    · right; left; ext i; fin_cases i <;> rfl
    · right; right; ext i; fin_cases i <;> rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by ext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by ext i; fin_cases i <;> rfl⟩
    · exact ⟨2, by ext i; fin_cases i <;> rfl⟩

private lemma unitBasisFinset_two_eq :
    (unitBasisFinset 2 : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[(1 : ℝ), 0], !₂[0, 1]} := by
  ext x
  simp only [coe_unitBasisFinset, Set.mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; ext i; fin_cases i <;> rfl
    · right; ext i; fin_cases i <;> rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by ext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by ext i; fin_cases i <;> rfl⟩

/-- Concrete 3-point shattering witness on $\mathbb{R}^2$: open affine halfspaces shatter the
triangle $\{(1, 0), (0, 1), (0, 0)\}$. -/
theorem shattersSet_openAffineHalfspaces_two_triangle :
    ShattersSet (openAffineHalfspaces 2)
      ({!₂[(1 : ℝ), 0], !₂[0, 1], !₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
  affineSimplexFinset_two_eq ▸ shattersSet_openAffineHalfspaces_affineSimplex 2

/-- Concrete 3-point shattering witness on $\mathbb{R}^2$: closed affine halfspaces shatter the
triangle $\{(1, 0), (0, 1), (0, 0)\}$. -/
theorem shattersSet_closedAffineHalfspaces_two_triangle :
    ShattersSet (closedAffineHalfspaces 2)
      ({!₂[(1 : ℝ), 0], !₂[0, 1], !₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
  affineSimplexFinset_two_eq ▸ shattersSet_closedAffineHalfspaces_affineSimplex 2

/-- Concrete 2-point shattering witness on $\mathbb{R}^2$: homogeneous open linear halfspaces
shatter the basis pair $\{(1, 0), (0, 1)\}$. -/
theorem shattersSet_openLinearHalfspaces_two_basis :
    ShattersSet (openLinearHalfspaces 2)
      ({!₂[(1 : ℝ), 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) :=
  unitBasisFinset_two_eq ▸ shattersSet_openLinearHalfspaces_unitBasis 2

/-- Any 4 points in $\mathbb{R}^2$ admit a Radon partition and cannot be shattered by open affine
halfspaces. -/
theorem not_shattersSet_openAffineHalfspaces_two_four
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : S.card = 4) :
    ¬ ShattersSet (openAffineHalfspaces 2) (S : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_shattersSet_openAffineHalfspaces_of_card_eq hcard

/-- Any 4 points in $\mathbb{R}^2$ admit a Radon partition and cannot be shattered by closed
affine halfspaces. -/
theorem not_shattersSet_closedAffineHalfspaces_two_four
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : S.card = 4) :
    ¬ ShattersSet (closedAffineHalfspaces 2) (S : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_shattersSet_closedAffineHalfspaces_of_card_eq hcard

/-- `[Nontrivial]` separation witness on $\mathbb{R}^2$: homogeneous open linear halfspaces have
VC dimension $2$, whereas open and closed affine halfspaces have VC dimension $3$ and affine linear
functions have pseudo-dimension $3$. -/
theorem exists_nontrivial_halfspace_vcDim_separation :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ShattersSet (openLinearHalfspaces 2)
        ({!₂[(1 : ℝ), 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 3 →
        ¬ ShattersSet (openLinearHalfspaces 2) (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      vcDim (openLinearHalfspaces 2) = 2 ∧
      ShattersSet (openAffineHalfspaces 2)
        ({!₂[(1 : ℝ), 0], !₂[0, 1], !₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 4 →
        ¬ ShattersSet (openAffineHalfspaces 2) (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      vcDim (openAffineHalfspaces 2) = 3 ∧
      vcDim (closedAffineHalfspaces 2) = 3 ∧
      pseudoDim (affineLinearRealClass 2) = 3 :=
  ⟨inferInstance, shattersSet_openLinearHalfspaces_two_basis,
   fun _ hcard ↦ not_shattersSet_openLinearHalfspaces_of_card_eq hcard,
   vcDim_openLinearHalfspaces 2, shattersSet_openAffineHalfspaces_two_triangle,
   not_shattersSet_openAffineHalfspaces_two_four, vcDim_openAffineHalfspaces_two,
   vcDim_closedAffineHalfspaces 2, pseudoDim_affineLinearRealClass 2⟩

end PlanarWitnesses

end ProbabilityTheory
