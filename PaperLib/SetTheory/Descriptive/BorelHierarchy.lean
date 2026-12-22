module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Finite Boldface Borel Hierarchy and Topological Separations

This module develops the finite levels $\boldsymbol{\Sigma}^0_n$, $\boldsymbol{\Pi}^0_n$, and
$\boldsymbol{\Delta}^0_n$ ($n \in \mathbb{N}$) of the classical boldface Borel hierarchy on
arbitrary topological spaces, establishes their unconditional closure properties and Borel
measurability without separation or metrizability hypotheses, proves cumulative level inclusions on
pseudometrizable spaces via `IsClosed.isGδ`, and exhibits concrete witnesses and strict level
separations on $\mathbb{R}$.

## Main declarations

- `PaperLib.Descriptive.IsBoldfaceSigma0`, `PaperLib.Descriptive.IsBoldfacePi0`,
  `PaperLib.Descriptive.IsBoldfaceDelta0`:
  inductive finite boldface additive, multiplicative, and ambiguous Borel pointclasses on any
  `[TopologicalSpace X]`, together with `@[simp, grind =]` characterizations at levels `0` and `1`,
  complementation symmetries, and exact $G_\delta$ / $F_\sigma$ bridges at level `2`
  (`PaperLib.Descriptive.isBoldfacePi0_two_iff_isGδ`,
  `PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed`).
- `PaperLib.Descriptive.isBoldfaceSigma0_of_isClopen`,
  `PaperLib.Descriptive.isBoldfacePi0_of_isClopen`,
  `PaperLib.Descriptive.isBoldfaceDelta0_of_isClopen`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.preimage`, `PaperLib.Descriptive.IsBoldfacePi0.preimage`,
  `PaperLib.Descriptive.IsBoldfaceDelta0.preimage`,
  `PaperLib.Descriptive.isBoldfaceSigma0_preimage_homeomorph_iff`,
  `PaperLib.Descriptive.isBoldfacePi0_preimage_homeomorph_iff`,
  `PaperLib.Descriptive.isBoldfaceDelta0_preimage_homeomorph_iff`:
  clopen containment at all levels and continuous / homeomorphic preimage invariance.
- `PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.iUnion`,
  `PaperLib.Descriptive.IsBoldfacePi0.iInter_nat`, `PaperLib.Descriptive.IsBoldfacePi0.iInter`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.union`, `PaperLib.Descriptive.IsBoldfaceSigma0.inter`,
  `PaperLib.Descriptive.IsBoldfacePi0.union`, `PaperLib.Descriptive.IsBoldfacePi0.inter`,
  `PaperLib.Descriptive.IsBoldfaceDelta0.union`, `PaperLib.Descriptive.IsBoldfaceDelta0.inter`,
  `PaperLib.Descriptive.IsBoldfaceDelta0.sdiff`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.measurableSet`,
  `PaperLib.Descriptive.IsBoldfacePi0.measurableSet`,
  `PaperLib.Descriptive.IsBoldfaceDelta0.measurableSet`:
  countable closure at positive levels, finite lattice closure at all levels, and Borel
  measurability in any `[OpensMeasurableSpace X]`.
- `PaperLib.Descriptive.IsBoldfacePi0.isBoldfaceSigma0_succ`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.isBoldfacePi0_succ`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.succ`, `PaperLib.Descriptive.IsBoldfacePi0.succ`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.isBoldfaceDelta0_succ`,
  `PaperLib.Descriptive.IsBoldfacePi0.isBoldfaceDelta0_succ`,
  `PaperLib.Descriptive.IsBoldfaceSigma0.of_le`, `PaperLib.Descriptive.IsBoldfacePi0.of_le`,
  `PaperLib.Descriptive.IsBoldfaceDelta0.of_le`: cross-class inclusions and cumulative monotonicity
  on
  `[PseudoMetrizableSpace X]`.
- `PaperLib.Descriptive.isBoldfaceSigma0_one_Ioi_zero`,
  `PaperLib.Descriptive.not_isBoldfacePi0_one_Ioi_zero`,
  `PaperLib.Descriptive.not_isBoldfaceSigma0_zero_Ioi_zero`,
  `PaperLib.Descriptive.isBoldfacePi0_one_Ici_zero`,
  `PaperLib.Descriptive.not_isBoldfaceSigma0_one_Ici_zero`,
  `PaperLib.Descriptive.isBoldfaceDelta0_two_Ioi_zero`,
  `PaperLib.Descriptive.isBoldfaceDelta0_two_Ici_zero`,
  `PaperLib.Descriptive.exists_isBoldfaceSigma0_one_and_not_isBoldfacePi0_one_real`,
  `PaperLib.Descriptive.exists_isBoldfaceDelta0_two_and_not_isBoldfaceDelta0_one_real`: concrete
  witnesses
  and strict low-level separations on `ℝ`.

## References

* M. Laczkovich, *Translating measurable sets*, arXiv:2602.01190 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Descriptive

section Defs

/-- A subset `s` of a topological space `X` belongs to the finite boldface additive Borel
pointclass $\boldsymbol{\Sigma}^0_n$ (`IsBoldfaceSigma0 n s`) if it is clopen for `n = 0`, open for
`n = 1`, and for `n + 2` a countable union of sets whose complements lie in
$\boldsymbol{\Sigma}^0_{n + 1}$. -/
@[expose] def IsBoldfaceSigma0 {X : Type*} [TopologicalSpace X] : ℕ → Set X → Prop
  | 0, s => IsClopen s
  | 1, s => IsOpen s
  | n + 2, s => ∃ F : ℕ → Set X, (∀ k : ℕ, IsBoldfaceSigma0 (n + 1) (F k)ᶜ) ∧ s = ⋃ k : ℕ, F k

/-- A subset `s` of a topological space `X` belongs to the finite boldface multiplicative Borel
pointclass $\boldsymbol{\Pi}^0_n$ (`IsBoldfacePi0 n s`) if its complement belongs to
$\boldsymbol{\Sigma}^0_n$. -/
@[expose] def IsBoldfacePi0 {X : Type*} [TopologicalSpace X] (n : ℕ) (s : Set X) : Prop :=
  IsBoldfaceSigma0 n sᶜ

/-- A subset `s` of a topological space `X` belongs to the finite boldface ambiguous Borel
pointclass $\boldsymbol{\Delta}^0_n$ (`IsBoldfaceDelta0 n s`) if it belongs to both
$\boldsymbol{\Sigma}^0_n$ and $\boldsymbol{\Pi}^0_n$. -/
@[expose] def IsBoldfaceDelta0 {X : Type*} [TopologicalSpace X] (n : ℕ) (s : Set X) : Prop :=
  IsBoldfaceSigma0 n s ∧ IsBoldfacePi0 n s

variable {X : Type*} [TopologicalSpace X]

/-- At level `0`, $\boldsymbol{\Sigma}^0_0$ coincides with clopen subsets. -/
@[simp, grind =]
lemma isBoldfaceSigma0_zero_iff {s : Set X} : IsBoldfaceSigma0 0 s ↔ IsClopen s :=
  Iff.rfl

/-- At level `1`, $\boldsymbol{\Sigma}^0_1$ coincides with open subsets. -/
@[simp, grind =]
lemma isBoldfaceSigma0_one_iff {s : Set X} : IsBoldfaceSigma0 1 s ↔ IsOpen s :=
  Iff.rfl

/-- At level `n + 2`, $\boldsymbol{\Sigma}^0_{n + 2}$ consists of countable unions of sets whose
complements belong to $\boldsymbol{\Sigma}^0_{n + 1}$. -/
lemma isBoldfaceSigma0_add_two_iff {n : ℕ} {s : Set X} :
    IsBoldfaceSigma0 (n + 2) s ↔
      ∃ F : ℕ → Set X, (∀ k : ℕ, IsBoldfaceSigma0 (n + 1) (F k)ᶜ) ∧ s = ⋃ k : ℕ, F k :=
  Iff.rfl

/-- Definitional unfolding of `IsBoldfacePi0`. -/
lemma isBoldfacePi0_def (n : ℕ) (s : Set X) : IsBoldfacePi0 n s = IsBoldfaceSigma0 n sᶜ :=
  rfl

/-- Characterization of $\boldsymbol{\Pi}^0_n$ via complementation into
$\boldsymbol{\Sigma}^0_n$. -/
@[grind =]
lemma isBoldfacePi0_iff {n : ℕ} {s : Set X} : IsBoldfacePi0 n s ↔ IsBoldfaceSigma0 n sᶜ :=
  Iff.rfl

/-- A complement belongs to $\boldsymbol{\Pi}^0_n$ if and only if the original set belongs to
$\boldsymbol{\Sigma}^0_n$. -/
@[simp, grind =]
lemma isBoldfacePi0_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfacePi0 n sᶜ ↔ IsBoldfaceSigma0 n s := by
  rw [isBoldfacePi0_iff, compl_compl]

/-- A complement belongs to $\boldsymbol{\Sigma}^0_n$ if and only if the original set belongs to
$\boldsymbol{\Pi}^0_n$. -/
@[simp, grind =]
lemma isBoldfaceSigma0_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfaceSigma0 n sᶜ ↔ IsBoldfacePi0 n s :=
  Iff.rfl

/-- If `s` lies in $\boldsymbol{\Sigma}^0_n$, then `sᶜ` lies in $\boldsymbol{\Pi}^0_n$. -/
lemma IsBoldfaceSigma0.isBoldfacePi0_compl {n : ℕ} {s : Set X} (hs : IsBoldfaceSigma0 n s) :
    IsBoldfacePi0 n sᶜ :=
  isBoldfacePi0_compl_iff.mpr hs

/-- If `s` lies in $\boldsymbol{\Pi}^0_n$, then `sᶜ` lies in $\boldsymbol{\Sigma}^0_n$. -/
lemma IsBoldfacePi0.isBoldfaceSigma0_compl {n : ℕ} {s : Set X} (hs : IsBoldfacePi0 n s) :
    IsBoldfaceSigma0 n sᶜ :=
  hs

/-- At level `0`, $\boldsymbol{\Pi}^0_0$ coincides with clopen subsets. -/
@[simp, grind =]
lemma isBoldfacePi0_zero_iff {s : Set X} : IsBoldfacePi0 0 s ↔ IsClopen s := by
  rw [isBoldfacePi0_iff, isBoldfaceSigma0_zero_iff, isClopen_compl_iff]

/-- At level `1`, $\boldsymbol{\Pi}^0_1$ coincides with closed subsets. -/
@[simp, grind =]
lemma isBoldfacePi0_one_iff {s : Set X} : IsBoldfacePi0 1 s ↔ IsClosed s := by
  rw [isBoldfacePi0_iff, isBoldfaceSigma0_one_iff, isOpen_compl_iff]

/-- At level `n + 2`, $\boldsymbol{\Pi}^0_{n + 2}$ consists of countable intersections of sets in
$\boldsymbol{\Sigma}^0_{n + 1}$. -/
lemma isBoldfacePi0_add_two_iff {n : ℕ} {s : Set X} :
    IsBoldfacePi0 (n + 2) s ↔
      ∃ F : ℕ → Set X, (∀ k : ℕ, IsBoldfaceSigma0 (n + 1) (F k)) ∧ s = ⋂ k : ℕ, F k := by
  rw [isBoldfacePi0_iff, isBoldfaceSigma0_add_two_iff]
  constructor
  · rintro ⟨G, hG, hs⟩
    refine ⟨fun k ↦ (G k)ᶜ, hG, ?_⟩
    rw [← compl_compl s, hs, Set.compl_iUnion]
  · rintro ⟨F, hF, rfl⟩
    refine ⟨fun k ↦ (F k)ᶜ, fun k ↦ ?_, Set.compl_iInter F⟩
    rw [compl_compl]
    exact hF k

/-- Definitional unfolding of `IsBoldfaceDelta0`. -/
lemma isBoldfaceDelta0_def (n : ℕ) (s : Set X) :
    IsBoldfaceDelta0 n s = (IsBoldfaceSigma0 n s ∧ IsBoldfacePi0 n s) :=
  rfl

/-- Characterization of $\boldsymbol{\Delta}^0_n$ as $\boldsymbol{\Sigma}^0_n \cap
\boldsymbol{\Pi}^0_n$. -/
@[grind =]
lemma isBoldfaceDelta0_iff {n : ℕ} {s : Set X} :
    IsBoldfaceDelta0 n s ↔ IsBoldfaceSigma0 n s ∧ IsBoldfacePi0 n s :=
  Iff.rfl

/-- Every $\boldsymbol{\Delta}^0_n$ set belongs to $\boldsymbol{\Sigma}^0_n$. -/
lemma IsBoldfaceDelta0.isBoldfaceSigma0 {n : ℕ} {s : Set X} (hs : IsBoldfaceDelta0 n s) :
    IsBoldfaceSigma0 n s :=
  hs.1

/-- Every $\boldsymbol{\Delta}^0_n$ set belongs to $\boldsymbol{\Pi}^0_n$. -/
lemma IsBoldfaceDelta0.isBoldfacePi0 {n : ℕ} {s : Set X} (hs : IsBoldfaceDelta0 n s) :
    IsBoldfacePi0 n s :=
  hs.2

/-- At level `0`, $\boldsymbol{\Delta}^0_0$ coincides with clopen subsets. -/
@[simp, grind =]
lemma isBoldfaceDelta0_zero_iff {s : Set X} : IsBoldfaceDelta0 0 s ↔ IsClopen s := by
  rw [isBoldfaceDelta0_iff, isBoldfaceSigma0_zero_iff, isBoldfacePi0_zero_iff, and_self]

/-- At level `1`, $\boldsymbol{\Delta}^0_1$ coincides with clopen subsets. -/
@[simp, grind =]
lemma isBoldfaceDelta0_one_iff {s : Set X} : IsBoldfaceDelta0 1 s ↔ IsClopen s := by
  rw [isBoldfaceDelta0_iff, isBoldfaceSigma0_one_iff, isBoldfacePi0_one_iff]
  exact ⟨fun ⟨ho, hc⟩ ↦ ⟨hc, ho⟩, fun h ↦ ⟨h.isOpen, h.isClosed⟩⟩

/-- The ambiguous class $\boldsymbol{\Delta}^0_n$ is closed under complementation. -/
@[simp, grind =]
lemma isBoldfaceDelta0_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfaceDelta0 n sᶜ ↔ IsBoldfaceDelta0 n s := by
  rw [isBoldfaceDelta0_iff, isBoldfaceDelta0_iff, isBoldfaceSigma0_compl_iff,
    isBoldfacePi0_compl_iff, and_comm]

/-- If `s` belongs to $\boldsymbol{\Delta}^0_n$, then so does `sᶜ`. -/
lemma IsBoldfaceDelta0.compl {n : ℕ} {s : Set X} (hs : IsBoldfaceDelta0 n s) :
    IsBoldfaceDelta0 n sᶜ :=
  isBoldfaceDelta0_compl_iff.mpr hs

/-- At level `2`, $\boldsymbol{\Pi}^0_2$ coincides with `IsGδ` sets. -/
theorem isBoldfacePi0_two_iff_isGδ {s : Set X} : IsBoldfacePi0 2 s ↔ IsGδ s := by
  rw [isBoldfacePi0_add_two_iff, isGδ_iff_eq_iInter_nat]
  rfl

/-- At level `2`, $\boldsymbol{\Sigma}^0_2$ consists of $F_\sigma$ sets (countable unions of closed
subsets). -/
theorem isBoldfaceSigma0_two_iff_exists_isClosed {s : Set X} :
    IsBoldfaceSigma0 2 s ↔ ∃ F : ℕ → Set X, (∀ k : ℕ, IsClosed (F k)) ∧ s = ⋃ k : ℕ, F k := by
  rw [isBoldfaceSigma0_add_two_iff]
  simp only [zero_add, isBoldfaceSigma0_one_iff, isOpen_compl_iff]

end Defs

section Closure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every clopen subset of `X` belongs to $\boldsymbol{\Sigma}^0_n$ at all finite levels `n`. -/
theorem isBoldfaceSigma0_of_isClopen {s : Set X} (hs : IsClopen s) (n : ℕ) :
    IsBoldfaceSigma0 n s := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    cases n with
    | zero => exact hs.isOpen
    | succ m => exact ⟨fun _ ↦ s, fun _ ↦ ih hs.compl, (Set.iUnion_const s).symm⟩

/-- Every clopen subset of `X` belongs to $\boldsymbol{\Pi}^0_n$ at all finite levels `n`. -/
theorem isBoldfacePi0_of_isClopen {s : Set X} (hs : IsClopen s) (n : ℕ) :
    IsBoldfacePi0 n s :=
  isBoldfaceSigma0_of_isClopen hs.compl n

/-- Every clopen subset of `X` belongs to $\boldsymbol{\Delta}^0_n$ at all finite levels `n`. -/
theorem isBoldfaceDelta0_of_isClopen {s : Set X} (hs : IsClopen s) (n : ℕ) :
    IsBoldfaceDelta0 n s :=
  ⟨isBoldfaceSigma0_of_isClopen hs n, isBoldfacePi0_of_isClopen hs n⟩

/-- The empty set belongs to $\boldsymbol{\Sigma}^0_n$ at every finite level `n`. -/
@[simp, grind .]
protected theorem IsBoldfaceSigma0.empty {n : ℕ} : IsBoldfaceSigma0 n (∅ : Set X) :=
  isBoldfaceSigma0_of_isClopen isClopen_empty n

/-- The whole space belongs to $\boldsymbol{\Sigma}^0_n$ at every finite level `n`. -/
@[simp, grind .]
protected theorem IsBoldfaceSigma0.univ {n : ℕ} : IsBoldfaceSigma0 n (Set.univ : Set X) :=
  isBoldfaceSigma0_of_isClopen isClopen_univ n

/-- The empty set belongs to $\boldsymbol{\Pi}^0_n$ at every finite level `n`. -/
@[simp, grind .]
protected theorem IsBoldfacePi0.empty {n : ℕ} : IsBoldfacePi0 n (∅ : Set X) :=
  isBoldfacePi0_of_isClopen isClopen_empty n

/-- The whole space belongs to $\boldsymbol{\Pi}^0_n$ at every finite level `n`. -/
@[simp, grind .]
protected theorem IsBoldfacePi0.univ {n : ℕ} : IsBoldfacePi0 n (Set.univ : Set X) :=
  isBoldfacePi0_of_isClopen isClopen_univ n

/-- The empty set belongs to $\boldsymbol{\Delta}^0_n$ at every finite level `n`. -/
@[simp, grind .]
protected theorem IsBoldfaceDelta0.empty {n : ℕ} : IsBoldfaceDelta0 n (∅ : Set X) :=
  isBoldfaceDelta0_of_isClopen isClopen_empty n

/-- The whole space belongs to $\boldsymbol{\Delta}^0_n$ at every finite level `n`. -/
@[simp, grind .]
protected theorem IsBoldfaceDelta0.univ {n : ℕ} : IsBoldfaceDelta0 n (Set.univ : Set X) :=
  isBoldfaceDelta0_of_isClopen isClopen_univ n

/-- The pointclass $\boldsymbol{\Sigma}^0_n$ is closed under continuous preimages at every level
`n`. -/
theorem IsBoldfaceSigma0.preimage {n : ℕ} {s : Set Y} (hs : IsBoldfaceSigma0 n s) {f : X → Y}
    (hf : Continuous f) : IsBoldfaceSigma0 n (f ⁻¹' s) := by
  induction n generalizing s with
  | zero => exact (isBoldfaceSigma0_zero_iff.mp hs).preimage hf
  | succ n ih =>
    cases n with
    | zero => exact (isBoldfaceSigma0_one_iff.mp hs).preimage hf
    | succ m =>
      rcases hs with ⟨F, hF, rfl⟩
      refine ⟨fun k ↦ f ⁻¹' F k, fun k ↦ ?_, Set.preimage_iUnion⟩
      rw [← Set.preimage_compl]
      exact ih (hF k)

/-- The pointclass $\boldsymbol{\Pi}^0_n$ is closed under continuous preimages at every level
`n`. -/
theorem IsBoldfacePi0.preimage {n : ℕ} {s : Set Y} (hs : IsBoldfacePi0 n s) {f : X → Y}
    (hf : Continuous f) : IsBoldfacePi0 n (f ⁻¹' s) := by
  rw [isBoldfacePi0_iff, ← Set.preimage_compl]
  exact IsBoldfaceSigma0.preimage hs hf

/-- The pointclass $\boldsymbol{\Delta}^0_n$ is closed under continuous preimages at every level
`n`. -/
theorem IsBoldfaceDelta0.preimage {n : ℕ} {s : Set Y} (hs : IsBoldfaceDelta0 n s) {f : X → Y}
    (hf : Continuous f) : IsBoldfaceDelta0 n (f ⁻¹' s) :=
  ⟨hs.1.preimage hf, hs.2.preimage hf⟩

/-- Preimage under a homeomorphism preserves $\boldsymbol{\Sigma}^0_n$ exactly. -/
@[simp, grind =]
theorem isBoldfaceSigma0_preimage_homeomorph_iff (e : X ≃ₜ Y) {n : ℕ} {s : Set Y} :
    IsBoldfaceSigma0 n (e ⁻¹' s) ↔ IsBoldfaceSigma0 n s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e.continuous⟩
  have h' := h.preimage e.symm.continuous
  rwa [← e.image_eq_preimage_symm, e.image_preimage] at h'

/-- Preimage under a homeomorphism preserves $\boldsymbol{\Pi}^0_n$ exactly. -/
@[simp, grind =]
theorem isBoldfacePi0_preimage_homeomorph_iff (e : X ≃ₜ Y) {n : ℕ} {s : Set Y} :
    IsBoldfacePi0 n (e ⁻¹' s) ↔ IsBoldfacePi0 n s := by
  rw [isBoldfacePi0_iff, isBoldfacePi0_iff, ← Set.preimage_compl,
    isBoldfaceSigma0_preimage_homeomorph_iff e]

/-- Preimage under a homeomorphism preserves $\boldsymbol{\Delta}^0_n$ exactly. -/
@[simp, grind =]
theorem isBoldfaceDelta0_preimage_homeomorph_iff (e : X ≃ₜ Y) {n : ℕ} {s : Set Y} :
    IsBoldfaceDelta0 n (e ⁻¹' s) ↔ IsBoldfaceDelta0 n s := by
  rw [isBoldfaceDelta0_iff, isBoldfaceDelta0_iff, isBoldfaceSigma0_preimage_homeomorph_iff e,
    isBoldfacePi0_preimage_homeomorph_iff e]

/-- At positive levels `n + 1`, $\boldsymbol{\Sigma}^0_{n + 1}$ is closed under `ℕ`-indexed
unions. -/
theorem IsBoldfaceSigma0.iUnion_nat {n : ℕ} {F : ℕ → Set X}
    (hF : ∀ k : ℕ, IsBoldfaceSigma0 (n + 1) (F k)) :
    IsBoldfaceSigma0 (n + 1) (⋃ k : ℕ, F k) := by
  cases n with
  | zero => exact isOpen_iUnion hF
  | succ m =>
    simp only [isBoldfaceSigma0_add_two_iff] at hF
    choose G hG hFG using hF
    refine ⟨fun p ↦ G (Nat.unpair p).1 (Nat.unpair p).2,
      fun p ↦ hG (Nat.unpair p).1 (Nat.unpair p).2, ?_⟩
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hxk⟩
      rw [hFG k, Set.mem_iUnion] at hxk
      rcases hxk with ⟨j, hxj⟩
      refine ⟨Nat.pair k j, ?_⟩
      rw [Nat.unpair_pair]
      exact hxj
    · rintro ⟨p, hxp⟩
      refine ⟨(Nat.unpair p).1, ?_⟩
      rw [hFG]
      exact Set.mem_iUnion.mpr ⟨(Nat.unpair p).2, hxp⟩

/-- At positive levels `n + 1`, $\boldsymbol{\Pi}^0_{n + 1}$ is closed under `ℕ`-indexed
intersections. -/
theorem IsBoldfacePi0.iInter_nat {n : ℕ} {F : ℕ → Set X}
    (hF : ∀ k : ℕ, IsBoldfacePi0 (n + 1) (F k)) :
    IsBoldfacePi0 (n + 1) (⋂ k : ℕ, F k) := by
  rw [isBoldfacePi0_iff, Set.compl_iInter]
  exact IsBoldfaceSigma0.iUnion_nat hF

/-- At positive levels `n + 1`, $\boldsymbol{\Sigma}^0_{n + 1}$ is closed under countable indexed
unions over any `[Countable ι]`. -/
theorem IsBoldfaceSigma0.iUnion {ι : Sort*} [Countable ι] {n : ℕ} {F : ι → Set X}
    (hF : ∀ i : ι, IsBoldfaceSigma0 (n + 1) (F i)) :
    IsBoldfaceSigma0 (n + 1) (⋃ i : ι, F i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemp : (⋃ i : ι, F i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx ↦
        let ⟨i, _⟩ := Set.mem_iUnion.mp hx
        hι.false i
    rw [hemp]
    exact IsBoldfaceSigma0.empty
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have hcomp : (⋃ i : ι, F i) = ⋃ k : ℕ, F (g k) := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ let ⟨k, hk⟩ := hg i; ⟨k, hk ▸ hi⟩, fun ⟨k, hk⟩ ↦ ⟨g k, hk⟩⟩
    rw [hcomp]
    exact IsBoldfaceSigma0.iUnion_nat fun k ↦ hF (g k)

/-- At positive levels `n + 1`, $\boldsymbol{\Pi}^0_{n + 1}$ is closed under countable indexed
intersections over any `[Countable ι]`. -/
theorem IsBoldfacePi0.iInter {ι : Sort*} [Countable ι] {n : ℕ} {F : ι → Set X}
    (hF : ∀ i : ι, IsBoldfacePi0 (n + 1) (F i)) :
    IsBoldfacePi0 (n + 1) (⋂ i : ι, F i) := by
  rw [isBoldfacePi0_iff, Set.compl_iInter]
  exact IsBoldfaceSigma0.iUnion hF

/-- At positive levels `n + 1`, $\boldsymbol{\Sigma}^0_{n + 1}$ is closed under bounded unions over
countable index sets. -/
theorem IsBoldfaceSigma0.biUnion {ι : Type*} {I : Set ι} (hI : I.Countable) {n : ℕ}
    {F : ι → Set X} (hF : ∀ i ∈ I, IsBoldfaceSigma0 (n + 1) (F i)) :
    IsBoldfaceSigma0 (n + 1) (⋃ i ∈ I, F i) := by
  rw [Set.biUnion_eq_iUnion]
  have := hI.to_subtype
  exact IsBoldfaceSigma0.iUnion fun x ↦ hF x.val x.property

/-- At positive levels `n + 1`, $\boldsymbol{\Pi}^0_{n + 1}$ is closed under bounded intersections
over countable index sets. -/
theorem IsBoldfacePi0.biInter {ι : Type*} {I : Set ι} (hI : I.Countable) {n : ℕ}
    {F : ι → Set X} (hF : ∀ i ∈ I, IsBoldfacePi0 (n + 1) (F i)) :
    IsBoldfacePi0 (n + 1) (⋂ i ∈ I, F i) := by
  rw [Set.biInter_eq_iInter]
  have := hI.to_subtype
  exact IsBoldfacePi0.iInter fun x ↦ hF x.val x.property

/-- The pointclass $\boldsymbol{\Sigma}^0_n$ is closed under binary unions at every level `n`. -/
theorem IsBoldfaceSigma0.union {n : ℕ} {s t : Set X} (hs : IsBoldfaceSigma0 n s)
    (ht : IsBoldfaceSigma0 n t) : IsBoldfaceSigma0 n (s ∪ t) := by
  cases n with
  | zero => exact (isBoldfaceSigma0_zero_iff.mp hs).union (isBoldfaceSigma0_zero_iff.mp ht)
  | succ m =>
    have hunion : s ∪ t = ⋃ b : Bool, cond b s t := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun hxs ↦ ⟨true, hxs⟩) (fun hxt ↦ ⟨false, hxt⟩),
        fun ⟨b, hb⟩ ↦ by cases b; exacts [Or.inr hb, Or.inl hb]⟩
    rw [hunion]
    exact IsBoldfaceSigma0.iUnion fun b ↦ by cases b; exacts [ht, hs]

/-- The pointclass $\boldsymbol{\Sigma}^0_n$ is closed under binary intersections at every level
`n`. -/
theorem IsBoldfaceSigma0.inter {n : ℕ} {s t : Set X} (hs : IsBoldfaceSigma0 n s)
    (ht : IsBoldfaceSigma0 n t) : IsBoldfaceSigma0 n (s ∩ t) := by
  cases n with
  | zero => exact (isBoldfaceSigma0_zero_iff.mp hs).inter (isBoldfaceSigma0_zero_iff.mp ht)
  | succ n =>
    cases n with
    | zero => exact (isBoldfaceSigma0_one_iff.mp hs).inter (isBoldfaceSigma0_one_iff.mp ht)
    | succ m =>
      rcases hs with ⟨A, hA, rfl⟩
      rcases ht with ⟨B, hB, rfl⟩
      refine ⟨fun p ↦ A (Nat.unpair p).1 ∩ B (Nat.unpair p).2, fun p ↦ ?_, ?_⟩
      · rw [Set.compl_inter]
        exact (hA (Nat.unpair p).1).union (hB (Nat.unpair p).2)
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨i, hxi⟩, ⟨j, hxj⟩⟩
          refine ⟨Nat.pair i j, ?_⟩
          rw [Nat.unpair_pair]
          exact ⟨hxi, hxj⟩
        · rintro ⟨p, hxp⟩
          exact ⟨⟨(Nat.unpair p).1, hxp.1⟩, ⟨(Nat.unpair p).2, hxp.2⟩⟩

/-- The pointclass $\boldsymbol{\Pi}^0_n$ is closed under binary unions at every level `n`. -/
theorem IsBoldfacePi0.union {n : ℕ} {s t : Set X} (hs : IsBoldfacePi0 n s)
    (ht : IsBoldfacePi0 n t) : IsBoldfacePi0 n (s ∪ t) := by
  rw [isBoldfacePi0_iff, Set.compl_union]
  exact IsBoldfaceSigma0.inter hs ht

/-- The pointclass $\boldsymbol{\Pi}^0_n$ is closed under binary intersections at every level
`n`. -/
theorem IsBoldfacePi0.inter {n : ℕ} {s t : Set X} (hs : IsBoldfacePi0 n s)
    (ht : IsBoldfacePi0 n t) : IsBoldfacePi0 n (s ∩ t) := by
  rw [isBoldfacePi0_iff, Set.compl_inter]
  exact IsBoldfaceSigma0.union hs ht

/-- The ambiguous pointclass $\boldsymbol{\Delta}^0_n$ is closed under binary unions at every level
`n`. -/
theorem IsBoldfaceDelta0.union {n : ℕ} {s t : Set X} (hs : IsBoldfaceDelta0 n s)
    (ht : IsBoldfaceDelta0 n t) : IsBoldfaceDelta0 n (s ∪ t) :=
  ⟨hs.1.union ht.1, hs.2.union ht.2⟩

/-- The ambiguous pointclass $\boldsymbol{\Delta}^0_n$ is closed under binary intersections at
every level `n`. -/
theorem IsBoldfaceDelta0.inter {n : ℕ} {s t : Set X} (hs : IsBoldfaceDelta0 n s)
    (ht : IsBoldfaceDelta0 n t) : IsBoldfaceDelta0 n (s ∩ t) :=
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

/-- The ambiguous pointclass $\boldsymbol{\Delta}^0_n$ is closed under set difference at every
level `n`. -/
theorem IsBoldfaceDelta0.sdiff {n : ℕ} {s t : Set X} (hs : IsBoldfaceDelta0 n s)
    (ht : IsBoldfaceDelta0 n t) : IsBoldfaceDelta0 n (s \ t) := by
  rw [Set.sdiff_eq]
  exact hs.inter ht.compl

/-- The pointclass $\boldsymbol{\Sigma}^0_n$ is closed under Cartesian products `s ×ˢ t` at every
level `n`. -/
theorem IsBoldfaceSigma0.prod {n : ℕ} {s : Set X} {t : Set Y} (hs : IsBoldfaceSigma0 n s)
    (ht : IsBoldfaceSigma0 n t) : IsBoldfaceSigma0 n (s ×ˢ t) := by
  rw [Set.prod_eq]
  exact (hs.preimage continuous_fst).inter (ht.preimage continuous_snd)

/-- The pointclass $\boldsymbol{\Pi}^0_n$ is closed under Cartesian products `s ×ˢ t` at every
level `n`. -/
theorem IsBoldfacePi0.prod {n : ℕ} {s : Set X} {t : Set Y} (hs : IsBoldfacePi0 n s)
    (ht : IsBoldfacePi0 n t) : IsBoldfacePi0 n (s ×ˢ t) := by
  rw [Set.prod_eq]
  exact (hs.preimage continuous_fst).inter (ht.preimage continuous_snd)

/-- The ambiguous pointclass $\boldsymbol{\Delta}^0_n$ is closed under Cartesian products `s ×ˢ t`
at every level `n`. -/
theorem IsBoldfaceDelta0.prod {n : ℕ} {s : Set X} {t : Set Y} (hs : IsBoldfaceDelta0 n s)
    (ht : IsBoldfaceDelta0 n t) : IsBoldfaceDelta0 n (s ×ˢ t) :=
  ⟨hs.1.prod ht.1, hs.2.prod ht.2⟩

/-- Every $\boldsymbol{\Sigma}^0_n$ subset of an `[OpensMeasurableSpace X]` is measurable. -/
theorem IsBoldfaceSigma0.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    {s : Set X} (hs : IsBoldfaceSigma0 n s) : MeasurableSet s := by
  induction n generalizing s with
  | zero => exact (isBoldfaceSigma0_zero_iff.mp hs).isOpen.measurableSet
  | succ n ih =>
    cases n with
    | zero => exact (isBoldfaceSigma0_one_iff.mp hs).measurableSet
    | succ m =>
      rcases hs with ⟨F, hF, rfl⟩
      exact MeasurableSet.iUnion fun k ↦ (ih (hF k)).of_compl

/-- Every $\boldsymbol{\Pi}^0_n$ subset of an `[OpensMeasurableSpace X]` is measurable. -/
theorem IsBoldfacePi0.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    {s : Set X} (hs : IsBoldfacePi0 n s) : MeasurableSet s :=
  (IsBoldfaceSigma0.measurableSet hs).of_compl

/-- Every $\boldsymbol{\Delta}^0_n$ subset of an `[OpensMeasurableSpace X]` is measurable. -/
theorem IsBoldfaceDelta0.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    {s : Set X} (hs : IsBoldfaceDelta0 n s) : MeasurableSet s :=
  hs.1.measurableSet

end Closure

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every $\boldsymbol{\Pi}^0_n$ subset of any topological space belongs to
$\boldsymbol{\Sigma}^0_{n + 1}$. -/
theorem IsBoldfacePi0.isBoldfaceSigma0_succ {n : ℕ} {s : Set X} (hs : IsBoldfacePi0 n s) :
    IsBoldfaceSigma0 (n + 1) s := by
  cases n with
  | zero => exact isBoldfaceSigma0_of_isClopen (isBoldfacePi0_zero_iff.mp hs) 1
  | succ m => exact ⟨fun _ ↦ s, fun _ ↦ hs, (Set.iUnion_const s).symm⟩

/-- Every $\boldsymbol{\Sigma}^0_n$ subset of any topological space belongs to
$\boldsymbol{\Pi}^0_{n + 1}$. -/
theorem IsBoldfaceSigma0.isBoldfacePi0_succ {n : ℕ} {s : Set X} (hs : IsBoldfaceSigma0 n s) :
    IsBoldfacePi0 (n + 1) s :=
  hs.isBoldfacePi0_compl.isBoldfaceSigma0_succ

section PseudoMetrizable

open TopologicalSpace

variable [PseudoMetrizableSpace X]

/-- In a pseudometrizable space, every $\boldsymbol{\Sigma}^0_n$ set belongs to
$\boldsymbol{\Sigma}^0_{n + 1}$. -/
theorem IsBoldfaceSigma0.succ {n : ℕ} {s : Set X} (hs : IsBoldfaceSigma0 n s) :
    IsBoldfaceSigma0 (n + 1) s := by
  induction n generalizing s with
  | zero => exact isBoldfaceSigma0_of_isClopen hs 1
  | succ n ih =>
    cases n with
    | zero =>
      rw [← isBoldfacePi0_compl_iff, isBoldfacePi0_two_iff_isGδ]
      exact hs.isClosed_compl.isGδ
    | succ m =>
      rcases hs with ⟨F, hF, rfl⟩
      exact ⟨F, fun k ↦ ih (hF k), rfl⟩

/-- In a pseudometrizable space, every $\boldsymbol{\Pi}^0_n$ set belongs to
$\boldsymbol{\Pi}^0_{n + 1}$. -/
theorem IsBoldfacePi0.succ {n : ℕ} {s : Set X} (hs : IsBoldfacePi0 n s) :
    IsBoldfacePi0 (n + 1) s :=
  IsBoldfaceSigma0.succ hs

/-- In a pseudometrizable space, every $\boldsymbol{\Sigma}^0_n$ set belongs to
$\boldsymbol{\Delta}^0_{n + 1}$. -/
theorem IsBoldfaceSigma0.isBoldfaceDelta0_succ {n : ℕ} {s : Set X} (hs : IsBoldfaceSigma0 n s) :
    IsBoldfaceDelta0 (n + 1) s :=
  ⟨hs.succ, hs.isBoldfacePi0_succ⟩

/-- In a pseudometrizable space, every $\boldsymbol{\Pi}^0_n$ set belongs to
$\boldsymbol{\Delta}^0_{n + 1}$. -/
theorem IsBoldfacePi0.isBoldfaceDelta0_succ {n : ℕ} {s : Set X} (hs : IsBoldfacePi0 n s) :
    IsBoldfaceDelta0 (n + 1) s :=
  ⟨hs.isBoldfaceSigma0_succ, hs.succ⟩

/-- In a pseudometrizable space, every $\boldsymbol{\Delta}^0_n$ set belongs to
$\boldsymbol{\Delta}^0_{n + 1}$. -/
theorem IsBoldfaceDelta0.succ {n : ℕ} {s : Set X} (hs : IsBoldfaceDelta0 n s) :
    IsBoldfaceDelta0 (n + 1) s :=
  ⟨hs.1.succ, hs.2.succ⟩

/-- In a pseudometrizable space, the pointclasses $\boldsymbol{\Sigma}^0_n$ are cumulative for all
`m ≤ n`. -/
theorem IsBoldfaceSigma0.of_le {m n : ℕ} {s : Set X} (hs : IsBoldfaceSigma0 m s) (hmn : m ≤ n) :
    IsBoldfaceSigma0 n s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact hs
  | succ _ ih => exact ih.succ

/-- In a pseudometrizable space, the pointclasses $\boldsymbol{\Pi}^0_n$ are cumulative for all
`m ≤ n`. -/
theorem IsBoldfacePi0.of_le {m n : ℕ} {s : Set X} (hs : IsBoldfacePi0 m s) (hmn : m ≤ n) :
    IsBoldfacePi0 n s :=
  IsBoldfaceSigma0.of_le hs hmn

/-- In a pseudometrizable space, the pointclasses $\boldsymbol{\Delta}^0_n$ are cumulative for all
`m ≤ n`. -/
theorem IsBoldfaceDelta0.of_le {m n : ℕ} {s : Set X} (hs : IsBoldfaceDelta0 m s) (hmn : m ≤ n) :
    IsBoldfaceDelta0 n s :=
  ⟨hs.1.of_le hmn, hs.2.of_le hmn⟩

end PseudoMetrizable

end Hierarchy

section RealSeparations

/-- The open half-line `(0, ∞)` in `ℝ` belongs to $\boldsymbol{\Sigma}^0_1$. -/
theorem isBoldfaceSigma0_one_Ioi_zero : IsBoldfaceSigma0 1 (Set.Ioi (0 : ℝ)) :=
  isBoldfaceSigma0_one_iff.mpr isOpen_Ioi

/-- The open half-line `(0, ∞)` in `ℝ` does not belong to $\boldsymbol{\Pi}^0_1$. -/
theorem not_isBoldfacePi0_one_Ioi_zero : ¬ IsBoldfacePi0 1 (Set.Ioi (0 : ℝ)) := by
  intro hs
  rw [isBoldfacePi0_one_iff] at hs
  have hcl : closure (Set.Ioi (0 : ℝ)) = Set.Ioi (0 : ℝ) := hs.closure_eq
  rw [closure_Ioi] at hcl
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  rw [hcl] at h0
  exact lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp h0)

/-- The open half-line `(0, ∞)` in `ℝ` does not belong to $\boldsymbol{\Sigma}^0_0$. -/
theorem not_isBoldfaceSigma0_zero_Ioi_zero : ¬ IsBoldfaceSigma0 0 (Set.Ioi (0 : ℝ)) :=
  fun hs ↦ not_isBoldfacePi0_one_Ioi_zero (isBoldfacePi0_of_isClopen hs 1)

/-- The open half-line `(0, ∞)` in `ℝ` does not belong to $\boldsymbol{\Delta}^0_1$. -/
theorem not_isBoldfaceDelta0_one_Ioi_zero : ¬ IsBoldfaceDelta0 1 (Set.Ioi (0 : ℝ)) :=
  fun hs ↦ not_isBoldfacePi0_one_Ioi_zero hs.2

/-- The closed half-line `[0, ∞)` in `ℝ` belongs to $\boldsymbol{\Pi}^0_1$. -/
theorem isBoldfacePi0_one_Ici_zero : IsBoldfacePi0 1 (Set.Ici (0 : ℝ)) :=
  isBoldfacePi0_one_iff.mpr isClosed_Ici

/-- The closed half-line `[0, ∞)` in `ℝ` does not belong to $\boldsymbol{\Sigma}^0_1$. -/
theorem not_isBoldfaceSigma0_one_Ici_zero : ¬ IsBoldfaceSigma0 1 (Set.Ici (0 : ℝ)) := by
  intro hs
  rw [isBoldfaceSigma0_one_iff] at hs
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := interior_eq_iff_isOpen.mpr hs
  rw [interior_Ici] at hint
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  rw [← hint] at h0
  exact lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp h0)

/-- The closed half-line `[0, ∞)` in `ℝ` does not belong to $\boldsymbol{\Delta}^0_1$. -/
theorem not_isBoldfaceDelta0_one_Ici_zero : ¬ IsBoldfaceDelta0 1 (Set.Ici (0 : ℝ)) :=
  fun hs ↦ not_isBoldfaceSigma0_one_Ici_zero hs.1

/-- The open half-line `(0, ∞)` in `ℝ` belongs to $\boldsymbol{\Delta}^0_2$. -/
theorem isBoldfaceDelta0_two_Ioi_zero : IsBoldfaceDelta0 2 (Set.Ioi (0 : ℝ)) :=
  isBoldfaceSigma0_one_Ioi_zero.isBoldfaceDelta0_succ

/-- The closed half-line `[0, ∞)` in `ℝ` belongs to $\boldsymbol{\Delta}^0_2$. -/
theorem isBoldfaceDelta0_two_Ici_zero : IsBoldfaceDelta0 2 (Set.Ici (0 : ℝ)) :=
  isBoldfacePi0_one_Ici_zero.isBoldfaceDelta0_succ

/-- Strict separation $\boldsymbol{\Sigma}^0_1 \not\subseteq \boldsymbol{\Pi}^0_1$ on `ℝ`. -/
theorem exists_isBoldfaceSigma0_one_and_not_isBoldfacePi0_one_real :
    ∃ s : Set ℝ, IsBoldfaceSigma0 1 s ∧ ¬ IsBoldfacePi0 1 s :=
  ⟨Set.Ioi 0, isBoldfaceSigma0_one_Ioi_zero, not_isBoldfacePi0_one_Ioi_zero⟩

/-- Strict separation $\boldsymbol{\Pi}^0_1 \not\subseteq \boldsymbol{\Sigma}^0_1$ on `ℝ`. -/
theorem exists_isBoldfacePi0_one_and_not_isBoldfaceSigma0_one_real :
    ∃ s : Set ℝ, IsBoldfacePi0 1 s ∧ ¬ IsBoldfaceSigma0 1 s :=
  ⟨Set.Ici 0, isBoldfacePi0_one_Ici_zero, not_isBoldfaceSigma0_one_Ici_zero⟩

/-- Strict separation $\boldsymbol{\Delta}^0_1 \subsetneq \boldsymbol{\Delta}^0_2$ on `ℝ`. -/
theorem exists_isBoldfaceDelta0_two_and_not_isBoldfaceDelta0_one_real :
    ∃ s : Set ℝ, IsBoldfaceDelta0 2 s ∧ ¬ IsBoldfaceDelta0 1 s :=
  ⟨Set.Ioi 0, isBoldfaceDelta0_two_Ioi_zero, not_isBoldfaceDelta0_one_Ioi_zero⟩

end RealSeparations

end PaperLib.Descriptive
