module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

import Mathlib.Data.Set.Card

/-!
# Discrete Morse Matchings and Greedy Linear-Order Matchings on Simplicial Complexes

This module develops discrete Morse theory via partial and acyclic matchings on posets and
augmented face posets of simplicial precomplexes and abstract simplicial complexes, the iterative
greedy linear-order acyclic matching and its minimal-cone-vertex upward-pairing and
non-criticality criteria, and benchmark critical-cell characterizations on full simplices and
simplex boundaries under standard Lean axioms.

## Main declarations

- `Order.IsPartialMatching`, `Order.IsCritical`, `Order.GradientStep`, `Order.IsAcyclicMatching`,
  `Order.isAcyclicMatching_iff_forall_injective`, `Order.isAcyclicMatching_iff_irrefl_transGen`,
  `Order.isAcyclicMatching_iff_wellFounded`:
  partial matchings, critical elements, alternating gradient steps, and equivalent formulations of
  acyclic matchings on partially ordered sets.
- `PreAbstractSimplicialComplex.AugmentedFace`, `AbstractSimplicialComplex.AugmentedFace`,
  `AbstractSimplicialComplex.vertices`, `AbstractSimplicialComplex.CriticalFace`:
  augmented face posets and critical-face subtypes of simplicial precomplexes and abstract
  simplicial complexes.
- `PreAbstractSimplicialComplex.greedyUnmatchedBefore`,
  `PreAbstractSimplicialComplex.greedyStepMatching`,
  `PreAbstractSimplicialComplex.greedyFaceMatching`,
  `PreAbstractSimplicialComplex.isAcyclicMatching_greedyFaceMatching`,
  `PreAbstractSimplicialComplex.exists_le_mem_greedyFaceMatching_of_lt_insert_mem`,
  `AbstractSimplicialComplex.greedyUnmatchedBefore`,
  `AbstractSimplicialComplex.greedyStepMatching`,
  `AbstractSimplicialComplex.greedyFaceMatching`,
  `AbstractSimplicialComplex.isAcyclicMatching_greedyFaceMatching`,
  `AbstractSimplicialComplex.empty_singleton_mem_greedyFaceMatching`,
  `AbstractSimplicialComplex.exists_le_mem_greedyFaceMatching_of_lt_insert_mem`,
  `AbstractSimplicialComplex.not_isCritical_greedyFaceMatching_of_exists_lt_insert_mem`:
  the iterative greedy linear-order acyclic matching, step-survival characterizations,
  minimum-vertex pairing, and minimal-cone-vertex upward-pairing and non-criticality criteria.
- `AbstractSimplicialComplex.not_isCritical_greedyFaceMatching_top`,
  `AbstractSimplicialComplex.isCritical_greedyFaceMatching_top_iff`,
  `AbstractSimplicialComplex.isEmpty_criticalFace_greedyFaceMatching_top`,
  `AbstractSimplicialComplex.isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff`,
  `AbstractSimplicialComplex.existsUnique_isCritical_standardSuccSimplexBoundary`:
  benchmark critical-face characterizations on full simplices and simplex boundaries.

## References

* Raju Kumar Gupta, Sourav Sarkar, Samir Shukla, *On the Vietoris-Rips Complexes of Integer
  Lattices*, arXiv:2511.04238 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set

universe u

/-! ### 1. Poset Partial Matchings, Gradient Steps, and Acyclic Matchings -/

namespace Order

section PosetMatching

variable {P Q : Type*}

/-- An element `x : P` is *critical* with respect to a relation `M : Set (P × P)` if `x` occurs
neither as a first coordinate nor as a second coordinate of any pair in `M`. -/
def IsCritical (M : Set (P × P)) (x : P) : Prop :=
  (∀ b, (x, b) ∉ M) ∧ (∀ a, (a, x) ∉ M)

/-- Definitional equation for `Order.IsCritical`. -/
theorem isCritical_def (M : Set (P × P)) (x : P) :
    IsCritical M x = ((∀ b, (x, b) ∉ M) ∧ (∀ a, (a, x) ∉ M)) := by rfl

/-- Unfolding characterization of `Order.IsCritical`. -/
@[grind =]
theorem isCritical_iff {M : Set (P × P)} {x : P} :
    IsCritical M x ↔ (∀ b, (x, b) ∉ M) ∧ (∀ a, (a, x) ∉ M) := Iff.rfl

/-- Every element is critical with respect to the empty matching. -/
@[simp]
theorem isCritical_empty (x : P) : IsCritical (∅ : Set (P × P)) x :=
  ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- Negation characterization of `Order.IsCritical`: `x` is non-critical iff it is matched upward
or downward in `M`. -/
theorem not_isCritical_iff {M : Set (P × P)} {x : P} :
    ¬ IsCritical M x ↔ (∃ b, (x, b) ∈ M) ∨ (∃ a, (a, x) ∈ M) := by
  rw [isCritical_iff, not_and_or]; push Not; rfl

/-- A critical element is not matched upward in `M`. -/
theorem IsCritical.notMem_left {M : Set (P × P)} {x : P} (h : IsCritical M x) (b : P) :
    (x, b) ∉ M := h.1 b

/-- A critical element is not matched downward in `M`. -/
theorem IsCritical.notMem_right {M : Set (P × P)} {x : P} (h : IsCritical M x) (a : P) :
    (a, x) ∉ M := h.2 a

/-- The lower element of a pair in `M` is not critical. -/
theorem not_isCritical_fst_of_mem {M : Set (P × P)} {a b : P} (h : (a, b) ∈ M) :
    ¬ IsCritical M a := fun hc ↦ hc.1 b h

/-- The upper element of a pair in `M` is not critical. -/
theorem not_isCritical_snd_of_mem {M : Set (P × P)} {a b : P} (h : (a, b) ∈ M) :
    ¬ IsCritical M b := fun hc ↦ hc.2 a h

/-- Criticality is antitone with respect to inclusion of pair sets. -/
theorem IsCritical.anti {M₁ M₂ : Set (P × P)} (hsub : M₁ ⊆ M₂) {x : P} (h : IsCritical M₂ x) :
    IsCritical M₁ x :=
  ⟨fun b hb ↦ h.1 b (hsub hb), fun a ha ↦ h.2 a (hsub ha)⟩

private lemma transGen_to_fin_walk {R : P → P → Prop} {u w : P} (h : Relation.TransGen R u w) :
    ∃ (k : ℕ) (f : Fin (k + 2) → P),
      f 0 = u ∧ f (Fin.last (k + 1)) = w ∧ ∀ i : Fin (k + 1), R (f i.castSucc) (f i.succ) := by
  induction h with
  | @single b hstep =>
    refine ⟨0, ![u, b], rfl, rfl, fun i ↦ ?_⟩
    rw [Fin.eq_zero i]; exact hstep
  | @tail b c _ hstep ih =>
    obtain ⟨k, f, hf0, hflast, hrel⟩ := ih
    refine ⟨k + 1, Fin.snoc f c, by simp [hf0], by simp, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hflast] using hstep
    · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hrel j

private lemma transGen_of_descending_segment {R : P → P → Prop} (f : ℕ → P)
    (hf : ∀ n, R (f (n + 1)) (f n)) :
    ∀ {i j : ℕ}, i < j → Relation.TransGen R (f j) (f i) := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact .single (by simpa [Nat.add_assoc] using hf i)
  | succ d ih =>
    have hprev : Relation.TransGen R (f (i + d + 1)) (f i) :=
      ih (Nat.lt_add_of_pos_right (Nat.succ_pos d))
    exact Relation.TransGen.head (by simpa [Nat.add_assoc] using hf (i + d + 1)) hprev

variable [PartialOrder P] [PartialOrder Q]

/-- A subset `M : Set (P × P)` on a poset `P` is a *partial matching* if every `(a, b) ∈ M` is a
covering pair `a ⋖ b` and every element of `P` belongs to at most one pair of `M` (uniqueness of
upper partners, uniqueness of lower partners, and disjointness of lower and upper endpoints). -/
def IsPartialMatching (M : Set (P × P)) : Prop :=
  (∀ ⦃a b : P⦄, (a, b) ∈ M → a ⋖ b) ∧
    (∀ ⦃a b₁ b₂ : P⦄, (a, b₁) ∈ M → (a, b₂) ∈ M → b₁ = b₂) ∧
    (∀ ⦃a₁ a₂ b : P⦄, (a₁, b) ∈ M → (a₂, b) ∈ M → a₁ = a₂) ∧
    (∀ ⦃a b c : P⦄, (a, b) ∈ M → (b, c) ∉ M)

/-- Definitional equation for `Order.IsPartialMatching`. -/
theorem isPartialMatching_def (M : Set (P × P)) :
    IsPartialMatching M =
      ((∀ ⦃a b : P⦄, (a, b) ∈ M → a ⋖ b) ∧
        (∀ ⦃a b₁ b₂ : P⦄, (a, b₁) ∈ M → (a, b₂) ∈ M → b₁ = b₂) ∧
        (∀ ⦃a₁ a₂ b : P⦄, (a₁, b) ∈ M → (a₂, b) ∈ M → a₁ = a₂) ∧
        (∀ ⦃a b c : P⦄, (a, b) ∈ M → (b, c) ∉ M)) := by rfl

/-- Unfolding characterization of `Order.IsPartialMatching`. -/
@[grind =]
theorem isPartialMatching_iff {M : Set (P × P)} :
    IsPartialMatching M ↔
      (∀ ⦃a b : P⦄, (a, b) ∈ M → a ⋖ b) ∧
        (∀ ⦃a b₁ b₂ : P⦄, (a, b₁) ∈ M → (a, b₂) ∈ M → b₁ = b₂) ∧
        (∀ ⦃a₁ a₂ b : P⦄, (a₁, b) ∈ M → (a₂, b) ∈ M → a₁ = a₂) ∧
        (∀ ⦃a b c : P⦄, (a, b) ∈ M → (b, c) ∉ M) := Iff.rfl

/-- Characterization of `Order.IsPartialMatching` via disjointness of `Prod.fst '' M` and
`Prod.snd '' M`. -/
theorem isPartialMatching_iff_disjoint {M : Set (P × P)} :
    IsPartialMatching M ↔
      (∀ ⦃a b : P⦄, (a, b) ∈ M → a ⋖ b) ∧
        (∀ ⦃a b₁ b₂ : P⦄, (a, b₁) ∈ M → (a, b₂) ∈ M → b₁ = b₂) ∧
        (∀ ⦃a₁ a₂ b : P⦄, (a₁, b) ∈ M → (a₂, b) ∈ M → a₁ = a₂) ∧
        Disjoint (Prod.fst '' M) (Prod.snd '' M) := by
  rw [isPartialMatching_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Set.disjoint_left]
  exact ⟨fun h _ ⟨⟨_, _⟩, hxc, rfl⟩ ⟨⟨_, _⟩, hab, rfl⟩ ↦ h hab hxc,
    fun h a b c hab hbc ↦ h ⟨(b, c), hbc, rfl⟩ ⟨(a, b), hab, rfl⟩⟩

/-- The empty set is a partial matching on any poset. -/
@[simp]
theorem isPartialMatching_empty : IsPartialMatching (∅ : Set (P × P)) :=
  ⟨fun _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩

/-- Any subset of a partial matching is a partial matching. -/
theorem IsPartialMatching.mono {M₁ M₂ : Set (P × P)} (h : IsPartialMatching M₂) (hsub : M₁ ⊆ M₂) :
    IsPartialMatching M₁ :=
  ⟨fun _ _ hm ↦ h.1 (hsub hm),
    fun _ _ _ hm₁ hm₂ ↦ h.2.1 (hsub hm₁) (hsub hm₂),
    fun _ _ _ hm₁ hm₂ ↦ h.2.2.1 (hsub hm₁) (hsub hm₂),
    fun _ _ _ hm₁ hm₂ ↦ h.2.2.2 (hsub hm₁) (hsub hm₂)⟩

/-- Every pair `(a, b)` in a partial matching satisfies `a ⋖ b`. -/
theorem IsPartialMatching.covBy {M : Set (P × P)} (hM : IsPartialMatching M) {a b : P}
    (h : (a, b) ∈ M) : a ⋖ b := hM.1 h

/-- Every pair `(a, b)` in a partial matching satisfies `a < b`. -/
theorem IsPartialMatching.lt {M : Set (P × P)} (hM : IsPartialMatching M) {a b : P}
    (h : (a, b) ∈ M) : a < b := (hM.covBy h).lt

/-- Every pair `(a, b)` in a partial matching satisfies `a ≤ b`. -/
theorem IsPartialMatching.le {M : Set (P × P)} (hM : IsPartialMatching M) {a b : P}
    (h : (a, b) ∈ M) : a ≤ b := (hM.lt h).le

/-- Every pair `(a, b)` in a partial matching has distinct coordinates `a ≠ b`. -/
theorem IsPartialMatching.ne {M : Set (P × P)} (hM : IsPartialMatching M) {a b : P}
    (h : (a, b) ∈ M) : a ≠ b := (hM.lt h).ne

/-- Uniqueness of upper partners in a partial matching. -/
theorem IsPartialMatching.snd_eq {M : Set (P × P)} (hM : IsPartialMatching M) {a b₁ b₂ : P}
    (h₁ : (a, b₁) ∈ M) (h₂ : (a, b₂) ∈ M) : b₁ = b₂ := hM.2.1 h₁ h₂

/-- Uniqueness of lower partners in a partial matching. -/
theorem IsPartialMatching.fst_eq {M : Set (P × P)} (hM : IsPartialMatching M) {a₁ a₂ b : P}
    (h₁ : (a₁, b) ∈ M) (h₂ : (a₂, b) ∈ M) : a₁ = a₂ := hM.2.2.1 h₁ h₂

/-- An upper element of a pair in a partial matching cannot be a lower element of another pair. -/
theorem IsPartialMatching.notMem_of_mem_left {M : Set (P × P)} (hM : IsPartialMatching M)
    {a b : P} (h : (a, b) ∈ M) (c : P) : (b, c) ∉ M := hM.2.2.2 h

/-- A lower element of a pair in a partial matching cannot be an upper element of another pair. -/
theorem IsPartialMatching.notMem_of_mem_right {M : Set (P × P)} (hM : IsPartialMatching M)
    {a b : P} (h : (a, b) ∈ M) (c : P) : (c, a) ∉ M := fun hca ↦ hM.2.2.2 hca h

/-- The sets of lower and upper elements of a partial matching are disjoint. -/
theorem IsPartialMatching.disjoint_image_fst_snd {M : Set (P × P)} (hM : IsPartialMatching M) :
    Disjoint (Prod.fst '' M) (Prod.snd '' M) :=
  (isPartialMatching_iff_disjoint.mp hM).2.2.2

/-- Single alternating discrete Morse step relation `GradientStep M a' a` between lower matched
elements: there exist upper partners `b, b'` with `(a, b) ∈ M`, `(a', b') ∈ M`, `a ≠ a'`, and
`a ⋖ b'`. -/
def GradientStep (M : Set (P × P)) (a' a : P) : Prop :=
  ∃ b b', (a, b) ∈ M ∧ (a', b') ∈ M ∧ a ≠ a' ∧ a ⋖ b'

/-- Definitional equation for `Order.GradientStep`. -/
theorem gradientStep_def (M : Set (P × P)) (a' a : P) :
    GradientStep M a' a = (∃ b b', (a, b) ∈ M ∧ (a', b') ∈ M ∧ a ≠ a' ∧ a ⋖ b') := by rfl

/-- Unfolding characterization of `Order.GradientStep`. -/
@[grind =]
theorem gradientStep_iff {M : Set (P × P)} {a' a : P} :
    GradientStep M a' a ↔ ∃ b b', (a, b) ∈ M ∧ (a', b') ∈ M ∧ a ≠ a' ∧ a ⋖ b' := Iff.rfl

/-- Every `GradientStep M a' a` has `a' ≠ a`. -/
theorem GradientStep.ne {M : Set (P × P)} {a' a : P} (h : GradientStep M a' a) : a' ≠ a := by
  obtain ⟨_, _, _, _, hne, _⟩ := h
  exact hne.symm

/-- Monotonicity of `Order.GradientStep` in the pair set `M`. -/
theorem GradientStep.mono {M₁ M₂ : Set (P × P)} (hsub : M₁ ⊆ M₂) {a' a : P}
    (h : GradientStep M₁ a' a) : GradientStep M₂ a' a := by
  obtain ⟨b, b', hab, ha'b', hne, hcov⟩ := h
  exact ⟨b, b', hsub hab, hsub ha'b', hne, hcov⟩

/-- A partial matching `M` on `P` is *acyclic* if there is no closed alternating gradient walk
`(x_0, y_0), …, (x_{t-1}, y_{t-1})` in `M` (`t ≥ 2`) satisfying `x_i ≠ x_{i+1}` and
`x_{i+1} ⋖ y_i` modulo `t`. -/
def IsAcyclicMatching (M : Set (P × P)) : Prop :=
  IsPartialMatching M ∧
    ∀ (m : ℕ) (x y : Fin (m + 2) → P),
      (∀ i, (x i, y i) ∈ M) → (∀ i, x i ≠ x (i + 1)) → ¬ ∀ i, x (i + 1) ⋖ y i

/-- Definitional equation for `Order.IsAcyclicMatching`. -/
theorem isAcyclicMatching_def (M : Set (P × P)) :
    IsAcyclicMatching M =
      (IsPartialMatching M ∧
        ∀ (m : ℕ) (x y : Fin (m + 2) → P),
          (∀ i, (x i, y i) ∈ M) → (∀ i, x i ≠ x (i + 1)) → ¬ ∀ i, x (i + 1) ⋖ y i) := by
  rfl

/-- Unfolding characterization of `Order.IsAcyclicMatching`. -/
@[grind =]
theorem isAcyclicMatching_iff {M : Set (P × P)} :
    IsAcyclicMatching M ↔
      IsPartialMatching M ∧
        ∀ (m : ℕ) (x y : Fin (m + 2) → P),
          (∀ i, (x i, y i) ∈ M) → (∀ i, x i ≠ x (i + 1)) → ¬ ∀ i, x (i + 1) ⋖ y i := by
  rfl

/-- Every acyclic matching is a partial matching. -/
theorem IsAcyclicMatching.isPartialMatching {M : Set (P × P)} (h : IsAcyclicMatching M) :
    IsPartialMatching M :=
  h.1

/-- The empty matching on any poset is acyclic. -/
@[simp]
theorem isAcyclicMatching_empty : IsAcyclicMatching (∅ : Set (P × P)) :=
  ⟨isPartialMatching_empty, fun _ _ _ hm _ _ ↦ hm 0⟩

/-- Any subset of an acyclic matching is an acyclic matching. -/
theorem IsAcyclicMatching.mono {M₁ M₂ : Set (P × P)} (h : IsAcyclicMatching M₂) (hsub : M₁ ⊆ M₂) :
    IsAcyclicMatching M₁ :=
  ⟨h.1.mono hsub, fun m x y hm hne hcov ↦ h.2 m x y (fun i ↦ hsub (hm i)) hne hcov⟩

private theorem fin_add_val_succ {t : ℕ} [NeZero t] (i : Fin t) :
    ((i + 1 : Fin t) : ℕ) = ((i : ℕ) + 1) % t := by
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne t)) with h1 | ht
  · have hsub : Subsingleton (Fin t) := by subst h1; infer_instance
    have hi0 : (i : ℕ) = 0 := by omega
    have hnext : ((i + 1 : Fin t) : ℕ) = 0 := by
      have := hsub.elim (i + 1) i; omega
    rw [hnext, hi0, ← h1, Nat.mod_self]
  · rw [Fin.val_add, show ((1 : Fin t) : ℕ) = 1 from Nat.mod_eq_of_lt ht]

private theorem fin_succ_ne_self {m : ℕ} (i : Fin (m + 2)) : i ≠ i + 1 := by
  intro h
  have hval := congrArg Fin.val h
  rw [fin_add_val_succ] at hval
  by_cases hi : (i : ℕ) + 1 < m + 2
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have hi_eq : (i : ℕ) + 1 = m + 2 := by omega
    rw [hi_eq, Nat.mod_self] at hval; omega

/-- Equivalence of `IsAcyclicMatching` with the arbitrary-modulus `Fin t` (`2 ≤ t`)
formulation. -/
theorem isAcyclicMatching_iff_fin {M : Set (P × P)} :
    IsAcyclicMatching M ↔
      IsPartialMatching M ∧
        ∀ (t : ℕ) [NeZero t], 2 ≤ t →
          ∀ (x y : Fin t → P),
            (∀ i, (x i, y i) ∈ M) → (∀ i, x i ≠ x (i + 1)) → ¬ ∀ i, x (i + 1) ⋖ y i := by
  rw [isAcyclicMatching_iff]
  refine and_congr_right fun _ ↦ ⟨fun h t _ ht x y hm hne hcov ↦ ?_,
    fun h m x y hm hne hcov ↦ h (m + 2) (by omega) x y hm hne hcov⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  let e : Fin (m + 2) ≃ Fin (2 + m) := finCongr (Nat.add_comm m 2)
  have he_succ : ∀ i : Fin (m + 2), e (i + 1) = e i + 1 := fun i ↦ by
    apply Fin.ext
    rw [finCongr_apply, Fin.val_cast, fin_add_val_succ, fin_add_val_succ,
      finCongr_apply, Fin.val_cast]
    exact congrArg (((i : ℕ) + 1) % ·) (Nat.add_comm m 2)
  exact h m (x ∘ e) (y ∘ e) (fun i ↦ hm (e i))
    (fun i ↦ by simpa only [Function.comp_apply, he_succ i] using hne (e i))
    (fun i ↦ by simpa only [Function.comp_apply, he_succ i] using hcov (e i))

/-- Equivalence of `IsAcyclicMatching` with the simple-cycle (`Function.Injective x`) formulation:
any closed alternating gradient walk contains a simple closed alternating gradient subwalk. -/
theorem isAcyclicMatching_iff_forall_injective {M : Set (P × P)} :
    IsAcyclicMatching M ↔
      IsPartialMatching M ∧
        ∀ (m : ℕ) (x y : Fin (m + 2) → P),
          Function.Injective x → (∀ i, (x i, y i) ∈ M) → ¬ ∀ i, x (i + 1) ⋖ y i := by
  rw [isAcyclicMatching_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m x y hinj hm hcov ↦
    h m x y hm (fun i hEq ↦ fin_succ_ne_self i (hinj hEq)) hcov, fun h m x y hm hne hcov ↦ ?_⟩
  classical
  have hex : ∃ k : ℕ, ∃ (x' y' : Fin (k + 2) → P),
      (∀ i, (x' i, y' i) ∈ M) ∧ (∀ i, x' i ≠ x' (i + 1)) ∧ (∀ i, x' (i + 1) ⋖ y' i) :=
    ⟨m, x, y, hm, hne, hcov⟩
  let k₀ := Nat.find hex
  obtain ⟨x₀, y₀, hm₀, hne₀, hcov₀⟩ := Nat.find_spec hex
  suffices hinj : Function.Injective x₀ from h k₀ x₀ y₀ hinj hm₀ hcov₀
  by_contra hnot
  rw [Function.not_injective_iff] at hnot
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
  wlog hij : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  have hdiff_gt1 : 1 < (j : ℕ) - (i : ℕ) := by
    by_contra hle
    have hji1 : (j : ℕ) = (i : ℕ) + 1 := by omega
    have hj_succ : j = i + 1 :=
      Fin.ext (by rw [fin_add_val_succ, ← hji1, Nat.mod_eq_of_lt j.isLt])
    exact hne₀ i (hj_succ ▸ hij_eq)
  let c := (j : ℕ) - (i : ℕ) - 2
  have hc_add : c + 2 = (j : ℕ) - (i : ℕ) := by omega
  have hc_lt : c < k₀ := by have := j.isLt; omega
  let idx : Fin (c + 2) → Fin (k₀ + 2) := fun r ↦
    ⟨(i : ℕ) + (r : ℕ), by have := r.isLt; have := j.isLt; omega⟩
  let x₁ : Fin (c + 2) → P := fun r ↦ x₀ (idx r)
  let y₁ : Fin (c + 2) → P := fun r ↦ y₀ (idx r)
  have hstep₁ : ∀ r : Fin (c + 2), x₁ (r + 1) = x₀ (idx r + 1) := by
    intro r
    have hr_bound := r.isLt
    have hj_bound := j.isLt
    have hidx_val : (idx r : ℕ) = (i : ℕ) + (r : ℕ) := rfl
    by_cases hr : (r : ℕ) + 1 < c + 2
    · have hval : ((r + 1 : Fin (c + 2)) : ℕ) = (r : ℕ) + 1 := by
        rw [fin_add_val_succ, Nat.mod_eq_of_lt hr]
      have hlt₀ : (idx r : ℕ) + 1 < k₀ + 2 := by rw [hidx_val]; omega
      have hval₀ : ((idx r + 1 : Fin (k₀ + 2)) : ℕ) = (i : ℕ) + ((r : ℕ) + 1) := by
        rw [fin_add_val_succ, Nat.mod_eq_of_lt hlt₀, hidx_val, Nat.add_assoc]
      exact congrArg x₀ (Fin.ext (by simp [idx, hval, hval₀]))
    · have hr_eq : (r : ℕ) + 1 = c + 2 := by omega
      have hval : ((r + 1 : Fin (c + 2)) : ℕ) = 0 := by
        rw [fin_add_val_succ, hr_eq, Nat.mod_self]
      have hnext : idx r + 1 = j :=
        Fin.ext (by rw [fin_add_val_succ, hidx_val, show (i : ℕ) + (r : ℕ) + 1 = (j : ℕ) by omega,
          Nat.mod_eq_of_lt hj_bound])
      have hr0 : (r + 1 : Fin (c + 2)) = 0 := Fin.ext hval
      simp only [x₁, idx, hr0, Fin.val_zero, Nat.add_zero, hnext]
      exact hij_eq
  exact Nat.find_min hex hc_lt ⟨x₁, y₁, fun r ↦ hm₀ _,
    fun r ↦ by rw [hstep₁ r]; exact hne₀ _,
    fun r ↦ by rw [hstep₁ r]; exact hcov₀ _⟩

/-- Equivalence of `IsAcyclicMatching` with irreflexivity of `Relation.TransGen (GradientStep M)`:
a partial matching is acyclic iff the alternating gradient step relation admits no nonempty
directed cycle. -/
theorem isAcyclicMatching_iff_irrefl_transGen {M : Set (P × P)} :
    IsAcyclicMatching M ↔
      IsPartialMatching M ∧ ∀ a : P, ¬ Relation.TransGen (GradientStep M) a a := by
  rw [isAcyclicMatching_iff]
  refine and_congr_right fun hM ↦ ⟨fun hacyc a hcycle ↦ ?_, fun hirr m x y hm hne hcov ↦ ?_⟩
  · obtain ⟨k, f, hf0, hflast, hrel⟩ := transGen_to_fin_walk hcycle
    rcases k with _ | m
    · have h0 := hrel 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hf0] at h0
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, hflast] at h0
      exact h0.ne rfl
    · let x : Fin (m + 2) → P := fun i ↦ f i.castSucc
      have hstep : ∀ i : Fin (m + 2), GradientStep M (x i) (x (i + 1)) := fun i ↦ by
        have hi_lt := i.isLt
        by_cases hi : (i : ℕ) + 1 < m + 2
        · let j : Fin (m + 2) := ⟨i.val, hi_lt⟩
          have hsucc : i + 1 = ⟨(i : ℕ) + 1, hi⟩ :=
            Fin.ext (by rw [fin_add_val_succ, Nat.mod_eq_of_lt hi])
          rw [hsucc]
          exact hrel j
        · have hi_eq : (i : ℕ) = m + 1 := by omega
          have hi_last : i = Fin.last (m + 1) := Fin.ext hi_eq
          have hnext : i + 1 = 0 := Fin.ext <| by
            rw [fin_add_val_succ, show (i : ℕ) + 1 = m + 2 by omega, Nat.mod_self]; rfl
          rw [hnext, hi_last]
          have hl := hrel (Fin.last (m + 1))
          simpa only [x, Fin.succ_last, hflast, Fin.castSucc_zero, hf0] using hl
      have hex : ∀ i : Fin (m + 2), ∃ b, (x i, b) ∈ M ∧ x (i + 1) ⋖ b := fun i ↦ by
        obtain ⟨_, b', _, hxb', _, hcov⟩ := hstep i
        exact ⟨b', hxb', hcov⟩
      let y : Fin (m + 2) → P := fun i ↦ Classical.choose (hex i)
      exact hacyc m x y (fun i ↦ (Classical.choose_spec (hex i)).1)
        (fun i ↦ (hstep i).ne) (fun i ↦ (Classical.choose_spec (hex i)).2)
  · have hstep : ∀ i : Fin (m + 2), GradientStep M (x i) (x (i + 1)) := fun i ↦
      ⟨y (i + 1), y i, hm (i + 1), hm i, (hne i).symm, hcov i⟩
    have hwalk : ∀ n : ℕ,
        Relation.TransGen (GradientStep M) (x 0) (x (Fin.ofNat (m + 2) (n + 1))) := by
      intro n
      induction n with
      | zero =>
        have h1 : Fin.ofNat (m + 2) 1 = (0 : Fin (m + 2)) + 1 :=
          Fin.ext (by rw [Fin.val_ofNat, fin_add_val_succ, Fin.val_zero, Nat.zero_add])
        rw [h1]
        exact .single (hstep 0)
      | succ n ih =>
        have hcast : Fin.ofNat (m + 2) (n + 1 + 1) = Fin.ofNat (m + 2) (n + 1) + 1 :=
          Fin.ext (by rw [Fin.val_ofNat, fin_add_val_succ, Fin.val_ofNat, Nat.mod_add_mod])
        rw [hcast]
        exact ih.tail (hstep _)
    have hmod : Fin.ofNat (m + 2) (m + 2) = 0 :=
      Fin.ext (by rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_self])
    exact hirr (x 0) (hmod ▸ hwalk (m + 1))

/-- An acyclic matching has no nonempty directed gradient cycle (`Relation.TransGen`). -/
theorem IsAcyclicMatching.not_transGen_gradientStep_self {M : Set (P × P)}
    (h : IsAcyclicMatching M) (a : P) : ¬ Relation.TransGen (GradientStep M) a a :=
  (isAcyclicMatching_iff_irrefl_transGen.mp h).2 a

/-- On any finite nonempty subset `S : Set P`, an acyclic matching admits a `GradientStep`-minimal
element `a ∈ S` (`∀ a' ∈ S, ¬ GradientStep M a' a`). -/
theorem IsAcyclicMatching.exists_min_gradientStep {M : Set (P × P)} (h : IsAcyclicMatching M)
    {S : Set P} (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ a' ∈ S, ¬ GradientStep M a' a := by
  by_contra! hno
  have : Nonempty S := hne.to_subtype
  have : Finite S := hfin.to_subtype
  let next : S → S := fun x ↦ ⟨Classical.choose (hno x.val x.property),
    (Classical.choose_spec (hno x.val x.property)).1⟩
  have hnext : ∀ x : S, GradientStep M (next x).val x.val :=
    fun x ↦ (Classical.choose_spec (hno x.val x.property)).2
  let seq : ℕ → S := fun n ↦ next^[n] (Classical.arbitrary S)
  have hseq : ∀ n, GradientStep M (seq (n + 1)).val (seq n).val := fun n ↦ by
    simpa only [seq, Function.iterate_succ_apply'] using hnext (seq n)
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  have hcyc : Relation.TransGen (GradientStep M) (seq j).val (seq i).val :=
    transGen_of_descending_segment (fun n ↦ (seq n).val) hseq hij
  rw [← hij_eq] at hcyc
  exact h.not_transGen_gradientStep_self (seq i).val hcyc

/-- On a finite poset, the gradient step relation of an acyclic matching is well-founded. -/
theorem IsAcyclicMatching.wellFounded_gradientStep [Finite P] {M : Set (P × P)}
    (h : IsAcyclicMatching M) : WellFounded (GradientStep M) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hne
  exact h.exists_min_gradientStep (Set.toFinite S) hne

/-- On a finite poset, `IsAcyclicMatching M` holds iff `IsPartialMatching M` and `GradientStep M`
is well-founded. -/
theorem isAcyclicMatching_iff_wellFounded [Finite P] {M : Set (P × P)} :
    IsAcyclicMatching M ↔ IsPartialMatching M ∧ WellFounded (GradientStep M) := by
  rw [isAcyclicMatching_iff_irrefl_transGen]
  refine and_congr_right fun hM ↦ ⟨fun hirr ↦
    (isAcyclicMatching_iff_irrefl_transGen.mpr ⟨hM, hirr⟩).wellFounded_gradientStep,
    fun hwf a hcyc ↦ Acc.recOn (hwf.transGen.apply a) (fun _ _ ih h' ↦ ih _ h' h') hcyc⟩

/-- On a finite poset, `IsAcyclicMatching M` holds iff `IsPartialMatching M` and
`Relation.TransGen (GradientStep M)` is well-founded. -/
theorem isAcyclicMatching_iff_wellFounded_transGen [Finite P] {M : Set (P × P)} :
    IsAcyclicMatching M ↔
      IsPartialMatching M ∧ WellFounded (Relation.TransGen (GradientStep M)) :=
  isAcyclicMatching_iff_wellFounded.trans <| and_congr_right fun _ ↦
    ⟨WellFounded.transGen, fun h ↦ Subrelation.wf Relation.TransGen.single h⟩

/-- Pulling back a partial matching along an injective map that reflects covering relations
(`(f a, f b) ∈ M → a ⋖ b`) produces a partial matching. -/
theorem IsPartialMatching.comap {M : Set (Q × Q)} (hM : IsPartialMatching M) {f : P → Q}
    (hinj : Function.Injective f) (hcov : ∀ ⦃a b : P⦄, (f a, f b) ∈ M → a ⋖ b) :
    IsPartialMatching {p : P × P | (f p.1, f p.2) ∈ M} :=
  ⟨fun _ _ hm ↦ hcov hm,
    fun _ _ _ hm₁ hm₂ ↦ hinj (hM.snd_eq hm₁ hm₂),
    fun _ _ _ hm₁ hm₂ ↦ hinj (hM.fst_eq hm₁ hm₂),
    fun _ _ c hm₁ hm₂ ↦ hM.notMem_of_mem_left hm₁ (f c) hm₂⟩

/-- Pulling back an acyclic matching along an injective map that preserves and reflects covering
relations on matched pairs produces an acyclic matching. -/
theorem IsAcyclicMatching.comap {M : Set (Q × Q)} (hM : IsAcyclicMatching M) {f : P → Q}
    (hinj : Function.Injective f) (hcov_back : ∀ ⦃a b : P⦄, (f a, f b) ∈ M → a ⋖ b)
    (hcov_fwd : ∀ ⦃a b : P⦄, a ⋖ b → f a ⋖ f b) :
    IsAcyclicMatching {p : P × P | (f p.1, f p.2) ∈ M} :=
  ⟨hM.1.comap hinj hcov_back, fun m x y hm hne hcov ↦
    hM.2 m (f ∘ x) (f ∘ y) hm (fun i hEq ↦ hne i (hinj hEq)) (fun i ↦ hcov_fwd (hcov i))⟩

end PosetMatching

end Order

/-! ### 2. Augmented Face Posets and the Greedy Linear-Order Acyclic Matching -/

namespace PreAbstractSimplicialComplex

section AugmentedFacePoset

variable {ι : Type u}

private lemma finset_covBy_iff_insert [DecidableEq ι] {σ τ : Finset ι} :
    σ ⋖ τ ↔ ∃ v ∉ σ, τ = insert v σ := by
  constructor
  · intro h
    obtain ⟨v, hvτ, hvσ⟩ := Finset.exists_of_ssubset h.lt
    refine ⟨v, hvσ, ?_⟩
    by_contra hne
    have hlt₁ : σ ⊂ insert v σ := Finset.ssubset_insert hvσ
    have hsub : insert v σ ⊆ τ := Finset.insert_subset_iff.mpr ⟨hvτ, h.lt.subset⟩
    exact h.2 hlt₁ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
  · rintro ⟨v, hvσ, rfl⟩
    refine ⟨Finset.ssubset_insert hvσ, fun ω hσω hωv ↦ ?_⟩
    obtain ⟨u, huω, huσ⟩ := Finset.exists_of_ssubset hσω
    have huv : u = v := (Finset.mem_insert.mp (hωv.subset huω)).resolve_right huσ
    exact hωv.not_subset (Finset.insert_subset_iff.mpr ⟨huv ▸ huω, hσω.subset⟩)

/-- The *augmented face poset* `P.AugmentedFace` of a simplicial precomplex `P`, consisting of the
empty set `∅` together with all faces `σ ∈ P`, ordered by inclusion `⊆`. -/
abbrev AugmentedFace (P : PreAbstractSimplicialComplex ι) : Type u :=
  {σ : Finset ι // σ = ∅ ∨ σ ∈ P}

/-- Every nonempty element of `P.AugmentedFace` is a face of `P`. -/
theorem AugmentedFace.mem_of_nonempty {P : PreAbstractSimplicialComplex ι} {x : P.AugmentedFace}
    (hne : x.val.Nonempty) : x.val ∈ P :=
  x.property.resolve_left hne.ne_empty

/-- Covering relation in `P.AugmentedFace` coincides with covering in `Finset ι`. -/
theorem augmentedFace_covBy_iff_finset {P : PreAbstractSimplicialComplex ι}
    {x y : P.AugmentedFace} : x ⋖ y ↔ x.val ⋖ y.val := by
  refine ⟨fun h ↦ ⟨h.lt, fun ω hxω hωy ↦ ?_⟩,
    fun h ↦ ⟨h.lt, fun z hxz hzy ↦ h.2 hxz hzy⟩⟩
  obtain ⟨u, huω, -⟩ := Finset.exists_of_ssubset hxω
  obtain ⟨w, hwy, -⟩ := Finset.exists_of_ssubset h.lt
  have hyP : y.val ∈ P := y.mem_of_nonempty ⟨w, hwy⟩
  have hωP : ω ∈ P := (P.isRelLowerSet_faces hyP).2 hωy.subset ⟨u, huω⟩
  exact h.2 (c := ⟨ω, Or.inr hωP⟩) hxω hωy

/-- Over `[DecidableEq ι]`, `x ⋖ y` in `P.AugmentedFace` holds iff `y.1 = insert v x.1` for some
`v ∉ x.1`. -/
theorem augmentedFace_covBy_iff_insert [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {x y : P.AugmentedFace} : x ⋖ y ↔ ∃ v ∉ x.val, y.val = insert v x.val :=
  augmentedFace_covBy_iff_finset.trans finset_covBy_iff_insert

/-- Cardinality characterization of `x ⋖ y` in `P.AugmentedFace`: `x.1 ⊆ y.1` and
`y.1.card = x.1.card + 1`. -/
theorem augmentedFace_covBy_iff_card {P : PreAbstractSimplicialComplex ι}
    {x y : P.AugmentedFace} : x ⋖ y ↔ x.val ⊆ y.val ∧ y.val.card = x.val.card + 1 := by
  classical
  rw [augmentedFace_covBy_iff_insert]
  constructor
  · rintro ⟨v, hvx, hEq⟩
    exact ⟨hEq ▸ Finset.subset_insert v x.val, by rw [hEq, Finset.card_insert_of_notMem hvx]⟩
  · rintro ⟨hsub, hcard⟩
    have hssub : x.val ⊂ y.val := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun hEq ↦ by rw [hEq] at hcard; omega⟩
    obtain ⟨v, hvy, hvx⟩ := Finset.exists_of_ssubset hssub
    refine ⟨v, hvx, (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hvy, hsub⟩) ?_).symm⟩
    rw [Finset.card_insert_of_notMem hvx, hcard]

/-- When `P.faces.Finite`, `P.AugmentedFace` is a finite type. -/
theorem finite_augmentedFace {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite) :
    Finite P.AugmentedFace := by
  have hset : ({σ : Finset ι | σ = ∅ ∨ σ ∈ P}).Finite :=
    (Set.finite_singleton (∅ : Finset ι)).union hP
  exact hset.to_subtype

/-- Inclusion of `Q.AugmentedFace` into `P.AugmentedFace` for `Q ≤ P`. -/
def augmentedFaceInclusion {Q P : PreAbstractSimplicialComplex ι} (hQP : Q ≤ P)
    (x : Q.AugmentedFace) : P.AugmentedFace :=
  ⟨x.val, x.property.imp_right fun h ↦ hQP h⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.augmentedFaceInclusion`. -/
theorem augmentedFaceInclusion_def {Q P : PreAbstractSimplicialComplex ι} (hQP : Q ≤ P)
    (x : Q.AugmentedFace) :
    augmentedFaceInclusion hQP x = ⟨x.val, x.property.imp_right fun h ↦ hQP h⟩ := by
  rfl

/-- Underlying finset of `augmentedFaceInclusion`. -/
@[simp, grind =]
theorem coe_augmentedFaceInclusion {Q P : PreAbstractSimplicialComplex ι} (hQP : Q ≤ P)
    (x : Q.AugmentedFace) : (augmentedFaceInclusion hQP x).val = x.val := by
  rw [augmentedFaceInclusion_def]

/-- `augmentedFaceInclusion` is injective. -/
theorem augmentedFaceInclusion_injective {Q P : PreAbstractSimplicialComplex ι} (hQP : Q ≤ P) :
    Function.Injective (augmentedFaceInclusion hQP) := fun _ _ h ↦
  Subtype.ext <| by simpa only [coe_augmentedFaceInclusion] using congrArg (·.val) h

/-- `augmentedFaceInclusion` preserves and reflects the covering relation `⋖`. -/
theorem augmentedFaceInclusion_covBy_iff {Q P : PreAbstractSimplicialComplex ι} (hQP : Q ≤ P)
    {x y : Q.AugmentedFace} :
    augmentedFaceInclusion hQP x ⋖ augmentedFaceInclusion hQP y ↔ x ⋖ y := by
  rw [augmentedFace_covBy_iff_finset, augmentedFace_covBy_iff_finset,
    coe_augmentedFaceInclusion, coe_augmentedFaceInclusion]

end AugmentedFacePoset

section GreedyFaceMatching

variable {ι : Type u} [LinearOrder ι]

private lemma wellFounded_activeVertexLT_of_finite {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) : WellFounded (fun u v : ι ↦ u ∈ P.vertices ∧ u < v) := by
  have hV : P.vertices.Finite := isFinite_iff_faces_finite.mpr hP
  refine Subrelation.wf (r := InvImage (· < ·) fun v : ι ↦ ({u ∈ P.vertices | u < v}).ncard)
    (fun {u v} huv ↦ ?_) (InvImage.wf _ Nat.lt_wfRel.wf)
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨fun w hw ↦ ⟨hw.1, hw.2.trans huv.2⟩, ?_⟩) (hV.subset fun _ hw ↦ hw.1)
  intro hEq
  have hu : u ∈ {w ∈ P.vertices | w < v} := ⟨huv.1, huv.2⟩
  rw [← hEq] at hu
  exact lt_irrefl u hu.2

/-- The set `T_{< v}` of augmented faces of `P` surviving all greedy matching steps at active
vertices `u < v` (empty when the active-vertex `<`-relation on `P` is not well-founded). -/
def greedyUnmatchedBefore (P : PreAbstractSimplicialComplex ι) (v : ι) : Set P.AugmentedFace :=
  {z | ∃ hwf : WellFounded (fun u w : ι ↦ u ∈ P.vertices ∧ u < w),
    z ∈ hwf.fix (fun u rec ↦ {x : P.AugmentedFace |
      ∀ (w : ι) (hw : w ∈ P.vertices ∧ w < u),
        Order.IsCritical
          {p | w ∈ P.vertices ∧ p.1 ∈ rec w hw ∧ p.2 ∈ rec w hw ∧
            w ∉ p.1.val ∧ p.2.val = insert w p.1.val} x}) v}

/-- Definitional equation for `PreAbstractSimplicialComplex.greedyUnmatchedBefore`. -/
theorem greedyUnmatchedBefore_def (P : PreAbstractSimplicialComplex ι) (v : ι) :
    P.greedyUnmatchedBefore v =
      {z | ∃ hwf : WellFounded (fun u w : ι ↦ u ∈ P.vertices ∧ u < w),
        z ∈ hwf.fix (fun u rec ↦ {x : P.AugmentedFace |
          ∀ (w : ι) (hw : w ∈ P.vertices ∧ w < u),
            Order.IsCritical
              {p | w ∈ P.vertices ∧ p.1 ∈ rec w hw ∧ p.2 ∈ rec w hw ∧
                w ∉ p.1.val ∧ p.2.val = insert w p.1.val} x}) v} := by
  rfl

/-- Pairs `(σ, insert v σ)` matched at step `v` of the iterative greedy linear-order matching on
`P.AugmentedFace`. -/
def greedyStepMatching (P : PreAbstractSimplicialComplex ι) (v : ι) :
    Set (P.AugmentedFace × P.AugmentedFace) :=
  {p | v ∈ P.vertices ∧ p.1 ∈ P.greedyUnmatchedBefore v ∧ p.2 ∈ P.greedyUnmatchedBefore v ∧
    v ∉ p.1.val ∧ p.2.val = insert v p.1.val}

/-- Definitional equation for `PreAbstractSimplicialComplex.greedyStepMatching`. -/
theorem greedyStepMatching_def (P : PreAbstractSimplicialComplex ι) (v : ι) :
    P.greedyStepMatching v =
      {p | v ∈ P.vertices ∧ p.1 ∈ P.greedyUnmatchedBefore v ∧ p.2 ∈ P.greedyUnmatchedBefore v ∧
        v ∉ p.1.val ∧ p.2.val = insert v p.1.val} := by
  rfl

/-- Membership characterization for `P.greedyStepMatching v`. -/
@[simp, grind =]
theorem mem_greedyStepMatching_iff {P : PreAbstractSimplicialComplex ι} {v : ι}
    {x y : P.AugmentedFace} :
    (x, y) ∈ P.greedyStepMatching v ↔
      v ∈ P.vertices ∧ x ∈ P.greedyUnmatchedBefore v ∧ y ∈ P.greedyUnmatchedBefore v ∧
        v ∉ x.val ∧ y.val = insert v x.val := by
  rfl

/-- The iterative greedy linear-order matching on `P.AugmentedFace`, uniting
`P.greedyStepMatching v` across all active vertices `v ∈ P.vertices`. -/
def greedyFaceMatching (P : PreAbstractSimplicialComplex ι) :
    Set (P.AugmentedFace × P.AugmentedFace) :=
  ⋃ v ∈ P.vertices, P.greedyStepMatching v

/-- Definitional equation for `PreAbstractSimplicialComplex.greedyFaceMatching`. -/
theorem greedyFaceMatching_def (P : PreAbstractSimplicialComplex ι) :
    P.greedyFaceMatching = ⋃ v ∈ P.vertices, P.greedyStepMatching v := by
  rfl

/-- Membership characterization of `P.greedyFaceMatching` via step matchings. -/
theorem mem_greedyFaceMatching_iff {P : PreAbstractSimplicialComplex ι}
    {x y : P.AugmentedFace} :
    (x, y) ∈ P.greedyFaceMatching ↔ ∃ v ∈ P.vertices, (x, y) ∈ P.greedyStepMatching v := by
  rw [greedyFaceMatching_def, Set.mem_iUnion₂]
  simp only [exists_prop]

private lemma greedyUnmatchedBefore_eq_empty_of_not_wf {P : PreAbstractSimplicialComplex ι}
    (hnwf : ¬ WellFounded (fun u w : ι ↦ u ∈ P.vertices ∧ u < w)) (v : ι) :
    P.greedyUnmatchedBefore v = ∅ := by
  rw [greedyUnmatchedBefore_def]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hwf, _⟩ ↦ hnwf hwf

private lemma mem_greedyUnmatchedBefore_iff_of_wf {P : PreAbstractSimplicialComplex ι}
    (hwf : WellFounded (fun u w : ι ↦ u ∈ P.vertices ∧ u < w)) {v : ι} {x : P.AugmentedFace} :
    x ∈ P.greedyUnmatchedBefore v ↔
      ∀ u ∈ P.vertices, u < v → Order.IsCritical (P.greedyStepMatching u) x := by
  have heq : ∀ u : ι, P.greedyUnmatchedBefore u =
      hwf.fix (fun a rec ↦ {y : P.AugmentedFace |
        ∀ (w : ι) (hw : w ∈ P.vertices ∧ w < a),
          Order.IsCritical
            {p | w ∈ P.vertices ∧ p.1 ∈ rec w hw ∧ p.2 ∈ rec w hw ∧
              w ∉ p.1.val ∧ p.2.val = insert w p.1.val} y}) u := fun u ↦ by
    ext z
    rw [greedyUnmatchedBefore_def]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hwf, hz⟩⟩
  have hfix : P.greedyUnmatchedBefore v =
      {z : P.AugmentedFace | ∀ (w : ι), w ∈ P.vertices ∧ w < v →
        Order.IsCritical (P.greedyStepMatching w) z} := by
    rw [heq v, WellFounded.fix_eq]
    simp only [← heq, ← greedyStepMatching_def]
  rw [hfix]
  exact ⟨fun h u hu huv ↦ h u ⟨hu, huv⟩, fun h u ⟨hu, huv⟩ ↦ h u hu huv⟩

/-- Exact inductive characterization of `P.greedyUnmatchedBefore v` when `P.faces.Finite`: an
augmented face `x` survives to step `v` iff it is unmatched at every active vertex `u < v`. -/
theorem mem_greedyUnmatchedBefore_iff {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {v : ι} {x : P.AugmentedFace} :
    x ∈ P.greedyUnmatchedBefore v ↔
      ∀ u ∈ P.vertices, u < v → Order.IsCritical (P.greedyStepMatching u) x :=
  mem_greedyUnmatchedBefore_iff_of_wf (wellFounded_activeVertexLT_of_finite hP)

/-- Antotonicity of `P.greedyUnmatchedBefore`: if `u ≤ v`, every augmented face unmatched before
`v` was also unmatched before `u`. -/
theorem greedyUnmatchedBefore_anti {P : PreAbstractSimplicialComplex ι} {u v : ι} (huv : u ≤ v) :
    P.greedyUnmatchedBefore v ⊆ P.greedyUnmatchedBefore u := by
  by_cases hwf : WellFounded (fun a b : ι ↦ a ∈ P.vertices ∧ a < b)
  · intro x hx
    rw [mem_greedyUnmatchedBefore_iff_of_wf hwf] at hx ⊢
    exact fun w hw hwu ↦ hx w hw (hwu.trans_le huv)
  · rw [greedyUnmatchedBefore_eq_empty_of_not_wf hwf v]
    exact Set.empty_subset _

/-- Sufficient combinatorial criterion for `x ∈ P.greedyUnmatchedBefore v`: if `P.faces.Finite`
and for every active `u < v`, `u ∉ x.1` and `insert u x.1 ∉ P`, then `x` survives untouched to
step `v`. -/
theorem mem_greedyUnmatchedBefore_of_forall_lt {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {v : ι} {x : P.AugmentedFace}
    (h : ∀ u ∈ P.vertices, u < v → u ∉ x.val ∧ insert u x.val ∉ P) :
    x ∈ P.greedyUnmatchedBefore v := by
  rw [mem_greedyUnmatchedBefore_iff hP]
  intro u hu huv
  obtain ⟨hux, hins⟩ := h u hu huv
  refine ⟨fun y hy ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨_, _, _, _, hy_eq⟩ := mem_greedyStepMatching_iff.mp hy
    have hyP : y.val ∈ P := y.mem_of_nonempty (hy_eq ▸ Finset.insert_nonempty u x.val)
    exact hins (hy_eq ▸ hyP)
  · obtain ⟨_, _, _, _, hx_eq⟩ := mem_greedyStepMatching_iff.mp hw
    exact hux (hx_eq ▸ Finset.mem_insert_self u w.val)

/-- Direct step-membership criterion: if `P.faces.Finite`, `v ∉ x.1`, `hy : insert v x.1 ∈ P`, and
for every active `u < v` both `u ∉ x.1` and `insert u x.1 ∉ P`, then
`(x, ⟨insert v x.1, Or.inr hy⟩)` is matched at step `v` (and hence lies in
`P.greedyFaceMatching`). -/
theorem mem_greedyStepMatching_of_forall_lt {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {v : ι} {x : P.AugmentedFace} (hvx : v ∉ x.val)
    (hy : insert v x.val ∈ P) (h : ∀ u ∈ P.vertices, u < v → u ∉ x.val ∧ insert u x.val ∉ P) :
    (x, ⟨insert v x.val, Or.inr hy⟩) ∈ P.greedyStepMatching v := by
  have hv : v ∈ P.vertices := mem_vertices_of_mem hy (Finset.mem_insert_self v x.val)
  have hx_mem : x ∈ P.greedyUnmatchedBefore v := mem_greedyUnmatchedBefore_of_forall_lt hP h
  have hy_mem : (⟨insert v x.val, Or.inr hy⟩ : P.AugmentedFace) ∈ P.greedyUnmatchedBefore v := by
    refine mem_greedyUnmatchedBefore_of_forall_lt hP fun u hu huv ↦ ⟨?_, fun hins ↦ ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hux
      · exact lt_irrefl u huv
      · exact (h u hu huv).1 hux
    · exact (h u hu huv).2 ((P.isRelLowerSet_faces hins).2
        (Finset.insert_subset_insert u (Finset.subset_insert v x.val))
        (Finset.insert_nonempty u x.val))
  exact mem_greedyStepMatching_iff.mpr ⟨hv, hx_mem, hy_mem, hvx, rfl⟩

/-- Face-level membership criterion for `P.greedyFaceMatching` when `x` and `insert v x` are
untouched at all active steps `u < v`. -/
theorem mem_greedyFaceMatching_of_forall_lt {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {v : ι} {x : P.AugmentedFace} (hvx : v ∉ x.val)
    (hy : insert v x.val ∈ P) (h : ∀ u ∈ P.vertices, u < v → u ∉ x.val ∧ insert u x.val ∉ P) :
    (x, ⟨insert v x.val, Or.inr hy⟩) ∈ P.greedyFaceMatching :=
  mem_greedyFaceMatching_iff.mpr ⟨v, mem_vertices_of_mem hy (Finset.mem_insert_self v x.val),
    mem_greedyStepMatching_of_forall_lt hP hvx hy h⟩

/-- `P.greedyFaceMatching` is a partial matching on `P.AugmentedFace`. -/
theorem isPartialMatching_greedyFaceMatching (P : PreAbstractSimplicialComplex ι) :
    Order.IsPartialMatching P.greedyFaceMatching := by
  by_cases hwf : WellFounded (fun u w : ι ↦ u ∈ P.vertices ∧ u < w)
  · have hnot_both : ∀ {u v : ι} {z : P.AugmentedFace}, u < v →
        ¬ Order.IsCritical (P.greedyStepMatching u) z →
          Order.IsCritical (P.greedyStepMatching v) z := by
      intro u v z huv hnu
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨_, hz, _, _, _⟩ := mem_greedyStepMatching_iff.mp hy
        have huV : u ∈ P.vertices := by
          rcases Order.not_isCritical_iff.mp hnu with ⟨b, hb⟩ | ⟨a, ha⟩
          · exact (mem_greedyStepMatching_iff.mp hb).1
          · exact (mem_greedyStepMatching_iff.mp ha).1
        exact hnu ((mem_greedyUnmatchedBefore_iff_of_wf hwf).mp hz u huV huv)
      · obtain ⟨_, _, hz, _, _⟩ := mem_greedyStepMatching_iff.mp hx
        have huV : u ∈ P.vertices := by
          rcases Order.not_isCritical_iff.mp hnu with ⟨b, hb⟩ | ⟨a, ha⟩
          · exact (mem_greedyStepMatching_iff.mp hb).1
          · exact (mem_greedyStepMatching_iff.mp ha).1
        exact hnu ((mem_greedyUnmatchedBefore_iff_of_wf hwf).mp hz u huV huv)
    have hstep_eq : ∀ {u v : ι} {z : P.AugmentedFace},
        ¬ Order.IsCritical (P.greedyStepMatching u) z →
        ¬ Order.IsCritical (P.greedyStepMatching v) z → u = v := by
      intro u v z hu hv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact (hv (hnot_both hlt hu)).elim
      · rfl
      · exact (hu (hnot_both hgt hv)).elim
    refine Order.isPartialMatching_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨v, _, hv⟩ := mem_greedyFaceMatching_iff.mp hxy
      obtain ⟨_, _, _, hvx, hy_eq⟩ := mem_greedyStepMatching_iff.mp hv
      exact augmentedFace_covBy_iff_insert.mpr ⟨v, hvx, hy_eq⟩
    · intro x y₁ y₂ h₁ h₂
      obtain ⟨v₁, _, hv₁⟩ := mem_greedyFaceMatching_iff.mp h₁
      obtain ⟨v₂, _, hv₂⟩ := mem_greedyFaceMatching_iff.mp h₂
      have hv_eq : v₁ = v₂ := hstep_eq (Order.not_isCritical_fst_of_mem hv₁)
        (Order.not_isCritical_fst_of_mem hv₂)
      subst hv_eq
      exact Subtype.ext ((mem_greedyStepMatching_iff.mp hv₁).2.2.2.2.trans
        (mem_greedyStepMatching_iff.mp hv₂).2.2.2.2.symm)
    · intro x₁ x₂ y h₁ h₂
      obtain ⟨v₁, _, hv₁⟩ := mem_greedyFaceMatching_iff.mp h₁
      obtain ⟨v₂, _, hv₂⟩ := mem_greedyFaceMatching_iff.mp h₂
      have hv_eq : v₁ = v₂ := hstep_eq (Order.not_isCritical_snd_of_mem hv₁)
        (Order.not_isCritical_snd_of_mem hv₂)
      subst hv_eq
      obtain ⟨_, _, _, hvx₁, hy₁⟩ := mem_greedyStepMatching_iff.mp hv₁
      obtain ⟨_, _, _, hvx₂, hy₂⟩ := mem_greedyStepMatching_iff.mp hv₂
      apply Subtype.ext
      have hins : insert v₁ x₁.val = insert v₁ x₂.val := hy₁.symm.trans hy₂
      have her := congrArg (fun s : Finset ι ↦ s.erase v₁) hins
      simpa only [Finset.erase_insert hvx₁, Finset.erase_insert hvx₂] using her
    · intro x y z hxy hyz
      obtain ⟨v₁, _, hv₁⟩ := mem_greedyFaceMatching_iff.mp hxy
      obtain ⟨v₂, _, hv₂⟩ := mem_greedyFaceMatching_iff.mp hyz
      have hv_eq : v₁ = v₂ := hstep_eq (Order.not_isCritical_snd_of_mem hv₁)
        (Order.not_isCritical_fst_of_mem hv₂)
      subst hv_eq
      have hy_eq := (mem_greedyStepMatching_iff.mp hv₁).2.2.2.2
      have hvy := (mem_greedyStepMatching_iff.mp hv₂).2.2.2.1
      exact hvy (hy_eq ▸ Finset.mem_insert_self v₁ x.val)
  · have hempty : P.greedyFaceMatching = ∅ := by
      ext ⟨x, y⟩
      simp [mem_greedyFaceMatching_iff, mem_greedyStepMatching_iff,
        greedyUnmatchedBefore_eq_empty_of_not_wf hwf]
    rw [hempty]
    exact Order.isPartialMatching_empty

/-- `P.greedyFaceMatching` is an acyclic matching on `P.AugmentedFace`. -/
theorem isAcyclicMatching_greedyFaceMatching (P : PreAbstractSimplicialComplex ι) :
    Order.IsAcyclicMatching P.greedyFaceMatching := by
  refine Order.isAcyclicMatching_iff.mpr ⟨P.isPartialMatching_greedyFaceMatching, ?_⟩
  intro m x y hm hne hcov
  by_cases hwf : WellFounded (fun u w : ι ↦ u ∈ P.vertices ∧ u < w)
  · have hex_v : ∀ i : Fin (m + 2), ∃ v ∈ P.vertices, (x i, y i) ∈ P.greedyStepMatching v :=
      fun i ↦ mem_greedyFaceMatching_iff.mp (hm i)
    let v : Fin (m + 2) → ι := fun i ↦ Classical.choose (hex_v i)
    have hv_mem : ∀ i, v i ∈ P.vertices := fun i ↦ (Classical.choose_spec (hex_v i)).1
    have hv_step : ∀ i, (x i, y i) ∈ P.greedyStepMatching (v i) :=
      fun i ↦ (Classical.choose_spec (hex_v i)).2
    obtain ⟨r₀, -, hr₀_min⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    let vMin := v r₀
    have hvMin_le : ∀ i : Fin (m + 2), vMin ≤ v i := fun i ↦ hr₀_min i (Finset.mem_univ i)
    have hvMin_notMem_r₀ : vMin ∉ (x r₀).val := (mem_greedyStepMatching_iff.mp (hv_step r₀)).2.2.2.1
    have hy_r₀ : (y r₀).val = insert vMin (x r₀).val :=
      (mem_greedyStepMatching_iff.mp (hv_step r₀)).2.2.2.2
    have hvMin_mem_succ : vMin ∈ (x (r₀ + 1)).val := by
      by_contra hnot
      obtain ⟨hsub, hcard⟩ := augmentedFace_covBy_iff_card.mp (hcov r₀)
      have hsub_x : (x (r₀ + 1)).val ⊆ (x r₀).val := fun w hw ↦ by
        have hw_ins : w ∈ insert vMin (x r₀).val := hy_r₀ ▸ hsub hw
        exact (Finset.mem_insert.mp hw_ins).resolve_left (fun hEq ↦ hnot (hEq ▸ hw))
      have hcard_eq : (x (r₀ + 1)).val.card = (x r₀).val.card := by
        rw [hy_r₀, Finset.card_insert_of_notMem hvMin_notMem_r₀] at hcard
        omega
      exact hne r₀ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub_x hcard_eq.ge).symm)
    let idx (k : ℕ) : Fin (m + 2) := ⟨((r₀ : ℕ) + k + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩
    have hidx_succ : ∀ k : ℕ, idx (k + 1) = idx k + 1 := fun k ↦ by
      apply Fin.ext
      rw [Order.fin_add_val_succ]
      dsimp only [idx]
      rw [Nat.mod_add_mod]
      exact congrArg (· % (m + 2)) (by omega)
    have hex_drop : ∀ k : ℕ, vMin ∉ (x (idx k)).val →
        ∃ s : Fin (m + 2), vMin ∈ (x s).val ∧ vMin ∉ (x (s + 1)).val := by
      intro k
      induction k with
      | zero =>
        intro hk0
        have hidx0 : idx 0 = r₀ + 1 := by
          apply Fin.ext
          rw [Order.fin_add_val_succ]
        exact (hk0 (hidx0 ▸ hvMin_mem_succ)).elim
      | succ k ih =>
        intro hk_succ
        by_cases hk : vMin ∈ (x (idx k)).val
        · exact ⟨idx k, hk, hidx_succ k ▸ hk_succ⟩
        · exact ih hk
    have hidx_last : idx (m + 1) = r₀ := by
      apply Fin.ext
      dsimp only [idx]
      have hsum : (r₀ : ℕ) + (m + 1) + 1 = (r₀ : ℕ) + (m + 2) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r₀.isLt]
    obtain ⟨s, hs_in, hs_out⟩ := hex_drop (m + 1) (hidx_last ▸ hvMin_notMem_r₀)
    obtain ⟨_, hxs_unm, hys_unm, hvs_notMem, hys_eq⟩ := mem_greedyStepMatching_iff.mp (hv_step s)
    obtain ⟨_, hxsucc_unm, _, _, _⟩ := mem_greedyStepMatching_iff.mp (hv_step (s + 1))
    have hvMin_lt_vs : vMin < v s := lt_of_le_of_ne (hvMin_le s)
      (fun hEq ↦ hvs_notMem (hEq ▸ hs_in))
    obtain ⟨hsub_s, hcard_s⟩ := augmentedFace_covBy_iff_card.mp (hcov s)
    have hvMin_in_ys : vMin ∈ (y s).val := hys_eq ▸ Finset.mem_insert_of_mem hs_in
    have hys_ins : (y s).val = insert vMin (x (s + 1)).val :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hvMin_in_ys, hsub_s⟩)
        (by rw [Finset.card_insert_of_notMem hs_out, hcard_s])).symm
    have hxsucc_at_min : x (s + 1) ∈ P.greedyUnmatchedBefore vMin :=
      greedyUnmatchedBefore_anti (hvMin_le (s + 1)) hxsucc_unm
    have hys_at_min : y s ∈ P.greedyUnmatchedBefore vMin :=
      greedyUnmatchedBefore_anti hvMin_lt_vs.le hys_unm
    have hmatch_min : (x (s + 1), y s) ∈ P.greedyStepMatching vMin :=
      mem_greedyStepMatching_iff.mpr ⟨hv_mem r₀, hxsucc_at_min, hys_at_min, hs_out, hys_ins⟩
    have hcrit_ys : Order.IsCritical (P.greedyStepMatching vMin) (y s) :=
      (mem_greedyUnmatchedBefore_iff_of_wf hwf).mp hys_unm vMin (hv_mem r₀) hvMin_lt_vs
    exact hcrit_ys.2 (x (s + 1)) hmatch_min
  · have hempty : P.greedyFaceMatching = ∅ := by
      ext ⟨a, b⟩
      simp [mem_greedyFaceMatching_iff, mem_greedyStepMatching_iff,
        greedyUnmatchedBefore_eq_empty_of_not_wf hwf]
    rw [hempty] at hm
    exact hm 0

/-- For the `<`-minimum active vertex `v₀` of a finite precomplex `P`, the pair `(∅, {v₀})` lies
in `P.greedyFaceMatching`. -/
theorem empty_singleton_mem_greedyFaceMatching {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {v₀ : ι} (hv₀ : ({v₀} : Finset ι) ∈ P)
    (hmin : ∀ u ∈ P.vertices, v₀ ≤ u) :
    (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr hv₀⟩) ∈ P.greedyFaceMatching := by
  have hy : insert v₀ (∅ : Finset ι) ∈ P := by simpa only [Finset.insert_empty] using hv₀
  have hm := mem_greedyFaceMatching_of_forall_lt hP (x := ⟨∅, Or.inl rfl⟩)
    (Finset.notMem_empty v₀) hy fun u hu huv ↦ (not_lt_of_ge (hmin u hu) huv).elim
  have hEq : (⟨insert v₀ (∅ : Finset ι), Or.inr hy⟩ : P.AugmentedFace) = ⟨{v₀}, Or.inr hv₀⟩ :=
    Subtype.ext Finset.insert_empty
  rwa [hEq] at hm

/-- **Minimal-cone-vertex upward matching with upper bound** on `PreAbstractSimplicialComplex`: if
`P.faces.Finite`, `σ ∈ P`, and `x : ι` is strictly smaller than every vertex of `σ` with
`insert x σ ∈ P`, then there exists `v ≤ x` strictly smaller than every vertex of `σ` with
`hv : insert v σ ∈ P` and `(⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ P.greedyFaceMatching`. -/
theorem exists_le_mem_greedyFaceMatching_of_lt_insert_mem {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {σ : Finset ι} (hσ : σ ∈ P) {x : ι} (hx_lt : ∀ y ∈ σ, x < y)
    (hx_ins : insert x σ ∈ P) :
    ∃ (v : ι) (hv : insert v σ ∈ P),
      v ≤ x ∧ (∀ y ∈ σ, v < y) ∧
        (⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ P.greedyFaceMatching := by
  have hV : P.vertices.Finite := isFinite_iff_faces_finite.mpr hP
  let S : Set ι := {z ∈ P.vertices | (∀ y ∈ σ, z < y) ∧ insert z σ ∈ P}
  have hS_fin : S.Finite := hV.subset fun _ hz ↦ hz.1
  have hxS : x ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr
    ⟨mem_vertices_of_mem hx_ins (Finset.mem_insert_self x σ), hx_lt, hx_ins⟩
  obtain ⟨v, hvS, hv_min⟩ := Finset.exists_min_image hS_fin.toFinset id ⟨x, hxS⟩
  obtain ⟨_, hv_lt, hv_ins⟩ := hS_fin.mem_toFinset.mp hvS
  have hv_notMem : v ∉ σ := fun hvσ ↦ lt_irrefl v (hv_lt v hvσ)
  refine ⟨v, hv_ins, hv_min x hxS, hv_lt,
    mem_greedyFaceMatching_of_forall_lt hP hv_notMem hv_ins ?_⟩
  intro u hu huv
  have hu_lt : ∀ y ∈ σ, u < y := fun y hy ↦ huv.trans (hv_lt y hy)
  refine ⟨fun huσ ↦ lt_irrefl u (hu_lt u huσ), fun hu_ins ↦ ?_⟩
  have huS : u ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨hu, hu_lt, hu_ins⟩
  exact not_lt_of_ge (hv_min u huS) huv

/-- **Minimal-cone-vertex upward matching** on `PreAbstractSimplicialComplex`: if
`P.faces.Finite`, `σ ∈ P`, and there exists `x : ι` strictly smaller than all vertices of `σ` with
`insert x σ ∈ P`, then `σ` is matched upward in `P.greedyFaceMatching`. -/
theorem exists_mem_greedyFaceMatching_of_exists_lt_insert_mem {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {σ : Finset ι} (hσ : σ ∈ P)
    (hex : ∃ x : ι, (∀ y ∈ σ, x < y) ∧ insert x σ ∈ P) :
    ∃ (v : ι) (hv : insert v σ ∈ P),
      (∀ y ∈ σ, v < y) ∧
        (⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ P.greedyFaceMatching := by
  obtain ⟨x, hx_lt, hx_ins⟩ := hex
  obtain ⟨v, hv, -, hv_lt, hmem⟩ :=
    exists_le_mem_greedyFaceMatching_of_lt_insert_mem hP hσ hx_lt hx_ins
  exact ⟨v, hv, hv_lt, hmem⟩

/-- Non-criticality of `σ ∈ P` in `P.greedyFaceMatching` under a cone vertex `<` all elements of
`σ`. -/
theorem not_isCritical_greedyFaceMatching_of_exists_lt_insert_mem
    {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite) {σ : Finset ι} (hσ : σ ∈ P)
    (hex : ∃ x : ι, (∀ y ∈ σ, x < y) ∧ insert x σ ∈ P) :
    ¬ Order.IsCritical P.greedyFaceMatching ⟨σ, Or.inr hσ⟩ := by
  obtain ⟨v, hv, -, hmem⟩ := exists_mem_greedyFaceMatching_of_exists_lt_insert_mem hP hσ hex
  exact Order.not_isCritical_fst_of_mem hmem

end GreedyFaceMatching

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section GreedyFaceMatching

variable {ι : Type u}

/-- The vertex set of an abstract simplicial complex `K`, equal to `Set.univ` since every
singleton belongs to `K`. -/
def vertices (K : AbstractSimplicialComplex ι) : Set ι :=
  K.toPreAbstractSimplicialComplex.vertices

/-- Definitional equation for `AbstractSimplicialComplex.vertices`. -/
theorem vertices_def (K : AbstractSimplicialComplex ι) :
    K.vertices = K.toPreAbstractSimplicialComplex.vertices := by rfl

/-- Every `v : ι` belongs to `K.vertices`. -/
@[simp]
theorem mem_vertices (K : AbstractSimplicialComplex ι) (v : ι) : v ∈ K.vertices :=
  K.singleton_mem v

/-- For an abstract simplicial complex `K`, `K.vertices = Set.univ`. -/
theorem vertices_eq_univ (K : AbstractSimplicialComplex ι) : K.vertices = Set.univ :=
  Set.eq_univ_of_forall K.mem_vertices

/-- An abstract simplicial complex `K` on `ι` has finitely many faces iff `ι` is finite. -/
theorem faces_finite_iff_finite (K : AbstractSimplicialComplex ι) :
    K.faces.Finite ↔ Finite ι := by
  rw [← K.toPreAbstractSimplicialComplex.isFinite_iff_faces_finite,
    PreAbstractSimplicialComplex.isFinite_def, ← vertices_def, vertices_eq_univ]
  exact Set.finite_univ_iff

/-- The *augmented face poset* `K.AugmentedFace` of an abstract simplicial complex `K`, consisting
of `∅` together with all faces `σ ∈ K`, ordered by `⊆`. -/
abbrev AugmentedFace (K : AbstractSimplicialComplex ι) : Type u :=
  {σ : Finset ι // σ = ∅ ∨ σ ∈ K}

/-- Subtype of *critical faces* of `K` (excluding `∅`) with respect to a matching `M` on
`K.AugmentedFace`. -/
abbrev CriticalFace (K : AbstractSimplicialComplex ι)
    (M : Set (K.AugmentedFace × K.AugmentedFace)) : Type u :=
  {γ : Finset ι // ∃ hγ : γ ∈ K, Order.IsCritical M ⟨γ, Or.inr hγ⟩}

/-- Over `[DecidableEq ι]`, `x ⋖ y` in `K.AugmentedFace` holds iff `y.1 = insert v x.1` for some
`v ∉ x.1`. -/
theorem augmentedFace_covBy_iff_insert [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {x y : K.AugmentedFace} : x ⋖ y ↔ ∃ v ∉ x.val, y.val = insert v x.val :=
  K.toPreAbstractSimplicialComplex.augmentedFace_covBy_iff_insert

/-- Cardinality characterization of `x ⋖ y` in `K.AugmentedFace`. -/
theorem augmentedFace_covBy_iff_card {K : AbstractSimplicialComplex ι}
    {x y : K.AugmentedFace} : x ⋖ y ↔ x.val ⊆ y.val ∧ y.val.card = x.val.card + 1 :=
  K.toPreAbstractSimplicialComplex.augmentedFace_covBy_iff_card

/-- When `K.faces.Finite`, `K.AugmentedFace` is finite. -/
theorem finite_augmentedFace {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    Finite K.AugmentedFace :=
  K.toPreAbstractSimplicialComplex.finite_augmentedFace hK

variable [LinearOrder ι]

/-- Set `T_{< v}` of augmented faces of `K` surviving all greedy matching steps at vertices
`u < v`. -/
def greedyUnmatchedBefore (K : AbstractSimplicialComplex ι) (v : ι) : Set K.AugmentedFace :=
  K.toPreAbstractSimplicialComplex.greedyUnmatchedBefore v

/-- Definitional equation for `AbstractSimplicialComplex.greedyUnmatchedBefore`. -/
theorem greedyUnmatchedBefore_def (K : AbstractSimplicialComplex ι) (v : ι) :
    K.greedyUnmatchedBefore v = K.toPreAbstractSimplicialComplex.greedyUnmatchedBefore v := by
  rfl

/-- Pairs `(σ, insert v σ)` matched at step `v` of `K.greedyFaceMatching`. -/
def greedyStepMatching (K : AbstractSimplicialComplex ι) (v : ι) :
    Set (K.AugmentedFace × K.AugmentedFace) :=
  K.toPreAbstractSimplicialComplex.greedyStepMatching v

/-- Definitional equation for `AbstractSimplicialComplex.greedyStepMatching`. -/
theorem greedyStepMatching_def (K : AbstractSimplicialComplex ι) (v : ι) :
    K.greedyStepMatching v = K.toPreAbstractSimplicialComplex.greedyStepMatching v := by rfl

/-- Membership characterization for `K.greedyStepMatching v`. -/
@[simp, grind =]
theorem mem_greedyStepMatching_iff {K : AbstractSimplicialComplex ι} {v : ι}
    {x y : K.AugmentedFace} :
    (x, y) ∈ K.greedyStepMatching v ↔
      x ∈ K.greedyUnmatchedBefore v ∧ y ∈ K.greedyUnmatchedBefore v ∧
        v ∉ x.val ∧ y.val = insert v x.val := by
  rw [greedyStepMatching_def, greedyUnmatchedBefore_def,
    PreAbstractSimplicialComplex.mem_greedyStepMatching_iff]
  exact and_iff_right (K.singleton_mem v)

/-- The iterative greedy linear-order matching on `K.AugmentedFace`. -/
def greedyFaceMatching (K : AbstractSimplicialComplex ι) :
    Set (K.AugmentedFace × K.AugmentedFace) :=
  K.toPreAbstractSimplicialComplex.greedyFaceMatching

/-- Definitional equation for `AbstractSimplicialComplex.greedyFaceMatching`. -/
theorem greedyFaceMatching_def (K : AbstractSimplicialComplex ι) :
    K.greedyFaceMatching = K.toPreAbstractSimplicialComplex.greedyFaceMatching := by rfl

/-- `K.greedyFaceMatching` equals `⋃ v : ι, K.greedyStepMatching v`. -/
theorem greedyFaceMatching_eq_iUnion (K : AbstractSimplicialComplex ι) :
    K.greedyFaceMatching = ⋃ v : ι, K.greedyStepMatching v := by
  ext ⟨x, y⟩
  rw [greedyFaceMatching_def, PreAbstractSimplicialComplex.mem_greedyFaceMatching_iff,
    Set.mem_iUnion]
  exact ⟨fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, K.singleton_mem v, hv⟩⟩

/-- Membership characterization for `K.greedyFaceMatching`. -/
theorem mem_greedyFaceMatching_iff {K : AbstractSimplicialComplex ι} {x y : K.AugmentedFace} :
    (x, y) ∈ K.greedyFaceMatching ↔ ∃ v : ι, (x, y) ∈ K.greedyStepMatching v := by
  rw [greedyFaceMatching_eq_iUnion, Set.mem_iUnion]

/-- Exact inductive survival characterization of `K.greedyUnmatchedBefore v` when
`K.faces.Finite`: `x ∈ K.greedyUnmatchedBefore v` iff `x` is unmatched at every step `u < v`. -/
theorem mem_greedyUnmatchedBefore_iff {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {v : ι} {x : K.AugmentedFace} :
    x ∈ K.greedyUnmatchedBefore v ↔
      ∀ u < v, Order.IsCritical (K.greedyStepMatching u) x := by
  rw [greedyUnmatchedBefore_def,
    K.toPreAbstractSimplicialComplex.mem_greedyUnmatchedBefore_iff hK]
  exact ⟨fun h u huv ↦ h u (K.singleton_mem u) huv, fun h u _ huv ↦ h u huv⟩

/-- Antotonicity of `K.greedyUnmatchedBefore`. -/
theorem greedyUnmatchedBefore_anti {K : AbstractSimplicialComplex ι} {u v : ι} (huv : u ≤ v) :
    K.greedyUnmatchedBefore v ⊆ K.greedyUnmatchedBefore u :=
  K.toPreAbstractSimplicialComplex.greedyUnmatchedBefore_anti huv

/-- Sufficient combinatorial criterion for `x ∈ K.greedyUnmatchedBefore v`. -/
theorem mem_greedyUnmatchedBefore_of_forall_lt {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {v : ι} {x : K.AugmentedFace}
    (h : ∀ u < v, u ∉ x.val ∧ insert u x.val ∉ K) :
    x ∈ K.greedyUnmatchedBefore v :=
  K.toPreAbstractSimplicialComplex.mem_greedyUnmatchedBefore_of_forall_lt hK
    fun u _ huv ↦ h u huv

/-- Direct step-membership criterion for `(x, ⟨insert v x.1, Or.inr hy⟩) ∈ K.greedyStepMatching v`
when neither `x.1` nor any `insert u x.1` lies in `K` for `u < v`. -/
theorem mem_greedyStepMatching_of_forall_lt {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {v : ι} {x : K.AugmentedFace} (hvx : v ∉ x.val)
    (hy : insert v x.val ∈ K) (h : ∀ u < v, u ∉ x.val ∧ insert u x.val ∉ K) :
    (x, ⟨insert v x.val, Or.inr hy⟩) ∈ K.greedyStepMatching v :=
  K.toPreAbstractSimplicialComplex.mem_greedyStepMatching_of_forall_lt hK hvx hy
    fun u _ huv ↦ h u huv

/-- Direct pair-membership criterion for `(x, ⟨insert v x.1, Or.inr hy⟩) ∈ K.greedyFaceMatching`
when `x` and `insert v x` are untouched before `v`. -/
theorem mem_greedyFaceMatching_of_forall_lt {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {v : ι} {x : K.AugmentedFace} (hvx : v ∉ x.val)
    (hy : insert v x.val ∈ K) (h : ∀ u < v, u ∉ x.val ∧ insert u x.val ∉ K) :
    (x, ⟨insert v x.val, Or.inr hy⟩) ∈ K.greedyFaceMatching :=
  K.toPreAbstractSimplicialComplex.mem_greedyFaceMatching_of_forall_lt hK hvx hy
    fun u _ huv ↦ h u huv

/-- `K.greedyFaceMatching` is a partial matching on `K.AugmentedFace`. -/
theorem isPartialMatching_greedyFaceMatching (K : AbstractSimplicialComplex ι) :
    Order.IsPartialMatching K.greedyFaceMatching :=
  K.toPreAbstractSimplicialComplex.isPartialMatching_greedyFaceMatching

/-- `K.greedyFaceMatching` is an acyclic matching on `K.AugmentedFace`. -/
theorem isAcyclicMatching_greedyFaceMatching (K : AbstractSimplicialComplex ι) :
    Order.IsAcyclicMatching K.greedyFaceMatching :=
  K.toPreAbstractSimplicialComplex.isAcyclicMatching_greedyFaceMatching

/-- For the `<`-minimum vertex `v₀` of `K.vertices` (when `K.faces.Finite`), the pair `(∅, {v₀})`
belongs to `K.greedyFaceMatching`. -/
theorem empty_singleton_mem_greedyFaceMatching {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {v₀ : ι} (hmin : ∀ u ∈ K.vertices, v₀ ≤ u) :
    (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ K.greedyFaceMatching :=
  K.toPreAbstractSimplicialComplex.empty_singleton_mem_greedyFaceMatching hK
    (K.singleton_mem v₀) hmin

/-- When `K.faces.Finite` and `K.vertices.Nonempty`, there exists a `<`-minimum vertex `v₀` of
`K.vertices` paired with `∅` in `K.greedyFaceMatching`; neither `∅` nor `{v₀}` is critical. -/
theorem exists_min_vertex_mem_greedyFaceMatching {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (hne : K.vertices.Nonempty) :
    ∃ v₀ ∈ K.vertices, (∀ u ∈ K.vertices, v₀ ≤ u) ∧
      (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ K.greedyFaceMatching ∧
      ¬ Order.IsCritical K.greedyFaceMatching ⟨∅, Or.inl rfl⟩ ∧
      ¬ Order.IsCritical K.greedyFaceMatching ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩ := by
  have : Finite ι := K.faces_finite_iff_finite.mp hK
  let : Fintype ι := Fintype.ofFinite ι
  have hUniv : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨v, _⟩ := hne
    exact ⟨v, Finset.mem_univ v⟩
  obtain ⟨v₀, -, hv₀_min⟩ := Finset.exists_min_image Finset.univ id hUniv
  have hm : (⟨∅, Or.inl rfl⟩, ⟨{v₀}, Or.inr (K.singleton_mem v₀)⟩) ∈ K.greedyFaceMatching :=
    empty_singleton_mem_greedyFaceMatching hK fun u _ ↦ hv₀_min u (Finset.mem_univ u)
  exact ⟨v₀, K.mem_vertices v₀, fun u _ ↦ hv₀_min u (Finset.mem_univ u), hm,
    Order.not_isCritical_fst_of_mem hm, Order.not_isCritical_snd_of_mem hm⟩

/-- **Minimal-cone-vertex upward matching with upper bound** for `K.greedyFaceMatching`: if
`K.faces.Finite`, `σ ∈ K`, and `x : ι` is strictly smaller than every vertex of `σ` with
`insert x σ ∈ K`, then there exists `v ≤ x` strictly smaller than every vertex of `σ` with
`hv : insert v σ ∈ K` and `(⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ K.greedyFaceMatching`. -/
theorem exists_le_mem_greedyFaceMatching_of_lt_insert_mem {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K) {x : ι} (hx_lt : ∀ y ∈ σ, x < y)
    (hx_ins : insert x σ ∈ K) :
    ∃ (v : ι) (hv : insert v σ ∈ K),
      v ≤ x ∧ (∀ y ∈ σ, v < y) ∧
        (⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ K.greedyFaceMatching :=
  K.toPreAbstractSimplicialComplex.exists_le_mem_greedyFaceMatching_of_lt_insert_mem
    hK hσ hx_lt hx_ins

/-- **Minimal-cone-vertex upward matching** for `K.greedyFaceMatching`: if `K.faces.Finite`,
`σ ∈ K`, and `∃ x : ι, (∀ y ∈ σ, x < y) ∧ insert x σ ∈ K`, then the `<`-least such vertex `v`
satisfies `(⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ K.greedyFaceMatching`. -/
theorem exists_mem_greedyFaceMatching_of_exists_lt_insert_mem {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K)
    (hex : ∃ x : ι, (∀ y ∈ σ, x < y) ∧ insert x σ ∈ K) :
    ∃ (v : ι) (hv : insert v σ ∈ K),
      (∀ y ∈ σ, v < y) ∧
        (⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ K.greedyFaceMatching :=
  K.toPreAbstractSimplicialComplex.exists_mem_greedyFaceMatching_of_exists_lt_insert_mem hK hσ hex

/-- **Minimal-cone-vertex non-criticality criterion**: if `K.faces.Finite`, `σ ∈ K`, and there
exists `x : ι` strictly smaller than every vertex of `σ` with `insert x σ ∈ K`, then `σ` is not
critical in `K.greedyFaceMatching`. -/
theorem not_isCritical_greedyFaceMatching_of_exists_lt_insert_mem
    {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K)
    (hex : ∃ x : ι, (∀ y ∈ σ, x < y) ∧ insert x σ ∈ K) :
    ¬ Order.IsCritical K.greedyFaceMatching ⟨σ, Or.inr hσ⟩ :=
  K.toPreAbstractSimplicialComplex.not_isCritical_greedyFaceMatching_of_exists_lt_insert_mem
    hK hσ hex

end GreedyFaceMatching

/-! ### 3. Benchmark Characterizations on Full Simplices and Simplex Boundaries -/

section Benchmarks

/-- On the full `n`-simplex `(⊤ : AbstractSimplicialComplex (Fin (n + 1)))`, no augmented face
(including `∅`) is critical in `greedyFaceMatching`: every subset avoiding `0` pairs upward with
its union with `{0}`, and every subset containing `0` pairs downward with its erasure at `0`. -/
@[simp]
theorem not_isCritical_greedyFaceMatching_top {n : ℕ}
    (x : (⊤ : AbstractSimplicialComplex (Fin (n + 1))).AugmentedFace) :
    ¬ Order.IsCritical (⊤ : AbstractSimplicialComplex (Fin (n + 1))).greedyFaceMatching x := by
  let K : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
  have hK : K.faces.Finite := (K.faces_finite_iff_finite).mpr inferInstance
  by_cases hx0 : (0 : Fin (n + 1)) ∈ x.val
  · let σ' : Finset (Fin (n + 1)) := x.val.erase 0
    have hσ' : σ' = ∅ ∨ σ' ∈ K :=
      σ'.eq_empty_or_nonempty.imp_right TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    let x' : K.AugmentedFace := ⟨σ', hσ'⟩
    have hx_mem : x.val ∈ K :=
      PreAbstractSimplicialComplex.AugmentedFace.mem_of_nonempty ⟨0, hx0⟩
    have hins : insert 0 x'.val = x.val := Finset.insert_erase hx0
    have hm := mem_greedyFaceMatching_of_forall_lt hK (x := x') (Finset.notMem_erase 0 x.val)
      (hins.symm ▸ hx_mem) fun u hu ↦ (Nat.not_lt_zero u.val hu).elim
    have hx_eq : (⟨insert 0 x'.val, Or.inr (hins.symm ▸ hx_mem)⟩ : K.AugmentedFace) = x :=
      Subtype.ext hins
    rw [hx_eq] at hm
    exact Order.not_isCritical_snd_of_mem hm
  · have hy : insert (0 : Fin (n + 1)) x.val ∈ K :=
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty 0 x.val)
    have hm := mem_greedyFaceMatching_of_forall_lt hK hx0 hy
      fun u hu ↦ (Nat.not_lt_zero u.val hu).elim
    exact Order.not_isCritical_fst_of_mem hm

/-- Equivalence form of `not_isCritical_greedyFaceMatching_top`: no augmented face of
`(⊤ : AbstractSimplicialComplex (Fin (n + 1)))` is critical in `greedyFaceMatching`. -/
theorem isCritical_greedyFaceMatching_top_iff {n : ℕ}
    (x : (⊤ : AbstractSimplicialComplex (Fin (n + 1))).AugmentedFace) :
    Order.IsCritical (⊤ : AbstractSimplicialComplex (Fin (n + 1))).greedyFaceMatching x ↔
      False :=
  iff_false_intro (not_isCritical_greedyFaceMatching_top x)

/-- The critical-face subtype of `(⊤ : AbstractSimplicialComplex (Fin (n + 1)))` under
`greedyFaceMatching` is empty. -/
theorem isEmpty_criticalFace_greedyFaceMatching_top (n : ℕ) :
    IsEmpty ((⊤ : AbstractSimplicialComplex (Fin (n + 1))).CriticalFace
      (⊤ : AbstractSimplicialComplex (Fin (n + 1))).greedyFaceMatching) :=
  ⟨fun c ↦ not_isCritical_greedyFaceMatching_top ⟨c.val, Or.inr c.property.1⟩ c.property.2⟩

/-- The opposite facet `Finset.univ.erase 0` of vertex `0` belongs to
`standardSuccSimplexBoundary n`. -/
theorem erase_zero_mem_standardSuccSimplexBoundary (n : ℕ) :
    (Finset.univ.erase (0 : Fin (n + 2))) ∈ standardSuccSimplexBoundary n := by
  rw [mem_standardSuccSimplexBoundary_iff]
  let u₁ : Fin (n + 2) := ⟨1, by omega⟩
  have hu₁ : u₁ ≠ (0 : Fin (n + 2)) := fun h ↦ by
    have hval := congrArg Fin.val h
    simp [u₁] at hval
  refine ⟨⟨u₁, Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ u₁⟩⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.erase_subset _ _, fun hEq ↦ ?_⟩⟩
  exact Finset.notMem_erase (0 : Fin (n + 2)) Finset.univ (hEq.symm ▸ Finset.mem_univ 0)

/-- On the boundary `standardSuccSimplexBoundary n` of the `(n + 1)`-simplex on `Fin (n + 2)`, an
augmented face `x` is critical in `greedyFaceMatching` iff `x.1 = Finset.univ.erase 0` (the unique
facet avoiding vertex `0`, of cardinality `n + 1` and dimension `n`). -/
@[simp]
theorem isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff {n : ℕ}
    (x : (standardSuccSimplexBoundary n).AugmentedFace) :
    Order.IsCritical (standardSuccSimplexBoundary n).greedyFaceMatching x ↔
      x.val = Finset.univ.erase 0 := by
  let B := standardSuccSimplexBoundary n
  have hB : B.faces.Finite := (B.faces_finite_iff_finite).mpr inferInstance
  constructor
  · intro hcrit
    have hx0 : (0 : Fin (n + 2)) ∉ x.val := by
      intro hx0
      have hxB : x.val ∈ B :=
        PreAbstractSimplicialComplex.AugmentedFace.mem_of_nonempty ⟨0, hx0⟩
      have hx_ssub : x.val ⊂ Finset.univ := (mem_standardSuccSimplexBoundary_iff.mp hxB).2
      let σ' : Finset (Fin (n + 2)) := x.val.erase 0
      have hσ' : σ' = ∅ ∨ σ' ∈ B :=
        σ'.eq_empty_or_nonempty.imp_right fun hne ↦
          mem_standardSuccSimplexBoundary_iff.mpr
            ⟨hne, (Finset.erase_subset 0 x.val).trans_ssubset hx_ssub⟩
      let x' : B.AugmentedFace := ⟨σ', hσ'⟩
      have hins : insert 0 x'.val = x.val := Finset.insert_erase hx0
      have hm := mem_greedyFaceMatching_of_forall_lt hB (x := x') (Finset.notMem_erase 0 x.val)
        (hins.symm ▸ hxB) fun u hu ↦ (Nat.not_lt_zero u.val hu).elim
      have hx_eq : (⟨insert 0 x'.val, Or.inr (hins.symm ▸ hxB)⟩ : B.AugmentedFace) = x :=
        Subtype.ext hins
      rw [hx_eq] at hm
      exact hcrit.2 x' hm
    have hx_sub : x.val ⊆ Finset.univ.erase 0 := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ hx0 (hEq ▸ hw), Finset.mem_univ w⟩
    by_contra hne
    obtain ⟨w, hw_er, hwx⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hx_sub, hne⟩)
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw_er).1
    have hy : insert (0 : Fin (n + 2)) x.val ∈ B := by
      refine mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty 0 x.val,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩⟩
      have hw_ins : w ∈ insert (0 : Fin (n + 2)) x.val := hEq ▸ Finset.mem_univ w
      exact (Finset.mem_insert.mp hw_ins).elim hw0 hwx
    have hm := mem_greedyFaceMatching_of_forall_lt hB hx0 hy
      fun u hu ↦ (Nat.not_lt_zero u.val hu).elim
    exact hcrit.1 _ hm
  · intro hx_eq
    refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨v, hv⟩ := mem_greedyFaceMatching_iff.mp hy
      obtain ⟨_, _, hvx, hy_eq⟩ := mem_greedyStepMatching_iff.mp hv
      have hv0 : v = 0 := by
        by_contra hv0
        exact hvx (hx_eq ▸ Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩)
      subst hv0
      have hy_univ : y.val = Finset.univ := by
        rw [hy_eq, hx_eq, Finset.insert_erase (Finset.mem_univ 0)]
      have hyB : y.val ∈ B := PreAbstractSimplicialComplex.AugmentedFace.mem_of_nonempty
        (hy_univ ▸ ⟨0, Finset.mem_univ 0⟩)
      have hy_ssub := (mem_standardSuccSimplexBoundary_iff.mp hyB).2
      rw [hy_univ] at hy_ssub
      exact lt_irrefl _ hy_ssub
    · obtain ⟨v, hv⟩ := mem_greedyFaceMatching_iff.mp hz
      obtain ⟨hz_unm, _, hvz, hx_ins⟩ := mem_greedyStepMatching_iff.mp hv
      have hv_er : v ∈ Finset.univ.erase (0 : Fin (n + 2)) :=
        hx_eq ▸ hx_ins ▸ Finset.mem_insert_self v z.val
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv_er).1
      have h0v : (0 : Fin (n + 2)) < v := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
      have hz0 : (0 : Fin (n + 2)) ∉ z.val := fun hz0 ↦
        Finset.notMem_erase 0 Finset.univ (hx_eq ▸ hx_ins ▸ Finset.mem_insert_of_mem hz0)
      have hy0 : insert (0 : Fin (n + 2)) z.val ∈ B := by
        refine mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty 0 z.val,
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩⟩
        have hv_ins : v ∈ insert (0 : Fin (n + 2)) z.val := hEq ▸ Finset.mem_univ v
        exact (Finset.mem_insert.mp hv_ins).elim hv0 hvz
      have hm0 := mem_greedyStepMatching_of_forall_lt hB hz0 hy0
        fun u hu ↦ (Nat.not_lt_zero u.val hu).elim
      exact ((mem_greedyUnmatchedBefore_iff hB).mp hz_unm 0 h0v).1 _ hm0

/-- `Finset.univ.erase 0` is the unique critical augmented face of `standardSuccSimplexBoundary n`
under `greedyFaceMatching`, and has cardinality `n + 1`. -/
theorem existsUnique_isCritical_standardSuccSimplexBoundary (n : ℕ) :
    (Finset.univ.erase (0 : Fin (n + 2))).card = n + 1 ∧
      ∃! x : (standardSuccSimplexBoundary n).AugmentedFace,
        Order.IsCritical (standardSuccSimplexBoundary n).greedyFaceMatching x := by
  refine ⟨by simp, ⟨Finset.univ.erase 0, Or.inr (erase_zero_mem_standardSuccSimplexBoundary n)⟩,
    (isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff _).mpr rfl,
    fun y hy ↦ Subtype.ext
      ((isCritical_greedyFaceMatching_standardSuccSimplexBoundary_iff y).mp hy)⟩

end Benchmarks

end AbstractSimplicialComplex
