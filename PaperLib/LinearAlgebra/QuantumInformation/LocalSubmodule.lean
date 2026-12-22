module

public import PaperLib.LinearAlgebra.QuantumInformation.LatticeOperator

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Support-Restricted and Strictly `k`-Local Lattice Operator Submodules

This module develops the support-restricted operator submodules and strictly `k`-local operator
subspaces on periodic `N`-site quantum spin chains `ZMod N`, together with anchored basis-string
decompositions and canonical coordinate projections under standard Lean axioms.

## Main declarations

- `QuantumInformation.supportSubmodule`, `QuantumInformation.supportSubmodule_mono`,
  `QuantumInformation.sum_support_repr`: submodule of multi-site operators whose product-basis
  strings have non-identity support contained in a prescribed subset of sites, with disjoint
  commutation and union product closure laws.
- `QuantumInformation.periodicArc_injOn`, `QuantumInformation.IsStringAt`,
  `QuantumInformation.strictlyLocalSubmodule`, `QuantumInformation.strictlyLocalAtSubmodule`,
  `QuantumInformation.strictlyLocalProj`, `QuantumInformation.localPartAt`: basis strings anchored
  at site `i` of exact span `k`, the corresponding operator submodules, and canonical coordinate
  projections.

## References

* Shunsuke Sengoku, Haruki Watanabe, *Absence of nontrivial local conserved quantities in a
  class of $U(1)$-symmetric spin-1 chains*, arXiv:2608.17548 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace QuantumInformation

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma repr_sum_apply {ι σ τ R β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset β)
    (f : β → Matrix (ι → σ) (ι → σ) R) (α : ι → Option τ) :
    (piKroneckerBasis b).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis b).repr (f x) α := by
  change (FunLike.evalLinearMap R _ α) ((piKroneckerBasis b).repr (∑ x ∈ s, f x)) = _
  rw [map_sum, map_sum]
  rfl

section SupportSubmodule

/-- Submodule of multi-site operators whose nonzero product-basis coordinates with respect to `b`
have non-identity support contained in `s : Finset ι`. -/
noncomputable def supportSubmodule {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset ι) :
    Submodule R (Matrix (ι → σ) (ι → σ) R) where
  carrier := {X | ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → stringSupport α ⊆ s}
  zero_mem' α hnz := by simp at hnz
  add_mem' {X Y} hX hY α hnz := by
    rw [map_add, add_apply] at hnz
    by_cases h : (piKroneckerBasis b).repr X α = 0
    · rw [h, zero_add] at hnz; exact hY α hnz
    · exact hX α h
  smul_mem' c {X} hX α hnz := by
    rw [map_smul, smul_apply, smul_eq_mul] at hnz
    exact hX α (right_ne_zero_of_mul hnz)

@[simp]
theorem mem_supportSubmodule_iff {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset ι)
    (X : Matrix (ι → σ) (ι → σ) R) :
    X ∈ supportSubmodule b s ↔
      ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → stringSupport α ⊆ s := Iff.rfl

/-- `supportSubmodule b` is monotone under inclusion of site subsets. -/
theorem supportSubmodule_mono {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) :
    supportSubmodule b s₁ ≤ supportSubmodule b s₂ :=
  fun _ hX α hnz ↦ (hX α hnz).trans h

/-- Product-basis expansion of any operator belonging to `supportSubmodule b s`. -/
theorem sum_support_repr {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {s : Finset ι}
    {X : Matrix (ι → σ) (ι → σ) R} (hX : X ∈ supportSubmodule b s) :
    (∑ α ∈ Finset.univ.filter (fun α : ι → Option τ ↦ stringSupport α ⊆ s),
        (piKroneckerBasis b).repr X α • piKroneckerBasis b α) = X := by
  conv_rhs => rw [← (piKroneckerBasis b).sum_repr X]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  have h0 : (piKroneckerBasis b).repr X α = 0 := by
    by_contra hnz; exact hnot ⟨Finset.mem_univ α, hX α hnz⟩
  rw [h0, zero_smul]

/-- Any multi-site Kronecker product whose factors outside a duplicate-free list `l` equal `1`
agrees with the ordered matrix product of its single-site lifts along `l`. -/
theorem piKronecker_eq_list_prod_subsystemLift {ι σ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (l : List ι) (hl : l.Nodup) (f : ι → Matrix σ σ R) (hf : ∀ i, i ∉ l → f i = 1) :
    (l.map fun i ↦ Matrix.subsystemLift i (f i)).prod = Matrix.piKronecker f := by
  induction l generalizing f with
  | nil =>
    have hf1 : f = fun _ ↦ 1 := funext fun i ↦ hf i (by simp)
    rw [List.map_nil, List.prod_nil, hf1, Matrix.piKronecker_one]
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨ha_not_mem, htl_nodup⟩
    let g : ι → Matrix σ σ R := Function.update f a 1
    have hg : ∀ i, i ∉ tl → g i = 1 := by
      intro i hi
      by_cases hia : i = a
      · subst hia; simp [g]
      · simp [g, hia, hf i (by simp [hia, hi])]
    have hmap : tl.map (fun i ↦ Matrix.subsystemLift (α := fun _ ↦ σ) i (f i)) =
        tl.map (fun i ↦ Matrix.subsystemLift (α := fun _ ↦ σ) i (g i)) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha_not_mem (h ▸ hi)
      simp [g, hia]
    rw [List.map_cons, List.prod_cons, hmap, ih htl_nodup g hg,
      subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul]
    congr 1; funext i
    by_cases hia : i = a
    · subst hia; simp [g]
    · simp [g, hia]

/-- A single-site lift at site `i` belongs to `supportSubmodule b {i}` whenever
`b none = 1`. -/
theorem subsystemLift_mem_supportSubmodule {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    (i : ι) (A : Matrix σ σ R) :
    Matrix.subsystemLift i A ∈ supportSubmodule b {i} := by
  classical
  intro α hnz j hj
  rw [Finset.mem_singleton]
  by_contra hji
  rw [subsystemLift_eq_piKronecker_update, piKroneckerBasis_repr_piKronecker] at hnz
  apply hnz
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Function.update_of_ne hji, ← hb_one, Module.Basis.repr_self]
  exact Finsupp.single_eq_of_ne ((mem_stringSupport_iff α j).mp hj)

/-- Operators supported on disjoint subsets of sites commute. -/
theorem commute_of_mem_supportSubmodule_disjoint {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    {X Y : Matrix (ι → σ) (ι → σ) R}
    (hX : X ∈ supportSubmodule b s₁) (hY : Y ∈ supportSubmodule b s₂) :
    Commute X Y := by
  rw [← sum_support_repr b hX, ← sum_support_repr b hY]
  refine Commute.sum_left _ _ _ fun α hα ↦ Commute.sum_right _ _ _ fun β hβ ↦ ?_
  rw [Finset.mem_filter] at hα hβ
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  rw [Commute, SemiconjBy, piKroneckerBasis_apply, piKroneckerBasis_apply,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext i
  by_cases hαi : α i = none
  · simp [hαi, hb_one]
  · have hi₂ : i ∉ s₂ := Finset.disjoint_left.mp hdisj (hα.2 ((mem_stringSupport_iff α i).mpr hαi))
    have hβi : β i = none := by
      by_contra hne; exact hi₂ (hβ.2 ((mem_stringSupport_iff β i).mpr hne))
    simp [hβi, hb_one]

/-- The Lie commutator of operators supported on disjoint subsets of sites vanishes. -/
theorem commutator_eq_zero_of_mem_supportSubmodule_disjoint {ι σ τ R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    {X Y : Matrix (ι → σ) (ι → σ) R}
    (hX : X ∈ supportSubmodule b s₁) (hY : Y ∈ supportSubmodule b s₂) :
    ⁅X, Y⁆ = 0 := by
  rw [Ring.lie_def, (commute_of_mem_supportSubmodule_disjoint b hb_one hdisj hX hY).eq, sub_self]

/-- Products of operators supported on `s₁` and `s₂` are supported on `s₁ ∪ s₂`. -/
theorem mul_mem_supportSubmodule_union {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s₁ s₂ : Finset ι} {X Y : Matrix (ι → σ) (ι → σ) R}
    (hX : X ∈ supportSubmodule b s₁) (hY : Y ∈ supportSubmodule b s₂) :
    X * Y ∈ supportSubmodule b (s₁ ∪ s₂) := by
  classical
  rw [← sum_support_repr b hX, ← sum_support_repr b hY, Finset.sum_mul]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun β hβ ↦ ?_
  rw [Finset.mem_filter] at hα hβ
  rw [smul_mul_assoc, mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  intro γ hnz i hi
  by_contra hi_not
  rw [Finset.mem_union, not_or] at hi_not
  have hαi : α i = none := by
    by_contra hne; exact hi_not.1 (hα.2 ((mem_stringSupport_iff α i).mpr hne))
  have hβi : β i = none := by
    by_contra hne; exact hi_not.2 (hβ.2 ((mem_stringSupport_iff β i).mpr hne))
  rw [piKroneckerBasis_apply, piKroneckerBasis_apply, Matrix.piKronecker_mul,
    piKroneckerBasis_repr_piKronecker] at hnz
  apply hnz
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hne : (none : Option τ) ≠ γ i := Ne.symm ((mem_stringSupport_iff γ i).mp hi)
  rw [hαi, hβi, hb_one, mul_one, ← hb_one, Module.Basis.repr_self]
  exact Finsupp.single_eq_of_ne hne.symm

/-- Commutators of operators supported on `s₁` and `s₂` are supported on `s₁ ∪ s₂`. -/
theorem commutator_mem_supportSubmodule_union {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {s₁ s₂ : Finset ι} {X Y : Matrix (ι → σ) (ι → σ) R}
    (hX : X ∈ supportSubmodule b s₁) (hY : Y ∈ supportSubmodule b s₂) :
    ⁅X, Y⁆ ∈ supportSubmodule b (s₁ ∪ s₂) := by
  rw [Ring.lie_def]
  refine Submodule.sub_mem _ (mul_mem_supportSubmodule_union b hb_one hX hY) ?_
  simpa [Finset.union_comm] using mul_mem_supportSubmodule_union b hb_one hY hX

/-- Any operator supported in `periodicArc N i l` has `opLen b X ≤ l`. -/
theorem opLen_le_of_mem_supportSubmodule_periodicArc {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {i : ZMod N} {l : ℕ}
    {X : Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hX : X ∈ supportSubmodule b (periodicArc N i l)) :
    opLen b X ≤ l := by
  rw [opLen_le_iff]
  intro α hnz
  exact (stringLen_le_iff α l).mpr ⟨i, hX α hnz⟩

end SupportSubmodule

section StrictlyLocal

/-- Site offset injectivity along an arc of length `l ≤ N` in `ZMod N`. -/
theorem periodicArc_injOn {N l : ℕ} (hlN : l ≤ N) (i : ZMod N)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < l) (hr₂ : r₂ < l)
    (heq : i + (r₁ : ZMod N) = i + (r₂ : ZMod N)) : r₁ = r₂ := by
  have hcast : (r₁ : ZMod N) = (r₂ : ZMod N) := add_left_cancel heq
  rcases le_total r₁ r₂ with hle | hle
  · have hsub : ((r₂ - r₁ : ℕ) : ZMod N) = 0 := by rw [Nat.cast_sub hle, hcast, sub_self]
    have hdvd := (ZMod.natCast_eq_zero_iff (r₂ - r₁) N).mp hsub
    rcases Nat.eq_zero_or_pos (r₂ - r₁) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd; omega
  · have hsub : ((r₁ - r₂ : ℕ) : ZMod N) = 0 := by rw [Nat.cast_sub hle, hcast, sub_self]
    have hdvd := (ZMod.natCast_eq_zero_iff (r₁ - r₂) N).mp hsub
    rcases Nat.eq_zero_or_pos (r₁ - r₂) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd; omega

/-- Predicate stating that a basis string `α : ZMod N → Option τ` is supported in the arc
`periodicArc N i k` (`1 ≤ k`) and has non-identity entries at both endpoints `i` and
`i + (k - 1)`. -/
def IsStringAt (N : ℕ) [NeZero N] {τ : Type*} (k : ℕ) (i : ZMod N)
    (α : ZMod N → Option τ) : Prop :=
  1 ≤ k ∧ stringSupport α ⊆ periodicArc N i k ∧
    α i ≠ none ∧ α (i + ((k - 1 : ℕ) : ZMod N)) ≠ none

theorem isStringAt_def (N : ℕ) [NeZero N] {τ : Type*} (k : ℕ) (i : ZMod N)
    (α : ZMod N → Option τ) :
    IsStringAt N k i α ↔
      1 ≤ k ∧ stringSupport α ⊆ periodicArc N i k ∧
        α i ≠ none ∧ α (i + ((k - 1 : ℕ) : ZMod N)) ≠ none := Iff.rfl

/-- When `2 * k ≤ N`, any string anchored at `i` of span `k` has exact `stringLen α = k`. -/
theorem IsStringAt.stringLen_eq {N : ℕ} [NeZero N] {τ : Type*} {k : ℕ} {i : ZMod N}
    {α : ZMod N → Option τ} (h : IsStringAt N k i α) (hkN : 2 * k ≤ N) :
    stringLen α = k :=
  (stringLen_eq_and_start_unique_of_two_mul_le h.1 hkN h.2.1 h.2.2.1 h.2.2.2).1

/-- When `2 * k ≤ N`, the starting site `i` of `IsStringAt N k i α` is unique. -/
theorem IsStringAt.eq_of_two_mul_le {N : ℕ} [NeZero N] {τ : Type*} {k : ℕ} {i j : ZMod N}
    {α : ZMod N → Option τ} (hkN : 2 * k ≤ N)
    (hi : IsStringAt N k i α) (hj : IsStringAt N k j α) : i = j :=
  ((stringLen_eq_and_start_unique_of_two_mul_le hi.1 hkN hi.2.1 hi.2.2.1 hi.2.2.2).2
    j k le_rfl hj.2.1).2.symm

/-- For `1 ≤ k` and `2 * k ≤ N`, `stringLen α = k` holds if and only if `IsStringAt N k i α` holds
for some starting site `i : ZMod N`. -/
theorem stringLen_eq_iff_exists_isStringAt {N : ℕ} [NeZero N] {τ : Type*}
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : 2 * k ≤ N) (α : ZMod N → Option τ) :
    stringLen α = k ↔ ∃ i : ZMod N, IsStringAt N k i α := by
  constructor
  · intro hlen
    obtain ⟨i, hsub⟩ := (stringLen_le_iff α k).mp hlen.le
    refine ⟨i, hk1, hsub, ?_, ?_⟩
    · intro hi0
      have hsub' : stringSupport α ⊆ periodicArc N (i + 1) (k - 1) := by
        intro x hx
        obtain ⟨r, hr, hrx⟩ := mem_periodicArc_iff.mp (hsub hx)
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp only [Nat.cast_zero, add_zero] at hrx
          exact absurd (hrx ▸ hi0) ((mem_stringSupport_iff α x).mp hx)
        · refine mem_periodicArc_iff.mpr ⟨r - 1, by omega, ?_⟩
          rw [Nat.cast_sub hrpos]; linear_combination hrx
      have hle : stringLen α ≤ k - 1 := (stringLen_le_iff α (k - 1)).mpr ⟨i + 1, hsub'⟩
      omega
    · intro hr0
      have hsub' : stringSupport α ⊆ periodicArc N i (k - 1) := by
        intro x hx
        obtain ⟨r, hr, hrx⟩ := mem_periodicArc_iff.mp (hsub hx)
        refine mem_periodicArc_iff.mpr ⟨r, ?_, hrx⟩
        by_contra hge
        have hrek : r = k - 1 := by omega
        subst hrek
        exact ((mem_stringSupport_iff α x).mp hx) (hrx ▸ hr0)
      have hle : stringLen α ≤ k - 1 := (stringLen_le_iff α (k - 1)).mpr ⟨i, hsub'⟩
      omega
  · rintro ⟨i, hi⟩
    exact hi.stringLen_eq hkN

/-- Submodule of strictly `k`-local operators, whose nonzero product-basis strings all have exact
support length `k`. -/
noncomputable def strictlyLocalSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) :
    Submodule R (Matrix (ZMod N → σ) (ZMod N → σ) R) where
  carrier := {X | ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → stringLen α = k}
  zero_mem' α hnz := by simp at hnz
  add_mem' {X Y} hX hY α hnz := by
    rw [map_add, add_apply] at hnz
    by_cases h : (piKroneckerBasis b).repr X α = 0
    · rw [h, zero_add] at hnz; exact hY α hnz
    · exact hX α h
  smul_mem' c {X} hX α hnz := by
    rw [map_smul, smul_apply, smul_eq_mul] at hnz
    exact hX α (right_ne_zero_of_mul hnz)

@[simp]
theorem mem_strictlyLocalSubmodule_iff {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    X ∈ strictlyLocalSubmodule b k ↔
      ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → stringLen α = k := Iff.rfl

/-- Submodule of strictly `k`-local operators anchored at site `i : ZMod N`, whose nonzero
product-basis strings satisfy `IsStringAt N k i α`. -/
noncomputable def strictlyLocalAtSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N) :
    Submodule R (Matrix (ZMod N → σ) (ZMod N → σ) R) where
  carrier := {X | ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → IsStringAt N k i α}
  zero_mem' α hnz := by simp at hnz
  add_mem' {X Y} hX hY α hnz := by
    rw [map_add, add_apply] at hnz
    by_cases h : (piKroneckerBasis b).repr X α = 0
    · rw [h, zero_add] at hnz; exact hY α hnz
    · exact hX α h
  smul_mem' c {X} hX α hnz := by
    rw [map_smul, smul_apply, smul_eq_mul] at hnz
    exact hX α (right_ne_zero_of_mul hnz)

@[simp]
theorem mem_strictlyLocalAtSubmodule_iff {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    X ∈ strictlyLocalAtSubmodule b k i ↔
      ∀ α, (piKroneckerBasis b).repr X α ≠ 0 → IsStringAt N k i α := Iff.rfl

/-- Every operator anchored at `i` of span `k` is supported in `periodicArc N i k`. -/
theorem strictlyLocalAtSubmodule_le_supportSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N) :
    strictlyLocalAtSubmodule b k i ≤ supportSubmodule b (periodicArc N i k) :=
  fun _ hX α hnz ↦ (hX α hnz).2.1

/-- Any nearest-neighbor bond operator `bondOp i (i + 1) A B` built from traceless single-site
matrices `A, B` on a ring of length `2 ≤ N` lies in `strictlyLocalAtSubmodule b 2 i`. -/
theorem bondOp_mem_strictlyLocalAtSubmodule_two {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    (hN : 2 ≤ N) (i : ZMod N) {A B : Matrix σ σ 𝕜}
    (hA : A.trace = 0) (hB : B.trace = 0) :
    bondOp i (i + 1) A B ∈ strictlyLocalAtSubmodule b 2 i := by
  classical
  have hne : i ≠ i + 1 := by
    intro heq
    have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using heq)
    omega
  have hbond : bondOp i (i + 1) A B =
      Matrix.piKronecker
        (Function.update (Function.update (fun _ : ZMod N ↦ (1 : Matrix σ σ 𝕜))
          (i + 1) B) i A) := by
    rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul]
    congr 1; funext j
    by_cases hji : j = i
    · subst hji; simp [hne]
    · by_cases hj1 : j = i + 1
      · subst hj1; simp [hne.symm]
      · simp [hji, hj1]
  intro α hnz
  rw [hbond, piKroneckerBasis_repr_piKronecker] at hnz
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro j hj
    rw [mem_periodicArc_iff]
    by_cases hji : j = i
    · exact ⟨0, by omega, by simp [hji]⟩
    · by_cases hj1 : j = i + 1
      · exact ⟨1, by omega, by simp [hj1]⟩
      · exfalso
        apply hnz
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hne_none : (none : Option τ) ≠ α j := Ne.symm ((mem_stringSupport_iff α j).mp hj)
        simp [hji, hj1, ← hb_one, Module.Basis.repr_self, hne_none]
  · intro hαi
    apply hnz
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hαi, repr_none_eq_zero_of_trace_eq_zero b hb_one hb_tr hA]
  · intro hα1
    apply hnz
    refine Finset.prod_eq_zero (Finset.mem_univ (i + 1)) ?_
    have hα1' : α (i + 1) = none := by simpa using hα1
    simp [hne.symm, hα1', repr_none_eq_zero_of_trace_eq_zero b hb_one hb_tr hB]

private noncomputable def basisFilterProj {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (P : (ι → Option τ) → Prop) :
    Matrix (ι → σ) (ι → σ) R →ₗ[R] Matrix (ι → σ) (ι → σ) R where
  toFun X := ∑ α ∈ @Finset.filter _ P (Classical.decPred P) Finset.univ,
    (piKroneckerBasis b).repr X α • piKroneckerBasis b α
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, mul_smul]

private lemma repr_basisFilterProj_of_pos {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (P : (ι → Option τ) → Prop)
    (X : Matrix (ι → σ) (ι → σ) R) {α : ι → Option τ} (hP : P α) :
    (piKroneckerBasis b).repr (basisFilterProj b P X) α = (piKroneckerBasis b).repr X α := by
  classical
  dsimp [basisFilterProj]
  rw [repr_sum_apply, Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hβ.symm,
      smul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hP⟩) hnot

private lemma repr_basisFilterProj_of_neg {ι σ τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (P : (ι → Option τ) → Prop)
    (X : Matrix (ι → σ) (ι → σ) R) {α : ι → Option τ} (hP : ¬ P α) :
    (piKroneckerBasis b).repr (basisFilterProj b P X) α = 0 := by
  classical
  dsimp [basisFilterProj]
  rw [repr_sum_apply]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hne : α ≠ β := fun h ↦ hP (h ▸ (Finset.mem_filter.mp hβ).2)
  rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
    smul_zero]

/-- Linear projection onto `strictlyLocalSubmodule b k` retaining product-basis strings of exact
length `k`. -/
noncomputable def strictlyLocalProj {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) :
    Matrix (ZMod N → σ) (ZMod N → σ) R →ₗ[R] Matrix (ZMod N → σ) (ZMod N → σ) R :=
  basisFilterProj b fun α ↦ stringLen α = k

/-- Linear projection onto `strictlyLocalAtSubmodule b k i` retaining product-basis strings
satisfying `IsStringAt N k i α`. -/
noncomputable def localPartAt {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N) :
    Matrix (ZMod N → σ) (ZMod N → σ) R →ₗ[R] Matrix (ZMod N → σ) (ZMod N → σ) R :=
  basisFilterProj b (IsStringAt N k i)

@[simp]
theorem repr_strictlyLocalProj_of_eq {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) {α : ZMod N → Option τ} (h : stringLen α = k) :
    (piKroneckerBasis b).repr (strictlyLocalProj b k X) α = (piKroneckerBasis b).repr X α :=
  repr_basisFilterProj_of_pos b _ X h

@[simp]
theorem repr_strictlyLocalProj_of_ne {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) {α : ZMod N → Option τ} (h : stringLen α ≠ k) :
    (piKroneckerBasis b).repr (strictlyLocalProj b k X) α = 0 :=
  repr_basisFilterProj_of_neg b _ X h

@[simp]
theorem repr_localPartAt_of_isStringAt {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) {α : ZMod N → Option τ}
    (h : IsStringAt N k i α) :
    (piKroneckerBasis b).repr (localPartAt b k i X) α = (piKroneckerBasis b).repr X α :=
  repr_basisFilterProj_of_pos b _ X h

@[simp]
theorem repr_localPartAt_of_not_isStringAt {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) {α : ZMod N → Option τ}
    (h : ¬ IsStringAt N k i α) :
    (piKroneckerBasis b).repr (localPartAt b k i X) α = 0 :=
  repr_basisFilterProj_of_neg b _ X h

/-- `strictlyLocalProj b k X` always belongs to `strictlyLocalSubmodule b k`. -/
theorem strictlyLocalProj_mem {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    strictlyLocalProj b k X ∈ strictlyLocalSubmodule b k := by
  intro α hnz; by_contra hne; exact hnz (repr_strictlyLocalProj_of_ne b k X hne)

/-- `strictlyLocalProj b k` acts as the identity on `strictlyLocalSubmodule b k`. -/
theorem strictlyLocalProj_eq_self_of_mem {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ}
    {X : Matrix (ZMod N → σ) (ZMod N → σ) R} (hX : X ∈ strictlyLocalSubmodule b k) :
    strictlyLocalProj b k X = X := by
  apply (piKroneckerBasis b).repr.injective
  ext α
  by_cases h : stringLen α = k
  · exact repr_strictlyLocalProj_of_eq b k X h
  · rw [repr_strictlyLocalProj_of_ne b k X h]
    by_contra hnz; exact h (hX α (Ne.symm hnz))

/-- `strictlyLocalProj b k X` vanishes whenever `opLen b X < k`. -/
theorem strictlyLocalProj_eq_zero_of_opLen_lt {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ}
    {X : Matrix (ZMod N → σ) (ZMod N → σ) R} (hX : opLen b X < k) :
    strictlyLocalProj b k X = 0 := by
  apply (piKroneckerBasis b).repr.injective
  ext α
  simp only [map_zero, zero_apply]
  by_cases h : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq b k X h]
    by_contra hnz
    have hle := (opLen_le_iff b X (opLen b X)).mp le_rfl α hnz
    omega
  · exact repr_strictlyLocalProj_of_ne b k X h

/-- `localPartAt b k i X` always belongs to `strictlyLocalAtSubmodule b k i`. -/
theorem localPartAt_mem {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    localPartAt b k i X ∈ strictlyLocalAtSubmodule b k i := by
  intro α hnz; by_contra hnot; exact hnz (repr_localPartAt_of_not_isStringAt b k i X hnot)

/-- `localPartAt b k i X` is supported in `periodicArc N i k`. -/
theorem localPartAt_mem_supportSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (k : ℕ) (i : ZMod N)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    localPartAt b k i X ∈ supportSubmodule b (periodicArc N i k) :=
  strictlyLocalAtSubmodule_le_supportSubmodule b k i (localPartAt_mem b k i X)

/-- When `1 ≤ k` and `2 * k ≤ N`, summing `localPartAt b k i X` over all sites `i : ZMod N`
recovers `strictlyLocalProj b k X`. -/
theorem sum_localPartAt_eq_strictlyLocalProj {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : 2 * k ≤ N) (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    (∑ i : ZMod N, localPartAt b k i X) = strictlyLocalProj b k X := by
  apply (piKroneckerBasis b).repr.injective
  ext α
  rw [repr_sum_apply]
  by_cases hlen : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq b k X hlen]
    obtain ⟨i₀, hi₀⟩ := (stringLen_eq_iff_exists_isStringAt hk1 hkN α).mp hlen
    rw [Finset.sum_eq_single i₀]
    · exact repr_localPartAt_of_isStringAt b k i₀ X hi₀
    · intro i _ hne
      exact repr_localPartAt_of_not_isStringAt b k i X fun hi ↦ hne (hi.eq_of_two_mul_le hkN hi₀)
    · simp
  · rw [repr_strictlyLocalProj_of_ne b k X hlen]
    refine Finset.sum_eq_zero fun i _ ↦ repr_localPartAt_of_not_isStringAt b k i X fun hi ↦ ?_
    exact hlen (hi.stringLen_eq hkN)

/-- When `1 ≤ k` and `2 * k ≤ N`, every strictly `k`-local operator equals the sum of its
anchored parts `localPartAt b k i X`. -/
theorem sum_localPartAt_eq_self {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : 2 * k ≤ N) {X : Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hX : X ∈ strictlyLocalSubmodule b k) :
    (∑ i : ZMod N, localPartAt b k i X) = X := by
  rw [sum_localPartAt_eq_strictlyLocalProj b hk1 hkN X, strictlyLocalProj_eq_self_of_mem b hX]

/-- When `2 * k ≤ N`, a site-indexed sum of operators anchored at site `i` of span `k` is strictly
`k`-local. -/
theorem sum_mem_strictlyLocalSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ} (hkN : 2 * k ≤ N)
    {f : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hf : ∀ i, f i ∈ strictlyLocalAtSubmodule b k i) :
    (∑ i : ZMod N, f i) ∈ strictlyLocalSubmodule b k :=
  Submodule.sum_mem _ fun i _ α hnz ↦ (hf i α hnz).stringLen_eq hkN

/-- When `2 * k ≤ N`, `localPartAt b k i` extracts the `i`-th summand of any site-indexed sum of
operators in `strictlyLocalAtSubmodule b k j`. -/
theorem localPartAt_sum_of_mem_strictlyLocalAtSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ} (hkN : 2 * k ≤ N)
    {f : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hf : ∀ j, f j ∈ strictlyLocalAtSubmodule b k j) (i : ZMod N) :
    localPartAt b k i (∑ j : ZMod N, f j) = f i := by
  apply (piKroneckerBasis b).repr.injective
  ext α
  by_cases hi : IsStringAt N k i α
  · rw [repr_localPartAt_of_isStringAt b k i _ hi, repr_sum_apply, Finset.sum_eq_single i]
    · intro j _ hji; by_contra hnz; exact hji ((hf j α hnz).eq_of_two_mul_le hkN hi)
    · simp
  · rw [repr_localPartAt_of_not_isStringAt b k i _ hi]
    by_contra hnz; exact hi (hf i α (Ne.symm hnz))

/-- A strictly `k`-local operator (`1 ≤ k`, `2 * k ≤ N`) vanishes if and only if all of its
anchored parts `localPartAt b k i X` vanish. -/
theorem eq_zero_iff_forall_localPartAt_eq_zero {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : 2 * k ≤ N) {X : Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hX : X ∈ strictlyLocalSubmodule b k) :
    X = 0 ↔ ∀ i : ZMod N, localPartAt b k i X = 0 := by
  constructor
  · rintro rfl i; simp
  · intro hall
    rw [← sum_localPartAt_eq_self b hk1 hkN hX]
    simp [hall]

/-- Subtracting `strictlyLocalProj b k Q` from an operator `Q` of support length at most `k`
leaves an operator of support length at most `k - 1`. -/
theorem opLen_sub_strictlyLocalProj_le {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ}
    {Q : Matrix (ZMod N → σ) (ZMod N → σ) R} (hQ : opLen b Q ≤ k) :
    opLen b (Q - strictlyLocalProj b k Q) ≤ k - 1 := by
  rw [opLen_le_iff]
  intro α hnz
  rw [map_sub, sub_apply] at hnz
  by_cases h : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq b k Q h, sub_self] at hnz; exact absurd rfl hnz
  · rw [repr_strictlyLocalProj_of_ne b k Q h, sub_zero] at hnz
    have hle := (opLen_le_iff b Q k).mp hQ α hnz
    omega

/-- For `1 ≤ k`, `opLen b Q = k` holds if and only if `opLen b Q ≤ k` and `strictlyLocalProj b k Q`
is nonzero. -/
theorem opLen_eq_iff_le_and_strictlyLocalProj_ne_zero {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k : ℕ} (hk1 : 1 ≤ k)
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    opLen b Q = k ↔ opLen b Q ≤ k ∧ strictlyLocalProj b k Q ≠ 0 := by
  constructor
  · intro heq
    refine ⟨heq.le, fun h0 ↦ ?_⟩
    have hle := opLen_sub_strictlyLocalProj_le b heq.le
    rw [h0, sub_zero, heq] at hle; omega
  · rintro ⟨hle, hne⟩
    refine le_antisymm hle ?_
    have hex : ∃ α, (piKroneckerBasis b).repr (strictlyLocalProj b k Q) α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne ((piKroneckerBasis b).repr.injective (by ext α; simp [hall α]))
    obtain ⟨α, hα⟩ := hex
    by_cases hlen : stringLen α = k
    · rw [repr_strictlyLocalProj_of_eq b k Q hlen] at hα
      by_contra hlt
      have hle' := (opLen_le_iff b Q (opLen b Q)).mp le_rfl α hα
      omega
    · rw [repr_strictlyLocalProj_of_ne b k Q hlen] at hα
      exact absurd rfl hα

end StrictlyLocal

end QuantumInformation

end
