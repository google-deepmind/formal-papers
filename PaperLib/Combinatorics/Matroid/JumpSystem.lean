/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.NatAbs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Integer Jump Systems: Steps, Two-Steps Axiom, Symmetries, and M-Convex Exchange

Foundations of integer jump systems on `ι → ℤ` following Bouchet–Cunningham (1995) and
Brändén (2007), modeled directly as `PaperLib.Combinatorics.IsJumpSystem : Set (ι → ℤ) → Prop`.

## Main declarations

- `PaperLib.Combinatorics.l1NormInt`, `PaperLib.Combinatorics.l1DistInt`,
  `PaperLib.Combinatorics.coordReflect`, `PaperLib.Combinatorics.finsuppToInt`: `ℓ¹` norm and
  metric, coordinate sign reflection, and `Finsupp` embedding into `ι → ℤ`.
- `PaperLib.Combinatorics.stepSet`, `PaperLib.Combinatorics.mem_stepSet_iff`,
  `PaperLib.Combinatorics.mem_stepSet_iff_nat_sub`,
  `PaperLib.Combinatorics.mem_stepSet_iff_exists_single`: elementary steps between integer vectors
  and signed basis-vector characterization.
- `PaperLib.Combinatorics.IsJumpSystem`, `PaperLib.Combinatorics.isJumpSystem_pair_iff`:
  two-steps axiom and exact two-element threshold `IsJumpSystem {α, β} ↔ l1DistInt α β ≤ 2`.
- `PaperLib.Combinatorics.IsJumpSystem.image_add_right`,
  `PaperLib.Combinatorics.IsJumpSystem.image_coordReflect`,
  `PaperLib.Combinatorics.IsJumpSystem.image_neg`,
  `PaperLib.Combinatorics.IsJumpSystem.image_comp_equiv`,
  `PaperLib.Combinatorics.IsJumpSystem.inter_box`,
  `PaperLib.Combinatorics.IsJumpSystem.inter_coord_eq`: symmetry and slicing closures (with `_iff`
  equivalences for symmetries).
- `PaperLib.Combinatorics.IsJumpSystem.exists_two_step_of_const_sum_mod_two`,
  `PaperLib.Combinatorics.IsJumpSystem.exists_sub_add_single_of_const_sum`,
  `PaperLib.Combinatorics.IsJumpSystem.exists_add_sub_single_of_const_sum`,
  `PaperLib.Combinatorics.isJumpSystem_iff_exchange_of_const_sum`: parity forcing and constant-sum
  M-convex exchange equivalence.
- `PaperLib.MvPolynomial.exponentSupportInt`, `PaperLib.MvPolynomial.exponentSupportInt_pair`,
  `PaperLib.MvPolynomial.isJumpSystem_exponentSupportInt_binomial_iff`,
  `PaperLib.MvPolynomial.exchange_of_isJumpSystem_isHomogeneous`: polynomial exponent support
  bridge.
- `PaperLib.Combinatorics.diagPairFin2`, `PaperLib.Combinatorics.gapPairFin2`: sharp witnesses on
  `Fin 2 → ℤ` (`d₁ = 2` vs `d₁ = 3`), with binomial counterparts in `ℤ[X₀, X₁]`.
-/

public section

namespace PaperLib.Combinatorics

/-! ### Integer `ℓ¹` Norm, Coordinate Reflection, Distance, and `Finsupp` Bridge -/

section CoordReflect

variable {ι : Type*}

/-- Reflect (flip the sign of) `x : ι → ℤ` on all coordinates satisfying `p`. -/
def coordReflect (p : ι → Prop) [DecidablePred p] (x : ι → ℤ) : ι → ℤ :=
  fun i ↦ if p i then -x i else x i

/-- Definitional unfolding lemma for `coordReflect`. -/
theorem coordReflect_def (p : ι → Prop) [DecidablePred p] (x : ι → ℤ) :
    coordReflect p x = fun i ↦ if p i then -x i else x i := by rfl

@[simp, grind =] theorem coordReflect_apply (p : ι → Prop) [DecidablePred p] (x : ι → ℤ) (i : ι) :
    coordReflect p x i = if p i then -x i else x i := by rfl

@[simp, grind =] theorem coordReflect_coordReflect (p : ι → Prop) [DecidablePred p] (x : ι → ℤ) :
    coordReflect p (coordReflect p x) = x := by
  funext i; by_cases hp : p i <;> simp [coordReflect, hp]

@[simp, grind =] theorem coordReflect_add (p : ι → Prop) [DecidablePred p] (x y : ι → ℤ) :
    coordReflect p (x + y) = coordReflect p x + coordReflect p y := by
  funext i; by_cases hp : p i <;> simp [coordReflect, hp, add_comm]

@[simp, grind =] theorem coordReflect_sub (p : ι → Prop) [DecidablePred p] (x y : ι → ℤ) :
    coordReflect p (x - y) = coordReflect p x - coordReflect p y := by
  funext i; by_cases hp : p i <;> simp [coordReflect, hp, sub_eq_add_neg, add_comm]

/-- Canonical embedding of finitely supported natural-number vectors into `ι → ℤ`. -/
def finsuppToInt (m : ι →₀ ℕ) : ι → ℤ := fun i ↦ (m i : ℤ)

/-- Definitional unfolding lemma for `finsuppToInt`. -/
theorem finsuppToInt_def (m : ι →₀ ℕ) : finsuppToInt m = fun i ↦ (m i : ℤ) := by rfl

@[simp, grind =] theorem finsuppToInt_apply (m : ι →₀ ℕ) (i : ι) :
    finsuppToInt m i = (m i : ℤ) := by rfl

@[simp, grind =] theorem finsuppToInt_zero : finsuppToInt (0 : ι →₀ ℕ) = 0 := by
  funext i; simp [finsuppToInt]

@[simp, grind =] theorem finsuppToInt_add (m n : ι →₀ ℕ) :
    finsuppToInt (m + n) = finsuppToInt m + finsuppToInt n := by
  funext i; simp [finsuppToInt]

@[simp, grind =] theorem finsuppToInt_single [DecidableEq ι] (i : ι) (k : ℕ) :
    finsuppToInt (Finsupp.single i k) = Pi.single i (k : ℤ) := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [finsuppToInt]
  · simp [finsuppToInt, hji]

/-- The embedding `finsuppToInt` is injective. -/
theorem finsuppToInt_injective : Function.Injective (finsuppToInt (ι := ι)) := fun _ _ h ↦
  Finsupp.ext fun i ↦ Int.ofNat.inj (congr_fun h i)

@[simp, grind =] theorem finsuppToInt_eq_iff {m n : ι →₀ ℕ} :
    finsuppToInt m = finsuppToInt n ↔ m = n := finsuppToInt_injective.eq_iff

end CoordReflect

section NormAndDist

variable {ι κ : Type*} [Fintype ι]

/-- The integer `ℓ¹` norm `‖x‖₁ = ∑ i, |x i|` of a finitely indexed integer vector `x : ι → ℤ`. -/
def l1NormInt (x : ι → ℤ) : ℕ := ∑ i, (x i).natAbs

/-- Definitional unfolding lemma for `l1NormInt`. -/
theorem l1NormInt_def (x : ι → ℤ) : l1NormInt x = ∑ i, (x i).natAbs := by rfl

@[simp, grind =] theorem l1NormInt_zero : l1NormInt (0 : ι → ℤ) = 0 := by simp [l1NormInt]

@[simp, grind =] theorem l1NormInt_neg (x : ι → ℤ) : l1NormInt (-x) = l1NormInt x := by
  simp [l1NormInt]

@[simp, grind =] theorem l1NormInt_eq_zero_iff {x : ι → ℤ} : l1NormInt x = 0 ↔ x = 0 := by
  simp [l1NormInt, funext_iff]

@[simp, grind =] theorem l1NormInt_single [DecidableEq ι] (i : ι) (k : ℤ) :
    l1NormInt (Pi.single i k) = k.natAbs := by
  rw [l1NormInt_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Triangle inequality for `l1NormInt`. -/
theorem l1NormInt_add_le (x y : ι → ℤ) : l1NormInt (x + y) ≤ l1NormInt x + l1NormInt y := by
  rw [l1NormInt_def, l1NormInt_def, l1NormInt_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

@[simp, grind =] theorem l1NormInt_coordReflect (p : ι → Prop) [DecidablePred p] (x : ι → ℤ) :
    l1NormInt (coordReflect p x) = l1NormInt x :=
  Finset.sum_congr rfl fun i _ ↦ by by_cases hp : p i <;> simp [coordReflect, hp]

@[simp, grind =] theorem l1NormInt_comp_equiv [Fintype κ] (e : κ ≃ ι) (x : ι → ℤ) :
    l1NormInt (x ∘ e) = l1NormInt x := by
  simpa [l1NormInt] using Fintype.sum_equiv e (fun k ↦ (x (e k)).natAbs)
    (fun i ↦ (x i).natAbs) fun _ ↦ rfl

/-- On nonnegative exponent vectors `m : ι →₀ ℕ`, `l1NormInt` equals the coordinate sum. -/
theorem l1NormInt_finsuppToInt (m : ι →₀ ℕ) : l1NormInt (finsuppToInt m) = ∑ i, m i := by
  simp [l1NormInt, finsuppToInt]

/-- Unit `ℓ¹`-norm integer vectors are precisely the signed standard basis vectors `±eᵢ`. -/
theorem l1NormInt_eq_one_iff [DecidableEq ι] {σ : ι → ℤ} :
    l1NormInt σ = 1 ↔ ∃ i, σ = Pi.single i 1 ∨ σ = Pi.single i (-1) := by
  constructor
  · intro hσ
    have hne : ∑ i : ι, (σ i).natAbs ≠ 0 := by rw [← l1NormInt_def, hσ]; omega
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨i, _, hi0⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (σ j).natAbs) (Finset.mem_univ i)
    rw [← l1NormInt_def, hσ] at hsplit
    have hrest : ∑ j ∈ Finset.univ.erase i, (σ j).natAbs = 0 := by omega
    have hcases : σ i = 1 ∨ σ i = -1 := by omega
    refine ⟨i, hcases.imp (fun h1 ↦ ?_) (fun h1 ↦ ?_)⟩ <;>
    · funext j
      by_cases hji : j = i
      · subst hji; simpa using h1
      · have hj0 := (Finset.sum_eq_zero_iff.mp hrest) j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        simp [Pi.single_eq_of_ne hji, Int.natAbs_eq_zero.mp hj0]
  · rintro ⟨i, rfl | rfl⟩ <;> simp

/-- The integer `ℓ¹` distance `d₁(α, β) = ‖α - β‖₁` between vectors `α, β : ι → ℤ`. -/
def l1DistInt (α β : ι → ℤ) : ℕ := l1NormInt (α - β)

/-- Definitional unfolding lemma for `l1DistInt`. -/
theorem l1DistInt_def (α β : ι → ℤ) : l1DistInt α β = l1NormInt (α - β) := by rfl

@[simp, grind =] theorem l1DistInt_self (α : ι → ℤ) : l1DistInt α α = 0 := by simp [l1DistInt]

@[simp, grind =] theorem l1DistInt_zero_right (α : ι → ℤ) : l1DistInt α 0 = l1NormInt α := by
  simp [l1DistInt]

@[simp, grind =] theorem l1DistInt_zero_left (α : ι → ℤ) : l1DistInt 0 α = l1NormInt α := by
  simp [l1DistInt]

/-- Symmetry of the integer `ℓ¹` distance. -/
theorem l1DistInt_comm (α β : ι → ℤ) : l1DistInt α β = l1DistInt β α := by
  rw [l1DistInt_def, l1DistInt_def, ← l1NormInt_neg, neg_sub]

@[simp, grind =] theorem l1DistInt_eq_zero_iff {α β : ι → ℤ} : l1DistInt α β = 0 ↔ α = β := by
  rw [l1DistInt_def, l1NormInt_eq_zero_iff, sub_eq_zero]

theorem l1DistInt_pos_iff {α β : ι → ℤ} : 0 < l1DistInt α β ↔ α ≠ β := by
  rw [Nat.pos_iff_ne_zero, ne_eq, l1DistInt_eq_zero_iff]

/-- Triangle inequality for the integer `ℓ¹` distance. -/
theorem l1DistInt_triangle (α β γ : ι → ℤ) :
    l1DistInt α γ ≤ l1DistInt α β + l1DistInt β γ := by
  rw [l1DistInt_def, l1DistInt_def, l1DistInt_def, show α - γ = (α - β) + (β - γ) by abel]
  exact l1NormInt_add_le (α - β) (β - γ)

@[simp, grind =] theorem l1DistInt_add_left (γ α β : ι → ℤ) :
    l1DistInt (γ + α) (γ + β) = l1DistInt α β := by simp [l1DistInt]

@[simp, grind =] theorem l1DistInt_add_right (α β γ : ι → ℤ) :
    l1DistInt (α + γ) (β + γ) = l1DistInt α β := by simp [l1DistInt]

@[simp, grind =] theorem l1DistInt_sub_left (γ α β : ι → ℤ) :
    l1DistInt (γ - α) (γ - β) = l1DistInt α β := by
  rw [l1DistInt_def, show (γ - α) - (γ - β) = -(α - β) by abel, l1NormInt_neg, l1DistInt_def]

@[simp, grind =] theorem l1DistInt_coordReflect (p : ι → Prop) [DecidablePred p] (α β : ι → ℤ) :
    l1DistInt (coordReflect p α) (coordReflect p β) = l1DistInt α β := by
  rw [l1DistInt_def, ← coordReflect_sub, l1NormInt_coordReflect, l1DistInt_def]

@[simp, grind =] theorem l1DistInt_comp_equiv [Fintype κ] (e : κ ≃ ι) (α β : ι → ℤ) :
    l1DistInt (α ∘ e) (β ∘ e) = l1DistInt α β := by
  rw [l1DistInt_def, show (α ∘ e) - (β ∘ e) = (α - β) ∘ e from rfl, l1NormInt_comp_equiv,
    l1DistInt_def]

/-! ### Elementary Steps Between Integer Vectors -/

/-- The set of elementary steps from `α` toward `β`: unit `ℓ¹`-norm vectors `σ` satisfying
`d₁(α + σ, β) + 1 = d₁(α, β)` (additive form avoiding unguarded `ℕ` subtraction at `α = β`). -/
def stepSet (α β : ι → ℤ) : Set (ι → ℤ) :=
  {σ | l1NormInt σ = 1 ∧ l1DistInt (α + σ) β + 1 = l1DistInt α β}

/-- Definitional unfolding lemma for `stepSet`. -/
theorem stepSet_def (α β : ι → ℤ) :
    stepSet α β = {σ | l1NormInt σ = 1 ∧ l1DistInt (α + σ) β + 1 = l1DistInt α β} := by rfl

@[simp, grind =] theorem mem_stepSet_iff {α β σ : ι → ℤ} :
    σ ∈ stepSet α β ↔ l1NormInt σ = 1 ∧ l1DistInt (α + σ) β + 1 = l1DistInt α β := Iff.rfl

/-- Guarded natural-subtraction characterization of `stepSet α β`. -/
theorem mem_stepSet_iff_nat_sub {α β σ : ι → ℤ} :
    σ ∈ stepSet α β ↔ l1NormInt σ = 1 ∧ α ≠ β ∧ l1DistInt (α + σ) β = l1DistInt α β - 1 := by
  rw [mem_stepSet_iff]
  refine ⟨fun ⟨hσ, hd⟩ ↦ ⟨hσ, l1DistInt_pos_iff.mp (by omega), by omega⟩, fun ⟨hσ, hne, hd⟩ ↦ ?_⟩
  have hpos := l1DistInt_pos_iff.mpr hne; exact ⟨hσ, by omega⟩

private theorem l1DistInt_add_single_eq [DecidableEq ι] (α β : ι → ℤ) (i : ι) (c : ℤ) :
    l1DistInt (α + Pi.single i c) β + (α i - β i).natAbs =
      l1DistInt α β + (α i + c - β i).natAbs := by
  let s : ι → ℤ := Pi.single i c
  rw [l1DistInt_def, l1DistInt_def, l1NormInt_def, l1NormInt_def]
  have h1 : ∑ j : ι, (α j + s j - β j).natAbs =
      (α i + c - β i).natAbs + ∑ j ∈ Finset.univ.erase i, (α j - β j).natAbs := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact congrArg₂ (· + ·) (by simp [s]) (Finset.sum_congr rfl fun j hj ↦ by
      simp [s, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)])
  have h2 : ∑ j : ι, (α j - β j).natAbs =
      (α i - β i).natAbs + ∑ j ∈ Finset.univ.erase i, (α j - β j).natAbs :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  change (∑ j : ι, (α j + s j - β j).natAbs) + (α i - β i).natAbs =
    (∑ j : ι, (α j - β j).natAbs) + (α i + c - β i).natAbs
  omega

/-- A positive basis vector `eᵢ` is a step from `α` toward `β` iff `α i < β i`. -/
theorem piSingle_one_mem_stepSet_iff [DecidableEq ι] {α β : ι → ℤ} {i : ι} :
    Pi.single i (1 : ℤ) ∈ stepSet α β ↔ α i < β i := by
  rw [mem_stepSet_iff]; have := l1DistInt_add_single_eq α β i 1
  exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨by simp, by omega⟩⟩

/-- A negative basis vector `-eᵢ` is a step from `α` toward `β` iff `β i < α i`. -/
theorem piSingle_neg_one_mem_stepSet_iff [DecidableEq ι] {α β : ι → ℤ} {i : ι} :
    Pi.single i (-1 : ℤ) ∈ stepSet α β ↔ β i < α i := by
  rw [mem_stepSet_iff]; have := l1DistInt_add_single_eq α β i (-1)
  exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨by simp, by omega⟩⟩

/-- Explicit characterization of elementary steps as signed standard basis vectors `±eᵢ`. -/
theorem mem_stepSet_iff_exists_single [DecidableEq ι] {α β σ : ι → ℤ} :
    σ ∈ stepSet α β ↔
      ∃ i, (α i < β i ∧ σ = Pi.single i 1) ∨ (β i < α i ∧ σ = Pi.single i (-1)) := by
  constructor
  · intro hσ
    rcases l1NormInt_eq_one_iff.mp (mem_stepSet_iff.mp hσ).1 with ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inl ⟨piSingle_one_mem_stepSet_iff.mp hσ, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨piSingle_neg_one_mem_stepSet_iff.mp hσ, rfl⟩⟩
  · rintro ⟨i, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
    · exact piSingle_one_mem_stepSet_iff.mpr hi
    · exact piSingle_neg_one_mem_stepSet_iff.mpr hi

@[simp, grind =] theorem stepSet_self_eq_empty (α : ι → ℤ) : stepSet α α = ∅ := by ext σ; simp

/-- The step set `stepSet α β` is nonempty if and only if `α ≠ β`. -/
theorem stepSet_nonempty_iff {α β : ι → ℤ} : (stepSet α β).Nonempty ↔ α ≠ β := by
  classical
  refine ⟨fun ⟨_, hσ⟩ heq ↦ by subst heq; simp at hσ, fun hne ↦ ?_⟩
  have hex : ∃ i, α i ≠ β i := by by_contra h; push Not at h; exact hne (funext h)
  rcases hex with ⟨i, hi⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact ⟨Pi.single i 1, piSingle_one_mem_stepSet_iff.mpr hlt⟩
  · exact ⟨Pi.single i (-1), piSingle_neg_one_mem_stepSet_iff.mpr hgt⟩

/-- When `d₁(α, β) = 1`, the displacement `β - α` is an elementary step from `α` to `β`. -/
theorem sub_mem_stepSet_of_l1DistInt_eq_one {α β : ι → ℤ} (h : l1DistInt α β = 1) :
    β - α ∈ stepSet α β :=
  ⟨by rw [← l1DistInt_def, l1DistInt_comm, h], by simp [h]⟩

@[simp, grind =] theorem stepSet_add_right (α β γ : ι → ℤ) :
    stepSet (α + γ) (β + γ) = stepSet α β := by
  ext σ; simp only [mem_stepSet_iff, l1DistInt_add_right]
  rw [add_right_comm α γ σ, l1DistInt_add_right]

/-- Coordinate reflection equivariance of `stepSet`. -/
theorem stepSet_coordReflect (p : ι → Prop) [DecidablePred p] (α β : ι → ℤ) :
    stepSet (coordReflect p α) (coordReflect p β) = coordReflect p '' stepSet α β := by
  ext τ
  constructor
  · intro hτ
    refine ⟨coordReflect p τ, ?_, coordReflect_coordReflect p τ⟩
    rw [mem_stepSet_iff] at hτ ⊢
    have h1 : coordReflect p α + τ = coordReflect p (α + coordReflect p τ) := by
      simp [coordReflect_add]
    rw [h1, l1DistInt_coordReflect, l1DistInt_coordReflect] at hτ
    exact ⟨by simpa using hτ.1, hτ.2⟩
  · rintro ⟨σ, hσ, rfl⟩
    rw [mem_stepSet_iff] at hσ ⊢
    refine ⟨by simpa using hσ.1, ?_⟩
    rw [← coordReflect_add, l1DistInt_coordReflect, l1DistInt_coordReflect]
    exact hσ.2

/-- Negation equivariance of `stepSet`. -/
theorem stepSet_neg (α β : ι → ℤ) : stepSet (-α) (-β) = Neg.neg '' stepSet α β := by
  have hfun : coordReflect (fun _ : ι ↦ True) = (Neg.neg : (ι → ℤ) → (ι → ℤ)) := by
    funext x i; simp [coordReflect]
  simpa [hfun] using stepSet_coordReflect (fun _ : ι ↦ True) α β

/-- Coordinate permutation equivariance of `stepSet`. -/
theorem stepSet_comp_equiv [Fintype κ] (e : κ ≃ ι) (α β : ι → ℤ) :
    stepSet (α ∘ e) (β ∘ e) = (fun σ ↦ σ ∘ e) '' stepSet α β := by
  ext τ
  constructor
  · intro hτ
    refine ⟨τ ∘ e.symm, ?_, by funext k; simp⟩
    rw [mem_stepSet_iff] at hτ ⊢
    have hnorm := l1NormInt_comp_equiv e.symm τ
    have hcomp : (α + τ ∘ e.symm) ∘ e = α ∘ e + τ := by funext k; simp
    have hd : l1DistInt (α + τ ∘ e.symm) β = l1DistInt (α ∘ e + τ) (β ∘ e) := by
      rw [← l1DistInt_comp_equiv e, hcomp]
    rw [l1DistInt_comp_equiv] at hτ
    exact ⟨by omega, by omega⟩
  · rintro ⟨σ, hσ, rfl⟩
    rw [mem_stepSet_iff] at hσ ⊢
    rw [show α ∘ e + σ ∘ e = (α + σ) ∘ e from rfl, l1NormInt_comp_equiv, l1DistInt_comp_equiv,
      l1DistInt_comp_equiv]
    exact hσ

/-- An elementary step vanishes on every coordinate where `α` and `β` already agree. -/
theorem step_coord_eq_zero_of_eq {α β σ : ι → ℤ} (hσ : σ ∈ stepSet α β)
    {i : ι} (heq : α i = β i) : σ i = 0 := by
  classical
  rcases mem_stepSet_iff_exists_single.mp hσ with ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩ <;>
  · have hij : i ≠ j := by rintro rfl; omega
    simp [Pi.single_eq_of_ne hij]

/-- Every coordinate of `α + σ` lies in the closed interval between `α i` and `β i`. -/
theorem step_coord_between {α β σ : ι → ℤ} (hσ : σ ∈ stepSet α β) (i : ι) :
    min (α i) (β i) ≤ (α + σ) i ∧ (α + σ) i ≤ max (α i) (β i) := by
  classical
  rcases mem_stepSet_iff_exists_single.mp hσ with ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩ <;>
  · by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
      exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- Every elementary step changes the total coordinate sum by `±1`. -/
theorem sum_step_eq_one_or_neg_one {α β σ : ι → ℤ} (hσ : σ ∈ stepSet α β) :
    ∑ i, σ i = 1 ∨ ∑ i, σ i = -1 := by
  classical
  rcases mem_stepSet_iff_exists_single.mp hσ with ⟨j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-! ### Jump Systems: Two-Steps Axiom, Pair Characterization, and Symmetries -/

/-- A set `F : Set (ι → ℤ)` is an *integer jump system* (Bouchet–Cunningham) if it satisfies the
two-steps axiom: for every `α, β ∈ F` and `σ ∈ stepSet α β`, either `α + σ ∈ F` or there exists
`τ ∈ stepSet (α + σ) β` with `α + σ + τ ∈ F`. -/
def IsJumpSystem (F : Set (ι → ℤ)) : Prop :=
  ∀ α ∈ F, ∀ β ∈ F, ∀ σ ∈ stepSet α β,
    α + σ ∈ F ∨ ∃ τ ∈ stepSet (α + σ) β, α + σ + τ ∈ F

/-- Definitional unfolding lemma for `IsJumpSystem`. -/
theorem isJumpSystem_def (F : Set (ι → ℤ)) :
    IsJumpSystem F = (∀ α ∈ F, ∀ β ∈ F, ∀ σ ∈ stepSet α β,
      α + σ ∈ F ∨ ∃ τ ∈ stepSet (α + σ) β, α + σ + τ ∈ F) := by rfl

/-- Logical characterization of `IsJumpSystem`. -/
theorem isJumpSystem_iff (F : Set (ι → ℤ)) :
    IsJumpSystem F ↔ ∀ α ∈ F, ∀ β ∈ F, ∀ σ ∈ stepSet α β,
      α + σ ∈ F ∨ ∃ τ ∈ stepSet (α + σ) β, α + σ + τ ∈ F := Iff.rfl

/-- Direct elimination rule for the two-steps axiom of a jump system. -/
theorem IsJumpSystem.two_step {F : Set (ι → ℤ)} (hF : IsJumpSystem F)
    {α β σ : ι → ℤ} (hα : α ∈ F) (hβ : β ∈ F) (hσ : σ ∈ stepSet α β) :
    α + σ ∈ F ∨ ∃ τ ∈ stepSet (α + σ) β, α + σ + τ ∈ F := hF α hα β hβ σ hσ

@[simp] theorem isJumpSystem_empty : IsJumpSystem (∅ : Set (ι → ℤ)) :=
  fun _ hα ↦ absurd hα (Set.notMem_empty _)

@[simp] theorem isJumpSystem_singleton (α : ι → ℤ) : IsJumpSystem ({α} : Set (ι → ℤ)) := by
  intro x hx y hy σ hσ; rw [Set.mem_singleton_iff] at hx hy; subst hx hy; simp at hσ

@[simp] theorem isJumpSystem_univ : IsJumpSystem (Set.univ : Set (ι → ℤ)) :=
  fun _ _ _ _ _ _ ↦ Or.inl (Set.mem_univ _)

private theorem pair_two_step_of_le_two {x y σ : ι → ℤ} {F : Set (ι → ℤ)}
    (hy : y ∈ F) (hle : l1DistInt x y ≤ 2) (hσ : σ ∈ stepSet x y) :
    x + σ ∈ F ∨ ∃ τ ∈ stepSet (x + σ) y, x + σ + τ ∈ F := by
  have hd1 := (mem_stepSet_iff.mp hσ).2
  rcases (show l1DistInt (x + σ) y = 0 ∨ l1DistInt (x + σ) y = 1 by omega) with h0 | h1
  · exact Or.inl (by rwa [l1DistInt_eq_zero_iff.mp h0])
  · exact Or.inr ⟨y - (x + σ), sub_mem_stepSet_of_l1DistInt_eq_one h1,
      by rwa [show x + σ + (y - (x + σ)) = y by abel]⟩

/-- A two-element set `{α, β}` in `ι → ℤ` is a jump system if and only if `l1DistInt α β ≤ 2`. -/
theorem isJumpSystem_pair_iff {α β : ι → ℤ} :
    IsJumpSystem ({α, β} : Set (ι → ℤ)) ↔ l1DistInt α β ≤ 2 := by
  constructor
  · intro hF; by_contra hgt
    have hne : α ≠ β := l1DistInt_pos_iff.mp (by omega)
    rcases stepSet_nonempty_iff.mpr hne with ⟨σ, hσ⟩
    have hσ1 := (mem_stepSet_iff.mp hσ).1; have hd1 := (mem_stepSet_iff.mp hσ).2
    rcases hF α (Set.mem_insert α {β}) β (Set.mem_insert_of_mem α rfl) σ hσ with
      (h1 | h2) | ⟨τ, hτ, h1 | h2⟩
    · have hσ0 : σ = 0 := by simpa using congr_arg (· - α) h1
      simp [hσ0] at hσ1
    · rw [Set.mem_singleton_iff] at h2; rw [h2, l1DistInt_self] at hd1; omega
    · have hd2 := (mem_stepSet_iff.mp hτ).2; rw [h1] at hd2; omega
    · have hd2 := (mem_stepSet_iff.mp hτ).2
      rw [Set.mem_singleton_iff] at h2; rw [h2, l1DistInt_self] at hd2; omega
  · intro hle x hx y hy σ hσ
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · simp at hσ
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact pair_two_step_of_le_two (Set.mem_insert_of_mem x rfl) hle hσ
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact pair_two_step_of_le_two (Set.mem_insert y _) (by rwa [l1DistInt_comm]) hσ
    · rw [Set.mem_singleton_iff] at hx hy; subst hx hy; simp at hσ

/-- Jump systems are preserved by translation `x ↦ x + γ`. -/
theorem IsJumpSystem.image_add_right {F : Set (ι → ℤ)} (hF : IsJumpSystem F) (γ : ι → ℤ) :
    IsJumpSystem ((· + γ) '' F) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ σ hσ
  rw [stepSet_add_right] at hσ
  rcases hF α hα β hβ σ hσ with h1 | ⟨τ, hτ, h2⟩
  · exact Or.inl ⟨α + σ, h1, by dsimp only; abel⟩
  · refine Or.inr ⟨τ, ?_, ⟨α + σ + τ, h2, by dsimp only; abel⟩⟩
    rw [add_right_comm α γ σ, stepSet_add_right]; exact hτ

/-- Translation `x ↦ x + γ` preserves and reflects the jump-system property. -/
theorem isJumpSystem_image_add_right_iff {F : Set (ι → ℤ)} (γ : ι → ℤ) :
    IsJumpSystem ((· + γ) '' F) ↔ IsJumpSystem F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_right γ⟩
  have hback := h.image_add_right (-γ)
  have heq : (· + -γ) '' ((· + γ) '' F) = F := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨x + γ, ⟨x, hx, rfl⟩, add_neg_cancel_right x γ⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; rw [add_neg_cancel_right] at hxy; exact hxy ▸ hy
  rwa [heq] at hback

/-- Jump systems are preserved by arbitrary coordinate sign reflections. -/
theorem IsJumpSystem.image_coordReflect {F : Set (ι → ℤ)} (hF : IsJumpSystem F)
    (p : ι → Prop) [DecidablePred p] : IsJumpSystem (coordReflect p '' F) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ σ hσ
  rw [stepSet_coordReflect] at hσ
  rcases hσ with ⟨σ', hσ', rfl⟩
  rcases hF α hα β hβ σ' hσ' with h1 | ⟨τ', hτ', h2⟩
  · exact Or.inl ⟨α + σ', h1, by simp⟩
  · refine Or.inr ⟨coordReflect p τ', ?_, ⟨α + σ' + τ', h2, by simp⟩⟩
    rw [← coordReflect_add, stepSet_coordReflect]; exact ⟨τ', hτ', rfl⟩

/-- Arbitrary coordinate sign reflection preserves and reflects the jump-system property. -/
theorem isJumpSystem_image_coordReflect_iff {F : Set (ι → ℤ)} (p : ι → Prop) [DecidablePred p] :
    IsJumpSystem (coordReflect p '' F) ↔ IsJumpSystem F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_coordReflect p⟩
  have hback := h.image_coordReflect p
  have heq : coordReflect p '' (coordReflect p '' F) = F := by rw [← Set.image_comp]; simp
  rwa [heq] at hback

/-- Jump systems are preserved by global negation `x ↦ -x`. -/
theorem IsJumpSystem.image_neg {F : Set (ι → ℤ)} (hF : IsJumpSystem F) :
    IsJumpSystem (Neg.neg '' F) := by
  have hfun : coordReflect (fun _ : ι ↦ True) = (Neg.neg : (ι → ℤ) → (ι → ℤ)) := by
    funext x i; simp [coordReflect]
  simpa [hfun] using hF.image_coordReflect (fun _ : ι ↦ True)

/-- Global negation preserves and reflects the jump-system property. -/
theorem isJumpSystem_image_neg_iff {F : Set (ι → ℤ)} :
    IsJumpSystem (Neg.neg '' F) ↔ IsJumpSystem F := by
  have hfun : coordReflect (fun _ : ι ↦ True) = (Neg.neg : (ι → ℤ) → (ι → ℤ)) := by
    funext x i; simp [coordReflect]
  simpa [hfun] using isJumpSystem_image_coordReflect_iff (F := F) (fun _ : ι ↦ True)

/-- Jump systems are preserved by coordinate reindexing along an equivalence `e : κ ≃ ι`. -/
theorem IsJumpSystem.image_comp_equiv [Fintype κ] {F : Set (ι → ℤ)}
    (hF : IsJumpSystem F) (e : κ ≃ ι) : IsJumpSystem ((fun x ↦ x ∘ e) '' F) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ σ hσ
  rw [stepSet_comp_equiv] at hσ
  rcases hσ with ⟨σ', hσ', rfl⟩
  rcases hF α hα β hβ σ' hσ' with h1 | ⟨τ', hτ', h2⟩
  · exact Or.inl ⟨α + σ', h1, rfl⟩
  · refine Or.inr ⟨τ' ∘ e, ?_, ⟨α + σ' + τ', h2, rfl⟩⟩
    rw [show α ∘ e + σ' ∘ e = (α + σ') ∘ e from rfl, stepSet_comp_equiv]; exact ⟨τ', hτ', rfl⟩

/-- Coordinate reindexing along `e : κ ≃ ι` preserves and reflects `IsJumpSystem`. -/
theorem isJumpSystem_image_comp_equiv_iff [Fintype κ] {F : Set (ι → ℤ)} (e : κ ≃ ι) :
    IsJumpSystem ((fun x ↦ x ∘ e) '' F) ↔ IsJumpSystem F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_comp_equiv e⟩
  have hback := h.image_comp_equiv e.symm
  have heq : (fun y ↦ y ∘ e.symm) '' ((fun x ↦ x ∘ e) '' F) = F := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨x ∘ e, ⟨x, hx, rfl⟩, by funext i; simp⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [Function.comp_def] using hy
  rwa [heq] at hback

/-! ### Slices, Box Intersections, Parity, and Constant-Sum M-Convex Exchange -/

/-- Intersecting a jump system with an integer coordinate box `[l, u]` yields a jump system. -/
theorem IsJumpSystem.inter_box {F : Set (ι → ℤ)} (hF : IsJumpSystem F) (l u : ι → ℤ) :
    IsJumpSystem (F ∩ {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}) := by
  rintro α ⟨hαF, hαB⟩ β ⟨hβF, hβB⟩ σ hσ
  have hmid : ∀ i, l i ≤ (α + σ) i ∧ (α + σ) i ≤ u i := fun i ↦
    ⟨le_trans (le_min (hαB i).1 (hβB i).1) (step_coord_between hσ i).1,
      le_trans (step_coord_between hσ i).2 (max_le (hαB i).2 (hβB i).2)⟩
  rcases hF α hαF β hβF σ hσ with h1 | ⟨τ, hτ, h2⟩
  · exact Or.inl ⟨h1, hmid⟩
  · exact Or.inr ⟨τ, hτ, h2, fun i ↦
      ⟨le_trans (le_min (hmid i).1 (hβB i).1) (step_coord_between hτ i).1,
        le_trans (step_coord_between hτ i).2 (max_le (hmid i).2 (hβB i).2)⟩⟩

/-- Intersecting a jump system with a coordinate hyperplane `{x | x i = c}` yields a jump system. -/
theorem IsJumpSystem.inter_coord_eq {F : Set (ι → ℤ)} (hF : IsJumpSystem F) (i : ι) (c : ℤ) :
    IsJumpSystem (F ∩ {x | x i = c}) := by
  rintro α ⟨hαF, hαi⟩ β ⟨hβF, hβi⟩ σ hσ
  have hαeq : α i = c := hαi; have hβeq : β i = c := hβi
  have hσi : σ i = 0 := step_coord_eq_zero_of_eq hσ (hαeq.trans hβeq.symm)
  have hmid : (α + σ) i = c := by rw [Pi.add_apply, hσi, add_zero]; exact hαeq
  rcases hF α hαF β hβF σ hσ with h1 | ⟨τ, hτ, h2⟩
  · exact Or.inl ⟨h1, hmid⟩
  · have hτi : τ i = 0 := step_coord_eq_zero_of_eq hτ (hmid.trans hβeq.symm)
    refine Or.inr ⟨τ, hτ, h2, ?_⟩
    change (α + σ + τ) i = c; rw [Pi.add_apply, hτi, add_zero]; exact hmid

/-- Intersecting a jump system with an upper half-space `{x | x i ≤ c}` yields a jump system. -/
theorem IsJumpSystem.inter_coord_le {F : Set (ι → ℤ)} (hF : IsJumpSystem F) (i : ι) (c : ℤ) :
    IsJumpSystem (F ∩ {x | x i ≤ c}) := by
  rintro α ⟨hαF, hαi⟩ β ⟨hβF, hβi⟩ σ hσ
  have hmid : (α + σ) i ≤ c := le_trans (step_coord_between hσ i).2 (max_le hαi hβi)
  rcases hF α hαF β hβF σ hσ with h1 | ⟨τ, hτ, h2⟩
  · exact Or.inl ⟨h1, hmid⟩
  · exact Or.inr ⟨τ, hτ, h2, le_trans (step_coord_between hτ i).2 (max_le hmid hβi)⟩

/-- Intersecting a jump system with a lower half-space `{x | c ≤ x i}` yields a jump system. -/
theorem IsJumpSystem.inter_coord_ge {F : Set (ι → ℤ)} (hF : IsJumpSystem F) (i : ι) (c : ℤ) :
    IsJumpSystem (F ∩ {x | c ≤ x i}) := by
  rintro α ⟨hαF, hαi⟩ β ⟨hβF, hβi⟩ σ hσ
  have hmid : c ≤ (α + σ) i := le_trans (le_min hαi hβi) (step_coord_between hσ i).1
  rcases hF α hαF β hβF σ hσ with h1 | ⟨τ, hτ, h2⟩
  · exact Or.inl ⟨h1, hmid⟩
  · exact Or.inr ⟨τ, hτ, h2, le_trans (le_min hmid hβi) (step_coord_between hτ i).1⟩

/-- When all vectors in a jump system share the same coordinate-sum parity, single steps leave
`F`, so the two-step branch of the axiom always occurs. -/
theorem IsJumpSystem.exists_two_step_of_const_sum_mod_two {F : Set (ι → ℤ)} (hF : IsJumpSystem F)
    (hpar : ∀ α ∈ F, ∀ β ∈ F, (∑ i, α i) % 2 = (∑ i, β i) % 2)
    {α β σ : ι → ℤ} (hα : α ∈ F) (hβ : β ∈ F) (hσ : σ ∈ stepSet α β) :
    ∃ τ ∈ stepSet (α + σ) β, α + σ + τ ∈ F := by
  rcases hF α hα β hβ σ hσ with h1 | h2
  · exfalso; have heq := hpar (α + σ) h1 α hα
    have hsum : ∑ i, (α + σ) i = (∑ i, α i) + ∑ i, σ i := by simp [Finset.sum_add_distrib]
    rw [hsum] at heq; rcases sum_step_eq_one_or_neg_one hσ with hs | hs <;> omega
  · exact h2

private theorem sum_pi_single_int [DecidableEq ι] (i : ι) (c : ℤ) :
    ∑ k : ι, (Pi.single i c : ι → ℤ) k = c := by simp

/-- Constant-sum (homogeneous) M-convex exchange property, decreasing-then-increasing direction:
if `F` is a jump system of constant coordinate sum and `β i < α i`, there exists `j` with
`α j < β j` such that `α - eᵢ + eⱼ ∈ F`. -/
theorem IsJumpSystem.exists_sub_add_single_of_const_sum [DecidableEq ι] {F : Set (ι → ℤ)}
    (hF : IsJumpSystem F) (hsum : ∀ α ∈ F, ∀ β ∈ F, ∑ k, α k = ∑ k, β k)
    {α β : ι → ℤ} (hα : α ∈ F) (hβ : β ∈ F) {i : ι} (hi : β i < α i) :
    ∃ j, α j < β j ∧ α - Pi.single i 1 + Pi.single j 1 ∈ F := by
  have hσ := piSingle_neg_one_mem_stepSet_iff.mpr hi
  have hpar : ∀ x ∈ F, ∀ y ∈ F, (∑ k, x k) % 2 = (∑ k, y k) % 2 := fun x hx y hy ↦ by
    rw [hsum x hx y hy]
  rcases hF.exists_two_step_of_const_sum_mod_two hpar hα hβ hσ with ⟨τ, hτ, hmem⟩
  rcases mem_stepSet_iff_exists_single.mp hτ with ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
  · have hji : j ≠ i := by rintro rfl; simp only [Pi.add_apply, Pi.single_eq_same] at hj; omega
    refine ⟨j, by simpa [Pi.single_eq_of_ne hji] using hj, ?_⟩
    rwa [sub_eq_add_neg, ← Pi.single_neg]
  · exfalso; have htotal := hsum (α + Pi.single i (-1) + Pi.single j (-1)) hmem α hα
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_pi_single_int] at htotal; omega

/-- Constant-sum (homogeneous) M-convex exchange property, increasing-then-decreasing dual:
if `F` is a jump system of constant coordinate sum and `α i < β i`, there exists `j` with
`β j < α j` such that `α + eᵢ - eⱼ ∈ F`. -/
theorem IsJumpSystem.exists_add_sub_single_of_const_sum [DecidableEq ι] {F : Set (ι → ℤ)}
    (hF : IsJumpSystem F) (hsum : ∀ α ∈ F, ∀ β ∈ F, ∑ k, α k = ∑ k, β k)
    {α β : ι → ℤ} (hα : α ∈ F) (hβ : β ∈ F) {i : ι} (hi : α i < β i) :
    ∃ j, β j < α j ∧ α + Pi.single i 1 - Pi.single j 1 ∈ F := by
  have hσ := piSingle_one_mem_stepSet_iff.mpr hi
  have hpar : ∀ x ∈ F, ∀ y ∈ F, (∑ k, x k) % 2 = (∑ k, y k) % 2 := fun x hx y hy ↦ by
    rw [hsum x hx y hy]
  rcases hF.exists_two_step_of_const_sum_mod_two hpar hα hβ hσ with ⟨τ, hτ, hmem⟩
  rcases mem_stepSet_iff_exists_single.mp hτ with ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
  · exfalso; have htotal := hsum (α + Pi.single i 1 + Pi.single j 1) hmem α hα
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_pi_single_int] at htotal; omega
  · have hji : j ≠ i := by rintro rfl; simp only [Pi.add_apply, Pi.single_eq_same] at hj; omega
    refine ⟨j, by simpa [Pi.single_eq_of_ne hji] using hj, ?_⟩
    rwa [sub_eq_add_neg, ← Pi.single_neg]

/-- Full characterization of constant-sum jump systems via two-sided M-convex exchange. -/
theorem isJumpSystem_iff_exchange_of_const_sum [DecidableEq ι] {F : Set (ι → ℤ)}
    (hsum : ∀ α ∈ F, ∀ β ∈ F, ∑ k, α k = ∑ k, β k) :
    IsJumpSystem F ↔
      (∀ α ∈ F, ∀ β ∈ F, ∀ i, β i < α i →
        ∃ j, α j < β j ∧ α - Pi.single i 1 + Pi.single j 1 ∈ F) ∧
      (∀ α ∈ F, ∀ β ∈ F, ∀ i, α i < β i →
        ∃ j, β j < α j ∧ α + Pi.single i 1 - Pi.single j 1 ∈ F) := by
  refine ⟨fun hF ↦ ⟨fun _ hα _ hβ _ hi ↦ hF.exists_sub_add_single_of_const_sum hsum hα hβ hi,
    fun _ hα _ hβ _ hi ↦ hF.exists_add_sub_single_of_const_sum hsum hα hβ hi⟩, ?_⟩
  rintro ⟨hdec, hinc⟩ α hα β hβ σ hσ
  right
  rcases mem_stepSet_iff_exists_single.mp hσ with ⟨i, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
  · rcases hinc α hα β hβ i hi with ⟨j, hj, hmem⟩
    have hji : j ≠ i := by rintro rfl; omega
    refine ⟨Pi.single j (-1), ?_, ?_⟩
    · rw [piSingle_neg_one_mem_stepSet_iff]; simpa [Pi.single_eq_of_ne hji] using hj
    · rwa [Pi.single_neg, ← sub_eq_add_neg]
  · rcases hdec α hα β hβ i hi with ⟨j, hj, hmem⟩
    have hji : j ≠ i := by rintro rfl; omega
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · rw [piSingle_one_mem_stepSet_iff]; simpa [Pi.single_eq_of_ne hji] using hj
    · rwa [Pi.single_neg, ← sub_eq_add_neg]

end NormAndDist

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℤ` -/

section Witnesses

/-- Positive witness `{(0, 0), (1, 1)} ⊆ Fin 2 → ℤ` at the sharp `ℓ¹`-distance threshold `2`. -/
def diagPairFin2 : Set (Fin 2 → ℤ) := {0, fun _ ↦ 1}

/-- Definitional unfolding lemma for `diagPairFin2`. -/
theorem diagPairFin2_def : diagPairFin2 = ({0, fun _ ↦ 1} : Set (Fin 2 → ℤ)) := by rfl

/-- The `ℓ¹` distance between `(0, 0)` and `(1, 1)` in `Fin 2 → ℤ` equals `2`. -/
theorem l1DistInt_zero_ones_fin2 : l1DistInt (0 : Fin 2 → ℤ) (fun _ ↦ 1) = 2 := by decide

/-- The pair `{(0, 0), (1, 1)}` in `Fin 2 → ℤ` is a jump system. -/
theorem isJumpSystem_diagPairFin2 : IsJumpSystem diagPairFin2 := by
  rw [diagPairFin2_def, isJumpSystem_pair_iff, l1DistInt_zero_ones_fin2]

/-- Negative witness `{(0, 0), (3, 0)} ⊆ Fin 2 → ℤ` with `ℓ¹` distance `3 > 2`. -/
def gapPairFin2 : Set (Fin 2 → ℤ) := {0, Pi.single 0 3}

/-- Definitional unfolding lemma for `gapPairFin2`. -/
theorem gapPairFin2_def : gapPairFin2 = ({0, Pi.single 0 3} : Set (Fin 2 → ℤ)) := by rfl

/-- The `ℓ¹` distance between `(0, 0)` and `(3, 0)` in `Fin 2 → ℤ` equals `3`. -/
theorem l1DistInt_zero_single_three_fin2 :
    l1DistInt (0 : Fin 2 → ℤ) (Pi.single 0 3) = 3 := by decide

/-- The pair `{(0, 0), (3, 0)}` in `Fin 2 → ℤ` is not a jump system. -/
theorem not_isJumpSystem_gapPairFin2 : ¬ IsJumpSystem gapPairFin2 := by
  rw [gapPairFin2_def, isJumpSystem_pair_iff, l1DistInt_zero_single_three_fin2]; omega

/-- Non-vacuity witness: there exists a nontrivial jump system on `Fin 2 → ℤ`. -/
theorem exists_isJumpSystem_nontrivial :
    ∃ F : Set (Fin 2 → ℤ), F.Nontrivial ∧ IsJumpSystem F :=
  ⟨diagPairFin2, ⟨0, Set.mem_insert _ _, fun _ ↦ 1, Set.mem_insert_of_mem _ rfl,
    fun h ↦ by have h0 := congr_fun h 0; simp at h0⟩, isJumpSystem_diagPairFin2⟩

/-- Non-tautology witness: there exists a subset of `Fin 2 → ℤ` that is not a jump system. -/
theorem exists_not_isJumpSystem : ∃ F : Set (Fin 2 → ℤ), ¬ IsJumpSystem F :=
  ⟨gapPairFin2, not_isJumpSystem_gapPairFin2⟩

end Witnesses

end PaperLib.Combinatorics

/-! ### Multivariate Polynomial Exponent Support Bridge -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

variable {ι R : Type*} [CommSemiring R]

/-- Integer exponent support of `f : MvPolynomial ι R`, obtained by embedding `f.support` into
`ι → ℤ` via `Combinatorics.finsuppToInt`. -/
def exponentSupportInt (f : MvPolynomial ι R) : Set (ι → ℤ) :=
  Combinatorics.finsuppToInt '' (f.support : Set (ι →₀ ℕ))

/-- Definitional unfolding lemma for `exponentSupportInt`. -/
theorem exponentSupportInt_def (f : MvPolynomial ι R) :
    exponentSupportInt f = Combinatorics.finsuppToInt '' (f.support : Set (ι →₀ ℕ)) := by rfl

/-- Membership characterization for `exponentSupportInt`. -/
theorem mem_exponentSupportInt_iff {f : MvPolynomial ι R} {α : ι → ℤ} :
    α ∈ exponentSupportInt f ↔
      ∃ m : ι →₀ ℕ, f.coeff m ≠ 0 ∧ Combinatorics.finsuppToInt m = α := by
  simp [exponentSupportInt, mem_support_iff]

@[simp, grind =] theorem finsuppToInt_mem_exponentSupportInt_iff {f : MvPolynomial ι R}
    {m : ι →₀ ℕ} : Combinatorics.finsuppToInt m ∈ exponentSupportInt f ↔ f.coeff m ≠ 0 := by
  rw [mem_exponentSupportInt_iff]
  exact ⟨fun ⟨_, hn, hmn⟩ ↦ Combinatorics.finsuppToInt_injective hmn ▸ hn, fun hm ↦ ⟨m, hm, rfl⟩⟩

@[simp, grind =] theorem exponentSupportInt_zero :
    exponentSupportInt (0 : MvPolynomial ι R) = ∅ := by simp [exponentSupportInt]

/-- The integer exponent support of a nonzero constant polynomial `C c` is `{0}`. -/
theorem exponentSupportInt_C {c : R} (hc : c ≠ 0) :
    exponentSupportInt (C c : MvPolynomial ι R) = {0} := by
  classical
  ext α; rw [mem_exponentSupportInt_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨m, hm, hmα⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, by simpa [coeff_C] using hc,
    Combinatorics.finsuppToInt_zero⟩⟩
  have hm0 : m = 0 := by by_contra hne; exact hm (by simp [coeff_C, hne])
  rw [← hmα, hm0, Combinatorics.finsuppToInt_zero]

/-- The integer exponent support of a nonzero monomial `monomial m c` is `{finsuppToInt m}`. -/
theorem exponentSupportInt_monomial {m : ι →₀ ℕ} {c : R} (hc : c ≠ 0) :
    exponentSupportInt (monomial m c) = {Combinatorics.finsuppToInt m} := by
  classical
  ext α; rw [mem_exponentSupportInt_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, hn, hnα⟩ ↦ ?_, fun h ↦ h ▸ ⟨m, by simpa [coeff_monomial] using hc, rfl⟩⟩
  have heq : n = m := by by_contra hne; exact hn (by simp [coeff_monomial, hne])
  rw [← hnα, heq]

/-- The integer exponent support of a binomial `monomial α cα + monomial β cβ` with distinct
exponents and nonzero coefficients is `{finsuppToInt α, finsuppToInt β}`. -/
theorem exponentSupportInt_pair {α β : ι →₀ ℕ} {cα cβ : R}
    (hαβ : α ≠ β) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0) :
    exponentSupportInt (monomial α cα + monomial β cβ) =
      {Combinatorics.finsuppToInt α, Combinatorics.finsuppToInt β} := by
  classical
  ext x; rw [mem_exponentSupportInt_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    by_cases hma : m = α
    · exact Or.inl (congr_arg Combinatorics.finsuppToInt hma)
    · by_cases hmb : m = β
      · exact Or.inr (congr_arg Combinatorics.finsuppToInt hmb)
      · exact absurd (by simp [coeff_monomial, hma, hmb]) hm
  · rintro (rfl | rfl)
    · exact ⟨α, by simp [coeff_monomial, hαβ, hcα], rfl⟩
    · exact ⟨β, by simp [coeff_monomial, hαβ.symm, hcβ], rfl⟩

/-- Support subadditivity under polynomial addition. -/
theorem exponentSupportInt_add_subset (f g : MvPolynomial ι R) :
    exponentSupportInt (f + g) ⊆ exponentSupportInt f ∪ exponentSupportInt g := by
  intro x hx; rcases mem_exponentSupportInt_iff.mp hx with ⟨m, hm, rfl⟩
  by_cases hf : f.coeff m = 0
  · exact Or.inr (finsuppToInt_mem_exponentSupportInt_iff.mpr fun hg ↦ hm (by simp [hf, hg]))
  · exact Or.inl (finsuppToInt_mem_exponentSupportInt_iff.mpr hf)

/-- Multiplying by `monomial m 1` translates the integer exponent support by `finsuppToInt m`. -/
theorem exponentSupportInt_mul_monomial_one (f : MvPolynomial ι R) (m : ι →₀ ℕ) :
    exponentSupportInt (f * monomial m (1 : R)) =
      (· + Combinatorics.finsuppToInt m) '' exponentSupportInt f := by
  classical
  ext x
  constructor
  · intro hx; rcases mem_exponentSupportInt_iff.mp hx with ⟨n, hn, rfl⟩
    rw [coeff_mul] at hn
    rcases Finset.exists_ne_zero_of_sum_ne_zero hn with ⟨⟨a, b⟩, hab, hne⟩
    have hbm : b = m := by by_contra hbm; exact hne (by simp [coeff_monomial, hbm])
    subst hbm
    have hfa : f.coeff a ≠ 0 := fun h0 ↦ hne (by simp [h0])
    refine ⟨Combinatorics.finsuppToInt a, finsuppToInt_mem_exponentSupportInt_iff.mpr hfa, ?_⟩
    dsimp only; rw [← Combinatorics.finsuppToInt_add, Finset.mem_antidiagonal.mp hab]
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hfa : f.coeff a ≠ 0 := mem_support_iff.mp (Finset.mem_coe.mp ha)
    dsimp only
    rw [← Combinatorics.finsuppToInt_add, finsuppToInt_mem_exponentSupportInt_iff,
      coeff_mul_monomial, mul_one]
    exact hfa

/-- Every constant polynomial has jump-system exponent support. -/
theorem isJumpSystem_exponentSupportInt_C [Fintype ι] (c : R) :
    Combinatorics.IsJumpSystem (exponentSupportInt (C c : MvPolynomial ι R)) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [exponentSupportInt_C hc]; exact Combinatorics.isJumpSystem_singleton 0

/-- Every monomial has jump-system exponent support. -/
theorem isJumpSystem_exponentSupportInt_monomial [Fintype ι] (m : ι →₀ ℕ) (c : R) :
    Combinatorics.IsJumpSystem (exponentSupportInt (monomial m c)) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [exponentSupportInt_monomial hc]; exact Combinatorics.isJumpSystem_singleton _

/-- Multiplying by `monomial m 1` preserves and reflects the jump-system property of support. -/
theorem isJumpSystem_exponentSupportInt_mul_monomial_one_iff [Fintype ι]
    (f : MvPolynomial ι R) (m : ι →₀ ℕ) :
    Combinatorics.IsJumpSystem (exponentSupportInt (f * monomial m (1 : R))) ↔
      Combinatorics.IsJumpSystem (exponentSupportInt f) := by
  rw [exponentSupportInt_mul_monomial_one, Combinatorics.isJumpSystem_image_add_right_iff]

/-- A binomial `monomial α cα + monomial β cβ` with nonzero coefficients has jump-system exponent
support if and only if the `ℓ¹` distance between `α` and `β` is at most `2`. -/
theorem isJumpSystem_exponentSupportInt_binomial_iff [Fintype ι]
    {α β : ι →₀ ℕ} {cα cβ : R} (hcα : cα ≠ 0) (hcβ : cβ ≠ 0) :
    Combinatorics.IsJumpSystem (exponentSupportInt (monomial α cα + monomial β cβ)) ↔
      Combinatorics.l1DistInt
        (Combinatorics.finsuppToInt α) (Combinatorics.finsuppToInt β) ≤ 2 := by
  by_cases hαβ : α = β
  · subst hαβ
    rw [show monomial α cα + monomial α cβ = monomial α (cα + cβ) from (map_add _ _ _).symm,
      Combinatorics.l1DistInt_self]
    exact ⟨fun _ ↦ Nat.zero_le 2, fun _ ↦ isJumpSystem_exponentSupportInt_monomial α (cα + cβ)⟩
  · rw [exponentSupportInt_pair hαβ hcα hcβ, Combinatorics.isJumpSystem_pair_iff]

/-- Every exponent vector in the support of a homogeneous polynomial of degree `d` has coordinate
sum equal to `d`. -/
theorem sum_eq_of_isHomogeneous_mem_exponentSupportInt [Fintype ι] {f : MvPolynomial ι R} {d : ℕ}
    (hf : f.IsHomogeneous d) {α : ι → ℤ} (hα : α ∈ exponentSupportInt f) :
    ∑ i, α i = (d : ℤ) := by
  rcases mem_exponentSupportInt_iff.mp hα with ⟨m, hm, rfl⟩
  have hdeg : ∑ i, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf hm
  rw [show (∑ i, Combinatorics.finsuppToInt m i) = ((∑ i, m i : ℕ) : ℤ) by push_cast; rfl, hdeg]

/-- A homogeneous polynomial whose integer exponent support is a jump system satisfies the
M-convex exchange property on its exponent support. -/
theorem exchange_of_isJumpSystem_isHomogeneous [Fintype ι] [DecidableEq ι]
    {f : MvPolynomial ι R} {d : ℕ} (hf : f.IsHomogeneous d)
    (hJ : Combinatorics.IsJumpSystem (exponentSupportInt f))
    {α β : ι → ℤ} (hα : α ∈ exponentSupportInt f) (hβ : β ∈ exponentSupportInt f)
    {i : ι} (hi : β i < α i) :
    ∃ j, α j < β j ∧ α - Pi.single i 1 + Pi.single j 1 ∈ exponentSupportInt f := by
  have hsum : ∀ x ∈ exponentSupportInt f, ∀ y ∈ exponentSupportInt f, ∑ k, x k = ∑ k, y k :=
    fun x hx y hy ↦ by
      rw [sum_eq_of_isHomogeneous_mem_exponentSupportInt hf hx,
        sum_eq_of_isHomogeneous_mem_exponentSupportInt hf hy]
  exact hJ.exists_sub_add_single_of_const_sum hsum hα hβ hi

/-- Positive binomial witness: `1 + X₀ X₁ ∈ ℤ[X₀, X₁]` has jump-system exponent support. -/
theorem isJumpSystem_exponentSupportInt_binomial_diag :
    Combinatorics.IsJumpSystem
      (exponentSupportInt ((1 : MvPolynomial (Fin 2) ℤ) + X 0 * X 1)) := by
  have heq : (1 : MvPolynomial (Fin 2) ℤ) + X 0 * X 1 =
      monomial (0 : Fin 2 →₀ ℕ) (1 : ℤ) +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℤ) := by
    rw [show (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 from rfl,
      X, X, monomial_mul_monomial, mul_one]
  rw [heq, isJumpSystem_exponentSupportInt_binomial_iff one_ne_zero one_ne_zero]
  have hones : Combinatorics.finsuppToInt (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
      fun _ ↦ 1 := by funext i; fin_cases i <;> simp
  rw [Combinatorics.finsuppToInt_zero, hones, Combinatorics.l1DistInt_zero_ones_fin2]

/-- Negative binomial witness: `1 + X₀³ ∈ ℤ[X₀, X₁]` does not have jump-system exponent support. -/
theorem not_isJumpSystem_exponentSupportInt_binomial_cubic :
    ¬ Combinatorics.IsJumpSystem
      (exponentSupportInt ((1 : MvPolynomial (Fin 2) ℤ) + X 0 ^ 3)) := by
  have heq : (1 : MvPolynomial (Fin 2) ℤ) + X 0 ^ 3 =
      monomial (0 : Fin 2 →₀ ℕ) (1 : ℤ) + monomial (Finsupp.single 0 3) (1 : ℤ) := by
    rw [show (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 from rfl, X_pow_eq_monomial]
  rw [heq, isJumpSystem_exponentSupportInt_binomial_iff one_ne_zero one_ne_zero,
    Combinatorics.finsuppToInt_zero, Combinatorics.finsuppToInt_single,
    show ((3 : ℕ) : ℤ) = 3 from rfl, Combinatorics.l1DistInt_zero_single_three_fin2]
  omega

end PaperLib.MvPolynomial
