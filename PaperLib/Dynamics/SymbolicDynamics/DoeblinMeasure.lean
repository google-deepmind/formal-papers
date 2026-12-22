module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Doeblin Functions, Transfer Operators, `g`-Chains, and Doeblin Measures

Foundational definitions and reusable API for Doeblin functions (`g`-functions), Ruelle–Doeblin
transfer operators, `g`-chains, Doeblin measures (`g`-measures), two-sided `g`-chain extensions,
and Berger–Hoffman–Sidoravicius (BHS) involution-symmetric spin-block rules on one-sided full
shifts `ℕ → A`:

* Symbol and finite-word prepending (`prependSymbol`, `prependWord`), agreement length
  `agreementLength : ℕ∞`, and order-`n` variation `variation` over `TauCeti.Probability.shift`,
  `TauCeti.Probability.prefixProj`, and `SymbolicDynamics.FullShift.cylinder`.
* Continuous and regular Doeblin functions (`IsDoeblinFunction`, `IsRegularDoeblinFunction`),
  transfer operator `transferOp`, Markov transition kernel `transferKernel`, and dual operator
  `dualTransferOp`.
* Finite- and infinite-age `g`-chains (`isGChainOfAge`, `isGChain`), Doeblin measures
  (`IsDoeblinMeasure`), shift-invariant conditioning (`isGChain_cond_of_preimage_eq`), and the
  canonical two-sided path law `twoSidedGChainLaw` on `ℤ → A`.
* Four-letter BHS alphabet `BHSAlphabet := Bool × Bool`, involutions `bhsInvM` and `bhsInvF`, signed
  spin sums `spinSum` and majority sign `majoritySign`, BHS transition rule `bhsTransitionFun`,
  `IsBHSRule`, `HasBHSBlockDecomposition`, and `IsBHSTailSignature`.

## Main declarations

* `SymbolicDynamics.FullShift.prependSymbol`, `SymbolicDynamics.FullShift.prependWord`,
  `SymbolicDynamics.FullShift.agreementLength`, `SymbolicDynamics.FullShift.variation`,
  `SymbolicDynamics.FullShift.exists_prefixProj_ne`.
* `SymbolicDynamics.FullShift.IsDoeblinFunction`,
  `SymbolicDynamics.FullShift.IsRegularDoeblinFunction`,
  `SymbolicDynamics.FullShift.transferOp`, `SymbolicDynamics.FullShift.transferKernel`,
  `SymbolicDynamics.FullShift.dualTransferOp`, `SymbolicDynamics.FullShift.isGChainOfAge`,
  `SymbolicDynamics.FullShift.isGChain`, `SymbolicDynamics.FullShift.IsDoeblinMeasure`,
  `SymbolicDynamics.FullShift.isGChain_cond_of_preimage_eq`.
* `SymbolicDynamics.FullShift.twoSidedPath`, `SymbolicDynamics.FullShift.twoSidedBackwardProj`,
  `SymbolicDynamics.FullShift.twoSidedGChainLaw`.
* `SymbolicDynamics.FullShift.BHSAlphabet`, `SymbolicDynamics.FullShift.bhsInvM`,
  `SymbolicDynamics.FullShift.bhsInvF`, `SymbolicDynamics.FullShift.spinSum`,
  `SymbolicDynamics.FullShift.majoritySign`, `SymbolicDynamics.FullShift.bhsTransitionFun`,
  `SymbolicDynamics.FullShift.IsBHSRule`, `SymbolicDynamics.FullShift.HasBHSBlockDecomposition`,
  `SymbolicDynamics.FullShift.IsBHSTailSignature`.

## References

* Noam Berger, Diana Conache, Anders Johansson, Anders Öberg, *Doeblin measures: uniqueness and
  mixing properties*, arXiv:2303.13891 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace SymbolicDynamics.FullShift

/-! ### Symbolic Shift Prepending, Cylinders, Agreement Length, and Variation -/

section SymbolicShift

variable {A : Type*}

/-- Prepend a single symbol `a : A` to a one-sided sequence `x : ℕ → A`. -/
@[expose] def prependSymbol (a : A) (x : ℕ → A) : ℕ → A
  | 0 => a
  | n + 1 => x n

/-- Definitional expansion of `prependSymbol`. -/
theorem prependSymbol_def (a : A) (x : ℕ → A) :
    prependSymbol a x = fun n ↦ match n with | 0 => a | k + 1 => x k := by
  ext n; cases n <;> rfl

@[simp]
theorem prependSymbol_zero (a : A) (x : ℕ → A) : prependSymbol a x 0 = a := rfl

@[simp]
theorem prependSymbol_succ (a : A) (x : ℕ → A) (n : ℕ) : prependSymbol a x (n + 1) = x n := rfl

/-- Applying `TauCeti.Probability.shift` to `prependSymbol a x` recovers `x`. -/
theorem shift_prependSymbol (a : A) (x : ℕ → A) :
    TauCeti.Probability.shift A (prependSymbol a x) = x := by
  ext n; rfl

@[simp]
theorem prependSymbol_head_shift (x : ℕ → A) :
    prependSymbol (x 0) (TauCeti.Probability.shift A x) = x := by
  ext n; cases n <;> rfl

/-- Prepending distinct symbols yields distinct sequences. -/
theorem prependSymbol_injective (x : ℕ → A) :
    Function.Injective (fun a : A ↦ prependSymbol a x) :=
  fun _ _ h ↦ by simpa using congrFun h 0

/-- Characterization of `TauCeti.Probability.shift A y = x` via `prependSymbol`. -/
theorem shift_eq_iff (y x : ℕ → A) :
    TauCeti.Probability.shift A y = x ↔ y = prependSymbol (y 0) x := by
  constructor
  · rintro rfl; exact (prependSymbol_head_shift y).symm
  · intro hy; rw [hy, shift_prependSymbol]

/-- Prepend a finite prefix word `p : Fin b → A` to `x : ℕ → A`. -/
@[expose] def prependWord {b : ℕ} (p : Fin b → A) (x : ℕ → A) : ℕ → A :=
  fun i ↦ if h : i < b then p ⟨i, h⟩ else x (i - b)

/-- Definitional expansion of `prependWord`. -/
theorem prependWord_def {b : ℕ} (p : Fin b → A) (x : ℕ → A) :
    prependWord p x = fun i ↦ if h : i < b then p ⟨i, h⟩ else x (i - b) := rfl

@[simp]
theorem prependWord_of_lt {b : ℕ} (p : Fin b → A) (x : ℕ → A) {i : ℕ} (hi : i < b) :
    prependWord p x i = p ⟨i, hi⟩ := by
  rw [prependWord_def]; dsimp only; exact dite_eq_left hi

@[simp]
theorem prependWord_of_ge {b : ℕ} (p : Fin b → A) (x : ℕ → A) {i : ℕ} (hi : b ≤ i) :
    prependWord p x i = x (i - b) := by
  rw [prependWord_def]; dsimp only; exact dite_eq_right (not_lt.mpr hi)

@[simp]
theorem prependWord_zero (p : Fin 0 → A) (x : ℕ → A) : prependWord p x = x := by
  ext i; simp

/-- Recursive decomposition of `prependWord` for length `b + 1`. -/
theorem prependWord_succ {b : ℕ} (p : Fin (b + 1) → A) (x : ℕ → A) :
    prependWord p x = prependSymbol (p 0) (prependWord (Fin.tail p) x) := by
  ext i
  cases i with
  | zero => simp [prependWord_def]
  | succ n =>
    simp only [prependSymbol_succ, prependWord_def, Nat.add_lt_add_iff_right, Fin.tail]
    split_ifs with h
    · congr 1
    · congr 1; omega

/-- Iterated `TauCeti.Probability.shift` evaluates by adding the shift index. -/
theorem shift_iterate_apply (k : ℕ) (y : ℕ → A) (i : ℕ) :
    ((TauCeti.Probability.shift A)^[k] y) i = y (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.Probability.shift_apply, ih]
    congr 1; omega

/-- Shifting `b` times removes a prepended word of length `b`. -/
theorem shift_iterate_prependWord_eq {b : ℕ} (p : Fin b → A) (x : ℕ → A) :
    (TauCeti.Probability.shift A)^[b] (prependWord p x) = x := by
  ext i
  rw [shift_iterate_apply, prependWord_of_ge p x (by omega)]
  congr 1; omega

/-- Projecting the first `b` symbols of `prependWord p x` recovers `p`. -/
theorem prefixProj_prependWord {b : ℕ} (p : Fin b → A) (x : ℕ → A) :
    TauCeti.Probability.prefixProj A b (prependWord p x) = p := by
  ext i; simp

@[simp]
theorem prependWord_prefixProj_shift_iterate (n : ℕ) (x : ℕ → A) :
    prependWord (TauCeti.Probability.prefixProj A n x) ((TauCeti.Probability.shift A)^[n] x) =
      x := by
  ext i
  by_cases hi : i < n
  · simp [hi]
  · rw [prependWord_of_ge _ _ (not_lt.mp hi), shift_iterate_apply]
    congr 1; omega

/-- Membership in `SymbolicDynamics.FullShift.cylinder (Finset.range n) x` via `prefixProj`. -/
theorem mem_cylinder_range_iff {n : ℕ} {x y : ℕ → A} :
    y ∈ cylinder (Finset.range n) x ↔
      TauCeti.Probability.prefixProj A n y = TauCeti.Probability.prefixProj A n x := by
  rw [mem_cylinder]
  simp only [Finset.mem_range, funext_iff, TauCeti.Probability.prefixProj_apply]
  exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩

/-- Cylinder set on `Finset.range n` expressed as a level set of `prefixProj A n`. -/
theorem cylinder_range_eq_setOf_prefixProj (n : ℕ) (x : ℕ → A) :
    cylinder (Finset.range n) x =
      {y | TauCeti.Probability.prefixProj A n y = TauCeti.Probability.prefixProj A n x} := by
  ext y; exact mem_cylinder_range_iff

/-- Cylinder set on `Finset.range n` around `prependWord p x`. -/
theorem cylinder_range_prependWord {n : ℕ} (p : Fin n → A) (x : ℕ → A) :
    cylinder (Finset.range n) (prependWord p x) =
      {y | TauCeti.Probability.prefixProj A n y = p} := by
  ext y; simp [mem_cylinder_range_iff, prefixProj_prependWord]

/-- Length of initial agreement `κ(x, y) = sup {n ≥ 0 : ι_n(x) = ι_n(y)} ∈ ℕ∞`. -/
@[expose] noncomputable def agreementLength (x y : ℕ → A) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) < n → x k = y k}

/-- Definitional expansion of `agreementLength`. -/
theorem agreementLength_def (x y : ℕ → A) :
    agreementLength x y = sSup {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) < n → x k = y k} := rfl

@[simp]
theorem agreementLength_self (x : ℕ → A) : agreementLength x x = ⊤ := by
  rw [agreementLength_def, sSup_eq_top]
  intro b hb
  exact ⟨⊤, fun _ _ ↦ rfl, hb⟩

/-- A natural number `n` bounds `agreementLength x y` from below iff `prefixProj n` agrees. -/
theorem coe_le_agreementLength_iff {n : ℕ} {x y : ℕ → A} :
    (n : ℕ∞) ≤ agreementLength x y ↔
      TauCeti.Probability.prefixProj A n x = TauCeti.Probability.prefixProj A n y := by
  constructor
  · intro h
    ext ⟨k, hk⟩
    have hlt : (k : ℕ∞) < sSup {m : ℕ∞ | ∀ j : ℕ, (j : ℕ∞) < m → x j = y j} :=
      lt_of_lt_of_le (Nat.cast_lt.mpr hk) h
    obtain ⟨m, hm, hkm⟩ := lt_sSup_iff.mp hlt
    exact hm k hkm
  · intro h
    refine le_sSup fun k hk ↦ ?_
    have hk' : k < n := Nat.cast_lt.mp hk
    exact congrFun h ⟨k, hk'⟩

/-- Symmetry of `agreementLength`. -/
theorem agreementLength_comm (x y : ℕ → A) : agreementLength x y = agreementLength y x := by
  simp only [agreementLength_def]
  congr 1; ext n
  exact ⟨fun h k hk ↦ (h k hk).symm, fun h k hk ↦ (h k hk).symm⟩

/-- Infinite agreement holds iff the two sequences are equal. -/
theorem agreementLength_eq_top_iff {x y : ℕ → A} : agreementLength x y = ⊤ ↔ x = y := by
  constructor
  · intro h
    ext n
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ agreementLength x y := h ▸ le_top
    exact congrFun (coe_le_agreementLength_iff.mp hle) ⟨n, Nat.lt_succ_self n⟩
  · rintro rfl; exact agreementLength_self x

/-- Prepending a common symbol increases `agreementLength` by `1`. -/
theorem agreementLength_prependSymbol (a : A) (x y : ℕ → A) :
    agreementLength (prependSymbol a x) (prependSymbol a y) = agreementLength x y + 1 := by
  apply le_antisymm
  · rw [agreementLength_def, sSup_le_iff]
    intro m hm
    cases m with
    | top =>
      have heq : prependSymbol a x = prependSymbol a y :=
        agreementLength_eq_top_iff.mp (eq_top_iff.mpr (le_sSup hm))
      have hxy : x = y := by
        simpa [shift_prependSymbol] using congrArg (TauCeti.Probability.shift A) heq
      subst hxy; simp
    | coe m =>
      cases m with
      | zero => simp
      | succ m =>
        have hm' : (m : ℕ∞) ≤ agreementLength x y := by
          refine le_sSup fun k hk ↦ ?_
          simpa using hm (k + 1) (Nat.cast_lt.mpr (Nat.succ_lt_succ (Nat.cast_lt.mp hk)))
        rw [Nat.cast_add, Nat.cast_one]
        gcongr
  · cases h : agreementLength x y with
    | top =>
      have hxy : x = y := agreementLength_eq_top_iff.mp h
      subst hxy; simp
    | coe m =>
      norm_cast
      rw [coe_le_agreementLength_iff]
      ext ⟨k, hk⟩
      cases k with
      | zero => rfl
      | succ k =>
        have hpref := coe_le_agreementLength_iff.mp (h ▸ le_rfl : (m : ℕ∞) ≤ agreementLength x y)
        exact congrFun hpref ⟨k, Nat.succ_lt_succ_iff.mp hk⟩

/-- Prepending a common word of length `b` increases `agreementLength` by `b`. -/
theorem agreementLength_prependWord {b : ℕ} (p : Fin b → A) (x y : ℕ → A) :
    agreementLength (prependWord p x) (prependWord p y) = agreementLength x y + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prependWord_succ, prependWord_succ, agreementLength_prependSymbol,
      ih (Fin.tail p), Nat.cast_add, Nat.cast_one, ← add_assoc]

/-- Shifting `r ≤ m` times decreases the guaranteed prefix agreement from `m` to `m - r`. -/
theorem coe_sub_le_agreementLength_shift_iterate {tx tx' : ℕ → A} {m r : ℕ}
    (hm : (m : ℕ∞) ≤ agreementLength tx tx') (hr : r ≤ m) :
    ((m - r : ℕ) : ℕ∞) ≤
      agreementLength ((TauCeti.Probability.shift A)^[r] tx)
        ((TauCeti.Probability.shift A)^[r] tx') := by
  rw [coe_le_agreementLength_iff] at hm ⊢
  ext ⟨i, hi⟩
  simp only [TauCeti.Probability.prefixProj_apply, shift_iterate_apply]
  exact congrFun hm ⟨i + r, by omega⟩

/-- Variation of order `n`, `var_n f = sup {|f(x) - f(y)| : κ(x, y) ≥ n}`. -/
@[expose] noncomputable def variation (n : ℕ) (f : (ℕ → A) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : ℕ → A, (n : ℕ∞) ≤ agreementLength x y ∧ r = |f x - f y|}

/-- Definitional expansion of `variation`. -/
theorem variation_def (n : ℕ) (f : (ℕ → A) → ℝ) :
    variation n f =
      sSup {r : ℝ | ∃ x y : ℕ → A, (n : ℕ∞) ≤ agreementLength x y ∧ r = |f x - f y|} := rfl

section TopologicalShift

variable [TopologicalSpace A]

/-- Continuity of `TauCeti.Probability.shift A`. -/
theorem continuous_pathShift : Continuous (TauCeti.Probability.shift A) :=
  continuous_pi fun i ↦ continuous_apply (i + 1)

/-- Continuity of `prependSymbol a`. -/
theorem continuous_prependSymbol (a : A) : Continuous (prependSymbol a) := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

/-- Continuity of `prependWord p`. -/
theorem continuous_prependWord {b : ℕ} (p : Fin b → A) : Continuous (prependWord p) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i < b
  · simpa [prependWord_of_lt _ _ hi] using continuous_const
  · simpa [prependWord_of_ge _ _ (not_lt.mp hi)] using continuous_apply (i - b)

/-- Continuity of `TauCeti.Probability.prefixProj A n`. -/
theorem continuous_prefixProj (n : ℕ) : Continuous (TauCeti.Probability.prefixProj A n) :=
  continuous_pi fun i ↦ continuous_apply i.val

/-- Boundedness of the difference set defining `variation n f` for continuous `f` on compact
`ℕ → A`. -/
theorem bddAbove_variation_of_continuous [CompactSpace A] {f : (ℕ → A) → ℝ}
    (hf : Continuous f) (n : ℕ) :
    BddAbove {r : ℝ | ∃ x y : ℕ → A, (n : ℕ∞) ≤ agreementLength x y ∧ r = |f x - f y|} := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  refine ⟨2 * M, ?_⟩
  rintro r ⟨x, y, _, rfl⟩
  have hx : ‖f x‖ ≤ M := hM ⟨x, mem_univ x, rfl⟩
  have hy : ‖f y‖ ≤ M := hM ⟨y, mem_univ y, rfl⟩
  rw [Real.norm_eq_abs] at hx hy
  calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ M + M := add_le_add hx hy
    _ = 2 * M := by ring

/-- Nonnegativity of `variation n f`. -/
theorem variation_nonneg [Nonempty A] [CompactSpace A] {f : (ℕ → A) → ℝ}
    (hf : Continuous f) (n : ℕ) : 0 ≤ variation n f := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let x₀ : ℕ → A := fun _ ↦ a
  have hmem : (0 : ℝ) ∈
      {r : ℝ | ∃ x y : ℕ → A, (n : ℕ∞) ≤ agreementLength x y ∧ r = |f x - f y|} :=
    ⟨x₀, x₀, by simp, by simp⟩
  exact le_csSup (bddAbove_variation_of_continuous hf n) hmem

/-- Pointwise bound `|f x - f y| ≤ variation n f` when `n ≤ agreementLength x y`. -/
theorem abs_sub_le_variation [CompactSpace A] {f : (ℕ → A) → ℝ} (hf : Continuous f)
    {n : ℕ} {x y : ℕ → A} (hxy : (n : ℕ∞) ≤ agreementLength x y) :
    |f x - f y| ≤ variation n f :=
  le_csSup (bddAbove_variation_of_continuous hf n) ⟨x, y, hxy, rfl⟩

/-- `variation n f` is antitone in `n`. -/
theorem variation_antitone [Nonempty A] [CompactSpace A] {f : (ℕ → A) → ℝ} (hf : Continuous f) :
    Antitone (fun n ↦ variation n f) := by
  intro m n hmn
  obtain ⟨a⟩ := ‹Nonempty A›
  let x₀ : ℕ → A := fun _ ↦ a
  refine csSup_le ⟨0, x₀, x₀, by simp, by simp⟩ ?_
  rintro r ⟨x, y, hxy, rfl⟩
  exact abs_sub_le_variation hf ((Nat.cast_le.mpr hmn).trans hxy)

end TopologicalShift

section MeasurableShift

variable [MeasurableSpace A]

/-- Measurability of `prependSymbol a`. -/
theorem measurable_prependSymbol (a : A) : Measurable (prependSymbol a) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  cases i with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

/-- Measurability of `prependWord p`. -/
theorem measurable_prependWord {b : ℕ} (p : Fin b → A) : Measurable (prependWord p) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i < b
  · simp [prependWord_of_lt _ _ hi]
  · simpa [prependWord_of_ge _ _ (not_lt.mp hi)] using measurable_pi_apply (i - b)

/-- Distinct probability (or equal-mass finite) measures on `ℕ → A` with countable alphabet
separate on some finite prefix cylinder `{x | prefixProj A n x = p}`. -/
theorem exists_prefixProj_ne [Countable A] [MeasurableSingletonClass A]
    {μ₁ μ₂ : Measure (ℕ → A)} [IsFiniteMeasure μ₁] (huniv : μ₁ univ = μ₂ univ) (hne : μ₁ ≠ μ₂) :
    ∃ (n : ℕ) (p : Fin n → A),
      μ₁ {x | TauCeti.Probability.prefixProj A n x = p} ≠
        μ₂ {x | TauCeti.Probability.prefixProj A n x = p} := by
  by_contra hall
  push Not at hall
  let C : Set (Set (ℕ → A)) :=
    {s | ∃ (n : ℕ) (p : Fin n → A), s = {x | TauCeti.Probability.prefixProj A n x = p}}
  have hpi : IsPiSystem C := by
    rintro _ ⟨n₁, p₁, rfl⟩ _ ⟨n₂, p₂, rfl⟩ hne_inter
    let m := max n₁ n₂
    by_cases hcompat : ∀ (i : ℕ) (h1 : i < n₁) (h2 : i < n₂), p₁ ⟨i, h1⟩ = p₂ ⟨i, h2⟩
    · let p : Fin m → A :=
        fun i ↦ if h1 : i.val < n₁ then p₁ ⟨i.val, h1⟩ else p₂ ⟨i.val, by omega⟩
      refine ⟨m, p, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, funext_iff, TauCeti.Probability.prefixProj_apply]
      constructor
      · rintro ⟨hx₁, hx₂⟩ ⟨i, hi⟩
        by_cases h1 : i < n₁
        · have hp_eq : p ⟨i, hi⟩ = p₁ ⟨i, h1⟩ := dite_eq_left h1
          rw [hp_eq]
          exact hx₁ ⟨i, h1⟩
        · have h2 : i < n₂ := by omega
          have hp_eq : p ⟨i, hi⟩ = p₂ ⟨i, h2⟩ := dite_eq_right h1
          rw [hp_eq]
          exact hx₂ ⟨i, h2⟩
      · intro hx
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · have hm : i < m := by omega
          have hxi := hx ⟨i, hm⟩
          have hp_eq : p ⟨i, hm⟩ = p₁ ⟨i, hi⟩ := dite_eq_left hi
          rwa [hp_eq] at hxi
        · have hm : i < m := by omega
          have hxi := hx ⟨i, hm⟩
          by_cases h1 : i < n₁
          · have hp_eq : p ⟨i, hm⟩ = p₁ ⟨i, h1⟩ := dite_eq_left h1
            rw [hp_eq] at hxi
            exact hxi.trans (hcompat i h1 hi)
          · have hp_eq : p ⟨i, hm⟩ = p₂ ⟨i, hi⟩ := dite_eq_right h1
            rwa [hp_eq] at hxi
    · push Not at hcompat
      obtain ⟨i, h1, h2, hne_i⟩ := hcompat
      have hempty :
          {x : ℕ → A | TauCeti.Probability.prefixProj A n₁ x = p₁} ∩
            {x : ℕ → A | TauCeti.Probability.prefixProj A n₂ x = p₂} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx₁ hx₂
        exact hne_i ((congrFun hx₁ ⟨i, h1⟩).symm.trans (congrFun hx₂ ⟨i, h2⟩))
      rw [hempty] at hne_inter
      exact False.elim (hne_inter.ne_empty rfl)
  have hgen : (inferInstance : MeasurableSpace (ℕ → A)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨i, U, -, rfl⟩
      have hdecomp : (Function.eval i ⁻¹' U : Set (ℕ → A)) =
          ⋃ p ∈ {p : Fin (i + 1) → A | p ⟨i, Nat.lt_succ_self i⟩ ∈ U},
            {x : ℕ → A | TauCeti.Probability.prefixProj A (i + 1) x = p} := by
        ext x
        simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · intro hx
          refine ⟨TauCeti.Probability.prefixProj A (i + 1) x, ?_, rfl⟩
          simpa only [TauCeti.Probability.prefixProj_apply] using hx
        · rintro ⟨p, hp, rfl⟩
          exact hp
      rw [hdecomp]
      exact MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨i + 1, p, rfl⟩
    · rintro s ⟨n, p, rfl⟩
      exact (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton p)
  exact hne (ext_of_generate_finite C hgen hpi (fun s ⟨n, p, hs⟩ ↦ hs ▸ hall n p) huniv)

end MeasurableShift

end SymbolicShift

/-! ### Doeblin Functions, Transfer Operators, `g`-Chains, and Doeblin Measures -/

section DoeblinDefinitions

variable {A : Type*} [Fintype A]

/-- A continuous normalized nonnegative weight `g : (ℕ → A) → ℝ` with
`∑ a : A, g (prependSymbol a x) = 1` for all `x` (Doeblin function / `g`-function). -/
@[expose] def IsDoeblinFunction [TopologicalSpace A] (g : (ℕ → A) → ℝ) : Prop :=
  Continuous g ∧ (∀ x : ℕ → A, 0 ≤ g x) ∧
    (∀ x : ℕ → A, ∑ a : A, g (prependSymbol a x) = 1)

/-- Definitional expansion of `IsDoeblinFunction`. -/
theorem isDoeblinFunction_def [TopologicalSpace A] (g : (ℕ → A) → ℝ) :
    IsDoeblinFunction g = (Continuous g ∧ (∀ x : ℕ → A, 0 ≤ g x) ∧
      (∀ x : ℕ → A, ∑ a : A, g (prependSymbol a x) = 1)) := rfl

@[simp]
theorem isDoeblinFunction_iff [TopologicalSpace A] {g : (ℕ → A) → ℝ} :
    IsDoeblinFunction g ↔ Continuous g ∧ (∀ x : ℕ → A, 0 ≤ g x) ∧
      (∀ x : ℕ → A, ∑ a : A, g (prependSymbol a x) = 1) := Iff.rfl

theorem IsDoeblinFunction.continuous [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) : Continuous g := hg.1

theorem IsDoeblinFunction.nonneg [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) (x : ℕ → A) : 0 ≤ g x := hg.2.1 x

theorem IsDoeblinFunction.sum_prependSymbol [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) (x : ℕ → A) : ∑ a : A, g (prependSymbol a x) = 1 := hg.2.2 x

theorem IsDoeblinFunction.le_one [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) (x : ℕ → A) : g x ≤ 1 := by
  have hsum := hg.sum_prependSymbol (TauCeti.Probability.shift A x)
  have hle : g (prependSymbol (x 0) (TauCeti.Probability.shift A x)) ≤
      ∑ a : A, g (prependSymbol a (TauCeti.Probability.shift A x)) :=
    Finset.single_le_sum (f := fun a : A ↦ g (prependSymbol a (TauCeti.Probability.shift A x)))
      (fun a _ ↦ hg.nonneg _) (Finset.mem_univ (x 0))
  simpa [hsum] using hle

/-- A **regular Doeblin function** is a strictly positive Doeblin function `g > 0`. -/
@[expose] def IsRegularDoeblinFunction [TopologicalSpace A] (g : (ℕ → A) → ℝ) : Prop :=
  IsDoeblinFunction g ∧ ∀ x : ℕ → A, 0 < g x

/-- Definitional expansion of `IsRegularDoeblinFunction`. -/
theorem isRegularDoeblinFunction_def [TopologicalSpace A] (g : (ℕ → A) → ℝ) :
    IsRegularDoeblinFunction g = (IsDoeblinFunction g ∧ ∀ x : ℕ → A, 0 < g x) := rfl

@[simp]
theorem isRegularDoeblinFunction_iff [TopologicalSpace A] {g : (ℕ → A) → ℝ} :
    IsRegularDoeblinFunction g ↔ IsDoeblinFunction g ∧ ∀ x : ℕ → A, 0 < g x := Iff.rfl

theorem IsRegularDoeblinFunction.isDoeblinFunction [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsRegularDoeblinFunction g) : IsDoeblinFunction g := hg.1

theorem IsRegularDoeblinFunction.pos [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsRegularDoeblinFunction g) (x : ℕ → A) : 0 < g x := hg.2 x

theorem IsRegularDoeblinFunction.exists_pos_le [TopologicalSpace A]
    [Nonempty A] {g : (ℕ → A) → ℝ} (hg : IsRegularDoeblinFunction g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℕ → A, δ ≤ g x := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hg.isDoeblinFunction.continuous.continuousOn
  exact ⟨g x₀, hg.pos x₀, fun x ↦ hx₀ (mem_univ x)⟩

/-- Ruelle–Doeblin transfer operator `L_g f(x) = ∑ a : A, g (ax) * f (ax)`. -/
@[expose] def transferOp (g : (ℕ → A) → ℝ) (f : (ℕ → A) → ℝ) (x : ℕ → A) : ℝ :=
  ∑ a : A, g (prependSymbol a x) * f (prependSymbol a x)

/-- Definitional expansion of `transferOp`. -/
theorem transferOp_def (g : (ℕ → A) → ℝ) (f : (ℕ → A) → ℝ) (x : ℕ → A) :
    transferOp g f x = ∑ a : A, g (prependSymbol a x) * f (prependSymbol a x) := rfl

@[simp]
theorem transferOp_apply (g : (ℕ → A) → ℝ) (f : (ℕ → A) → ℝ) (x : ℕ → A) :
    transferOp g f x = ∑ a : A, g (prependSymbol a x) * f (prependSymbol a x) := rfl

/-- Continuity of `transferOp g f` when `g` and `f` are continuous. -/
theorem continuous_transferOp [TopologicalSpace A] {g f : (ℕ → A) → ℝ}
    (hg : Continuous g) (hf : Continuous f) : Continuous (transferOp g f) := by
  classical
  have hdef : transferOp g f = fun x ↦ ∑ a : A, g (prependSymbol a x) * f (prependSymbol a x) :=
    funext (transferOp_apply g f)
  rw [hdef]
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hg.comp (continuous_prependSymbol a)).mul (hf.comp (continuous_prependSymbol a))).add ih

section KernelAndMeasures

variable [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- One-step Markov transition kernel `x ↦ ∑ a : A, g(ax) • δ_{ax}` of a Doeblin function `g`. -/
@[expose] noncomputable def transferKernel (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    ProbabilityTheory.Kernel (ℕ → A) (ℕ → A) where
  toFun x := Measure.sum fun a : A ↦
    ENNReal.ofReal (g (prependSymbol a x)) • Measure.dirac (prependSymbol a x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [Measure.sum_apply _ hs, tsum_fintype, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    refine Finset.measurable_sum _ fun a _ ↦ ?_
    refine (ENNReal.measurable_ofReal.comp
      (hg.continuous.measurable.comp (measurable_prependSymbol a))).mul ?_
    exact measurable_const.indicator ((measurable_prependSymbol a) hs)

/-- Evaluation formula for `transferKernel`. -/
theorem transferKernel_apply (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (x : ℕ → A) :
    transferKernel g hg x = Measure.sum fun a : A ↦
      ENNReal.ofReal (g (prependSymbol a x)) • Measure.dirac (prependSymbol a x) := rfl

instance isMarkovKernel_transferKernel (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    IsMarkovKernel (transferKernel g hg) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    rw [transferKernel_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hg.nonneg _), hg.sum_prependSymbol,
      ENNReal.ofReal_one]

/-- Dual transfer operator `L_g^* μ = μ.bind (transferKernel g hg)` on measures. -/
@[expose] noncomputable def dualTransferOp (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) : Measure (ℕ → A) :=
  μ.bind (transferKernel g hg)

/-- Definitional expansion of `dualTransferOp`. -/
theorem dualTransferOp_def (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (μ : Measure (ℕ → A)) :
    dualTransferOp g hg μ = μ.bind (transferKernel g hg) := rfl

instance isFiniteMeasure_dualTransferOp (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (dualTransferOp g hg μ) := by
  refine ⟨?_⟩
  rw [dualTransferOp_def, Measure.bind_apply MeasurableSet.univ (transferKernel g hg).aemeasurable]
  simp only [measure_univ, lintegral_one]
  exact measure_lt_top μ univ

instance isProbabilityMeasure_dualTransferOp (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (dualTransferOp g hg μ) := by
  refine ⟨?_⟩
  rw [dualTransferOp_def, Measure.bind_apply MeasurableSet.univ (transferKernel g hg).aemeasurable]
  simp only [measure_univ, lintegral_one]

/-- Lebesgue integral against `dualTransferOp g hg μ`. -/
theorem lintegral_dualTransferOp (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) {f : (ℕ → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(dualTransferOp g hg μ) =
      ∫⁻ x, ∑ a : A, ENNReal.ofReal (g (prependSymbol a x)) * f (prependSymbol a x) ∂μ := by
  rw [dualTransferOp_def, Measure.lintegral_bind (transferKernel g hg).aemeasurable
    hf.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [transferKernel_apply, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

private lemma integral_dualTransferOp_of_nonneg (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) [IsFiniteMeasure μ] {f : (ℕ → A) → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫ y, f y ∂(dualTransferOp g hg μ) = ∫ x, transferOp g f x ∂μ := by
  have hf_int_dual : Integrable f (dualTransferOp g hg μ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hf_int_op : Integrable (transferOp g f) μ :=
    (continuous_transferOp hg.continuous hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hop0 : ∀ x, 0 ≤ transferOp g f x := fun x ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hg.nonneg _) (hf0 _)
  have h1 : ENNReal.ofReal (∫ y, f y ∂(dualTransferOp g hg μ)) =
      ∫⁻ y, ENNReal.ofReal (f y) ∂(dualTransferOp g hg μ) :=
    ofReal_integral_eq_lintegral_ofReal hf_int_dual (ae_of_all _ hf0)
  have h2 : ENNReal.ofReal (∫ x, transferOp g f x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (transferOp g f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf_int_op (ae_of_all _ hop0)
  have hlint : ∫⁻ y, ENNReal.ofReal (f y) ∂(dualTransferOp g hg μ) =
      ∫⁻ x, ENNReal.ofReal (transferOp g f x) ∂μ := by
    rw [lintegral_dualTransferOp g hg μ (f := fun y ↦ ENNReal.ofReal (f y))
      (ENNReal.measurable_ofReal.comp hf.measurable)]
    refine lintegral_congr fun x ↦ ?_
    rw [transferOp_apply, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
      mul_nonneg (hg.nonneg _) (hf0 _))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.ofReal_mul (hg.nonneg _)]
  have h_enn : ENNReal.ofReal (∫ y, f y ∂(dualTransferOp g hg μ)) =
      ENNReal.ofReal (∫ x, transferOp g f x ∂μ) := by
    rw [h1, h2, hlint]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) (integral_nonneg hop0)).mp h_enn

/-- Duality identity `∫ f d(L_g^* μ) = ∫ L_g f dμ` for continuous observables `f`. -/
theorem integral_dualTransferOp (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) [IsFiniteMeasure μ] {f : (ℕ → A) → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(dualTransferOp g hg μ) = ∫ x, transferOp g f x ∂μ := by
  let fp : (ℕ → A) → ℝ := fun y ↦ max (f y) 0
  let fn : (ℕ → A) → ℝ := fun y ↦ max (-f y) 0
  have hfp_cont : Continuous fp := hf.max continuous_const
  have hfn_cont : Continuous fn := hf.neg.max continuous_const
  have hfp_int_dual : Integrable fp (dualTransferOp g hg μ) :=
    hfp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn_int_dual : Integrable fn (dualTransferOp g hg μ) :=
    hfn_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfp_int_op : Integrable (transferOp g fp) μ :=
    (continuous_transferOp hg.continuous hfp_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn_int_op : Integrable (transferOp g fn) μ :=
    (continuous_transferOp hg.continuous hfn_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmax : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
    · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]
  have hf_eq : f = fp - fn := by
    ext y; dsimp [fp, fn]; exact (hmax (f y)).symm
  have hop_eq : transferOp g f = transferOp g fp - transferOp g fn := by
    ext x
    simp only [Pi.sub_apply, transferOp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [fp, fn]; rw [← mul_sub, hmax]
  conv_lhs => rw [hf_eq]
  conv_rhs => rw [hop_eq]
  simp only [Pi.sub_apply]
  rw [integral_sub hfp_int_dual hfn_int_dual, integral_sub hfp_int_op hfn_int_op,
    integral_dualTransferOp_of_nonneg g hg μ hfp_cont (fun y ↦ le_max_right _ _),
    integral_dualTransferOp_of_nonneg g hg μ hfn_cont (fun y ↦ le_max_right _ _)]

/-- Pushing `dualTransferOp g hg μ` forward by `TauCeti.Probability.shift A` recovers `μ`. -/
theorem map_shift_dualTransferOp (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) :
    (dualTransferOp g hg μ).map (TauCeti.Probability.shift A) = μ := by
  ext s hs
  rw [Measure.map_apply TauCeti.Probability.measurable_shift hs, dualTransferOp_def,
    Measure.bind_apply (TauCeti.Probability.measurable_shift hs)
      (transferKernel g hg).aemeasurable]
  have hinner : ∀ x : ℕ → A,
      transferKernel g hg x (TauCeti.Probability.shift A ⁻¹' s) = s.indicator 1 x := by
    intro x
    rw [transferKernel_apply, Measure.sum_apply _ (TauCeti.Probability.measurable_shift hs),
      tsum_fintype]
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (TauCeti.Probability.measurable_shift hs)]
    by_cases hx : x ∈ s
    · have hind : ∀ a : A, (TauCeti.Probability.shift A ⁻¹' s).indicator
          (1 : (ℕ → A) → ℝ≥0∞) (prependSymbol a x) = 1 := fun a ↦ by
        simp [shift_prependSymbol, hx]
      simp_rw [hind, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hg.nonneg _), hg.sum_prependSymbol,
        ENNReal.ofReal_one, indicator_of_mem hx, Pi.one_apply]
    · have hind : ∀ a : A, (TauCeti.Probability.shift A ⁻¹' s).indicator
          (1 : (ℕ → A) → ℝ≥0∞) (prependSymbol a x) = 0 := fun a ↦ by
        simp [shift_prependSymbol, hx]
      simp_rw [hind, mul_zero, Finset.sum_const_zero, indicator_of_notMem hx]
  simp_rw [hinner]
  rw [lintegral_indicator_one hs]

/-- Joint law of `(shift A w, w)` under `dualTransferOp g hg μ`. -/
theorem dualTransferOp_pair_shift_id [DiscreteTopology A] (g : (ℕ → A) → ℝ)
    (hg : IsDoeblinFunction g) (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    (dualTransferOp g hg μ).map (fun w : ℕ → A ↦ (TauCeti.Probability.shift A w, w)) =
      μ ⊗ₘ transferKernel g hg := by
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  have hpair_meas : Measurable (fun w : ℕ → A ↦ (TauCeti.Probability.shift A w, w)) :=
    TauCeti.Probability.measurable_shift.prodMk measurable_id
  rw [Measure.map_apply hpair_meas (hE.prod hF), Measure.compProd_apply_prod hE hF,
    ← lintegral_indicator_one (hpair_meas (hE.prod hF)),
    lintegral_dualTransferOp g hg μ (measurable_one.indicator (hpair_meas (hE.prod hF)))]
  have hinner : ∀ x : ℕ → A,
      (∑ a : A, ENNReal.ofReal (g (prependSymbol a x)) *
        ((fun w : ℕ → A ↦ (TauCeti.Probability.shift A w, w)) ⁻¹' (E ×ˢ F)).indicator
          (1 : (ℕ → A) → ℝ≥0∞) (prependSymbol a x)) =
      E.indicator (fun y ↦ transferKernel g hg y F) x := by
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, transferKernel_apply, Measure.sum_apply _ hF, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hF]
      by_cases ha : prependSymbol a x ∈ F <;> simp [shift_prependSymbol, hx, ha]
    · rw [indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnot : prependSymbol a x ∉
          (fun w : ℕ → A ↦ (TauCeti.Probability.shift A w, w)) ⁻¹' (E ×ˢ F) :=
        fun h ↦ hx (by simpa [shift_prependSymbol] using h.1)
      rw [Set.indicator_of_notMem hnot, mul_zero]
  simp_rw [hinner]
  rw [lintegral_indicator hE]

/-- `g`-chain of age `n`: probability measure `μ` satisfying `μ = (L_g^*)^n (μ ∘ T^{-n})`. -/
@[expose] def isGChainOfAge (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (n : ℕ)
    (μ : Measure (ℕ → A)) : Prop :=
  IsProbabilityMeasure μ ∧
    (dualTransferOp g hg)^[n] (μ.map ((TauCeti.Probability.shift A)^[n])) = μ

/-- Definitional expansion of `isGChainOfAge`. -/
theorem isGChainOfAge_def (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (n : ℕ)
    (μ : Measure (ℕ → A)) :
    isGChainOfAge g hg n μ =
      (IsProbabilityMeasure μ ∧
        (dualTransferOp g hg)^[n] (μ.map ((TauCeti.Probability.shift A)^[n])) = μ) := rfl

@[simp]
theorem isGChainOfAge_iff {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {n : ℕ}
    {μ : Measure (ℕ → A)} :
    isGChainOfAge g hg n μ ↔
      IsProbabilityMeasure μ ∧
        (dualTransferOp g hg)^[n] (μ.map ((TauCeti.Probability.shift A)^[n])) = μ := Iff.rfl

/-- Infinite-age `g`-chain: probability measure in `isGChainOfAge g hg n` for every `n ≥ 1`. -/
@[expose] def isGChain (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (μ : Measure (ℕ → A)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n → isGChainOfAge g hg n μ

/-- Definitional expansion of `isGChain`. -/
theorem isGChain_def (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (μ : Measure (ℕ → A)) :
    isGChain g hg μ = (IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n → isGChainOfAge g hg n μ) := rfl

@[simp]
theorem isGChain_iff {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {μ : Measure (ℕ → A)} :
    isGChain g hg μ ↔ IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n → isGChainOfAge g hg n μ :=
  Iff.rfl

/-- A **Doeblin measure** (`g`-measure) is a probability measure fixed by `dualTransferOp g hg`. -/
@[expose] def IsDoeblinMeasure (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) : Prop :=
  IsProbabilityMeasure μ ∧ dualTransferOp g hg μ = μ

/-- Definitional expansion of `IsDoeblinMeasure`. -/
theorem isDoeblinMeasure_def (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (μ : Measure (ℕ → A)) :
    IsDoeblinMeasure g hg μ = (IsProbabilityMeasure μ ∧ dualTransferOp g hg μ = μ) := rfl

@[simp]
theorem isDoeblinMeasure_iff {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {μ : Measure (ℕ → A)} :
    IsDoeblinMeasure g hg μ ↔ IsProbabilityMeasure μ ∧ dualTransferOp g hg μ = μ := Iff.rfl

/-- Every Doeblin measure is shift-invariant. -/
theorem IsDoeblinMeasure.measurePreserving_shift {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g}
    {μ : Measure (ℕ → A)} (hμ : IsDoeblinMeasure g hg μ) :
    MeasurePreserving (TauCeti.Probability.shift A) μ μ := by
  have : IsProbabilityMeasure μ := hμ.1
  refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
  calc μ.map (TauCeti.Probability.shift A)
      = (dualTransferOp g hg μ).map (TauCeti.Probability.shift A) := by rw [hμ.2]
    _ = μ := map_shift_dualTransferOp g hg μ

/-- Every Doeblin measure is an infinite-age `g`-chain. -/
theorem IsDoeblinMeasure.isGChain {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g}
    {μ : Measure (ℕ → A)} (hμ : IsDoeblinMeasure g hg μ) : isGChain g hg μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hpow : ∀ n : ℕ, (dualTransferOp g hg)^[n] μ = μ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hμ.2]
  refine ⟨hμ.1, fun n _ ↦ ⟨hμ.1, ?_⟩⟩
  rw [(hμ.measurePreserving_shift.iterate n).map_eq, hpow n]

/-- A measure is a Doeblin measure iff it is shift-invariant and a `g`-chain of age `1`. -/
theorem isDoeblinMeasure_iff_measurePreserving_and_isGChainOfAge_one
    {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {μ : Measure (ℕ → A)} :
    IsDoeblinMeasure g hg μ ↔
      MeasurePreserving (TauCeti.Probability.shift A) μ μ ∧ isGChainOfAge g hg 1 μ := by
  constructor
  · intro hμ
    exact ⟨hμ.measurePreserving_shift, hμ.isGChain.2 1 le_rfl⟩
  · rintro ⟨hmp, hprob, hage⟩
    refine ⟨hprob, ?_⟩
    simpa [hmp.map_eq] using hage

/-- Scaling equivariance of `dualTransferOp`. -/
theorem dualTransferOp_smul (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (c : ℝ≥0∞) (μ : Measure (ℕ → A)) :
    dualTransferOp g hg (c • μ) = c • dualTransferOp g hg μ := by
  ext E hE
  rw [← lintegral_indicator_one hE, lintegral_dualTransferOp g hg (c • μ)
      (measurable_one.indicator hE), smul_apply, smul_eq_mul, ← lintegral_indicator_one hE,
    lintegral_dualTransferOp g hg μ (measurable_one.indicator hE),
    lintegral_smul_measure, smul_eq_mul]

/-- Shift-invariant restriction commutes with `dualTransferOp`. -/
theorem dualTransferOp_restrict_of_preimage_eq {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    (ν : Measure (ℕ → A)) {S : Set (ℕ → A)} (hS : MeasurableSet S)
    (hpre : TauCeti.Probability.shift A ⁻¹' S = S) :
    dualTransferOp g hg (ν.restrict S) = (dualTransferOp g hg ν).restrict S := by
  have hS_iff : ∀ (a : A) (x : ℕ → A), prependSymbol a x ∈ S ↔ x ∈ S := fun a x ↦ by
    have h1 : prependSymbol a x ∈ TauCeti.Probability.shift A ⁻¹' S ↔ prependSymbol a x ∈ S := by
      rw [hpre]
    rw [mem_preimage, shift_prependSymbol] at h1
    exact h1.symm
  ext E hE
  rw [Measure.restrict_apply hE]
  have hleft : dualTransferOp g hg (ν.restrict S) E =
      ∫⁻ x in S, ∑ a : A, ENNReal.ofReal (g (prependSymbol a x)) *
        E.indicator (1 : (ℕ → A) → ℝ≥0∞) (prependSymbol a x) ∂ν := by
    rw [← lintegral_indicator_one hE,
      lintegral_dualTransferOp g hg (ν.restrict S) (measurable_one.indicator hE)]
  have hright : dualTransferOp g hg ν (E ∩ S) =
      ∫⁻ x, ∑ a : A, ENNReal.ofReal (g (prependSymbol a x)) *
        (E ∩ S).indicator (1 : (ℕ → A) → ℝ≥0∞) (prependSymbol a x) ∂ν := by
    rw [← lintegral_indicator_one (hE.inter hS),
      lintegral_dualTransferOp g hg ν (measurable_one.indicator (hE.inter hS))]
  rw [hleft, hright, ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have haS : prependSymbol a x ∈ S := (hS_iff a x).mpr hx
    by_cases haE : prependSymbol a x ∈ E <;> simp [haE, haS]
  · rw [indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have haS : prependSymbol a x ∉ S := fun h ↦ hx ((hS_iff a x).mp h)
    have haES : prependSymbol a x ∉ E ∩ S := fun h ↦ haS h.2
    simp [haES]

/-- Restriction to a shift-invariant measurable set commutes with `(dualTransferOp g hg)^[n]`
acting on `(μ.map (shift^[n]))`, preserving `isGChain` after conditioning. -/
theorem isGChain_cond_of_preimage_eq {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {μ : Measure (ℕ → A)} (hμ : isGChain g hg μ) {S : Set (ℕ → A)} (hS : MeasurableSet S)
    (hpre : TauCeti.Probability.shift A ⁻¹' S = S) (hpos : μ S ≠ 0) :
    isGChain g hg (μ[|S]) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  have hprob : IsProbabilityMeasure (μ[|S]) := cond_isProbabilityMeasure (μ := μ) hpos
  have hpre_iter : ∀ k : ℕ, (TauCeti.Probability.shift A)^[k] ⁻¹' S = S := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Set.preimage_comp, hpre, ih]
  have hrestrict_map : ∀ k : ℕ,
      (μ.restrict S).map ((TauCeti.Probability.shift A)^[k]) =
        (μ.map ((TauCeti.Probability.shift A)^[k])).restrict S := by
    intro k
    ext E hE
    rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate k) hE,
      Measure.restrict_apply ((TauCeti.Probability.measurable_shift.iterate k) hE),
      Measure.restrict_apply hE,
      Measure.map_apply (TauCeti.Probability.measurable_shift.iterate k) (hE.inter hS)]
    congr 1
    rw [Set.preimage_inter, hpre_iter k]
  have hiter_restrict : ∀ (k : ℕ) (ν : Measure (ℕ → A)),
      (dualTransferOp g hg)^[k] (ν.restrict S) = ((dualTransferOp g hg)^[k] ν).restrict S := by
    intro k ν
    induction k generalizing ν with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        dualTransferOp_restrict_of_preimage_eq hg _ hS hpre]
  have hiter_smul : ∀ (k : ℕ) (c : ℝ≥0∞) (ν : Measure (ℕ → A)),
      (dualTransferOp g hg)^[k] (c • ν) = c • (dualTransferOp g hg)^[k] ν := by
    intro k c ν
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dualTransferOp_smul]
  refine ⟨hprob, fun n hn ↦ ⟨hprob, ?_⟩⟩
  rw [ProbabilityTheory.cond,
    Measure.map_smul _ (TauCeti.Probability.measurable_shift.iterate n).aemeasurable,
    hrestrict_map n, hiter_smul, hiter_restrict n, (hμ.2 n hn).2]

end KernelAndMeasures

end DoeblinDefinitions

/-! ### Two-Sided Extension of `g`-Chains -/

section TwoSidedGChain

/-- Two-sided realization `ℤ → A` assembled from a forward Markov trajectory `ℕ → (ℕ → A)`
whose coordinate `0` records the past `j ≤ 0` (`j = -d ↦ ω 0 d`) and whose steps `n ≥ 1` expose
future symbols `j = n ↦ ω n 0`. -/
@[expose] def twoSidedPath {A : Type*} (ω : ℕ → (ℕ → A)) (j : ℤ) : A :=
  match j with
  | Int.ofNat n => (ω n) 0
  | Int.negSucc m => (ω 0) (m + 1)

@[simp]
theorem twoSidedPath_ofNat {A : Type*} (ω : ℕ → (ℕ → A)) (n : ℕ) :
    twoSidedPath ω (n : ℤ) = (ω n) 0 := rfl

@[simp]
theorem twoSidedPath_negSucc {A : Type*} (ω : ℕ → (ℕ → A)) (m : ℕ) :
    twoSidedPath ω (Int.negSucc m) = (ω 0) (m + 1) := rfl

/-- Measurability of `twoSidedPath`. -/
theorem measurable_twoSidedPath {A : Type*} [MeasurableSpace A] :
    Measurable (twoSidedPath (A := A)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  cases j with
  | ofNat n =>
    exact (measurable_pi_apply 0).comp (measurable_pi_apply n)
  | negSucc m =>
    exact (measurable_pi_apply (m + 1)).comp (measurable_pi_apply 0)

/-- Projection `ℤ → A` onto the nonpositive-time one-sided history `d ↦ z (-d)`. -/
@[expose] def twoSidedBackwardProj {A : Type*} (z : ℤ → A) (d : ℕ) : A :=
  z (-(d : ℤ))

@[simp]
theorem twoSidedBackwardProj_apply {A : Type*} (z : ℤ → A) (d : ℕ) :
    twoSidedBackwardProj z d = z (-(d : ℤ)) := rfl

/-- Measurability of `twoSidedBackwardProj`. -/
theorem measurable_twoSidedBackwardProj {A : Type*} [MeasurableSpace A] :
    Measurable (twoSidedBackwardProj (A := A)) :=
  measurable_pi_iff.mpr fun d ↦ measurable_pi_apply (-(d : ℤ))

/-- Evaluating `twoSidedBackwardProj` on `twoSidedPath ω` recovers the initial state `ω 0`. -/
theorem twoSidedBackwardProj_comp_twoSidedPath {A : Type*} (ω : ℕ → (ℕ → A)) :
    twoSidedBackwardProj (twoSidedPath ω) = ω 0 := by
  ext d
  cases d with
  | zero => rfl
  | succ m => rfl

/-- Canonical two-sided extension law on `ℤ → A` associated with a `g`-chain `μ` via the
forward Markov trajectory `markovChainLaw μ (transferKernel g hg)`. -/
@[expose] noncomputable def twoSidedGChainLaw {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) : Measure (ℤ → A) :=
  (TauCeti.Probability.markovChainLaw μ (transferKernel g hg)).map twoSidedPath

/-- Definitional expansion of `twoSidedGChainLaw`. -/
theorem twoSidedGChainLaw_def {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) :
    twoSidedGChainLaw g hg μ =
      (TauCeti.Probability.markovChainLaw μ (transferKernel g hg)).map twoSidedPath := rfl

instance isProbabilityMeasure_twoSidedGChainLaw {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (twoSidedGChainLaw g hg μ) :=
  ⟨by rw [twoSidedGChainLaw_def, Measure.map_apply measurable_twoSidedPath MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The nonpositive-time projection `twoSidedBackwardProj` pushes `twoSidedGChainLaw g hg μ` back
to `μ`. -/
theorem map_twoSidedBackwardProj_twoSidedGChainLaw {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) :
    (twoSidedGChainLaw g hg μ).map twoSidedBackwardProj = μ := by
  rw [twoSidedGChainLaw_def,
    Measure.map_map measurable_twoSidedBackwardProj measurable_twoSidedPath]
  have hcomp : twoSidedBackwardProj ∘ twoSidedPath = fun ω : ℕ → (ℕ → A) ↦ ω 0 :=
    funext twoSidedBackwardProj_comp_twoSidedPath
  rw [hcomp, TauCeti.Probability.markovChainLaw_map_eval_zero]

end TwoSidedGChain

/-! ### Berger–Hoffman–Sidoravicius (BHS) Rules, Involutions, and Block Predicates -/

section BHSDefinitions

/-- Four-letter BHS alphabet `{0, 1} × {-1, 1}` represented as `Bool × Bool`. -/
abbrev BHSAlphabet : Type := Bool × Bool

/-- Coordinate-wise spin-flip involution `M((y_i, x_i)) = (y_i, !x_i)` on `ℕ → BHSAlphabet`. -/
@[expose] def bhsInvM : (ℕ → BHSAlphabet) ≃ₜ (ℕ → BHSAlphabet) where
  toFun z i := ((z i).1, !(z i).2)
  invFun z i := ((z i).1, !(z i).2)
  left_inv z := by ext i <;> simp
  right_inv z := by ext i <;> simp
  continuous_toFun := continuous_pi fun i ↦
    Continuous.comp
      (continuous_of_discreteTopology (f := fun p : BHSAlphabet ↦ (p.1, !p.2)))
      (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    Continuous.comp
      (continuous_of_discreteTopology (f := fun p : BHSAlphabet ↦ (p.1, !p.2)))
      (continuous_apply i)

@[simp]
theorem bhsInvM_apply (z : ℕ → BHSAlphabet) (i : ℕ) :
    bhsInvM z i = ((z i).1, !(z i).2) := rfl

/-- Alternating spin-flip involution `F((y_i, x_i)) = (y_i, (-1)^i x_i)` on
`ℕ → BHSAlphabet`. -/
@[expose] def bhsInvF : (ℕ → BHSAlphabet) ≃ₜ (ℕ → BHSAlphabet) where
  toFun z i := ((z i).1, if Odd i then !(z i).2 else (z i).2)
  invFun z i := ((z i).1, if Odd i then !(z i).2 else (z i).2)
  left_inv z := by
    ext i
    · rfl
    · dsimp only
      by_cases hi : Odd i <;> simp [hi]
  right_inv z := by
    ext i
    · rfl
    · dsimp only
      by_cases hi : Odd i <;> simp [hi]
  continuous_toFun := continuous_pi fun i ↦
    Continuous.comp
      (continuous_of_discreteTopology
        (f := fun p : BHSAlphabet ↦ (p.1, if Odd i then !p.2 else p.2)))
      (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    Continuous.comp
      (continuous_of_discreteTopology
        (f := fun p : BHSAlphabet ↦ (p.1, if Odd i then !p.2 else p.2)))
      (continuous_apply i)

@[simp]
theorem bhsInvF_apply (z : ℕ → BHSAlphabet) (i : ℕ) :
    bhsInvF z i = ((z i).1, if Odd i then !(z i).2 else (z i).2) := rfl

theorem bhsInvM_comp_self :
    (bhsInvM : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet)) ∘ bhsInvM = id := by
  ext z i <;> simp

theorem bhsInvF_comp_self :
    (bhsInvF : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet)) ∘ bhsInvF = id := by
  ext z i
  · rfl
  · simp only [Function.comp_apply, bhsInvF_apply, id_eq]
    by_cases hi : Odd i <;> simp [hi]

theorem bhsInvF_ne_bhsInvM : bhsInvF ≠ bhsInvM := by
  intro h
  have h0 := congrArg (fun H : (ℕ → BHSAlphabet) ≃ₜ (ℕ → BHSAlphabet) ↦
    (H (fun _ ↦ (false, false)) 0).2) h
  simp at h0

theorem bhsInvM_comp_bhsInvF :
    (bhsInvM : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet)) ∘ bhsInvF = bhsInvF ∘ bhsInvM := by
  ext z i
  · rfl
  · simp only [Function.comp_apply, bhsInvM_apply, bhsInvF_apply]
    by_cases hi : Odd i <;> simp [hi]

theorem bhsInvM_comp_shift :
    (bhsInvM : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet)) ∘ TauCeti.Probability.shift BHSAlphabet =
      TauCeti.Probability.shift BHSAlphabet ∘ bhsInvM := by
  ext z i <;> rfl

theorem bhsInvF_comp_shift :
    (bhsInvF : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet)) ∘ TauCeti.Probability.shift BHSAlphabet =
      bhsInvM ∘ TauCeti.Probability.shift BHSAlphabet ∘ bhsInvF := by
  ext z i
  · rfl
  · simp only [Function.comp_apply, bhsInvF_apply, bhsInvM_apply, TauCeti.Probability.shift_apply]
    by_cases hi : Odd i
    · obtain ⟨m, rfl⟩ := hi
      have hsucc : ¬ Odd (2 * m + 1 + 1) := by rintro ⟨k, hk⟩; omega
      simp [hsucc]
    · have hsucc : Odd (i + 1) := Nat.odd_add_one.mpr hi
      simp [hi, hsucc]

/-- Signed sum of Boolean spins (`true ↦ +1`, `false ↦ -1`) over a finite index set `S`. -/
@[expose] def spinSum {ι : Type*} (x : ι → Bool) (S : Finset ι) : ℤ :=
  ∑ k ∈ S, if x k then (1 : ℤ) else -1

/-- Definitional expansion of `spinSum`. -/
theorem spinSum_def {ι : Type*} (x : ι → Bool) (S : Finset ι) :
    spinSum x S = ∑ k ∈ S, if x k then (1 : ℤ) else -1 := rfl

private lemma spinSum_parity {ι : Type*} (x : ι → Bool) (S : Finset ι) :
    (Even S.card → Even (spinSum x S)) ∧ (Odd S.card → Odd (spinSum x S)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [spinSum_def]
  | @insert a S' ha ih =>
    rw [Finset.card_insert_of_notMem ha, spinSum_def, Finset.sum_insert ha]
    change (Even (S'.card + 1) → Even ((if x a then (1 : ℤ) else -1) + spinSum x S')) ∧
      (Odd (S'.card + 1) → Odd ((if x a then (1 : ℤ) else -1) + spinSum x S'))
    constructor
    · intro hev
      have hodd_card : Odd S'.card := by
        rcases Nat.even_or_odd S'.card with h | h
        · obtain ⟨m, hm⟩ := h; obtain ⟨k, hk⟩ := hev; omega
        · exact h
      obtain ⟨r, hr⟩ := ih.2 hodd_card
      cases x a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine ⟨r, ?_⟩; rw [hr]; ring
      · refine ⟨r + 1, ?_⟩; rw [hr]; ring
    · intro hodd
      have hev_card : Even S'.card := by
        rcases Nat.even_or_odd S'.card with h | h
        · exact h
        · obtain ⟨m, hm⟩ := h; obtain ⟨k, hk⟩ := hodd; omega
      obtain ⟨r, hr⟩ := ih.1 hev_card
      cases x a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine ⟨r - 1, ?_⟩; rw [hr]; ring
      · refine ⟨r, ?_⟩; rw [hr]; ring

/-- Any odd-cardinality finite set of Boolean spins has nonzero signed sum. -/
theorem odd_card_spinSum_ne_zero {ι : Type*} {x : ι → Bool} {S : Finset ι} (hS : Odd S.card) :
    spinSum x S ≠ 0 := by
  obtain ⟨r, hr⟩ := (spinSum_parity x S).2 hS
  omega

/-- Majority sign `sign(∑_{k ∈ S} x_k) ∈ {-1, 0, 1}` of Boolean spins on a finite set `S`. -/
@[expose] def majoritySign {ι : Type*} (x : ι → Bool) (S : Finset ι) : ℤ :=
  Int.sign (spinSum x S)

/-- Definitional expansion of `majoritySign`. -/
theorem majoritySign_def {ι : Type*} (x : ι → Bool) (S : Finset ι) :
    majoritySign x S = Int.sign (spinSum x S) := rfl

/-- Congruence of `majoritySign` under agreement on `S`. -/
theorem majoritySign_congr {ι : Type*} {x₁ x₂ : ι → Bool} {S : Finset ι}
    (h : ∀ k ∈ S, x₁ k = x₂ k) : majoritySign x₁ S = majoritySign x₂ S := by
  simp only [majoritySign_def, spinSum_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Any odd-cardinality finite set of Boolean spins has nonzero `majoritySign` in `{-1, 1}`. -/
theorem majoritySign_mem_of_odd {ι : Type*} (x : ι → Bool) {S : Finset ι} (hS : Odd S.card) :
    majoritySign x S = 1 ∨ majoritySign x S = -1 := by
  have hne : spinSum x S ≠ 0 := odd_card_spinSum_ne_zero hS
  rw [majoritySign_def]
  rcases lt_trichotomy (spinSum x S) 0 with hlt | heq | hgt
  · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
  · exact absurd heq hne
  · exact Or.inl (Int.sign_eq_one_of_pos hgt)

/-- BHS transition weight `g(z)` induced by the selector `S : (ℕ → Bool) → Finset ℕ` and bias
`ξ : (ℕ → Bool) → ℝ`. -/
@[expose] noncomputable def bhsTransitionFun (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ)
    (z : ℕ → BHSAlphabet) : ℝ :=
  let yTail : ℕ → Bool := fun k ↦ (z (k + 1)).1
  let S₀ := S yTail
  let ξ₀ := ξ yTail
  if S₀ = ∅ then (1 / 4 : ℝ)
  else
    let s := spinSum (fun k ↦ (z k).2) S₀
    if (0 < s ∧ (z 0).2 = true) ∨ (s < 0 ∧ (z 0).2 = false) then (1 / 2 : ℝ) * ξ₀
    else if (0 < s ∧ (z 0).2 = false) ∨ (s < 0 ∧ (z 0).2 = true) then (1 / 2 : ℝ) * (1 - ξ₀)
    else (1 / 4 : ℝ)

/-- Definitional expansion of `bhsTransitionFun`. -/
theorem bhsTransitionFun_def (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ) :
    bhsTransitionFun S ξ = fun z ↦
      let yTail : ℕ → Bool := fun k ↦ (z (k + 1)).1
      let S₀ := S yTail
      let ξ₀ := ξ yTail
      if S₀ = ∅ then (1 / 4 : ℝ)
      else
        let s := spinSum (fun k ↦ (z k).2) S₀
        if (0 < s ∧ (z 0).2 = true) ∨ (s < 0 ∧ (z 0).2 = false) then (1 / 2 : ℝ) * ξ₀
        else if (0 < s ∧ (z 0).2 = false) ∨ (s < 0 ∧ (z 0).2 = true) then (1 / 2 : ℝ) * (1 - ξ₀)
        else (1 / 4 : ℝ) := rfl

/-- `bhsTransitionFun` is invariant under the coordinate spin-flip involution `bhsInvM`. -/
theorem bhsTransitionFun_bhsInvM (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ)
    (z : ℕ → BHSAlphabet) :
    bhsTransitionFun S ξ (bhsInvM z) = bhsTransitionFun S ξ z := by
  simp only [bhsTransitionFun_def, bhsInvM_apply]
  have hsum : spinSum (fun k ↦ !(z k).2) (S fun k ↦ (z (k + 1)).1) =
      -spinSum (fun k ↦ (z k).2) (S fun k ↦ (z (k + 1)).1) := by
    simp only [spinSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases (z k).2 <;> rfl
  simp_rw [hsum]
  generalize spinSum (fun k ↦ (z k).2) (S fun k ↦ (z (k + 1)).1) = s
  split_ifs <;> cases h0 : (z 0).2 <;> simp_all <;> omega

/-- Nonnegativity of `bhsTransitionFun` when `0 ≤ ξ y ≤ 1`. -/
theorem bhsTransitionFun_nonneg (S : (ℕ → Bool) → Finset ℕ) {ξ : (ℕ → Bool) → ℝ}
    (hξ0 : ∀ y, 0 ≤ ξ y) (hξ1 : ∀ y, ξ y ≤ 1) (z : ℕ → BHSAlphabet) :
    0 ≤ bhsTransitionFun S ξ z := by
  rw [bhsTransitionFun_def]
  dsimp only
  have h0 := hξ0 (fun k ↦ (z (k + 1)).1)
  have h1 := hξ1 (fun k ↦ (z (k + 1)).1)
  split_ifs <;> linarith

/-- Uniform `1 / 8` lower bound for `bhsTransitionFun` when `1 / 2 ≤ ξ y ≤ 3 / 4`. -/
theorem one_eighth_le_bhsTransitionFun (S : (ℕ → Bool) → Finset ℕ) {ξ : (ℕ → Bool) → ℝ}
    (hξ0 : ∀ y, (1 / 2 : ℝ) ≤ ξ y) (hξ1 : ∀ y, ξ y ≤ 3 / 4) (z : ℕ → BHSAlphabet) :
    (1 / 8 : ℝ) ≤ bhsTransitionFun S ξ z := by
  rw [bhsTransitionFun_def]
  dsimp only
  have h0 := hξ0 (fun k ↦ (z (k + 1)).1)
  have h1 := hξ1 (fun k ↦ (z (k + 1)).1)
  split_ifs <;> linarith

/-- Summing `bhsTransitionFun` over the `x_0` spin coordinate with `y_0` fixed gives `1 / 2`. -/
theorem bhsTransitionFun_sum_x {S : (ℕ → Bool) → Finset ℕ} (hS : ∀ y, 0 ∉ S y)
    (ξ : (ℕ → Bool) → ℝ) (z : ℕ → BHSAlphabet) (y₀ : Bool) :
    ∑ x₀ : Bool, bhsTransitionFun S ξ (prependSymbol (y₀, x₀) z) = 1 / 2 := by
  rw [Fintype.sum_bool, bhsTransitionFun_def]
  dsimp only
  simp only [prependSymbol_succ, prependSymbol_zero]
  have hsum_eq : spinSum (fun k ↦ (prependSymbol (y₀, false) z k).2) (S fun k ↦ (z k).1) =
      spinSum (fun k ↦ (prependSymbol (y₀, true) z k).2) (S fun k ↦ (z k).1) := by
    simp only [spinSum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h0 ↦ hS _ (h0 ▸ hk)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rfl
  rw [hsum_eq]
  generalize S (fun k ↦ (z k).1) = S₀
  generalize ξ (fun k ↦ (z k).1) = ξ₀
  generalize spinSum (fun k ↦ (prependSymbol (y₀, true) z k).2) S₀ = s
  split_ifs <;> simp_all <;> linarith

/-- Normalization of `bhsTransitionFun` over all `(y₀, x₀) : BHSAlphabet`. -/
theorem bhsTransitionFun_sum_prependSymbol {S : (ℕ → Bool) → Finset ℕ} (hS : ∀ y, 0 ∉ S y)
    (ξ : (ℕ → Bool) → ℝ) (z : ℕ → BHSAlphabet) :
    ∑ a : BHSAlphabet, bhsTransitionFun S ξ (prependSymbol a z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [bhsTransitionFun_sum_x hS ξ z]
  rw [Fintype.sum_bool]
  norm_num

/-- Predicate characterizing valid Berger–Hoffman–Sidoravicius rules `(S, ξ)`: `0 ∉ S y`, every
`S y` is either empty or of odd cardinality, `ξ y ∈ [1 / 2, 3 / 4]`, and
`bhsTransitionFun S ξ` is continuous on `ℕ → BHSAlphabet`. -/
@[expose] def IsBHSRule (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ) : Prop :=
  (∀ y : ℕ → Bool, 0 ∉ S y) ∧
  (∀ y : ℕ → Bool, S y = ∅ ∨ Odd (S y).card) ∧
  (∀ y : ℕ → Bool, (1 / 2 : ℝ) ≤ ξ y ∧ ξ y ≤ 3 / 4) ∧
  Continuous (bhsTransitionFun S ξ)

/-- Definitional expansion of `IsBHSRule`. -/
theorem isBHSRule_def (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ) :
    IsBHSRule S ξ =
      ((∀ y : ℕ → Bool, 0 ∉ S y) ∧
       (∀ y : ℕ → Bool, S y = ∅ ∨ Odd (S y).card) ∧
       (∀ y : ℕ → Bool, (1 / 2 : ℝ) ≤ ξ y ∧ ξ y ≤ 3 / 4) ∧
       Continuous (bhsTransitionFun S ξ)) := rfl

@[simp]
theorem isBHSRule_iff {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ} :
    IsBHSRule S ξ ↔
      (∀ y : ℕ → Bool, 0 ∉ S y) ∧
      (∀ y : ℕ → Bool, S y = ∅ ∨ Odd (S y).card) ∧
      (∀ y : ℕ → Bool, (1 / 2 : ℝ) ≤ ξ y ∧ ξ y ≤ 3 / 4) ∧
      Continuous (bhsTransitionFun S ξ) := Iff.rfl

/-- Every BHS rule induces a regular Doeblin function `bhsTransitionFun S ξ`. -/
theorem IsBHSRule.isRegularDoeblinFunction {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (h : IsBHSRule S ξ) : IsRegularDoeblinFunction (bhsTransitionFun S ξ) :=
  ⟨⟨h.2.2.2,
      bhsTransitionFun_nonneg S (fun y ↦ by linarith [(h.2.2.1 y).1]) (fun y ↦ by
        linarith [(h.2.2.1 y).2]),
      bhsTransitionFun_sum_prependSymbol h.1 ξ⟩,
    fun z ↦ lt_of_lt_of_le (by norm_num)
      (one_eighth_le_bhsTransitionFun S (fun y ↦ (h.2.2.1 y).1) (fun y ↦ (h.2.2.1 y).2) z)⟩

/-- Every BHS rule induces a Doeblin function `bhsTransitionFun S ξ`. -/
theorem IsBHSRule.isDoeblinFunction {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (h : IsBHSRule S ξ) : IsDoeblinFunction (bhsTransitionFun S ξ) :=
  h.isRegularDoeblinFunction.isDoeblinFunction

/-- Fair coin parameter `1 / 2 : unitInterval`. -/
@[expose] noncomputable def fairCoinParam : unitInterval := ⟨1 / 2, by norm_num⟩

theorem fairCoinParam_coe : (fairCoinParam : ℝ) = 1 / 2 := rfl

/-- Absolute `ℤ`-coordinate dependency set `S_j = {j - d : d ∈ S(y_{j-1}, y_{j-2}, ...)}` used
at site `j : ℤ` by the BHS selector `S`. -/
@[expose] def bhsDependencySet (S : (ℕ → Bool) → Finset ℕ) (y : ℤ → Bool) (j : ℤ) : Finset ℤ :=
  (S (fun d : ℕ ↦ y (j - 1 - (d : ℤ)))).image (fun d : ℕ ↦ j - (d : ℤ))

/-- Definitional expansion of `bhsDependencySet`. -/
theorem bhsDependencySet_def (S : (ℕ → Bool) → Finset ℕ) (y : ℤ → Bool) (j : ℤ) :
    bhsDependencySet S y j =
      (S (fun d : ℕ ↦ y (j - 1 - (d : ℤ)))).image (fun d : ℕ ↦ j - (d : ℤ)) := rfl

theorem mem_bhsDependencySet_iff {S : (ℕ → Bool) → Finset ℕ} {y : ℤ → Bool} {j t : ℤ} :
    t ∈ bhsDependencySet S y j ↔
      ∃ d ∈ S (fun k : ℕ ↦ y (j - 1 - (k : ℤ))), j - (d : ℤ) = t := by
  rw [bhsDependencySet_def, Finset.mem_image]

/-- When `0 ∉ S y'`, every coordinate in `bhsDependencySet S y j` lies strictly before `j`. -/
theorem lt_of_mem_bhsDependencySet {S : (ℕ → Bool) → Finset ℕ} (hS : ∀ y', 0 ∉ S y')
    {y : ℤ → Bool} {j t : ℤ} (ht : t ∈ bhsDependencySet S y j) : t < j := by
  obtain ⟨d, hd, rfl⟩ := mem_bhsDependencySet_iff.mp ht
  have hd0 : d ≠ 0 := fun h0 ↦ hS _ (h0 ▸ hd)
  omega

/-- BHS hierarchical block decomposition on `y : ℤ → Bool`: measurable block beginnings `O_k`,
odd-cardinality openings `C_k ⊆ (-∞, max O_k]`, right block endpoints `R_k`, causal body
inclusion inside `(max O_k, R_k]`, and asymptotic coverage probability tending to `1` under fair
i.i.d. Bernoulli coin flips on `ℤ`. -/
@[expose] def HasBHSBlockDecomposition (S : (ℕ → Bool) → Finset ℕ)
    (O C : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ) : Prop :=
  (∀ (k : ℕ) (s : Finset ℤ), MeasurableSet {y : ℤ → Bool | O k y = s}) ∧
  (∀ (k : ℕ) (s : Finset ℤ), MeasurableSet {y : ℤ → Bool | C k y = s}) ∧
  (∀ k : ℕ, Measurable (R k)) ∧
  (∀ (k : ℕ) (y : ℤ → Bool) (j₀ : ℤ), j₀ ∈ O k y → (∀ t ∈ O k y, t ≤ j₀) →
    Odd (C k y).card ∧ ∀ t ∈ C k y, t ≤ j₀) ∧
  (∀ (k : ℕ) (y : ℤ → Bool) (j₀ j : ℤ), j₀ ∈ O k y → (∀ t ∈ O k y, t ≤ j₀) →
    j₀ < j → j ≤ R k y →
    bhsDependencySet S y j = C k y ∨ ∀ t ∈ bhsDependencySet S y j, j₀ + 1 ≤ t ∧ t < j) ∧
  (∀ N : ℕ, Tendsto
    (fun k : ℕ ↦ ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
      {y : ℤ → Bool | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y})
    atTop (nhds 1))

/-- Definitional expansion of `HasBHSBlockDecomposition`. -/
theorem hasBHSBlockDecomposition_def (S : (ℕ → Bool) → Finset ℕ)
    (O C : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ) :
    HasBHSBlockDecomposition S O C R =
      ((∀ (k : ℕ) (s : Finset ℤ), MeasurableSet {y : ℤ → Bool | O k y = s}) ∧
       (∀ (k : ℕ) (s : Finset ℤ), MeasurableSet {y : ℤ → Bool | C k y = s}) ∧
       (∀ k : ℕ, Measurable (R k)) ∧
       (∀ (k : ℕ) (y : ℤ → Bool) (j₀ : ℤ), j₀ ∈ O k y → (∀ t ∈ O k y, t ≤ j₀) →
         Odd (C k y).card ∧ ∀ t ∈ C k y, t ≤ j₀) ∧
       (∀ (k : ℕ) (y : ℤ → Bool) (j₀ j : ℤ), j₀ ∈ O k y → (∀ t ∈ O k y, t ≤ j₀) →
         j₀ < j → j ≤ R k y →
         bhsDependencySet S y j = C k y ∨ ∀ t ∈ bhsDependencySet S y j, j₀ + 1 ≤ t ∧ t < j) ∧
       (∀ N : ℕ, Tendsto
         (fun k : ℕ ↦ ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
           {y : ℤ → Bool | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y})
         atTop (nhds 1))) := rfl

@[simp]
theorem hasBHSBlockDecomposition_iff {S : (ℕ → Bool) → Finset ℕ}
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ} :
    HasBHSBlockDecomposition S O C R ↔
      (∀ (k : ℕ) (s : Finset ℤ), MeasurableSet {y : ℤ → Bool | O k y = s}) ∧
      (∀ (k : ℕ) (s : Finset ℤ), MeasurableSet {y : ℤ → Bool | C k y = s}) ∧
      (∀ k : ℕ, Measurable (R k)) ∧
      (∀ (k : ℕ) (y : ℤ → Bool) (j₀ : ℤ), j₀ ∈ O k y → (∀ t ∈ O k y, t ≤ j₀) →
        Odd (C k y).card ∧ ∀ t ∈ C k y, t ≤ j₀) ∧
      (∀ (k : ℕ) (y : ℤ → Bool) (j₀ j : ℤ), j₀ ∈ O k y → (∀ t ∈ O k y, t ≤ j₀) →
        j₀ < j → j ≤ R k y →
        bhsDependencySet S y j = C k y ∨ ∀ t ∈ bhsDependencySet S y j, j₀ + 1 ≤ t ∧ t < j) ∧
      (∀ N : ℕ, Tendsto
        (fun k : ℕ ↦ ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
          {y : ℤ → Bool | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y})
        atTop (nhds 1)) := Iff.rfl

/-- Asymptotic tail signature `X : (ℕ → BHSAlphabet) → ℤ` of a BHS system: measurable,
shift-invariant, `bhsInvM`-antisymmetric, taking values in `{-1, 1}` almost surely under every
`g`-chain `μ`, and matching the `twoSidedGChainLaw g hg μ`-a.s. limit of the opening majority
signs `majoritySign x (C k y)`. -/
@[expose] def IsBHSTailSignature (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsDoeblinFunction g)
    (C : ℕ → (ℤ → Bool) → Finset ℤ) (X : (ℕ → BHSAlphabet) → ℤ) : Prop :=
  Measurable X ∧
  (∀ w : ℕ → BHSAlphabet, X (TauCeti.Probability.shift BHSAlphabet w) = X w) ∧
  (∀ w : ℕ → BHSAlphabet, X (bhsInvM w) = -X w) ∧
  (∀ μ : Measure (ℕ → BHSAlphabet), isGChain g hg μ →
    (∀ᵐ w ∂μ, X w = 1 ∨ X w = -1) ∧
    ∀ᵐ z ∂(twoSidedGChainLaw g hg μ),
      Tendsto (fun k : ℕ ↦ majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)))
        atTop (nhds (X (twoSidedBackwardProj z))))

/-- Definitional expansion of `IsBHSTailSignature`. -/
theorem isBHSTailSignature_def (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsDoeblinFunction g)
    (C : ℕ → (ℤ → Bool) → Finset ℤ) (X : (ℕ → BHSAlphabet) → ℤ) :
    IsBHSTailSignature g hg C X =
      (Measurable X ∧
       (∀ w : ℕ → BHSAlphabet, X (TauCeti.Probability.shift BHSAlphabet w) = X w) ∧
       (∀ w : ℕ → BHSAlphabet, X (bhsInvM w) = -X w) ∧
       (∀ μ : Measure (ℕ → BHSAlphabet), isGChain g hg μ →
         (∀ᵐ w ∂μ, X w = 1 ∨ X w = -1) ∧
         ∀ᵐ z ∂(twoSidedGChainLaw g hg μ),
           Tendsto (fun k : ℕ ↦ majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)))
             atTop (nhds (X (twoSidedBackwardProj z))))) := rfl

@[simp]
theorem isBHSTailSignature_iff {g : (ℕ → BHSAlphabet) → ℝ} {hg : IsDoeblinFunction g}
    {C : ℕ → (ℤ → Bool) → Finset ℤ} {X : (ℕ → BHSAlphabet) → ℤ} :
    IsBHSTailSignature g hg C X ↔
      Measurable X ∧
      (∀ w : ℕ → BHSAlphabet, X (TauCeti.Probability.shift BHSAlphabet w) = X w) ∧
      (∀ w : ℕ → BHSAlphabet, X (bhsInvM w) = -X w) ∧
      (∀ μ : Measure (ℕ → BHSAlphabet), isGChain g hg μ →
        (∀ᵐ w ∂μ, X w = 1 ∨ X w = -1) ∧
        ∀ᵐ z ∂(twoSidedGChainLaw g hg μ),
          Tendsto (fun k : ℕ ↦ majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)))
            atTop (nhds (X (twoSidedBackwardProj z)))) := Iff.rfl

end BHSDefinitions

end SymbolicDynamics.FullShift
