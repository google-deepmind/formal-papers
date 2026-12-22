module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.Topological.Expansivity

/-!
# One-Dimensional Cellular Automata and Bi-Infinite Sequence Splitting

This module develops foundational APIs for one-dimensional two-sided cellular automata on `ℤ → A`,
memoryless right-neighbor cellular automata on `ℤ → A` and `ℕ → A`, and the canonical bi-infinite
sequence splitting `x = x_L . x_R` identifying `ℤ → A` with `(ℕ → A) × (ℕ → A)`.

## Main declarations

* `Dynamics.twoSidedWindow`, `Dynamics.twoSidedCA`: centered radius-`m` sliding windows
  `k ↦ x (i - m + k)` on `ℤ → A` and the induced two-sided cellular automata
  `τ (twoSidedWindow m x i)`.
* `Dynamics.twoSidedCA_eq_slidingBlockCode`: identification of `twoSidedCA m τ` with
  `SymbolicDynamics.FullShift.slidingBlockCode` on the symmetric integer interval `[-m, m]`.
* `Dynamics.continuous_twoSidedCA_of_continuous`, `Dynamics.continuous_twoSidedCA`: continuity of
  two-sided cellular automata in full topological generality and over discrete alphabets.
* `Dynamics.twoSidedCA_twoSidedShift`, `Dynamics.semiconj_twoSidedCA_twoSidedShift`,
  `Dynamics.twoSidedCA_twoSidedShift_symm`, `Dynamics.twoSidedCA_twoSidedShift_zpow`,
  `Dynamics.twoSidedCA_iterate_twoSidedShift`: commutation of `twoSidedCA` and its iterates with
  `Dynamics.twoSidedShift` and its integer powers.
* `Dynamics.memorylessTwoSidedCA`, `Dynamics.memorylessOneSidedCA`: right-neighbor cellular automata
  `i ↦ τ (x i) (x (i + 1))` on `ℤ → A` and `ℕ → A`, bridged to `twoSidedCA 1` and
  `SymbolicDynamics.FullShift.slidingBlockCode {0, 1}`, together with continuity and shift
  commutation for `Dynamics.twoSidedShift` and `Dynamics.oneSidedShift`.
* `Dynamics.rightHalf`, `Dynamics.leftHalf`, `Dynamics.joinHalves`,
  `Dynamics.splitHalvesEquiv`, `Dynamics.splitHalvesHomeomorph`: bi-infinite sequence splitting
  `x = x_L . x_R` with guarded index reconstruction, `Equiv` and `Homeomorph` packagings, and
  projection identities `rightHalf_twoSidedShift`, `rightHalf_memorylessTwoSidedCA`, and
  `rightHalf_memorylessTwoSidedCA_iterate`.
* Non-vacuity and hypothesis-separation witnesses on `Bool` and `ℝ`.
-/

@[expose] public section

namespace Dynamics

/-! ### Two-sided cellular automata -/

section TwoSidedCA

/-- The centered radius-`m` window of `x : ℤ → A` at site `i : ℤ`, indexed by `Fin (2 * m + 1)`
so that `k` corresponds to coordinate `i - m + k`. -/
def twoSidedWindow {A : Type*} (m : ℕ) (x : ℤ → A) (i : ℤ) (k : Fin (2 * m + 1)) : A :=
  x (i - (m : ℤ) + (k.val : ℤ))

/-- Definitional expansion of `twoSidedWindow`. -/
theorem twoSidedWindow_def {A : Type*} (m : ℕ) (x : ℤ → A) (i : ℤ) :
    twoSidedWindow m x i = fun k ↦ x (i - (m : ℤ) + (k.val : ℤ)) := rfl

/-- Pointwise evaluation of `twoSidedWindow` at index `k : Fin (2 * m + 1)`. -/
@[simp, grind =]
theorem twoSidedWindow_apply {A : Type*} (m : ℕ) (x : ℤ → A) (i : ℤ) (k : Fin (2 * m + 1)) :
    twoSidedWindow m x i k = x (i - (m : ℤ) + (k.val : ℤ)) := rfl

/-- Evaluating `twoSidedWindow` on a shifted configuration shifts the center site by `+1`. -/
theorem twoSidedWindow_twoSidedShift {A : Type*} [TopologicalSpace A] (m : ℕ)
    (x : ℤ → A) (i : ℤ) :
    twoSidedWindow m (twoSidedShift A x) i = twoSidedWindow m x (i + 1) := by
  funext k
  simp only [twoSidedWindow_apply, twoSidedShift_apply]
  exact congrArg x (by omega)

/-- Evaluating `twoSidedWindow` on an inverse-shifted configuration shifts the center site by
`-1`. -/
theorem twoSidedWindow_twoSidedShift_symm {A : Type*} [TopologicalSpace A] (m : ℕ)
    (x : ℤ → A) (i : ℤ) :
    twoSidedWindow m ((twoSidedShift A).symm x) i = twoSidedWindow m x (i - 1) := by
  funext k
  simp only [twoSidedWindow_apply, twoSidedShift_symm_apply]
  exact congrArg x (by omega)

/-- Window extraction at a fixed site `i : ℤ` is continuous for the product topology. -/
@[fun_prop]
theorem continuous_twoSidedWindow {A : Type*} [TopologicalSpace A] (m : ℕ) (i : ℤ) :
    Continuous (fun x : ℤ → A ↦ twoSidedWindow m x i) :=
  continuous_pi fun k ↦ continuous_apply (i - (m : ℤ) + (k.val : ℤ))

/-- Two-sided one-dimensional cellular automaton on `ℤ → A` induced by a local rule
`τ : (Fin (2 * m + 1) → A) → B` of radius `m`. -/
def twoSidedCA {A B : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) (x : ℤ → A) (i : ℤ) : B :=
  τ (twoSidedWindow m x i)

/-- Definitional expansion of `twoSidedCA`. -/
theorem twoSidedCA_def {A B : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) (x : ℤ → A) :
    twoSidedCA m τ x = fun i ↦ τ (twoSidedWindow m x i) := rfl

/-- Pointwise evaluation of `twoSidedCA` at site `i : ℤ`. -/
@[simp, grind =]
theorem twoSidedCA_apply {A B : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B)
    (x : ℤ → A) (i : ℤ) :
    twoSidedCA m τ x i = τ (twoSidedWindow m x i) := rfl

/-- Pointwise congruence for `twoSidedCA` when two configurations agree on the centered interval
`[i - m, i + m]`. -/
theorem twoSidedCA_apply_congr {A B : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B)
    {x₁ x₂ : ℤ → A} {i : ℤ}
    (h : ∀ j ∈ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)), x₁ j = x₂ j) :
    twoSidedCA m τ x₁ i = twoSidedCA m τ x₂ i :=
  congrArg τ <| funext fun k ↦ h _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Every two-sided cellular automaton `twoSidedCA m τ` coincides with a global sliding-block
code on the symmetric finite window `Finset.Icc (-(m : ℤ)) (m : ℤ)`. -/
theorem twoSidedCA_eq_slidingBlockCode {A B : Type*} (m : ℕ)
    (τ : (Fin (2 * m + 1) → A) → B) (x : ℤ → A) :
    twoSidedCA m τ x =
      SymbolicDynamics.FullShift.slidingBlockCode (Finset.Icc (-(m : ℤ)) (m : ℤ))
        (fun w ↦ τ fun k ↦ w ⟨-(m : ℤ) + (k.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        x := by
  funext i
  simp only [twoSidedCA_apply, SymbolicDynamics.FullShift.slidingBlockCode_apply]
  congr 1
  funext k
  exact congrArg x (by omega)

/-- A two-sided cellular automaton with continuous local rule `τ` is continuous for the product
topologies on `ℤ → A` and `ℤ → B`. -/
@[fun_prop]
theorem continuous_twoSidedCA_of_continuous {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {m : ℕ} {τ : (Fin (2 * m + 1) → A) → B} (hτ : Continuous τ) :
    Continuous (twoSidedCA m τ) :=
  continuous_pi fun i ↦ hτ.comp (continuous_twoSidedWindow m i)

/-- Over a discrete alphabet `A`, every local rule `τ : (Fin (2 * m + 1) → A) → B` defines a
continuous two-sided cellular automaton. -/
theorem continuous_twoSidedCA {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) :
    Continuous (twoSidedCA m τ) :=
  continuous_twoSidedCA_of_continuous continuous_of_discreteTopology

/-- Every two-sided cellular automaton commutes with `Dynamics.twoSidedShift`. -/
theorem twoSidedCA_twoSidedShift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) (x : ℤ → A) :
    twoSidedCA m τ (twoSidedShift A x) = twoSidedShift B (twoSidedCA m τ x) := by
  funext i
  simp only [twoSidedCA_apply, twoSidedShift_apply, twoSidedWindow_twoSidedShift]

/-- `twoSidedCA m τ` is semiconjugate from `twoSidedShift A` to `twoSidedShift B`. -/
theorem semiconj_twoSidedCA_twoSidedShift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) :
    Function.Semiconj (twoSidedCA m τ) (twoSidedShift A) (twoSidedShift B) :=
  twoSidedCA_twoSidedShift m τ

/-- Every two-sided cellular automaton commutes with the inverse shift `(twoSidedShift _).symm`. -/
theorem twoSidedCA_twoSidedShift_symm {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) (x : ℤ → A) :
    twoSidedCA m τ ((twoSidedShift A).symm x) = (twoSidedShift B).symm (twoSidedCA m τ x) :=
  (semiconj_twoSidedCA_twoSidedShift m τ).inverses_right
    (twoSidedShift A).right_inv (twoSidedShift B).left_inv x

/-- Every two-sided cellular automaton commutes with all integer powers of `Dynamics.twoSidedShift`.
-/
theorem twoSidedCA_twoSidedShift_zpow {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B) (k : ℤ) (x : ℤ → A) :
    twoSidedCA m τ ((twoSidedShift A ^ k) x) = (twoSidedShift B ^ k) (twoSidedCA m τ x) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact (semiconj_twoSidedCA_twoSidedShift m τ).iterate_right n x
  | negSucc n =>
    have hneg : Int.negSucc n = - ((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact Function.Semiconj.iterate_right (twoSidedCA_twoSidedShift_symm m τ) (n + 1) x

/-- Every iterate of a self-map two-sided cellular automaton commutes with `Dynamics.twoSidedShift`.
-/
theorem twoSidedCA_iterate_twoSidedShift {A : Type*} [TopologicalSpace A] (m : ℕ)
    (τ : (Fin (2 * m + 1) → A) → A) (n : ℕ) (x : ℤ → A) :
    (twoSidedCA m τ)^[n] (twoSidedShift A x) = twoSidedShift A ((twoSidedCA m τ)^[n] x) :=
  Function.Commute.iterate_left (twoSidedCA_twoSidedShift m τ) n x

/-- Every iterate of a self-map two-sided cellular automaton commutes with integer powers of
`Dynamics.twoSidedShift`. -/
theorem twoSidedCA_iterate_twoSidedShift_zpow {A : Type*} [TopologicalSpace A] (m : ℕ)
    (τ : (Fin (2 * m + 1) → A) → A) (n : ℕ) (k : ℤ) (x : ℤ → A) :
    (twoSidedCA m τ)^[n] ((twoSidedShift A ^ k) x) =
      (twoSidedShift A ^ k) ((twoSidedCA m τ)^[n] x) :=
  Function.Commute.iterate_left (twoSidedCA_twoSidedShift_zpow m τ k) n x

end TwoSidedCA

/-! ### Memoryless right-neighbor cellular automata -/

section MemorylessCA

/-- Two-sided memoryless right-neighbor cellular automaton on `ℤ → A` induced by a binary local
rule `τ : A → A → B`, acting via `i ↦ τ (x i) (x (i + 1))`. -/
def memorylessTwoSidedCA {A B : Type*} (τ : A → A → B) (x : ℤ → A) (i : ℤ) : B :=
  τ (x i) (x (i + 1))

/-- Definitional expansion of `memorylessTwoSidedCA`. -/
theorem memorylessTwoSidedCA_def {A B : Type*} (τ : A → A → B) (x : ℤ → A) :
    memorylessTwoSidedCA τ x = fun i ↦ τ (x i) (x (i + 1)) := rfl

/-- Pointwise evaluation of `memorylessTwoSidedCA` at site `i : ℤ`. -/
@[simp, grind =]
theorem memorylessTwoSidedCA_apply {A B : Type*} (τ : A → A → B) (x : ℤ → A) (i : ℤ) :
    memorylessTwoSidedCA τ x i = τ (x i) (x (i + 1)) := rfl

/-- Pointwise congruence for `memorylessTwoSidedCA` when two configurations agree at `i` and
`i + 1`. -/
theorem memorylessTwoSidedCA_apply_congr {A B : Type*} (τ : A → A → B) {x₁ x₂ : ℤ → A} {i : ℤ}
    (h₀ : x₁ i = x₂ i) (h₁ : x₁ (i + 1) = x₂ (i + 1)) :
    memorylessTwoSidedCA τ x₁ i = memorylessTwoSidedCA τ x₂ i := by
  simp only [memorylessTwoSidedCA_apply, h₀, h₁]

/-- One-sided memoryless right-neighbor cellular automaton on `ℕ → A` induced by a binary local
rule `τ : A → A → B`, acting via `i ↦ τ (x i) (x (i + 1))`. -/
def memorylessOneSidedCA {A B : Type*} (τ : A → A → B) (x : ℕ → A) (i : ℕ) : B :=
  τ (x i) (x (i + 1))

/-- Definitional expansion of `memorylessOneSidedCA`. -/
theorem memorylessOneSidedCA_def {A B : Type*} (τ : A → A → B) (x : ℕ → A) :
    memorylessOneSidedCA τ x = fun i ↦ τ (x i) (x (i + 1)) := rfl

/-- Pointwise evaluation of `memorylessOneSidedCA` at site `i : ℕ`. -/
@[simp, grind =]
theorem memorylessOneSidedCA_apply {A B : Type*} (τ : A → A → B) (x : ℕ → A) (i : ℕ) :
    memorylessOneSidedCA τ x i = τ (x i) (x (i + 1)) := rfl

/-- Pointwise congruence for `memorylessOneSidedCA` when two configurations agree at `i` and
`i + 1`. -/
theorem memorylessOneSidedCA_apply_congr {A B : Type*} (τ : A → A → B) {x₁ x₂ : ℕ → A} {i : ℕ}
    (h₀ : x₁ i = x₂ i) (h₁ : x₁ (i + 1) = x₂ (i + 1)) :
    memorylessOneSidedCA τ x₁ i = memorylessOneSidedCA τ x₂ i := by
  simp only [memorylessOneSidedCA_apply, h₀, h₁]

/-- Realization of `memorylessTwoSidedCA τ` as a radius-`1` `twoSidedCA` depending only on the
center and right-neighbor coordinates `1` and `2`. -/
theorem twoSidedCA_one_eq_memorylessTwoSidedCA {A B : Type*} (τ : A → A → B) (x : ℤ → A) :
    twoSidedCA 1 (fun w : Fin (2 * 1 + 1) → A ↦ τ (w 1) (w 2)) x =
      memorylessTwoSidedCA τ x := by
  funext i
  simp only [twoSidedCA_apply, twoSidedWindow_apply, memorylessTwoSidedCA_apply]
  have h1 : i - (1 : ℕ) + ((1 : Fin (2 * 1 + 1)).val : ℤ) = i := by
    change i - 1 + 1 = i; omega
  have h2 : i - (1 : ℕ) + ((2 : Fin (2 * 1 + 1)).val : ℤ) = i + 1 := by
    change i - 1 + 2 = i + 1; omega
  rw [h1, h2]

/-- Bridge identifying `memorylessTwoSidedCA τ` with `slidingBlockCode ({0, 1} : Finset ℤ)`. -/
theorem memorylessTwoSidedCA_eq_slidingBlockCode {A B : Type*} (τ : A → A → B) (x : ℤ → A) :
    memorylessTwoSidedCA τ x =
      SymbolicDynamics.FullShift.slidingBlockCode ({0, 1} : Finset ℤ)
        (fun w ↦ τ (w ⟨0, by simp⟩) (w ⟨1, by simp⟩)) x := by
  funext i
  simp [memorylessTwoSidedCA_apply, SymbolicDynamics.FullShift.slidingBlockCode_apply]

/-- Bridge identifying `memorylessOneSidedCA τ` with `slidingBlockCode ({0, 1} : Finset ℕ)`. -/
theorem memorylessOneSidedCA_eq_slidingBlockCode {A B : Type*} (τ : A → A → B) (x : ℕ → A) :
    memorylessOneSidedCA τ x =
      SymbolicDynamics.FullShift.slidingBlockCode ({0, 1} : Finset ℕ)
        (fun w ↦ τ (w ⟨0, by simp⟩) (w ⟨1, by simp⟩)) x := by
  funext i
  simp [memorylessOneSidedCA_apply, SymbolicDynamics.FullShift.slidingBlockCode_apply]

/-- Continuity of `memorylessTwoSidedCA τ` when `Function.uncurry τ : A × A → B` is jointly
continuous. -/
@[fun_prop]
theorem continuous_memorylessTwoSidedCA_of_continuous {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {τ : A → A → B} (hτ : Continuous (Function.uncurry τ)) :
    Continuous (memorylessTwoSidedCA τ) :=
  continuous_pi fun i ↦
    (hτ.comp ((continuous_apply i).prodMk (continuous_apply (i + 1)))).congr fun _ ↦ rfl

/-- Over a discrete alphabet `A`, every binary local rule `τ : A → A → B` defines a continuous
two-sided memoryless cellular automaton. -/
theorem continuous_memorylessTwoSidedCA {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (τ : A → A → B) :
    Continuous (memorylessTwoSidedCA τ) :=
  continuous_memorylessTwoSidedCA_of_continuous continuous_of_discreteTopology

/-- Continuity of `memorylessOneSidedCA τ` when `Function.uncurry τ : A × A → B` is jointly
continuous. -/
@[fun_prop]
theorem continuous_memorylessOneSidedCA_of_continuous {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {τ : A → A → B} (hτ : Continuous (Function.uncurry τ)) :
    Continuous (memorylessOneSidedCA τ) :=
  continuous_pi fun i ↦
    (hτ.comp ((continuous_apply i).prodMk (continuous_apply (i + 1)))).congr fun _ ↦ rfl

/-- Over a discrete alphabet `A`, every binary local rule `τ : A → A → B` defines a continuous
one-sided memoryless cellular automaton. -/
theorem continuous_memorylessOneSidedCA {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (τ : A → A → B) :
    Continuous (memorylessOneSidedCA τ) :=
  continuous_memorylessOneSidedCA_of_continuous continuous_of_discreteTopology

/-- Every two-sided memoryless right-neighbor cellular automaton commutes with
`Dynamics.twoSidedShift`. -/
theorem memorylessTwoSidedCA_twoSidedShift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (τ : A → A → B) (x : ℤ → A) :
    memorylessTwoSidedCA τ (twoSidedShift A x) = twoSidedShift B (memorylessTwoSidedCA τ x) := by
  funext i
  simp only [memorylessTwoSidedCA_apply, twoSidedShift_apply]

/-- `memorylessTwoSidedCA τ` is semiconjugate from `twoSidedShift A` to `twoSidedShift B`. -/
theorem semiconj_memorylessTwoSidedCA_twoSidedShift {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (τ : A → A → B) :
    Function.Semiconj (memorylessTwoSidedCA τ) (twoSidedShift A) (twoSidedShift B) :=
  memorylessTwoSidedCA_twoSidedShift τ

/-- Every iterate of a self-map two-sided memoryless cellular automaton commutes with
`Dynamics.twoSidedShift`. -/
theorem memorylessTwoSidedCA_iterate_twoSidedShift {A : Type*} [TopologicalSpace A] (τ : A → A → A)
    (n : ℕ) (x : ℤ → A) :
    (memorylessTwoSidedCA τ)^[n] (twoSidedShift A x) =
      twoSidedShift A ((memorylessTwoSidedCA τ)^[n] x) :=
  Function.Commute.iterate_left (memorylessTwoSidedCA_twoSidedShift τ) n x

/-- Every one-sided memoryless right-neighbor cellular automaton commutes with
`Dynamics.oneSidedShift`. -/
theorem memorylessOneSidedCA_oneSidedShift {A B : Type*} (τ : A → A → B) (x : ℕ → A) :
    memorylessOneSidedCA τ (oneSidedShift x) = oneSidedShift (memorylessOneSidedCA τ x) := by
  funext i
  simp only [memorylessOneSidedCA_apply, oneSidedShift_apply]

/-- `memorylessOneSidedCA τ` is semiconjugate from `oneSidedShift` to `oneSidedShift`. -/
theorem semiconj_memorylessOneSidedCA_oneSidedShift {A B : Type*} (τ : A → A → B) :
    Function.Semiconj (memorylessOneSidedCA τ) oneSidedShift oneSidedShift :=
  memorylessOneSidedCA_oneSidedShift τ

/-- Every iterate of a self-map one-sided memoryless cellular automaton commutes with
`Dynamics.oneSidedShift`. -/
theorem memorylessOneSidedCA_iterate_oneSidedShift {A : Type*} (τ : A → A → A) (n : ℕ)
    (x : ℕ → A) :
    (memorylessOneSidedCA τ)^[n] (oneSidedShift x) =
      oneSidedShift ((memorylessOneSidedCA τ)^[n] x) :=
  Function.Commute.iterate_left (memorylessOneSidedCA_oneSidedShift τ) n x

end MemorylessCA

/-! ### Bi-infinite sequence splitting -/

section SequenceSplitting

/-- Right half `x_R : ℕ → A` of a bi-infinite sequence `x : ℤ → A`, given by `k ↦ x k`. -/
def rightHalf {A : Type*} (x : ℤ → A) (k : ℕ) : A := x k

/-- Definitional expansion of `rightHalf`. -/
theorem rightHalf_def {A : Type*} (x : ℤ → A) : rightHalf x = fun k : ℕ ↦ x k := rfl

/-- Pointwise evaluation of `rightHalf x` at `k : ℕ`. -/
@[simp, grind =]
theorem rightHalf_apply {A : Type*} (x : ℤ → A) (k : ℕ) : rightHalf x k = x k := rfl

/-- Left half `x_L : ℕ → A` of a bi-infinite sequence `x : ℤ → A`, reading negative coordinates
from `-1` leftward via `k ↦ x (-(k : ℤ) - 1)`. -/
def leftHalf {A : Type*} (x : ℤ → A) (k : ℕ) : A := x (-(k : ℤ) - 1)

/-- Definitional expansion of `leftHalf`. -/
theorem leftHalf_def {A : Type*} (x : ℤ → A) :
    leftHalf x = fun k : ℕ ↦ x (-(k : ℤ) - 1) := rfl

/-- Pointwise evaluation of `leftHalf x` at `k : ℕ`. -/
@[simp, grind =]
theorem leftHalf_apply {A : Type*} (x : ℤ → A) (k : ℕ) :
    leftHalf x k = x (-(k : ℤ) - 1) := rfl

/-- Join a left half `xL : ℕ → A` and right half `xR : ℕ → A` into the bi-infinite sequence
`xL . xR : ℤ → A`, placing `xR` on nonnegative indices and `xL` on negative indices. -/
def joinHalves {A : Type*} (xL xR : ℕ → A) (i : ℤ) : A :=
  if 0 ≤ i then xR i.toNat else xL (-i - 1).toNat

/-- Definitional expansion of `joinHalves`. -/
theorem joinHalves_def {A : Type*} (xL xR : ℕ → A) :
    joinHalves xL xR = fun i : ℤ ↦ if 0 ≤ i then xR i.toNat else xL (-i - 1).toNat := rfl

/-- Evaluation of `joinHalves xL xR` at any nonnegative integer index `i ≥ 0`. -/
theorem joinHalves_of_nonneg {A : Type*} (xL xR : ℕ → A) {i : ℤ} (hi : 0 ≤ i) :
    joinHalves xL xR i = xR i.toNat :=
  ite_eq_left hi

/-- Evaluation of `joinHalves xL xR` at any negative integer index `i < 0`. -/
theorem joinHalves_of_neg {A : Type*} (xL xR : ℕ → A) {i : ℤ} (hi : i < 0) :
    joinHalves xL xR i = xL (-i - 1).toNat :=
  ite_eq_right (not_le.mpr hi)

/-- Evaluation of `joinHalves xL xR` at a natural-number cast `(k : ℤ)`. -/
@[simp, grind =]
theorem joinHalves_natCast {A : Type*} (xL xR : ℕ → A) (k : ℕ) :
    joinHalves xL xR (k : ℤ) = xR k := by
  rw [joinHalves_of_nonneg xL xR (Int.natCast_nonneg k), Int.toNat_natCast]

/-- Evaluation of `joinHalves xL xR` at `-(k : ℤ) - 1`. -/
@[simp, grind =]
theorem joinHalves_neg_natCast_sub_one {A : Type*} (xL xR : ℕ → A) (k : ℕ) :
    joinHalves xL xR (-(k : ℤ) - 1) = xL k := by
  have hk : -(k : ℤ) - 1 < 0 := by omega
  rw [joinHalves_of_neg xL xR hk]
  have hsub : -(-(k : ℤ) - 1) - 1 = (k : ℤ) := by omega
  rw [hsub, Int.toNat_natCast]

/-- Evaluation of `joinHalves xL xR` at `Int.negSucc k`. -/
@[simp, grind =]
theorem joinHalves_negSucc {A : Type*} (xL xR : ℕ → A) (k : ℕ) :
    joinHalves xL xR (Int.negSucc k) = xL k := by
  have hneg : Int.negSucc k = -(k : ℤ) - 1 := by omega
  rw [hneg, joinHalves_neg_natCast_sub_one]

/-- Evaluation of `joinHalves xL xR` at `0 : ℤ`. -/
@[simp, grind =]
theorem joinHalves_zero {A : Type*} (xL xR : ℕ → A) :
    joinHalves xL xR 0 = xR 0 :=
  joinHalves_natCast xL xR 0

/-- Evaluation of `joinHalves xL xR` at `-1 : ℤ`. -/
@[simp, grind =]
theorem joinHalves_neg_one {A : Type*} (xL xR : ℕ → A) :
    joinHalves xL xR (-1) = xL 0 :=
  joinHalves_negSucc xL xR 0

/-- Taking the right half of `joinHalves xL xR` recovers `xR`. -/
@[simp, grind =]
theorem rightHalf_joinHalves {A : Type*} (xL xR : ℕ → A) :
    rightHalf (joinHalves xL xR) = xR :=
  funext fun k ↦ joinHalves_natCast xL xR k

/-- Taking the left half of `joinHalves xL xR` recovers `xL`. -/
@[simp, grind =]
theorem leftHalf_joinHalves {A : Type*} (xL xR : ℕ → A) :
    leftHalf (joinHalves xL xR) = xL :=
  funext fun k ↦ joinHalves_neg_natCast_sub_one xL xR k

/-- Joining the left and right halves of `x : ℤ → A` recovers `x`. -/
@[simp, grind =]
theorem joinHalves_leftHalf_rightHalf {A : Type*} (x : ℤ → A) :
    joinHalves (leftHalf x) (rightHalf x) = x := by
  funext i
  by_cases hi : 0 ≤ i
  · rw [joinHalves_of_nonneg _ _ hi, rightHalf_apply, Int.toNat_of_nonneg hi]
  · rw [joinHalves_of_neg _ _ (not_le.mp hi), leftHalf_apply]
    have htoNat : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
    exact congrArg x (by omega)

/-- Explicit bijection `(ℤ → A) ≃ (ℕ → A) × (ℕ → A)` sending `x` to `(leftHalf x, rightHalf x)`
with inverse `(xL, xR) ↦ joinHalves xL xR`. -/
def splitHalvesEquiv (A : Type*) : (ℤ → A) ≃ (ℕ → A) × (ℕ → A) where
  toFun x := (leftHalf x, rightHalf x)
  invFun p := joinHalves p.1 p.2
  left_inv x := joinHalves_leftHalf_rightHalf x
  right_inv p := Prod.ext (leftHalf_joinHalves p.1 p.2) (rightHalf_joinHalves p.1 p.2)

/-- Evaluation of `splitHalvesEquiv` yields `(leftHalf x, rightHalf x)`. -/
@[simp, grind =]
theorem splitHalvesEquiv_apply {A : Type*} (x : ℤ → A) :
    splitHalvesEquiv A x = (leftHalf x, rightHalf x) := rfl

/-- Evaluation of `(splitHalvesEquiv A).symm` joins the pair `(p.1, p.2)`. -/
@[simp, grind =]
theorem splitHalvesEquiv_symm_apply {A : Type*} (p : (ℕ → A) × (ℕ → A)) :
    (splitHalvesEquiv A).symm p = joinHalves p.1 p.2 := rfl

/-- Continuity of the right-half projection `rightHalf : (ℤ → A) → (ℕ → A)`. -/
@[fun_prop]
theorem continuous_rightHalf {A : Type*} [TopologicalSpace A] :
    Continuous (rightHalf (A := A)) :=
  continuous_pi fun k ↦ continuous_apply (k : ℤ)

/-- Continuity of the left-half projection `leftHalf : (ℤ → A) → (ℕ → A)`. -/
@[fun_prop]
theorem continuous_leftHalf {A : Type*} [TopologicalSpace A] :
    Continuous (leftHalf (A := A)) :=
  continuous_pi fun k ↦ continuous_apply (-(k : ℤ) - 1)

/-- Joint continuity of `joinHalves` as a map `(ℕ → A) × (ℕ → A) → (ℤ → A)`. -/
@[fun_prop]
theorem continuous_joinHalves {A : Type*} [TopologicalSpace A] :
    Continuous (fun p : (ℕ → A) × (ℕ → A) ↦ joinHalves p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : 0 ≤ i
  · exact ((continuous_apply i.toNat).comp continuous_snd).congr fun p ↦
      (joinHalves_of_nonneg p.1 p.2 hi).symm
  · exact ((continuous_apply (-i - 1).toNat).comp continuous_fst).congr fun p ↦
      (joinHalves_of_neg p.1 p.2 (not_le.mp hi)).symm

/-- Explicit homeomorphism `(ℤ → A) ≃ₜ (ℕ → A) × (ℕ → A)` for the product topologies, given by
`x ↦ (leftHalf x, rightHalf x)` and `(xL, xR) ↦ joinHalves xL xR`. -/
def splitHalvesHomeomorph (A : Type*) [TopologicalSpace A] :
    (ℤ → A) ≃ₜ (ℕ → A) × (ℕ → A) where
  toEquiv := splitHalvesEquiv A
  continuous_toFun := continuous_leftHalf.prodMk continuous_rightHalf
  continuous_invFun := continuous_joinHalves

/-- Evaluation of `splitHalvesHomeomorph` yields `(leftHalf x, rightHalf x)`. -/
@[simp, grind =]
theorem splitHalvesHomeomorph_apply {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    splitHalvesHomeomorph A x = (leftHalf x, rightHalf x) := rfl

/-- Evaluation of `(splitHalvesHomeomorph A).symm` joins the pair `(p.1, p.2)`. -/
@[simp, grind =]
theorem splitHalvesHomeomorph_symm_apply {A : Type*} [TopologicalSpace A]
    (p : (ℕ → A) × (ℕ → A)) :
    (splitHalvesHomeomorph A).symm p = joinHalves p.1 p.2 := rfl

/-- The underlying equivalence of `splitHalvesHomeomorph A` is `splitHalvesEquiv A`. -/
theorem toEquiv_splitHalvesHomeomorph (A : Type*) [TopologicalSpace A] :
    (splitHalvesHomeomorph A).toEquiv = splitHalvesEquiv A := rfl

/-- Projecting `twoSidedShift A` to the right half yields `Dynamics.oneSidedShift`. -/
theorem rightHalf_twoSidedShift {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    rightHalf (twoSidedShift A x) = oneSidedShift (rightHalf x) := by
  funext k
  simp only [rightHalf_apply, twoSidedShift_apply, oneSidedShift_apply, Nat.cast_add,
    Nat.cast_one]

/-- Projecting any forward iterate of `twoSidedShift A` to the right half yields the matching
iterate of `oneSidedShift`. -/
theorem rightHalf_twoSidedShift_iterate {A : Type*} [TopologicalSpace A] (n : ℕ) (x : ℤ → A) :
    rightHalf ((⇑(twoSidedShift A))^[n] x) = (oneSidedShift (A := A))^[n] (rightHalf x) :=
  Function.Semiconj.iterate_right rightHalf_twoSidedShift n x

/-- A memoryless right-neighbor cellular automaton projects along `rightHalf` to the matching
one-sided memoryless cellular automaton. -/
theorem rightHalf_memorylessTwoSidedCA {A B : Type*} (τ : A → A → B) (x : ℤ → A) :
    rightHalf (memorylessTwoSidedCA τ x) = memorylessOneSidedCA τ (rightHalf x) := by
  funext k
  simp only [rightHalf_apply, memorylessTwoSidedCA_apply, memorylessOneSidedCA_apply,
    Nat.cast_add, Nat.cast_one]

/-- Every iterate of a self-map memoryless right-neighbor cellular automaton projects along
`rightHalf` to the matching iterate of `memorylessOneSidedCA`. -/
theorem rightHalf_memorylessTwoSidedCA_iterate {A : Type*} (τ : A → A → A) (n : ℕ)
    (x : ℤ → A) :
    rightHalf ((memorylessTwoSidedCA τ)^[n] x) =
      (memorylessOneSidedCA τ)^[n] (rightHalf x) :=
  Function.Semiconj.iterate_right (rightHalf_memorylessTwoSidedCA τ) n x

end SequenceSplitting

/-! ### Non-vacuity and hypothesis-separation witnesses -/

section Witnesses

/-- On `ℤ → Bool`, the binary XOR memoryless cellular automaton `memorylessTwoSidedCA xor` is
continuous, surjective, and non-injective. -/
theorem continuous_surjective_not_injective_memorylessTwoSidedCA_xor :
    Continuous (memorylessTwoSidedCA xor) ∧
      Function.Surjective (memorylessTwoSidedCA xor) ∧
      ¬ Function.Injective (memorylessTwoSidedCA xor) := by
  refine ⟨continuous_memorylessTwoSidedCA xor, fun y ↦ ?_, fun hinj ↦ ?_⟩
  · let xR : ℕ → Bool := Nat.rec false fun k acc ↦ xor acc (y k)
    let xL : ℕ → Bool := Nat.rec (y (-1)) fun k acc ↦ xor (y (-(k : ℤ) - 2)) acc
    refine ⟨joinHalves xL xR, funext fun i ↦ ?_⟩
    cases i with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, memorylessTwoSidedCA_apply, joinHalves_natCast]
      have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hk1, joinHalves_natCast]
      change xor (xR k) (xor (xR k) (y k)) = y k
      cases xR k <;> cases y k <;> rfl
    | negSucc k =>
      simp only [memorylessTwoSidedCA_apply, joinHalves_negSucc]
      cases k with
      | zero =>
        change xor (xL 0) (joinHalves xL xR 0) = y (-1)
        rw [joinHalves_zero]
        change xor (y (-1)) false = y (-1)
        cases y (-1) <;> rfl
      | succ k =>
        have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        rw [hsucc, joinHalves_negSucc]
        have hidx : -(k : ℤ) - 2 = Int.negSucc (k + 1) := by omega
        change xor (xor (y (-(k : ℤ) - 2)) (xL k)) (xL k) = y (Int.negSucc (k + 1))
        rw [hidx]
        cases y (Int.negSucc (k + 1)) <;> cases xL k <;> rfl
  · have heq : memorylessTwoSidedCA xor (fun _ ↦ false) =
        memorylessTwoSidedCA xor (fun _ ↦ true) :=
      funext fun _ ↦ rfl
    exact Bool.false_ne_true (congrFun (hinj heq) 0)

/-- For the `Bool` seed `...000.1000...`, the right half is fixed under every iterate of
`memorylessTwoSidedCA xor`, whereas the full two-sided configuration is not fixed. -/
theorem rightHalf_iterate_boolSeed_fixed_and_twoSided_ne :
    let seed : ℤ → Bool := joinHalves (fun _ ↦ false) (fun k ↦ decide (k = 0))
    (∀ n : ℕ, rightHalf ((memorylessTwoSidedCA xor)^[n] seed) = rightHalf seed) ∧
      memorylessTwoSidedCA xor seed ≠ seed := by
  intro seed
  have hstep : memorylessOneSidedCA xor (rightHalf seed) = rightHalf seed := by
    funext k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [memorylessOneSidedCA_apply, rightHalf_apply, seed, joinHalves_natCast]
      simp
  refine ⟨fun n ↦ ?_, fun hfix ↦ ?_⟩
  · rw [rightHalf_memorylessTwoSidedCA_iterate, Function.IsFixedPt.iterate hstep n]
  · have hneg1 := congrFun hfix (-1)
    have hz : (-1 : ℤ) + 1 = 0 := rfl
    simp only [memorylessTwoSidedCA_apply, seed, hz, joinHalves_zero, joinHalves_neg_one] at hneg1
    exact Bool.false_ne_true hneg1.symm

/-- Unlike `rightHalf`, `leftHalf` does not intertwine `twoSidedShift Bool` with
`oneSidedShift`. -/
theorem exists_leftHalf_twoSidedShift_ne_oneSidedShift_leftHalf :
    ∃ x : ℤ → Bool, leftHalf (twoSidedShift Bool x) ≠ oneSidedShift (leftHalf x) := by
  refine ⟨joinHalves (fun _ ↦ false) (fun _ ↦ true), fun h ↦ ?_⟩
  have h0 := congrFun h 0
  have hz : (-(0 : ℕ) : ℤ) - 1 + 1 = 0 := by omega
  have hm2 : (-(1 : ℕ) : ℤ) - 1 = Int.negSucc 1 := rfl
  simp only [leftHalf_apply, twoSidedShift_apply, oneSidedShift_apply, zero_add] at h0
  rw [hz, joinHalves_zero, hm2, joinHalves_negSucc] at h0
  exact Bool.false_ne_true h0.symm

/-- The radius-`1` left-neighbor shift `x ↦ (i ↦ x (i - 1))` cannot be represented as any
`memorylessTwoSidedCA τ`, showing that `twoSidedCA 1` strictly extends memoryless rules. -/
theorem not_exists_memorylessTwoSidedCA_eq_leftShift :
    ¬ ∃ τ : Bool → Bool → Bool,
      twoSidedCA 1 (fun w : Fin (2 * 1 + 1) → Bool ↦ w 0) = memorylessTwoSidedCA τ := by
  rintro ⟨τ, hτ⟩
  let x₀ : ℤ → Bool := fun _ ↦ false
  let x₁ : ℤ → Bool := fun i ↦ decide (i = -1)
  have hmem : memorylessTwoSidedCA τ x₀ 0 = memorylessTwoSidedCA τ x₁ 0 :=
    memorylessTwoSidedCA_apply_congr τ (by simp [x₀, x₁]) (by simp [x₀, x₁])
  have hca := congrFun (congrFun hτ x₀) 0
  have hca₁ := congrFun (congrFun hτ x₁) 0
  have h0 : twoSidedCA 1 (fun w : Fin (2 * 1 + 1) → Bool ↦ w 0) x₀ 0 = false := rfl
  have h1 : twoSidedCA 1 (fun w : Fin (2 * 1 + 1) → Bool ↦ w 0) x₁ 0 = true := by
    simp [twoSidedCA_apply, twoSidedWindow_apply, x₁]
  rw [h0] at hca
  rw [h1] at hca₁
  exact Bool.false_ne_true (hca.trans (hmem.trans hca₁.symm))

/-- Over the non-discrete alphabet `ℝ`, the discontinuous indicator local rule on radius `0`
yields a discontinuous `twoSidedCA`, witnessing that `[DiscreteTopology A]` (or continuity of `τ`)
cannot be dropped from `continuous_twoSidedCA`. -/
theorem not_continuous_twoSidedCA_real_step :
    ¬ Continuous
      (twoSidedCA 0 (fun w : Fin (2 * 0 + 1) → ℝ ↦ if 0 ≤ w 0 then (1 : ℝ) else 0)) := by
  intro hcont
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else 0
  have hg : Continuous g := by
    have h0 := ((continuous_apply (0 : ℤ)).comp hcont).comp
      (continuous_pi fun _ : ℤ ↦ continuous_id)
    refine h0.congr fun t ↦ ?_
    simp only [Function.comp_apply, twoSidedCA_apply, twoSidedWindow_apply, g]
    rfl
  have hpre : IsOpen (g ⁻¹' Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage hg
  have h0mem : (0 : ℝ) ∈ g ⁻¹' Set.Ioi (1 / 2 : ℝ) := by simp [g]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0mem
  have hmem : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith
  have hval := hball hmem
  have hneg : ¬ (0 ≤ -(ε / 2)) := by linarith
  simp only [Set.mem_preimage, Set.mem_Ioi, g, ite_eq_right hneg] at hval
  norm_num at hval

end Witnesses

end Dynamics
