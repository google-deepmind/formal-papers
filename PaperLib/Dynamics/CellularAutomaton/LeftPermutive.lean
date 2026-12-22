module

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import PaperLib.Dynamics.Topological.Embedding

/-!
# Left-Permutive Radius-1 Cellular Automata and Triangular Uniqueness

This module develops the general theory of left-permutive radius-`1` two-sided cellular automata
on `ℤ → A`. A local rule `τ : (Fin 3 → A) → A` (equivalently, a ternary rule `A → A → A → A`) is
left-permutive if fixing the center and right-neighbor coordinates yields a bijection (or in
particular an injection) in the left-neighbor coordinate. Under left permutivity, any discrepancy
between two configurations that agree on all nonnegative coordinates propagates strictly rightward
along a space-time diagonal and reaches the central column `0` at time equal to the depth of the
rightmost differing negative coordinate.

## Main declarations

* `Dynamics.IsLeftPermutive`: predicate stating that a ternary local rule `τ : A → A → A → A` is
  bijective in its left argument for every choice of center and right neighbor.
* `Dynamics.radiusOneRule`: adapter turning a ternary rule `τ : A → A → A → A` into a radius-`1`
  window rule `(Fin (2 * 1 + 1) → A) → A`.
* `Dynamics.radiusOneCA`: the two-sided radius-`1` cellular automaton
  `twoSidedCA 1 (radiusOneRule τ)` with `(radiusOneCA τ x) i = τ (x (i - 1)) (x i) (x (i + 1))`.
* `Dynamics.centralTrace`: the central space-time column `t ↦ (F^[t] x) 0` (definitionally
  `spaceTimeColumn F x 0`).
* `Dynamics.radiusOneCA_iterate_eq_of_eq_on_Icc`: finite light-cone locality — if two configurations
  agree on `[i - t, i + t]`, their `t`-th iterates agree at `i`.
* `Dynamics.radiusOneCA_iterate_eq_of_eq_on_Ici`: right-half light-cone preservation — if two
  configurations agree on `[k, ∞)`, their `t`-th iterates agree on `[k + t, ∞)`.
* `Dynamics.radiusOneCA_iterate_ne_along_diag`: diagonal discrepancy propagation for a
  left-permutive radius-`1` cellular automaton — if `x` and `y` differ at `i` and agree strictly to
  the right of `i`, then their `t`-th iterates differ at `i + t` and agree strictly to the right
  of `i + t`.
* `Dynamics.eq_on_Icc_neg_of_centralTrace_eq_prefix`: finite-prefix triangular uniqueness — if `x`
  and `y` agree on `[0, ∞)` and their central traces agree for `0 ≤ t ≤ r`, then `x` and `y` agree
  at every site `i ≥ -(r : ℤ)` (in particular on `[-r, -1]`).
* `Dynamics.eq_of_eq_on_nonneg_of_centralTrace_eq`: full triangular uniqueness — if `x` and `y`
  agree on `[0, ∞)` and have equal central traces, then `x = y`.
* `Dynamics.isLeftPermutive_xor_or`: non-vacuity witness showing `(a, b, c) ↦ xor a (b || c)` is
  left-permutive on `Bool`.
* `Dynamics.not_eq_of_eq_on_nonneg_of_centralTrace_eq_const`: sharpness witness showing triangular
  uniqueness fails without left permutivity (constant false rule on `Bool`).

## References

* David L. Condrey, *Finite Configurations Cannot Generate a Constant Trace in Rule 30*,
  arXiv:2609.09431 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section LeftPermutiveDefs

/-- A ternary local rule `τ : A → A → A → A` is *left-permutive* if for every fixed center `b` and
right neighbor `c`, the map `a ↦ τ a b c` is bijective. -/
def IsLeftPermutive {A : Type*} (τ : A → A → A → A) : Prop :=
  ∀ b c : A, Function.Bijective fun a ↦ τ a b c

/-- Definitional expansion of `IsLeftPermutive`. -/
theorem isLeftPermutive_def {A : Type*} (τ : A → A → A → A) :
    IsLeftPermutive τ ↔ ∀ b c : A, Function.Bijective fun a ↦ τ a b c := Iff.rfl

/-- Characterization of `IsLeftPermutive`. -/
@[simp, grind =]
theorem isLeftPermutive_iff {A : Type*} (τ : A → A → A → A) :
    IsLeftPermutive τ ↔ ∀ b c : A, Function.Bijective fun a ↦ τ a b c := Iff.rfl

/-- Left permutivity implies injectivity in the left coordinate for every center and right
neighbor. -/
theorem IsLeftPermutive.injective {A : Type*} {τ : A → A → A → A} (hτ : IsLeftPermutive τ)
    (b c : A) : Function.Injective fun a ↦ τ a b c :=
  (hτ b c).1

/-- Left permutivity implies surjectivity in the left coordinate for every center and right
neighbor. -/
theorem IsLeftPermutive.surjective {A : Type*} {τ : A → A → A → A} (hτ : IsLeftPermutive τ)
    (b c : A) : Function.Surjective fun a ↦ τ a b c :=
  (hτ b c).2

/-- Left permutivity preserves inequality in the left argument when center and right neighbor
coincide. -/
theorem IsLeftPermutive.ne_of_ne {A : Type*} {τ : A → A → A → A} (hτ : IsLeftPermutive τ)
    {a₁ a₂ b c : A} (h : a₁ ≠ a₂) : τ a₁ b c ≠ τ a₂ b c :=
  fun heq ↦ h ((hτ.injective b c) heq)

/-- Convert a ternary local rule `τ : A → A → A → A` into a centered radius-`1` window rule
`(Fin (2 * 1 + 1) → A) → A`. -/
def radiusOneRule {A : Type*} (τ : A → A → A → A) (w : Fin (2 * 1 + 1) → A) : A :=
  τ (w 0) (w 1) (w 2)

/-- Definitional expansion of `radiusOneRule`. -/
theorem radiusOneRule_def {A : Type*} (τ : A → A → A → A) :
    radiusOneRule τ = fun w ↦ τ (w 0) (w 1) (w 2) := rfl

/-- Evaluation of `radiusOneRule` on a radius-`1` window `w`. -/
@[simp, grind =]
theorem radiusOneRule_apply {A : Type*} (τ : A → A → A → A) (w : Fin (2 * 1 + 1) → A) :
    radiusOneRule τ w = τ (w 0) (w 1) (w 2) := rfl

/-- Two-sided radius-`1` cellular automaton induced by a ternary local rule `τ : A → A → A → A`,
defined as `twoSidedCA 1 (radiusOneRule τ)`. -/
def radiusOneCA {A : Type*} (τ : A → A → A → A) : (ℤ → A) → (ℤ → A) :=
  twoSidedCA 1 (radiusOneRule τ)

/-- Definitional expansion of `radiusOneCA`. -/
theorem radiusOneCA_def {A : Type*} (τ : A → A → A → A) :
    radiusOneCA τ = twoSidedCA 1 (radiusOneRule τ) := rfl

/-- Pointwise evaluation of `radiusOneCA τ` at site `i : ℤ`. -/
@[simp, grind =]
theorem radiusOneCA_apply {A : Type*} (τ : A → A → A → A) (x : ℤ → A) (i : ℤ) :
    radiusOneCA τ x i = τ (x (i - 1)) (x i) (x (i + 1)) := by
  simp only [radiusOneCA, twoSidedCA_apply, radiusOneRule_apply, twoSidedWindow_apply]
  have h0 : i - (1 : ℕ) + ((0 : Fin (2 * 1 + 1)).val : ℤ) = i - 1 := by
    change i - 1 + 0 = i - 1; omega
  have h1 : i - (1 : ℕ) + ((1 : Fin (2 * 1 + 1)).val : ℤ) = i := by
    change i - 1 + 1 = i; omega
  have h2 : i - (1 : ℕ) + ((2 : Fin (2 * 1 + 1)).val : ℤ) = i + 1 := by
    change i - 1 + 2 = i + 1; omega
  rw [h0, h1, h2]

/-- Over a discrete alphabet `A`, every `radiusOneCA τ` is continuous. -/
theorem continuous_radiusOneCA {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (τ : A → A → A → A) : Continuous (radiusOneCA τ) :=
  continuous_twoSidedCA 1 (radiusOneRule τ)

/-- Translation equivariance: `radiusOneCA τ` commutes with `i ↦ x (i + k)`. -/
theorem radiusOneCA_translate {A : Type*} (τ : A → A → A → A) (x : ℤ → A) (k i : ℤ) :
    radiusOneCA τ (fun j ↦ x (j + k)) i = radiusOneCA τ x (i + k) := by
  simp only [radiusOneCA_apply]
  have h1 : i - 1 + k = i + k - 1 := by omega
  have h2 : i + 1 + k = i + k + 1 := by omega
  rw [h1, h2]

/-- Iterated translation equivariance for `radiusOneCA τ`. -/
theorem radiusOneCA_iterate_translate {A : Type*} (τ : A → A → A → A) (x : ℤ → A) (k : ℤ)
    (t : ℕ) (i : ℤ) :
    (radiusOneCA τ)^[t] (fun j ↦ x (j + k)) i = ((radiusOneCA τ)^[t] x) (i + k) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      radiusOneCA_apply, radiusOneCA_apply, ih (i - 1), ih i, ih (i + 1)]
    have h1 : i - 1 + k = i + k - 1 := by omega
    have h2 : i + 1 + k = i + k + 1 := by omega
    rw [h1, h2]

/-- The central temporal trace `Tr(x)_t = (F^[t] x) 0` of a two-sided dynamical map `F` on `ℤ → A`,
equal to `spaceTimeColumn F x 0`. -/
def centralTrace {A : Type*} (F : (ℤ → A) → (ℤ → A)) (x : ℤ → A) : ℕ → A :=
  spaceTimeColumn F x 0

/-- Definitional expansion of `centralTrace`. -/
theorem centralTrace_def {A : Type*} (F : (ℤ → A) → (ℤ → A)) (x : ℤ → A) :
    centralTrace F x = spaceTimeColumn F x 0 := rfl

/-- Pointwise evaluation of `centralTrace` at time `t : ℕ`. -/
@[simp, grind =]
theorem centralTrace_apply {A : Type*} (F : (ℤ → A) → (ℤ → A)) (x : ℤ → A) (t : ℕ) :
    centralTrace F x t = (F^[t] x) 0 := rfl

/-- The central trace at time `0` is `x 0`. -/
theorem centralTrace_zero {A : Type*} (F : (ℤ → A) → (ℤ → A)) (x : ℤ → A) :
    centralTrace F x 0 = x 0 := rfl

/-- Time-shift identity for `centralTrace`: `centralTrace F x (s + t) = centralTrace F (F^[t] x) s`.
-/
theorem centralTrace_add {A : Type*} (F : (ℤ → A) → (ℤ → A)) (x : ℤ → A) (s t : ℕ) :
    centralTrace F x (s + t) = centralTrace F (F^[t] x) s :=
  spaceTimeColumn_add F x 0 s t

/-- Translating a configuration by `k` turns column `k` into the central trace. -/
theorem centralTrace_radiusOneCA_translate {A : Type*} (τ : A → A → A → A) (x : ℤ → A) (k : ℤ)
    (t : ℕ) :
    centralTrace (radiusOneCA τ) (fun j ↦ x (j + k)) t =
      spaceTimeColumn (radiusOneCA τ) x k t := by
  simp only [centralTrace_apply, spaceTimeColumn_apply, radiusOneCA_iterate_translate, zero_add]

end LeftPermutiveDefs

section LightConeAndTriangularUniqueness

/-- Finite light-cone locality: if `x` and `y` agree on `[i - t, i + t]`, then their `t`-th
iterates under `radiusOneCA τ` agree at `i`. -/
theorem radiusOneCA_iterate_eq_of_eq_on_Icc {A : Type*} (τ : A → A → A → A) {x y : ℤ → A}
    {i : ℤ} {t : ℕ} (h : ∀ j : ℤ, i - (t : ℤ) ≤ j → j ≤ i + (t : ℤ) → x j = y j) :
    ((radiusOneCA τ)^[t] x) i = ((radiusOneCA τ)^[t] y) i := by
  induction t generalizing i with
  | zero =>
    exact h i (by omega) (by omega)
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      radiusOneCA_apply, radiusOneCA_apply]
    have hL : ((radiusOneCA τ)^[t] x) (i - 1) = ((radiusOneCA τ)^[t] y) (i - 1) :=
      ih fun j hj₁ hj₂ ↦ h j (by omega) (by omega)
    have hC : ((radiusOneCA τ)^[t] x) i = ((radiusOneCA τ)^[t] y) i :=
      ih fun j hj₁ hj₂ ↦ h j (by omega) (by omega)
    have hR : ((radiusOneCA τ)^[t] x) (i + 1) = ((radiusOneCA τ)^[t] y) (i + 1) :=
      ih fun j hj₁ hj₂ ↦ h j (by omega) (by omega)
    rw [hL, hC, hR]

/-- Central-trace light-cone locality: if `x` and `y` agree on `[-t, t]`, then their central traces
under `radiusOneCA τ` agree at time `t`. -/
theorem centralTrace_eq_of_eq_on_Icc {A : Type*} (τ : A → A → A → A) {x y : ℤ → A} {t : ℕ}
    (h : ∀ j : ℤ, -(t : ℤ) ≤ j → j ≤ (t : ℤ) → x j = y j) :
    centralTrace (radiusOneCA τ) x t = centralTrace (radiusOneCA τ) y t :=
  radiusOneCA_iterate_eq_of_eq_on_Icc τ (i := 0) (t := t) fun j hj₁ hj₂ ↦
    h j (by omega) (by omega)

/-- Right half-line light-cone preservation: if `x` and `y` agree on `[k, ∞)`, then their `t`-th
iterates under `radiusOneCA τ` agree on `[k + t, ∞)`. -/
theorem radiusOneCA_iterate_eq_of_eq_on_Ici {A : Type*} (τ : A → A → A → A) {x y : ℤ → A}
    {k : ℤ} (h : ∀ j : ℤ, k ≤ j → x j = y j) (t : ℕ) {i : ℤ} (hi : k + (t : ℤ) ≤ i) :
    ((radiusOneCA τ)^[t] x) i = ((radiusOneCA τ)^[t] y) i :=
  radiusOneCA_iterate_eq_of_eq_on_Icc τ fun j hj₁ _ ↦ h j (by omega)

/-- Diagonal discrepancy propagation for a left-permutive radius-`1` cellular automaton: if `x` and
`y` differ at site `k` and agree at every site strictly to the right of `k`, then for every `t : ℕ`
their `t`-th iterates differ at `k + t` and agree at every site strictly to the right of `k + t`.
-/
theorem radiusOneCA_iterate_ne_along_diag {A : Type*} {τ : A → A → A → A}
    (hτ : IsLeftPermutive τ) {x y : ℤ → A} {k : ℤ}
    (hne : x k ≠ y k) (hright : ∀ j : ℤ, k < j → x j = y j) (t : ℕ) :
    ((radiusOneCA τ)^[t] x) (k + (t : ℤ)) ≠ ((radiusOneCA τ)^[t] y) (k + (t : ℤ)) ∧
      ∀ j : ℤ, k + (t : ℤ) < j → ((radiusOneCA τ)^[t] x) j = ((radiusOneCA τ)^[t] y) j := by
  induction t with
  | zero =>
    simpa using ⟨hne, hright⟩
  | succ t ih =>
    obtain ⟨ih_ne, ih_right⟩ := ih
    constructor
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        radiusOneCA_apply, radiusOneCA_apply]
      have hsub : k + ((t + 1 : ℕ) : ℤ) - 1 = k + (t : ℤ) := by omega
      have hC : ((radiusOneCA τ)^[t] x) (k + ((t + 1 : ℕ) : ℤ)) =
          ((radiusOneCA τ)^[t] y) (k + ((t + 1 : ℕ) : ℤ)) := ih_right _ (by omega)
      have hR : ((radiusOneCA τ)^[t] x) (k + ((t + 1 : ℕ) : ℤ) + 1) =
          ((radiusOneCA τ)^[t] y) (k + ((t + 1 : ℕ) : ℤ) + 1) := ih_right _ (by omega)
      rw [hsub, hC, hR]
      exact hτ.ne_of_ne ih_ne
    · intro j hj
      exact radiusOneCA_iterate_eq_of_eq_on_Ici τ (k := k + 1) (fun u hu ↦ hright u (by omega))
        (t + 1) (by omega)

/-- Finite-prefix triangular uniqueness (half-line form): if `τ` is left-permutive, `x` and `y`
agree on `[0, ∞)`, and their central traces agree for all `0 ≤ t ≤ r`, then `x` and `y` agree at
every coordinate `i ≥ -(r : ℤ)`. -/
theorem eq_on_Ici_neg_of_centralTrace_eq_prefix {A : Type*} {τ : A → A → A → A}
    (hτ : IsLeftPermutive τ) {x y : ℤ → A} {r : ℕ}
    (hright : ∀ i : ℤ, 0 ≤ i → x i = y i)
    (htrace : ∀ t : ℕ, t ≤ r →
      centralTrace (radiusOneCA τ) x t = centralTrace (radiusOneCA τ) y t) :
    ∀ i : ℤ, -(r : ℤ) ≤ i → x i = y i := by
  suffices hnat : ∀ n : ℕ, n ≤ r → x (-(n : ℤ)) = y (-(n : ℤ)) by
    intro i hi
    by_cases h0 : 0 ≤ i
    · exact hright i h0
    · have hle : (-i).toNat ≤ r := by omega
      have hcast : -(((-i).toNat : ℕ) : ℤ) = i := by omega
      have h := hnat (-i).toNat hle
      rwa [hcast] at h
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simpa using hright 0 le_rfl
    · by_contra hne
      have hgt : ∀ j : ℤ, -(n : ℤ) < j → x j = y j := by
        intro j hj
        by_cases hj0 : 0 ≤ j
        · exact hright j hj0
        · have hm_lt : (-j).toNat < n := by omega
          have hcast : -(((-j).toNat : ℕ) : ℤ) = j := by omega
          have h := ih (-j).toNat hm_lt (by omega)
          rwa [hcast] at h
      have hdiag := (radiusOneCA_iterate_ne_along_diag hτ hne hgt n).1
      have hzero : -(n : ℤ) + (n : ℤ) = 0 := by omega
      rw [hzero] at hdiag
      exact hdiag (htrace n hn)

/-- Finite-prefix triangular uniqueness on `[-r, -1]`: if `τ` is left-permutive, `x` and `y` agree
on `[0, ∞)`, and their central traces agree for `0 ≤ t ≤ r`, then `x i = y i` for every
`-(r : ℤ) ≤ i ≤ -1`. -/
theorem eq_on_Icc_neg_of_centralTrace_eq_prefix {A : Type*} {τ : A → A → A → A}
    (hτ : IsLeftPermutive τ) {x y : ℤ → A} {r : ℕ}
    (hright : ∀ i : ℤ, 0 ≤ i → x i = y i)
    (htrace : ∀ t : ℕ, t ≤ r →
      centralTrace (radiusOneCA τ) x t = centralTrace (radiusOneCA τ) y t) :
    ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ -1 → x i = y i :=
  fun i hi _ ↦ eq_on_Ici_neg_of_centralTrace_eq_prefix hτ hright htrace i hi

/-- Full triangular uniqueness: if `τ` is left-permutive and two configurations `x, y : ℤ → A`
agree at every coordinate `i ≥ 0` and have the same central trace, then `x = y`. -/
theorem eq_of_eq_on_nonneg_of_centralTrace_eq {A : Type*} {τ : A → A → A → A}
    (hτ : IsLeftPermutive τ) {x y : ℤ → A}
    (hright : ∀ i : ℤ, 0 ≤ i → x i = y i)
    (htrace : centralTrace (radiusOneCA τ) x = centralTrace (radiusOneCA τ) y) :
    x = y := by
  funext i
  by_cases h0 : 0 ≤ i
  · exact hright i h0
  · exact eq_on_Ici_neg_of_centralTrace_eq_prefix hτ (r := (-i).toNat) hright
      (fun t _ ↦ congrFun htrace t) i (by omega)

end LightConeAndTriangularUniqueness

section Witnesses

/-- Non-vacuity witness: the Rule 30 local rule `(a, b, c) ↦ xor a (b || c)` is left-permutive on
`Bool`. -/
theorem isLeftPermutive_xor_or :
    IsLeftPermutive (fun a b c : Bool ↦ xor a (b || c)) := by
  intro b c
  constructor
  · intro a₁ a₂ h
    cases a₁ <;> cases a₂ <;> cases b <;> cases c <;> simp_all
  · intro y
    refine ⟨xor y (b || c), ?_⟩
    cases y <;> cases b <;> cases c <;> rfl

/-- Sharpness witness: dropping left permutivity falsifies triangular uniqueness; under the
constant-false rule on `Bool`, distinct configurations agreeing on `[0, ∞)` share the same central
trace. -/
theorem not_eq_of_eq_on_nonneg_of_centralTrace_eq_const :
    let τ : Bool → Bool → Bool → Bool := fun _ _ _ ↦ false
    ∃ x y : ℤ → Bool,
      (∀ i : ℤ, 0 ≤ i → x i = y i) ∧
        centralTrace (radiusOneCA τ) x = centralTrace (radiusOneCA τ) y ∧
        x ≠ y := by
  intro τ
  refine ⟨fun _ ↦ false, fun i ↦ decide (i = -1), ?_, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ -1 := by omega
    simp [hne]
  · funext t
    cases t with
    | zero =>
      simp [centralTrace_apply]
    | succ t =>
      simp [centralTrace_apply, Function.iterate_succ_apply', radiusOneCA_apply, τ]
  · intro h
    have hneg1 := congrFun h (-1)
    simp at hneg1

end Witnesses

end Dynamics
