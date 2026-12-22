module

public import PaperLib.Probability.SublinearExpectation.Extended
public import PaperLib.Probability.SublinearExpectation.PengTestSpace

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Data.EReal.Operations

/-!
# Peng Sublinear Expectation Spaces, Calculus, and Induced Capacities

This module develops Peng's axiomatic framework for sublinear expectation spaces on measurable
spaces, building on the test function spaces $C_{l,\mathrm{Lip}}$ and $C_{b,\mathrm{Lip}}$
in `PaperLib.Probability.SublinearExpectation.PengTestSpace` (while credal measure-envelope
realizations and non-degenerate witnesses are developed in
`PaperLib.Probability.SublinearExpectation.PengCredal`):
1. **Peng observable spaces and sublinear expectation spaces**: `IsPengObservableSpace` (measurable
   observables closed under `n`-ary `IsPengLocalLip` compositions, hence constants, lattice/ring
   operations, finite sums/products, and power moduli) and `IsPengSublinearExpectation` on
   `EReal`-valued expectations, together with the conjugate lower expectation
   `pengLowerExpectation`.
2. **Sublinear expectation calculus**: cash-additivity, boundedness/finiteness transfer, $C_r$
   inequality (`map_abs_add_rpow_le`), convex and $L^p$ Jensen inequalities (`jensen_comp_le`,
   `jensen_abs_rpow_le`), and guarded finite-sum subadditivity (`map_sum_le`).
3. **Induced Peng capacities**: outer `IsPengLocalLip`-observable approximations
   `pengUpperCapacity` and conjugate `pengLowerCapacity`, capacity axioms, indicator sandwich
   bounds (in `EReal` and `toReal`), and Markov inequalities for nonnegative observables and
   `|X| ^ p` (`1 ≤ p`).

## Main declarations

* `ProbabilityTheory.IsPengObservableSpace`, `ProbabilityTheory.IsPengSublinearExpectation`,
  `ProbabilityTheory.pengLowerExpectation`: Peng observable spaces closed under `IsPengLocalLip`
  compositions, axiomatic Peng sublinear expectation spaces with guarded `EReal` subadditivity,
  and conjugate lower expectations.
* `ProbabilityTheory.IsPengObservableSpace.pow_mem`,
  `ProbabilityTheory.IsPengObservableSpace.max_abs_one_rpow_mem`,
  `ProbabilityTheory.IsPengObservableSpace.prod_mem`,
  `ProbabilityTheory.IsPengObservableSpace.sum_mem`: algebraic, power, regularized-rpow, and
  finite-sum/product closure for Peng observable spaces.
* `ProbabilityTheory.IsPengSublinearExpectation.map_add_const`,
  `ProbabilityTheory.IsPengSublinearExpectation.finite_of_abs_expectation_ne_top`,
  `ProbabilityTheory.IsPengSublinearExpectation.map_abs_add_rpow_le`,
  `ProbabilityTheory.IsPengSublinearExpectation.jensen_comp_le`,
  `ProbabilityTheory.IsPengSublinearExpectation.jensen_abs_rpow_le`,
  `ProbabilityTheory.IsPengSublinearExpectation.map_sum_le`: sublinear expectation calculus.
* `ProbabilityTheory.pengUpperCapacity`, `ProbabilityTheory.pengLowerCapacity`,
  `ProbabilityTheory.IsPengSublinearExpectation.pengUpperCapacity_le_toReal_of_indicator_le`,
  `ProbabilityTheory.IsPengSublinearExpectation.toReal_le_pengUpperCapacity_of_le_indicator`,
  `ProbabilityTheory.IsPengSublinearExpectation.pengUpperCapacity_abs_rpow_markov_ge`:
  induced upper and lower Peng capacities, `EReal`/`toReal` indicator sandwiches, and Markov
  bounds.

## References

* Yi Wu, Xuejun Wang, *The von Bahr-Esseen type inequality under sub-linear expectations and
  applications*, arXiv:2312.08781 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Peng observable spaces, sublinear expectation spaces, and calculus -/

section PengSpaceDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Peng observable space** `𝓗 ⊆ Ω → ℝ`: measurable observables closed under `n`-ary
`IsPengLocalLip` compositions (including constants at `n = 0`). -/
def IsPengObservableSpace (𝓗 : Set (Ω → ℝ)) : Prop :=
  (∀ X ∈ 𝓗, Measurable X) ∧
    ∀ (n : ℕ) (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ),
      (∀ i, X i ∈ 𝓗) → IsPengLocalLip φ → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗

/-- Definitional unfolding of `IsPengObservableSpace 𝓗`. -/
theorem isPengObservableSpace_def (𝓗 : Set (Ω → ℝ)) :
    IsPengObservableSpace 𝓗 =
      ((∀ X ∈ 𝓗, Measurable X) ∧
        ∀ (n : ℕ) (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ),
          (∀ i, X i ∈ 𝓗) → IsPengLocalLip φ → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗) := by rfl

/-- Characterization of `IsPengObservableSpace 𝓗`. -/
@[simp, grind =] theorem isPengObservableSpace_iff {𝓗 : Set (Ω → ℝ)} :
    IsPengObservableSpace 𝓗 ↔
      (∀ X ∈ 𝓗, Measurable X) ∧
        ∀ (n : ℕ) (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ),
          (∀ i, X i ∈ 𝓗) → IsPengLocalLip φ → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗 := by rfl

/-- Every observable `X ∈ 𝓗` in a Peng observable space is measurable. -/
theorem IsPengObservableSpace.measurable {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) : Measurable X := h𝓗.1 X hX

/-- Closure of `𝓗` under `n`-ary `IsPengLocalLip` compositions. -/
theorem IsPengObservableSpace.comp_pi {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {n : ℕ} {X : Fin n → Ω → ℝ} {φ : (Fin n → ℝ) → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hφ : IsPengLocalLip φ) : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗 := h𝓗.2 n X φ hX hφ

/-- Closure of `𝓗` under unary `IsPengLocalLip` postcompositions `ω ↦ φ (X ω)`. -/
theorem IsPengObservableSpace.comp_one {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) {φ : ℝ → ℝ} (hφ : IsPengLocalLip φ) : (fun ω ↦ φ (X ω)) ∈ 𝓗 :=
  h𝓗.comp_pi (n := 1) (X := fun _ ↦ X) (φ := fun v ↦ φ (v 0)) (fun _ ↦ hX)
    (hφ.comp (isPengLocalLip_coord 0))

/-- Constant observables belong to every Peng observable space (via `n = 0`). -/
theorem IsPengObservableSpace.const_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    (c : ℝ) : (fun _ : Ω ↦ c) ∈ 𝓗 :=
  h𝓗.comp_pi (n := 0) (X := Fin.elim0) (φ := fun _ ↦ c) (fun i ↦ Fin.elim0 i)
    (isPengLocalLip_const c)

/-- The zero observable belongs to every Peng observable space. -/
theorem IsPengObservableSpace.zero_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗) :
    (0 : Ω → ℝ) ∈ 𝓗 := by
  change (fun _ : Ω ↦ (0 : ℝ)) ∈ 𝓗
  exact h𝓗.const_mem 0

/-- The unit constant observable belongs to every Peng observable space. -/
theorem IsPengObservableSpace.one_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗) :
    (1 : Ω → ℝ) ∈ 𝓗 := by
  change (fun _ : Ω ↦ (1 : ℝ)) ∈ 𝓗
  exact h𝓗.const_mem 1

/-- Closure of `𝓗` under negation. -/
theorem IsPengObservableSpace.neg_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) : -X ∈ 𝓗 := h𝓗.comp_one hX isPengLocalLip_id.neg

/-- Closure of `𝓗` under pointwise addition. -/
theorem IsPengObservableSpace.add_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) : X + Y ∈ 𝓗 :=
  h𝓗.comp_pi (n := 2) (X := ![X, Y]) (φ := fun v ↦ v 0 + v 1)
    (fun i ↦ by fin_cases i <;> assumption) ((isPengLocalLip_coord 0).add (isPengLocalLip_coord 1))

/-- Closure of `𝓗` under pointwise subtraction. -/
theorem IsPengObservableSpace.sub_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) : X - Y ∈ 𝓗 := by
  simpa only [sub_eq_add_neg] using h𝓗.add_mem hX (h𝓗.neg_mem hY)

/-- Closure of `𝓗` under scalar multiplication. -/
theorem IsPengObservableSpace.smul_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    (c : ℝ) {X : Ω → ℝ} (hX : X ∈ 𝓗) : (fun ω ↦ c * X ω) ∈ 𝓗 :=
  h𝓗.comp_one hX (isPengLocalLip_id.smul c)

/-- Closure of `𝓗` under pointwise absolute value. -/
theorem IsPengObservableSpace.abs_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) : (fun ω ↦ |X ω|) ∈ 𝓗 := h𝓗.comp_one hX isPengLocalLip_id.abs

/-- Closure of `𝓗` under pointwise maximum. -/
theorem IsPengObservableSpace.max_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) : (fun ω ↦ max (X ω) (Y ω)) ∈ 𝓗 :=
  h𝓗.comp_pi (n := 2) (X := ![X, Y]) (φ := fun v ↦ max (v 0) (v 1))
    (fun i ↦ by fin_cases i <;> assumption) ((isPengLocalLip_coord 0).max (isPengLocalLip_coord 1))

/-- Closure of `𝓗` under pointwise minimum. -/
theorem IsPengObservableSpace.min_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) : (fun ω ↦ min (X ω) (Y ω)) ∈ 𝓗 :=
  h𝓗.comp_pi (n := 2) (X := ![X, Y]) (φ := fun v ↦ min (v 0) (v 1))
    (fun i ↦ by fin_cases i <;> assumption) ((isPengLocalLip_coord 0).min (isPengLocalLip_coord 1))

/-- Closure of `𝓗` under pointwise multiplication. -/
theorem IsPengObservableSpace.mul_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) : (fun ω ↦ X ω * Y ω) ∈ 𝓗 :=
  h𝓗.comp_pi (n := 2) (X := ![X, Y]) (φ := fun v ↦ v 0 * v 1)
    (fun i ↦ by fin_cases i <;> assumption) ((isPengLocalLip_coord 0).mul (isPengLocalLip_coord 1))

/-- Closure of `𝓗` under natural-number powers `ω ↦ X ω ^ k`. -/
theorem IsPengObservableSpace.pow_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) (k : ℕ) : (fun ω ↦ X ω ^ k) ∈ 𝓗 :=
  h𝓗.comp_one hX (isPengLocalLip_id.pow k)

/-- Closure of `𝓗` under power-modulus maps `ω ↦ |X ω| ^ p` (`1 ≤ p`). -/
theorem IsPengObservableSpace.abs_rpow_mem {𝓗 : Set (Ω → ℝ)} (h𝓗 : IsPengObservableSpace 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) {p : ℝ} (hp : 1 ≤ p) : (fun ω ↦ |X ω| ^ p) ∈ 𝓗 :=
  h𝓗.comp_one hX (isPengLocalLip_abs_rpow hp)

/-- Closure of `𝓗` under regularized power-modulus maps `ω ↦ (Max.max |X ω| 1) ^ p`
(`0 ≤ p`). -/
theorem IsPengObservableSpace.max_abs_one_rpow_mem {𝓗 : Set (Ω → ℝ)}
    (h𝓗 : IsPengObservableSpace 𝓗) {X : Ω → ℝ} (hX : X ∈ 𝓗) {p : ℝ} (hp : 0 ≤ p) :
    (fun ω ↦ (Max.max |X ω| 1) ^ p) ∈ 𝓗 :=
  h𝓗.comp_one hX (isPengLocalLip_max_abs_one_rpow hp)

/-- Closure of `𝓗` under finite sums `ω ↦ ∑ i ∈ s, X i ω`. -/
theorem IsPengObservableSpace.sum_mem {ι : Type*} {𝓗 : Set (Ω → ℝ)}
    (h𝓗 : IsPengObservableSpace 𝓗) (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, X i ∈ 𝓗) : (fun ω ↦ ∑ i ∈ s, X i ω) ∈ 𝓗 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (0 : Ω → ℝ) ∈ 𝓗
    exact h𝓗.zero_mem
  | insert i t hi ih =>
    have hsum : (fun ω ↦ ∑ j ∈ insert i t, X j ω) = X i + fun ω ↦ ∑ j ∈ t, X j ω := by
      ext ω; simp [Finset.sum_insert hi]
    rw [hsum]; exact h𝓗.add_mem (hX i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

/-- Closure of `𝓗` under finite products `ω ↦ ∏ i ∈ s, X i ω`. -/
theorem IsPengObservableSpace.prod_mem {ι : Type*} {𝓗 : Set (Ω → ℝ)}
    (h𝓗 : IsPengObservableSpace 𝓗) (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, X i ∈ 𝓗) : (fun ω ↦ ∏ i ∈ s, X i ω) ∈ 𝓗 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    change (1 : Ω → ℝ) ∈ 𝓗
    exact h𝓗.one_mem
  | insert i t hi ih =>
    have hprod : (fun ω ↦ ∏ j ∈ insert i t, X j ω) = fun ω ↦ X i ω * ∏ j ∈ t, X j ω := by
      ext ω; simp [Finset.prod_insert hi]
    rw [hprod]; exact h𝓗.mul_mem (hX i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

/-- **Peng sublinear expectation space** `(Ω, 𝓗, Eh)` with `EReal`-valued expectation: `𝓗` is a
Peng observable space and `Eh` satisfies monotonicity, constant preservation, guarded subadditivity,
and positive homogeneity. -/
def IsPengSublinearExpectation (𝓗 : Set (Ω → ℝ)) (Eh : (Ω → ℝ) → EReal) : Prop :=
  IsPengObservableSpace 𝓗 ∧
    (∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → Eh X ≤ Eh Y) ∧
    (∀ c : ℝ, Eh (fun _ : Ω ↦ c) = (c : EReal)) ∧
    (∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 →
      ¬ (Eh X = ⊤ ∧ Eh Y = ⊥) → ¬ (Eh X = ⊥ ∧ Eh Y = ⊤) →
      Eh (X + Y) ≤ Eh X + Eh Y) ∧
    (∀ ⦃lam : ℝ⦄ ⦃X : Ω → ℝ⦄, 0 < lam → X ∈ 𝓗 →
      Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X)

/-- Definitional unfolding of `IsPengSublinearExpectation 𝓗 Eh`. -/
theorem isPengSublinearExpectation_def (𝓗 : Set (Ω → ℝ)) (Eh : (Ω → ℝ) → EReal) :
    IsPengSublinearExpectation 𝓗 Eh =
      (IsPengObservableSpace 𝓗 ∧
        (∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → Eh X ≤ Eh Y) ∧
        (∀ c : ℝ, Eh (fun _ : Ω ↦ c) = (c : EReal)) ∧
        (∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 →
          ¬ (Eh X = ⊤ ∧ Eh Y = ⊥) → ¬ (Eh X = ⊥ ∧ Eh Y = ⊤) →
          Eh (X + Y) ≤ Eh X + Eh Y) ∧
        (∀ ⦃lam : ℝ⦄ ⦃X : Ω → ℝ⦄, 0 < lam → X ∈ 𝓗 →
          Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X)) := by rfl

/-- Characterization of `IsPengSublinearExpectation 𝓗 Eh`. -/
@[simp, grind =] theorem isPengSublinearExpectation_iff {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} :
    IsPengSublinearExpectation 𝓗 Eh ↔
      IsPengObservableSpace 𝓗 ∧
        (∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → Eh X ≤ Eh Y) ∧
        (∀ c : ℝ, Eh (fun _ : Ω ↦ c) = (c : EReal)) ∧
        (∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 →
          ¬ (Eh X = ⊤ ∧ Eh Y = ⊥) → ¬ (Eh X = ⊥ ∧ Eh Y = ⊤) →
          Eh (X + Y) ≤ Eh X + Eh Y) ∧
        (∀ ⦃lam : ℝ⦄ ⦃X : Ω → ℝ⦄, 0 < lam → X ∈ 𝓗 →
          Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X) := by rfl

end PengSpaceDefs

section PengLowerExpectationDef
variable {Ω : Type*}

/-- **Conjugate Peng lower expectation** `pengLowerExpectation Eh X := -Eh (-X)`. -/
noncomputable def pengLowerExpectation (Eh : (Ω → ℝ) → EReal) (X : Ω → ℝ) : EReal := -Eh (-X)

/-- Function-level unfolding of `pengLowerExpectation Eh`. -/
theorem pengLowerExpectation_def (Eh : (Ω → ℝ) → EReal) :
    pengLowerExpectation Eh = fun X ↦ -Eh (-X) := by rfl

/-- Pointwise evaluation `pengLowerExpectation Eh X = -Eh (-X)`. -/
@[simp, grind =] theorem pengLowerExpectation_apply (Eh : (Ω → ℝ) → EReal) (X : Ω → ℝ) :
    pengLowerExpectation Eh X = -Eh (-X) := by rfl

/-- Applying `pengLowerExpectation` twice recovers `Eh`. -/
@[simp] theorem pengLowerExpectation_pengLowerExpectation (Eh : (Ω → ℝ) → EReal) :
    pengLowerExpectation (pengLowerExpectation Eh) = Eh := by
  ext X; simp [pengLowerExpectation_apply]

end PengLowerExpectationDef

section PengSublinearCalculus
variable {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal}

/-- Underlying `IsPengObservableSpace 𝓗` of a Peng sublinear expectation space. -/
theorem IsPengSublinearExpectation.isPengObservableSpace
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : IsPengObservableSpace 𝓗 := hEh.1

/-- Pointwise monotonicity of `Eh` on `𝓗`. -/
theorem IsPengSublinearExpectation.mono (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hXY : X ≤ Y) : Eh X ≤ Eh Y := hEh.2.1 hX hY hXY

/-- Constant preservation `Eh (fun _ ↦ c) = (c : EReal)`. -/
theorem IsPengSublinearExpectation.map_const (hEh : IsPengSublinearExpectation 𝓗 Eh) (c : ℝ) :
    Eh (fun _ : Ω ↦ c) = (c : EReal) := hEh.2.2.1 c

/-- Guarded subadditivity `Eh (X + Y) ≤ Eh X + Eh Y` on `𝓗`. -/
theorem IsPengSublinearExpectation.map_add_le (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗)
    (htb : ¬ (Eh X = ⊤ ∧ Eh Y = ⊥)) (hbt : ¬ (Eh X = ⊥ ∧ Eh Y = ⊤)) :
    Eh (X + Y) ≤ Eh X + Eh Y := hEh.2.2.2.1 hX hY htb hbt

/-- Strict positive homogeneity `Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X` (`0 < lam`). -/
theorem IsPengSublinearExpectation.map_smul_of_pos (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {lam : ℝ} (hlam : 0 < lam) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X := hEh.2.2.2.2 hlam hX

/-- Ground normalization `Eh 0 = 0`. -/
theorem IsPengSublinearExpectation.map_zero (hEh : IsPengSublinearExpectation 𝓗 Eh) :
    Eh 0 = 0 := by
  change Eh (fun _ : Ω ↦ (0 : ℝ)) = ((0 : ℝ) : EReal)
  exact hEh.map_const 0

/-- Unit normalization `Eh 1 = 1`. -/
theorem IsPengSublinearExpectation.map_one (hEh : IsPengSublinearExpectation 𝓗 Eh) :
    Eh 1 = 1 := by
  change Eh (fun _ : Ω ↦ (1 : ℝ)) = ((1 : ℝ) : EReal)
  exact hEh.map_const 1

/-- Nonnegative positive homogeneity `Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X` (`0 ≤ lam`). -/
theorem IsPengSublinearExpectation.map_smul_of_nonneg (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {lam : ℝ} (hlam : 0 ≤ lam) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    Eh (fun ω ↦ lam * X ω) = (lam : EReal) * Eh X := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp only [zero_mul, EReal.coe_zero, hEh.map_const 0]
  · exact hEh.map_smul_of_pos hpos hX

/-- Nonnegativity `0 ≤ Eh X` for every `X ∈ 𝓗` with `0 ≤ X`. -/
theorem IsPengSublinearExpectation.nonneg_of_nonneg (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) (hX0 : 0 ≤ X) : 0 ≤ Eh X := by
  rw [← hEh.map_zero]; exact hEh.mono hEh.1.zero_mem hX hX0

/-- Cash-additivity `Eh (fun ω ↦ X ω + c) = Eh X + (c : EReal)` for every `X ∈ 𝓗` and `c : ℝ`. -/
theorem IsPengSublinearExpectation.map_add_const (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) (c : ℝ) : Eh (fun ω ↦ X ω + c) = Eh X + (c : EReal) := by
  have hc := hEh.1.const_mem c
  have hnc := hEh.1.const_mem (-c)
  have hadd_eq : (fun ω ↦ X ω + c) = X + fun _ : Ω ↦ c := rfl
  have h1 : Eh (fun ω ↦ X ω + c) ≤ Eh X + (c : EReal) := by
    rw [hadd_eq]
    have hle := hEh.map_add_le hX hc
      (fun h ↦ EReal.coe_ne_bot c (hEh.map_const c ▸ h.2))
      (fun h ↦ EReal.coe_ne_top c (hEh.map_const c ▸ h.2))
    rwa [hEh.map_const c] at hle
  have h2 : Eh X ≤ Eh (fun ω ↦ X ω + c) - (c : EReal) := by
    have hsum : (fun ω ↦ X ω + c) + (fun _ : Ω ↦ -c) = X := by ext ω; simp
    have hX_add : (fun ω ↦ X ω + c) ∈ 𝓗 := hadd_eq ▸ hEh.1.add_mem hX hc
    have hle := hEh.map_add_le hX_add hnc
      (fun h ↦ EReal.coe_ne_bot (-c) (hEh.map_const (-c) ▸ h.2))
      (fun h ↦ EReal.coe_ne_top (-c) (hEh.map_const (-c) ▸ h.2))
    rwa [hsum, hEh.map_const (-c), EReal.coe_neg, ← sub_eq_add_neg] at hle
  exact le_antisymm h1
    ((EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mp h2)

/-- Cash-subtraction `Eh (fun ω ↦ X ω - c) = Eh X - (c : EReal)` for `X ∈ 𝓗` and `c : ℝ`. -/
theorem IsPengSublinearExpectation.map_sub_const (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) (c : ℝ) : Eh (fun ω ↦ X ω - c) = Eh X - (c : EReal) := by
  simpa only [sub_eq_add_neg, EReal.coe_neg] using hEh.map_add_const hX (-c)

/-- Constant preservation for `pengLowerExpectation`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_const
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (c : ℝ) :
    pengLowerExpectation Eh (fun _ : Ω ↦ c) = (c : EReal) := by
  rw [pengLowerExpectation_apply]; change -Eh (fun _ : Ω ↦ -c) = (c : EReal)
  rw [hEh.map_const (-c), EReal.coe_neg, neg_neg]

/-- Ground normalization `pengLowerExpectation Eh 0 = 0`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_zero
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : pengLowerExpectation Eh 0 = 0 := by
  change pengLowerExpectation Eh (fun _ : Ω ↦ (0 : ℝ)) = ((0 : ℝ) : EReal)
  exact hEh.pengLowerExpectation_const 0

/-- Unit normalization `pengLowerExpectation Eh 1 = 1`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_one
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : pengLowerExpectation Eh 1 = 1 := by
  change pengLowerExpectation Eh (fun _ : Ω ↦ (1 : ℝ)) = ((1 : ℝ) : EReal)
  exact hEh.pengLowerExpectation_const 1

/-- Monotonicity of `pengLowerExpectation Eh` on `𝓗`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_mono
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗)
    (hXY : X ≤ Y) : pengLowerExpectation Eh X ≤ pengLowerExpectation Eh Y := by
  rw [pengLowerExpectation_apply, pengLowerExpectation_apply]
  exact EReal.neg_le_neg_iff.mpr
    (hEh.mono (hEh.1.neg_mem hY) (hEh.1.neg_mem hX) fun ω ↦ neg_le_neg (hXY ω))

/-- Nonnegative positive homogeneity of `pengLowerExpectation Eh` on `𝓗`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_smul_of_nonneg
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {lam : ℝ} (hlam : 0 ≤ lam) {X : Ω → ℝ}
    (hX : X ∈ 𝓗) :
    pengLowerExpectation Eh (fun ω ↦ lam * X ω) = (lam : EReal) * pengLowerExpectation Eh X := by
  rw [pengLowerExpectation_apply, pengLowerExpectation_apply]
  have hneg : -(fun ω ↦ lam * X ω) = fun ω ↦ lam * (-X) ω := by ext ω; simp [mul_neg]
  rw [hneg, hEh.map_smul_of_nonneg hlam (hEh.1.neg_mem hX)]
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · have hpos' : (0 : EReal) < (lam : EReal) := EReal.coe_pos.mpr hpos
    induction Eh (-X) with
    | bot => simp [EReal.mul_bot_of_pos hpos', EReal.coe_mul_top_of_pos hpos]
    | top => simp [EReal.coe_mul_top_of_pos hpos, EReal.mul_bot_of_pos hpos']
    | coe s => simp [← EReal.coe_mul, ← EReal.coe_neg]

/-- Cash-additivity of `pengLowerExpectation Eh` on `𝓗`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_add_const
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) (c : ℝ) :
    pengLowerExpectation Eh (fun ω ↦ X ω + c) = pengLowerExpectation Eh X + (c : EReal) := by
  rw [pengLowerExpectation_apply, pengLowerExpectation_apply]
  have hneg : -(fun ω ↦ X ω + c) = fun ω ↦ (-X) ω + (-c) := by ext ω; simp; ring
  rw [hneg, hEh.map_add_const (hEh.1.neg_mem hX) (-c), EReal.coe_neg, ← sub_eq_add_neg,
    EReal.neg_sub_coe, sub_eq_add_neg, add_comm]

/-- Cash-subtraction of `pengLowerExpectation Eh` on `𝓗`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_sub_const
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) (c : ℝ) :
    pengLowerExpectation Eh (fun ω ↦ X ω - c) = pengLowerExpectation Eh X - (c : EReal) := by
  simpa only [sub_eq_add_neg, EReal.coe_neg] using hEh.pengLowerExpectation_add_const hX (-c)

/-- Fundamental sandwich `pengLowerExpectation Eh X ≤ Eh X` for every `X ∈ 𝓗`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    pengLowerExpectation Eh X ≤ Eh X := by
  rw [pengLowerExpectation_apply]
  by_cases htop : Eh X = ⊤
  · rw [htop]; exact le_top
  by_cases hneg_top : Eh (-X) = ⊤
  · rw [hneg_top, EReal.neg_top]; exact bot_le
  have h0 : (0 : EReal) ≤ Eh X + Eh (-X) := by
    calc (0 : EReal) = Eh (X + (-X)) := by rw [add_neg_cancel, hEh.map_zero]
      _ ≤ Eh X + Eh (-X) :=
        hEh.map_add_le hX (hEh.1.neg_mem hX) (fun h ↦ htop h.1) (fun h ↦ hneg_top h.2)
  generalize ha_eq : Eh X = a at htop h0 ⊢
  generalize hb_eq : Eh (-X) = b at hneg_top h0 ⊢
  have hbot : a ≠ ⊥ := fun h ↦ by simp [h, EReal.bot_add] at h0
  have hneg_bot : b ≠ ⊥ := fun h ↦ by simp [h, EReal.add_bot] at h0
  lift a to ℝ using ⟨htop, hbot⟩
  lift b to ℝ using ⟨hneg_top, hneg_bot⟩
  rw [← EReal.coe_add, EReal.coe_nonneg] at h0
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith

/-- If `a ≤ X ω` pointwise on `Ω` and `X ∈ 𝓗`, then `(a : EReal) ≤ Eh X` (hence `Eh X ≠ ⊥`). -/
theorem IsPengSublinearExpectation.ne_bot_of_bounded (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) {a : ℝ} (ha : ∀ ω, a ≤ X ω) :
    (a : EReal) ≤ Eh X ∧ Eh X ≠ ⊥ := by
  have hle : (a : EReal) ≤ Eh X := by
    rw [← hEh.map_const a]; exact hEh.mono (hEh.1.const_mem a) hX ha
  exact ⟨hle, ((EReal.bot_lt_coe a).trans_le hle).ne'⟩

/-- If `X ω ≤ b` pointwise on `Ω` and `X ∈ 𝓗`, then `Eh X ≤ (b : EReal)` (hence `Eh X ≠ ⊤`). -/
theorem IsPengSublinearExpectation.ne_top_of_bounded (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) {b : ℝ} (hb : ∀ ω, X ω ≤ b) :
    Eh X ≤ (b : EReal) ∧ Eh X ≠ ⊤ := by
  have hle : Eh X ≤ (b : EReal) := by
    rw [← hEh.map_const b]; exact hEh.mono hX (hEh.1.const_mem b) hb
  exact ⟨hle, (hle.trans_lt (EReal.coe_lt_top b)).ne⟩

/-- Every bounded observable `X ∈ 𝓗` has finite `Eh X = ((Eh X).toReal : EReal)`. -/
theorem IsPengSublinearExpectation.eq_coe_toReal_of_bounded
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {a b : ℝ}
    (hab : ∀ ω, a ≤ X ω ∧ X ω ≤ b) : ((Eh X).toReal : EReal) = Eh X :=
  EReal.coe_toReal (hEh.ne_top_of_bounded hX fun ω ↦ (hab ω).2).2
    (hEh.ne_bot_of_bounded hX fun ω ↦ (hab ω).1).2

/-- Every observable `X ∈ 𝓗` with `|X ω| ≤ M` has finite expectation and `|(Eh X).toReal| ≤ M`. -/
theorem IsPengSublinearExpectation.eq_coe_toReal_of_abs_le_const
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {M : ℝ}
    (hM : ∀ ω, |X ω| ≤ M) : ((Eh X).toReal : EReal) = Eh X ∧ |(Eh X).toReal| ≤ M := by
  have hcoe := hEh.eq_coe_toReal_of_bounded hX fun ω ↦ abs_le.mp (hM ω)
  have hlo : (Eh X).toReal ≥ -M := EReal.coe_le_coe_iff.mp
    (hcoe.symm ▸ (hEh.ne_bot_of_bounded hX fun ω ↦ (abs_le.mp (hM ω)).1).1)
  have hhi : (Eh X).toReal ≤ M := EReal.coe_le_coe_iff.mp
    (hcoe.symm ▸ (hEh.ne_top_of_bounded hX fun ω ↦ (abs_le.mp (hM ω)).2).1)
  exact ⟨hcoe, abs_le.mpr ⟨hlo, hhi⟩⟩

/-- If `Eh |X| ≠ ⊤`, then `Eh X` and `pengLowerExpectation Eh X` are both finite, with
`-Eh |X| ≤ Eh X ≤ Eh |X|` and `|(Eh X).toReal| ≤ (Eh |X|).toReal`. -/
theorem IsPengSublinearExpectation.finite_of_abs_expectation_ne_top
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    (hfin : Eh (fun ω ↦ |X ω|) ≠ ⊤) :
    (Eh X ≠ ⊤ ∧ Eh X ≠ ⊥) ∧
    (pengLowerExpectation Eh X ≠ ⊤ ∧ pengLowerExpectation Eh X ≠ ⊥) ∧
    (-Eh (fun ω ↦ |X ω|) ≤ Eh X ∧ Eh X ≤ Eh (fun ω ↦ |X ω|)) ∧
    |(Eh X).toReal| ≤ (Eh (fun ω ↦ |X ω|)).toReal := by
  have habs_mem := hEh.1.abs_mem hX
  have habs_bot : Eh (fun ω ↦ |X ω|) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg habs_mem fun ω ↦ abs_nonneg (X ω))).ne'
  have hneg_abs_ge : -Eh (fun ω ↦ |X ω|) ≤ Eh (-(fun ω ↦ |X ω|)) := by
    have hadd : (0 : EReal) ≤ Eh (fun ω ↦ |X ω|) + Eh (-(fun ω ↦ |X ω|)) := by
      calc (0 : EReal) = Eh ((fun ω ↦ |X ω|) + (-(fun ω ↦ |X ω|))) := by
            rw [add_neg_cancel, hEh.map_zero]
        _ ≤ Eh (fun ω ↦ |X ω|) + Eh (-(fun ω ↦ |X ω|)) :=
          hEh.map_add_le habs_mem (hEh.1.neg_mem habs_mem)
            (fun h ↦ hfin h.1) (fun h ↦ habs_bot h.1)
    have hnb : Eh (-(fun ω ↦ |X ω|)) ≠ ⊥ := fun h ↦ by simp [h, EReal.add_bot] at hadd
    have hnt : Eh (-(fun ω ↦ |X ω|)) ≠ ⊤ := ((hEh.mono (hEh.1.neg_mem habs_mem) habs_mem
      fun ω ↦ by rw [Pi.neg_apply]; exact neg_le_self (abs_nonneg (X ω))).trans_lt
      (lt_top_iff_ne_top.mpr hfin)).ne
    generalize hA : Eh (fun ω ↦ |X ω|) = A at hfin habs_bot hadd ⊢
    generalize hB : Eh (-(fun ω ↦ |X ω|)) = B at hnt hnb hadd ⊢
    lift A to ℝ using ⟨hfin, habs_bot⟩
    lift B to ℝ using ⟨hnt, hnb⟩
    rw [← EReal.coe_add, EReal.coe_nonneg] at hadd
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
  have hneg_abs_bot : -Eh (fun ω ↦ |X ω|) ≠ ⊥ := by rwa [ne_eq, EReal.neg_eq_bot_iff]
  have hle := hEh.mono hX habs_mem fun ω ↦ le_abs_self (X ω)
  have hge := hneg_abs_ge.trans (hEh.mono (hEh.1.neg_mem habs_mem) hX fun ω ↦ neg_abs_le (X ω))
  have hXt : Eh X ≠ ⊤ := (hle.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  have hXb : Eh X ≠ ⊥ := ((bot_lt_iff_ne_bot.mpr hneg_abs_bot).trans_le hge).ne'
  have hnle := hEh.mono (hEh.1.neg_mem hX) habs_mem fun ω ↦ neg_le_abs (X ω)
  have hnge := hneg_abs_ge.trans (hEh.mono (hEh.1.neg_mem habs_mem) (hEh.1.neg_mem hX)
    fun ω ↦ by rw [Pi.neg_apply, Pi.neg_apply]; exact neg_le_neg (le_abs_self (X ω)))
  have hlt : pengLowerExpectation Eh X ≠ ⊤ := by
    rw [pengLowerExpectation_apply, Ne, EReal.neg_eq_top_iff]
    exact ((bot_lt_iff_ne_bot.mpr hneg_abs_bot).trans_le hnge).ne'
  have hlb : pengLowerExpectation Eh X ≠ ⊥ := by
    rw [pengLowerExpectation_apply, Ne, EReal.neg_eq_bot_iff]
    exact (hnle.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  have habs_r : |(Eh X).toReal| ≤ (Eh (fun ω ↦ |X ω|)).toReal := by
    have cA := EReal.coe_toReal hfin habs_bot; have cX := EReal.coe_toReal hXt hXb
    exact abs_le.mpr ⟨EReal.coe_le_coe_iff.mp (by rw [EReal.coe_neg, cA, cX]; exact hge),
      EReal.coe_le_coe_iff.mp (by rw [cA, cX]; exact hle)⟩
  exact ⟨⟨hXt, hXb⟩, ⟨hlt, hlb⟩, ⟨hge, hle⟩, habs_r⟩

/-- Difference subadditivity `Eh X ≤ Eh Y + Eh (X - Y)` whenever `Eh Y` is finite. -/
theorem IsPengSublinearExpectation.le_add_map_sub (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hYtop : Eh Y ≠ ⊤) (hYbot : Eh Y ≠ ⊥) :
    Eh X ≤ Eh Y + Eh (X - Y) := by
  have hdecomp : X = Y + (X - Y) := by ext ω; simp
  calc Eh X = Eh (Y + (X - Y)) := by rw [← hdecomp]
    _ ≤ Eh Y + Eh (X - Y) :=
      hEh.map_add_le hY (hEh.1.sub_mem hX hY) (fun h ↦ hYtop h.1) (fun h ↦ hYbot h.1)

/-- Difference lower bound `Eh X - Eh Y ≤ Eh (X - Y)` whenever `Eh Y` is finite. -/
theorem IsPengSublinearExpectation.sub_le_map_sub (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hYtop : Eh Y ≠ ⊤) (hYbot : Eh Y ≠ ⊥) :
    Eh X - Eh Y ≤ Eh (X - Y) :=
  (EReal.sub_le_iff_le_add (.inl hYbot) (.inl hYtop)).mpr
    (by rw [add_comm]; exact hEh.le_add_map_sub hX hY hYtop hYbot)

/-- Absolute-difference bound `Eh X - Eh Y ≤ Eh |X - Y|` whenever `Eh Y` is finite. -/
theorem IsPengSublinearExpectation.sub_le_map_abs_sub (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hYtop : Eh Y ≠ ⊤) (hYbot : Eh Y ≠ ⊥) :
    Eh X - Eh Y ≤ Eh (fun ω ↦ |X ω - Y ω|) :=
  (hEh.sub_le_map_sub hX hY hYtop hYbot).trans
    (hEh.mono (hEh.1.sub_mem hX hY) (hEh.1.abs_mem (hEh.1.sub_mem hX hY)) fun _ ↦ le_abs_self _)

/-- Unconditional `EReal`-valued Lipschitz-type difference bound for finite expectations. -/
theorem IsPengSublinearExpectation.abs_sub_toReal_coe_le (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗)
    (hXtop : Eh X ≠ ⊤) (hXbot : Eh X ≠ ⊥) (hYtop : Eh Y ≠ ⊤) (hYbot : Eh Y ≠ ⊥) :
    ((|(Eh X).toReal - (Eh Y).toReal| : ℝ) : EReal) ≤ Eh (fun ω ↦ |X ω - Y ω|) := by
  have hXY := hEh.sub_le_map_abs_sub hX hY hYtop hYbot
  have hYX := hEh.sub_le_map_abs_sub hY hX hXtop hXbot
  have hsym : (fun ω ↦ |Y ω - X ω|) = fun ω ↦ |X ω - Y ω| := by ext ω; exact abs_sub_comm _ _
  rw [hsym] at hYX
  rw [← EReal.coe_toReal hXtop hXbot, ← EReal.coe_toReal hYtop hYbot, ← EReal.coe_sub] at hXY hYX
  rcases le_total (Eh X).toReal (Eh Y).toReal with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact hYX
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hXY

/-- Real-valued difference bound `|(Eh X).toReal - (Eh Y).toReal| ≤ (Eh |X - Y|).toReal`
when `Eh |X - Y| ≠ ⊤` and `Eh X`, `Eh Y` are finite. -/
theorem IsPengSublinearExpectation.abs_sub_toReal_le (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗)
    (hXtop : Eh X ≠ ⊤) (hXbot : Eh X ≠ ⊥) (hYtop : Eh Y ≠ ⊤) (hYbot : Eh Y ≠ ⊥)
    (hfin : Eh (fun ω ↦ |X ω - Y ω|) ≠ ⊤) :
    |(Eh X).toReal - (Eh Y).toReal| ≤ (Eh (fun ω ↦ |X ω - Y ω|)).toReal := by
  have h0 : 0 ≤ Eh (fun ω ↦ |X ω - Y ω|) :=
    hEh.nonneg_of_nonneg (hEh.1.abs_mem (hEh.1.sub_mem hX hY)) fun _ ↦ abs_nonneg _
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin ((EReal.bot_lt_coe 0).trans_le h0).ne']
  exact hEh.abs_sub_toReal_coe_le hX hY hXtop hXbot hYtop hYbot

/-- **Sublinear $C_r$ inequality**: for `1 ≤ p` and `X, Y ∈ 𝓗`,
`Eh |X + Y|^p ≤ 2^(p - 1) * (Eh |X|^p + Eh |Y|^p)`. -/
theorem IsPengSublinearExpectation.map_abs_add_rpow_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗)
    {p : ℝ} (hp : 1 ≤ p) :
    Eh (fun ω ↦ |X ω + Y ω| ^ p) ≤
      (((2 : ℝ) ^ (p - 1) : ℝ) : EReal) *
        (Eh (fun ω ↦ |X ω| ^ p) + Eh (fun ω ↦ |Y ω| ^ p)) := by
  have hXp_mem := hEh.1.abs_rpow_mem hX hp; have hYp_mem := hEh.1.abs_rpow_mem hY hp
  have hsum_mem := hEh.1.add_mem hXp_mem hYp_mem
  have hXp_bot : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hXp_mem fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  have hYp_bot : Eh (fun ω ↦ |Y ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hYp_mem fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  have hpt : (fun ω ↦ |X ω + Y ω| ^ p) ≤
      fun ω ↦ (2 : ℝ) ^ (p - 1) * ((fun ω ↦ |X ω| ^ p) + (fun ω ↦ |Y ω| ^ p)) ω := fun ω ↦ by
    refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (X ω) (Y ω))
      (zero_le_one.trans hp)).trans ?_
    set a : ℝ≥0 := ⟨|X ω|, abs_nonneg (X ω)⟩; set b : ℝ≥0 := ⟨|Y ω|, abs_nonneg (Y ω)⟩
    exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp
  calc Eh (fun ω ↦ |X ω + Y ω| ^ p)
      ≤ Eh (fun ω ↦ (2 : ℝ) ^ (p - 1) * ((fun ω ↦ |X ω| ^ p) + (fun ω ↦ |Y ω| ^ p)) ω) :=
        hEh.mono (hEh.1.abs_rpow_mem (hEh.1.add_mem hX hY) hp)
          (hEh.1.smul_mem ((2 : ℝ) ^ (p - 1)) hsum_mem) hpt
    _ = (((2 : ℝ) ^ (p - 1) : ℝ) : EReal) * Eh ((fun ω ↦ |X ω| ^ p) + (fun ω ↦ |Y ω| ^ p)) :=
        hEh.map_smul_of_nonneg (by positivity) hsum_mem
    _ ≤ (((2 : ℝ) ^ (p - 1) : ℝ) : EReal) * (Eh (fun ω ↦ |X ω| ^ p) + Eh (fun ω ↦ |Y ω| ^ p)) :=
        mul_le_mul_of_nonneg_left
          (hEh.map_add_le hXp_mem hYp_mem (fun h ↦ hYp_bot h.2) (fun h ↦ hXp_bot h.1))
          (EReal.coe_nonneg.mpr (by positivity))

/-- Signed scalar inequality `((a * (Eh X).toReal : ℝ) : EReal) ≤ Eh (fun ω ↦ a * X ω)`
whenever `Eh X` is finite. -/
theorem IsPengSublinearExpectation.mul_toReal_le_map_smul
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    (hXtop : Eh X ≠ ⊤) (hXbot : Eh X ≠ ⊥) (a : ℝ) :
    ((a * (Eh X).toReal : ℝ) : EReal) ≤ Eh (fun ω ↦ a * X ω) := by
  rcases le_or_gt 0 a with ha | ha
  · rw [hEh.map_smul_of_nonneg ha hX, EReal.coe_mul, EReal.coe_toReal hXtop hXbot]
  · have hna : 0 < -a := neg_pos.mpr ha
    have hneg : (fun ω ↦ a * X ω) = fun ω ↦ (-a) * (-X) ω := by ext ω; simp
    rw [hneg, hEh.map_smul_of_pos hna (hEh.1.neg_mem hX)]
    by_cases hnt : Eh (-X) = ⊤
    · rw [hnt, EReal.coe_mul_top_of_pos hna]; exact le_top
    · have h0 : (0 : EReal) ≤ Eh X + Eh (-X) := by
        calc (0 : EReal) = Eh (X + (-X)) := by rw [add_neg_cancel, hEh.map_zero]
          _ ≤ Eh X + Eh (-X) :=
            hEh.map_add_le hX (hEh.1.neg_mem hX) (fun h ↦ hXtop h.1) (fun h ↦ hXbot h.1)
      have hnb : Eh (-X) ≠ ⊥ := fun h ↦ by simp [h, EReal.add_bot] at h0
      rw [← EReal.coe_toReal hXtop hXbot, ← EReal.coe_toReal hnt hnb,
        ← EReal.coe_add, EReal.coe_nonneg] at h0
      rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith

/-- **Sublinear convex Jensen inequality** on a Peng sublinear expectation space. -/
theorem IsPengSublinearExpectation.jensen_comp_le (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (hΦlip : IsPengLocalLip Φ) {X : Ω → ℝ}
    (hX : X ∈ 𝓗) (hXtop : Eh X ≠ ⊤) (hXbot : Eh X ≠ ⊥) :
    (Φ ((Eh X).toReal) : EReal) ≤ Eh (fun ω ↦ Φ (X ω)) := by
  set m : ℝ := (Eh X).toReal
  obtain ⟨a, ha⟩ := exists_affine_minorant_of_convexOn hΦ m
  set b : ℝ := Φ m - a * m
  calc (Φ m : EReal) = ((a * m + b : ℝ) : EReal) := by congr 1; simp [b]
    _ = ((a * m : ℝ) : EReal) + (b : EReal) := EReal.coe_add _ _
    _ ≤ Eh (fun ω ↦ a * X ω) + (b : EReal) :=
        add_le_add (hEh.mul_toReal_le_map_smul hX hXtop hXbot a) le_rfl
    _ = Eh (fun ω ↦ a * X ω + b) := (hEh.map_add_const (hEh.1.smul_mem a hX) b).symm
    _ ≤ Eh (fun ω ↦ Φ (X ω)) := hEh.mono (hEh.1.add_mem (hEh.1.smul_mem a hX) (hEh.1.const_mem b))
        (hEh.1.comp_one hX hΦlip) fun ω ↦ by linarith [ha (X ω)]

/-- Domination `Eh |X| ≤ 1 + Eh |X|^p` for `1 ≤ p` and `X ∈ 𝓗`. -/
theorem IsPengSublinearExpectation.abs_expectation_le_one_add_abs_rpow
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {p : ℝ} (hp : 1 ≤ p) :
    Eh (fun ω ↦ |X ω|) ≤ 1 + Eh (fun ω ↦ |X ω| ^ p) := by
  have habs_mem := hEh.1.abs_mem hX; have hrpow_mem := hEh.1.abs_rpow_mem hX hp
  have hrpow_bot : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hrpow_mem fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  have hpt : (fun ω ↦ |X ω|) ≤ fun ω ↦ 1 + |X ω| ^ p := fun ω ↦ by
    rcases le_total |X ω| 1 with h | h
    · linarith [Real.rpow_nonneg (abs_nonneg (X ω)) p]
    · calc |X ω| = |X ω| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |X ω| ^ p := Real.rpow_le_rpow_of_exponent_le h hp
        _ ≤ 1 + |X ω| ^ p := by linarith
  calc Eh (fun ω ↦ |X ω|) ≤ Eh ((1 : Ω → ℝ) + fun ω ↦ |X ω| ^ p) :=
        hEh.mono habs_mem (hEh.1.add_mem hEh.1.one_mem hrpow_mem) hpt
    _ ≤ Eh 1 + Eh (fun ω ↦ |X ω| ^ p) := hEh.map_add_le hEh.1.one_mem hrpow_mem
        (fun h ↦ hrpow_bot h.2)
        (fun h ↦ EReal.coe_ne_bot 1 (EReal.coe_one.symm ▸ hEh.map_one.symm.trans h.1))
    _ = 1 + Eh (fun ω ↦ |X ω| ^ p) := by rw [hEh.map_one]

/-- Power-modulus Jensen inequality `((Eh |X|).toReal ^ p : EReal) ≤ Eh |X|^p` (`1 ≤ p`). -/
theorem IsPengSublinearExpectation.toReal_abs_rpow_le_map_abs_rpow
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {p : ℝ} (hp : 1 ≤ p)
    (habs_top : Eh (fun ω ↦ |X ω|) ≠ ⊤) :
    (((Eh (fun ω ↦ |X ω|)).toReal ^ p : ℝ) : EReal) ≤ Eh (fun ω ↦ |X ω| ^ p) := by
  have habs_mem := hEh.1.abs_mem hX
  have habs_nonneg : 0 ≤ Eh (fun ω ↦ |X ω|) :=
    hEh.nonneg_of_nonneg habs_mem fun ω ↦ abs_nonneg _
  have habs_bot : Eh (fun ω ↦ |X ω|) ≠ ⊥ :=
    ((EReal.bot_lt_coe 0).trans_le habs_nonneg).ne'
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_le_one.trans hp)
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    simpa only [smul_eq_mul] using
      htri.trans ((convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab)
  simpa only [abs_abs, abs_of_nonneg (EReal.toReal_nonneg habs_nonneg)] using
    hEh.jensen_comp_le hconv (isPengLocalLip_abs_rpow hp) habs_mem habs_top habs_bot

/-- **Sublinear $L^p$ Jensen inequality** (`1 ≤ p`): if `Eh |X|^p ≠ ⊤`, then `Eh X` and `Eh |X|`
are finite and `|(Eh X).toReal| ^ p ≤ (Eh |X|).toReal ^ p ≤ (Eh |X|^p).toReal`. -/
theorem IsPengSublinearExpectation.jensen_abs_rpow_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {p : ℝ} (hp : 1 ≤ p)
    (hp_top : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤) :
    |(Eh X).toReal| ^ p ≤ (Eh (fun ω ↦ |X ω|)).toReal ^ p ∧
      (Eh (fun ω ↦ |X ω|)).toReal ^ p ≤ (Eh (fun ω ↦ |X ω| ^ p)).toReal := by
  have habs_le := hEh.abs_expectation_le_one_add_abs_rpow hX hp
  have habs_top : Eh (fun ω ↦ |X ω|) ≠ ⊤ := fun htop ↦ by
    rw [htop] at habs_le
    have h1 : (1 : EReal) + Eh (fun ω ↦ |X ω| ^ p) = ⊤ := top_le_iff.mp habs_le
    rw [EReal.add_eq_top_iff] at h1
    exact h1.elim (fun hc ↦ EReal.coe_ne_top 1 (EReal.coe_one.symm ▸ hc.1))
      (fun hc ↦ hp_top hc.2)
  have hfin := hEh.finite_of_abs_expectation_ne_top hX habs_top
  have hp_bot : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg (hEh.1.abs_rpow_mem hX hp) fun ω ↦
      Real.rpow_nonneg (abs_nonneg _) p)).ne'
  have h2 := hEh.toReal_abs_rpow_le_map_abs_rpow hX hp habs_top
  rw [← EReal.coe_toReal hp_top hp_bot, EReal.coe_le_coe_iff] at h2
  exact ⟨Real.rpow_le_rpow (abs_nonneg _) hfin.2.2.2 (zero_le_one.trans hp), h2⟩

/-- Finite-sum subadditivity under the sharp non-`⊥` / non-`⊤` guard. -/
theorem IsPengSublinearExpectation.map_sum_le {ι : Type*}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, X i ∈ 𝓗) (hbot : ∀ i ∈ s, Eh (X i) ≠ ⊥)
    (hneg : ∀ i ∈ s, Eh (-X i) ≠ ⊤) :
    Eh (fun ω ↦ ∑ i ∈ s, X i ω) ≠ ⊥ ∧ Eh (-(fun ω ↦ ∑ i ∈ s, X i ω)) ≠ ⊤ ∧
      Eh (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, Eh (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ← Pi.zero_def, hEh.map_zero, neg_zero, ne_eq,
      EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, le_refl, and_self]
  | insert i t hi ih =>
    have hXi := hX i (Finset.mem_insert_self i t)
    have hXt : ∀ j ∈ t, X j ∈ 𝓗 := fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)
    obtain ⟨ht_bot, ht_neg_top, ht_le⟩ := ih hXt (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hneg j (Finset.mem_insert_of_mem hj))
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ t, X j ω
    have hS := hEh.1.sum_mem t hXt
    have hsum_eq : (fun ω ↦ ∑ j ∈ insert i t, X j ω) = X i + S := by
      ext ω; simp [S, Finset.sum_insert hi]
    have hneg_top : Eh (-(X i + S)) ≠ ⊤ := by
      have hneg_eq : -(X i + S) = (-X i) + (-S) := by ext ω; simp; ring
      have hle : Eh (-(X i + S)) ≤ Eh (-X i) + Eh (-S) := by
        rw [hneg_eq]; exact hEh.map_add_le (hEh.1.neg_mem hXi) (hEh.1.neg_mem hS)
          (fun h ↦ hneg i (Finset.mem_insert_self i t) h.1) (fun h ↦ ht_neg_top h.2)
      exact (hle.trans_lt (lt_top_iff_ne_top.mpr
        (EReal.add_ne_top (hneg i (Finset.mem_insert_self i t)) ht_neg_top))).ne
    have hsum_bot : Eh (X i + S) ≠ ⊥ := fun hbot_eq ↦ by
      have h0 : (0 : EReal) ≤ Eh (X i + S) + Eh (-(X i + S)) := by
        calc (0 : EReal) = Eh ((X i + S) + -(X i + S)) := by rw [add_neg_cancel, hEh.map_zero]
          _ ≤ Eh (X i + S) + Eh (-(X i + S)) :=
            hEh.map_add_le (hEh.1.add_mem hXi hS) (hEh.1.neg_mem (hEh.1.add_mem hXi hS))
              (fun h ↦ absurd (hbot_eq.symm.trans h.1) bot_ne_top) (fun h ↦ hneg_top h.2)
      rw [hbot_eq, EReal.bot_add] at h0; exact (EReal.bot_lt_coe 0).not_ge h0
    rw [hsum_eq]; refine ⟨hsum_bot, hneg_top, ?_⟩; rw [Finset.sum_insert hi]
    exact (hEh.map_add_le hXi hS (fun h ↦ ht_bot h.2)
      (fun h ↦ hbot i (Finset.mem_insert_self i t) h.1)).trans (add_le_add le_rfl ht_le)

/-- Finite-sum subadditivity for nonnegative observables `X i ≥ 0` in `𝓗`. -/
theorem IsPengSublinearExpectation.map_sum_le_of_nonneg {ι : Type*}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, X i ∈ 𝓗) (hnn : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) :
    Eh (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, Eh (X i) :=
  (hEh.map_sum_le s hX
    (fun i hi ↦ ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg (hX i hi) (hnn i hi))).ne')
    (fun i hi ↦ ((show Eh (-X i) ≤ 0 from by
      rw [← hEh.map_zero]
      exact hEh.mono (hEh.1.neg_mem (hX i hi)) hEh.1.zero_mem
        fun ω ↦ neg_nonpos.mpr (hnn i hi ω)).trans_lt (EReal.coe_lt_top 0)).ne)).2.2

/-- Finite-sum subadditivity when `Eh |X i| ≠ ⊤` for every `i ∈ s`. -/
theorem IsPengSublinearExpectation.map_sum_le_of_abs_ne_top {ι : Type*}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, X i ∈ 𝓗) (hfin : ∀ i ∈ s, Eh (fun ω ↦ |X i ω|) ≠ ⊤) :
    Eh (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, Eh (X i) :=
  (hEh.map_sum_le s hX
    (fun i hi ↦ (hEh.finite_of_abs_expectation_ne_top (hX i hi) (hfin i hi)).1.2)
    fun i hi ↦ ((hEh.mono (hEh.1.neg_mem (hX i hi)) (hEh.1.abs_mem (hX i hi))
      fun ω ↦ neg_le_abs (X i ω)).trans_lt (lt_top_iff_ne_top.mpr (hfin i hi))).ne).2.2

end PengSublinearCalculus

/-! ### 2. Induced Peng capacities `(V, v)` and Markov inequalities -/

section InducedPengCapacity

/-- **Induced upper Peng capacity** `V(A) := inf {Eh ξ : ξ ∈ 𝓗, 1_A ≤ ξ}`. -/
noncomputable def pengUpperCapacity {Ω : Type*} (𝓗 : Set (Ω → ℝ)) (Eh : (Ω → ℝ) → EReal)
    (A : Set Ω) : ℝ :=
  (sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω})).toReal

/-- Function-level unfolding of `pengUpperCapacity 𝓗 Eh`. -/
theorem pengUpperCapacity_def {Ω : Type*} (𝓗 : Set (Ω → ℝ)) (Eh : (Ω → ℝ) → EReal) :
    pengUpperCapacity 𝓗 Eh =
      fun A ↦ (sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω})).toReal := by rfl

/-- Pointwise evaluation of `pengUpperCapacity 𝓗 Eh A`. -/
@[simp, grind =] theorem pengUpperCapacity_apply {Ω : Type*} (𝓗 : Set (Ω → ℝ))
    (Eh : (Ω → ℝ) → EReal) (A : Set Ω) :
    pengUpperCapacity 𝓗 Eh A =
      (sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω})).toReal := by rfl

/-- **Induced lower Peng capacity** `v(A) := 1 - V(Aᶜ)`. -/
noncomputable def pengLowerCapacity {Ω : Type*} (𝓗 : Set (Ω → ℝ)) (Eh : (Ω → ℝ) → EReal)
    (A : Set Ω) : ℝ := 1 - pengUpperCapacity 𝓗 Eh Aᶜ

/-- Function-level unfolding of `pengLowerCapacity 𝓗 Eh`. -/
theorem pengLowerCapacity_def {Ω : Type*} (𝓗 : Set (Ω → ℝ)) (Eh : (Ω → ℝ) → EReal) :
    pengLowerCapacity 𝓗 Eh = fun A ↦ 1 - pengUpperCapacity 𝓗 Eh Aᶜ := by rfl

/-- Pointwise evaluation `pengLowerCapacity 𝓗 Eh A = 1 - pengUpperCapacity 𝓗 Eh Aᶜ`. -/
@[simp, grind =] theorem pengLowerCapacity_apply {Ω : Type*} (𝓗 : Set (Ω → ℝ))
    (Eh : (Ω → ℝ) → EReal) (A : Set Ω) :
    pengLowerCapacity 𝓗 Eh A = 1 - pengUpperCapacity 𝓗 Eh Aᶜ := by rfl

/-- `pengLowerCapacity 𝓗 Eh` equals `conjLowerCapacity (pengUpperCapacity 𝓗 Eh)`. -/
theorem pengLowerCapacity_eq_conjLowerCapacity {Ω : Type*} (𝓗 : Set (Ω → ℝ))
    (Eh : (Ω → ℝ) → EReal) :
    pengLowerCapacity 𝓗 Eh = conjLowerCapacity (pengUpperCapacity 𝓗 Eh) := by
  ext A; rw [pengLowerCapacity_apply, conjLowerCapacity_apply]

/-- Complement duality `pengUpperCapacity 𝓗 Eh A = 1 - pengLowerCapacity 𝓗 Eh Aᶜ`. -/
theorem pengUpperCapacity_eq_one_sub_pengLowerCapacity_compl {Ω : Type*} (𝓗 : Set (Ω → ℝ))
    (Eh : (Ω → ℝ) → EReal) (A : Set Ω) :
    pengUpperCapacity 𝓗 Eh A = 1 - pengLowerCapacity 𝓗 Eh Aᶜ := by
  rw [pengLowerCapacity_apply, compl_compl]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal}

/-- In `EReal`, `(pengUpperCapacity 𝓗 Eh A : EReal)` equals the defining `sInf`. -/
theorem IsPengSublinearExpectation.coe_pengUpperCapacity
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) :
    (pengUpperCapacity 𝓗 Eh A : EReal) =
      sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω}) := by
  have h0 : 0 ≤ sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω}) := by
    refine le_sInf ?_; rintro _ ⟨ξ, ⟨hξ, hdom⟩, rfl⟩
    exact hEh.nonneg_of_nonneg hξ fun ω ↦
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω).trans (hdom ω)
  have h1 : sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω}) ≤ 1 :=
    sInf_le ⟨1, ⟨hEh.1.one_mem, fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩,
      hEh.map_one⟩
  exact EReal.coe_toReal (h1.trans_lt (EReal.coe_lt_top 1)).ne
    ((EReal.bot_lt_coe 0).trans_le h0).ne'

private lemma IsPengSublinearExpectation.exists_dom_lt_pengUpperCapacity_add
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ ∈ 𝓗, (∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω) ∧
      Eh ξ ≠ ⊥ ∧ Eh ξ < ((pengUpperCapacity 𝓗 Eh A + δ : ℝ) : EReal) := by
  have hlt : sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ ξ ω}) <
      ((pengUpperCapacity 𝓗 Eh A + δ : ℝ) : EReal) := by
    rw [← hEh.coe_pengUpperCapacity A, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨v, ⟨ξ, ⟨hξ, hd⟩, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt
  have hbot : Eh ξ ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg hξ fun ω ↦
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω).trans (hd ω))).ne'
  exact ⟨ξ, hξ, hd, hbot, hv⟩

/-- Nonnegativity `0 ≤ pengUpperCapacity 𝓗 Eh A`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_nonneg
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) : 0 ≤ pengUpperCapacity 𝓗 Eh A := by
  rw [← EReal.coe_nonneg, hEh.coe_pengUpperCapacity A]
  refine le_sInf ?_; rintro _ ⟨ξ, ⟨hξ, hdom⟩, rfl⟩
  exact hEh.nonneg_of_nonneg hξ fun ω ↦
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω).trans (hdom ω)

/-- Upper bound `pengUpperCapacity 𝓗 Eh A ≤ 1`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_le_one
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) : pengUpperCapacity 𝓗 Eh A ≤ 1 := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_one, hEh.coe_pengUpperCapacity A]
  exact sInf_le ⟨1, ⟨hEh.1.one_mem, fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩,
    hEh.map_one⟩

/-- Normalization `pengUpperCapacity 𝓗 Eh ∅ = 0`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_empty
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : pengUpperCapacity 𝓗 Eh ∅ = 0 := by
  apply le_antisymm _ (hEh.pengUpperCapacity_nonneg ∅)
  rw [← EReal.coe_le_coe_iff, EReal.coe_zero, hEh.coe_pengUpperCapacity ∅]
  exact sInf_le ⟨0, ⟨hEh.1.zero_mem, fun ω ↦ by simp⟩, hEh.map_zero⟩

/-- Normalization `pengUpperCapacity 𝓗 Eh Set.univ = 1`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_univ
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : pengUpperCapacity 𝓗 Eh Set.univ = 1 := by
  apply le_antisymm (hEh.pengUpperCapacity_le_one Set.univ)
  rw [← EReal.coe_le_coe_iff, EReal.coe_one, hEh.coe_pengUpperCapacity Set.univ]
  refine le_sInf ?_; rintro _ ⟨ξ, ⟨hξ, hdom⟩, rfl⟩
  rw [← hEh.map_one]; exact hEh.mono hEh.1.one_mem hξ fun ω ↦ by simpa using hdom ω

/-- Monotonicity `A ⊆ B → pengUpperCapacity 𝓗 Eh A ≤ pengUpperCapacity 𝓗 Eh B`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_mono
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A B : Set Ω} (hAB : A ⊆ B) :
    pengUpperCapacity 𝓗 Eh A ≤ pengUpperCapacity 𝓗 Eh B := by
  rw [← EReal.coe_le_coe_iff, hEh.coe_pengUpperCapacity A, hEh.coe_pengUpperCapacity B]
  refine sInf_le_sInf ?_; rintro _ ⟨ξ, ⟨hξ, hdom⟩, rfl⟩
  exact ⟨ξ, ⟨hξ, fun ω ↦ (Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) ω).trans
    (hdom ω)⟩, rfl⟩

/-- Binary subadditivity `pengUpperCapacity 𝓗 Eh (A ∪ B) ≤ pengUpperCapacity 𝓗 Eh A +
pengUpperCapacity 𝓗 Eh B`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_union_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A B : Set Ω) :
    pengUpperCapacity 𝓗 Eh (A ∪ B) ≤ pengUpperCapacity 𝓗 Eh A + pengUpperCapacity 𝓗 Eh B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ξ₁, hξ₁, hd₁, h1_bot, hv₁⟩ := hEh.exists_dom_lt_pengUpperCapacity_add A (half_pos hε)
  obtain ⟨ξ₂, hξ₂, hd₂, h2_bot, hv₂⟩ := hEh.exists_dom_lt_pengUpperCapacity_add B (half_pos hε)
  have hdom : ∀ ω, (A ∪ B).indicator (1 : Ω → ℝ) ω ≤ (ξ₁ + ξ₂) ω := fun ω ↦ by
    have h1 := hd₁ ω; have h2 := hd₂ ω
    by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB] at h1 h2 ⊢ <;> linarith
  have hle : (pengUpperCapacity 𝓗 Eh (A ∪ B) : EReal) ≤
      ((pengUpperCapacity 𝓗 Eh A + pengUpperCapacity 𝓗 Eh B + ε : ℝ) : EReal) := by
    calc (pengUpperCapacity 𝓗 Eh (A ∪ B) : EReal)
        = sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, (A ∪ B).indicator (1 : Ω → ℝ) ω ≤ ξ ω}) :=
          hEh.coe_pengUpperCapacity (A ∪ B)
      _ ≤ Eh (ξ₁ + ξ₂) := sInf_le ⟨ξ₁ + ξ₂, ⟨hEh.1.add_mem hξ₁ hξ₂, hdom⟩, rfl⟩
      _ ≤ Eh ξ₁ + Eh ξ₂ := hEh.map_add_le hξ₁ hξ₂ (fun h ↦ h2_bot h.2) (fun h ↦ h1_bot h.1)
      _ ≤ ((pengUpperCapacity 𝓗 Eh A + ε / 2 : ℝ) : EReal) +
            ((pengUpperCapacity 𝓗 Eh B + ε / 2 : ℝ) : EReal) := add_le_add hv₁.le hv₂.le
      _ = ((pengUpperCapacity 𝓗 Eh A + pengUpperCapacity 𝓗 Eh B + ε : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
  exact EReal.coe_le_coe_iff.mp hle

/-- Finite subadditivity of `pengUpperCapacity` across any `Finset`-indexed union. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_biUnion_finset_le {ι : Type*}
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (s : Finset ι) (A : ι → Set Ω) :
    pengUpperCapacity 𝓗 Eh (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, pengUpperCapacity 𝓗 Eh (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, Finset.sum_empty]
    exact hEh.pengUpperCapacity_empty.le
  | insert i t hi ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert hi]
    exact (hEh.pengUpperCapacity_union_le (A i) (⋃ j ∈ t, A j)).trans (add_le_add le_rfl ih)

/-- Normalization `pengLowerCapacity 𝓗 Eh ∅ = 0`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_empty
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : pengLowerCapacity 𝓗 Eh ∅ = 0 := by
  rw [pengLowerCapacity_apply, compl_empty, hEh.pengUpperCapacity_univ, sub_self]

/-- Normalization `pengLowerCapacity 𝓗 Eh Set.univ = 1`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_univ
    (hEh : IsPengSublinearExpectation 𝓗 Eh) : pengLowerCapacity 𝓗 Eh Set.univ = 1 := by
  rw [pengLowerCapacity_apply, compl_univ, hEh.pengUpperCapacity_empty, sub_zero]

/-- Nonnegativity `0 ≤ pengLowerCapacity 𝓗 Eh A`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_nonneg
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) : 0 ≤ pengLowerCapacity 𝓗 Eh A := by
  rw [pengLowerCapacity_apply, sub_nonneg]; exact hEh.pengUpperCapacity_le_one Aᶜ

/-- Upper bound `pengLowerCapacity 𝓗 Eh A ≤ 1`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_le_one
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) : pengLowerCapacity 𝓗 Eh A ≤ 1 := by
  rw [pengLowerCapacity_apply, sub_le_self_iff]; exact hEh.pengUpperCapacity_nonneg Aᶜ

/-- Monotonicity `A ⊆ B → pengLowerCapacity 𝓗 Eh A ≤ pengLowerCapacity 𝓗 Eh B`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_mono
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A B : Set Ω} (hAB : A ⊆ B) :
    pengLowerCapacity 𝓗 Eh A ≤ pengLowerCapacity 𝓗 Eh B := by
  rw [pengLowerCapacity_apply, pengLowerCapacity_apply]
  linarith [hEh.pengUpperCapacity_mono (compl_subset_compl.mpr hAB)]

/-- Sandwich `pengLowerCapacity 𝓗 Eh A ≤ pengUpperCapacity 𝓗 Eh A`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_le_pengUpperCapacity
    (hEh : IsPengSublinearExpectation 𝓗 Eh) (A : Set Ω) :
    pengLowerCapacity 𝓗 Eh A ≤ pengUpperCapacity 𝓗 Eh A := by
  have h := hEh.pengUpperCapacity_union_le A Aᶜ
  rw [Set.union_compl_self, hEh.pengUpperCapacity_univ] at h
  rw [pengLowerCapacity_apply]; linarith

/-- Disjoint superadditivity `pengLowerCapacity 𝓗 Eh A + pengLowerCapacity 𝓗 Eh B ≤
pengLowerCapacity 𝓗 Eh (A ∪ B)` for disjoint sets `A, B`. -/
theorem IsPengSublinearExpectation.add_pengLowerCapacity_le_pengLowerCapacity_union
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A B : Set Ω} (hAB : Disjoint A B) :
    pengLowerCapacity 𝓗 Eh A + pengLowerCapacity 𝓗 Eh B ≤ pengLowerCapacity 𝓗 Eh (A ∪ B) := by
  have hV : 1 + pengUpperCapacity 𝓗 Eh (A ∪ B)ᶜ ≤
      pengUpperCapacity 𝓗 Eh Aᶜ + pengUpperCapacity 𝓗 Eh Bᶜ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨ξ₁, hξ₁, hd₁, h1_bot, hv₁⟩ := hEh.exists_dom_lt_pengUpperCapacity_add Aᶜ (half_pos hε)
    obtain ⟨ξ₂, hξ₂, hd₂, h2_bot, hv₂⟩ := hEh.exists_dom_lt_pengUpperCapacity_add Bᶜ (half_pos hε)
    have hdom : ∀ ω, (A ∪ B)ᶜ.indicator (1 : Ω → ℝ) ω ≤ (fun ω ↦ ξ₁ ω + ξ₂ ω - 1) ω := fun ω ↦ by
      have h1 := hd₁ ω; have h2 := hd₂ ω
      by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B
      · exact False.elim (hAB.le_bot ⟨hωA, hωB⟩)
      all_goals (simp [hωA, hωB] at h1 h2 ⊢; linarith)
    have hinf : sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, (A ∪ B)ᶜ.indicator (1 : Ω → ℝ) ω ≤ ξ ω}) ≤
        Eh (fun ω ↦ (ξ₁ + ξ₂) ω - 1) :=
      sInf_le ⟨_, ⟨hEh.1.sub_mem (hEh.1.add_mem hξ₁ hξ₂) hEh.1.one_mem, hdom⟩, rfl⟩
    have hle : (pengUpperCapacity 𝓗 Eh (A ∪ B)ᶜ : EReal) + (1 : EReal) ≤
        ((pengUpperCapacity 𝓗 Eh Aᶜ + pengUpperCapacity 𝓗 Eh Bᶜ + ε : ℝ) : EReal) := by
      calc (pengUpperCapacity 𝓗 Eh (A ∪ B)ᶜ : EReal) + (1 : EReal)
          = sInf (Eh '' {ξ ∈ 𝓗 | ∀ ω, (A ∪ B)ᶜ.indicator (1 : Ω → ℝ) ω ≤ ξ ω}) + (1 : EReal) := by
            rw [hEh.coe_pengUpperCapacity (A ∪ B)ᶜ]
        _ ≤ Eh (fun ω ↦ (ξ₁ + ξ₂) ω - 1) + (1 : EReal) := add_le_add hinf le_rfl
        _ = (Eh (ξ₁ + ξ₂) - (1 : EReal)) + (1 : EReal) := by
            congr 1; exact hEh.map_sub_const (hEh.1.add_mem hξ₁ hξ₂) 1
        _ = Eh (ξ₁ + ξ₂) := EReal.sub_add_cancel
        _ ≤ Eh ξ₁ + Eh ξ₂ := hEh.map_add_le hξ₁ hξ₂ (fun h ↦ h2_bot h.2) (fun h ↦ h1_bot h.1)
        _ ≤ ((pengUpperCapacity 𝓗 Eh Aᶜ + ε / 2 : ℝ) : EReal) +
              ((pengUpperCapacity 𝓗 Eh Bᶜ + ε / 2 : ℝ) : EReal) := add_le_add hv₁.le hv₂.le
        _ = ((pengUpperCapacity 𝓗 Eh Aᶜ + pengUpperCapacity 𝓗 Eh Bᶜ + ε : ℝ) : EReal) := by
            rw [← EReal.coe_add]; congr 1; ring
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith
  rw [pengLowerCapacity_apply, pengLowerCapacity_apply, pengLowerCapacity_apply]; linarith

/-- **Sandwich lower bound**: if `f ∈ 𝓗` and `∀ ω, f ω ≤ A.indicator 1 ω`, then
`Eh f ≤ (pengUpperCapacity 𝓗 Eh A : EReal)`. -/
theorem IsPengSublinearExpectation.le_pengUpperCapacity_of_le_indicator
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} {f : Ω → ℝ} (hf : f ∈ 𝓗)
    (hle : ∀ ω, f ω ≤ A.indicator (1 : Ω → ℝ) ω) : Eh f ≤ (pengUpperCapacity 𝓗 Eh A : EReal) := by
  rw [hEh.coe_pengUpperCapacity A]
  refine le_sInf ?_; rintro _ ⟨ξ, ⟨hξ, hdom⟩, rfl⟩
  exact hEh.mono hf hξ fun ω ↦ (hle ω).trans (hdom ω)

/-- **Sandwich upper bound**: if `g ∈ 𝓗` and `∀ ω, A.indicator 1 ω ≤ g ω`, then
`(pengUpperCapacity 𝓗 Eh A : EReal) ≤ Eh g`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_le_of_indicator_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} {g : Ω → ℝ} (hg : g ∈ 𝓗)
    (hle : ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ g ω) : (pengUpperCapacity 𝓗 Eh A : EReal) ≤ Eh g := by
  rw [hEh.coe_pengUpperCapacity A]; exact sInf_le ⟨g, ⟨hg, hle⟩, rfl⟩

/-- When `A.indicator 1 ∈ 𝓗`, `(pengUpperCapacity 𝓗 Eh A : EReal) = Eh (A.indicator 1)`. -/
theorem IsPengSublinearExpectation.coe_pengUpperCapacity_eq_of_indicator_mem
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} (hA : A.indicator (1 : Ω → ℝ) ∈ 𝓗) :
    (pengUpperCapacity 𝓗 Eh A : EReal) = Eh (A.indicator (1 : Ω → ℝ)) :=
  le_antisymm (hEh.pengUpperCapacity_le_of_indicator_le hA fun _ ↦ le_rfl)
    (hEh.le_pengUpperCapacity_of_le_indicator hA fun _ ↦ le_rfl)

/-- Real-valued sandwich upper bound: if `g ∈ 𝓗`, `∀ ω, A.indicator 1 ω ≤ g ω`, and `Eh g ≠ ⊤`,
then `pengUpperCapacity 𝓗 Eh A ≤ (Eh g).toReal`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_le_toReal_of_indicator_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} {g : Ω → ℝ} (hg : g ∈ 𝓗)
    (hle : ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ g ω) (hg_top : Eh g ≠ ⊤) :
    pengUpperCapacity 𝓗 Eh A ≤ (Eh g).toReal := by
  have hg_bot : Eh g ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg hg fun ω ↦
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω).trans (hle ω))).ne'
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hg_top hg_bot]
  exact hEh.pengUpperCapacity_le_of_indicator_le hg hle

/-- Real-valued sandwich lower bound: if `f ∈ 𝓗`, `∀ ω, f ω ≤ A.indicator 1 ω`, and `Eh f ≠ ⊥`,
then `(Eh f).toReal ≤ pengUpperCapacity 𝓗 Eh A`. -/
theorem IsPengSublinearExpectation.toReal_le_pengUpperCapacity_of_le_indicator
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} {f : Ω → ℝ} (hf : f ∈ 𝓗)
    (hle : ∀ ω, f ω ≤ A.indicator (1 : Ω → ℝ) ω) (hf_bot : Eh f ≠ ⊥) :
    (Eh f).toReal ≤ pengUpperCapacity 𝓗 Eh A := by
  have hle_cap := hEh.le_pengUpperCapacity_of_le_indicator hf hle
  have hf_top : Eh f ≠ ⊤ := (hle_cap.trans_lt (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hf_top hf_bot]
  exact hle_cap

/-- Lower-capacity sandwich bound: if `f ∈ 𝓗` and `∀ ω, f ω ≤ A.indicator 1 ω`, then
`pengLowerExpectation Eh f ≤ (pengLowerCapacity 𝓗 Eh A : EReal)`. -/
theorem IsPengSublinearExpectation.pengLowerExpectation_le_pengLowerCapacity_of_le_indicator
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} {f : Ω → ℝ} (hf : f ∈ 𝓗)
    (hle : ∀ ω, f ω ≤ A.indicator (1 : Ω → ℝ) ω) :
    pengLowerExpectation Eh f ≤ (pengLowerCapacity 𝓗 Eh A : EReal) := by
  have hdom : ∀ ω, Aᶜ.indicator (1 : Ω → ℝ) ω ≤ (fun ω ↦ (-f) ω + 1) ω := fun ω ↦ by
    have hfω := hle ω; by_cases hω : ω ∈ A <;> simp [hω] at hfω ⊢ <;> linarith
  have hcap := hEh.pengUpperCapacity_le_of_indicator_le
    (hEh.1.add_mem (hEh.1.neg_mem hf) hEh.1.one_mem) hdom
  change (pengUpperCapacity 𝓗 Eh Aᶜ : EReal) ≤ Eh (fun ω ↦ (-f) ω + 1) at hcap
  rw [hEh.map_add_const (hEh.1.neg_mem hf) 1] at hcap
  have hneg := EReal.neg_le_neg_iff.mpr
    ((EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot 1)) (.inl (EReal.coe_ne_top 1))).mpr hcap)
  rw [EReal.neg_sub_coe, ← EReal.coe_sub] at hneg
  simpa only [pengLowerExpectation_apply, pengLowerCapacity_apply] using hneg

/-- Lower-capacity sandwich bound: if `g ∈ 𝓗` and `∀ ω, A.indicator 1 ω ≤ g ω`, then
`(pengLowerCapacity 𝓗 Eh A : EReal) ≤ pengLowerExpectation Eh g`. -/
theorem IsPengSublinearExpectation.pengLowerCapacity_le_pengLowerExpectation_of_indicator_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} {g : Ω → ℝ} (hg : g ∈ 𝓗)
    (hle : ∀ ω, A.indicator (1 : Ω → ℝ) ω ≤ g ω) :
    (pengLowerCapacity 𝓗 Eh A : EReal) ≤ pengLowerExpectation Eh g := by
  have hdom : ∀ ω, (fun ω ↦ (-g) ω + 1) ω ≤ Aᶜ.indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    have hgω := hle ω; by_cases hω : ω ∈ A <;> simp [hω] at hgω ⊢ <;> linarith
  have hcap := hEh.le_pengUpperCapacity_of_le_indicator
    (hEh.1.add_mem (hEh.1.neg_mem hg) hEh.1.one_mem) hdom
  change Eh (fun ω ↦ (-g) ω + 1) ≤ (pengUpperCapacity 𝓗 Eh Aᶜ : EReal) at hcap
  rw [hEh.map_add_const (hEh.1.neg_mem hg) 1] at hcap
  have hneg := EReal.neg_le_neg_iff.mpr
    ((EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot 1)) (.inl (EReal.coe_ne_top 1))).mpr hcap)
  rw [EReal.neg_sub_coe, ← EReal.coe_sub] at hneg
  simpa only [pengLowerExpectation_apply, pengLowerCapacity_apply] using hneg

/-- When `A.indicator 1 ∈ 𝓗`, `(pengLowerCapacity 𝓗 Eh A : EReal) =
pengLowerExpectation Eh (A.indicator 1)`. -/
theorem IsPengSublinearExpectation.coe_pengLowerCapacity_eq_of_indicator_mem
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {A : Set Ω} (hA : A.indicator (1 : Ω → ℝ) ∈ 𝓗) :
    (pengLowerCapacity 𝓗 Eh A : EReal) = pengLowerExpectation Eh (A.indicator (1 : Ω → ℝ)) :=
  le_antisymm (hEh.pengLowerCapacity_le_pengLowerExpectation_of_indicator_le hA fun _ ↦ le_rfl)
    (hEh.pengLowerExpectation_le_pengLowerCapacity_of_le_indicator hA fun _ ↦ le_rfl)

/-- **Multiplicative Peng Markov inequality (`≥` form)** in `EReal` for `Y ≥ 0` in `𝓗`. -/
theorem IsPengSublinearExpectation.mul_pengUpperCapacity_ge_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {Y : Ω → ℝ} (hY : Y ∈ 𝓗) (hY0 : ∀ ω, 0 ≤ Y ω)
    {t : ℝ} (ht : 0 < t) :
    (t : EReal) * (pengUpperCapacity 𝓗 Eh {ω | t ≤ Y ω} : EReal) ≤ Eh Y := by
  have hdom : ∀ ω, ({ω | t ≤ Y ω} : Set Ω).indicator (1 : Ω → ℝ) ω ≤ t⁻¹ * Y ω := fun ω ↦ by
    by_cases hω : ω ∈ ({ω | t ≤ Y ω} : Set Ω)
    · simp only [Set.indicator_of_mem hω, Pi.one_apply]
      have hω' : t ≤ Y ω := hω
      exact (le_inv_mul_iff₀ ht).mpr (by simpa [mul_one] using hω')
    · simp only [Set.indicator_of_notMem hω]; exact mul_nonneg (inv_nonneg.mpr ht.le) (hY0 ω)
  have hcap := hEh.pengUpperCapacity_le_of_indicator_le (hEh.1.smul_mem t⁻¹ hY) hdom
  rw [hEh.map_smul_of_nonneg (inv_nonneg.mpr ht.le) hY] at hcap
  calc (t : EReal) * (pengUpperCapacity 𝓗 Eh {ω | t ≤ Y ω} : EReal)
      ≤ (t : EReal) * (((t⁻¹ : ℝ) : EReal) * Eh Y) :=
        mul_le_mul_of_nonneg_left hcap (EReal.coe_nonneg.mpr ht.le)
    _ = ((t * t⁻¹ : ℝ) : EReal) * Eh Y := by rw [← mul_assoc, ← EReal.coe_mul]
    _ = Eh Y := by rw [mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul]

/-- **Multiplicative Peng Markov inequality (`>` form)** in `EReal` for `Y ≥ 0` in `𝓗`. -/
theorem IsPengSublinearExpectation.mul_pengUpperCapacity_gt_le
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {Y : Ω → ℝ} (hY : Y ∈ 𝓗) (hY0 : ∀ ω, 0 ≤ Y ω)
    {t : ℝ} (ht : 0 < t) :
    (t : EReal) * (pengUpperCapacity 𝓗 Eh {ω | t < Y ω} : EReal) ≤ Eh Y :=
  (mul_le_mul_of_nonneg_left
    (EReal.coe_le_coe_iff.mpr
      (hEh.pengUpperCapacity_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)))
    (EReal.coe_nonneg.mpr ht.le)).trans (hEh.mul_pengUpperCapacity_ge_le hY hY0 ht)

/-- **Peng Markov inequality (`≥` form)** in `ℝ` under upper bound `Eh Y ≤ (B : EReal)`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_markov_ge
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {Y : Ω → ℝ} (hY : Y ∈ 𝓗) (hY0 : ∀ ω, 0 ≤ Y ω)
    {t B : ℝ} (ht : 0 < t) (hB : Eh Y ≤ (B : EReal)) :
    pengUpperCapacity 𝓗 Eh {ω | t ≤ Y ω} ≤ B / t := by
  have h := (hEh.mul_pengUpperCapacity_ge_le hY hY0 ht).trans hB
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h; exact (le_div_iff₀' ht).mpr h

/-- **Peng Markov inequality (`>` form)** in `ℝ` under upper bound `Eh Y ≤ (B : EReal)`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_markov_gt
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {Y : Ω → ℝ} (hY : Y ∈ 𝓗) (hY0 : ∀ ω, 0 ≤ Y ω)
    {t B : ℝ} (ht : 0 < t) (hB : Eh Y ≤ (B : EReal)) :
    pengUpperCapacity 𝓗 Eh {ω | t < Y ω} ≤ B / t :=
  (hEh.pengUpperCapacity_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
    (hEh.pengUpperCapacity_markov_ge hY hY0 ht hB)

/-- **Peng Markov inequality (`≥` form)** for `|X| ^ p` (`1 ≤ p`, `0 < t`) in `ℝ`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_abs_rpow_markov_ge
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {p t : ℝ} (hp : 1 ≤ p)
    (ht : 0 < t) (hfin : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤) :
    pengUpperCapacity 𝓗 Eh {ω | t ≤ |X ω|} ≤ (Eh (fun ω ↦ |X ω| ^ p)).toReal / t ^ p := by
  have hrpow := hEh.1.abs_rpow_mem hX hp
  have hbot : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hrpow fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ^ p ≤ |X ω| ^ p} := fun _ hω ↦
    Real.rpow_le_rpow ht.le hω (zero_le_one.trans hp)
  exact (hEh.pengUpperCapacity_mono hsub).trans
    (hEh.pengUpperCapacity_markov_ge hrpow (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_pos_of_pos ht p) (EReal.coe_toReal hfin hbot).ge)

/-- **Peng Markov inequality (`>` form)** for `|X| ^ p` (`1 ≤ p`, `0 < t`) in `ℝ`. -/
theorem IsPengSublinearExpectation.pengUpperCapacity_abs_rpow_markov_gt
    (hEh : IsPengSublinearExpectation 𝓗 Eh) {X : Ω → ℝ} (hX : X ∈ 𝓗) {p t : ℝ} (hp : 1 ≤ p)
    (ht : 0 < t) (hfin : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤) :
    pengUpperCapacity 𝓗 Eh {ω | t < |X ω|} ≤ (Eh (fun ω ↦ |X ω| ^ p)).toReal / t ^ p :=
  (hEh.pengUpperCapacity_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
    (hEh.pengUpperCapacity_abs_rpow_markov_ge hX hp ht hfin)

end InducedPengCapacity

end ProbabilityTheory
