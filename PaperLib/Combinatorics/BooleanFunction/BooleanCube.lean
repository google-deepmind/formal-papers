module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Boolean Cube Vectors, Uniform Measures, and Linear Forms Modulo $p$

This module develops the foundational finite-probability, subset-density, and linear-form
metric infrastructure on the Boolean hypercube $\{0, 1\}^\iota$ modulo $p$:

1. **Boolean-to-`ZMod` embeddings (`BooleanCube.boolToZMod`, `BooleanCube.cubeVec`)**: embeds
   `Bool` and `ι → Bool` into `ZMod p` and `ι → ZMod p` (`false ↦ 0`, `true ↦ 1`), with full
   injectivity, update, and single-coordinate decomposition APIs.
2. **Hypercube probability and subset measures**:
   - `BooleanCube.cubeProb`: normalized counting probability `#(univ.filter E) / 2 ^ |ι|`,
   - `BooleanCube.uniformCubePMF`, `BooleanCube.uniformCubeMeasure`: the uniform `PMF` and
     probability measure on `ι → Bool` via `PMF.uniformFintype (ι → Bool)`, bridged to `cubeProb`,
   - `BooleanCube.subsetDensity`, `BooleanCube.subsetUniformPMF`,
     `BooleanCube.subsetUniformMeasure`: subset density `#A / 2 ^ |ι|` and the uniform probability
     measure on a nonempty subset `A : Finset (ι → Bool)`, together with its conditional-measure
     identification `(uniformCubeMeasure ι)[|(A : Set (ι → Bool))] = subsetUniformMeasure A hA`.
3. **Modulo-$p$ linear forms, support distance, and support balls**:
   - `BooleanCube.coordForm`: the coordinate projection linear form `LinearMap.proj i`,
   - `BooleanCube.linearFormEquivPi`: canonical linear equivalence between
     `(ι → ZMod p) →ₗ[ZMod p] ZMod p` and `ι → ZMod p`,
   - `BooleanCube.linearFormSupport`: the support `{i ∈ ι | φ (Pi.single i 1) ≠ 0}` of a linear
     form,
   - `BooleanCube.supportDist`, `BooleanCube.supportBall`, `BooleanCube.supportBallFinset`: the
     Hamming support distance `supportDist φ ψ = #(linearFormSupport (φ - ψ))` with metric laws,
     closed support balls, and finite cardinality bounds when `[NeZero p]`.
4. **Nontrivial witnesses**: explicit verification on `Fin 3` over `ZMod 3`.

## Main declarations

- `BooleanCube.boolToZMod`, `BooleanCube.cubeVec`
- `BooleanCube.cubeProb`, `BooleanCube.uniformCubePMF`, `BooleanCube.uniformCubeMeasure`
- `BooleanCube.subsetDensity`, `BooleanCube.subsetUniformPMF`, `BooleanCube.subsetUniformMeasure`
- `BooleanCube.coordForm`, `BooleanCube.linearFormEquivPi`, `BooleanCube.linearFormSupport`
- `BooleanCube.supportDist`, `BooleanCube.supportBall`, `BooleanCube.supportBallFinset`
- `BooleanCube.basic_fin_three_zmod_three_witness`

## References

* Thomas Karam, *On the expressive power of mod-$p$ linear forms on the Boolean cube*,
  arXiv:2309.14229 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal Finset ProbabilityTheory

namespace BooleanCube

/-! ### Boolean-to-`ZMod` Embeddings -/

section BoolEmbeddings

/-- Canonical embedding `Bool → ZMod p` sending `false` to `0` and `true` to `1`. -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p :=
  if b then 1 else 0

/-- Definitional unfolding of `BooleanCube.boolToZMod`. -/
lemma boolToZMod_def (p : ℕ) (b : Bool) :
    boolToZMod p b = if b then 1 else 0 := rfl

/-- Evaluation of `BooleanCube.boolToZMod` at `false`. -/
@[simp, grind =]
lemma boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl

/-- Evaluation of `BooleanCube.boolToZMod` at `true`. -/
@[simp, grind =]
lemma boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

/-- Every value of `BooleanCube.boolToZMod` is `0` or `1`. -/
lemma boolToZMod_eq_zero_or_one (p : ℕ) (b : Bool) :
    boolToZMod p b = 0 ∨ boolToZMod p b = 1 := by
  cases b <;> simp

/-- Bridge between `BooleanCube.boolToZMod` and `Bool.toNat`. -/
lemma boolToZMod_eq_natCast (p : ℕ) (b : Bool) :
    boolToZMod p b = (b.toNat : ZMod p) := by
  cases b <;> simp

/-- When `ZMod p` is nontrivial (e.g. `1 < p` or `p = 0`), `BooleanCube.boolToZMod p` is
injective. -/
lemma boolToZMod_injective {p : ℕ} [Nontrivial (ZMod p)] :
    Function.Injective (boolToZMod p) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [zero_ne_one, one_ne_zero]

/-- Injectivity equivalence for `BooleanCube.boolToZMod` over nontrivial `ZMod p`. -/
@[simp]
lemma boolToZMod_inj {p : ℕ} [Nontrivial (ZMod p)] {a b : Bool} :
    boolToZMod p a = boolToZMod p b ↔ a = b :=
  boolToZMod_injective.eq_iff

/-- Characterization of `boolToZMod p b = 0` over nontrivial `ZMod p`. -/
@[simp]
lemma boolToZMod_eq_zero_iff {p : ℕ} [Nontrivial (ZMod p)] {b : Bool} :
    boolToZMod p b = 0 ↔ b = false := by
  simpa using boolToZMod_inj (p := p) (a := b) (b := false)

/-- Characterization of `boolToZMod p b = 1` over nontrivial `ZMod p`. -/
@[simp]
lemma boolToZMod_eq_one_iff {p : ℕ} [Nontrivial (ZMod p)] {b : Bool} :
    boolToZMod p b = 1 ↔ b = true := by
  simpa using boolToZMod_inj (p := p) (a := b) (b := true)

/-- Canonical coordinatewise embedding `(ι → Bool) → (ι → ZMod p)` of the Boolean hypercube into
`(ZMod p) ^ ι`. -/
def cubeVec (p : ℕ) {ι : Type*} (x : ι → Bool) : ι → ZMod p :=
  fun i ↦ boolToZMod p (x i)

/-- Definitional unfolding of `BooleanCube.cubeVec`. -/
lemma cubeVec_def (p : ℕ) {ι : Type*} (x : ι → Bool) :
    cubeVec p x = fun i ↦ boolToZMod p (x i) := rfl

/-- Coordinatewise evaluation of `BooleanCube.cubeVec`. -/
@[simp, grind =]
lemma cubeVec_apply (p : ℕ) {ι : Type*} (x : ι → Bool) (i : ι) :
    cubeVec p x i = boolToZMod p (x i) := rfl

/-- The all-`false` cube point embeds as `0`. -/
@[simp]
lemma cubeVec_false (p : ℕ) {ι : Type*} :
    cubeVec p (fun _ : ι ↦ false) = 0 := by
  ext i; simp

/-- The all-`true` cube point embeds as `1`. -/
@[simp]
lemma cubeVec_true (p : ℕ) {ι : Type*} :
    cubeVec p (fun _ : ι ↦ true) = 1 := by
  ext i; simp

/-- When `ZMod p` is nontrivial, `BooleanCube.cubeVec p` is injective. -/
lemma cubeVec_injective {p : ℕ} [Nontrivial (ZMod p)] {ι : Type*} :
    Function.Injective (cubeVec p (ι := ι)) := by
  intro x y hxy
  ext i
  exact boolToZMod_injective (congrFun hxy i)

/-- Injectivity equivalence for `BooleanCube.cubeVec` over nontrivial `ZMod p`. -/
@[simp]
lemma cubeVec_inj {p : ℕ} [Nontrivial (ZMod p)] {ι : Type*} {x y : ι → Bool} :
    cubeVec p x = cubeVec p y ↔ x = y :=
  cubeVec_injective.eq_iff

/-- Updating one Boolean coordinate commutes with `BooleanCube.cubeVec`. -/
lemma cubeVec_update (p : ℕ) {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) (b : Bool) :
    cubeVec p (Function.update x i b) = Function.update (cubeVec p x) i (boolToZMod p b) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Expansion of `BooleanCube.cubeVec p x` in the standard basis `Pi.single i 1`. -/
lemma cubeVec_eq_sum_single (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    cubeVec p x = ∑ i : ι, if x i then Pi.single i (1 : ZMod p) else (0 : ι → ZMod p) := by
  ext j
  rw [Finset.sum_apply, cubeVec_apply]
  have hsingle : ∀ i : ι, (if x i then Pi.single i (1 : ZMod p) else (0 : ι → ZMod p)) j =
      if i = j then boolToZMod p (x j) else 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      cases x i <;> simp
    · cases x i <;> simp [hij, Ne.symm hij]
  simp [hsingle]

end BoolEmbeddings

/-! ### Hypercube Probability, Uniform Measures, and Subset Densities -/

section CubeProbability

variable {ι : Type*}

/-- Uniform normalized counting probability `#(Finset.univ.filter E) / 2 ^ |ι|` of an event
`E : (ι → Bool) → Prop` on the Boolean hypercube. -/
noncomputable def cubeProb [Fintype ι] (E : (ι → Bool) → Prop) : ℝ :=
  by classical exact (#(Finset.univ.filter E) : ℝ) / (2 : ℝ) ^ Fintype.card ι

/-- Definitional unfolding of `BooleanCube.cubeProb` with a given `DecidablePred`. -/
lemma cubeProb_def [Fintype ι] [DecidableEq ι] (E : (ι → Bool) → Prop) [DecidablePred E] :
    cubeProb E = (#(Finset.univ.filter E) : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  simp only [cubeProb]
  congr 3
  ext x
  simp

/-- Sum-of-indicators representation of `BooleanCube.cubeProb`. -/
lemma cubeProb_eq_sum_ite [Fintype ι] [DecidableEq ι] (E : (ι → Bool) → Prop) [DecidablePred E] :
    cubeProb E = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, if E x then 1 else 0 := by
  rw [cubeProb_def, div_eq_inv_mul, Finset.sum_boole]

/-- `BooleanCube.cubeProb` is always nonnegative. -/
lemma cubeProb_nonneg [Fintype ι] (E : (ι → Bool) → Prop) : 0 ≤ cubeProb E := by
  classical
  rw [cubeProb_def]
  positivity

/-- `BooleanCube.cubeProb` is at most `1`. -/
lemma cubeProb_le_one [Fintype ι] (E : (ι → Bool) → Prop) : cubeProb E ≤ 1 := by
  classical
  rw [cubeProb_def, div_le_one (by positivity)]
  have hle : #(Finset.univ.filter E) ≤ 2 ^ Fintype.card ι := by
    calc
      #(Finset.univ.filter E) ≤ #(Finset.univ : Finset (ι → Bool)) :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card (ι → Bool) := Finset.card_univ
      _ = 2 ^ Fintype.card ι := by simp
  exact_mod_cast hle

/-- The constant true event has `BooleanCube.cubeProb` equal to `1`. -/
@[simp, grind =]
lemma cubeProb_true [Fintype ι] : cubeProb (fun _ : ι → Bool ↦ True) = 1 := by
  classical
  rw [cubeProb_def]
  have hcard : #(Finset.univ.filter (fun _ : ι → Bool ↦ True)) = 2 ^ Fintype.card ι := by
    simp
  rw [hcard]
  push_cast
  exact div_self (by positivity)

/-- The constant false event has `BooleanCube.cubeProb` equal to `0`. -/
@[simp, grind =]
lemma cubeProb_false [Fintype ι] : cubeProb (fun _ : ι → Bool ↦ False) = 0 := by
  classical
  rw [cubeProb_def]
  simp

/-- Extensional congruence for `BooleanCube.cubeProb`. -/
lemma cubeProb_congr [Fintype ι] {E₁ E₂ : (ι → Bool) → Prop} (h : ∀ x, E₁ x ↔ E₂ x) :
    cubeProb E₁ = cubeProb E₂ := by
  classical
  simp only [cubeProb_def]
  congr 3
  ext x
  simp [h x]

/-- Monotonicity of `BooleanCube.cubeProb` under pointwise implication. -/
lemma cubeProb_mono [Fintype ι] {E₁ E₂ : (ι → Bool) → Prop} (h : ∀ x, E₁ x → E₂ x) :
    cubeProb E₁ ≤ cubeProb E₂ := by
  classical
  rw [cubeProb_def, cubeProb_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h x (Finset.mem_filter.mp hx).2⟩

/-- Complement rule for `BooleanCube.cubeProb`. -/
lemma cubeProb_not [Fintype ι] (E : (ι → Bool) → Prop) :
    cubeProb (fun x ↦ ¬ E x) = 1 - cubeProb E := by
  classical
  rw [cubeProb_def, cubeProb_def]
  have hcard :
      #(Finset.univ.filter E) + #(Finset.univ.filter (fun x ↦ ¬ E x)) = 2 ^ Fintype.card ι := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool]
  have hcardR :
      (#(Finset.univ.filter E) : ℝ) + (#(Finset.univ.filter (fun x ↦ ¬ E x)) : ℝ) =
        (2 : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hcard
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, hcardR, div_self hpow]

/-- Strict positivity of `BooleanCube.cubeProb E` is equivalent to satisfiability of `E`. -/
lemma cubeProb_pos_iff [Fintype ι] {E : (ι → Bool) → Prop} :
    0 < cubeProb E ↔ ∃ x, E x := by
  classical
  rw [cubeProb_def, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos,
    Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- Vanishing of `BooleanCube.cubeProb E` is equivalent to `∀ x, ¬ E x`. -/
lemma cubeProb_eq_zero_iff [Fintype ι] {E : (ι → Bool) → Prop} :
    cubeProb E = 0 ↔ ∀ x, ¬ E x := by
  have hiff := not_iff_not.mpr (cubeProb_pos_iff (E := E))
  push Not at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ le_antisymm (hiff.mpr h) (cubeProb_nonneg E)⟩

/-- Nonvanishing of `BooleanCube.cubeProb E` is equivalent to satisfiability of `E`. -/
lemma cubeProb_ne_zero_iff [Fintype ι] {E : (ι → Bool) → Prop} :
    cubeProb E ≠ 0 ↔ ∃ x, E x := by
  rw [← cubeProb_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (cubeProb_nonneg E) h.symm, ne_of_gt⟩

/-- Binary union bound for `BooleanCube.cubeProb`. -/
lemma cubeProb_or_le [Fintype ι] (E₁ E₂ : (ι → Bool) → Prop) :
    cubeProb (fun x ↦ E₁ x ∨ E₂ x) ≤ cubeProb E₁ + cubeProb E₂ := by
  classical
  rw [cubeProb_def, cubeProb_def, cubeProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : Finset.univ.filter (fun x ↦ E₁ x ∨ E₂ x) ⊆
      Finset.univ.filter E₁ ∪ Finset.univ.filter E₂ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, h2⟩)
  have hnat : #(Finset.univ.filter (fun x ↦ E₁ x ∨ E₂ x)) ≤
      #(Finset.univ.filter E₁) + #(Finset.univ.filter E₂) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hnat

/-- Finite union bound for `BooleanCube.cubeProb`. -/
lemma cubeProb_exists_finset_le {κ : Type*} [Fintype ι] (s : Finset κ)
    (E : κ → (ι → Bool) → Prop) :
    cubeProb (fun x ↦ ∃ a ∈ s, E a x) ≤ ∑ a ∈ s, cubeProb (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hcongr : cubeProb (fun x ↦ ∃ b ∈ insert a s, E b x) =
        cubeProb (fun x ↦ E a x ∨ ∃ b ∈ s, E b x) :=
      cubeProb_congr fun x ↦ by simp [Finset.mem_insert]
    rw [hcongr]
    exact (cubeProb_or_le _ _).trans (add_le_add le_rfl ih)

/-- Uniform probability mass function on the Boolean cube `ι → Bool`, defined via
`PMF.uniformFintype (ι → Bool)`. -/
noncomputable def uniformCubePMF (ι : Type*) [Fintype ι] : PMF (ι → Bool) :=
  by classical exact PMF.uniformFintype (ι → Bool)

/-- Definitional unfolding of `BooleanCube.uniformCubePMF`. -/
lemma uniformCubePMF_def (ι : Type*) [Fintype ι] :
    uniformCubePMF ι = by classical exact PMF.uniformFintype (ι → Bool) := rfl

/-- Pointwise mass of `BooleanCube.uniformCubePMF`. -/
@[simp, grind =]
lemma uniformCubePMF_apply (ι : Type*) [Fintype ι] (x : ι → Bool) :
    uniformCubePMF ι x = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  classical
  simp only [uniformCubePMF_def, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool]
  simp

/-- Full support of `BooleanCube.uniformCubePMF`. -/
@[simp]
lemma support_uniformCubePMF (ι : Type*) [Fintype ι] :
    (uniformCubePMF ι).support = Set.univ := by
  classical
  exact PMF.support_uniformFintype (ι → Bool)

/-- Uniform probability measure on the Boolean cube `ι → Bool`. -/
noncomputable def uniformCubeMeasure (ι : Type*) [Fintype ι] : MeasureTheory.Measure (ι → Bool) :=
  (uniformCubePMF ι).toMeasure

/-- Definitional unfolding of `BooleanCube.uniformCubeMeasure`. -/
lemma uniformCubeMeasure_def (ι : Type*) [Fintype ι] :
    uniformCubeMeasure ι = (uniformCubePMF ι).toMeasure := rfl

/-- `BooleanCube.uniformCubeMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformCubeMeasure (ι : Type*) [Fintype ι] :
    MeasureTheory.IsProbabilityMeasure (uniformCubeMeasure ι) := by
  rw [uniformCubeMeasure_def]
  infer_instance

/-- Singleton measure under `BooleanCube.uniformCubeMeasure`. -/
@[simp]
lemma uniformCubeMeasure_apply_singleton (ι : Type*) [Fintype ι] (x : ι → Bool) :
    uniformCubeMeasure ι {x} = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  rw [uniformCubeMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    uniformCubePMF_apply]

/-- Bridge between real-valued `uniformCubeMeasure` and `cubeProb`. -/
lemma uniformCubeMeasure_real_set (ι : Type*) [Fintype ι] (S : Set (ι → Bool)) :
    (uniformCubeMeasure ι).real S = cubeProb (· ∈ S) := by
  classical
  rw [MeasureTheory.Measure.real, uniformCubeMeasure_def,
    (uniformCubePMF ι).toMeasure_apply (MeasurableSet.of_discrete), tsum_fintype,
    Finset.sum_congr rfl fun x _ ↦ Set.indicator_apply S (uniformCubePMF ι) x]
  have hsum : ∑ x : ι → Bool, (if x ∈ S then uniformCubePMF ι x else 0) =
      (#(Finset.univ.filter (· ∈ S)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    simp only [uniformCubePMF_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← div_eq_mul_inv, cubeProb_def]

/-- Bridge between real-valued `uniformCubeMeasure` of a predicate set `{x | E x}` and
`cubeProb E`. -/
lemma uniformCubeMeasure_real_setOf (ι : Type*) [Fintype ι] (E : (ι → Bool) → Prop) :
    (uniformCubeMeasure ι).real {x | E x} = cubeProb E :=
  uniformCubeMeasure_real_set ι {x | E x}

/-- Normalized density `#A / 2 ^ |ι|` of a subset `A : Finset (ι → Bool)`. -/
noncomputable def subsetDensity [Fintype ι] (A : Finset (ι → Bool)) : ℝ :=
  (#A : ℝ) / (2 : ℝ) ^ Fintype.card ι

/-- Definitional unfolding of `BooleanCube.subsetDensity`. -/
lemma subsetDensity_def [Fintype ι] (A : Finset (ι → Bool)) :
    subsetDensity A = (#A : ℝ) / (2 : ℝ) ^ Fintype.card ι := rfl

/-- Identification of `BooleanCube.subsetDensity A` with `cubeProb (· ∈ A)`. -/
lemma subsetDensity_eq_cubeProb [Fintype ι] (A : Finset (ι → Bool)) :
    subsetDensity A = cubeProb (· ∈ A) := by
  classical
  rw [subsetDensity_def, cubeProb_def]
  simp

/-- Identification of `BooleanCube.subsetDensity A` with `(uniformCubeMeasure ι).real A`. -/
lemma subsetDensity_eq_uniformCubeMeasure_real [Fintype ι] (A : Finset (ι → Bool)) :
    subsetDensity A = (uniformCubeMeasure ι).real (A : Set (ι → Bool)) := by
  rw [subsetDensity_eq_cubeProb, uniformCubeMeasure_real_set]
  rfl

/-- `BooleanCube.subsetDensity` is nonnegative. -/
lemma subsetDensity_nonneg [Fintype ι] (A : Finset (ι → Bool)) : 0 ≤ subsetDensity A := by
  rw [subsetDensity_def]; positivity

/-- `BooleanCube.subsetDensity` is at most `1`. -/
lemma subsetDensity_le_one [Fintype ι] (A : Finset (ι → Bool)) : subsetDensity A ≤ 1 := by
  rw [subsetDensity_eq_cubeProb]; exact cubeProb_le_one _

/-- The empty subset has density `0`. -/
@[simp]
lemma subsetDensity_empty [Fintype ι] : subsetDensity (∅ : Finset (ι → Bool)) = 0 := by
  simp [subsetDensity_def]

/-- The full hypercube has density `1`. -/
@[simp]
lemma subsetDensity_univ [Fintype ι] [DecidableEq ι] :
    subsetDensity (Finset.univ : Finset (ι → Bool)) = 1 := by
  rw [subsetDensity_def, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, div_self (by positivity)]

/-- Strict positivity of `BooleanCube.subsetDensity A` is equivalent to `A.Nonempty`. -/
lemma subsetDensity_pos_iff [Fintype ι] {A : Finset (ι → Bool)} :
    0 < subsetDensity A ↔ A.Nonempty := by
  rw [subsetDensity_def, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos, Finset.card_pos]

/-- Monotonicity of `BooleanCube.subsetDensity`. -/
lemma subsetDensity_mono [Fintype ι] {A B : Finset (ι → Bool)} (hAB : A ⊆ B) :
    subsetDensity A ≤ subsetDensity B := by
  rw [subsetDensity_def, subsetDensity_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hAB)) (by positivity)

/-- Uniform probability mass function on a nonempty subset `A : Finset (ι → Bool)`. -/
noncomputable def subsetUniformPMF (A : Finset (ι → Bool)) (hA : A.Nonempty) : PMF (ι → Bool) :=
  by
    classical
    exact PMF.ofFinset (fun x ↦ if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0) A
      (by
        have hsum : (∑ x ∈ A, if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0) =
            ∑ _x ∈ A, (#A : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        rw [hsum, Finset.sum_const, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne') (ENNReal.natCast_ne_top _)])
      (fun x hx ↦ by simp [hx])

/-- Definitional unfolding of `BooleanCube.subsetUniformPMF`. -/
lemma subsetUniformPMF_def (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    subsetUniformPMF A hA =
      (by
        classical
        exact PMF.ofFinset (fun x ↦ if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0) A
          (by
            have hsum : (∑ x ∈ A, if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0) =
                ∑ _x ∈ A, (#A : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun x hx ↦ by simp [hx]
            rw [hsum, Finset.sum_const, nsmul_eq_mul,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne')
                (ENNReal.natCast_ne_top _)])
          (fun x hx ↦ by simp [hx])) := rfl

/-- Pointwise evaluation of `BooleanCube.subsetUniformPMF`. -/
@[simp, grind =]
lemma subsetUniformPMF_apply (A : Finset (ι → Bool)) (hA : A.Nonempty) (x : ι → Bool)
    [Decidable (x ∈ A)] :
    subsetUniformPMF A hA x = if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0 := by
  classical
  dsimp only [subsetUniformPMF]
  simp only [PMF.ofFinset_apply]
  split_ifs <;> rfl

/-- Support of `BooleanCube.subsetUniformPMF`. -/
@[simp]
lemma support_subsetUniformPMF (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    (subsetUniformPMF A hA).support = (A : Set (ι → Bool)) := by
  classical
  ext x
  simp only [PMF.mem_support_iff, subsetUniformPMF_apply, Finset.mem_coe]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Uniform probability measure on a nonempty subset `A : Finset (ι → Bool)`. -/
noncomputable def subsetUniformMeasure (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    MeasureTheory.Measure (ι → Bool) :=
  (subsetUniformPMF A hA).toMeasure

/-- Definitional unfolding of `BooleanCube.subsetUniformMeasure`. -/
lemma subsetUniformMeasure_def (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    subsetUniformMeasure A hA = (subsetUniformPMF A hA).toMeasure := rfl

/-- `BooleanCube.subsetUniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSubsetUniformMeasure (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    MeasureTheory.IsProbabilityMeasure (subsetUniformMeasure A hA) := by
  rw [subsetUniformMeasure_def]
  infer_instance

/-- Singleton measure under `BooleanCube.subsetUniformMeasure`. -/
@[simp]
lemma subsetUniformMeasure_apply_singleton [Fintype ι] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (x : ι → Bool) :
    subsetUniformMeasure A hA {x} = if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0 := by
  rw [subsetUniformMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    subsetUniformPMF_apply]

/-- Real-valued probability of `S : Set (ι → Bool)` under `subsetUniformMeasure A hA`. -/
lemma subsetUniformMeasure_real_set [Finite ι] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (S : Set (ι → Bool)) :
    (subsetUniformMeasure A hA).real S =
      by classical exact (#(A.filter (· ∈ S)) : ℝ) / (#A : ℝ) := by
  classical
  rw [MeasureTheory.Measure.real, subsetUniformMeasure_def,
    (subsetUniformPMF A hA).toMeasure_apply (MeasurableSet.of_discrete)]
  have htsum : (∑' x : ι → Bool, S.indicator (subsetUniformPMF A hA) x) =
      ∑ x ∈ A, S.indicator (subsetUniformPMF A hA) x :=
    tsum_eq_sum fun x hx ↦ by simp [Set.indicator_apply, subsetUniformPMF_apply, hx]
  have hsum : (∑ x ∈ A, S.indicator (subsetUniformPMF A hA) x) =
      (#(A.filter (· ∈ S)) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
    have hcongr : (∑ x ∈ A, S.indicator (subsetUniformPMF A hA) x) =
        ∑ x ∈ A.filter (· ∈ S), (#A : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hxS : x ∈ S <;> simp [subsetUniformPMF_apply, hx, hxS]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [htsum, hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← div_eq_mul_inv]

/-- Ratio formula
`(subsetUniformMeasure A hA).real S = cubeProb (x ∈ A ∧ x ∈ S) / subsetDensity A`. -/
lemma subsetUniformMeasure_real_set_eq_cubeProb_div [Fintype ι] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (S : Set (ι → Bool)) :
    (subsetUniformMeasure A hA).real S =
      cubeProb (fun x ↦ x ∈ A ∧ x ∈ S) / subsetDensity A := by
  classical
  rw [subsetUniformMeasure_real_set, cubeProb_def, subsetDensity_def]
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hfilt : (Finset.univ.filter fun x ↦ x ∈ A ∧ x ∈ S) = A.filter (· ∈ S) := by
    ext x
    simp
  rw [← div_div_div_cancel_right₀ hpow (#(A.filter (· ∈ S)) : ℝ) (#A : ℝ)]
  congr 3
  exact congrArg Nat.cast (congrArg Finset.card hfilt.symm)

/-- Identification of `subsetUniformMeasure A hA` with the conditional measure of
`uniformCubeMeasure ι` given `A`. -/
lemma uniformCubeMeasure_cond_eq_subsetUniformMeasure [Fintype ι] (A : Finset (ι → Bool))
    (hA : A.Nonempty) :
    (uniformCubeMeasure ι)[|(A : Set (ι → Bool))] = subsetUniformMeasure A hA := by
  classical
  ext S _
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) (μ := uniformCubeMeasure ι),
    uniformCubeMeasure_def, subsetUniformMeasure_def,
    (uniformCubePMF ι).toMeasure_apply (MeasurableSet.of_discrete),
    (uniformCubePMF ι).toMeasure_apply
      ((MeasurableSet.of_discrete).inter MeasurableSet.of_discrete),
    (subsetUniformPMF A hA).toMeasure_apply MeasurableSet.of_discrete,
    tsum_fintype, tsum_fintype, tsum_fintype]
  have hA_sum : (∑ x : ι → Bool, (A : Set (ι → Bool)).indicator (uniformCubePMF ι) x) =
      (#A : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    simp_rw [Set.indicator_apply, Finset.mem_coe, uniformCubePMF_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
  have hAS_sum :
      (∑ x : ι → Bool, ((A : Set (ι → Bool)) ∩ S).indicator (uniformCubePMF ι) x) =
        (#(A.filter (· ∈ S)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    simp_rw [Set.indicator_apply, Set.mem_inter_iff, Finset.mem_coe, uniformCubePMF_apply]
    have hcongr : (∑ x : ι → Bool, if x ∈ A ∧ x ∈ S then ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ else 0) =
        ∑ x ∈ A.filter (· ∈ S), ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hS_sum : (∑ x : ι → Bool, S.indicator (subsetUniformPMF A hA) x) =
      (#(A.filter (· ∈ S)) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
    simp_rw [Set.indicator_apply, subsetUniformPMF_apply]
    have hite : ∀ x : ι → Bool,
        (if x ∈ S then if x ∈ A then (#A : ℝ≥0∞)⁻¹ else 0 else 0) =
          if x ∈ A ∧ x ∈ S then (#A : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
      by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;> simp [hxS, hxA]
    simp_rw [hite, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun x ↦ x ∈ A ∧ x ∈ S) = A.filter (· ∈ S) := by
      ext x
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hA_sum, hAS_sum, hS_sum]
  have h2ne : ((2 : ℝ≥0∞) ^ Fintype.card ι) ≠ 0 := by positivity
  have h2top : ((2 : ℝ≥0∞) ^ Fintype.card ι) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hAne : (#A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [ENNReal.mul_inv (Or.inl hAne) (Or.inr (ENNReal.inv_ne_zero.mpr h2top)), inv_inv,
    mul_assoc, mul_comm (↑(#(A.filter (· ∈ S))) : ℝ≥0∞) ((2 ^ Fintype.card ι)⁻¹),
    ← mul_assoc ((2 : ℝ≥0∞) ^ Fintype.card ι), ENNReal.mul_inv_cancel h2ne h2top,
    one_mul, mul_comm]

/-- The subset uniform measure on `Finset.univ` coincides with `uniformCubeMeasure`. -/
lemma subsetUniformMeasure_univ [Fintype ι] [DecidableEq ι] :
    subsetUniformMeasure (Finset.univ : Finset (ι → Bool)) Finset.univ_nonempty =
      uniformCubeMeasure ι := by
  classical
  rw [subsetUniformMeasure_def, uniformCubeMeasure_def]
  congr 1
  ext x
  simp

end CubeProbability

/-! ### Modulo-$p$ Linear Forms, Support Distance, and Support Balls -/

section LinearFormsAndBalls

variable {ι : Type*}

/-- The `i`-th coordinate linear form `v ↦ v i` on `ι → ZMod p`. -/
def coordForm (p : ℕ) (i : ι) : (ι → ZMod p) →ₗ[ZMod p] ZMod p :=
  LinearMap.proj i

/-- Definitional unfolding of `BooleanCube.coordForm`. -/
lemma coordForm_def (p : ℕ) (i : ι) :
    coordForm p i = LinearMap.proj i := rfl

/-- Evaluation of `BooleanCube.coordForm`. -/
@[simp, grind =]
lemma coordForm_apply (p : ℕ) (i : ι) (v : ι → ZMod p) :
    coordForm p i v = v i := rfl

/-- Evaluating `BooleanCube.coordForm` on a cube vector `cubeVec p x`. -/
lemma coordForm_cubeVec (p : ℕ) (i : ι) (x : ι → Bool) :
    coordForm p i (cubeVec p x) = boolToZMod p (x i) := rfl

/-- Canonical `ZMod p`-linear equivalence between linear forms `(ι → ZMod p) →ₗ[ZMod p] ZMod p`
and coefficient vectors `ι → ZMod p`. -/
noncomputable def linearFormEquivPi [Fintype ι] (p : ℕ) :
    ((ι → ZMod p) →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (ι → ZMod p) :=
  by
    classical
    exact
      { toFun := fun φ i ↦ φ (Pi.single i 1)
        map_add' := fun φ ψ ↦ by ext i; simp
        map_smul' := fun c φ ↦ by ext i; simp
        invFun := fun c ↦ ∑ i : ι, c i • LinearMap.proj i
        left_inv := fun φ ↦ by
          apply LinearMap.ext
          intro v
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          have hv : v = ∑ i : ι, v i • Pi.single i (1 : ZMod p) := by
            ext j
            simp [Pi.single_apply]
          calc
            ∑ i : ι, φ (Pi.single i 1) * v i
                = ∑ i : ι, v i • φ (Pi.single i 1) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [smul_eq_mul, mul_comm]
            _ = φ (∑ i : ι, v i • Pi.single i (1 : ZMod p)) := by
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [map_smul]
            _ = φ v := congrArg φ hv.symm
        right_inv := fun c ↦ by
          ext j
          simp [Pi.single_apply] }

/-- Definitional unfolding of `BooleanCube.linearFormEquivPi` on `φ`. -/
@[simp, grind =]
lemma linearFormEquivPi_apply [Fintype ι] [DecidableEq ι] (p : ℕ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (i : ι) :
    linearFormEquivPi p φ i = φ (Pi.single i 1) := by
  classical
  dsimp only [linearFormEquivPi, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  convert rfl

/-- Inverse evaluation of `BooleanCube.linearFormEquivPi`. -/
@[simp, grind =]
lemma linearFormEquivPi_symm_apply [Fintype ι] (p : ℕ) (c v : ι → ZMod p) :
    (linearFormEquivPi p).symm c v = ∑ i : ι, c i * v i := by
  classical
  dsimp only [linearFormEquivPi]
  simp

/-- Coordinate expansion of a linear form `φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p`. -/
lemma linearForm_apply_eq_sum [Fintype ι] {p : ℕ}
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (v : ι → ZMod p) :
    φ v = by classical exact ∑ i : ι, v i * φ (Pi.single i 1) := by
  classical
  have hsymm : (linearFormEquivPi p).symm (linearFormEquivPi p φ) = φ :=
    (linearFormEquivPi p).symm_apply_apply φ
  have hev := DFunLike.congr_fun hsymm v
  rw [linearFormEquivPi_symm_apply] at hev
  rw [← hev]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linearFormEquivPi_apply, mul_comm]

/-- Evaluation of a mod-`p` linear form on a Boolean cube vector `cubeVec p x`. -/
@[simp, grind =]
lemma linearForm_apply_cubeVec [Fintype ι] {p : ℕ}
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (x : ι → Bool) :
    φ (cubeVec p x) = by classical exact ∑ i : ι, if x i then φ (Pi.single i 1) else 0 := by
  classical
  rw [linearForm_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h : x i <;> simp [h]

/-- Coordinate support `{i ∈ ι | φ (Pi.single i 1) ≠ 0}` of a linear form
`φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p`. -/
noncomputable def linearFormSupport [Fintype ι] {p : ℕ}
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ φ (Pi.single i 1) ≠ 0

/-- Definitional unfolding of `BooleanCube.linearFormSupport`. -/
lemma linearFormSupport_def [Fintype ι] [DecidableEq ι] {p : ℕ}
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormSupport φ = Finset.univ.filter fun i ↦ φ (Pi.single i 1) ≠ 0 := by
  classical
  simp only [linearFormSupport]
  convert rfl

/-- Membership characterization for `BooleanCube.linearFormSupport`. -/
@[simp, grind =]
lemma mem_linearFormSupport_iff [Fintype ι] [DecidableEq ι] {p : ℕ}
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} {i : ι} :
    i ∈ linearFormSupport φ ↔ φ (Pi.single i 1) ≠ 0 := by
  simp [linearFormSupport_def]

/-- The support of the zero linear form is empty. -/
@[simp]
lemma linearFormSupport_zero [Fintype ι] {p : ℕ} :
    linearFormSupport (0 : (ι → ZMod p) →ₗ[ZMod p] ZMod p) = ∅ := by
  classical
  ext i
  simp

/-- Negation preserves `BooleanCube.linearFormSupport`. -/
@[simp]
lemma linearFormSupport_neg [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormSupport (-φ) = linearFormSupport φ := by
  classical
  ext i
  simp

/-- A linear form vanishes iff its support is empty. -/
lemma linearFormSupport_eq_empty_iff [Fintype ι] {p : ℕ}
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} :
    linearFormSupport φ = ∅ ↔ φ = 0 := by
  classical
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    rw [linearForm_apply_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i ∉ linearFormSupport φ := by simp [h]
    rw [mem_linearFormSupport_iff, not_not] at hi
    simp [hi]
  · rintro rfl
    exact linearFormSupport_zero

/-- Support inclusion under addition of linear forms. -/
lemma linearFormSupport_add_subset [Fintype ι] [DecidableEq ι] {p : ℕ}
    (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormSupport (φ + ψ) ⊆ linearFormSupport φ ∪ linearFormSupport ψ := by
  intro i hi
  rw [mem_linearFormSupport_iff, LinearMap.add_apply] at hi
  rw [Finset.mem_union, mem_linearFormSupport_iff, mem_linearFormSupport_iff]
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

/-- Support inclusion under subtraction of linear forms. -/
lemma linearFormSupport_sub_subset [Fintype ι] [DecidableEq ι] {p : ℕ}
    (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormSupport (φ - ψ) ⊆ linearFormSupport φ ∪ linearFormSupport ψ := by
  rw [sub_eq_add_neg, ← linearFormSupport_neg ψ]
  exact linearFormSupport_add_subset φ (-ψ)

/-- Support inclusion under scalar multiplication of linear forms. -/
lemma linearFormSupport_smul_subset [Fintype ι] {p : ℕ}
    (c : ZMod p) (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormSupport (c • φ) ⊆ linearFormSupport φ := by
  classical
  intro i hi
  rw [mem_linearFormSupport_iff, LinearMap.smul_apply, smul_eq_mul] at hi
  rw [mem_linearFormSupport_iff]
  exact right_ne_zero_of_mul hi

/-- Over prime `p`, nonzero scalar multiplication preserves `BooleanCube.linearFormSupport`. -/
lemma linearFormSupport_smul_of_ne_zero [Fintype ι] {p : ℕ} [Fact p.Prime]
    {c : ZMod p} (hc : c ≠ 0) (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormSupport (c • φ) = linearFormSupport φ := by
  classical
  ext i
  rw [mem_linearFormSupport_iff, LinearMap.smul_apply, smul_eq_mul, mul_ne_zero_iff,
    and_iff_right hc, mem_linearFormSupport_iff]

/-- Support of a coordinate projection `coordForm p i` over nontrivial `ZMod p`. -/
@[simp]
lemma linearFormSupport_coordForm [Fintype ι] {p : ℕ} [Nontrivial (ZMod p)] (i : ι) :
    linearFormSupport (coordForm p i) = {i} := by
  classical
  ext j
  rw [mem_linearFormSupport_iff, coordForm_apply, Pi.single_apply, Finset.mem_singleton]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

/-- Support-restricted expansion of `φ v`. -/
lemma linearForm_apply_eq_sum_support [Fintype ι] {p : ℕ}
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (v : ι → ZMod p) :
    φ v = by classical exact ∑ i ∈ linearFormSupport φ, v i * φ (Pi.single i 1) := by
  classical
  rw [linearForm_apply_eq_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [mem_linearFormSupport_iff, not_not] at hi
  simp [hi]

/-- Two cube inputs agreeing on `linearFormSupport φ` have the same evaluation under `φ`. -/
lemma linearForm_cubeVec_eq_of_eqOn_support [Fintype ι] {p : ℕ}
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) {x y : ι → Bool}
    (hxy : ∀ i ∈ linearFormSupport φ, x i = y i) :
    φ (cubeVec p x) = φ (cubeVec p y) := by
  classical
  rw [linearForm_apply_eq_sum_support, linearForm_apply_eq_sum_support]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [cubeVec_apply, cubeVec_apply, hxy i hi]

/-- Support distance `supportDist φ ψ = #(linearFormSupport (φ - ψ))` between two mod-`p`
linear forms. -/
noncomputable def supportDist [Fintype ι] {p : ℕ}
    (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) : ℕ :=
  #(linearFormSupport (φ - ψ))

/-- Definitional unfolding of `BooleanCube.supportDist`. -/
lemma supportDist_def [Fintype ι] {p : ℕ} (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ = #(linearFormSupport (φ - ψ)) := rfl

/-- Filter-cardinality characterization of `BooleanCube.supportDist`. -/
lemma supportDist_eq_card_filter [Fintype ι] [DecidableEq ι] {p : ℕ}
    (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ = #(Finset.univ.filter fun i ↦ φ (Pi.single i 1) ≠ ψ (Pi.single i 1)) := by
  rw [supportDist_def, linearFormSupport_def]
  congr 1
  ext i
  simp [sub_ne_zero]

/-- Distance from a form to itself is `0`. -/
@[simp, grind =]
lemma supportDist_self [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ φ = 0 := by
  simp [supportDist_def]

/-- Symmetry of `BooleanCube.supportDist`. -/
lemma supportDist_comm [Fintype ι] {p : ℕ} (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ = supportDist ψ φ := by
  rw [supportDist_def, supportDist_def, ← linearFormSupport_neg (φ - ψ), neg_sub]

/-- Triangle inequality for `BooleanCube.supportDist`. -/
lemma supportDist_triangle [Fintype ι] {p : ℕ} (φ ψ χ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ χ ≤ supportDist φ ψ + supportDist ψ χ := by
  classical
  rw [supportDist_def, supportDist_def, supportDist_def]
  have hsub : linearFormSupport (φ - χ) ⊆
      linearFormSupport (φ - ψ) ∪ linearFormSupport (ψ - χ) := by
    have heq : φ - χ = (φ - ψ) + (ψ - χ) := by abel
    rw [heq]
    exact linearFormSupport_add_subset (φ - ψ) (ψ - χ)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Zero-distance characterization for `BooleanCube.supportDist`. -/
@[simp]
lemma supportDist_eq_zero_iff [Fintype ι] {p : ℕ} (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ = 0 ↔ φ = ψ := by
  rw [supportDist_def, Finset.card_eq_zero, linearFormSupport_eq_empty_iff, sub_eq_zero]

/-- Translation invariance of `BooleanCube.supportDist`. -/
lemma supportDist_add_right [Fintype ι] {p : ℕ} (φ ψ χ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist (φ + χ) (ψ + χ) = supportDist φ ψ := by
  simp [supportDist_def]

/-- Distance to `0` equals support size. -/
lemma supportDist_zero_right [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ 0 = #(linearFormSupport φ) := by
  simp [supportDist_def]

/-- `BooleanCube.supportDist` is bounded above by `Fintype.card ι`. -/
lemma supportDist_le_card [Fintype ι] {p : ℕ} (φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    supportDist φ ψ ≤ Fintype.card ι := by
  rw [supportDist_def]
  exact Finset.card_le_univ _

/-- Closed ball `{ψ | supportDist φ ψ ≤ r}` of radius `r` in support distance. -/
def supportBall [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    Set ((ι → ZMod p) →ₗ[ZMod p] ZMod p) :=
  {ψ | supportDist φ ψ ≤ r}

/-- Definitional unfolding of `BooleanCube.supportBall`. -/
lemma supportBall_def [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    supportBall φ r = {ψ | supportDist φ ψ ≤ r} := rfl

/-- Membership characterization for `BooleanCube.supportBall`. -/
@[simp, grind =]
lemma mem_supportBall_iff [Fintype ι] {p : ℕ} {φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} {r : ℕ} :
    ψ ∈ supportBall φ r ↔ supportDist φ ψ ≤ r := Iff.rfl

/-- Every form belongs to its own support ball. -/
lemma self_mem_supportBall [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    φ ∈ supportBall φ r := by
  simp

/-- Monotonicity of `BooleanCube.supportBall` in the radius. -/
lemma supportBall_mono [Fintype ι] {p : ℕ} (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    supportBall φ r₁ ⊆ supportBall φ r₂ :=
  fun _ hψ ↦ hψ.trans h

/-- If `supportDist φ ψ ≤ 2 * r`, then `supportBall ψ r ⊆ supportBall φ (3 * r)`. -/
lemma supportBall_subset_of_dist_le [Fintype ι] {p : ℕ}
    {φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} {r : ℕ} (h : supportDist φ ψ ≤ 2 * r) :
    supportBall ψ r ⊆ supportBall φ (3 * r) := by
  intro χ hχ
  rw [mem_supportBall_iff] at hχ ⊢
  calc
    supportDist φ χ ≤ supportDist φ ψ + supportDist ψ χ := supportDist_triangle φ ψ χ
    _ ≤ 2 * r + r := Nat.add_le_add h hχ
    _ = 3 * r := by omega

/-- Finset version of `BooleanCube.supportBall` when `[NeZero p]`. -/
noncomputable def supportBallFinset [Fintype ι] {p : ℕ} [NeZero p]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p) :=
  by
    classical
    exact ((Finset.univ : Finset (ι → ZMod p)).filter
      fun c ↦ supportDist φ ((linearFormEquivPi p).symm c) ≤ r).image
        (linearFormEquivPi p).symm

/-- Membership characterization for `BooleanCube.supportBallFinset`. -/
@[simp, grind =]
lemma mem_supportBallFinset_iff [Fintype ι] {p : ℕ} [NeZero p]
    {φ ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} {r : ℕ} :
    ψ ∈ supportBallFinset φ r ↔ supportDist φ ψ ≤ r := by
  classical
  simp only [supportBallFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hc
  · intro hψ
    refine ⟨linearFormEquivPi p ψ, ?_, (linearFormEquivPi p).symm_apply_apply ψ⟩
    simpa only [(linearFormEquivPi p).symm_apply_apply ψ] using hψ

/-- Coercion of `BooleanCube.supportBallFinset` to `Set` equals `BooleanCube.supportBall`. -/
@[simp]
lemma coe_supportBallFinset [Fintype ι] {p : ℕ} [NeZero p]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    (supportBallFinset φ r : Set ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) = supportBall φ r := by
  ext ψ
  simp

/-- Exact volume formula `#(supportBallFinset φ r) = ∑ k ≤ min r |ι|, C(|ι|, k) * (p - 1)^k`. -/
lemma card_supportBallFinset_eq [Fintype ι] {p : ℕ} [NeZero p]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    #(supportBallFinset φ r) =
      ∑ k ∈ Finset.range (min r (Fintype.card ι) + 1),
        (Fintype.card ι).choose k * (p - 1) ^ k := by
  classical
  let ballC : Finset (ι → ZMod p) :=
    Finset.univ.filter fun c : ι → ZMod p ↦ #(Finset.univ.filter fun i ↦ c i ≠ 0) ≤ r
  have hcard_shift : #(supportBallFinset φ r) = #ballC := by
    refine Finset.card_bij (fun ψ _ ↦ linearFormEquivPi p (φ - ψ)) ?_ ?_ ?_
    · intro ψ hψ
      rw [mem_supportBallFinset_iff, supportDist_def, linearFormSupport_def] at hψ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [linearFormEquivPi_apply] using hψ
    · intro ψ₁ _ ψ₂ _ h
      exact sub_right_injective ((linearFormEquivPi p).injective h)
    · intro c hc
      refine ⟨φ - (linearFormEquivPi p).symm c, ?_, ?_⟩
      · rw [mem_supportBallFinset_iff, supportDist_def, sub_sub_cancel, linearFormSupport_def]
        have heq :
            (Finset.univ.filter fun i ↦ ((linearFormEquivPi p).symm c) (Pi.single i 1) ≠ 0) =
              Finset.univ.filter fun i ↦ c i ≠ 0 := by
          refine Finset.filter_congr fun i _ ↦ ?_
          rw [← linearFormEquivPi_apply p ((linearFormEquivPi p).symm c) i,
            (linearFormEquivPi p).apply_symm_apply]
        rw [heq]
        exact (Finset.mem_filter.mp hc).2
      · simp
  rw [hcard_shift]
  have hpart : ballC = (Finset.range (min r (Fintype.card ι) + 1)).biUnion fun k ↦
      Finset.univ.filter fun c : ι → ZMod p ↦ #(Finset.univ.filter fun i ↦ c i ≠ 0) = k := by
    ext c
    simp only [ballC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro hc
      have hle : #(Finset.univ.filter fun i ↦ c i ≠ 0) ≤ Fintype.card ι := Finset.card_le_univ _
      exact ⟨#(Finset.univ.filter fun i ↦ c i ≠ 0), by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    let shell : Finset ι → Finset (ι → ZMod p) := fun S ↦
      Finset.univ.filter fun c : ι → ZMod p ↦ (Finset.univ.filter fun i ↦ c i ≠ 0) = S
    have hshell_part :
        (Finset.univ.filter fun c : ι → ZMod p ↦ #(Finset.univ.filter fun i ↦ c i ≠ 0) = k) =
          ((Finset.univ : Finset ι).powersetCard k).biUnion shell := by
      ext c
      simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hc
        exact ⟨Finset.univ.filter fun i ↦ c i ≠ 0, hc, rfl⟩
      · rintro ⟨S, hS, rfl⟩
        exact hS
    rw [hshell_part, Finset.card_biUnion]
    · have hshell_card : ∀ S : Finset ι, #(shell S) = (p - 1) ^ #S := by
        intro S
        let nz : Finset (ZMod p) := Finset.univ.filter (· ≠ 0)
        have hnz_card : #nz = p - 1 := by
          have h0 : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
          have heq : nz = Finset.univ.erase (0 : ZMod p) := by
            ext z; simp [nz, and_comm]
          rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, ZMod.card]
        have hbij : #(shell S) = #(Finset.univ : Finset (S → nz)) := by
          refine Finset.card_bij
            (fun c hc i ↦ ⟨c i.val, by
              have hi : i.val ∈ Finset.univ.filter fun j ↦ c j ≠ 0 := by
                rw [(Finset.mem_filter.mp hc).2]
                exact i.property
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro c₁ hc₁ c₂ hc₂ h
            ext j
            by_cases hj : j ∈ S
            · exact congrArg Subtype.val (congrFun h ⟨j, hj⟩)
            · have h1 : c₁ j = 0 := by
                have := (Finset.mem_filter.mp hc₁).2
                by_contra hne
                have hmem : j ∈ Finset.univ.filter fun i ↦ c₁ i ≠ 0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
                rw [this] at hmem
                exact hj hmem
              have h2 : c₂ j = 0 := by
                have := (Finset.mem_filter.mp hc₂).2
                by_contra hne
                have hmem : j ∈ Finset.univ.filter fun i ↦ c₂ i ≠ 0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
                rw [this] at hmem
                exact hj hmem
              exact h1.trans h2.symm
          · intro f _
            refine ⟨fun j ↦ if hj : j ∈ S then (f ⟨j, hj⟩).val else 0, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                by_contra hjS
                simp [hjS] at hj
              · intro hjS
                simp only [hjS, ↓reduceDIte]
                exact (Finset.mem_filter.mp (f ⟨j, hjS⟩).property).2
            · ext ⟨j, hj⟩
              simp [hj]
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hnz_card, Fintype.card_coe]
      calc
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, #(shell S)
            = ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, (p - 1) ^ k := by
              refine Finset.sum_congr rfl fun S hS ↦ ?_
              rw [hshell_card S, (Finset.mem_powersetCard.mp hS).2]
        _ = (Fintype.card ι).choose k * (p - 1) ^ k := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
      rw [Finset.mem_filter] at hc₁ hc₂
      exact hne (hc₁.2.symm.trans hc₂.2)
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
    rw [Finset.mem_filter] at hc₁ hc₂
    exact hne (hc₁.2.symm.trans hc₂.2)

/-- Upper bound `#(supportBallFinset φ r) ≤ ∑ k ∈ Finset.range (r + 1), C(|ι|, k) * (p - 1)^k`. -/
lemma card_supportBallFinset_le [Fintype ι] {p : ℕ} [NeZero p]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (r : ℕ) :
    #(supportBallFinset φ r) ≤
      ∑ k ∈ Finset.range (r + 1), (Fintype.card ι).choose k * (p - 1) ^ k := by
  rw [card_supportBallFinset_eq]
  exact Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.succ_le_succ (min_le_left r (Fintype.card ι))))

end LinearFormsAndBalls

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 3` over `ZMod 3`: `coordForm 3 0` and
`coordForm 3 0 + coordForm 3 1` have support distance `1`, `cubeProb` agrees with
`uniformCubeMeasure`, and `supportBallFinset (coordForm 3 0) 1` has cardinality `7`. -/
theorem basic_fin_three_zmod_three_witness :
    let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0
    let ψ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0 + coordForm 3 1
    Nontrivial (Fin 3) ∧
      supportDist φ ψ = 1 ∧
      #(supportBallFinset φ 1) = 7 ∧
      cubeProb (fun x : Fin 3 → Bool ↦ φ (cubeVec 3 x) = 0) =
        (uniformCubeMeasure (Fin 3)).real {x | φ (cubeVec 3 x) = 0} := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [supportDist_def,
      show coordForm (ι := Fin 3) 3 0 - (coordForm 3 0 + coordForm 3 1) = -coordForm 3 1 by abel,
      linearFormSupport_neg, linearFormSupport_coordForm, Finset.card_singleton]
  · rw [card_supportBallFinset_eq]
    norm_num [Finset.sum_range_succ]
  · exact (uniformCubeMeasure_real_setOf (Fin 3) _).symm

end Witnesses

end BooleanCube
