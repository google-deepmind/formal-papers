/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

/-!
# Continuous, Compact, and Discrete Almost Automorphic Functions

This module develops the foundational Bochner–Veech–Diagana–N'Guérékata–Es-Sebbar theory of
almost automorphic, compact almost automorphic, Bochner almost periodic, and discrete almost
automorphic vector-valued functions:

1. **Core classes and inclusions**: `AlmostAutomorphic.IsAlmostAutomorphic` ($AA(\mathbb{R}; E)$),
   `AlmostAutomorphic.IsCompactAlmostAutomorphic` ($\mathcal{K}AA(\mathbb{R}; E)$),
   `AlmostAutomorphic.IsBochnerAlmostPeriodic` ($AP(\mathbb{R}; E)$),
   `AlmostAutomorphic.IsDiscreteAlmostAutomorphic` ($\mathbb{AA}(\mathbb{Z}, E)$),
   `AlmostAutomorphic.IsDiscreteAlmostPeriodic` ($\mathbb{AP}(\mathbb{Z}, E)$), and
   parameterized counterparts on bounded subsets of a normed space.
2. **Es-Sebbar compactness characterization**:
   `AlmostAutomorphic.isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous`,
   showing $\mathcal{K}AA(\mathbb{R}; E) = AA(\mathbb{R}; E) \cap UC(\mathbb{R}; E)$.
3. **Boundedness, norm invariance, and relative compactness of range**: boundedness and
   supremum-norm invariance $\lVert \tilde{f} \rVert_\infty = \lVert f \rVert_\infty$ for both
   continuous and discrete functions, and compactness of $\overline{f(\mathbb{R})}$ in a normed
   space (`AlmostAutomorphic.IsAlmostAutomorphic.isCompact_closure_range`).
4. **Vector-space and algebra closure**: pointwise closure under addition, negation, subtraction,
   scalar multiplication, and normed-ring multiplication, together with canonical `ℝ →ᵇ E` and
   `ℤ →ᵇ E` bounded continuous representatives (`toBCF`).

## Main declarations

* `AlmostAutomorphic.IsAlmostAutomorphic`, `AlmostAutomorphic.IsCompactAlmostAutomorphic`,
  `AlmostAutomorphic.IsBochnerAlmostPeriodic`, `AlmostAutomorphic.IsDiscreteAlmostAutomorphic`,
  `AlmostAutomorphic.IsDiscreteAlmostPeriodic`, `AlmostAutomorphic.IsParamAlmostAutomorphic`,
  `AlmostAutomorphic.IsParamCompactAlmostAutomorphic`.
* `AlmostAutomorphic.isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous`.
* `AlmostAutomorphic.IsAlmostAutomorphic.isBounded_range`,
  `AlmostAutomorphic.IsAlmostAutomorphic.isCompact_closure_range`,
  `AlmostAutomorphic.IsDiscreteAlmostAutomorphic.isBounded_range`,
  `AlmostAutomorphic.iSup_norm_eq_of_twoSided_tendsto`.
* `AlmostAutomorphic.IsAlmostAutomorphic.toBCF`,
  `AlmostAutomorphic.IsDiscreteAlmostAutomorphic.toBCF`, and pointwise closure theorems (`add`,
  `neg`, `sub`, `smul`, `mul`) for all five continuous and discrete classes.

## References

* Alan Chávez, Lenin Quiñones Huatangari, *Vector valued piecewise continuous almost automorphic
  functions and some consequences*, arXiv:2406.08088 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace AlmostAutomorphic

/-! ### Core Predicates and Inclusions -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous map `f : ℝ → E` is **almost automorphic** (`AA(ℝ; E)`) if every real shift
sequence admits a subsequence along which `f(t + sₙ)` converges pointwise to some `f̃(t)` and
`f̃(t - sₙ)` converges pointwise back to `f(t)`. -/
def IsAlmostAutomorphic (f : ℝ → E) : Prop :=
  Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ ftilde : ℝ → E, ∀ t : ℝ,
      Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
      Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t))

/-- Definitional unfolding of `AlmostAutomorphic.IsAlmostAutomorphic`. -/
theorem isAlmostAutomorphic_def (f : ℝ → E) :
    IsAlmostAutomorphic f = (Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E, ∀ t : ℝ,
        Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
        Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t))) := by rfl

/-- Characterization of `AlmostAutomorphic.IsAlmostAutomorphic`. -/
theorem isAlmostAutomorphic_iff {f : ℝ → E} :
    IsAlmostAutomorphic f ↔ Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E, ∀ t : ℝ,
        Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
        Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t)) := by rfl

/-- A continuous map `f : ℝ → E` is **compact almost automorphic** (`KAA(ℝ; E)`) if the two-way
shift convergence holds uniformly on every compact subset of `ℝ`. -/
def IsCompactAlmostAutomorphic (f : ℝ → E) : Prop :=
  Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ ftilde : ℝ → E, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n t ↦ f (t + s' (φ n))) ftilde atTop K ∧
      TendstoUniformlyOn (fun n t ↦ ftilde (t - s' (φ n))) f atTop K

/-- Definitional unfolding of `AlmostAutomorphic.IsCompactAlmostAutomorphic`. -/
theorem isCompactAlmostAutomorphic_def (f : ℝ → E) :
    IsCompactAlmostAutomorphic f = (Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E, ∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn (fun n t ↦ f (t + s' (φ n))) ftilde atTop K ∧
        TendstoUniformlyOn (fun n t ↦ ftilde (t - s' (φ n))) f atTop K) := by rfl

/-- Characterization of `AlmostAutomorphic.IsCompactAlmostAutomorphic`. -/
theorem isCompactAlmostAutomorphic_iff {f : ℝ → E} :
    IsCompactAlmostAutomorphic f ↔ Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E, ∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn (fun n t ↦ f (t + s' (φ n))) ftilde atTop K ∧
        TendstoUniformlyOn (fun n t ↦ ftilde (t - s' (φ n))) f atTop K := by rfl

/-- A continuous map `f : ℝ → E` is **Bochner almost periodic** (`AP(ℝ; E)`) if every real shift
sequence admits a subsequence along which `t ↦ f(t + sₙ)` converges uniformly on `ℝ`. -/
def IsBochnerAlmostPeriodic (f : ℝ → E) : Prop :=
  Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ ftilde : ℝ → E, TendstoUniformly (fun n t ↦ f (t + s' (φ n))) ftilde atTop

/-- Definitional unfolding of `AlmostAutomorphic.IsBochnerAlmostPeriodic`. -/
theorem isBochnerAlmostPeriodic_def (f : ℝ → E) :
    IsBochnerAlmostPeriodic f = (Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E, TendstoUniformly (fun n t ↦ f (t + s' (φ n))) ftilde atTop) := by rfl

/-- Characterization of `AlmostAutomorphic.IsBochnerAlmostPeriodic`. -/
theorem isBochnerAlmostPeriodic_iff {f : ℝ → E} :
    IsBochnerAlmostPeriodic f ↔ Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E, TendstoUniformly (fun n t ↦ f (t + s' (φ n))) ftilde atTop := by rfl

/-- A sequence `x : ℤ → E` is **discrete almost automorphic** (`AA(ℤ, E)`) if every integer shift
sequence admits a subsequence with two-way pointwise limits `x(k + sₙ) → x̃(k)` and
`x̃(k - sₙ) → x(k)`. -/
def IsDiscreteAlmostAutomorphic (x : ℤ → E) : Prop :=
  ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ xtilde : ℤ → E, ∀ k : ℤ,
      Tendsto (fun n ↦ x (k + s' (φ n))) atTop (𝓝 (xtilde k)) ∧
      Tendsto (fun n ↦ xtilde (k - s' (φ n))) atTop (𝓝 (x k))

/-- Definitional unfolding of `AlmostAutomorphic.IsDiscreteAlmostAutomorphic`. -/
theorem isDiscreteAlmostAutomorphic_def (x : ℤ → E) :
    IsDiscreteAlmostAutomorphic x = (∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xtilde : ℤ → E, ∀ k : ℤ,
        Tendsto (fun n ↦ x (k + s' (φ n))) atTop (𝓝 (xtilde k)) ∧
        Tendsto (fun n ↦ xtilde (k - s' (φ n))) atTop (𝓝 (x k))) := by rfl

/-- Characterization of `AlmostAutomorphic.IsDiscreteAlmostAutomorphic`. -/
theorem isDiscreteAlmostAutomorphic_iff {x : ℤ → E} :
    IsDiscreteAlmostAutomorphic x ↔ ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xtilde : ℤ → E, ∀ k : ℤ,
        Tendsto (fun n ↦ x (k + s' (φ n))) atTop (𝓝 (xtilde k)) ∧
        Tendsto (fun n ↦ xtilde (k - s' (φ n))) atTop (𝓝 (x k)) := by rfl

/-- A sequence `x : ℤ → E` is **discrete almost periodic** (`AP(ℤ, E)`) if every integer shift
sequence admits a subsequence along which `k ↦ x(k + sₙ)` converges uniformly on `ℤ`. -/
def IsDiscreteAlmostPeriodic (x : ℤ → E) : Prop :=
  ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ xtilde : ℤ → E, TendstoUniformly (fun n k ↦ x (k + s' (φ n))) xtilde atTop

/-- Definitional unfolding of `AlmostAutomorphic.IsDiscreteAlmostPeriodic`. -/
theorem isDiscreteAlmostPeriodic_def (x : ℤ → E) :
    IsDiscreteAlmostPeriodic x = (∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xtilde : ℤ → E, TendstoUniformly (fun n k ↦ x (k + s' (φ n))) xtilde atTop) := by rfl

/-- Characterization of `AlmostAutomorphic.IsDiscreteAlmostPeriodic`. -/
theorem isDiscreteAlmostPeriodic_iff {x : ℤ → E} :
    IsDiscreteAlmostPeriodic x ↔ ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xtilde : ℤ → E, TendstoUniformly (fun n k ↦ x (k + s' (φ n))) xtilde atTop := by rfl

/-- Continuous map `f : ℝ → X → Y` is **almost automorphic on bounded subsets** if it is jointly
continuous and bounded on `ℝ × B` for every bounded `B ⊆ X`, and the two-way pointwise-in-`t`
almost automorphic limits hold uniformly for `x ∈ B`. -/
def IsParamAlmostAutomorphic {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : ℝ → X → Y) : Prop :=
  Continuous (Function.uncurry f) ∧
    (∀ B : Set X, Bornology.IsBounded B → ∃ M : ℝ, ∀ t : ℝ, ∀ x ∈ B, ‖f t x‖ ≤ M) ∧
    ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → X → Y, ∀ t : ℝ,
        TendstoUniformlyOn (fun n x ↦ f (t + s' (φ n)) x) (ftilde t) atTop B ∧
        TendstoUniformlyOn (fun n x ↦ ftilde (t - s' (φ n)) x) (f t) atTop B

/-- Definitional unfolding of `AlmostAutomorphic.IsParamAlmostAutomorphic`. -/
theorem isParamAlmostAutomorphic_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : ℝ → X → Y) :
    IsParamAlmostAutomorphic f = (Continuous (Function.uncurry f) ∧
      (∀ B : Set X, Bornology.IsBounded B → ∃ M : ℝ, ∀ t : ℝ, ∀ x ∈ B, ‖f t x‖ ≤ M) ∧
      ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ ftilde : ℝ → X → Y, ∀ t : ℝ,
          TendstoUniformlyOn (fun n x ↦ f (t + s' (φ n)) x) (ftilde t) atTop B ∧
          TendstoUniformlyOn (fun n x ↦ ftilde (t - s' (φ n)) x) (f t) atTop B) := by rfl

/-- Characterization of `AlmostAutomorphic.IsParamAlmostAutomorphic`. -/
theorem isParamAlmostAutomorphic_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {f : ℝ → X → Y} :
    IsParamAlmostAutomorphic f ↔ Continuous (Function.uncurry f) ∧
      (∀ B : Set X, Bornology.IsBounded B → ∃ M : ℝ, ∀ t : ℝ, ∀ x ∈ B, ‖f t x‖ ≤ M) ∧
      ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ ftilde : ℝ → X → Y, ∀ t : ℝ,
          TendstoUniformlyOn (fun n x ↦ f (t + s' (φ n)) x) (ftilde t) atTop B ∧
          TendstoUniformlyOn (fun n x ↦ ftilde (t - s' (φ n)) x) (f t) atTop B := by rfl

/-- Continuous map `f : ℝ → X → Y` is **compact almost automorphic on bounded subsets** if the
two-way shift convergence holds uniformly for `(t, x) ∈ K × B` on every compact `K ⊆ ℝ` and bounded
`B ⊆ X`. -/
def IsParamCompactAlmostAutomorphic {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : ℝ → X → Y) : Prop :=
  Continuous (Function.uncurry f) ∧
    (∀ B : Set X, Bornology.IsBounded B → ∃ M : ℝ, ∀ t : ℝ, ∀ x ∈ B, ‖f t x‖ ≤ M) ∧
    ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → X → Y, ∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn (fun n (p : ℝ × X) ↦ f (p.1 + s' (φ n)) p.2)
          (Function.uncurry ftilde) atTop (K ×ˢ B) ∧
        TendstoUniformlyOn (fun n (p : ℝ × X) ↦ ftilde (p.1 - s' (φ n)) p.2)
          (Function.uncurry f) atTop (K ×ˢ B)

/-- Definitional unfolding of `AlmostAutomorphic.IsParamCompactAlmostAutomorphic`. -/
theorem isParamCompactAlmostAutomorphic_def {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (f : ℝ → X → Y) :
    IsParamCompactAlmostAutomorphic f = (Continuous (Function.uncurry f) ∧
      (∀ B : Set X, Bornology.IsBounded B → ∃ M : ℝ, ∀ t : ℝ, ∀ x ∈ B, ‖f t x‖ ≤ M) ∧
      ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ ftilde : ℝ → X → Y, ∀ K : Set ℝ, IsCompact K →
          TendstoUniformlyOn (fun n (p : ℝ × X) ↦ f (p.1 + s' (φ n)) p.2)
            (Function.uncurry ftilde) atTop (K ×ˢ B) ∧
          TendstoUniformlyOn (fun n (p : ℝ × X) ↦ ftilde (p.1 - s' (φ n)) p.2)
            (Function.uncurry f) atTop (K ×ˢ B)) := by rfl

/-- Characterization of `AlmostAutomorphic.IsParamCompactAlmostAutomorphic`. -/
theorem isParamCompactAlmostAutomorphic_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y} :
    IsParamCompactAlmostAutomorphic f ↔ Continuous (Function.uncurry f) ∧
      (∀ B : Set X, Bornology.IsBounded B → ∃ M : ℝ, ∀ t : ℝ, ∀ x ∈ B, ‖f t x‖ ≤ M) ∧
      ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ ftilde : ℝ → X → Y, ∀ K : Set ℝ, IsCompact K →
          TendstoUniformlyOn (fun n (p : ℝ × X) ↦ f (p.1 + s' (φ n)) p.2)
            (Function.uncurry ftilde) atTop (K ×ˢ B) ∧
          TendstoUniformlyOn (fun n (p : ℝ × X) ↦ ftilde (p.1 - s' (φ n)) p.2)
            (Function.uncurry f) atTop (K ×ˢ B) := by rfl

/-- Every constant function `ℝ → E` is Bochner almost periodic. -/
theorem isBochnerAlmostPeriodic_const (c : E) :
    IsBochnerAlmostPeriodic (fun _ : ℝ ↦ c) := by
  refine ⟨continuous_const, fun _ ↦ ⟨id, strictMono_id, fun _ ↦ c, ?_⟩⟩
  exact Metric.tendstoUniformly_iff.mpr fun _ hε ↦ Filter.Eventually.of_forall fun _ _ ↦ by
    simpa using hε

/-- Every constant function `ℝ → E` is compact almost automorphic. -/
theorem isCompactAlmostAutomorphic_const (c : E) :
    IsCompactAlmostAutomorphic (fun _ : ℝ ↦ c) := by
  refine ⟨continuous_const, fun _ ↦ ⟨id, strictMono_id, fun _ ↦ c, fun K _ ↦ ?_⟩⟩
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
    Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε,
    Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
    Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩

/-- Every constant function `ℝ → E` is almost automorphic. -/
theorem isAlmostAutomorphic_const (c : E) :
    IsAlmostAutomorphic (fun _ : ℝ ↦ c) := by
  refine ⟨continuous_const, fun _ ↦ ⟨id, strictMono_id, fun _ ↦ c, fun _ ↦ ?_⟩⟩
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Every constant sequence `ℤ → E` is discrete almost periodic. -/
theorem isDiscreteAlmostPeriodic_const (c : E) :
    IsDiscreteAlmostPeriodic (fun _ : ℤ ↦ c) := fun _ ↦
  ⟨id, strictMono_id, fun _ ↦ c, Metric.tendstoUniformly_iff.mpr fun _ hε ↦
    Filter.Eventually.of_forall fun _ _ ↦ by simpa using hε⟩

/-- Every constant sequence `ℤ → E` is discrete almost automorphic. -/
theorem isDiscreteAlmostAutomorphic_const (c : E) :
    IsDiscreteAlmostAutomorphic (fun _ : ℤ ↦ c) := fun _ ↦
  ⟨id, strictMono_id, fun _ ↦ c, fun _ ↦ ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩

/-- Two-sided uniform characterization of Bochner almost periodicity: uniform convergence of
`f(t + sₙ) → f̃(t)` on `ℝ` automatically yields uniform convergence `f̃(t - sₙ) → f(t)` on `ℝ`. -/
theorem isBochnerAlmostPeriodic_iff_twoSided {f : ℝ → E} :
    IsBochnerAlmostPeriodic f ↔ Continuous f ∧ ∀ s' : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : ℝ → E,
        TendstoUniformly (fun n t ↦ f (t + s' (φ n))) ftilde atTop ∧
        TendstoUniformly (fun n t ↦ ftilde (t - s' (φ n))) f atTop := by
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun s' ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun s' ↦ ?_⟩⟩
  · obtain ⟨φ, hφ, ftilde, hunif⟩ := h s'
    refine ⟨φ, hφ, ftilde, hunif, ?_⟩
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with n hn t
    simpa [dist_comm, sub_add_cancel] using hn (t - s' (φ n))
  · obtain ⟨φ, hφ, ftilde, h1, _⟩ := h s'
    exact ⟨φ, hφ, ftilde, h1⟩

/-- Every Bochner almost periodic function is compact almost automorphic. -/
theorem IsBochnerAlmostPeriodic.isCompactAlmostAutomorphic {f : ℝ → E}
    (hf : IsBochnerAlmostPeriodic f) : IsCompactAlmostAutomorphic f := by
  obtain ⟨hc, h⟩ := isBochnerAlmostPeriodic_iff_twoSided.mp hf
  refine ⟨hc, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1, h2⟩ := h s'
  exact ⟨φ, hφ, ftilde, fun K _ ↦ ⟨h1.tendstoUniformlyOn, h2.tendstoUniformlyOn⟩⟩

/-- Every compact almost automorphic function is almost automorphic. -/
theorem IsCompactAlmostAutomorphic.isAlmostAutomorphic {f : ℝ → E}
    (hf : IsCompactAlmostAutomorphic f) : IsAlmostAutomorphic f := by
  obtain ⟨hc, h⟩ := hf
  refine ⟨hc, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hK⟩ := h s'
  refine ⟨φ, hφ, ftilde, fun t ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hK {t} isCompact_singleton
  exact ⟨(h1.tendsto_at (mem_singleton t)), (h2.tendsto_at (mem_singleton t))⟩

/-- Every Bochner almost periodic function is almost automorphic. -/
theorem IsBochnerAlmostPeriodic.isAlmostAutomorphic {f : ℝ → E}
    (hf : IsBochnerAlmostPeriodic f) : IsAlmostAutomorphic f :=
  hf.isCompactAlmostAutomorphic.isAlmostAutomorphic

/-- Every discrete almost periodic sequence is discrete almost automorphic. -/
theorem IsDiscreteAlmostPeriodic.isDiscreteAlmostAutomorphic {x : ℤ → E}
    (hx : IsDiscreteAlmostPeriodic x) : IsDiscreteAlmostAutomorphic x := by
  intro s'
  obtain ⟨φ, hφ, xtilde, hunif⟩ := hx s'
  refine ⟨φ, hφ, xtilde, fun k ↦ ⟨hunif.tendsto_at k, ?_⟩⟩
  rw [Metric.tendstoUniformly_iff] at hunif
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif ε hε] with n hn
  simpa [dist_comm, sub_add_cancel] using hn (k - s' (φ n))

/-- Restricting a continuous almost automorphic function to `ℤ` yields a discrete almost
automorphic sequence. -/
theorem IsAlmostAutomorphic.restrict_int {f : ℝ → E} (hf : IsAlmostAutomorphic f) :
    IsDiscreteAlmostAutomorphic (fun k : ℤ ↦ f k) := by
  intro s'
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf.2 (fun n ↦ (s' n : ℝ))
  refine ⟨φ, hφ, fun k : ℤ ↦ ftilde k, fun k ↦ ?_⟩
  simpa only [Int.cast_add, Int.cast_sub] using hlim (k : ℝ)

/-- Restricting a Bochner almost periodic function to `ℤ` yields a discrete almost periodic
sequence. -/
theorem IsBochnerAlmostPeriodic.restrict_int {f : ℝ → E} (hf : IsBochnerAlmostPeriodic f) :
    IsDiscreteAlmostPeriodic (fun k : ℤ ↦ f k) := by
  intro s'
  obtain ⟨φ, hφ, ftilde, hunif⟩ := hf.2 (fun n ↦ (s' n : ℝ))
  refine ⟨φ, hφ, fun k : ℤ ↦ ftilde k, ?_⟩
  rw [Metric.tendstoUniformly_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn k
  simpa only [Int.cast_add] using hn (k : ℝ)

/-- Every compact almost automorphic map on bounded sets is almost automorphic on bounded sets. -/
theorem IsParamCompactAlmostAutomorphic.isParamAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y}
    (hf : IsParamCompactAlmostAutomorphic f) : IsParamAlmostAutomorphic f := by
  refine ⟨hf.1, hf.2.1, fun B hB s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hK⟩ := hf.2.2 B hB s'
  refine ⟨φ, hφ, ftilde, fun t ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hK {t} isCompact_singleton
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [h1 ε hε] with n hn x hx
    exact hn (t, x) ⟨mem_singleton t, hx⟩
  · filter_upwards [h2 ε hε] with n hn x hx
    exact hn (t, x) ⟨mem_singleton t, hx⟩

end Predicates

/-! ### Es-Sebbar Compactness Characterization (`KAA = AA ∩ UC`) -/

section CompactnessChar

variable {E : Type*} [NormedAddCommGroup E]

/-- Every compact almost automorphic function is uniformly continuous on `ℝ`. -/
theorem IsCompactAlmostAutomorphic.uniformContinuous {f : ℝ → E}
    (hf : IsCompactAlmostAutomorphic f) : UniformContinuous f := by
  by_contra hnot
  rw [Metric.uniformContinuous_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hpair⟩ := hnot
  choose u v huv hdist using fun n : ℕ ↦ hpair (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨φ, hφ, ftilde, hK⟩ := hf.2 u
  obtain ⟨hunif1, _⟩ := hK (Icc (-1 : ℝ) 1) isCompact_Icc
  have hcont_seq : ∀ n : ℕ, ContinuousOn (fun t : ℝ ↦ f (t + u (φ n))) (Icc (-1 : ℝ) 1) :=
    fun n ↦ (hf.1.comp (continuous_id.add continuous_const)).continuousOn
  have hft_cont : ContinuousOn ftilde (Icc (-1 : ℝ) 1) :=
    hunif1.continuousOn (Filter.Eventually.of_forall hcont_seq).frequently
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hh_tend : Tendsto (fun n ↦ v (φ n) - u (φ n)) atTop (𝓝 (0 : ℝ)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (N : ℝ) ≤ φ n := by
      exact_mod_cast hn.trans (hφ.id_le n)
    have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hlt := lt_trans (huv (φ n)) (hinv.trans_lt hN)
    simpa [Real.dist_eq, abs_sub_comm] using hlt
  have hft_lim : Tendsto (fun n ↦ ftilde (v (φ n) - u (φ n))) atTop (𝓝 (ftilde 0)) := by
    have hc0 : ContinuousWithinAt ftilde (Icc (-1 : ℝ) 1) 0 := hft_cont 0 h0_mem
    refine hc0.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hh_tend, ?_⟩)
    filter_upwards [Metric.tendsto_nhds.mp hh_tend 1 one_pos] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact abs_le.mp hn.le
  have hfu_lim : Tendsto (fun n ↦ f (u (φ n))) atTop (𝓝 (ftilde 0)) := by
    simpa using hunif1.tendsto_at h0_mem
  rw [Metric.tendstoUniformlyOn_iff] at hunif1
  rw [Metric.tendsto_nhds] at hft_lim hfu_lim
  have hev_mem : ∀ᶠ n in atTop, v (φ n) - u (φ n) ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hh_tend 1 one_pos] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact abs_le.mp hn.le
  have hev : ∃ n : ℕ,
      dist (ftilde 0) (f (u (φ n))) < ε / 3 ∧
      dist (ftilde (v (φ n) - u (φ n))) (ftilde 0) < ε / 3 ∧
      dist (ftilde (v (φ n) - u (φ n))) (f (v (φ n))) < ε / 3 := by
    have h3 : 0 < ε / 3 := by positivity
    obtain ⟨n, hn1, hn2, hn3, hmem⟩ :=
      ((hfu_lim (ε / 3) h3).and ((hft_lim (ε / 3) h3).and
        ((hunif1 (ε / 3) h3).and hev_mem))).exists
    refine ⟨n, ?_, hn2, ?_⟩
    · simpa [dist_comm] using hn1
    · have hsub := hn3 (v (φ n) - u (φ n)) hmem
      simpa [sub_add_cancel] using hsub
  obtain ⟨n, h1, h2, h3⟩ := hev
  have hlt : dist (f (u (φ n))) (f (v (φ n))) < ε := by
    calc dist (f (u (φ n))) (f (v (φ n)))
        ≤ dist (f (u (φ n))) (ftilde 0) + dist (ftilde 0) (f (v (φ n))) := dist_triangle _ _ _
      _ ≤ dist (f (u (φ n))) (ftilde 0) +
          (dist (ftilde 0) (ftilde (v (φ n) - u (φ n))) +
           dist (ftilde (v (φ n) - u (φ n))) (f (v (φ n)))) := by
            gcongr
            exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by
            rw [dist_comm (f (u (φ n))) (ftilde 0), dist_comm (ftilde 0) (ftilde _)]
            linarith
      _ = ε := by ring
  exact not_lt_of_ge (hdist (φ n)) hlt

/-- **Es-Sebbar compactness characterization**: a function `f : ℝ → E` is compact almost
automorphic if and only if it is almost automorphic and uniformly continuous. -/
theorem isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous {f : ℝ → E} :
    IsCompactAlmostAutomorphic f ↔ IsAlmostAutomorphic f ∧ UniformContinuous f := by
  refine ⟨fun hf ↦ ⟨hf.isAlmostAutomorphic, hf.uniformContinuous⟩, fun ⟨haa, huc⟩ ↦ ?_⟩
  refine ⟨haa.1, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hlim⟩ := haa.2 s'
  refine ⟨φ, hφ, ftilde, fun K hK ↦ ?_⟩
  have huc_f := Metric.uniformContinuous_iff.mp huc
  have huc_ft : UniformContinuous ftilde := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := huc_f (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun u v huv ↦ ?_⟩
    have hle : ∀ n : ℕ, dist (f (u + s' (φ n))) (f (v + s' (φ n))) ≤ ε / 2 := fun n ↦
      (hδf (by simpa [Real.dist_eq] using huv)).le
    have htend : Tendsto (fun n ↦ dist (f (u + s' (φ n))) (f (v + s' (φ n)))) atTop
        (𝓝 (dist (ftilde u) (ftilde v))) :=
      (hlim u).1.dist (hlim v).1
    exact (le_of_tendsto htend (Filter.Eventually.of_forall hle)).trans_lt (half_lt_self hε)
  have huc_ft' := Metric.uniformContinuous_iff.mp huc_ft
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  constructor <;> intro ε hε
  · obtain ⟨δ, hδ, hδf⟩ := huc_f (ε / 3) (by positivity)
    obtain ⟨δ', hδ', hδft⟩ := huc_ft' (ε / 3) (by positivity)
    let r : ℝ := min δ δ'
    have hr : 0 < r := lt_min hδ hδ'
    obtain ⟨S, hcov⟩ := hK.elim_finite_subcover (fun c : ℝ ↦ Metric.ball c r)
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
    classical
    have hev : ∀ᶠ n in atTop, ∀ c ∈ S, dist (ftilde c) (f (c + s' (φ n))) < ε / 3 := by
      rw [Finset.eventually_all]
      intro c _
      exact Metric.tendsto_nhds.mp (hlim c).1 (ε / 3) (by positivity) |>.mono fun n hn ↦ by
        simpa [dist_comm] using hn
    filter_upwards [hev] with n hn t ht
    obtain ⟨c, hcS, htc⟩ := mem_iUnion₂.mp (hcov ht)
    have htc' : dist t c < r := by simpa [Metric.mem_ball] using htc
    have h1 : dist (ftilde t) (ftilde c) < ε / 3 := hδft (htc'.trans_le (min_le_right _ _))
    have h2 : dist (ftilde c) (f (c + s' (φ n))) < ε / 3 := hn c hcS
    have h3 : dist (f (c + s' (φ n))) (f (t + s' (φ n))) < ε / 3 := by
      refine hδf ?_
      rw [dist_comm] at htc'
      simpa [Real.dist_eq] using htc'.trans_le (min_le_left _ _)
    calc dist (ftilde t) (f (t + s' (φ n)))
        ≤ dist (ftilde t) (ftilde c) + dist (ftilde c) (f (t + s' (φ n))) := dist_triangle _ _ _
      _ ≤ dist (ftilde t) (ftilde c) +
          (dist (ftilde c) (f (c + s' (φ n))) +
           dist (f (c + s' (φ n))) (f (t + s' (φ n)))) := by
            gcongr
            exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  · obtain ⟨δ, hδ, hδf⟩ := huc_f (ε / 3) (by positivity)
    obtain ⟨δ', hδ', hδft⟩ := huc_ft' (ε / 3) (by positivity)
    let r : ℝ := min δ δ'
    have hr : 0 < r := lt_min hδ hδ'
    obtain ⟨S, hcov⟩ := hK.elim_finite_subcover (fun c : ℝ ↦ Metric.ball c r)
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
    classical
    have hev : ∀ᶠ n in atTop, ∀ c ∈ S, dist (f c) (ftilde (c - s' (φ n))) < ε / 3 := by
      rw [Finset.eventually_all]
      intro c _
      exact Metric.tendsto_nhds.mp (hlim c).2 (ε / 3) (by positivity) |>.mono fun n hn ↦ by
        simpa [dist_comm] using hn
    filter_upwards [hev] with n hn t ht
    obtain ⟨c, hcS, htc⟩ := mem_iUnion₂.mp (hcov ht)
    have htc' : dist t c < r := by simpa [Metric.mem_ball] using htc
    have h1 : dist (f t) (f c) < ε / 3 := hδf (htc'.trans_le (min_le_left _ _))
    have h2 : dist (f c) (ftilde (c - s' (φ n))) < ε / 3 := hn c hcS
    have h3 : dist (ftilde (c - s' (φ n))) (ftilde (t - s' (φ n))) < ε / 3 := by
      refine hδft ?_
      rw [dist_comm] at htc'
      simpa [Real.dist_eq] using htc'.trans_le (min_le_right _ _)
    calc dist (f t) (ftilde (t - s' (φ n)))
        ≤ dist (f t) (f c) + dist (f c) (ftilde (t - s' (φ n))) := dist_triangle _ _ _
      _ ≤ dist (f t) (f c) +
          (dist (f c) (ftilde (c - s' (φ n))) +
           dist (ftilde (c - s' (φ n))) (ftilde (t - s' (φ n)))) := by
            gcongr
            exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

end CompactnessChar

/-! ### Boundedness, Norm Invariance, and Range Compactness -/

section BoundedAndCompactRange

variable {E : Type*} [NormedAddCommGroup E]

/-- Every almost automorphic function has bounded range in `E`. -/
theorem IsAlmostAutomorphic.isBounded_range {f : ℝ → E} (hf : IsAlmostAutomorphic f) :
    Bornology.IsBounded (range f) := by
  by_contra hnot
  rw [isBounded_iff_forall_norm_le] at hnot
  push Not at hnot
  choose s' hs' using fun n : ℕ ↦ hnot (n : ℝ)
  have hnorm : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) < ‖f t‖ := fun n ↦ by
    obtain ⟨⟨t, ht⟩, hy⟩ := hs' n
    exact ⟨t, ht ▸ hy⟩
  choose σ hσ using hnorm
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf.2 σ
  have htend : Tendsto (fun n ↦ ‖f (σ (φ n))‖) atTop (𝓝 ‖ftilde 0‖) := by
    simpa using (hlim 0).1.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend 1 one_pos).exists_forall_of_atTop
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (‖ftilde 0‖ + 1))
  have hm_ge_N : N ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have h1 : ‖f (σ (φ m))‖ < ‖ftilde 0‖ + 1 := by
    have hd := hN m hm_ge_N
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have h2 : (m : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hφ.id_le m
  have h3 : (φ m : ℝ) < ‖f (σ (φ m))‖ := hσ (φ m)
  have h4 : ‖ftilde 0‖ + 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  linarith

/-- Every discrete almost automorphic sequence has bounded range in `E`. -/
theorem IsDiscreteAlmostAutomorphic.isBounded_range {x : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) : Bornology.IsBounded (range x) := by
  by_contra hnot
  rw [isBounded_iff_forall_norm_le] at hnot
  push Not at hnot
  have hnorm : ∀ n : ℕ, ∃ k : ℤ, (n : ℝ) < ‖x k‖ := fun n ↦ by
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ := hnot (n : ℝ)
    exact ⟨k, hy⟩
  choose σ hσ using hnorm
  obtain ⟨φ, hφ, xtilde, hlim⟩ := hx σ
  have htend : Tendsto (fun n ↦ ‖x (σ (φ n))‖) atTop (𝓝 ‖xtilde 0‖) := by
    simpa using (hlim 0).1.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend 1 one_pos).exists_forall_of_atTop
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (‖xtilde 0‖ + 1))
  have hm_ge_N : N ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have h1 : ‖x (σ (φ m))‖ < ‖xtilde 0‖ + 1 := by
    have hd := hN m hm_ge_N
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have h2 : (m : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hφ.id_le m
  have h3 : (φ m : ℝ) < ‖x (σ (φ m))‖ := hσ (φ m)
  have h4 : ‖xtilde 0‖ + 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  linarith

/-- Every discrete almost automorphic sequence admits a strictly positive uniform norm bound. -/
theorem IsDiscreteAlmostAutomorphic.exists_norm_le {x : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℤ, ‖x n‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range
  refine ⟨max M 1, by positivity, fun n ↦ (hM _ ⟨n, rfl⟩).trans (le_max_left _ _)⟩

/-- Supremum-norm invariance for any limit function `ftilde` witnessing two-way pointwise limits
`f(t + sₙ) → ftilde t` and `ftilde(t - sₙ) → f t`. -/
theorem iSup_norm_eq_of_twoSided_tendsto {α : Type*} [AddCommGroup α] {f ftilde : α → E}
    {s : ℕ → α} (hf_bdd : BddAbove (range fun t ↦ ‖f t‖))
    (h1 : ∀ t : α, Tendsto (fun n ↦ f (t + s n)) atTop (𝓝 (ftilde t)))
    (h2 : ∀ t : α, Tendsto (fun n ↦ ftilde (t - s n)) atTop (𝓝 (f t))) :
    BddAbove (range fun t ↦ ‖ftilde t‖) ∧
      (⨆ t : α, ‖ftilde t‖) = (⨆ t : α, ‖f t‖) := by
  classical
  by_cases hne : IsEmpty α
  · have : IsEmpty α := hne
    rw [Set.range_eq_empty]
    exact ⟨bddAbove_empty, by simp only [Real.iSup_of_isEmpty]⟩
  rw [not_isEmpty_iff] at hne
  have hft_le : ∀ t : α, ‖ftilde t‖ ≤ ⨆ u : α, ‖f u‖ := fun t ↦
    le_of_tendsto (h1 t).norm (Filter.Eventually.of_forall fun n ↦
      le_ciSup hf_bdd (t + s n))
  have hft_bdd : BddAbove (range fun t ↦ ‖ftilde t‖) :=
    ⟨⨆ u : α, ‖f u‖, by rintro _ ⟨t, rfl⟩; exact hft_le t⟩
  have hf_le : ∀ t : α, ‖f t‖ ≤ ⨆ u : α, ‖ftilde u‖ := fun t ↦
    le_of_tendsto (h2 t).norm (Filter.Eventually.of_forall fun n ↦
      le_ciSup hft_bdd (t - s n))
  exact ⟨hft_bdd, le_antisymm (ciSup_le hft_le) (ciSup_le hf_le)⟩

/-- Every almost automorphic function `f : ℝ → E` has relatively compact range
(`IsCompact (closure (Set.range f))`). -/
theorem IsAlmostAutomorphic.isCompact_closure_range {f : ℝ → E}
    (hf : IsAlmostAutomorphic f) : IsCompact (closure (range f)) := by
  refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
  have hdist : ∀ n : ℕ, ∃ t : ℝ, dist (f t) (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨z, ⟨t, rfl⟩, hzt⟩ :=
      Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨t, by simpa [dist_comm] using hzt⟩
  choose s' hs' using hdist
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf.2 s'
  have hmem : ftilde 0 ∈ closure (range f) :=
    mem_closure_of_tendsto (by simpa using (hlim 0).1)
      (Filter.Eventually.of_forall fun n ↦ ⟨s' (φ n), rfl⟩)
  refine ⟨ftilde 0, hmem, φ, hφ, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
  have hf0 := Metric.tendsto_nhds.mp (by simpa using (hlim 0).1) (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop] at hf0
  obtain ⟨N₂, hN₂⟩ := hf0
  rw [Filter.eventually_atTop]
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : (N₁ : ℝ) ≤ φ n := by
    exact_mod_cast (le_max_left N₁ N₂ |>.trans hn).trans (hφ.id_le n)
  have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by gcongr
  have hd1 : dist (y (φ n)) (f (s' (φ n))) < ε / 2 := by
    rw [dist_comm]
    exact (hs' (φ n)).trans (hinv.trans_lt hN₁)
  have hd2 : dist (f (s' (φ n))) (ftilde 0) < ε / 2 :=
    hN₂ n ((le_max_right N₁ N₂).trans hn)
  change dist (y (φ n)) (ftilde 0) < ε
  exact (dist_triangle (y (φ n)) (f (s' (φ n))) (ftilde 0)).trans_lt (by linarith)

end BoundedAndCompactRange

/-! ### Bounded Continuous Representatives and Algebraic Closure -/

section AlgebraicClosure

section Representatives

variable {E : Type*} [NormedAddCommGroup E]

private lemma exists_dist_le_of_isAlmostAutomorphic {f : ℝ → E} (hf : IsAlmostAutomorphic f) :
    ∃ C : ℝ, ∀ x y : ℝ, dist (f x) (f y) ≤ C := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  refine ⟨2 * max M 0, fun x y ↦ (dist_le_norm_add_norm _ _).trans ?_⟩
  have hx := (hM _ ⟨x, rfl⟩).trans (le_max_left M 0)
  have hy := (hM _ ⟨y, rfl⟩).trans (le_max_left M 0)
  linarith

/-- Canonical bounded continuous function associated to an almost automorphic map `f : ℝ → E`. -/
noncomputable def IsAlmostAutomorphic.toBCF {f : ℝ → E} (hf : IsAlmostAutomorphic f) : ℝ →ᵇ E :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf.1⟩
    (Classical.choose (exists_dist_le_of_isAlmostAutomorphic hf))
    (Classical.choose_spec (exists_dist_le_of_isAlmostAutomorphic hf))

@[simp] theorem IsAlmostAutomorphic.toBCF_apply {f : ℝ → E} (hf : IsAlmostAutomorphic f)
    (t : ℝ) : hf.toBCF t = f t := by
  rw [IsAlmostAutomorphic.toBCF, BoundedContinuousFunction.mkOfBound_coe]
  rfl

/-- Canonical bounded continuous function associated to a discrete almost automorphic sequence
`x : ℤ → E`. -/
noncomputable def IsDiscreteAlmostAutomorphic.toBCF {x : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) : ℤ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x
    (Classical.choose hx.exists_norm_le)
    (Classical.choose_spec hx.exists_norm_le).2

@[simp] theorem IsDiscreteAlmostAutomorphic.toBCF_apply {x : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) (k : ℤ) : hx.toBCF k = x k := by
  rw [IsDiscreteAlmostAutomorphic.toBCF]
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete _ _ _) k

/-- Pointwise sum of two almost automorphic functions is almost automorphic. -/
theorem IsAlmostAutomorphic.add {f g : ℝ → E} (hf : IsAlmostAutomorphic f)
    (hg : IsAlmostAutomorphic g) : IsAlmostAutomorphic (f + g) := by
  refine ⟨hf.1.add hg.1, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ftilde + gtilde, fun t ↦ ⟨?_, ?_⟩⟩
  · simpa [Function.comp_def] using ((h1 t).1.comp hφ₂.tendsto_atTop).add (h2 t).1
  · simpa [Function.comp_def] using ((h1 t).2.comp hφ₂.tendsto_atTop).add (h2 t).2

/-- Negation of an almost automorphic function is almost automorphic. -/
theorem IsAlmostAutomorphic.neg {f : ℝ → E} (hf : IsAlmostAutomorphic f) :
    IsAlmostAutomorphic (-f) := by
  refine ⟨hf.1.neg, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1⟩ := hf.2 s'
  refine ⟨φ, hφ, -ftilde, fun t ↦ ⟨?_, ?_⟩⟩
  · simpa using (h1 t).1.neg
  · simpa using (h1 t).2.neg

/-- Difference of two almost automorphic functions is almost automorphic. -/
theorem IsAlmostAutomorphic.sub {f g : ℝ → E} (hf : IsAlmostAutomorphic f)
    (hg : IsAlmostAutomorphic g) : IsAlmostAutomorphic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise sum of two discrete almost automorphic sequences is discrete almost automorphic. -/
theorem IsDiscreteAlmostAutomorphic.add {x y : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) (hy : IsDiscreteAlmostAutomorphic y) :
    IsDiscreteAlmostAutomorphic (x + y) := by
  intro s'
  obtain ⟨φ₁, hφ₁, xtilde, h1⟩ := hx s'
  obtain ⟨φ₂, hφ₂, ytilde, h2⟩ := hy (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, xtilde + ytilde, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa [Function.comp_def] using ((h1 k).1.comp hφ₂.tendsto_atTop).add (h2 k).1
  · simpa [Function.comp_def] using ((h1 k).2.comp hφ₂.tendsto_atTop).add (h2 k).2

/-- Negation of a discrete almost automorphic sequence is discrete almost automorphic. -/
theorem IsDiscreteAlmostAutomorphic.neg {x : ℤ → E} (hx : IsDiscreteAlmostAutomorphic x) :
    IsDiscreteAlmostAutomorphic (-x) := fun s' ↦ by
  obtain ⟨φ, hφ, xtilde, h1⟩ := hx s'
  refine ⟨φ, hφ, -xtilde, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa using (h1 k).1.neg
  · simpa using (h1 k).2.neg

/-- Difference of two discrete almost automorphic sequences is discrete almost automorphic. -/
theorem IsDiscreteAlmostAutomorphic.sub {x y : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) (hy : IsDiscreteAlmostAutomorphic y) :
    IsDiscreteAlmostAutomorphic (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Pointwise sum of two Bochner almost periodic functions is Bochner almost periodic. -/
theorem IsBochnerAlmostPeriodic.add {f g : ℝ → E} (hf : IsBochnerAlmostPeriodic f)
    (hg : IsBochnerAlmostPeriodic g) : IsBochnerAlmostPeriodic (f + g) := by
  refine ⟨hf.1.add hg.1, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ftilde + gtilde, ?_⟩
  rw [Metric.tendstoUniformly_iff] at h1 h2 ⊢
  intro ε hε
  filter_upwards [hφ₂.tendsto_atTop.eventually (h1 (ε / 2) (half_pos hε)),
    h2 (ε / 2) (half_pos hε)] with n hn1 hn2 t
  calc dist (ftilde t + gtilde t) (f (t + s' (φ₁ (φ₂ n))) + g (t + s' (φ₁ (φ₂ n))))
      ≤ dist (ftilde t) (f (t + s' (φ₁ (φ₂ n)))) +
          dist (gtilde t) (g (t + s' (φ₁ (φ₂ n)))) := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn1 t) (hn2 t)
    _ = ε := add_halves ε

/-- Negation of a Bochner almost periodic function is Bochner almost periodic. -/
theorem IsBochnerAlmostPeriodic.neg {f : ℝ → E} (hf : IsBochnerAlmostPeriodic f) :
    IsBochnerAlmostPeriodic (-f) := by
  refine ⟨hf.1.neg, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1⟩ := hf.2 s'
  refine ⟨φ, hφ, -ftilde, ?_⟩
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with n hn t
  simpa [dist_neg_neg] using hn t

/-- Difference of two Bochner almost periodic functions is Bochner almost periodic. -/
theorem IsBochnerAlmostPeriodic.sub {f g : ℝ → E} (hf : IsBochnerAlmostPeriodic f)
    (hg : IsBochnerAlmostPeriodic g) : IsBochnerAlmostPeriodic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise sum of two compact almost automorphic functions is compact almost automorphic. -/
theorem IsCompactAlmostAutomorphic.add {f g : ℝ → E} (hf : IsCompactAlmostAutomorphic f)
    (hg : IsCompactAlmostAutomorphic g) : IsCompactAlmostAutomorphic (f + g) :=
  isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨hf.isAlmostAutomorphic.add hg.isAlmostAutomorphic,
      hf.uniformContinuous.add hg.uniformContinuous⟩

/-- Negation of a compact almost automorphic function is compact almost automorphic. -/
theorem IsCompactAlmostAutomorphic.neg {f : ℝ → E} (hf : IsCompactAlmostAutomorphic f) :
    IsCompactAlmostAutomorphic (-f) :=
  isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨hf.isAlmostAutomorphic.neg, uniformContinuous_neg.comp hf.uniformContinuous⟩

/-- Difference of two compact almost automorphic functions is compact almost automorphic. -/
theorem IsCompactAlmostAutomorphic.sub {f g : ℝ → E} (hf : IsCompactAlmostAutomorphic f)
    (hg : IsCompactAlmostAutomorphic g) : IsCompactAlmostAutomorphic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise sum of two discrete almost periodic sequences is discrete almost periodic. -/
theorem IsDiscreteAlmostPeriodic.add {x y : ℤ → E}
    (hx : IsDiscreteAlmostPeriodic x) (hy : IsDiscreteAlmostPeriodic y) :
    IsDiscreteAlmostPeriodic (x + y) := by
  intro s'
  obtain ⟨φ₁, hφ₁, xtilde, h1⟩ := hx s'
  obtain ⟨φ₂, hφ₂, ytilde, h2⟩ := hy (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, xtilde + ytilde, ?_⟩
  rw [Metric.tendstoUniformly_iff] at h1 h2 ⊢
  intro ε hε
  filter_upwards [hφ₂.tendsto_atTop.eventually (h1 (ε / 2) (half_pos hε)),
    h2 (ε / 2) (half_pos hε)] with n hn1 hn2 k
  calc dist (xtilde k + ytilde k) (x (k + s' (φ₁ (φ₂ n))) + y (k + s' (φ₁ (φ₂ n))))
      ≤ dist (xtilde k) (x (k + s' (φ₁ (φ₂ n)))) +
          dist (ytilde k) (y (k + s' (φ₁ (φ₂ n)))) := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn1 k) (hn2 k)
    _ = ε := add_halves ε

/-- Negation of a discrete almost periodic sequence is discrete almost periodic. -/
theorem IsDiscreteAlmostPeriodic.neg {x : ℤ → E} (hx : IsDiscreteAlmostPeriodic x) :
    IsDiscreteAlmostPeriodic (-x) := fun s' ↦ by
  obtain ⟨φ, hφ, xtilde, h1⟩ := hx s'
  refine ⟨φ, hφ, -xtilde, ?_⟩
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with n hn k
  simpa [dist_neg_neg] using hn k

/-- Difference of two discrete almost periodic sequences is discrete almost periodic. -/
theorem IsDiscreteAlmostPeriodic.sub {x y : ℤ → E}
    (hx : IsDiscreteAlmostPeriodic x) (hy : IsDiscreteAlmostPeriodic y) :
    IsDiscreteAlmostPeriodic (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end Representatives

section ScalarMul

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Scalar multiple of an almost automorphic function is almost automorphic. -/
theorem IsAlmostAutomorphic.smul (c : 𝕜) {f : ℝ → E} (hf : IsAlmostAutomorphic f) :
    IsAlmostAutomorphic (c • f) := by
  refine ⟨hf.1.const_smul c, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1⟩ := hf.2 s'
  refine ⟨φ, hφ, c • ftilde, fun t ↦ ⟨?_, ?_⟩⟩
  · simpa using (h1 t).1.const_smul c
  · simpa using (h1 t).2.const_smul c

/-- Scalar multiple of a compact almost automorphic function is compact almost automorphic. -/
theorem IsCompactAlmostAutomorphic.smul (c : 𝕜) {f : ℝ → E}
    (hf : IsCompactAlmostAutomorphic f) : IsCompactAlmostAutomorphic (c • f) :=
  isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨hf.isAlmostAutomorphic.smul c, hf.uniformContinuous.const_smul c⟩

/-- Scalar multiple of a Bochner almost periodic function is Bochner almost periodic. -/
theorem IsBochnerAlmostPeriodic.smul (c : 𝕜) {f : ℝ → E} (hf : IsBochnerAlmostPeriodic f) :
    IsBochnerAlmostPeriodic (c • f) := by
  refine ⟨hf.1.const_smul c, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1⟩ := hf.2 s'
  refine ⟨φ, hφ, c • ftilde, ?_⟩
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  by_cases hc : ‖c‖ = 0
  · rw [norm_eq_zero] at hc
    filter_upwards with n t
    simpa [hc] using hε
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    filter_upwards [h1 (ε / ‖c‖) (div_pos hε hc_pos)] with n hn t
    simpa [dist_eq_norm, ← smul_sub, norm_smul, lt_div_iff₀' hc_pos] using hn t

/-- Scalar multiple of a discrete almost automorphic sequence is discrete almost automorphic. -/
theorem IsDiscreteAlmostAutomorphic.smul (c : 𝕜) {x : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) : IsDiscreteAlmostAutomorphic (c • x) := fun s' ↦ by
  obtain ⟨φ, hφ, xtilde, h1⟩ := hx s'
  refine ⟨φ, hφ, c • xtilde, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa using (h1 k).1.const_smul c
  · simpa using (h1 k).2.const_smul c

/-- Scalar multiple of a discrete almost periodic sequence is discrete almost periodic. -/
theorem IsDiscreteAlmostPeriodic.smul (c : 𝕜) {x : ℤ → E}
    (hx : IsDiscreteAlmostPeriodic x) : IsDiscreteAlmostPeriodic (c • x) := fun s' ↦ by
  obtain ⟨φ, hφ, xtilde, h1⟩ := hx s'
  refine ⟨φ, hφ, c • xtilde, ?_⟩
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  by_cases hc : ‖c‖ = 0
  · rw [norm_eq_zero] at hc
    filter_upwards with n k
    simpa [hc] using hε
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    filter_upwards [h1 (ε / ‖c‖) (div_pos hε hc_pos)] with n hn k
    simpa [dist_eq_norm, ← smul_sub, norm_smul, lt_div_iff₀' hc_pos] using hn k

end ScalarMul

section RingMul

variable {E : Type*} [NonUnitalNormedRing E]

private lemma tendsto_mul_of_norm_le {u v : ℕ → E} {a b : E} {Ma Mb : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (ha : ‖a‖ ≤ Ma) (hb : ∀ n, ‖v n‖ ≤ Mb) :
    Tendsto (fun n ↦ u n * v n) atTop (𝓝 (a * b)) := by
  have hnorm : ∀ n, ‖u n * v n - a * b‖ ≤ ‖u n - a‖ * Mb + Ma * ‖v n - b‖ := fun n ↦ by
    calc ‖u n * v n - a * b‖
        = ‖(u n - a) * v n + a * (v n - b)‖ := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
      _ ≤ ‖(u n - a) * v n‖ + ‖a * (v n - b)‖ := norm_add_le _ _
      _ ≤ ‖u n - a‖ * ‖v n‖ + ‖a‖ * ‖v n - b‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖u n - a‖ * Mb + Ma * ‖v n - b‖ := by
            gcongr
            exact hb n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n ↦ ‖u n - a‖ * Mb + Ma * ‖v n - b‖) atTop (𝓝 (0 * Mb + Ma * 0)) :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const Mb).add
      (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv))
  rw [zero_mul, mul_zero, add_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm hlim

private lemma tendstoUniformly_mul_of_norm_le {α : Type*} {u v : ℕ → α → E} {a b : α → E}
    {Ma Mb : ℝ} (hu : TendstoUniformly u a atTop) (hv : TendstoUniformly v b atTop)
    (ha : ∀ t, ‖a t‖ ≤ Ma) (hb : ∀ n t, ‖v n t‖ ≤ Mb) :
    TendstoUniformly (fun n t ↦ u n t * v n t) (fun t ↦ a t * b t) atTop := by
  rw [Metric.tendstoUniformly_iff] at hu hv ⊢
  intro ε hε
  let M1 : ℝ := max Mb 0 + 1
  let M2 : ℝ := max Ma 0 + 1
  have hM1 : 0 < M1 := by positivity
  have hM2 : 0 < M2 := by positivity
  filter_upwards [hu (ε / (2 * M1)) (by positivity),
    hv (ε / (2 * M2)) (by positivity)] with n hnu hnv t
  have hu' : ‖u n t - a t‖ < ε / (2 * M1) := by
    simpa [dist_comm, dist_eq_norm] using hnu t
  have hv' : ‖v n t - b t‖ < ε / (2 * M2) := by
    simpa [dist_comm, dist_eq_norm] using hnv t
  rw [dist_comm, dist_eq_norm]
  calc ‖u n t * v n t - a t * b t‖
      = ‖(u n t - a t) * v n t + a t * (v n t - b t)‖ := by
          rw [sub_mul, mul_sub, sub_add_sub_cancel]
    _ ≤ ‖(u n t - a t) * v n t‖ + ‖a t * (v n t - b t)‖ := norm_add_le _ _
    _ ≤ ‖u n t - a t‖ * ‖v n t‖ + ‖a t‖ * ‖v n t - b t‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖u n t - a t‖ * M1 + M2 * ‖v n t - b t‖ := by
          gcongr
          · exact (hb n t).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
          · exact (ha t).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    _ < (ε / (2 * M1)) * M1 + M2 * (ε / (2 * M2)) := by
          exact add_lt_add ((mul_lt_mul_iff_left₀ hM1).mpr hu')
            ((mul_lt_mul_iff_right₀ hM2).mpr hv')
    _ = ε := by
          field_simp [hM1.ne', hM2.ne']
          ring

/-- Pointwise product of two almost automorphic functions into a normed ring is almost
automorphic. -/
theorem IsAlmostAutomorphic.mul {f g : ℝ → E} (hf : IsAlmostAutomorphic f)
    (hg : IsAlmostAutomorphic g) : IsAlmostAutomorphic (f * g) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  have hMf_bound : ∀ t, ‖f t‖ ≤ max Mf 0 := fun t ↦ (hMf _ ⟨t, rfl⟩).trans (le_max_left _ _)
  have hMg_bound : ∀ t, ‖g t‖ ≤ max Mg 0 := fun t ↦ (hMg _ ⟨t, rfl⟩).trans (le_max_left _ _)
  refine ⟨hf.1.mul hg.1, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 (s' ∘ φ₁)
  have hft_bound : ∀ t, ‖ftilde t‖ ≤ max Mf 0 := fun t ↦
    le_of_tendsto (h1 t).1.norm (Filter.Eventually.of_forall fun n ↦ hMf_bound _)
  have hgt_bound : ∀ t, ‖gtilde t‖ ≤ max Mg 0 := fun t ↦
    le_of_tendsto (h2 t).1.norm (Filter.Eventually.of_forall fun n ↦ hMg_bound _)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ftilde * gtilde, fun t ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_mul_of_norm_le (((h1 t).1.comp hφ₂.tendsto_atTop)) (h2 t).1
      (hft_bound t) (fun _ ↦ hMg_bound _)
  · exact tendsto_mul_of_norm_le (((h1 t).2.comp hφ₂.tendsto_atTop)) (h2 t).2
      (hMf_bound t) (fun _ ↦ hgt_bound _)

/-- Pointwise product of two compact almost automorphic functions into a normed ring is compact
almost automorphic. -/
theorem IsCompactAlmostAutomorphic.mul {f g : ℝ → E} (hf : IsCompactAlmostAutomorphic f)
    (hg : IsCompactAlmostAutomorphic g) : IsCompactAlmostAutomorphic (f * g) := by
  refine isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨hf.isAlmostAutomorphic.mul hg.isAlmostAutomorphic, ?_⟩
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isAlmostAutomorphic.isBounded_range
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isAlmostAutomorphic.isBounded_range
  let Mf' : ℝ := max Mf 0 + 1
  let Mg' : ℝ := max Mg 0 + 1
  have hMf' : 0 < Mf' := by positivity
  have hMg' : 0 < Mg' := by positivity
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, huf⟩ := Metric.uniformContinuous_iff.mp hf.uniformContinuous
    (ε / (2 * Mg')) (by positivity)
  obtain ⟨δ₂, hδ₂, hug⟩ := Metric.uniformContinuous_iff.mp hg.uniformContinuous
    (ε / (2 * Mf')) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u v huv ↦ ?_⟩
  have h1 := huf (huv.trans_le (min_le_left _ _))
  have h2 := hug (huv.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hu_le : ‖f u‖ < Mf' := by
    have := hMf _ ⟨u, rfl⟩
    linarith [le_max_left Mf 0]
  have hv_le : ‖g v‖ < Mg' := by
    have := hMg _ ⟨v, rfl⟩
    linarith [le_max_left Mg 0]
  calc ‖f u * g u - f v * g v‖
      = ‖f u * (g u - g v) + (f u - f v) * g v‖ := by
          rw [mul_sub, sub_mul, sub_add_sub_cancel]
    _ ≤ ‖f u‖ * ‖g u - g v‖ + ‖f u - f v‖ * ‖g v‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ Mf' * ‖g u - g v‖ + ‖f u - f v‖ * Mg' := by gcongr
    _ < Mf' * (ε / (2 * Mf')) + (ε / (2 * Mg')) * Mg' :=
          add_lt_add ((mul_lt_mul_iff_right₀ hMf').mpr h2) ((mul_lt_mul_iff_left₀ hMg').mpr h1)
    _ = ε := by
          field_simp [hMf'.ne', hMg'.ne']
          ring

/-- Pointwise product of two Bochner almost periodic functions into a normed ring is Bochner
almost periodic. -/
theorem IsBochnerAlmostPeriodic.mul {f g : ℝ → E} (hf : IsBochnerAlmostPeriodic f)
    (hg : IsBochnerAlmostPeriodic g) : IsBochnerAlmostPeriodic (f * g) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isAlmostAutomorphic.isBounded_range
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isAlmostAutomorphic.isBounded_range
  have hMf_bound : ∀ t, ‖f t‖ ≤ max Mf 0 := fun t ↦ (hMf _ ⟨t, rfl⟩).trans (le_max_left _ _)
  have hMg_bound : ∀ t, ‖g t‖ ≤ max Mg 0 := fun t ↦ (hMg _ ⟨t, rfl⟩).trans (le_max_left _ _)
  refine ⟨hf.1.mul hg.1, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 (s' ∘ φ₁)
  have hft_bound : ∀ t, ‖ftilde t‖ ≤ max Mf 0 := fun t ↦
    le_of_tendsto (h1.tendsto_at t).norm (Filter.Eventually.of_forall fun n ↦ hMf_bound _)
  have h1' : TendstoUniformly (fun n t ↦ f (t + s' (φ₁ (φ₂ n)))) ftilde atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      hφ₂.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp h1 ε hε)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ftilde * gtilde, ?_⟩
  exact tendstoUniformly_mul_of_norm_le h1' h2 hft_bound (fun _ _ ↦ hMg_bound _)

/-- Pointwise product of two discrete almost automorphic sequences into a normed ring is
discrete almost automorphic. -/
theorem IsDiscreteAlmostAutomorphic.mul {x y : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) (hy : IsDiscreteAlmostAutomorphic y) :
    IsDiscreteAlmostAutomorphic (x * y) := by
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range
  obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.mp hy.isBounded_range
  have hMx_bound : ∀ k, ‖x k‖ ≤ max Mx 0 := fun k ↦ (hMx _ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hMy_bound : ∀ k, ‖y k‖ ≤ max My 0 := fun k ↦ (hMy _ ⟨k, rfl⟩).trans (le_max_left _ _)
  intro s'
  obtain ⟨φ₁, hφ₁, xtilde, h1⟩ := hx s'
  obtain ⟨φ₂, hφ₂, ytilde, h2⟩ := hy (s' ∘ φ₁)
  have hxt_bound : ∀ k, ‖xtilde k‖ ≤ max Mx 0 := fun k ↦
    le_of_tendsto (h1 k).1.norm (Filter.Eventually.of_forall fun n ↦ hMx_bound _)
  have hyt_bound : ∀ k, ‖ytilde k‖ ≤ max My 0 := fun k ↦
    le_of_tendsto (h2 k).1.norm (Filter.Eventually.of_forall fun n ↦ hMy_bound _)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, xtilde * ytilde, fun k ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_mul_of_norm_le (((h1 k).1.comp hφ₂.tendsto_atTop)) (h2 k).1
      (hxt_bound k) (fun _ ↦ hMy_bound _)
  · exact tendsto_mul_of_norm_le (((h1 k).2.comp hφ₂.tendsto_atTop)) (h2 k).2
      (hMx_bound k) (fun _ ↦ hyt_bound _)

/-- Pointwise product of two discrete almost periodic sequences into a normed ring is discrete
almost periodic. -/
theorem IsDiscreteAlmostPeriodic.mul {x y : ℤ → E}
    (hx : IsDiscreteAlmostPeriodic x) (hy : IsDiscreteAlmostPeriodic y) :
    IsDiscreteAlmostPeriodic (x * y) := by
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.mp hx.isDiscreteAlmostAutomorphic.isBounded_range
  obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.mp hy.isDiscreteAlmostAutomorphic.isBounded_range
  have hMx_bound : ∀ k, ‖x k‖ ≤ max Mx 0 := fun k ↦ (hMx _ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hMy_bound : ∀ k, ‖y k‖ ≤ max My 0 := fun k ↦ (hMy _ ⟨k, rfl⟩).trans (le_max_left _ _)
  intro s'
  obtain ⟨φ₁, hφ₁, xtilde, h1⟩ := hx s'
  obtain ⟨φ₂, hφ₂, ytilde, h2⟩ := hy (s' ∘ φ₁)
  have hxt_bound : ∀ k, ‖xtilde k‖ ≤ max Mx 0 := fun k ↦
    le_of_tendsto (h1.tendsto_at k).norm (Filter.Eventually.of_forall fun n ↦ hMx_bound _)
  have h1' : TendstoUniformly (fun n k ↦ x (k + s' (φ₁ (φ₂ n)))) xtilde atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      hφ₂.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp h1 ε hε)
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, xtilde * ytilde,
    tendstoUniformly_mul_of_norm_le h1' h2 hxt_bound (fun _ _ ↦ hMy_bound _)⟩

end RingMul

end AlgebraicClosure

end AlmostAutomorphic
