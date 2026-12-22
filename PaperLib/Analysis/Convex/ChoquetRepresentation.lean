/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Choquet Integral Representation Theorem

Formalization (under standard Lean axioms) of the Choquet integral representation theorem on
nonempty compact convex
second-countable (equivalently metrizable) subsets `K` of Hausdorff locally convex real
topological vector spaces, together with an upper concave envelope API, countable dual separation,
Gδ characterization of extreme points, and concrete benchmark and sharpness witnesses:

1. **Upper concave envelopes (`Convex.upperConcaveEnvelope`)**: pointwise infimum of continuous
   affine majorants on `K`, with `Convex.upperConcaveEnvelope_def`, pointwise domination,
   monotonicity, positive homogeneity, subadditivity, concavity, upper semicontinuity, and `@[simp]`
   evaluation on constants, continuous linear functionals, and continuous affine maps.
2. **Countable dual separation and Gδ extreme points**: existence of a uniformly bounded separating
   sequence `u : ℕ → StrongDual ℝ E` on `K` (`Convex.exists_separating_strongDual_seq`), Gδ
   representation of `Subtype.val ⁻¹' K.extremePoints ℝ` as a countable intersection of open
   complements of midpoint images (`Convex.isGδ_preimage_extremePoints`), and Borel measurability
   of `K.extremePoints ℝ` (`Convex.measurableSet_extremePoints`).
3. **Choquet representation theorem**: existence of a probability Borel measure on `K`
   concentrated on the Gδ extreme-point locus with barycenter `x₀` for all `StrongDual ℝ E`
   (`Convex.exists_measure_subtype_extremePoints_barycenter`) and `E →ᴬ[ℝ] ℝ`
   (`Convex.exists_measure_subtype_extremePoints_affine_barycenter`), together with ambient
   pushforward versions on `Measure E` (`Convex.exists_measure_extremePoints_barycenter`,
   `Convex.exists_measure_extremePoints_affine_barycenter`).
4. **Benchmark and sharpness witnesses**: concrete active witness on the unit square in `Fin 2 → ℝ`
   at the non-extreme interior point `![1 / 2, 1 / 3]`
   (`Convex.choquetRepresentation_unitSquare_fin2`) alongside sharpness counterexamples on `ℝ`
   demonstrating failure when compactness (`Set.univ`, `Set.Ioi 0`, `Set.Ioo 0 1`, `Set.Ici 0` at
   `1`) or convexity (`{0, 2}`) is omitted.

## Main declarations

* `Convex.upperConcaveEnvelope`, `Convex.upperConcaveEnvelope_def`,
  `Convex.le_upperConcaveEnvelope`, `Convex.upperConcaveEnvelope_le`,
  `Convex.upperConcaveEnvelope_le_const`, `Convex.upperConcaveEnvelope_mono`,
  `Convex.upperConcaveEnvelope_const`, `Convex.upperConcaveEnvelope_strongDual`,
  `Convex.upperConcaveEnvelope_continuousAffineMap`, `Convex.upperConcaveEnvelope_add_const`,
  `Convex.upperConcaveEnvelope_pos_smul`, `Convex.upperConcaveEnvelope_add_le`,
  `Convex.upperConcaveEnvelope_concave`, `Convex.upperSemicontinuous_upperConcaveEnvelope`.
* `Convex.exists_separating_strongDual_seq`, `Convex.isGδ_preimage_extremePoints`,
  `Convex.measurableSet_extremePoints`.
* `Convex.exists_measure_subtype_extremePoints_barycenter`,
  `Convex.exists_measure_subtype_extremePoints_affine_barycenter`,
  `Convex.exists_measure_extremePoints_barycenter`,
  `Convex.exists_measure_extremePoints_affine_barycenter`.
* `Convex.choquetRepresentation_unitSquare_fin2`,
  `Convex.extremePoints_univ_real_eq_empty`,
  `Convex.no_probability_measure_on_extremePoints_univ_real`,
  `Convex.no_probability_measure_on_extremePoints_Ioi_real`,
  `Convex.no_probability_measure_on_extremePoints_Ioo_real`,
  `Convex.no_barycenter_measure_on_extremePoints_Ici_real`,
  `Convex.not_convex_pair_zero_two_real`.

## References

* Ferdinand Jacobé de Naurois, *Limits of harmonic functions on $\mathbb{Z}^d$*,
  arXiv:2412.18465 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped CompactlySupported Topology

namespace Convex

/-! ### Section 1: Upper Concave Envelope API -/

section UpperConcaveEnvelope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Upper concave envelope of `f : K → ℝ` at `y : K`, defined as the pointwise infimum of all
continuous affine majorants `z ↦ l z.1 + c` of `f` on `K`. -/
noncomputable def upperConcaveEnvelope (K : Set E) (f : K → ℝ) (y : K) : ℝ :=
  sInf { r : ℝ | ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ z : K, f z ≤ l z.val + c) ∧ r = l y.val + c }

/-- Definitional unfolding of `Convex.upperConcaveEnvelope`. -/
theorem upperConcaveEnvelope_def (K : Set E) (f : K → ℝ) (y : K) :
    upperConcaveEnvelope K f y =
      sInf { r : ℝ | ∃ (l : StrongDual ℝ E) (c : ℝ),
        (∀ z : K, f z ≤ l z.val + c) ∧ r = l y.val + c } := rfl

private lemma upperConcaveEnvelope_bddBelow (K : Set E) (f : K → ℝ) (y : K) :
    BddBelow { r : ℝ | ∃ (l : StrongDual ℝ E) (c : ℝ),
      (∀ z : K, f z ≤ l z.val + c) ∧ r = l y.val + c } := by
  refine ⟨f y, ?_⟩
  rintro _ ⟨l, c, hlc, rfl⟩
  exact hlc y

private lemma upperConcaveEnvelope_nonempty_of_bddAbove {K : Set E} {f : K → ℝ}
    (hf : BddAbove (Set.range f)) (y : K) :
    { r : ℝ | ∃ (l : StrongDual ℝ E) (c : ℝ),
      (∀ z : K, f z ≤ l z.val + c) ∧ r = l y.val + c }.Nonempty := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, 0, M, fun z ↦ ?_, by simp⟩
  simpa using hM (Set.mem_range_self z)

/-- Every bounded-above function on `K` is pointwise bounded above by its upper concave envelope.
-/
theorem le_upperConcaveEnvelope {K : Set E} {f : K → ℝ} (hf : BddAbove (Set.range f)) (y : K) :
    f y ≤ upperConcaveEnvelope K f y := by
  rw [upperConcaveEnvelope_def]
  refine le_csInf (upperConcaveEnvelope_nonempty_of_bddAbove hf y) ?_
  rintro _ ⟨l, c, hlc, rfl⟩
  exact hlc y

/-- The upper concave envelope of `f` on `K` is bounded above by every continuous affine majorant
of `f` on `K`. -/
theorem upperConcaveEnvelope_le {K : Set E} {f : K → ℝ} {l : StrongDual ℝ E} {c : ℝ}
    (hlc : ∀ z : K, f z ≤ l z.val + c) (y : K) :
    upperConcaveEnvelope K f y ≤ l y.val + c := by
  rw [upperConcaveEnvelope_def]
  exact csInf_le (upperConcaveEnvelope_bddBelow K f y) ⟨l, c, hlc, rfl⟩

/-- Any constant upper bound `M` of `f` on `K` also bounds `upperConcaveEnvelope K f`. -/
theorem upperConcaveEnvelope_le_const {K : Set E} {f : K → ℝ} {M : ℝ}
    (hM : ∀ z : K, f z ≤ M) (y : K) :
    upperConcaveEnvelope K f y ≤ M := by
  simpa using upperConcaveEnvelope_le (l := (0 : StrongDual ℝ E)) (c := M)
    (fun z ↦ by simpa using hM z) y

/-- Monotonicity of `upperConcaveEnvelope` when the larger function is bounded above. -/
theorem upperConcaveEnvelope_mono {K : Set E} {f g : K → ℝ} (hg : BddAbove (Set.range g))
    (hle : ∀ z : K, f z ≤ g z) (y : K) :
    upperConcaveEnvelope K f y ≤ upperConcaveEnvelope K g y := by
  rw [upperConcaveEnvelope_def K g y]
  refine le_csInf (upperConcaveEnvelope_nonempty_of_bddAbove hg y) ?_
  rintro _ ⟨l, c, hlc, rfl⟩
  exact upperConcaveEnvelope_le (fun z ↦ (hle z).trans (hlc z)) y

/-- The upper concave envelope of a constant function is itself. -/
@[simp, grind =]
theorem upperConcaveEnvelope_const (K : Set E) (c : ℝ) (y : K) :
    upperConcaveEnvelope K (Function.const K c) y = c := by
  refine le_antisymm ?_ ?_
  · exact upperConcaveEnvelope_le_const (fun _ ↦ le_rfl) y
  · exact le_upperConcaveEnvelope ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ y

/-- The upper concave envelope of the restriction of a continuous linear functional is itself. -/
@[simp, grind =]
theorem upperConcaveEnvelope_strongDual (K : Set E) (l : StrongDual ℝ E) (y : K) :
    upperConcaveEnvelope K (l ∘ Subtype.val) y = l y.val := by
  refine le_antisymm ?_ ?_
  · simpa using upperConcaveEnvelope_le (K := K) (f := l ∘ Subtype.val)
      (l := l) (c := 0) (fun z ↦ by simp) y
  · rw [upperConcaveEnvelope_def]
    refine le_csInf ⟨l y.val, l, 0, fun z ↦ by simp, by simp⟩ ?_
    rintro _ ⟨l', c', hlc, rfl⟩
    exact hlc y

private noncomputable def continuousAffineMapLinearPart {a : E →ᴬ[ℝ] ℝ} : StrongDual ℝ E where
  toLinearMap := (a : E →ᵃ[ℝ] ℝ).linear
  cont := by
    have hfun : (fun x ↦ (a : E →ᵃ[ℝ] ℝ).linear x) = fun x ↦ a x - a 0 := by
      ext x
      have h := (a : E →ᵃ[ℝ] ℝ).map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at h
      change a x = (a : E →ᵃ[ℝ] ℝ).linear x + a 0 at h
      linarith
    change Continuous fun x ↦ (a : E →ᵃ[ℝ] ℝ).linear x
    rw [hfun]
    exact a.continuous.sub continuous_const

private lemma continuousAffineMap_eq_linearPart_add (a : E →ᴬ[ℝ] ℝ) (x : E) :
    a x = continuousAffineMapLinearPart (a := a) x + a 0 := by
  have h := (a : E →ᵃ[ℝ] ℝ).map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  change a x = (a : E →ᵃ[ℝ] ℝ).linear x + a 0 at h
  exact h

/-- The upper concave envelope of the restriction of a continuous affine map is itself. -/
@[simp, grind =]
theorem upperConcaveEnvelope_continuousAffineMap (K : Set E) (a : E →ᴬ[ℝ] ℝ) (y : K) :
    upperConcaveEnvelope K (a ∘ Subtype.val) y = a y.val := by
  let l : StrongDual ℝ E := continuousAffineMapLinearPart (a := a)
  refine le_antisymm ?_ ?_
  · have hle : upperConcaveEnvelope K (a ∘ Subtype.val) y ≤ l y.val + a 0 :=
      upperConcaveEnvelope_le (K := K) (f := a ∘ Subtype.val)
        (l := l) (c := a 0) (fun z ↦ le_of_eq (continuousAffineMap_eq_linearPart_add a z.val)) y
    have heq : l y.val + a 0 = a y.val := (continuousAffineMap_eq_linearPart_add a y.val).symm
    linarith
  · rw [upperConcaveEnvelope_def]
    refine le_csInf ⟨a y.val, l, a 0,
      fun z ↦ le_of_eq (continuousAffineMap_eq_linearPart_add a z.val),
      (continuousAffineMap_eq_linearPart_add a y.val)⟩ ?_
    rintro _ ⟨l', c', hlc, rfl⟩
    exact hlc y

/-- Adding a constant commutes with `upperConcaveEnvelope` for bounded-above functions. -/
theorem upperConcaveEnvelope_add_const {K : Set E} {f : K → ℝ} (hf : BddAbove (Set.range f))
    (d : ℝ) (y : K) :
    upperConcaveEnvelope K (fun z ↦ f z + d) y = upperConcaveEnvelope K f y + d := by
  have hfd : BddAbove (Set.range fun z ↦ f z + d) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨M + d, by rintro _ ⟨z, rfl⟩; exact add_le_add (hM (Set.mem_range_self z)) le_rfl⟩
  refine le_antisymm ?_ ?_
  · have hsub : upperConcaveEnvelope K (fun z ↦ f z + d) y - d ≤ upperConcaveEnvelope K f y := by
      rw [upperConcaveEnvelope_def K f y]
      refine le_csInf (upperConcaveEnvelope_nonempty_of_bddAbove hf y) ?_
      rintro _ ⟨l, c, hlc, rfl⟩
      have h1 := upperConcaveEnvelope_le (K := K) (f := fun z ↦ f z + d)
        (l := l) (c := c + d) (fun z ↦ by linarith [hlc z]) y
      linarith
    linarith
  · rw [upperConcaveEnvelope_def K (fun z ↦ f z + d) y]
    refine le_csInf (upperConcaveEnvelope_nonempty_of_bddAbove hfd y) ?_
    rintro _ ⟨l, c, hlc, rfl⟩
    have h1 := upperConcaveEnvelope_le (K := K) (f := f)
      (l := l) (c := c - d) (fun z ↦ by linarith [hlc z]) y
    linarith

/-- Positive scaling commutes with `upperConcaveEnvelope`. -/
theorem upperConcaveEnvelope_pos_smul {K : Set E} {f : K → ℝ} {t : ℝ} (ht : 0 < t) (y : K) :
    upperConcaveEnvelope K (fun z ↦ t * f z) y = t * upperConcaveEnvelope K f y := by
  let S : Set ℝ := { r : ℝ | ∃ (l : StrongDual ℝ E) (c : ℝ),
    (∀ z : K, f z ≤ l z.val + c) ∧ r = l y.val + c }
  let St : Set ℝ := { r : ℝ | ∃ (l : StrongDual ℝ E) (c : ℝ),
    (∀ z : K, t * f z ≤ l z.val + c) ∧ r = l y.val + c }
  have hSt_eq : St = (fun r ↦ t * r) '' S := by
    ext r
    constructor
    · rintro ⟨l, c, hlc, rfl⟩
      refine ⟨t⁻¹ * l y.val + t⁻¹ * c, ⟨t⁻¹ • l, t⁻¹ * c, fun z ↦ ?_, by simp⟩, ?_⟩
      · have hz := mul_le_mul_of_nonneg_left (hlc z) (inv_nonneg.mpr ht.le)
        simpa [inv_mul_cancel_left₀ ht.ne', mul_add] using hz
      · simp [mul_add, mul_inv_cancel_left₀ ht.ne']
    · rintro ⟨_, ⟨l, c, hlc, rfl⟩, rfl⟩
      refine ⟨t • l, t * c, fun z ↦ ?_, by simp [mul_add]⟩
      simpa [mul_add] using mul_le_mul_of_nonneg_left (hlc z) ht.le
  change sInf St = t * sInf S
  by_cases hS : S.Nonempty
  · have hSt_bdd : BddBelow ((fun r ↦ t * r) '' S) := by
      refine ⟨t * f y, ?_⟩
      rintro _ ⟨_, ⟨l, c, hlc, rfl⟩, rfl⟩
      exact mul_le_mul_of_nonneg_left (hlc y) ht.le
    rw [hSt_eq]
    refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ ht]
      refine le_csInf hS ?_
      rintro r hr
      rw [inv_mul_le_iff₀ ht]
      exact csInf_le hSt_bdd ⟨r, hr, rfl⟩
    · refine le_csInf (hS.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le (upperConcaveEnvelope_bddBelow K f y) hr) ht.le
  · have hSt_empty : St = ∅ := by
      rw [hSt_eq, Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty]
    rw [Set.not_nonempty_iff_eq_empty.mp hS, hSt_empty, Real.sInf_empty, mul_zero]

/-- Subadditivity of `upperConcaveEnvelope` for bounded-above functions. -/
theorem upperConcaveEnvelope_add_le {K : Set E} {f g : K → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) (y : K) :
    upperConcaveEnvelope K (f + g) y ≤ upperConcaveEnvelope K f y + upperConcaveEnvelope K g y := by
  have hS1 := upperConcaveEnvelope_nonempty_of_bddAbove hf y
  have hS2 := upperConcaveEnvelope_nonempty_of_bddAbove hg y
  rw [← sub_le_iff_le_add, upperConcaveEnvelope_def K f y]
  refine le_csInf hS1 ?_
  rintro _ ⟨l₁, c₁, hlc₁, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', upperConcaveEnvelope_def K g y]
  refine le_csInf hS2 ?_
  rintro _ ⟨l₂, c₂, hlc₂, rfl⟩
  have hle := upperConcaveEnvelope_le (K := K) (f := f + g) (l := l₁ + l₂) (c := c₁ + c₂)
    (fun z ↦ by
      have hz := add_le_add (hlc₁ z) (hlc₂ z)
      change f z + g z ≤ (l₁ + l₂) z.val + (c₁ + c₂)
      simp only [add_apply]
      linarith) y
  simp only [add_apply] at hle
  linarith

/-- Concavity of `upperConcaveEnvelope` on a convex set `K`. -/
theorem upperConcaveEnvelope_concave {K : Set E} (hK_conv : Convex ℝ K) {f : K → ℝ}
    (hf : BddAbove (Set.range f)) {y₁ y₂ : K} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * upperConcaveEnvelope K f y₁ + b * upperConcaveEnvelope K f y₂ ≤
      upperConcaveEnvelope K f ⟨a • y₁.val +
        b • y₂.val, hK_conv y₁.property y₂.property ha hb hab⟩ := by
  let y : K := ⟨a • y₁.val + b • y₂.val, hK_conv y₁.property y₂.property ha hb hab⟩
  rw [upperConcaveEnvelope_def K f y]
  refine le_csInf (upperConcaveEnvelope_nonempty_of_bddAbove hf y) ?_
  rintro _ ⟨l, c, hlc, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (upperConcaveEnvelope_le hlc y₁) ha
  have h2 := mul_le_mul_of_nonneg_left (upperConcaveEnvelope_le hlc y₂) hb
  calc
    a * upperConcaveEnvelope K f y₁ + b * upperConcaveEnvelope K f y₂
        ≤ a * (l y₁.val + c) + b * (l y₂.val + c) := add_le_add h1 h2
    _ = l y.val + c := by
        simp only [y, map_add, map_smul, smul_eq_mul]
        calc
          a * (l y₁.val + c) + b * (l y₂.val + c)
              = a * l y₁.val + b * l y₂.val + (a + b) * c := by ring
          _ = a * l y₁.val + b * l y₂.val + c := by rw [hab, one_mul]

/-- The upper concave envelope of any bounded-above function on `K` is upper semicontinuous on `K`.
-/
theorem upperSemicontinuous_upperConcaveEnvelope {K : Set E} {f : K → ℝ}
    (hf : BddAbove (Set.range f)) :
    UpperSemicontinuous (upperConcaveEnvelope K f) := by
  intro y b hyb
  rw [upperConcaveEnvelope_def] at hyb
  obtain ⟨r, ⟨l, c, hlc, rfl⟩, hrb⟩ :=
    (csInf_lt_iff (upperConcaveEnvelope_bddBelow K f y)
      (upperConcaveEnvelope_nonempty_of_bddAbove hf y)).mp hyb
  have hcont : Continuous (fun z : K ↦ l z.val + c) :=
    (l.continuous.comp continuous_subtypeVal).add continuous_const
  filter_upwards [(hcont.tendsto y).eventually (isOpen_Iio.mem_nhds hrb)] with z hz
  exact (upperConcaveEnvelope_le hlc z).trans_lt hz

end UpperConcaveEnvelope

/-! ### Section 2: Separating Dual Sequences and Gδ Extreme Points -/

section SeparatingAndGDelta

/-- Every compact subset `K` with second-countable subspace topology in a T1 locally convex real
topological vector space admits a sequence `u : ℕ → StrongDual ℝ E` uniformly bounded by `1` on
`K` that separates distinct points of `K`. -/
theorem exists_separating_strongDual_seq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T1Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) [SecondCountableTopology K] :
    ∃ u : ℕ → StrongDual ℝ E,
      (∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ n : ℕ, u n x ≠ u n y := by
  by_cases hK_sub : K.Subsingleton
  · refine ⟨fun _ ↦ 0, fun _ _ _ ↦ by norm_num, fun x hx y hy hxy ↦ ?_⟩
    exact absurd (hK_sub hx hy) hxy
  have hK_ne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hK_sub (hne ▸ subsingleton_empty)
  let D : Set (K × K) := { p | p.1 ≠ p.2 }
  let S : Set (Set (K × K)) :=
    { V | ∃ l : StrongDual ℝ E, (∀ x ∈ K, |l x| ≤ 1) ∧ V = { q : K × K | l q.1.val < l q.2.val } }
  have hS_open : ∀ V ∈ S, IsOpen V := by
    rintro V ⟨l, -, rfl⟩
    have hcont₁ : Continuous (fun q : K × K ↦ l q.1.val) :=
      l.continuous.comp (continuous_subtypeVal.comp continuous_fst)
    have hcont₂ : Continuous (fun q : K × K ↦ l q.2.val) :=
      l.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    exact isOpen_lt hcont₁ hcont₂
  have hS_union : ⋃₀ S = D := by
    refine subset_antisymm ?_ ?_
    · rintro q ⟨V, ⟨l, -, rfl⟩, hq⟩
      intro heq
      have hq' : l q.1.val < l q.2.val := hq
      rw [heq] at hq'
      exact lt_irrefl _ hq'
    · intro p hp
      have hp_ne : p.1.val ≠ p.2.val := fun h ↦ hp (Subtype.ext h)
      obtain ⟨l, hlt⟩ := geometric_hahn_banach_point_point hp_ne
      obtain ⟨xm, -, hxm⟩ := hK_comp.exists_isMaxOn hK_ne l.continuous.abs.continuousOn
      let s : ℝ := (|l xm| + 1)⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (by positivity)
      let l' : StrongDual ℝ E := s • l
      refine ⟨{ q : K × K | l' q.1.val < l' q.2.val }, ⟨l', fun x hx ↦ ?_, rfl⟩, ?_⟩
      · have hle : |l x| ≤ |l xm| := hxm hx
        rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs_pos]
        calc
          s * |l x| ≤ s * |l xm| := mul_le_mul_of_nonneg_left hle hs_pos.le
          _ = |l xm| / (|l xm| + 1) := by simp [s, div_eq_inv_mul]
          _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      · change l' p.1.val < l' p.2.val
        simpa [l'] using mul_lt_mul_of_pos_left hlt hs_pos
  obtain ⟨T, hT_count, hT_sub, hT_eq⟩ := isOpen_sUnion_countable S hS_open
  have hD_ne : D.Nonempty := by
    rw [Set.not_subsingleton_iff] at hK_sub
    obtain ⟨x, hx, y, hy, hxy⟩ := hK_sub
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hxy (congrArg Subtype.val h)⟩
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Set.not_nonempty_iff_eq_empty] at hTe
    rw [hTe, sUnion_empty, hS_union] at hT_eq
    obtain ⟨p, hp⟩ := hD_ne
    rw [← hT_eq] at hp
    exact hp
  obtain ⟨V, hV_range⟩ := hT_count.exists_eq_range hT_ne
  have hV_mem : ∀ n : ℕ, ∃ l : StrongDual ℝ E,
      (∀ x ∈ K, |l x| ≤ 1) ∧ V n = { q : K × K | l q.1.val < l q.2.val } := by
    intro n
    have hn : V n ∈ T := hV_range ▸ Set.mem_range_self n
    exact hT_sub hn
  choose u hu_bound hu_eq using hV_mem
  refine ⟨u, hu_bound, fun x hx y hy hxy ↦ ?_⟩
  have hmem : (⟨x, hx⟩, ⟨y, hy⟩) ∈ ⋃₀ T := by
    rw [hT_eq, hS_union]
    exact fun h ↦ hxy (congrArg Subtype.val h)
  rw [hV_range, sUnion_range, mem_iUnion] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [hu_eq n] at hn
  exact ⟨n, ne_of_lt hn⟩

/-- Helper for `exists_midpoint_ne_of_notMem_extremePoints` when the second weight satisfies
`t ≤ 1 / 2`. -/
private lemma exists_midpoint_ne_of_openSegment_le_half {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {x₁ x₂ y : E} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hne : x₁ ≠ x₂) {s t : ℝ} (ht : 0 < t) (hst : s + t = 1) (ht_half : t ≤ 1 / 2)
    (hy_eq : s • x₁ + t • x₂ = y) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = y := by
  let b : E := (1 - 2 * t) • x₁ + (2 * t) • x₂
  have hb_mem : b ∈ K := hK_conv hx₁ hx₂ (by linarith) (by linarith) (by ring)
  have hne_ab : x₁ ≠ b := by
    intro heq
    have hdiff : (2 * t) • (x₂ - x₁) = 0 := by
      have h1 : b - x₁ = 0 := by rw [← heq, sub_self]
      have h2 : b - x₁ = (2 * t) • (x₂ - x₁) := by
        dsimp [b]
        module
      rw [← h2, h1]
    rcases smul_eq_zero.mp hdiff with h2t | hdx
    · linarith
    · exact hne (sub_eq_zero.mp hdx).symm
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • b = y := by
    have hs_eq : s = 1 - t := by linarith
    rw [← hy_eq, hs_eq]
    dsimp [b]
    module
  exact ⟨x₁, hx₁, b, hb_mem, hne_ab, hmid⟩

private lemma exists_midpoint_ne_of_notMem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {y : E} (hy : y ∈ K) (hy_not : y ∉ K.extremePoints ℝ) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = y := by
  rw [mem_extremePoints_iff_left] at hy_not
  push Not at hy_not
  obtain ⟨x₁, hx₁, x₂, hx₂, ⟨s, t, hs, ht, hst, hy_eq⟩, hx₁y⟩ := hy_not hy
  have hne : x₁ ≠ x₂ := by
    intro h
    apply hx₁y
    rw [← hy_eq, h, ← add_smul, hst, one_smul]
  rcases le_or_gt t (1 / 2 : ℝ) with ht_half | ht_gt
  · exact exists_midpoint_ne_of_openSegment_le_half hK_conv hx₁ hx₂ hne ht hst ht_half hy_eq
  · exact exists_midpoint_ne_of_openSegment_le_half hK_conv hx₂ hx₁ hne.symm hs
      (by linarith) (by linarith) (by rw [add_comm, hy_eq])

/-- In a Hausdorff locally convex real topological vector space, for any compact convex set `K`
with second-countable subspace topology, `Subtype.val ⁻¹' K.extremePoints ℝ` is a `Gδ` subset of
`K`. -/
theorem isGδ_preimage_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    [SecondCountableTopology K] :
    IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) := by
  obtain ⟨u, -, hu_sep⟩ := exists_separating_strongDual_seq hK_comp
  let mid : K × K → K := fun p ↦
    ⟨(1 / 2 : ℝ) • p.1.val + (1 / 2 : ℝ) • p.2.val,
      hK_conv p.1.property p.2.property (by norm_num) (by norm_num) (by norm_num)⟩
  have hmid_cont : Continuous mid := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.smul (continuous_subtypeVal.comp continuous_fst)).add
      (continuous_const.smul (continuous_subtypeVal.comp continuous_snd)))
  let A : ℕ × ℕ → Set (K × K) := fun km ↦
    { p : K × K | (1 : ℝ) / ((km.2 : ℝ) + 1) ≤ |u km.1 p.1.val - u km.1 p.2.val| }
  have hA_closed : ∀ km : ℕ × ℕ, IsClosed (A km) := fun km ↦ by
    have hcont : Continuous (fun p : K × K ↦ |u km.1 p.1.val - u km.1 p.2.val|) :=
      continuous_abs.comp (((u km.1).continuous.comp
        (continuous_subtypeVal.comp continuous_fst)).sub
        ((u km.1).continuous.comp (continuous_subtypeVal.comp continuous_snd)))
    exact isClosed_le continuous_const hcont
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let U : ℕ × ℕ → Set K := fun km ↦ (mid '' A km)ᶜ
  have hU_open : ∀ km : ℕ × ℕ, IsOpen (U km) := fun km ↦
    (((hA_closed km).isCompact.image hmid_cont).isClosed).isOpen_compl
  have heq : (Subtype.val : K → E) ⁻¹' K.extremePoints ℝ = ⋂ km : ℕ × ℕ, U km := by
    ext y
    simp only [mem_preimage, mem_iInter, U, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · intro hy km p hp hmid_eq
      have hpos : (0 : ℝ) < 1 / ((km.2 : ℝ) + 1) := by positivity
      have hne_u : u km.1 p.1.val ≠ u km.1 p.2.val := by
        intro h
        have hle := hp
        change (1 : ℝ) / ((km.2 : ℝ) + 1) ≤ |u km.1 p.1.val - u km.1 p.2.val| at hle
        rw [h, sub_self, abs_zero] at hle
        linarith
      have hne_pt : p.1.val ≠ p.2.val := fun h ↦ hne_u (congrArg (u km.1) h)
      have hseg : y.val ∈ openSegment ℝ p.1.val p.2.val :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, congrArg Subtype.val hmid_eq⟩
      have hpair := (mem_extremePoints.mp hy).2 p.1.val p.1.property p.2.val p.2.property hseg
      exact hne_pt (hpair.1.trans hpair.2.symm)
    · intro hy
      by_contra hy_not
      obtain ⟨a, ha, b, hb, hab, hmid_ab⟩ :=
        exists_midpoint_ne_of_notMem_extremePoints hK_conv y.property hy_not
      obtain ⟨k, hk⟩ := hu_sep a ha b hb hab
      have hdiff_pos : 0 < |u k a - u k b| := abs_pos.mpr (sub_ne_zero.mpr hk)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdiff_pos
      refine hy (k, m) (⟨a, ha⟩, ⟨b, hb⟩) ?_ (Subtype.ext hmid_ab)
      exact hm.le
  rw [heq]
  exact IsGδ.iInter_of_isOpen hU_open

/-- Under the hypotheses of `Convex.isGδ_preimage_extremePoints`, the extreme points set
`K.extremePoints ℝ` is Borel measurable in `E`. -/
theorem measurableSet_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    [SecondCountableTopology K] :
    MeasurableSet (K.extremePoints ℝ) := by
  have hsub : IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) :=
    hK_conv.isGδ_preimage_extremePoints hK_comp
  have himg : (Subtype.val : K → E) '' ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) =
      K.extremePoints ℝ := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr extremePoints_subset]
  rw [← himg]
  exact (MeasurableEmbedding.subtypeVal hK_comp.isClosed.measurableSet).measurableSet_image.mpr
    hsub.measurableSet

end SeparatingAndGDelta

/-! ### Section 3: Choquet Integral Representation Theorem -/

section ChoquetTheorem

private noncomputable def choquetEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (u : ℕ → StrongDual ℝ E) (x : E) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (u n x) ^ 2

private lemma summable_choquetEnergy_weight :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [h]
  exact summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_choquetEnergy_weight :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [h, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma summable_choquetEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) {x : E} (hx : x ∈ K) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (u n x) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    summable_choquetEnergy_weight
  have hsq : (u n x) ^ 2 ≤ 1 := by
    have h1 := hu_bound n x hx
    nlinarith [abs_nonneg (u n x), sq_abs (u n x)]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

private lemma choquetEnergy_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) {x : E} (hx : x ∈ K) :
    0 ≤ choquetEnergy u x ∧ choquetEnergy u x ≤ 1 := by
  have hsum := summable_choquetEnergy hu_bound hx
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  calc
    choquetEnergy u x ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
      refine hsum.tsum_le_tsum (fun n ↦ ?_) summable_choquetEnergy_weight
      have hsq : (u n x) ^ 2 ≤ 1 := by
        have h1 := hu_bound n x hx
        nlinarith [abs_nonneg (u n x), sq_abs (u n x)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
    _ = 1 := tsum_choquetEnergy_weight

private lemma continuousOn_choquetEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) :
    ContinuousOn (choquetEnergy u) K := by
  refine continuousOn_tsum (fun n ↦ ?_) summable_choquetEnergy_weight fun n x hx ↦ ?_
  · exact (continuous_const.mul ((u n).continuous.pow 2)).continuousOn
  · have hsq : (u n x) ^ 2 ≤ 1 := by
      have h1 := hu_bound n x hx
      nlinarith [abs_nonneg (u n x), sq_abs (u n x)]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

private lemma strictConvexOn_choquetEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK_conv : Convex ℝ K) {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1)
    (hu_sep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ n : ℕ, u n x ≠ u n y) :
    StrictConvexOn ℝ K (choquetEnergy u) := by
  refine ⟨hK_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconv_mem : a • x + b • y ∈ K := hK_conv hx hy ha.le hb.le hab
  have hsx := summable_choquetEnergy hu_bound hx
  have hsy := summable_choquetEnergy hu_bound hy
  have hsz := summable_choquetEnergy hu_bound hconv_mem
  have hlin_sum := (hsx.mul_left a).add (hsy.mul_left b)
  have hdiff_sum := hlin_sum.sub hsz
  have hdiff_eq : a * choquetEnergy u x + b * choquetEnergy u y - choquetEnergy u (a • x + b • y) =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (a * b * (u n x - u n y) ^ 2) := by
    rw [choquetEnergy, choquetEnergy, choquetEnergy, ← hsx.tsum_mul_left, ← hsy.tsum_mul_left,
      ← (hsx.mul_left a).tsum_add (hsy.mul_left b), ← hlin_sum.tsum_sub hsz]
    congr 1
    ext n
    have hb_eq : b = 1 - a := by linarith
    simp only [map_add, map_smul, smul_eq_mul]
    rw [hb_eq]
    ring
  obtain ⟨k, hk⟩ := hu_sep x hx y hy hxy
  have hpos : 0 < ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (a * b * (u n x - u n y) ^ 2) := by
    have hsum_diff :
        Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (a * b * (u n x - u n y) ^ 2) := by
      refine Summable.congr hdiff_sum fun n ↦ ?_
      have hb_eq : b = 1 - a := by linarith
      simp only [map_add, map_smul, smul_eq_mul]
      rw [hb_eq]
      ring
    refine hsum_diff.tsum_pos (fun _ ↦ by positivity) k ?_
    have hsq : 0 < (u k x - u k y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk)
    positivity
  simp only [smul_eq_mul]
  linarith

private lemma integrable_and_integral_continuousAffineMap_of_strongDual
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [MeasurableSpace E] {K : Set E} (ν : Measure K) [IsProbabilityMeasure ν]
    (x₀ : E) (hlin : ∀ l : StrongDual ℝ E, Integrable (fun y : K ↦ l y.val) ν ∧
      l x₀ = ∫ y : K, l y.val ∂ν) (a : E →ᴬ[ℝ] ℝ) :
    Integrable (fun y : K ↦ a y.val) ν ∧ a x₀ = ∫ y : K, a y.val ∂ν := by
  have ha_eq : ∀ x : E, a x = a.contLinear x + a 0 := fun x ↦ by
    have h := congrFun (ContinuousAffineMap.decomp a) x
    simpa only [Pi.add_apply, Function.const_apply] using h
  have hfun : (fun y : K ↦ a y.val) = fun y : K ↦ a.contLinear y.val + a 0 :=
    funext fun y ↦ ha_eq y.val
  have hlin_int := (hlin a.contLinear).1
  have hlin_val := (hlin a.contLinear).2
  have hconst_int : Integrable (fun _ : K ↦ a 0) ν := integrable_const (a 0)
  rw [hfun]
  refine ⟨hlin_int.add hconst_int, ?_⟩
  rw [integral_add hlin_int hconst_int, integral_const, probReal_univ, one_smul, ← hlin_val,
    ← ha_eq x₀]

private lemma integrable_and_integral_ambient_continuousAffineMap_of_strongDual
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (x₀ : E) (hlin : ∀ l : StrongDual ℝ E, Integrable l ν ∧ l x₀ = ∫ x, l x ∂ν)
    (a : E →ᴬ[ℝ] ℝ) :
    Integrable a ν ∧ a x₀ = ∫ x, a x ∂ν := by
  have ha_eq : ∀ x : E, a x = a.contLinear x + a 0 := fun x ↦ by
    have h := congrFun (ContinuousAffineMap.decomp a) x
    simpa only [Pi.add_apply, Function.const_apply] using h
  have hfun : (a : E → ℝ) = fun x : E ↦ a.contLinear x + a 0 := funext ha_eq
  have hlin_int := (hlin a.contLinear).1
  have hlin_val := (hlin a.contLinear).2
  have hconst_int : Integrable (fun _ : E ↦ a 0) ν := integrable_const (a 0)
  rw [hfun]
  refine ⟨hlin_int.add hconst_int, ?_⟩
  rw [integral_add hlin_int hconst_int, integral_const, probReal_univ, one_smul, ← hlin_val]

private lemma exists_barycenter_measure_with_upperEnvelope
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_comp : IsCompact K) {x₀ : E} (hx₀ : x₀ ∈ K) (g₀ : C(K, ℝ)) :
    ∃ ν : Measure K,
      IsProbabilityMeasure ν ∧
      Integrable g₀ ν ∧
      ∫ z : K, g₀ z ∂ν = upperConcaveEnvelope K g₀ ⟨x₀, hx₀⟩ ∧
      ∀ l : StrongDual ℝ E, Integrable (fun y : K ↦ l y.val) ν ∧ l x₀ = ∫ y : K, l y.val ∂ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let y₀ : K := ⟨x₀, hx₀⟩
  let p : C(K, ℝ) → ℝ := fun g ↦ upperConcaveEnvelope K g y₀
  have hp_bdd : ∀ g : C(K, ℝ), BddAbove (Set.range (g : K → ℝ)) := fun g ↦ by
    simpa only [Set.image_univ] using (isCompact_univ.image g.continuous).bddAbove
  have h_le_p : ∀ g : C(K, ℝ), g y₀ ≤ p g := fun g ↦ le_upperConcaveEnvelope (hp_bdd g) y₀
  have hp_hom : ∀ t : ℝ, 0 < t → ∀ g : C(K, ℝ), p (t • g) = t * p g := fun t ht g ↦
    upperConcaveEnvelope_pos_smul ht y₀
  have hp_add : ∀ g₁ g₂ : C(K, ℝ), p (g₁ + g₂) ≤ p g₁ + p g₂ := fun g₁ g₂ ↦
    upperConcaveEnvelope_add_le (hp_bdd g₁) (hp_bdd g₂) y₀
  let f₀ : C(K, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' g₀ (p g₀) fun c hc ↦ by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hg₀0 : g₀ = 0 := by
        ext z
        have hz := congrArg (fun g : C(K, ℝ) ↦ g z) hc
        simpa [smul_eq_mul, hc0] using hz
      have hp0 : p g₀ = 0 := by
        have hzero : (g₀ : K → ℝ) = Function.const K 0 := funext fun z ↦ by simp [hg₀0]
        change upperConcaveEnvelope K (g₀ : K → ℝ) y₀ = 0
        rw [hzero, upperConcaveEnvelope_const]
      simp [hp0]
  have hf₀_le : ∀ g : f₀.domain, f₀ g ≤ p g.val := by
    rintro ⟨g, hg⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hg
    have hgt : g = t • g₀ := ht.symm
    subst hgt
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h1 : t * p g₀ ≤ t * g₀ y₀ := mul_le_mul_of_nonpos_left (h_le_p g₀) ht_neg.le
      have h2 : (t • g₀) y₀ ≤ p (t • g₀) := h_le_p (t • g₀)
      simpa using h1.trans h2
    · have hpz : p 0 = 0 := by
        change upperConcaveEnvelope K (Function.const K 0) y₀ = 0
        exact upperConcaveEnvelope_const K 0 y₀
      simp [hpz]
    · simp only [RingHom.id_apply, hp_hom t ht_pos g₀, le_refl]
  obtain ⟨Λ, hΛ_eq, hΛ_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add hf₀_le
  have hΛ_g₀ : Λ g₀ = p g₀ := by
    have h := hΛ_eq ⟨g₀, Submodule.mem_span_singleton_self g₀⟩
    rw [h]
    exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  have hΛ_nonneg : ∀ g : C(K, ℝ), 0 ≤ g → 0 ≤ Λ g := by
    intro g hg
    have hneg_le : p (-g) ≤ 0 :=
      upperConcaveEnvelope_le_const (fun z ↦ by simpa using hg z) y₀
    have h1 : -Λ g ≤ p (-g) := by simpa using hΛ_le (-g)
    linarith
  let Λ_lin : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ Λ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ by
        have h : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap :=
          ContinuousMap.ext fun _ ↦ rfl
        rw [h, Λ.map_add]
      map_smul' := fun r g ↦ by
        have h : (r • g).toContinuousMap = r • g.toContinuousMap :=
          ContinuousMap.ext fun _ ↦ rfl
        rw [h, Λ.map_smul]
        simp }
  let Λ_c : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λ_lin fun g hg ↦ hΛ_nonneg g.toContinuousMap hg
  let ν : Measure K := RealRMK.rieszMeasure Λ_c
  have hΛ_one : Λ 1 = 1 := by
    have hle1 : Λ 1 ≤ 1 := (hΛ_le 1).trans (le_of_eq (upperConcaveEnvelope_const K 1 y₀))
    have hle2 : Λ (-1) ≤ -1 := (hΛ_le (-1)).trans (by
      have hneg1 : p (-1) ≤ -1 := upperConcaveEnvelope_le_const (fun _ ↦ by simp) y₀
      exact hneg1)
    rw [map_neg] at hle2
    linarith
  have hν_univ : ν Set.univ = 1 := by
    let one_cc : C_c(K, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv 1
    have hint1 : ∫ z : K, (1 : ℝ) ∂ν = Λ 1 := by
      change ∫ z : K, one_cc z ∂ν = Λ_c one_cc
      exact RealRMK.integral_rieszMeasure Λ_c one_cc
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hΛ_one] at hint1
    exact (ENNReal.toReal_eq_one_iff (ν Set.univ)).mp hint1
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hΛ_int : ∀ g : C(K, ℝ), Integrable g ν ∧ ∫ z : K, g z ∂ν = Λ g := by
    intro g
    let g_cc : C_c(K, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv g
    refine ⟨g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g), ?_⟩
    change ∫ z : K, g_cc z ∂ν = Λ_c g_cc
    exact RealRMK.integral_rieszMeasure Λ_c g_cc
  have hν_bary : ∀ l : StrongDual ℝ E,
      Integrable (fun y : K ↦ l y.val) ν ∧ l x₀ = ∫ y : K, l y.val ∂ν := by
    intro l
    let gl : C(K, ℝ) := ⟨l ∘ Subtype.val, l.continuous.comp continuous_subtypeVal⟩
    obtain ⟨hgl_int, hgl_eq⟩ := hΛ_int gl
    have hle1 : Λ gl ≤ l x₀ := (hΛ_le gl).trans (by
      change upperConcaveEnvelope K (l ∘ Subtype.val) y₀ ≤ l y₀.val
      rw [upperConcaveEnvelope_strongDual])
    have hle2 : Λ (-gl) ≤ (-l) x₀ := (hΛ_le (-gl)).trans (by
      have hneg_gl : ((-gl : C(K, ℝ)) : K → ℝ) = ((-l) ∘ Subtype.val : K → ℝ) :=
        funext fun _ ↦ rfl
      change upperConcaveEnvelope K ((-gl : C(K, ℝ)) : K → ℝ) y₀ ≤ (-l) y₀.val
      rw [hneg_gl, upperConcaveEnvelope_strongDual])
    rw [map_neg, neg_apply] at hle2
    have hΛ_gl : Λ gl = l x₀ := by linarith
    exact ⟨hgl_int, hΛ_gl.symm.trans hgl_eq.symm⟩
  exact ⟨ν, hν_prob, (hΛ_int g₀).1, (hΛ_int g₀).2.trans hΛ_g₀, hν_bary⟩

/-- **Choquet Integral Representation Theorem (subtype Borel-Gδ form)**: for any nonempty compact
convex subset `K` with second-countable subspace topology in a Hausdorff locally convex real
topological vector space, every `x₀ ∈ K` is the barycenter of a Borel probability measure `ν` on
`K` giving full measure `1` to the `Gδ` locus `Subtype.val ⁻¹' K.extremePoints ℝ`. -/
theorem exists_measure_subtype_extremePoints_barycenter
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    [SecondCountableTopology K] {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ ν : Measure K,
      IsProbabilityMeasure ν ∧
      IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) ∧
      ν ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) = 1 ∧
      ∀ l : StrongDual ℝ E, Integrable (fun y : K ↦ l y.val) ν ∧ l x₀ = ∫ y : K, l y.val ∂ν := by
  have hGδ : IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) :=
    hK_conv.isGδ_preimage_extremePoints hK_comp
  let y₀ : K := ⟨x₀, hx₀⟩
  obtain ⟨u, hu_bound, hu_sep⟩ := exists_separating_strongDual_seq hK_comp
  let Φ : E → ℝ := choquetEnergy u
  let ΦK : C(K, ℝ) := ⟨fun y : K ↦ Φ y.val, continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_choquetEnergy hu_bound)⟩
  have hΦ_bdd : BddAbove (Set.range (ΦK : K → ℝ)) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact (choquetEnergy_bounds hu_bound y.property).2⟩
  obtain ⟨ν, hν_prob, hΦK_int, hΦK_eq_val, hν_bary⟩ :=
    exists_barycenter_measure_with_upperEnvelope hK_comp hx₀ ΦK
  let Φhat : K → ℝ := upperConcaveEnvelope K ΦK
  have hΦK_eq_int : ∫ z : K, ΦK z ∂ν = Φhat y₀ := hΦK_eq_val
  have hΦhat_meas : Measurable Φhat :=
    (upperSemicontinuous_upperConcaveEnvelope hΦ_bdd).measurable
  have hΦhat_bounds : ∀ z : K, 0 ≤ Φhat z ∧ Φhat z ≤ 1 := fun z ↦
    ⟨(choquetEnergy_bounds hu_bound z.property).1.trans (le_upperConcaveEnvelope hΦ_bdd z),
      upperConcaveEnvelope_le_const (fun w ↦ (choquetEnergy_bounds hu_bound w.property).2) z⟩
  have hΦhat_int : Integrable Φhat ν := by
    refine Integrable.of_mem_Icc 0 1 hΦhat_meas.aemeasurable (Eventually.of_forall hΦhat_bounds)
  have hΦhat_le_int : ∫ z : K, Φhat z ∂ν ≤ Φhat y₀ := by
    refine le_csInf (upperConcaveEnvelope_nonempty_of_bddAbove hΦ_bdd y₀) ?_
    rintro _ ⟨l, c, hlc, rfl⟩
    obtain ⟨hl_int, hl_val⟩ := hν_bary l
    have haff_int : Integrable (fun z : K ↦ l z.val + c) ν := hl_int.add (integrable_const c)
    calc
      ∫ z : K, Φhat z ∂ν ≤ ∫ z : K, (l z.val + c) ∂ν :=
        integral_mono hΦhat_int haff_int fun z ↦ upperConcaveEnvelope_le hlc z
      _ = (∫ z : K, l z.val ∂ν) + c := by
        rw [integral_add hl_int (integrable_const c), integral_const, probReal_univ, one_smul]
      _ = l x₀ + c := by rw [← hl_val]
  have h_le_Φhat_int : Φhat y₀ ≤ ∫ z : K, Φhat z ∂ν := by
    rw [← hΦK_eq_int]
    exact integral_mono hΦK_int hΦhat_int fun z ↦ le_upperConcaveEnvelope hΦ_bdd z
  have hae_eq : ΦK =ᵐ[ν] Φhat := by
    have hdiff_int : ∫ z : K, (Φhat z - ΦK z) ∂ν = 0 := by
      rw [integral_sub hΦhat_int hΦK_int]
      linarith
    have hdiff_nonneg : ∀ z : K, 0 ≤ Φhat z - ΦK z := fun z ↦
      sub_nonneg.mpr (le_upperConcaveEnvelope hΦ_bdd z)
    have hzero := (integral_eq_zero_iff_of_nonneg hdiff_nonneg (hΦhat_int.sub hΦK_int)).mp hdiff_int
    filter_upwards [hzero] with z hz
    exact (sub_eq_zero.mp hz).symm
  have hstrict : StrictConvexOn ℝ K Φ := strictConvexOn_choquetEnergy hK_conv hu_bound hu_sep
  have hcoin_sub : ∀ z : K, ΦK z = Φhat z → z.val ∈ K.extremePoints ℝ := by
    intro z hzeq
    refine mem_extremePoints_iff_left.mpr ⟨z.property, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab,
      hmix⟩ ↦ ?_⟩
    by_contra hx₁z
    have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hx₁z (by rw [← hmix, h, ← add_smul, hab, one_smul])
    have hslt : Φ z.val < a * Φ x₁ + b * Φ x₂ := by
      simpa only [← hmix, smul_eq_mul] using hstrict.2 hx₁ hx₂ hx₁₂ ha hb hab
    have h1 : Φ x₁ ≤ Φhat ⟨x₁, hx₁⟩ := le_upperConcaveEnvelope hΦ_bdd ⟨x₁, hx₁⟩
    have h2 : Φ x₂ ≤ Φhat ⟨x₂, hx₂⟩ := le_upperConcaveEnvelope hΦ_bdd ⟨x₂, hx₂⟩
    have hconc := upperConcaveEnvelope_concave hK_conv hΦ_bdd ha.le hb.le hab
      (y₁ := ⟨x₁, hx₁⟩) (y₂ := ⟨x₂, hx₂⟩)
    have hz_mk : (⟨a • x₁ + b • x₂, hK_conv hx₁ hx₂ ha.le hb.le hab⟩ : K) = z := Subtype.ext hmix
    rw [hz_mk] at hconc
    have hΦ_lt : ΦK z < Φhat z := by
      calc
        ΦK z = Φ z.val := rfl
        _ < a * Φ x₁ + b * Φ x₂ := hslt
        _ ≤ a * Φhat ⟨x₁, hx₁⟩ + b * Φhat ⟨x₂, hx₂⟩ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha.le) (mul_le_mul_of_nonneg_left h2 hb.le)
        _ ≤ Φhat z := hconc
    linarith
  have hae_ext : ∀ᵐ z ∂ν, z ∈ (Subtype.val : K → E) ⁻¹' K.extremePoints ℝ := by
    filter_upwards [hae_eq] with z hz
    exact hcoin_sub z hz
  have hcompl_zero : ν ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ)ᶜ = 0 := ae_iff.mp hae_ext
  have hν_ext : ν ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) = 1 :=
    (prob_compl_eq_zero_iff hGδ.measurableSet).mp hcompl_zero
  exact ⟨ν, hν_prob, hGδ, hν_ext, hν_bary⟩

/-- **Choquet Integral Representation Theorem (subtype affine form)**: strengthens
`Convex.exists_measure_subtype_extremePoints_barycenter` to represent `x₀ ∈ K` for every
continuous affine functional `a : E →ᴬ[ℝ] ℝ`. -/
theorem exists_measure_subtype_extremePoints_affine_barycenter
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    [SecondCountableTopology K] {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ ν : Measure K,
      IsProbabilityMeasure ν ∧
      IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) ∧
      ν ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) = 1 ∧
      ∀ a : E →ᴬ[ℝ] ℝ, Integrable (fun y : K ↦ a y.val) ν ∧ a x₀ = ∫ y : K, a y.val ∂ν := by
  obtain ⟨ν, hν_prob, hGδ, hν_ext, hν_bary⟩ :=
    hK_conv.exists_measure_subtype_extremePoints_barycenter hK_comp hx₀
  exact ⟨ν, hν_prob, hGδ, hν_ext,
    integrable_and_integral_continuousAffineMap_of_strongDual ν x₀ hν_bary⟩

/-- **Choquet Integral Representation Theorem (ambient Borel pushforward form)**: pushes the
representing measure from `K` forward to `Measure E`, producing a Borel probability measure `ν` on
`E` with `MeasurableSet (K.extremePoints ℝ)`, `ν (K.extremePoints ℝ) = 1`, `ν Kᶜ = 0`, and
barycenter `x₀` for all `l : StrongDual ℝ E`. -/
theorem exists_measure_extremePoints_barycenter
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    [SecondCountableTopology K] {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ ν : Measure E,
      IsProbabilityMeasure ν ∧
      MeasurableSet (K.extremePoints ℝ) ∧
      ν (K.extremePoints ℝ) = 1 ∧
      ν Kᶜ = 0 ∧
      ∀ l : StrongDual ℝ E, Integrable l ν ∧ l x₀ = ∫ x, l x ∂ν := by
  obtain ⟨νK, hνK_prob, -, hνK_ext, hνK_bary⟩ :=
    hK_conv.exists_measure_subtype_extremePoints_barycenter hK_comp hx₀
  let ν : Measure E := νK.map Subtype.val
  have hval_meas : Measurable (Subtype.val : K → E) := measurable_subtypeVal
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hval_meas.aemeasurable).mpr hνK_prob
  have h_ext_meas : MeasurableSet (K.extremePoints ℝ) :=
    hK_conv.measurableSet_extremePoints hK_comp
  refine ⟨ν, hν_prob, h_ext_meas, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hval_meas h_ext_meas]
    exact hνK_ext
  · rw [Measure.map_apply hval_meas hK_comp.isClosed.measurableSet.compl]
    have hpre : (Subtype.val : K → E) ⁻¹' Kᶜ = ∅ := by
      ext y; simp
    simp [hpre]
  · intro l
    obtain ⟨hl_int, hl_val⟩ := hνK_bary l
    have hl_aesm : AEStronglyMeasurable (l : E → ℝ) ν := l.continuous.aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · exact (integrable_map_measure hl_aesm hval_meas.aemeasurable).mpr hl_int
    · rw [hl_val, integral_map hval_meas.aemeasurable hl_aesm]

/-- **Choquet Integral Representation Theorem (ambient affine pushforward form)**: extends
`Convex.exists_measure_extremePoints_barycenter` to all continuous affine maps `a : E →ᴬ[ℝ] ℝ`. -/
theorem exists_measure_extremePoints_affine_barycenter
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    [SecondCountableTopology K] {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ ν : Measure E,
      IsProbabilityMeasure ν ∧
      MeasurableSet (K.extremePoints ℝ) ∧
      ν (K.extremePoints ℝ) = 1 ∧
      ν Kᶜ = 0 ∧
      ∀ a : E →ᴬ[ℝ] ℝ, Integrable a ν ∧ a x₀ = ∫ x, a x ∂ν := by
  obtain ⟨ν, hν_prob, h_ext_meas, hν_ext, hν_compl, hν_bary⟩ :=
    hK_conv.exists_measure_extremePoints_barycenter hK_comp hx₀
  exact ⟨ν, hν_prob, h_ext_meas, hν_ext, hν_compl,
    integrable_and_integral_ambient_continuousAffineMap_of_strongDual ν x₀ hν_bary⟩

end ChoquetTheorem

/-! ### Section 4: Concrete Benchmark Witness and Sharpness Counterexamples -/

section Witnesses

private lemma extremePoints_Icc_zero_one :
    (Set.Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := by
  ext x
  simp only [mem_extremePoints, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, h⟩
    by_contra hx01
    push Not at hx01
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx01.1)
    have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx01.2
    have hseg : x ∈ openSegment ℝ (0 : ℝ) 1 :=
      ⟨1 - x, x, sub_pos.mpr hx_lt1, hx_pos, by ring, by simp⟩
    exact hx01.1 (h 0 (by norm_num) 1 (by norm_num) hseg).1.symm
  · rintro (rfl | rfl)
    · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rintro x₁ ⟨hx₁0, _⟩ x₂ ⟨hx₂0, _⟩ ⟨a, b, ha, hb, -, hmix⟩
      have hsum : a * x₁ + b * x₂ = 0 := by simpa [smul_eq_mul] using hmix
      exact ⟨by nlinarith, by nlinarith⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rintro x₁ ⟨_, hx₁1⟩ x₂ ⟨_, hx₂1⟩ ⟨a, b, ha, hb, hab, hmix⟩
      have hsum : a * x₁ + b * x₂ = 1 := by simpa [smul_eq_mul] using hmix
      exact ⟨by nlinarith, by nlinarith⟩

/-- Non-vacuity benchmark witness on `Fin 2 → ℝ`: on the unit square
`K = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)` with interior point `x₀ = ![1 / 2, 1 / 3]`,
the extreme points equal the four corners, `x₀ ∉ K.extremePoints ℝ`, and Choquet's theorem
produces a Borel probability measure supported on the four corners with barycenter `x₀`. -/
theorem choquetRepresentation_unitSquare_fin2 :
    let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    x₀ ∈ K ∧
      x₀ ∉ K.extremePoints ℝ ∧
      K.extremePoints ℝ = Set.pi Set.univ (fun _ ↦ ({0, 1} : Set ℝ)) ∧
      ∃ ν : Measure (Fin 2 → ℝ),
        IsProbabilityMeasure ν ∧
        MeasurableSet (K.extremePoints ℝ) ∧
        ν (K.extremePoints ℝ) = 1 ∧
        ν Kᶜ = 0 ∧
        ∀ l : StrongDual ℝ (Fin 2 → ℝ), Integrable l ν ∧ l x₀ = ∫ x, l x ∂ν := by
  dsimp only
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx₀ : x₀ ∈ K := fun i _ ↦ by fin_cases i <;> norm_num [x₀]
  have hext : K.extremePoints ℝ = Set.pi Set.univ fun _ ↦ ({0, 1} : Set ℝ) := by
    simp only [K, extremePoints_pi, extremePoints_Icc_zero_one]
  have hx₀_not : x₀ ∉ K.extremePoints ℝ := by
    rw [hext]
    intro h
    have h0 := h 0 (mem_univ 0)
    norm_num [x₀] at h0
  exact ⟨hx₀, hx₀_not, hext, hK_conv.exists_measure_extremePoints_barycenter hK_comp hx₀⟩

/-- `Set.univ : Set ℝ` has no extreme points. -/
theorem extremePoints_univ_real_eq_empty :
    (Set.univ : Set ℝ).extremePoints ℝ = ∅ := by
  ext x
  simp only [mem_extremePoints, mem_univ, true_and, mem_empty_iff_false, iff_false]
  intro h
  have hseg : x ∈ openSegment ℝ (x - 1) (x + 1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_eq_mul]; ring⟩
  have hlt := (h (x - 1) trivial (x + 1) trivial hseg).1
  linarith

/-- Sharpness counterexample (non-compact closed convex set): `Set.univ : Set ℝ` satisfies all
hypotheses of Choquet's theorem except compactness, and admits no probability measure giving full
measure `1` to `(Set.univ : Set ℝ).extremePoints ℝ`. -/
theorem no_probability_measure_on_extremePoints_univ_real :
    Convex ℝ (Set.univ : Set ℝ) ∧
      (Set.univ : Set ℝ).Nonempty ∧
      IsClosed (Set.univ : Set ℝ) ∧
      ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ((Set.univ : Set ℝ).extremePoints ℝ) = 1 := by
  refine ⟨convex_univ, Set.univ_nonempty, isClosed_univ, ?_⟩
  rintro ⟨ν, -, h1⟩
  rw [extremePoints_univ_real_eq_empty, measure_empty] at h1
  norm_num at h1

/-- Sharpness counterexample (open half-line): `Set.Ioi (0 : ℝ)` is convex and nonempty, yet has
empty extreme points and admits no probability measure giving full measure `1` to
`(Set.Ioi (0 : ℝ)).extremePoints ℝ`. -/
theorem no_probability_measure_on_extremePoints_Ioi_real :
    Convex ℝ (Set.Ioi (0 : ℝ)) ∧
      (Set.Ioi (0 : ℝ)).Nonempty ∧
      ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ((Set.Ioi (0 : ℝ)).extremePoints ℝ) = 1 := by
  refine ⟨convex_Ioi 0, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨ν, -, h1⟩
  have hext : (Set.Ioi (0 : ℝ)).extremePoints ℝ = ∅ := by
    ext x
    simp only [mem_extremePoints, mem_Ioi, mem_empty_iff_false, iff_false]
    rintro ⟨hx, h⟩
    have hseg : x ∈ openSegment ℝ (x / 2) (3 * x / 2) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_eq_mul]; ring⟩
    have hlt := (h (x / 2) (by linarith) (3 * x / 2) (by linarith) hseg).1
    linarith
  rw [hext, measure_empty] at h1
  norm_num at h1

/-- Sharpness counterexample (bounded non-closed convex set): `Set.Ioo (0 : ℝ) 1` is bounded,
convex, and nonempty, yet lacks closedness (hence compactness), has empty extreme points, and
admits no probability measure giving full measure `1` to `(Set.Ioo (0 : ℝ) 1).extremePoints ℝ`. -/
theorem no_probability_measure_on_extremePoints_Ioo_real :
    Convex ℝ (Set.Ioo (0 : ℝ) 1) ∧
      (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      Bornology.IsBounded (Set.Ioo (0 : ℝ) 1) ∧
      ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ((Set.Ioo (0 : ℝ) 1).extremePoints ℝ) = 1 := by
  refine ⟨convex_Ioo 0 1, ⟨1 / 2, by norm_num⟩, Metric.isBounded_Ioo 0 1, ?_⟩
  rintro ⟨ν, -, h1⟩
  have hext : (Set.Ioo (0 : ℝ) 1).extremePoints ℝ = ∅ := by
    ext x
    simp only [mem_extremePoints, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx0, hx1⟩, h⟩
    let δ : ℝ := min x (1 - x) / 2
    have hδ_pos : 0 < δ := by
      have hmin : 0 < min x (1 - x) := lt_min hx0 (sub_pos.mpr hx1)
      dsimp [δ]; linarith
    have hx_sub : x - δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have hle1 : δ ≤ x / 2 := by dsimp [δ]; linarith [min_le_left x (1 - x)]
      have hle2 : δ ≤ (1 - x) / 2 := by dsimp [δ]; linarith [min_le_right x (1 - x)]
      exact ⟨by linarith, by linarith⟩
    have hx_add : x + δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have hle1 : δ ≤ x / 2 := by dsimp [δ]; linarith [min_le_left x (1 - x)]
      have hle2 : δ ≤ (1 - x) / 2 := by dsimp [δ]; linarith [min_le_right x (1 - x)]
      exact ⟨by linarith, by linarith⟩
    have hseg : x ∈ openSegment ℝ (x - δ) (x + δ) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_eq_mul]; ring⟩
    have hlt := (h (x - δ) hx_sub (x + δ) hx_add hseg).1
    linarith
  rw [hext, measure_empty] at h1
  norm_num at h1

/-- Sharpness counterexample (unbounded closed convex set with a nonempty extreme-point set):
`Set.Ici (0 : ℝ)` is closed, convex, and nonempty with `(Set.Ici (0 : ℝ)).extremePoints ℝ = {0}`,
yet no Borel probability measure on `ℝ` supported on `{0}` has barycenter `1 ∈ Set.Ici (0 : ℝ)`.
-/
theorem no_barycenter_measure_on_extremePoints_Ici_real :
    Convex ℝ (Set.Ici (0 : ℝ)) ∧
      IsClosed (Set.Ici (0 : ℝ)) ∧
      (1 : ℝ) ∈ Set.Ici (0 : ℝ) ∧
      (Set.Ici (0 : ℝ)).extremePoints ℝ = {0} ∧
      ¬ ∃ ν : Measure ℝ,
        IsProbabilityMeasure ν ∧
        ν ((Set.Ici (0 : ℝ)).extremePoints ℝ) = 1 ∧
        ∀ l : StrongDual ℝ ℝ, Integrable l ν ∧ l 1 = ∫ x, l x ∂ν := by
  have hext : (Set.Ici (0 : ℝ)).extremePoints ℝ = {0} := by
    ext x
    simp only [mem_extremePoints, mem_Ici, mem_singleton_iff]
    constructor
    · rintro ⟨hx, h⟩
      by_contra hx0
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hseg : x ∈ openSegment ℝ (x / 2) (3 * x / 2) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_eq_mul]; ring⟩
      have heq := (h (x / 2) (by linarith) (3 * x / 2) (by linarith) hseg).1
      linarith
    · rintro rfl
      refine ⟨le_rfl, ?_⟩
      rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, -, hmix⟩
      have hsum : a * x₁ + b * x₂ = 0 := by simpa [smul_eq_mul] using hmix
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨convex_Ici 0, isClosed_Ici, by norm_num, hext, ?_⟩
  rintro ⟨ν, hν_prob, hν_ext, hν_bary⟩
  rw [hext] at hν_ext
  have hcompl : ν ({0}ᶜ) = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton 0)).mpr hν_ext
  have hae : ∀ᵐ x ∂ν, x = 0 := ae_iff.mpr (by simpa [compl_def] using hcompl)
  have hid := (hν_bary (ContinuousLinearMap.id ℝ ℝ)).2
  have hint0 : ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) x ∂ν = 0 := by
    calc
      ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) x ∂ν = ∫ _ : ℝ, (0 : ℝ) ∂ν :=
        integral_congr_ae (hae.mono fun x hx ↦ by simp [hx])
      _ = 0 := integral_zero _ _
  rw [hint0, ContinuousLinearMap.id_apply] at hid
  norm_num at hid

/-- Non-convexity witness: `{0, 2} : Set ℝ` is compact and nonempty yet fails `Convex ℝ`, with
midpoint `1 ∈ openSegment ℝ (0 : ℝ) 2` lying outside `{0, 2}`. -/
theorem not_convex_pair_zero_two_real :
    IsCompact ({0, 2} : Set ℝ) ∧
      ({0, 2} : Set ℝ).Nonempty ∧
      ¬ Convex ℝ ({0, 2} : Set ℝ) ∧
      (1 : ℝ) ∈ openSegment ℝ (0 : ℝ) 2 ∧
      (1 : ℝ) ∉ ({0, 2} : Set ℝ) := by
  have hcomp : IsCompact ({0, 2} : Set ℝ) := Set.Finite.isCompact (by simp)
  have hne : ({0, 2} : Set ℝ).Nonempty := ⟨0, by simp⟩
  have hseg : (1 : ℝ) ∈ openSegment ℝ (0 : ℝ) 2 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hnot : (1 : ℝ) ∉ ({0, 2} : Set ℝ) := by norm_num
  have hnc : ¬ Convex ℝ ({0, 2} : Set ℝ) := fun h ↦
    hnot (h.openSegment_subset (by simp) (by simp) hseg)
  exact ⟨hcomp, hne, hnc, hseg, hnot⟩

end Witnesses

end Convex
