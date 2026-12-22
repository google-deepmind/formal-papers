module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import TauCeti.GroupTheory.HaagerupProperty.Basic

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.GroupTheory.Amenable.HaagerupProperty.Basic
import Mathlib.Analysis.Real.Cardinality
import TauCeti.GroupTheory.HaagerupProperty.FreeGroup

/-!
# Sequential, Conditionally Negative-Definite, Hilbert, and Word-Length Characterizations

This module establishes the countable-group equivalence theory, word-length asymptotics, and
countability sharpness for the Haagerup property (`TauCeti.HasHaagerupProperty`), formalized under
standard Lean axioms:

1. **Sequential approximations, proper symmetric CND functions, and Hilbert realizations**:
   `PaperLib.HaagerupProperty.IsSequentialHaagerupApprox`,
   `PaperLib.HaagerupProperty.IsNormalizedSequentialHaagerupApprox`,
   `PaperLib.HaagerupProperty.HasSequentialHaagerup`,
   `PaperLib.HaagerupProperty.IsProperSymmetricCND`,
   `PaperLib.HaagerupProperty.HasProperSymmetricCND`,
   `PaperLib.HaagerupProperty.IsHaagerupRealization`,
   `PaperLib.HaagerupProperty.IsHaagerupHilbertMap`, together with unconditional normalization,
   basepoint shifting, and the implications
   `HasProperSymmetricCND G → HasSequentialHaagerup G → HasHaagerupProperty G` for arbitrary
   discrete groups.
2. **Cherix–Cowling–Jolissaint–Julg–Valette six-way equivalence on countable groups**:
   `PaperLib.HaagerupProperty.hasHaagerupProperty_countable_tfae` and pairwise `iff`s equating
   `HasHaagerupProperty G`, normalized and unnormalized sequential approximations, proper symmetric
   conditionally negative-definite functions (with or without `ψ 1 = 0`), and proper
   left-invariant Hilbert squared-distance realizations on any `[Countable G]`.
3. **Word-length filter bridge on finitely generated groups**: for any finite generating subset
   `A ⊆ G` (`Subgroup.closure A = ⊤`, `A.Finite`), `Filter.comap (Group.wordLength A) atTop`
   coincides with `cofinite : Filter G`, identifying decay or divergence in word length with decay
   or divergence outside finite subsets.
4. **Explicit witnesses and countability sharpness**: explicit Hilbert squared-distance realization
   on `Multiplicative ℤ`, sequential and proper CND consequences on countable free groups, and the
   uncountable Boolean group `Multiplicative (⨁ _ : ℝ, ZMod 2)` satisfying `HasHaagerupProperty`
   (since every finitely generated subgroup is finite) while admitting no proper function, proper
   symmetric CND function, or sequential Haagerup approximation.

## Main definitions

* `PaperLib.HaagerupProperty.IsSequentialHaagerupApprox`: unnormalized sequential $c_0$
  positive-definite approximation converging pointwise to $1$.
* `PaperLib.HaagerupProperty.IsNormalizedSequentialHaagerupApprox`: sequential Haagerup
  approximation normalized by `φ n 1 = 1`.
* `PaperLib.HaagerupProperty.HasSequentialHaagerup`: existence of a sequential Haagerup
  approximation on a discrete group `G`.
* `PaperLib.HaagerupProperty.IsProperSymmetricCND`: proper symmetric conditionally
  negative-definite function `ψ : G → ℝ`.
* `PaperLib.HaagerupProperty.HasProperSymmetricCND`: existence of a proper symmetric
  conditionally negative-definite function on a discrete group `G`.
* `PaperLib.HaagerupProperty.IsHaagerupRealization`: proper left-invariant squared-distance
  realization `ψ (h⁻¹ * g) = ‖R g - R h‖ ^ 2` with `R 1 = 0`.
* `PaperLib.HaagerupProperty.IsHaagerupHilbertMap`: proper `G`-invariant squared-distance map
  `R : G → H` with `R 1 = 0`.

## Main results

* `PaperLib.HaagerupProperty.hasSequentialHaagerup_iff_exists_normalized`,
  `PaperLib.HaagerupProperty.hasProperSymmetricCND_iff_exists_map_one_zero`,
  `PaperLib.HaagerupProperty.IsProperSymmetricCND.nonneg_of_map_one_zero`,
  `PaperLib.HaagerupProperty.isHaagerupRealization_norm_sq_iff_isHaagerupHilbertMap`:
  normalization, basepoint shifting, and realization equivalence.
* `PaperLib.HaagerupProperty.IsProperSymmetricCND.isSequentialHaagerupApprox_exp`,
  `PaperLib.HaagerupProperty.HasProperSymmetricCND.hasSequentialHaagerup`,
  `PaperLib.HaagerupProperty.HasSequentialHaagerup.hasHaagerupProperty`,
  `PaperLib.HaagerupProperty.HasProperSymmetricCND.hasHaagerupProperty`:
  unconditional Schoenberg and sequential implications for arbitrary discrete groups.
* `PaperLib.HaagerupProperty.exists_isProperSymmetricCND_of_countable`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_countable_tfae`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_iff_hasSequentialHaagerup`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_iff_hasProperSymmetricCND`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_iff_exists_isHaagerupHilbertMap`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_iff_exists_isHaagerupRealization`:
  Cherix–Cowling–Jolissaint–Julg–Valette equivalences on countable discrete groups.
* `PaperLib.HaagerupProperty.countable_of_closure_eq_top_of_finite`,
  `PaperLib.HaagerupProperty.comap_wordLength_atTop_eq_cofinite`,
  `PaperLib.HaagerupProperty.tendsto_wordLength_atTop_iff_tendsto_cofinite`:
  word-length filter bridge on finitely generated groups.
* `PaperLib.HaagerupProperty.isHaagerupRealization_multiplicative_int`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_multiplicative_int`,
  `PaperLib.HaagerupProperty.hasProperSymmetricCND_freeGroup`,
  `PaperLib.HaagerupProperty.hasSequentialHaagerup_freeGroup`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_multiplicative_directSum_real_zmod_two`,
  `PaperLib.HaagerupProperty.not_hasProperSymmetricCND_multiplicative_directSum_real_zmod_two`,
  `PaperLib.HaagerupProperty.not_hasSequentialHaagerup_multiplicative_directSum_real_zmod_two`:
  explicit realizations on `Multiplicative ℤ` and countable free groups, and countability
  sharpness on `Multiplicative (⨁ _ : ℝ, ZMod 2)`.

## References

* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg, and A. Valette, *Groups with the Haagerup
  Property: Gromov's a-T-menability*, Progress in Mathematics, Birkhäuser, Basel (2001),
  doi:10.1007/978-3-0348-8237-8.
* Shubhabrata Das, Partha Sarathi Ghosh, *Stability of Haagerup property under graph product*,
  arXiv:2602.03568 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TauCeti
open scoped ComplexConjugate ComplexOrder DirectSum Matrix RealInnerProductSpace

namespace PaperLib.HaagerupProperty

/-! ### Sequential Haagerup approximations -/

section SequentialApprox
variable {G : Type*} [Group G]

/-- A sequence `φ : ℕ → G → ℂ` is an **(unnormalized) sequential Haagerup approximation** on `G` if
each `φ n` is positive definite (`(g, h) ↦ φ n (g⁻¹ * h)` is positive semidefinite) and vanishes at
infinity (`Tendsto (φ n) cofinite (𝓝 0)`), and `φ n g → 1` as `n → ∞` for every `g : G`. -/
def IsSequentialHaagerupApprox (φ : ℕ → G → ℂ) : Prop :=
  (∀ n, (Matrix.of fun g h : G ↦ φ n (g⁻¹ * h)).PosSemidef) ∧
    (∀ n, Tendsto (φ n) cofinite (𝓝 0)) ∧
    (∀ g : G, Tendsto (fun n ↦ φ n g) atTop (𝓝 1))

/-- Definitional unfolding of `PaperLib.HaagerupProperty.IsSequentialHaagerupApprox`. -/
theorem isSequentialHaagerupApprox_def (φ : ℕ → G → ℂ) :
    IsSequentialHaagerupApprox φ =
      ((∀ n, (Matrix.of fun g h : G ↦ φ n (g⁻¹ * h)).PosSemidef) ∧
        (∀ n, Tendsto (φ n) cofinite (𝓝 0)) ∧
        (∀ g : G, Tendsto (fun n ↦ φ n g) atTop (𝓝 1))) := by rfl

/-- Characterization of `PaperLib.HaagerupProperty.IsSequentialHaagerupApprox`. -/
@[grind =]
theorem isSequentialHaagerupApprox_iff {φ : ℕ → G → ℂ} :
    IsSequentialHaagerupApprox φ ↔
      (∀ n, (Matrix.of fun g h : G ↦ φ n (g⁻¹ * h)).PosSemidef) ∧
        (∀ n, Tendsto (φ n) cofinite (𝓝 0)) ∧
        (∀ g : G, Tendsto (fun n ↦ φ n g) atTop (𝓝 1)) := by rfl

/-- A sequence `φ : ℕ → G → ℂ` is a **normalized sequential Haagerup approximation** on `G` if it
is a sequential Haagerup approximation and `φ n 1 = 1` for every `n : ℕ`. -/
def IsNormalizedSequentialHaagerupApprox (φ : ℕ → G → ℂ) : Prop :=
  IsSequentialHaagerupApprox φ ∧ ∀ n, φ n 1 = 1

/-- Definitional unfolding of `PaperLib.HaagerupProperty.IsNormalizedSequentialHaagerupApprox`. -/
theorem isNormalizedSequentialHaagerupApprox_def (φ : ℕ → G → ℂ) :
    IsNormalizedSequentialHaagerupApprox φ =
      (IsSequentialHaagerupApprox φ ∧ ∀ n, φ n 1 = 1) := by rfl

/-- Characterization of `PaperLib.HaagerupProperty.IsNormalizedSequentialHaagerupApprox`. -/
@[grind =]
theorem isNormalizedSequentialHaagerupApprox_iff {φ : ℕ → G → ℂ} :
    IsNormalizedSequentialHaagerupApprox φ ↔
      IsSequentialHaagerupApprox φ ∧ ∀ n, φ n 1 = 1 := by rfl
end SequentialApprox

/-- A discrete group `G` has the **sequential Haagerup property** if it admits a sequential
Haagerup approximation `φ : ℕ → G → ℂ`. -/
def HasSequentialHaagerup (G : Type*) [Group G] : Prop :=
  ∃ φ : ℕ → G → ℂ, IsSequentialHaagerupApprox φ

/-- Definitional unfolding of `PaperLib.HaagerupProperty.HasSequentialHaagerup`. -/
theorem hasSequentialHaagerup_def (G : Type*) [Group G] :
    HasSequentialHaagerup G = ∃ φ : ℕ → G → ℂ, IsSequentialHaagerupApprox φ := by rfl

section HasSequentialHaagerupAPI
variable {G : Type*} [Group G]

/-- Characterization of `PaperLib.HaagerupProperty.HasSequentialHaagerup`. -/
@[grind =]
theorem hasSequentialHaagerup_iff :
    HasSequentialHaagerup G ↔ ∃ φ : ℕ → G → ℂ, IsSequentialHaagerupApprox φ := by rfl

/-- On any discrete group `G`, admitting an unnormalized sequential Haagerup approximation is
equivalent to admitting a normalized sequential Haagerup approximation (`∀ n, φ n 1 = 1`). -/
theorem hasSequentialHaagerup_iff_exists_normalized :
    HasSequentialHaagerup G ↔ ∃ φ : ℕ → G → ℂ, IsNormalizedSequentialHaagerupApprox φ := by
  refine ⟨fun ⟨φ, hpd, hlim, hpt⟩ ↦ ?_, fun ⟨φ, hφ, _⟩ ↦ ⟨φ, hφ⟩⟩
  have h1_real (n : ℕ) : 0 ≤ (φ n 1).re ∧ φ n 1 = ((φ n 1).re : ℂ) := by
    have hdiag : 0 ≤ φ n 1 := by simpa using (hpd n).diag_nonneg (i := (1 : G))
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hdiag
    exact ⟨hre, Complex.ext rfl him.symm⟩
  have hre_lim : Tendsto (fun n ↦ (φ n 1).re) atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto' 1 1 Complex.one_re).comp (hpt 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hre_lim (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let ψ : ℕ → G → ℂ := fun k g ↦ ((φ (k + N) 1).re)⁻¹ • φ (k + N) g
  refine ⟨ψ, ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun g ↦ ?_⟩, fun k ↦ ?_⟩⟩
  · have hpos : (0 : ℝ) < (φ (k + N) 1).re :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans (hN (k + N) (Nat.le_add_left N k))
    convert (hpd (k + N)).smul (inv_nonneg.mpr hpos.le) using 1
    ext x y; simp [ψ, Matrix.smul_apply]
  · simpa only [ψ, smul_zero] using (hlim (k + N)).const_smul (((φ (k + N) 1).re)⁻¹)
  · have hshift_re : Tendsto (fun k ↦ ((φ (k + N) 1).re)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have hsub : Tendsto (fun k ↦ (φ (k + N) 1).re) atTop (𝓝 1) :=
        (tendsto_add_atTop_iff_nat N).mpr hre_lim
      simpa only [inv_one] using hsub.inv₀ one_ne_zero
    have hshift_g : Tendsto (fun k ↦ φ (k + N) g) atTop (𝓝 1) :=
      (tendsto_add_atTop_iff_nat N).mpr (hpt g)
    simpa only [ψ, one_smul] using hshift_re.smul hshift_g
  · let r : ℝ := (φ (k + N) 1).re
    have hpos : (0 : ℝ) < r :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans (hN (k + N) (Nat.le_add_left N k))
    have hr_eq : φ (k + N) 1 = (r : ℂ) := (h1_real (k + N)).2
    change r⁻¹ • φ (k + N) 1 = 1
    rw [hr_eq, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one]
end HasSequentialHaagerupAPI

/-! ### Proper symmetric conditionally negative-definite functions and Hilbert realizations -/

section ProperCND
variable {G : Type*} [Group G]

/-- A real-valued function `ψ : G → ℝ` is **proper symmetric conditionally negative definite** if
the left-invariant kernel `(g, h) ↦ ψ (h⁻¹ * g)` is conditionally negative definite, `ψ g⁻¹ = ψ g`
for all `g : G`, and `ψ` tends to `+∞` along the cofinite filter on `G`. -/
def IsProperSymmetricCND (ψ : G → ℝ) : Prop :=
  IsConditionallyNegDef (fun g h : G ↦ ψ (h⁻¹ * g)) ∧
    (∀ g : G, ψ g⁻¹ = ψ g) ∧ Tendsto ψ cofinite atTop

/-- Definitional unfolding of `PaperLib.HaagerupProperty.IsProperSymmetricCND`. -/
theorem isProperSymmetricCND_def (ψ : G → ℝ) :
    IsProperSymmetricCND ψ = (IsConditionallyNegDef (fun g h : G ↦ ψ (h⁻¹ * g)) ∧
      (∀ g : G, ψ g⁻¹ = ψ g) ∧ Tendsto ψ cofinite atTop) := by rfl

/-- Characterization of `PaperLib.HaagerupProperty.IsProperSymmetricCND`. -/
@[grind =]
theorem isProperSymmetricCND_iff {ψ : G → ℝ} :
    IsProperSymmetricCND ψ ↔ IsConditionallyNegDef (fun g h : G ↦ ψ (h⁻¹ * g)) ∧
      (∀ g : G, ψ g⁻¹ = ψ g) ∧ Tendsto ψ cofinite atTop := by rfl

/-- Symmetry `ψ g⁻¹ = ψ g` identifies `(g, h) ↦ ψ (g⁻¹ * h)` with `(g, h) ↦ ψ (h⁻¹ * g)`, so both
Toeplitz kernels are conditionally negative definite. -/
theorem IsProperSymmetricCND.isConditionallyNegDef_inv_mul {ψ : G → ℝ}
    (hψ : IsProperSymmetricCND ψ) : IsConditionallyNegDef (fun g h : G ↦ ψ (g⁻¹ * h)) :=
  hψ.1.congr fun g h ↦ by
    have hinv : g⁻¹ * h = (h⁻¹ * g)⁻¹ := by group
    rw [hinv, hψ.2.1]

/-- Every proper symmetric conditionally negative-definite function achieves its global minimum at
`1 : G`: `ψ 1 ≤ ψ g` for all `g : G`. -/
theorem IsProperSymmetricCND.le_apply {ψ : G → ℝ} (hψ : IsProperSymmetricCND ψ) (g : G) :
    ψ 1 ≤ ψ g := by
  have hc : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 := by simp [Fin.sum_univ_two]
  have hle := hψ.1.fin_sum_nonpos (![1, g] : Fin 2 → G) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one,
    one_mul, inv_mul_cancel, hψ.2.1 g] at hle
  linarith

/-- If `ψ : G → ℝ` is proper symmetric conditionally negative definite and `ψ 1 = 0`, then
`0 ≤ ψ g` for every `g : G`. -/
theorem IsProperSymmetricCND.nonneg_of_map_one_zero {ψ : G → ℝ} (hψ : IsProperSymmetricCND ψ)
    (h1 : ψ 1 = 0) (g : G) : 0 ≤ ψ g :=
  h1 ▸ hψ.le_apply g
end ProperCND

/-- A discrete group `G` admits a proper symmetric conditionally negative-definite function
`ψ : G → ℝ`. -/
def HasProperSymmetricCND (G : Type*) [Group G] : Prop :=
  ∃ ψ : G → ℝ, IsProperSymmetricCND ψ

/-- Definitional unfolding of `PaperLib.HaagerupProperty.HasProperSymmetricCND`. -/
theorem hasProperSymmetricCND_def (G : Type*) [Group G] :
    HasProperSymmetricCND G = ∃ ψ : G → ℝ, IsProperSymmetricCND ψ := by rfl

section RealizationAPI
variable {G : Type*} [Group G]

/-- Characterization of `PaperLib.HaagerupProperty.HasProperSymmetricCND`. -/
@[grind =]
theorem hasProperSymmetricCND_iff :
    HasProperSymmetricCND G ↔ ∃ ψ : G → ℝ, IsProperSymmetricCND ψ := by rfl

/-- Replacing `ψ` by `g ↦ ψ g - ψ 1` normalizes any proper symmetric conditionally
negative-definite function to vanish at `1 : G`. -/
theorem hasProperSymmetricCND_iff_exists_map_one_zero :
    HasProperSymmetricCND G ↔ ∃ ψ : G → ℝ, IsProperSymmetricCND ψ ∧ ψ 1 = 0 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨fun g ↦ ψ g - ψ 1, ⟨?_, fun g ↦ by dsimp only; rw [hψ.2.1 g], ?_⟩,
    sub_self (ψ 1)⟩, fun ⟨ψ, hψ, _⟩ ↦ ⟨ψ, hψ⟩⟩
  · exact (hψ.1.add (isConditionallyNegDef_const (-ψ 1))).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right cofinite (-ψ 1) hψ.2.2

/-- A map `R : G → H` into a seminormed group realizes a proper function `ψ : G → ℝ` as a
left-invariant squared distance if `R 1 = 0`, `ψ (h⁻¹ * g) = ‖R g - R h‖ ^ 2` for all `g, h : G`,
and `ψ` tends to `+∞` along `cofinite`. -/
def IsHaagerupRealization {H : Type*} [SeminormedAddCommGroup H] (ψ : G → ℝ) (R : G → H) : Prop :=
  R 1 = 0 ∧ (∀ g h : G, ψ (h⁻¹ * g) = ‖R g - R h‖ ^ 2) ∧ Tendsto ψ cofinite atTop

/-- Definitional unfolding of `PaperLib.HaagerupProperty.IsHaagerupRealization`. -/
theorem isHaagerupRealization_def {H : Type*} [SeminormedAddCommGroup H] (ψ : G → ℝ) (R : G → H) :
    IsHaagerupRealization ψ R =
      (R 1 = 0 ∧ (∀ g h : G, ψ (h⁻¹ * g) = ‖R g - R h‖ ^ 2) ∧ Tendsto ψ cofinite atTop) := by rfl

/-- Characterization of `PaperLib.HaagerupProperty.IsHaagerupRealization`. -/
@[grind =]
theorem isHaagerupRealization_iff {H : Type*} [SeminormedAddCommGroup H] {ψ : G → ℝ} {R : G → H} :
    IsHaagerupRealization ψ R ↔
      R 1 = 0 ∧ (∀ g h : G, ψ (h⁻¹ * g) = ‖R g - R h‖ ^ 2) ∧ Tendsto ψ cofinite atTop := by rfl

/-- Every realized squared-distance function `ψ` vanishes at `1 : G`. -/
theorem IsHaagerupRealization.map_one {H : Type*} [SeminormedAddCommGroup H] {ψ : G → ℝ}
    {R : G → H} (hR : IsHaagerupRealization ψ R) : ψ 1 = 0 := by
  simpa using hR.2.1 1 1

/-- Every realized squared-distance function satisfies `ψ g = ‖R g‖ ^ 2`. -/
theorem IsHaagerupRealization.eq_norm_sq {H : Type*} [SeminormedAddCommGroup H] {ψ : G → ℝ}
    {R : G → H} (hR : IsHaagerupRealization ψ R) (g : G) : ψ g = ‖R g‖ ^ 2 := by
  simpa [hR.1] using hR.2.1 g 1

/-- Every realized squared-distance function is nonnegative. -/
theorem IsHaagerupRealization.nonneg {H : Type*} [SeminormedAddCommGroup H] {ψ : G → ℝ}
    {R : G → H} (hR : IsHaagerupRealization ψ R) (g : G) : 0 ≤ ψ g := by
  rw [hR.eq_norm_sq g]; positivity

/-- Every realized squared-distance function is symmetric (`ψ g⁻¹ = ψ g`). -/
theorem IsHaagerupRealization.symm {H : Type*} [SeminormedAddCommGroup H] {ψ : G → ℝ}
    {R : G → H} (hR : IsHaagerupRealization ψ R) (g : G) : ψ g⁻¹ = ψ g := by
  have h1g := hR.2.1 1 g
  rw [mul_one, hR.1, zero_sub, norm_neg, ← hR.eq_norm_sq g] at h1g
  exact h1g

/-- When `H` is a real inner-product space, any function `ψ : G → ℝ` admitting an
`IsHaagerupRealization ψ R` is proper, symmetric, and conditionally negative definite. -/
theorem IsHaagerupRealization.isProperSymmetricCND {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ψ : G → ℝ} {R : G → H} (hR : IsHaagerupRealization ψ R) :
    IsProperSymmetricCND ψ :=
  ⟨(isConditionallyNegDef_norm_sub_sq.comp R).congr fun g h ↦ (hR.2.1 g h).symm,
    hR.symm, hR.2.2⟩

/-- A map `R : G → H` is a **proper `G`-invariant squared-distance map** if `R 1 = 0`,
`‖R (f * g) - R (f * h)‖ ^ 2 = ‖R g - R h‖ ^ 2` for all `f, g, h : G`, and `g ↦ ‖R g‖ ^ 2` tends
to `+∞` along `cofinite`. -/
def IsHaagerupHilbertMap {H : Type*} [SeminormedAddCommGroup H] (R : G → H) : Prop :=
  R 1 = 0 ∧ (∀ f g h : G, ‖R (f * g) - R (f * h)‖ ^ 2 = ‖R g - R h‖ ^ 2) ∧
    Tendsto (fun g ↦ ‖R g‖ ^ 2) cofinite atTop

/-- Definitional unfolding of `PaperLib.HaagerupProperty.IsHaagerupHilbertMap`. -/
theorem isHaagerupHilbertMap_def {H : Type*} [SeminormedAddCommGroup H] (R : G → H) :
    IsHaagerupHilbertMap R =
      (R 1 = 0 ∧ (∀ f g h : G, ‖R (f * g) - R (f * h)‖ ^ 2 = ‖R g - R h‖ ^ 2) ∧
        Tendsto (fun g ↦ ‖R g‖ ^ 2) cofinite atTop) := by rfl

/-- Characterization of `PaperLib.HaagerupProperty.IsHaagerupHilbertMap`. -/
@[grind =]
theorem isHaagerupHilbertMap_iff {H : Type*} [SeminormedAddCommGroup H] {R : G → H} :
    IsHaagerupHilbertMap R ↔
      R 1 = 0 ∧ (∀ f g h : G, ‖R (f * g) - R (f * h)‖ ^ 2 = ‖R g - R h‖ ^ 2) ∧
        Tendsto (fun g ↦ ‖R g‖ ^ 2) cofinite atTop := by rfl

/-- `R : G → H` realizes `g ↦ ‖R g‖ ^ 2` via `IsHaagerupRealization` if and only if `R` is a proper
`G`-invariant squared-distance map (`IsHaagerupHilbertMap R`). -/
theorem isHaagerupRealization_norm_sq_iff_isHaagerupHilbertMap {H : Type*}
    [SeminormedAddCommGroup H] {R : G → H} :
    IsHaagerupRealization (fun g ↦ ‖R g‖ ^ 2) R ↔ IsHaagerupHilbertMap R := by
  refine ⟨fun ⟨hR1, hdist, hlim⟩ ↦ ⟨hR1, fun f g h ↦ ?_, hlim⟩,
    fun ⟨hR1, hinv, hlim⟩ ↦ ⟨hR1, fun g h ↦ ?_, hlim⟩⟩
  · have hmul : (f * h)⁻¹ * (f * g) = h⁻¹ * g := by group
    rw [← hdist (f * g) (f * h), hmul, hdist g h]
  · have h := hinv h⁻¹ g h
    rwa [inv_mul_cancel, hR1, sub_zero] at h
end RealizationAPI

/-! ### Unconditional Schoenberg and sequential implications on arbitrary groups -/

section UnconditionalImplications
variable {G : Type*} [Group G]

/-- **Schoenberg exponential sequence.** If `ψ : G → ℝ` is proper symmetric conditionally negative
definite with `ψ 1 = 0`, then `φ_n(g) = exp(-ψ(g) / (n + 1))` is a normalized sequential Haagerup
approximation on `G`. -/
theorem IsProperSymmetricCND.isSequentialHaagerupApprox_exp {ψ : G → ℝ}
    (hψ : IsProperSymmetricCND ψ) (h1 : ψ 1 = 0) :
    IsNormalizedSequentialHaagerupApprox
      (fun n g ↦ (Real.exp (-ψ g / (n + 1 : ℝ)) : ℂ)) := by
  refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_, fun g ↦ ?_⟩, fun n ↦ ?_⟩
  · have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have heq : (Matrix.of fun g h : G ↦ (Real.exp (-ψ (g⁻¹ * h) / (n + 1 : ℝ)) : ℂ)) =
        fun g h : G ↦ (Real.exp (-(((n : ℝ) + 1)⁻¹ * ψ (g⁻¹ * h))) : ℂ) := by
      ext g h; simp only [Matrix.of_apply, Complex.ofReal_inj]
      congr 1; ring
    rw [heq]
    exact hψ.isConditionallyNegDef_inv_mul.posSemidef_exp_of_nonneg hpos
  · have hscale : Tendsto (fun g : G ↦ -ψ g / (n + 1 : ℝ)) cofinite atBot := by
      have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hmul : Tendsto (fun g : G ↦ ψ g * ((n : ℝ) + 1)⁻¹) cofinite atTop :=
        hψ.2.2.atTop_mul_const hc
      exact (tendsto_neg_atTop_atBot.comp hmul).congr fun g ↦ by
        simp only [Function.comp_apply]; ring
    exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
      (Real.tendsto_exp_atBot.comp hscale)
  · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun n : ℕ ↦ -ψ g / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    exact (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).comp
      ((Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp hdiv)
  · dsimp only
    rw [h1, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one]

/-- Every discrete group admitting a proper symmetric conditionally negative-definite function has
the sequential Haagerup property (without any countability assumption). -/
theorem HasProperSymmetricCND.hasSequentialHaagerup (h : HasProperSymmetricCND G) :
    HasSequentialHaagerup G := by
  obtain ⟨ψ, hψ, h1⟩ := hasProperSymmetricCND_iff_exists_map_one_zero.mp h
  exact ⟨_, (hψ.isSequentialHaagerupApprox_exp h1).1⟩

/-- Every discrete group with the sequential Haagerup property has the net Haagerup property
(without any countability assumption). -/
theorem HasSequentialHaagerup.hasHaagerupProperty (h : HasSequentialHaagerup G) :
    HasHaagerupProperty G := by
  obtain ⟨φ, ⟨hpd, hlim, hpt⟩, h1⟩ := hasSequentialHaagerup_iff_exists_normalized.mp h
  refine hasHaagerupProperty_iff.mpr fun F ε hε ↦ ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ g ∈ F, ‖φ n g - 1‖ < ε := by
    refine (eventually_all_finset F).mpr fun g _ ↦ ?_
    filter_upwards [hpt g (Metric.ball_mem_nhds 1 hε)] with n hn
    rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hn
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨φ n, hpd n, h1 n, hlim n, hn⟩

/-- Every discrete group admitting a proper symmetric conditionally negative-definite function has
the Haagerup property (without any countability assumption). -/
theorem HasProperSymmetricCND.hasHaagerupProperty (h : HasProperSymmetricCND G) :
    HasHaagerupProperty G :=
  h.hasSequentialHaagerup.hasHaagerupProperty
end UnconditionalImplications

/-! ### Cherix–Cowling–Jolissaint–Julg–Valette six-way equivalence on countable groups -/

section CountableEquivalences
universe u

/-- **Construction of a proper symmetric CND function on a countable Haagerup group.** If `G` is a
countable discrete group with `HasHaagerupProperty G`, summing `1 - (φ_k g).re` along dyadic
finite-set approximations produces a proper symmetric conditionally negative-definite `ψ : G → ℝ`
with `ψ 1 = 0`. -/
theorem exists_isProperSymmetricCND_of_countable {G : Type u} [Group G]
    [Countable G] (hG : HasHaagerupProperty G) :
    ∃ ψ : G → ℝ, IsProperSymmetricCND ψ ∧ ψ 1 = 0 := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat G
  have hSk (k : ℕ) : {g : G | enc g < k}.Finite := (Set.finite_Iio k).preimage henc.injOn
  let F : ℕ → Finset G := fun k ↦ (hSk k).toFinset
  have hex (k : ℕ) : ∃ φ : G → ℂ, (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧
      φ 1 = 1 ∧ Tendsto φ cofinite (𝓝 0) ∧ ∀ g ∈ F k, ‖φ g - 1‖ < (1 / 2 : ℝ) ^ k :=
    hasHaagerupProperty_iff.mp hG (F k) ((1 / 2 : ℝ) ^ k) (by positivity)
  choose φ hpd h1 hlim hFk using hex
  let u : ℕ → G → ℝ := fun k g ↦ (φ k g).re
  have hu_one (k : ℕ) : u k 1 = 1 := by simp [u, h1 k]
  have hu_inv (k : ℕ) (g : G) : u k g⁻¹ = u k g := by
    have hsymm := (hpd k).isHermitian.apply g 1
    simp only [Matrix.of_apply, inv_one, one_mul, mul_one, RCLike.star_def] at hsymm
    simpa only [u, Complex.conj_re] using congrArg Complex.re hsymm.symm
  have hnorm_le_one (k : ℕ) (g : G) : ‖φ k g‖ ≤ 1 := by
    have hbound := (hpd k).norm_le_of_re_diag_le (R := 1) (fun x ↦ by simp [h1 k]) 1 g
    simpa only [Matrix.of_apply, inv_one, one_mul] using hbound
  have hterm_nonneg (k : ℕ) (g : G) : 0 ≤ 1 - u k g := by
    have hre_le : u k g ≤ 1 := (Complex.re_le_norm (φ k g)).trans (hnorm_le_one k g)
    linarith
  have hterm_le_norm (k : ℕ) (g : G) : 1 - u k g ≤ ‖φ k g - 1‖ := by
    have hre : 1 - u k g = (1 - φ k g).re := by simp [u]
    rw [hre, norm_sub_rev]
    exact Complex.re_le_norm (1 - φ k g)
  have hcnd_term (k : ℕ) : IsConditionallyNegDef (fun g h : G ↦ 1 - u k (h⁻¹ * g)) := by
    refine (isConditionallyNegDef_const_sub_re (hpd k) 1).congr fun g h ↦ ?_
    have hinv : g⁻¹ * h = (h⁻¹ * g)⁻¹ := by group
    simp only [Matrix.of_apply, hinv]
    exact congrArg (1 - ·) (hu_inv k (h⁻¹ * g))
  have hsummable (g : G) : Summable (fun k : ℕ ↦ 1 - u k g) := by
    let N : ℕ := enc g + 1
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun m ↦ hterm_nonneg (m + N) g) (fun m ↦ ?_)
      ((summable_nat_add_iff N).mpr summable_geometric_two)
    have hmem : g ∈ F (m + N) := by
      simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, N]
      omega
    exact (hterm_le_norm (m + N) g).trans ((hFk (m + N) g hmem).le.trans_eq (by norm_num))
  let ψ : G → ℝ := fun g ↦ ∑' k : ℕ, (1 - u k g)
  have hψ_one : ψ 1 = 0 := by simp [ψ, hu_one]
  have hψ_inv (g : G) : ψ g⁻¹ = ψ g := by simp only [ψ, hu_inv]
  refine ⟨ψ, ⟨?_, hψ_inv, ?_⟩, hψ_one⟩
  · rw [isConditionallyNegDef_iff]
    refine ⟨fun g h ↦ ?_, fun n x c hc ↦ ?_⟩
    · have hinv : g⁻¹ * h = (h⁻¹ * g)⁻¹ := by group
      rw [hinv, hψ_inv]
    · have hpart (M : ℕ) :
          ∑ i, ∑ j, c i * c j * (∑ k ∈ Finset.range M, (1 - u k ((x j)⁻¹ * x i))) ≤ 0 :=
        (IsConditionallyNegDef.sum (s := Finset.range M) fun k _ ↦ hcnd_term k).fin_sum_nonpos x hc
      have hconv : Tendsto
          (fun M : ℕ ↦ ∑ i, ∑ j, c i * c j * (∑ k ∈ Finset.range M, (1 - u k ((x j)⁻¹ * x i))))
          atTop (𝓝 (∑ i, ∑ j, c i * c j * ψ ((x j)⁻¹ * x i))) :=
        tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
          tendsto_const_nhds.mul ((hsummable ((x j)⁻¹ * x i)).hasSum.tendsto_sum_nat)
      exact le_of_tendsto hconv (Eventually.of_forall hpart)
  · refine tendsto_atTop.mpr fun B ↦ eventually_cofinite.mpr ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * B)
    have hAk (k : ℕ) : {g : G | φ k g ∉ Metric.ball (0 : ℂ) (1 / 2)}.Finite :=
      eventually_cofinite.mp (hlim k (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
    have hAfin : (⋃ k ∈ Finset.range M, {g : G | φ k g ∉ Metric.ball (0 : ℂ) (1 / 2)}).Finite :=
      (Finset.finite_toSet (Finset.range M)).biUnion fun k _ ↦ hAk k
    refine hAfin.subset fun g hg ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at hg
    by_contra hgA
    have hle_half (k : ℕ) (hk : k ∈ Finset.range M) : (1 / 2 : ℝ) ≤ 1 - u k g := by
      have hkA : g ∉ {x : G | φ k x ∉ Metric.ball (0 : ℂ) (1 / 2)} :=
        fun hmem ↦ hgA (Set.mem_biUnion hk hmem)
      rw [Set.mem_ofPred_eq, not_not, Metric.mem_ball, dist_zero_right] at hkA
      have hre : u k g ≤ ‖φ k g‖ := Complex.re_le_norm (φ k g)
      linarith
    have hsum_ge : (M : ℝ) / 2 ≤ ∑ k ∈ Finset.range M, (1 - u k g) := by
      calc (M : ℝ) / 2 = ∑ _ ∈ Finset.range M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ k ∈ Finset.range M, (1 - u k g) := Finset.sum_le_sum hle_half
    have htsum_ge : ∑ k ∈ Finset.range M, (1 - u k g) ≤ ψ g :=
      (hsummable g).sum_le_tsum (Finset.range M) fun k _ ↦ hterm_nonneg k g
    linarith

/-- **Cherix–Cowling–Jolissaint–Julg–Valette six-way equivalence (`List.TFAE`).** On any countable
discrete group `G`, the net Haagerup property, normalized and unnormalized sequential Haagerup
approximations, proper symmetric conditionally negative-definite functions (with or without
`ψ 1 = 0`), and proper left-invariant Hilbert squared-distance realizations are all equivalent. -/
theorem hasHaagerupProperty_countable_tfae (G : Type u) [Group G] [Countable G] :
    [HasHaagerupProperty G,
      ∃ φ : ℕ → G → ℂ, IsNormalizedSequentialHaagerupApprox φ,
      HasSequentialHaagerup G,
      ∃ ψ : G → ℝ, IsProperSymmetricCND ψ ∧ ψ 1 = 0,
      HasProperSymmetricCND G,
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (R : G → H), IsHaagerupHilbertMap R].TFAE := by
  tfae_have 1 → 4 := exists_isProperSymmetricCND_of_countable
  tfae_have 4 → 5 := fun ⟨ψ, hψ, _⟩ ↦ ⟨ψ, hψ⟩
  tfae_have 5 → 4 := hasProperSymmetricCND_iff_exists_map_one_zero.mp
  tfae_have 4 → 2 := fun ⟨ψ, hψ, h1⟩ ↦ ⟨_, hψ.isSequentialHaagerupApprox_exp h1⟩
  tfae_have 2 → 3 := hasSequentialHaagerup_iff_exists_normalized.mpr
  tfae_have 3 → 1 := HasSequentialHaagerup.hasHaagerupProperty
  tfae_have 4 → 6 := by
    rintro ⟨ψ, hψ, h1⟩
    obtain ⟨H, inst₁, inst₂, inst₃, R, hR1, hR⟩ :=
      exists_hilbert_norm_sub_sq_pointed (1 : G) hψ.1 (fun g ↦ by rw [inv_mul_cancel, h1])
    have hReal : IsHaagerupRealization ψ R := ⟨hR1, hR, hψ.2.2⟩
    have hψ_eq : ψ = fun g ↦ ‖R g‖ ^ 2 := funext hReal.eq_norm_sq
    exact ⟨H, inst₁, inst₂, inst₃, R,
      isHaagerupRealization_norm_sq_iff_isHaagerupHilbertMap.mp (hψ_eq ▸ hReal)⟩
  tfae_have 6 → 4 := by
    rintro ⟨H, inst₁, inst₂, _, R, hR⟩
    have hReal := isHaagerupRealization_norm_sq_iff_isHaagerupHilbertMap.mpr hR
    exact ⟨fun g ↦ ‖R g‖ ^ 2, hReal.isProperSymmetricCND, hReal.map_one⟩
  tfae_finish

/-- On a countable discrete group, `HasHaagerupProperty G` is equivalent to
`HasSequentialHaagerup G`. -/
theorem hasHaagerupProperty_iff_hasSequentialHaagerup {G : Type u} [Group G] [Countable G] :
    HasHaagerupProperty G ↔ HasSequentialHaagerup G :=
  (hasHaagerupProperty_countable_tfae G).out 1 3

/-- On a countable discrete group, `HasHaagerupProperty G` is equivalent to
`HasProperSymmetricCND G`. -/
theorem hasHaagerupProperty_iff_hasProperSymmetricCND {G : Type u} [Group G] [Countable G] :
    HasHaagerupProperty G ↔ HasProperSymmetricCND G :=
  (hasHaagerupProperty_countable_tfae G).out 1 5

/-- On a countable discrete group, `HasHaagerupProperty G` is equivalent to the existence of a
complete real Hilbert space `H` (in the same universe) and a proper left-invariant Hilbert map
`R : G → H`. -/
theorem hasHaagerupProperty_iff_exists_isHaagerupHilbertMap {G : Type u} [Group G] [Countable G] :
    HasHaagerupProperty G ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (R : G → H), IsHaagerupHilbertMap R :=
  (hasHaagerupProperty_countable_tfae G).out 1 6

/-- On a countable discrete group, `HasHaagerupProperty G` is equivalent to the existence of a
complete real Hilbert space `H`, a function `ψ : G → ℝ`, and `R : G → H` satisfying
`IsHaagerupRealization ψ R`. -/
theorem hasHaagerupProperty_iff_exists_isHaagerupRealization {G : Type u} [Group G] [Countable G] :
    HasHaagerupProperty G ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (ψ : G → ℝ) (R : G → H), IsHaagerupRealization ψ R := by
  rw [hasHaagerupProperty_iff_exists_isHaagerupHilbertMap]
  refine ⟨fun ⟨H, inst₁, inst₂, inst₃, R, hR⟩ ↦
    ⟨H, inst₁, inst₂, inst₃, fun g ↦ ‖R g‖ ^ 2, R,
      isHaagerupRealization_norm_sq_iff_isHaagerupHilbertMap.mpr hR⟩,
    fun ⟨H, inst₁, inst₂, inst₃, ψ, R, hR⟩ ↦ ?_⟩
  have hψ_eq : ψ = fun g ↦ ‖R g‖ ^ 2 := funext hR.eq_norm_sq
  exact ⟨H, inst₁, inst₂, inst₃, R,
    isHaagerupRealization_norm_sq_iff_isHaagerupHilbertMap.mp (hψ_eq ▸ hR)⟩
end CountableEquivalences

/-! ### Word-length filter bridge on finitely generated groups -/

section WordLengthBridge
variable {G : Type*} [Group G]

/-- Every group generated by a finite subset `A ⊆ G` (`Subgroup.closure A = ⊤`, `A.Finite`) is
countable, since `G` is the countable union of its finite word-length balls. -/
theorem countable_of_closure_eq_top_of_finite {A : Set G} (hA : Subgroup.closure A = ⊤)
    (hAFin : A.Finite) : Countable G := by
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set G) = ⋃ r : ℕ, {g : G | Group.wordLength A g ≤ r} := by
    ext g; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨Group.wordLength A g, le_rfl⟩
  rw [huniv]
  exact Set.countable_iUnion fun r ↦ (Group.finite_setOf_wordLength_le hA hAFin r).countable

/-- **Word-length filter identity.** If `A ⊆ G` is a finite generating subset of `G`
(`Subgroup.closure A = ⊤` and `A.Finite`), then the pullback filter
`Filter.comap (Group.wordLength A) atTop` coincides with `cofinite : Filter G`. -/
theorem comap_wordLength_atTop_eq_cofinite {A : Set G} (hA : Subgroup.closure A = ⊤)
    (hAFin : A.Finite) : Filter.comap (Group.wordLength A) atTop = (cofinite : Filter G) := by
  classical
  ext s
  rw [Filter.mem_comap, Filter.mem_cofinite]
  refine ⟨fun ⟨t, ht, hts⟩ ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨N, hN⟩ := mem_atTop_sets.mp ht
    refine (Group.finite_setOf_wordLength_le hA hAFin N).subset fun g hg ↦ ?_
    rw [Set.mem_compl_iff] at hg
    rw [Set.mem_ofPred_eq]
    by_contra hlt
    exact hg (hts (hN (Group.wordLength A g) (not_le.mp hlt).le))
  · let N : ℕ := hs.toFinset.sup (Group.wordLength A) + 1
    refine ⟨Set.Ici N, Ici_mem_atTop N, fun g hg ↦ ?_⟩
    rw [Set.mem_preimage, Set.mem_Ici] at hg
    by_contra hgs
    have hmem : g ∈ hs.toFinset := hs.mem_toFinset.mpr hgs
    have hle : Group.wordLength A g ≤ hs.toFinset.sup (Group.wordLength A) :=
      Finset.le_sup hmem
    omega

/-- On a group generated by a finite subset `A ⊆ G`, convergence of `f : G → α` along
`Filter.comap (Group.wordLength A) atTop` (as `|g|_A → ∞`) is equivalent to convergence along
`cofinite` (outside finite subsets of `G`). -/
theorem tendsto_wordLength_atTop_iff_tendsto_cofinite {α : Type*} {A : Set G}
    (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite) {f : G → α} {l : Filter α} :
    Tendsto f (Filter.comap (Group.wordLength A) atTop) l ↔ Tendsto f cofinite l := by
  rw [comap_wordLength_atTop_eq_cofinite hA hAFin]
end WordLengthBridge

/-! ### Explicit witnesses and sharpness of countability -/

section ConcreteWitnessesAndSharpness

/-- Explicit proper `Multiplicative ℤ`-invariant squared-distance realization in `ℝ`:
`ψ g = (Multiplicative.toAdd g : ℝ) ^ 2` and `R g = (Multiplicative.toAdd g : ℝ)`. -/
theorem isHaagerupRealization_multiplicative_int :
    IsHaagerupRealization
      (fun g : Multiplicative ℤ ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) ^ 2)
      (fun g : Multiplicative ℤ ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)) := by
  refine ⟨by simp, fun g h ↦ ?_, tendsto_atTop.mpr fun B ↦ eventually_cofinite.mpr ?_⟩
  · dsimp only
    rw [toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg, Real.norm_eq_abs, sq_abs]; ring
  · let N : ℕ := Nat.ceil (Real.sqrt (max B 0))
    have hIcc : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
    refine (hIcc.preimage Multiplicative.toAdd.injective.injOn).subset fun g hg ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at hg
    have habs : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ (N : ℝ) := by
      have hsq : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ Real.sqrt (max B 0) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hg.le.trans (le_max_left B 0))
      exact hsq.trans (Nat.le_ceil _)
    obtain ⟨hl, hr⟩ := abs_le.mp habs
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

/-- `Multiplicative ℤ` admits a proper symmetric conditionally negative-definite function. -/
theorem hasProperSymmetricCND_multiplicative_int : HasProperSymmetricCND (Multiplicative ℤ) :=
  ⟨_, isHaagerupRealization_multiplicative_int.isProperSymmetricCND⟩

/-- `Multiplicative ℤ` has the Haagerup property. -/
theorem hasHaagerupProperty_multiplicative_int : HasHaagerupProperty (Multiplicative ℤ) :=
  hasProperSymmetricCND_multiplicative_int.hasHaagerupProperty

private lemma countable_freeGroup_of_countable (ι : Type*) [Countable ι] :
    Countable (FreeGroup ι) := by
  classical
  exact Function.Injective.countable FreeGroup.toWord_injective

/-- Every countable-rank free group `FreeGroup ι` (`[Countable ι]`) admits a proper symmetric
conditionally negative-definite function. -/
theorem hasProperSymmetricCND_freeGroup (ι : Type*) [Countable ι] :
    HasProperSymmetricCND (FreeGroup ι) := by
  let _ : Countable (FreeGroup ι) := countable_freeGroup_of_countable ι
  exact hasHaagerupProperty_iff_hasProperSymmetricCND.mp (hasHaagerupProperty_freeGroup ι)

/-- Every countable-rank free group `FreeGroup ι` (`[Countable ι]`) admits a sequential Haagerup
approximation. -/
theorem hasSequentialHaagerup_freeGroup (ι : Type*) [Countable ι] :
    HasSequentialHaagerup (FreeGroup ι) := by
  let _ : Countable (FreeGroup ι) := countable_freeGroup_of_countable ι
  exact hasHaagerupProperty_iff_hasSequentialHaagerup.mp (hasHaagerupProperty_freeGroup ι)

private lemma finite_subgroup_of_fg_of_mul_self_eq_one {G : Type*} [CommGroup G]
    (hexp : ∀ g : G, g * g = 1) (K : Subgroup G) (hK : K.FG) : Finite K := by
  classical
  obtain ⟨S, rfl, hSFin⟩ := (Subgroup.fg_iff K).mp hK
  let F : Finset G := hSFin.toFinset
  have hmul_gen {x : G} (hx : x ∈ F) {g : G} (hg : ∃ T ⊆ F, ∏ y ∈ T, y = g) :
      ∃ T' ⊆ F, ∏ y ∈ T', y = g * x := by
    obtain ⟨T, hTF, rfl⟩ := hg
    by_cases hxT : x ∈ T
    · refine ⟨T.erase x, (Finset.erase_subset x T).trans hTF, ?_⟩
      have herase := Finset.mul_prod_erase T id hxT
      dsimp only [id] at herase
      calc ∏ y ∈ T.erase x, y = (∏ y ∈ T.erase x, y) * (x * x) := by rw [hexp x, mul_one]
        _ = (x * ∏ y ∈ T.erase x, y) * x := by rw [← mul_assoc, mul_comm _ x, mul_assoc]
        _ = (∏ y ∈ T, y) * x := by rw [herase]
    · refine ⟨insert x T, Finset.insert_subset_iff.mpr ⟨hx, hTF⟩, ?_⟩
      rw [Finset.prod_insert hxT, mul_comm]
  have hmul {g₁ g₂ : G} (h₁ : ∃ T ⊆ F, ∏ y ∈ T, y = g₁) (h₂ : ∃ T ⊆ F, ∏ y ∈ T, y = g₂) :
      ∃ T ⊆ F, ∏ y ∈ T, y = g₁ * g₂ := by
    obtain ⟨T₂, hT₂F, rfl⟩ := h₂
    induction T₂ using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, mul_one] using h₁
    | insert x U hxU ih =>
        obtain ⟨hmemF, hUF⟩ := Finset.insert_subset_iff.mp hT₂F
        rw [Finset.prod_insert hxU, ← mul_assoc, mul_comm g₁ x, mul_assoc, mul_comm x]
        exact hmul_gen hmemF (ih hUF)
  have hsub : (Subgroup.closure S : Set G) ⊆
      ↑(F.powerset.image fun T : Finset G ↦ ∏ y ∈ T, y) := by
    intro g hg
    have hg' : g ∈ Subgroup.closure (F : Set G) := by
      change g ∈ (Subgroup.closure (F : Set G) : Set G)
      rwa [Set.Finite.coe_toFinset]
    have hex_T : ∃ T ⊆ F, ∏ y ∈ T, y = g := by
      refine Subgroup.closure_induction (fun x hx ↦ ⟨{x}, Finset.singleton_subset_iff.mpr hx,
        Finset.prod_singleton id x⟩) ⟨∅, Finset.empty_subset F, Finset.prod_empty⟩
        (fun _ _ _ _ h₁ h₂ ↦ hmul h₁ h₂) (fun x _ hx ↦ ?_) hg'
      have hinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hexp x)
      rwa [hinv]
    obtain ⟨T, hTF, rfl⟩ := hex_T
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hTF, rfl⟩)
  exact ((Finset.finite_toSet _).subset hsub).to_subtype

/-- **Countability sharpness (positive half).** The uncountable Boolean group
`Multiplicative (⨁ _ : ℝ, ZMod 2)` satisfies `HasHaagerupProperty`, since every finitely generated
subgroup of an abelian group of exponent `2` is finite. -/
theorem hasHaagerupProperty_multiplicative_directSum_real_zmod_two :
    HasHaagerupProperty (Multiplicative (⨁ _ : ℝ, ZMod 2)) := by
  refine hasHaagerupProperty_iff_forall_fg_subgroup.mpr fun K hK ↦ ?_
  have hexp (g : Multiplicative (⨁ _ : ℝ, ZMod 2)) : g * g = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    ext r
    simp only [DirectSum.add_apply, DirectSum.zero_apply]
    have hz (a : ZMod 2) : a + a = 0 := by revert a; decide
    exact hz _
  let _ : Finite K := finite_subgroup_of_fg_of_mul_self_eq_one hexp K hK
  exact hasHaagerupProperty_of_finite

private lemma not_countable_multiplicative_directSum_real_zmod_two :
    ¬ Countable (Multiplicative (⨁ _ : ℝ, ZMod 2)) := by
  classical
  intro hcnt
  let ιR : ℝ → Multiplicative (⨁ _ : ℝ, ZMod 2) :=
    fun r ↦ Multiplicative.ofAdd (DirectSum.of (fun _ : ℝ ↦ ZMod 2) r 1)
  have hιR : Function.Injective ιR := fun r₁ r₂ h ↦ by
    by_contra hne
    have hadd :=
      congrArg (fun x : Multiplicative (⨁ _ : ℝ, ZMod 2) ↦
        (Multiplicative.toAdd x : ⨁ _ : ℝ, ZMod 2) r₁) h
    simp only [ιR, toAdd_ofAdd, DirectSum.of_eq_same] at hadd
    rw [DirectSum.of_eq_of_ne r₂ r₁ 1 hne] at hadd
    exact absurd hadd (by decide)
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hιR.countable)

/-- **Countability sharpness (negative half for proper CND functions).** Although
`Multiplicative (⨁ _ : ℝ, ZMod 2)` has `HasHaagerupProperty`, it admits no proper symmetric
conditionally negative-definite function (nor any real-valued function tending to `+∞` along
`cofinite`), demonstrating that `[Countable G]` is essential in
`hasHaagerupProperty_iff_hasProperSymmetricCND`. -/
theorem not_hasProperSymmetricCND_multiplicative_directSum_real_zmod_two :
    ¬ HasProperSymmetricCND (Multiplicative (⨁ _ : ℝ, ZMod 2)) := by
  rintro ⟨ψ, _, _, hlim⟩
  apply not_countable_multiplicative_directSum_real_zmod_two
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set (Multiplicative (⨁ _ : ℝ, ZMod 2))) =
      ⋃ n : ℕ, {g | ψ g < (n : ℝ)} := by
    ext g; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_nat_gt (ψ g)
  rw [huniv]
  refine Set.countable_iUnion fun n ↦ ?_
  have hfin : {g : Multiplicative (⨁ _ : ℝ, ZMod 2) | ¬ ((n : ℝ) ≤ ψ g)}.Finite :=
    eventually_cofinite.mp (tendsto_atTop.mp hlim (n : ℝ))
  exact (hfin.subset fun g hg ↦ not_le.mpr hg).countable

/-- **Countability sharpness (negative half for sequential approximations).** Although
`Multiplicative (⨁ _ : ℝ, ZMod 2)` has `HasHaagerupProperty`, it admits no sequential Haagerup
approximation, demonstrating that `[Countable G]` is essential in
`hasHaagerupProperty_iff_hasSequentialHaagerup`. -/
theorem not_hasSequentialHaagerup_multiplicative_directSum_real_zmod_two :
    ¬ HasSequentialHaagerup (Multiplicative (⨁ _ : ℝ, ZMod 2)) := by
  rintro ⟨φ, _, hlim, hpt⟩
  apply not_countable_multiplicative_directSum_real_zmod_two
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set (Multiplicative (⨁ _ : ℝ, ZMod 2))) =
      ⋃ n : ℕ, {g | φ n g ∉ Metric.ball (0 : ℂ) (1 / 2)} := by
    ext g; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (hpt g (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
    refine ⟨n, fun hball ↦ ?_⟩
    have hn' : φ n g ∈ Metric.ball 1 (1 / 2) := hn n le_rfl
    rw [Metric.mem_ball, dist_eq_norm] at hn'
    rw [Metric.mem_ball, dist_zero_right] at hball
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - φ n g‖ + ‖φ n g‖ := by
      simpa only [sub_add_cancel] using norm_add_le (1 - φ n g) (φ n g)
    rw [norm_one, norm_sub_rev] at h1
    linarith
  rw [huniv]
  exact Set.countable_iUnion fun n ↦
    (eventually_cofinite.mp
      (hlim n (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))).countable
end ConcreteWitnessesAndSharpness

end PaperLib.HaagerupProperty
