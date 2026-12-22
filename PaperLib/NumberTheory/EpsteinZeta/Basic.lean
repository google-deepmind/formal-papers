module

public import PaperLib.RepresentationTheory.Rep.IsodualLattice.Isometric

import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.Modular

/-!
# Unit-Covolume Lattices, Benchmark Models, and Planar Classification

This module establishes the unit-covolume Euclidean lattice foundations for Epstein zeta
functions and universal optimality:

1. **Unit-covolume lattices** (`ZLattice.IsUnitCovolume`): discrete full-rank `ℤ`-submodules of
   finite-dimensional real inner product spaces with `covolume L = 1`. We show invariance under
   duality, isometric equivalence, unit-modulus scaling (`|c| = 1` in positive dimension), and the
   canonical unit-covolume normalization `covolume L ^ (-(finrank ℝ E : ℝ)⁻¹) • L`.
2. **Benchmark unit-covolume lattices and pairwise non-isometry**: the standard cubic lattice
   `ZLattice.stdUnitLattice d` (`ℤ^d`), the planar domain `ZLattice.halfFundamentalDomain`
   and parameterized family `ZLattice.planarParamLattice x y`, the hexagonal/triangular lattice
   `ZLattice.unitTriangularLattice`, and the `3`-dimensional face-centered and body-centered cubic
   lattices `ZLattice.fccUnitLattice` and `ZLattice.bccUnitLattice`. We prove dualities
   `dual fccUnitLattice = bccUnitLattice` and `dual bccUnitLattice = fccUnitLattice`, shortest
   nonzero vector bounds, and pairwise non-isometry across dimensions `2` and `3`.
3. **Planar unit-covolume classification**
   (`ZLattice.exists_mem_halfFundamentalDomain_isIsometric`): every unit-covolume lattice in
   `EuclideanSpace ℝ (Fin 2)` is isometric to `planarParamLattice x y` for some
   `(x, y) ∈ halfFundamentalDomain`, via `SL(2, ℤ)` reduction to `ModularGroup.fd` and `O(2)`.

## Main declarations

* `ZLattice.IsUnitCovolume`: unit-covolume full lattice predicate.
* `ZLattice.stdUnitLattice`: standard unimodular lattice `ℤ^d ⊆ ℝ^d`.
* `ZLattice.halfFundamentalDomain`, `ZLattice.planarParamLattice`,
  `ZLattice.unitTriangularLattice`: planar unit-covolume parameterization and triangular lattice.
* `ZLattice.fccUnitLattice`, `ZLattice.bccUnitLattice`: unit-covolume `3`-dimensional FCC and BCC
  lattices, dual to each other.
* `ZLattice.exists_mem_halfFundamentalDomain_isIsometric`: planar classification modulo `O(2)`.

## References

* Laurent Bétermin, Manuel Friedrich, Ulisse Stefanelli, *Lattice ground states for
  Embedded-Atom Models in 2D and 3D*, arXiv:2101.05602 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Module Submodule
open scoped MatrixGroups Modular Pointwise RealInnerProductSpace UpperHalfPlane

namespace ZLattice

open PaperLib.ZLattice

/-! ### Unit-covolume lattices -/

section UnitCovolume

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A `ℤ`-submodule `L` of a finite-dimensional real inner product space has *unit covolume* if it
is discrete, spans `E` over `ℝ`, and has `covolume L = 1`. -/
def IsUnitCovolume (L : Submodule ℤ E) : Prop :=
  DiscreteTopology L ∧ Submodule.span ℝ (L : Set E) = ⊤ ∧ covolume L = 1

/-- Definitional expansion of `ZLattice.IsUnitCovolume`. -/
theorem isUnitCovolume_def {L : Submodule ℤ E} :
    IsUnitCovolume L ↔
      DiscreteTopology L ∧ Submodule.span ℝ (L : Set E) = ⊤ ∧ covolume L = 1 :=
  Iff.rfl

/-- Characterization of `ZLattice.IsUnitCovolume` in terms of `IsZLattice ℝ`. -/
theorem isUnitCovolume_iff {L : Submodule ℤ E} :
    IsUnitCovolume L ↔
      ∃ h : DiscreteTopology L, @IsZLattice ℝ _ _ _ _ L h ∧ covolume L = 1 :=
  ⟨fun ⟨hd, hs, hc⟩ ↦ ⟨hd, ⟨hs⟩, hc⟩, fun ⟨hd, hz, hc⟩ ↦ ⟨hd, hz.span_top, hc⟩⟩

/-- When `[DiscreteTopology L]` is known, `IsUnitCovolume L` simplifies to
`IsZLattice ℝ L ∧ covolume L = 1`. -/
theorem isUnitCovolume_iff_of_discrete {L : Submodule ℤ E} [DiscreteTopology L] :
    IsUnitCovolume L ↔ IsZLattice ℝ L ∧ covolume L = 1 :=
  ⟨fun ⟨_, hs, hc⟩ ↦ ⟨⟨hs⟩, hc⟩, fun ⟨hz, hc⟩ ↦ ⟨inferInstance, hz.span_top, hc⟩⟩

/-- Extract `DiscreteTopology L` from `ZLattice.IsUnitCovolume L`. -/
theorem IsUnitCovolume.discreteTopology {L : Submodule ℤ E} (h : IsUnitCovolume L) :
    DiscreteTopology L := h.1

/-- Extract `IsZLattice ℝ L` from `ZLattice.IsUnitCovolume L`. -/
theorem IsUnitCovolume.isZLattice {L : Submodule ℤ E} (h : IsUnitCovolume L)
    [DiscreteTopology L] : IsZLattice ℝ L := ⟨h.2.1⟩

/-- Extract `covolume L = 1` from `ZLattice.IsUnitCovolume L`. -/
theorem IsUnitCovolume.covolume_eq_one {L : Submodule ℤ E} (h : IsUnitCovolume L) :
    covolume L = 1 := h.2.2

/-- Every full isodual lattice has unit covolume. -/
theorem IsIsodual.isUnitCovolume {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (h : IsIsodual L) : IsUnitCovolume L :=
  ⟨inferInstance, IsZLattice.span_top, h.covolume_eq_one⟩

/-- The dual of a unit-covolume lattice has unit covolume. -/
theorem IsUnitCovolume.dual {L : Submodule ℤ E} (h : IsUnitCovolume L) :
    IsUnitCovolume (dual L) := by
  have : DiscreteTopology L := h.discreteTopology
  have : IsZLattice ℝ L := h.isZLattice
  refine ⟨inferInstance, IsZLattice.span_top, ?_⟩
  rw [covolume_dual, h.covolume_eq_one, inv_one]

/-- A full lattice has unit covolume if and only if its dual lattice has unit covolume. -/
@[simp, grind =]
theorem isUnitCovolume_dual_iff {L : Submodule ℤ E} [DiscreteTopology L] :
    IsUnitCovolume (dual L) ↔ IsUnitCovolume L :=
  ⟨fun h ↦ by simpa [dual_dual] using h.dual, IsUnitCovolume.dual⟩

/-- Unit covolume is preserved under isometric equivalence. -/
theorem IsIsometric.isUnitCovolume {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) (hL : IsUnitCovolume L) : IsUnitCovolume M := by
  have : DiscreteTopology L := hL.discreteTopology
  have : IsZLattice ℝ L := hL.isZLattice
  have : DiscreteTopology M := h.discreteTopology
  have : IsZLattice ℝ M := h.isZLattice
  exact ⟨inferInstance, IsZLattice.span_top, h.covolume_eq.symm.trans hL.covolume_eq_one⟩

/-- Isometric lattices simultaneously have or fail to have unit covolume. -/
theorem isUnitCovolume_iff_of_isIsometric {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsUnitCovolume L ↔ IsUnitCovolume M :=
  ⟨ZLattice.IsIsometric.isUnitCovolume h, ZLattice.IsIsometric.isUnitCovolume h.symm⟩

/-- In positive dimension, a scalar multiple `c • L` of a unit-covolume lattice has unit covolume
if and only if `|c| = 1`. -/
theorem isUnitCovolume_smul_iff {L : Submodule ℤ E} (hL : IsUnitCovolume L)
    (hdim : 0 < finrank ℝ E) {c : ℝ} :
    IsUnitCovolume (c • L) ↔ |c| = 1 := by
  have : DiscreteTopology L := hL.discreteTopology
  have : IsZLattice ℝ L := hL.isZLattice
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hcov : covolume (c • L) = 1 := hc.covolume_eq_one
    rw [covolume_smul L volume, hL.covolume_eq_one, mul_one] at hcov
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) hdim.ne').mp hcov
  · have hc0 : c ≠ 0 := abs_pos.mp (hc ▸ zero_lt_one)
    have : NeZero c := ⟨hc0⟩
    refine ⟨inferInstance, IsZLattice.span_top, ?_⟩
    rw [covolume_smul L volume, hc, one_pow, one_mul, hL.covolume_eq_one]

/-- Canonical unit-covolume rescaling: in positive dimension, scaling any full lattice `L` by
`covolume L ^ (-(finrank ℝ E : ℝ)⁻¹)` produces a unit-covolume lattice. -/
theorem isUnitCovolume_covolume_inv_pow_smul (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hdim : 0 < finrank ℝ E) :
    IsUnitCovolume ((covolume L ^ (-(finrank ℝ E : ℝ)⁻¹)) • L) := by
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  set c : ℝ := covolume L ^ (-(finrank ℝ E : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hcov_pos _
  have : NeZero c := ⟨hc_pos.ne'⟩
  refine ⟨inferInstance, IsZLattice.span_top, ?_⟩
  rw [covolume_smul L volume, abs_of_pos hc_pos, ← Real.rpow_natCast,
    ← Real.rpow_mul hcov_pos.le, neg_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdim.ne'),
    Real.rpow_neg_one, inv_mul_cancel₀ hcov_pos.ne']

end UnitCovolume

/-! ### Benchmark unit-covolume lattices and pairwise non-isometry -/

section BenchmarkLattices

/-- The standard cubic unit-covolume lattice `ℤ^d` inside `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdUnitLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))

/-- Definitional expansion of `ZLattice.stdUnitLattice`. -/
theorem stdUnitLattice_def (d : ℕ) :
    stdUnitLattice d = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) :=
  rfl

/-- A vector lies in `stdUnitLattice d` if and only if all of its coordinates are integers. -/
@[simp]
theorem mem_stdUnitLattice {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdUnitLattice d ↔ ∀ i : Fin d, ∃ m : ℤ, x i = m := by
  rw [stdUnitLattice_def, ← (EuclideanSpace.basisFun (Fin d) ℝ).coe_toBasis,
    Basis.mem_span_iff_repr_mem ℤ]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Set.mem_range, eq_intCast, eq_comm]

instance instDiscreteTopologyStdUnitLattice (d : ℕ) : DiscreteTopology (stdUnitLattice d) :=
  (inferInstance :
    DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))))

instance instIsZLatticeStdUnitLattice (d : ℕ) : IsZLattice ℝ (stdUnitLattice d) :=
  ⟨(inferInstance :
    IsZLattice ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)))).span_top⟩

/-- Every standard basis vector lies in `stdUnitLattice d`. -/
theorem basisFun_mem_stdUnitLattice {d : ℕ} (i : Fin d) :
    EuclideanSpace.basisFun (Fin d) ℝ i ∈ stdUnitLattice d :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The standard cubic lattice `ℤ^d` is self-dual. -/
@[simp]
theorem dual_stdUnitLattice (d : ℕ) : dual (stdUnitLattice d) = stdUnitLattice d :=
  dual_span_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The standard cubic lattice `ℤ^d` is unimodular. -/
theorem isUnimodular_stdUnitLattice (d : ℕ) : IsUnimodular (stdUnitLattice d) :=
  isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The standard cubic lattice `ℤ^d` has unit covolume. -/
theorem isUnitCovolume_stdUnitLattice (d : ℕ) : IsUnitCovolume (stdUnitLattice d) :=
  ZLattice.IsIsodual.isUnitCovolume (IsUnimodular.isIsodual (isUnimodular_stdUnitLattice d))

/-- Every nonzero vector of `stdUnitLattice d` has squared norm at least `1`. -/
theorem one_le_norm_sq_of_mem_stdUnitLattice {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ stdUnitLattice d) (hq0 : q ≠ 0) : (1 : ℝ) ≤ ‖q‖ ^ 2 := by
  have hne : ∃ i : Fin d, q i ≠ 0 := by
    by_contra h
    push Not at h
    exact hq0 (PiLp.ext h)
  obtain ⟨i, hi⟩ := hne
  obtain ⟨m, hm⟩ := mem_stdUnitLattice.mp hq i
  have hm0 : m ≠ 0 := fun hm0 ↦ hi (by simp [hm, hm0])
  have hm_sq : (1 : ℝ) ≤ (q i) ^ 2 := by
    rw [hm]
    have h1 : (1 : ℤ) ≤ m ^ 2 := by have : 0 < m ^ 2 := sq_pos_iff.mpr hm0; omega
    exact_mod_cast h1
  rw [EuclideanSpace.real_norm_sq_eq]
  exact hm_sq.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (q j)) (Finset.mem_univ i))

/-- For `0 < d`, the minimum nonzero squared norm `1` in `stdUnitLattice d` is achieved. -/
theorem exists_mem_stdUnitLattice_norm_sq_eq_one {d : ℕ} (hd : 0 < d) :
    ∃ q ∈ stdUnitLattice d, q ≠ 0 ∧ ‖q‖ ^ 2 = 1 := by
  refine ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, basisFun_mem_stdUnitLattice ⟨0, hd⟩, ?_, ?_⟩
  · exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.ne_zero _
  · simp

/-- Standard half fundamental domain of `SL(2, ℤ)` modulo reflection `(x, y) ↦ (-x, y)`. -/
def halfFundamentalDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 0 < p.2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2}

/-- Membership characterization for `ZLattice.halfFundamentalDomain`. -/
@[simp, grind =]
theorem mem_halfFundamentalDomain {p : ℝ × ℝ} :
    p ∈ halfFundamentalDomain ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 0 < p.2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2 :=
  Iff.rfl

/-- `(0, 1)` lies in `ZLattice.halfFundamentalDomain`. -/
theorem zero_one_mem_halfFundamentalDomain : ((0 : ℝ), (1 : ℝ)) ∈ halfFundamentalDomain := by
  norm_num

/-- `(1 / 2, √3 / 2)` lies in `ZLattice.halfFundamentalDomain`. -/
theorem one_half_sqrt_three_div_two_mem_halfFundamentalDomain :
    (1 / 2, Real.sqrt 3 / 2) ∈ halfFundamentalDomain := by
  refine ⟨by norm_num, by norm_num, by positivity, ?_⟩
  norm_num [div_pow]

/-- Every point `(x, y) ∈ halfFundamentalDomain` satisfies `√3 / 2 ≤ y`. -/
theorem sqrt_three_div_two_le_snd_of_mem_halfFundamentalDomain {p : ℝ × ℝ}
    (hp : p ∈ halfFundamentalDomain) : Real.sqrt 3 / 2 ≤ p.2 := by
  rw [mem_halfFundamentalDomain] at hp
  have hp1 : p.1 ^ 2 ≤ 1 / 4 := by nlinarith [hp.1, hp.2.1]
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ p.2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith [hp.2.2.2]
  nlinarith [hp.2.2.1, Real.sqrt_nonneg 3]

/-- The planar parameterized unit-covolume lattice spanned by `!₂[(√y)⁻¹, 0]` and
`!₂[x * (√y)⁻¹, √y]`. -/
noncomputable def planarParamLattice (x y : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ
    (Set.range ![!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]])

/-- Definitional expansion of `ZLattice.planarParamLattice`. -/
theorem planarParamLattice_def (x y : ℝ) :
    planarParamLattice x y =
      Submodule.span ℤ
        (Set.range ![!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]]) :=
  rfl

/-- At `(x, y) = (0, 1)`, `planarParamLattice 0 1` coincides with `stdUnitLattice 2`. -/
theorem planarParamLattice_zero_one : planarParamLattice 0 1 = stdUnitLattice 2 := by
  rw [planarParamLattice_def, stdUnitLattice_def]
  congr 1
  ext v
  simp only [Set.mem_range, Fin.exists_fin_two]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (by ext i; fin_cases i <;> simp)
    · exact Or.inr (by ext i; fin_cases i <;> simp)
  · rintro (rfl | rfl)
    · exact Or.inl (by ext j; fin_cases j <;> simp)
    · exact Or.inr (by ext j; fin_cases j <;> simp)

/-- For `0 < y`, the generators of `planarParamLattice x y` are `ℝ`-linearly independent. -/
theorem linearIndependent_planarParamVec (x : ℝ) {y : ℝ} (hy : 0 < y) :
    LinearIndependent ℝ ![!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]] := by
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : c 0 * (Real.sqrt y)⁻¹ + c 1 * (x * (Real.sqrt y)⁻¹) = 0 := by
    simpa [Fin.sum_univ_two] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 : c 1 * Real.sqrt y = 0 := by
    simpa [Fin.sum_univ_two] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hsy
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hsy)
  fin_cases i <;> assumption

/-- For `0 < y`, the generators of `planarParamLattice x y` form an `ℝ`-basis of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarParamBasis (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_planarParamVec x hy) (by simp)

/-- Evaluation of the planar lattice basis on `Fin 2`. -/
@[simp]
theorem coe_planarParamBasis (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ⇑(planarParamBasis x hy) =
      ![!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]] := by
  simp [planarParamBasis]

/-- `planarParamLattice x y` is the `ℤ`-span of `planarParamBasis x hy`. -/
theorem planarParamLattice_eq_span_basis (x : ℝ) {y : ℝ} (hy : 0 < y) :
    planarParamLattice x y = Submodule.span ℤ (Set.range (planarParamBasis x hy)) := by
  rw [planarParamLattice_def, coe_planarParamBasis]

/-- For `0 < y`, `planarParamLattice x y` has the discrete topology. -/
theorem discreteTopology_planarParamLattice (x : ℝ) {y : ℝ} (hy : 0 < y) :
    DiscreteTopology (planarParamLattice x y) := by
  rw [planarParamLattice_eq_span_basis x hy]
  infer_instance

/-- For `0 < y`, `planarParamLattice x y` is a full lattice in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isZLattice_planarParamLattice (x : ℝ) {y : ℝ} (hy : 0 < y)
    [DiscreteTopology (planarParamLattice x y)] :
    IsZLattice ℝ (planarParamLattice x y) := by
  have heq := planarParamLattice_eq_span_basis x hy
  exact ⟨by rw [heq]; exact (inferInstance :
    IsZLattice ℝ (Submodule.span ℤ (Set.range (planarParamBasis x hy)))).span_top⟩

/-- For `0 < y`, `planarParamLattice x y` has unit covolume. -/
theorem isUnitCovolume_planarParamLattice (x : ℝ) {y : ℝ} (hy : 0 < y) :
    IsUnitCovolume (planarParamLattice x y) := by
  have : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  have : IsZLattice ℝ (planarParamLattice x y) := isZLattice_planarParamLattice x hy
  refine ⟨inferInstance, IsZLattice.span_top, ?_⟩
  have hsq : covolume (planarParamLattice x y) ^ 2 = 1 := by
    rw [planarParamLattice_eq_span_basis x hy, covolume_span_sq_eq_det_gram, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, coe_planarParamBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial, mul_zero, add_zero, zero_mul]
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hysq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
    field_simp
    nlinarith [hysq]
  exact (pow_eq_one_iff_of_nonneg (covolume_pos _ volume).le two_ne_zero).mp hsq

/-- The planar unit-covolume triangular (hexagonal) lattice, corresponding to `(1 / 2, √3 / 2)`. -/
noncomputable def unitTriangularLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  planarParamLattice (1 / 2) (Real.sqrt 3 / 2)

/-- Definitional expansion of `ZLattice.unitTriangularLattice`. -/
theorem unitTriangularLattice_def :
    unitTriangularLattice = planarParamLattice (1 / 2) (Real.sqrt 3 / 2) :=
  rfl

instance instDiscreteTopologyUnitTriangularLattice : DiscreteTopology unitTriangularLattice :=
  discreteTopology_planarParamLattice _ (by positivity)

instance instIsZLatticeUnitTriangularLattice : IsZLattice ℝ unitTriangularLattice :=
  @isZLattice_planarParamLattice (1 / 2) (Real.sqrt 3 / 2) (by positivity)
    instDiscreteTopologyUnitTriangularLattice

/-- The planar triangular lattice has unit covolume. -/
theorem isUnitCovolume_unitTriangularLattice : IsUnitCovolume unitTriangularLattice :=
  isUnitCovolume_planarParamLattice _ (by positivity)

private lemma mem_span_pair_iff {E : Type*} [AddCommGroup E] (v₀ v₁ x : E) :
    x ∈ Submodule.span ℤ (Set.range ![v₀, v₁]) ↔ ∃ m n : ℤ, x = m • v₀ + n • v₁ := by
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
  rw [hrange, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨m, n, h⟩ ↦ ⟨m, n, h.symm⟩⟩

/-- Every nonzero vector of `unitTriangularLattice` has squared norm at least `2 / √3`. -/
theorem two_div_sqrt_three_le_norm_sq_of_mem_unitTriangularLattice
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ unitTriangularLattice) (hq0 : q ≠ 0) :
    2 / Real.sqrt 3 ≤ ‖q‖ ^ 2 := by
  rw [unitTriangularLattice_def, planarParamLattice_def] at hq
  obtain ⟨m, n, rfl⟩ := (mem_span_pair_iff _ _ _).mp hq
  set y : ℝ := Real.sqrt 3 / 2
  have hy : 0 < y := by positivity
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hysq : y ^ 2 = 3 / 4 := by dsimp [y]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h; push Not at h; exact hq0 (by simp [h.1, h.2])
  have hpos_int : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := by
    have h4 : 0 < 4 * (m ^ 2 + m * n + n ^ 2) := by
      have hid : 4 * (m ^ 2 + m * n + n ^ 2) = (2 * m + n) ^ 2 + 3 * n ^ 2 := by ring
      rw [hid]
      rcases hmn with hm | hn
      · by_cases hn' : n = 0
        · subst hn'
          have hsq : 0 < (2 * m) ^ 2 := sq_pos_iff.mpr (by omega)
          have hid2 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
          rw [hid2] at hsq
          omega
        · have : 0 < 3 * n ^ 2 := by have := sq_pos_iff.mpr hn'; positivity
          linarith [sq_nonneg (2 * m + n)]
      · have : 0 < 3 * n ^ 2 := by have := sq_pos_iff.mpr hn; positivity
        linarith [sq_nonneg (2 * m + n)]
    omega
  have hnorm :
      ‖m • !₂[(Real.sqrt y)⁻¹, 0] + n • !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]‖ ^ 2 =
        ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) / y := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zsmul_eq_mul, mul_zero, zero_add]
    have hsy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (1 / 2 * (Real.sqrt y)⁻¹)) ^ 2 +
          ((n : ℝ) * Real.sqrt y) ^ 2
        = ((m : ℝ) + (n : ℝ) / 2) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ +
            (n : ℝ) ^ 2 * (Real.sqrt y) ^ 2 := by ring
      _ = (((m : ℝ) + (n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * y ^ 2) / y := by
          rw [hsy2]; field_simp
      _ = ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) / y := by rw [hysq]; push_cast; ring
  rw [hnorm, show 2 / Real.sqrt 3 = 1 / y by simp [y]]
  gcongr
  exact_mod_cast hpos_int

/-- The minimum nonzero squared norm `2 / √3` in `unitTriangularLattice` is achieved. -/
theorem exists_mem_unitTriangularLattice_norm_sq_eq :
    ∃ q ∈ unitTriangularLattice, q ≠ 0 ∧ ‖q‖ ^ 2 = 2 / Real.sqrt 3 := by
  set y : ℝ := Real.sqrt 3 / 2
  have hy : 0 < y := by positivity
  refine ⟨!₂[(Real.sqrt y)⁻¹, 0], ?_, ?_, ?_⟩
  · rw [unitTriangularLattice_def, planarParamLattice_def]
    exact Submodule.subset_span ⟨0, rfl⟩
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero, PiLp.zero_apply, inv_eq_zero] at h0
    exact (Real.sqrt_pos.mpr hy).ne' h0
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, inv_pow, Real.sq_sqrt hy.le]
    simp [y]

private lemma not_isIsometric_of_shortest_lt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} {c : ℝ}
    (hL : ∀ q ∈ L, q ≠ 0 → c ≤ ‖q‖ ^ 2)
    (hM : ∃ v ∈ M, v ≠ 0 ∧ ‖v‖ ^ 2 < c) : ¬ IsIsometric L M := by
  intro hLM
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp hLM.symm
  obtain ⟨v, hvM, hv0, hv_lt⟩ := hM
  have hev : e v ∈ L := (he v).mpr hvM
  have hev0 : e v ≠ 0 := fun h0 ↦ hv0 (e.injective (h0.trans (map_zero e).symm))
  have hle : c ≤ ‖e v‖ ^ 2 := hL (e v) hev hev0
  rw [e.norm_map v] at hle
  linarith

/-- The planar triangular lattice is not isometric to `ℤ²`. -/
theorem not_isIsometric_unitTriangularLattice_stdUnitLattice :
    ¬ IsIsometric unitTriangularLattice (stdUnitLattice 2) := by
  refine not_isIsometric_of_shortest_lt
    (fun _ ↦ two_div_sqrt_three_le_norm_sq_of_mem_unitTriangularLattice) ?_
  obtain ⟨v, hv, hv0, hv_eq⟩ := exists_mem_stdUnitLattice_norm_sq_eq_one (d := 2) (by norm_num)
  refine ⟨v, hv, hv0, ?_⟩
  rw [hv_eq, one_lt_div (by positivity), Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The unit-covolume `3`-dimensional face-centered cubic (FCC) lattice:
`2 ^ (-1 / 3) • span ℤ {(1, 0, 1), (0, 1, 1), (1, 1, 0)}`. -/
noncomputable def fccUnitLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  (2 : ℝ) ^ (-(1 : ℝ) / 3) •
    Submodule.span ℤ (Set.range ![!₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 0]])

/-- The unit-covolume `3`-dimensional body-centered cubic (BCC) lattice:
`2 ^ (1 / 3) • span ℤ {(1, 0, 0), (0, 1, 0), (1 / 2, 1 / 2, 1 / 2)}`. -/
noncomputable def bccUnitLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  (2 : ℝ) ^ ((1 : ℝ) / 3) •
    Submodule.span ℤ (Set.range ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]])

/-- Definitional expansion of `ZLattice.fccUnitLattice`. -/
theorem fccUnitLattice_def :
    fccUnitLattice = (2 : ℝ) ^ (-(1 : ℝ) / 3) •
      Submodule.span ℤ (Set.range ![!₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 0]]) :=
  rfl

/-- Definitional expansion of `ZLattice.bccUnitLattice`. -/
theorem bccUnitLattice_def :
    bccUnitLattice = (2 : ℝ) ^ ((1 : ℝ) / 3) •
      Submodule.span ℤ (Set.range ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]]) :=
  rfl

private noncomputable def fccRawLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range ![!₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 0]])

private noncomputable def bccRawLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]])

private lemma linearIndependent_fccRaw :
    LinearIndependent ℝ ![!₂[(1 : ℝ), 0, 1], !₂[0, 1, 1], !₂[1, 1, 0]] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : c 0 + c 2 = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 : c 1 + c 2 = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h2 : c 0 + c 1 = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  fin_cases i <;> dsimp <;> linarith

private lemma linearIndependent_bccRaw :
    LinearIndependent ℝ ![!₂[(1 : ℝ), 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : c 0 + c 2 * (1 / 2) = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 : c 1 + c 2 * (1 / 2) = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h2 : c 2 * (1 / 2) = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  fin_cases i <;> dsimp <;> linarith

private noncomputable def fccRawBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_fccRaw (by simp)

private noncomputable def bccRawBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_bccRaw (by simp)

private lemma fccRawLattice_eq_span_basis :
    fccRawLattice = Submodule.span ℤ (Set.range fccRawBasis) := by
  simp [fccRawLattice, fccRawBasis]

private lemma bccRawLattice_eq_span_basis :
    bccRawLattice = Submodule.span ℤ (Set.range bccRawBasis) := by
  simp [bccRawLattice, bccRawBasis]

private instance : DiscreteTopology fccRawLattice :=
  fccRawLattice_eq_span_basis ▸ inferInstance

private instance : IsZLattice ℝ fccRawLattice :=
  ⟨by rw [fccRawLattice_eq_span_basis]; exact (inferInstance :
    IsZLattice ℝ (Submodule.span ℤ (Set.range fccRawBasis))).span_top⟩

private instance : DiscreteTopology bccRawLattice :=
  bccRawLattice_eq_span_basis ▸ inferInstance

private instance : IsZLattice ℝ bccRawLattice :=
  ⟨by rw [bccRawLattice_eq_span_basis]; exact (inferInstance :
    IsZLattice ℝ (Submodule.span ℤ (Set.range bccRawBasis))).span_top⟩

instance instDiscreteTopologyFccUnitLattice : DiscreteTopology fccUnitLattice := by
  have : NeZero ((2 : ℝ) ^ (-(1 : ℝ) / 3)) := ⟨(Real.rpow_pos_of_pos (by norm_num) _).ne'⟩
  exact (inferInstance : DiscreteTopology ↥((2 : ℝ) ^ (-(1 : ℝ) / 3) • fccRawLattice))

instance instIsZLatticeFccUnitLattice : IsZLattice ℝ fccUnitLattice := by
  have : NeZero ((2 : ℝ) ^ (-(1 : ℝ) / 3)) := ⟨(Real.rpow_pos_of_pos (by norm_num) _).ne'⟩
  exact ⟨(inferInstance : IsZLattice ℝ ((2 : ℝ) ^ (-(1 : ℝ) / 3) • fccRawLattice)).span_top⟩

instance instDiscreteTopologyBccUnitLattice : DiscreteTopology bccUnitLattice := by
  have : NeZero ((2 : ℝ) ^ ((1 : ℝ) / 3)) := ⟨(Real.rpow_pos_of_pos (by norm_num) _).ne'⟩
  exact (inferInstance : DiscreteTopology ↥((2 : ℝ) ^ ((1 : ℝ) / 3) • bccRawLattice))

instance instIsZLatticeBccUnitLattice : IsZLattice ℝ bccUnitLattice := by
  have : NeZero ((2 : ℝ) ^ ((1 : ℝ) / 3)) := ⟨(Real.rpow_pos_of_pos (by norm_num) _).ne'⟩
  exact ⟨(inferInstance : IsZLattice ℝ ((2 : ℝ) ^ ((1 : ℝ) / 3) • bccRawLattice)).span_top⟩

private lemma covolume_fccRawLattice : covolume fccRawLattice = 2 := by
  have hsq : covolume fccRawLattice ^ 2 = 4 := by
    rw [fccRawLattice_eq_span_basis, covolume_span_sq_eq_det_gram, Matrix.det_fin_three]
    simp [Matrix.gram_apply, fccRawBasis, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.real_norm_sq_eq]
    norm_num
  have hpos : 0 < covolume fccRawLattice := covolume_pos _ volume
  nlinarith

private lemma covolume_bccRawLattice : covolume bccRawLattice = 1 / 2 := by
  have hsq : covolume bccRawLattice ^ 2 = 1 / 4 := by
    rw [bccRawLattice_eq_span_basis, covolume_span_sq_eq_det_gram, Matrix.det_fin_three]
    simp [Matrix.gram_apply, bccRawBasis, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.real_norm_sq_eq]
    norm_num
  have hpos : 0 < covolume bccRawLattice := covolume_pos _ volume
  nlinarith

/-- The `3`-dimensional FCC lattice `fccUnitLattice` has unit covolume. -/
theorem isUnitCovolume_fccUnitLattice : IsUnitCovolume fccUnitLattice := by
  refine ⟨inferInstance, IsZLattice.span_top, ?_⟩
  change covolume ((2 : ℝ) ^ (-(1 : ℝ) / 3) • fccRawLattice) = 1
  rw [covolume_smul fccRawLattice volume, finrank_euclideanSpace_fin, covolume_fccRawLattice]
  have hpos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  rw [abs_of_pos hpos, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The `3`-dimensional BCC lattice `bccUnitLattice` has unit covolume. -/
theorem isUnitCovolume_bccUnitLattice : IsUnitCovolume bccUnitLattice := by
  refine ⟨inferInstance, IsZLattice.span_top, ?_⟩
  change covolume ((2 : ℝ) ^ ((1 : ℝ) / 3) • bccRawLattice) = 1
  rw [covolume_smul bccRawLattice volume, finrank_euclideanSpace_fin, covolume_bccRawLattice]
  have hpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  rw [abs_of_pos hpos, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma mem_span_triple_iff {E : Type*} [AddCommGroup E] (v₀ v₁ v₂ x : E) :
    x ∈ Submodule.span ℤ (Set.range ![v₀, v₁, v₂]) ↔
      ∃ a b c : ℤ, x = a • v₀ + b • v₁ + c • v₂ := by
  constructor
  · intro hx
    rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f 0, f 1, f 2, by rw [Fin.sum_univ_three]; rfl⟩
  · rintro ⟨a, b, c, rfl⟩
    refine add_mem (add_mem (zsmul_mem ?_ a) (zsmul_mem ?_ b)) (zsmul_mem ?_ c)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩

private lemma mem_fccRawLattice_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ fccRawLattice ↔ ∃ a b c : ℤ, x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ Even (a + b + c) := by
  rw [fccRawLattice, mem_span_triple_iff]
  constructor
  · rintro ⟨u, v, w, rfl⟩
    exact ⟨u + w, v + w, u + v, by simp [Int.cast_add], by simp [Int.cast_add],
      by simp [Int.cast_add], ⟨u + v + w, by ring⟩⟩
  · rintro ⟨a, b, c, hx0, hx1, hx2, ⟨k, hk⟩⟩
    refine ⟨k - b, k - a, k - c, ?_⟩
    ext i; fin_cases i
    · simp [hx0]; norm_cast; omega
    · simp [hx1]; norm_cast; omega
    · simp [hx2]; norm_cast; omega

private lemma mem_bccRawLattice_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ bccRawLattice ↔
      (∃ a b c : ℤ, x 0 = a ∧ x 1 = b ∧ x 2 = c) ∨
        (∃ a b c : ℤ, x 0 = a + 1 / 2 ∧ x 1 = b + 1 / 2 ∧ x 2 = c + 1 / 2) := by
  rw [bccRawLattice, mem_span_triple_iff]
  constructor
  · rintro ⟨u, v, w, rfl⟩
    rcases Int.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inl ⟨u + k, v + k, k, ?_, ?_, ?_⟩ <;> · simp; ring
    · refine Or.inr ⟨u + k, v + k, k, ?_, ?_, ?_⟩ <;> · simp; ring
  · rintro (⟨a, b, c, hx0, hx1, hx2⟩ | ⟨a, b, c, hx0, hx1, hx2⟩)
    · refine ⟨a - c, b - c, 2 * c, ?_⟩; ext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> ring
    · refine ⟨a - c, b - c, 2 * c + 1, ?_⟩; ext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> ring

private lemma dual_fccRawLattice : dual fccRawLattice = bccRawLattice := by
  ext x
  rw [mem_dual, mem_bccRawLattice_iff]
  constructor
  · intro hx
    obtain ⟨m₀, hm₀⟩ := hx !₂[1, 0, 1] (Submodule.subset_span ⟨0, rfl⟩)
    obtain ⟨m₁, hm₁⟩ := hx !₂[0, 1, 1] (Submodule.subset_span ⟨1, rfl⟩)
    obtain ⟨m₂, hm₂⟩ := hx !₂[1, 1, 0] (Submodule.subset_span ⟨2, rfl⟩)
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      at hm₀ hm₁ hm₂
    change (1 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 = (m₀ : ℝ) at hm₀
    change (0 : ℝ) * x 0 + 1 * x 1 + 1 * x 2 = (m₁ : ℝ) at hm₁
    change (1 : ℝ) * x 0 + 1 * x 1 + 0 * x 2 = (m₂ : ℝ) at hm₂
    set n₀ : ℤ := m₀ + m₂ - m₁
    set n₁ : ℤ := m₁ + m₂ - m₀
    set n₂ : ℤ := m₀ + m₁ - m₂
    have h2x0 : 2 * x 0 = n₀ := by dsimp [n₀]; push_cast; linarith
    have h2x1 : 2 * x 1 = n₁ := by dsimp [n₁]; push_cast; linarith
    have h2x2 : 2 * x 2 = n₂ := by dsimp [n₂]; push_cast; linarith
    have hn01 : Even (n₀ + n₁) := ⟨m₂, by dsimp [n₀, n₁]; ring⟩
    have hn12 : Even (n₁ + n₂) := ⟨m₁, by dsimp [n₁, n₂]; ring⟩
    rcases Int.even_or_odd n₀ with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨b, hb⟩ := (Int.even_add.mp hn01).mp ⟨a, by omega⟩
      obtain ⟨c, hc⟩ := (Int.even_add.mp hn12).mp ⟨b, hb⟩
      refine Or.inl ⟨a, b, c, ?_, ?_, ?_⟩
      · rw [ha] at h2x0; push_cast at h2x0; linarith
      · rw [hb] at h2x1; push_cast at h2x1; linarith
      · rw [hc] at h2x2; push_cast at h2x2; linarith
    · have h_n1 : Odd n₁ := Int.not_even_iff_odd.mp fun h ↦
        (Int.not_even_iff_odd.mpr ⟨a, ha⟩) ((Int.even_add.mp hn01).mpr h)
      have h_n2 : Odd n₂ := Int.not_even_iff_odd.mp fun h ↦
        (Int.not_even_iff_odd.mpr h_n1) ((Int.even_add.mp hn12).mpr h)
      obtain ⟨b, hb⟩ := h_n1
      obtain ⟨c, hc⟩ := h_n2
      refine Or.inr ⟨a, b, c, ?_, ?_, ?_⟩
      · rw [ha] at h2x0; push_cast at h2x0; linarith
      · rw [hb] at h2x1; push_cast at h2x1; linarith
      · rw [hc] at h2x2; push_cast at h2x2; linarith
  · intro hx y hy
    obtain ⟨a, b, c, hy0, hy1, hy2, ⟨k, hk⟩⟩ := (mem_fccRawLattice_iff y).mp hy
    rcases hx with ⟨p, q, r, hx0, hx1, hx2⟩ | ⟨p, q, r, hx0, hx1, hx2⟩
    · refine ⟨p * a + q * b + r * c, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [hx0, hx1, hx2, hy0, hy1, hy2]; ring
    · refine ⟨p * a + q * b + r * c + k, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hk' : (a : ℝ) + b + c = 2 * k := by exact_mod_cast (by omega : a + b + c = 2 * k)
      simp only [RCLike.inner_apply, conj_trivial, hx0, hx1, hx2, hy0, hy1, hy2, Int.cast_add,
        Int.cast_mul]
      linarith

/-- The dual lattice of `fccUnitLattice` is `bccUnitLattice`. -/
@[simp]
theorem dual_fccUnitLattice : dual fccUnitLattice = bccUnitLattice := by
  change dual ((2 : ℝ) ^ (-(1 : ℝ) / 3) • fccRawLattice) =
    (2 : ℝ) ^ ((1 : ℝ) / 3) • bccRawLattice
  have hc0 : (2 : ℝ) ^ (-(1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [dual_smul _ hc0, dual_fccRawLattice, ← Real.rpow_neg (by norm_num)]
  norm_num

/-- The dual lattice of `bccUnitLattice` is `fccUnitLattice`. -/
@[simp]
theorem dual_bccUnitLattice : dual bccUnitLattice = fccUnitLattice := by
  rw [← dual_fccUnitLattice, dual_dual]

/-- Every nonzero vector of `fccUnitLattice` has squared norm at least `2 ^ (1 / 3)`. -/
theorem two_rpow_one_third_le_norm_sq_of_mem_fccUnitLattice
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ fccUnitLattice) (hq0 : q ≠ 0) :
    (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ ‖q‖ ^ 2 := by
  change q ∈ (2 : ℝ) ^ (-(1 : ℝ) / 3) • fccRawLattice at hq
  obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hq
  have hv0 : v ≠ 0 := fun h0 ↦ hq0 (by simp [h0])
  obtain ⟨a, b, c, hv0', hv1', hv2', ⟨k, hk⟩⟩ := (mem_fccRawLattice_iff v).mp hv
  have habc_ne : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by
    intro hsum
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    exact hv0 (by ext i; fin_cases i <;> simp [hv0', hv1', hv2', ha, hb, hc])
  have habc_even : Even (a ^ 2 + b ^ 2 + c ^ 2) := by
    have hmod : a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 - 2 * (a * b + b * c + c * a) := by ring
    rw [hmod, hk]
    exact ⟨2 * k ^ 2 - (a * b + b * c + c * a), by ring⟩
  obtain ⟨m, hm⟩ := habc_even
  have hm_pos : 1 ≤ m := by
    have : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by positivity
    omega
  have h2_le : (2 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hv0', hv1', hv2']
    have : (2 : ℤ) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by omega
    exact_mod_cast this
  have hpos : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := (Real.rpow_pos_of_pos (by norm_num) _).le
  rw [norm_smul, Real.norm_of_nonneg hpos, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ (-(1 : ℝ) / 3 * (2 : ℕ)) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
    _ = (2 : ℝ) ^ (-(1 : ℝ) / 3 * (2 : ℕ)) * 2 := by rw [Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3 * (2 : ℕ)) * ‖v‖ ^ 2 := by gcongr

/-- The minimum nonzero squared norm `2 ^ (1 / 3)` in `fccUnitLattice` is achieved. -/
theorem exists_mem_fccUnitLattice_norm_sq_eq :
    ∃ q ∈ fccUnitLattice, q ≠ 0 ∧ ‖q‖ ^ 2 = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨(2 : ℝ) ^ (-(1 : ℝ) / 3) • !₂[1, 0, 1], ?_, ?_, ?_⟩
  · exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, PiLp.zero_apply] at h0
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne' h0
  · have hpos : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := (Real.rpow_pos_of_pos (by norm_num) _).le
    rw [norm_smul, Real.norm_of_nonneg hpos, mul_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    change ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 * ((1 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2) = _
    rw [show (1 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = (2 : ℝ) ^ (1 : ℝ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num

/-- Every nonzero vector of `bccUnitLattice` has squared norm at least `3 * 2 ^ (-4 / 3)`. -/
theorem three_mul_two_rpow_le_norm_sq_of_mem_bccUnitLattice
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bccUnitLattice) (hq0 : q ≠ 0) :
    3 * (2 : ℝ) ^ (-(4 : ℝ) / 3) ≤ ‖q‖ ^ 2 := by
  change q ∈ (2 : ℝ) ^ ((1 : ℝ) / 3) • bccRawLattice at hq
  obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hq
  have hv0 : v ≠ 0 := fun h0 ↦ hq0 (by simp [h0])
  have h34_le : (3 / 4 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rcases (mem_bccRawLattice_iff v).mp hv with
      ⟨a, b, c, hv0', hv1', hv2'⟩ | ⟨a, b, c, hv0', hv1', hv2'⟩
    · have habc : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by
        intro hsum
        have ha : a = 0 := by nlinarith
        have hb : b = 0 := by nlinarith
        have hc : c = 0 := by nlinarith
        exact hv0 (by ext i; fin_cases i <;> simp [hv0', hv1', hv2', ha, hb, hc])
      have h1 : (1 : ℝ) ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        rw [hv0', hv1', hv2']
        have : (1 : ℤ) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
          have : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by positivity
          omega
        exact_mod_cast this
      linarith
    · have half_sq (t : ℤ) : (1 / 4 : ℝ) ≤ ((t : ℝ) + 1 / 2) ^ 2 := by
        have hsq : (1 : ℤ) ≤ (2 * t + 1) ^ 2 := by
          have : 0 < (2 * t + 1) ^ 2 := sq_pos_iff.mpr (by omega)
          omega
        have hsqR : (1 : ℝ) ≤ (2 * (t : ℝ) + 1) ^ 2 := by exact_mod_cast hsq
        nlinarith
      rw [hv0', hv1', hv2']
      linarith [half_sq a, half_sq b, half_sq c]
  have hpos : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos (by norm_num) _).le
  rw [norm_smul, Real.norm_of_nonneg hpos, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  have h22 : (2 : ℝ) ^ (-(4 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3 * (2 : ℕ)) * (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    norm_num
  calc 3 * (2 : ℝ) ^ (-(4 : ℝ) / 3)
      = (2 : ℝ) ^ ((1 : ℝ) / 3 * (2 : ℕ)) * (3 / 4 : ℝ) := by rw [h22]; ring
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 * (2 : ℕ)) * ‖v‖ ^ 2 := by gcongr

/-- The minimum nonzero squared norm `3 * 2 ^ (-4 / 3)` in `bccUnitLattice` is achieved. -/
theorem exists_mem_bccUnitLattice_norm_sq_eq :
    ∃ q ∈ bccUnitLattice, q ≠ 0 ∧ ‖q‖ ^ 2 = 3 * (2 : ℝ) ^ (-(4 : ℝ) / 3) := by
  refine ⟨(2 : ℝ) ^ ((1 : ℝ) / 3) • !₂[1 / 2, 1 / 2, 1 / 2], ?_, ?_, ?_⟩
  · exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span ⟨2, rfl⟩)
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, PiLp.zero_apply] at h0
    exact mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num) h0
  · have hpos : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos (by norm_num) _).le
    rw [norm_smul, Real.norm_of_nonneg hpos, mul_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h22 : (2 : ℝ) ^ (-(4 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3 * (2 : ℕ)) * (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      norm_num
    rw [h22]
    norm_num
    ring

/-- The FCC and BCC unit-covolume lattices are not isometric. -/
theorem not_isIsometric_fccUnitLattice_bccUnitLattice :
    ¬ IsIsometric fccUnitLattice bccUnitLattice := by
  refine not_isIsometric_of_shortest_lt
    (fun _ ↦ two_rpow_one_third_le_norm_sq_of_mem_fccUnitLattice) ?_
  obtain ⟨v, hv, hv0, hv_eq⟩ := exists_mem_bccUnitLattice_norm_sq_eq
  refine ⟨v, hv, hv0, ?_⟩
  rw [hv_eq, show (-(4 : ℝ) / 3 : ℝ) = -((4 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num),
    mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_add (by norm_num),
    show (1 : ℝ) / 3 + (4 : ℝ) / 3 = (5 : ℝ) / 3 by norm_num]
  have hcube : (3 : ℝ) ^ 3 < ((2 : ℝ) ^ ((5 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (Real.rpow_pos_of_pos (by norm_num) _).le hcube

/-- The FCC unit-covolume lattice is not isometric to `ℤ³`. -/
theorem not_isIsometric_fccUnitLattice_stdUnitLattice :
    ¬ IsIsometric fccUnitLattice (stdUnitLattice 3) := by
  refine not_isIsometric_of_shortest_lt
    (fun _ ↦ two_rpow_one_third_le_norm_sq_of_mem_fccUnitLattice) ?_
  obtain ⟨v, hv, hv0, hv_eq⟩ := exists_mem_stdUnitLattice_norm_sq_eq_one (d := 3) (by norm_num)
  exact ⟨v, hv, hv0,
    hv_eq ▸ Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 3)⟩

/-- The BCC unit-covolume lattice is not isometric to `ℤ³`. -/
theorem not_isIsometric_bccUnitLattice_stdUnitLattice :
    ¬ IsIsometric bccUnitLattice (stdUnitLattice 3) := by
  refine not_isIsometric_of_shortest_lt
    (fun _ ↦ three_mul_two_rpow_le_norm_sq_of_mem_bccUnitLattice) ?_
  obtain ⟨v, hv, hv0, hv_eq⟩ := exists_mem_stdUnitLattice_norm_sq_eq_one (d := 3) (by norm_num)
  refine ⟨v, hv, hv0, ?_⟩
  rw [hv_eq, show (-(4 : ℝ) / 3 : ℝ) = -((4 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num),
    lt_mul_inv_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), one_mul]
  have hcube : ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 < (3 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hcube

end BenchmarkLattices

/-! ### Planar fundamental domain classification -/

section PlanarClassification

private lemma im_div_ne_zero_of_linearIndependent {u₀ u₁ : ℂ}
    (h : LinearIndependent ℝ ![u₀, u₁]) : (u₁ / u₀).im ≠ 0 := by
  have hu0 : u₀ ≠ 0 := h.ne_zero 0
  intro him
  have hreal : u₁ / u₀ = ((u₁ / u₀).re : ℂ) := Complex.ext rfl (by simpa using him)
  have hdep : ((u₁ / u₀).re • u₀) - u₁ = 0 := by
    rw [Complex.real_smul, ← hreal, div_mul_cancel₀ _ hu0, sub_self]
  have hf := Fintype.linearIndependent_iff.mp h ![(u₁ / u₀).re, -1] (by
    simpa [Fin.sum_univ_two, neg_smul, ← sub_eq_add_neg] using hdep) 1
  simp at hf

private lemma covolume_complex_span_sq {v₀ v₁ : ℂ} {τ : ℍ} (hv0 : v₀ ≠ 0)
    (hv1 : v₁ = (τ : ℂ) * v₀) :
    covolume (Submodule.span ℤ (Set.range ![v₀, v₁])) ^ 2 = τ.im ^ 2 * ‖v₀‖ ^ 4 := by
  have hlin : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0' : (c 0 : ℂ) * v₀ + (c 1 : ℂ) * ((τ : ℂ) * v₀) = 0 := by
      simpa [Fin.sum_univ_two, hv1, Complex.real_smul] using hc
    have hc' : ((c 0 : ℂ) + (c 1 : ℂ) * (τ : ℂ)) * v₀ = 0 := by linear_combination hc0'
    have hz := (mul_eq_zero.mp hc').resolve_right hv0
    have him := congr_arg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, Complex.zero_im] at him
    have hc1 : c 1 = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    have hc0 : c 0 = 0 := by simpa [hc1] using congr_arg Complex.re hz
    fin_cases i <;> assumption
  let B : Basis (Fin 2) ℝ ℂ :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp [Complex.finrank_real_complex])
  have hB : ⇑B = ![v₀, v₁] := by simp [B]
  rw [show Submodule.span ℤ (Set.range ![v₀, v₁]) = Submodule.span ℤ (Set.range B) by rw [hB],
    covolume_span_sq_eq_det_gram B, Matrix.det_fin_two]
  simp only [Matrix.gram_apply, hB, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.inner]
  have h00 : (v₀ * starRingEnd ℂ v₀).re = ‖v₀‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h01 : (v₁ * starRingEnd ℂ v₀).re = τ.re * ‖v₀‖ ^ 2 := by
    rw [hv1, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      UpperHalfPlane.coe_re]
  have h10 : (v₀ * starRingEnd ℂ v₁).re = τ.re * ‖v₀‖ ^ 2 := by
    change ⟪v₁, v₀⟫ = τ.re * ‖v₀‖ ^ 2
    rw [real_inner_comm]
    exact h01
  have h11 : (v₁ * starRingEnd ℂ v₁).re = (τ.re ^ 2 + τ.im ^ 2) * ‖v₀‖ ^ 2 := by
    rw [hv1, Complex.mul_conj, Complex.normSq_mul, Complex.normSq_eq_norm_sq v₀,
      Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.ofReal_re]
    ring
  rw [h00, h01, h10, h11]
  ring

private lemma isIsometric_complex_planarParamLattice (x y : ℝ) :
    IsIsometric (Submodule.span ℤ (Set.range ![((Real.sqrt y)⁻¹ : ℂ),
        ((x * (Real.sqrt y)⁻¹ : ℝ) : ℂ) + (Real.sqrt y : ℝ) * Complex.I]))
      (planarParamLattice x y) := by
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  refine isIsometric_iff_exists_map.mpr ⟨φ.symm, ?_⟩
  rw [planarParamLattice_def, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_two, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, φ,
    LinearIsometryEquiv.symm_symm]
  constructor
  · rintro ⟨_, (rfl | rfl), rfl⟩
    · exact Or.inl (by ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply])
    · exact Or.inr (by ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply])
  · rintro (rfl | rfl)
    · refine ⟨_, Or.inl rfl, ?_⟩
      ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]
    · refine ⟨_, Or.inr rfl, ?_⟩
      ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

private lemma exists_complex_basis_halfFundamentalDomain {Lc : Submodule ℤ ℂ}
    (hLc : IsUnitCovolume Lc) :
    ∃ (τ : ℍ) (v₀ v₁ : ℂ),
      τ ∈ 𝒟 ∧ Submodule.span ℤ (Set.range ![v₀, v₁]) = Lc ∧
      ‖v₀‖ = (Real.sqrt τ.im)⁻¹ ∧ v₁ = (τ : ℂ) * v₀ ∧ v₀ ≠ 0 := by
  have : DiscreteTopology Lc := hLc.discreteTopology
  have : IsZLattice ℝ Lc := hLc.isZLattice
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ Lc) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Lc, Complex.finrank_real_complex]
  let b : Basis (Fin 2) ℤ Lc := (Free.chooseBasis ℤ Lc).reindex (Fintype.equivFinOfCardEq hcard)
  let B := b.ofZLatticeBasis ℝ Lc
  have hB_span : Submodule.span ℤ (Set.range B) = Lc := b.ofZLatticeBasis_span ℝ Lc
  have him_ne : ((B 1) / (B 0)).im ≠ 0 := im_div_ne_zero_of_linearIndependent
    (by convert B.linearIndependent using 1; ext i; fin_cases i <;> rfl)
  obtain ⟨u₀, u₁, hu₀, him_pos, hLc_span⟩ :
      ∃ u₀ u₁ : ℂ, u₀ ≠ 0 ∧ 0 < (u₁ / u₀).im ∧ Submodule.span ℤ (Set.range ![u₀, u₁]) = Lc := by
    rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
    · refine ⟨B 1, B 0, B.ne_zero 1, ?_, ?_⟩
      · rw [← inv_div (B 1) (B 0), Complex.inv_im]
        exact div_pos (neg_pos.mpr him_neg)
          (Complex.normSq_pos.mpr (div_ne_zero (B.ne_zero 1) (B.ne_zero 0)))
      · rw [← hB_span]; congr 1; ext v; simp [Fin.exists_fin_two]; tauto
    · refine ⟨B 0, B 1, B.ne_zero 0, him_pos, ?_⟩
      rw [← hB_span]; congr 1; ext v; simp [Fin.exists_fin_two]; tauto
  let w : ℍ := ⟨u₁ / u₀, him_pos⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd w
  set τ : ℍ := g • w
  let v₀ : ℂ := (g 1 0 : ℂ) * u₁ + (g 1 1 : ℂ) * u₀
  let v₁ : ℂ := (g 0 0 : ℂ) * u₁ + (g 0 1 : ℂ) * u₀
  have hdenom : (g 1 0 : ℂ) * (w : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) w
  have hu₁ : u₁ = (w : ℂ) * u₀ := by dsimp [w]; field_simp [hu₀]
  have hv₀_eq : v₀ = ((g 1 0 : ℂ) * (w : ℂ) + (g 1 1 : ℂ)) * u₀ := by
    dsimp [v₀]; rw [hu₁]; ring
  have hv₀_ne : v₀ ≠ 0 := by rw [hv₀_eq]; exact mul_ne_zero hdenom hu₀
  have hv₁_eq : v₁ = (τ : ℂ) * v₀ := by
    have hτ : (τ : ℂ) = ((g 0 0 : ℂ) * (w : ℂ) + (g 0 1 : ℂ)) /
        ((g 1 0 : ℂ) * (w : ℂ) + (g 1 1 : ℂ)) := by
      rw [show τ = g • w from rfl, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [algebraMap_int_eq]
    rw [hτ, hv₀_eq]
    dsimp [v₁]
    rw [hu₁]
    have hdenom' : (w : ℂ) * (g 1 0 : ℂ) + (g 1 1 : ℂ) ≠ 0 :=
      fun h ↦ hdenom (by linear_combination h)
    field_simp [hdenom, hdenom']
  have hv_span : Submodule.span ℤ (Set.range ![v₀, v₁]) = Lc := by
    rw [← hLc_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z ⟨i, rfl⟩
      fin_cases i <;> dsimp <;> rw [SetLike.mem_coe, mem_span_pair_iff]
      · exact ⟨g 1 1, g 1 0, by simp [v₀]; ring⟩
      · exact ⟨g 0 1, g 0 0, by simp [v₁]; ring⟩
    · have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        rw [← Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)]; exact g.det_coe
      have hdetC : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast hdet
      rintro z ⟨i, rfl⟩
      fin_cases i <;> dsimp <;> rw [SetLike.mem_coe, mem_span_pair_iff]
      · refine ⟨g 0 0, -g 1 0, ?_⟩
        simp only [v₀, v₁, zsmul_eq_mul, Int.cast_neg]
        linear_combination -u₀ * hdetC
      · refine ⟨-g 0 1, g 1 1, ?_⟩
        simp only [v₀, v₁, zsmul_eq_mul, Int.cast_neg]
        linear_combination -u₁ * hdetC
  have hcov_sq : τ.im ^ 2 * ‖v₀‖ ^ 4 = 1 := by
    have h1 := covolume_complex_span_sq hv₀_ne hv₁_eq
    rw [hv_span, hLc.covolume_eq_one, one_pow] at h1
    exact h1.symm
  have hnorm_v₀ : ‖v₀‖ = (Real.sqrt τ.im)⁻¹ := by
    have h2 : (τ.im * ‖v₀‖ ^ 2) ^ 2 = 1 := by linear_combination hcov_sq
    have him_v : τ.im * ‖v₀‖ ^ 2 = 1 :=
      (pow_eq_one_iff_of_nonneg (mul_nonneg τ.im_pos.le (sq_nonneg _)) two_ne_zero).mp h2
    have hsq : ‖v₀‖ ^ 2 = ((Real.sqrt τ.im)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt τ.im_pos.le]; exact eq_inv_of_mul_eq_one_right him_v
    exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq
  exact ⟨τ, v₀, v₁, hg, hv_span, hnorm_v₀, hv₁_eq, hv₀_ne⟩

/-- Every unit-covolume lattice in `EuclideanSpace ℝ (Fin 2)` is isometric to
`planarParamLattice x y` for some `(x, y) ∈ halfFundamentalDomain`. -/
theorem exists_mem_halfFundamentalDomain_isIsometric
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (hL : IsUnitCovolume L) :
    ∃ x y, (x, y) ∈ halfFundamentalDomain ∧ IsIsometric L (planarParamLattice x y) := by
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let Lc : Submodule ℤ ℂ := ZLattice.comap ℝ L φ.symm.toLinearEquiv.toLinearMap
  have hLLc : IsIsometric L Lc := (isIsometric_comap_self L φ.symm).symm
  obtain ⟨τ, v₀, v₁, hg, hv_span, hnorm_v₀, hv₁_eq, hv₀_ne⟩ :=
    exists_complex_basis_halfFundamentalDomain (ZLattice.IsIsometric.isUnitCovolume hLLc hL)
  let a : Circle := ⟨‖v₀‖ / v₀, by simp [Submonoid.unitSphere, hv₀_ne]⟩
  have ha_coe : (a : ℂ) = ‖v₀‖ / v₀ := rfl
  have ha_v₀ : rotation a v₀ = ((Real.sqrt τ.im)⁻¹ : ℂ) := by
    rw [rotation_apply, ha_coe, div_mul_cancel₀ _ hv₀_ne, hnorm_v₀, Complex.ofReal_inv]
  have ha_v₁ : rotation a v₁ =
      ((τ.re * (Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) + (Real.sqrt τ.im : ℝ) * Complex.I := by
    rw [rotation_apply, hv₁_eq, mul_left_comm, ← rotation_apply, ha_v₀]
    have him : (τ.im : ℂ) * ((Real.sqrt τ.im)⁻¹ : ℝ) = Real.sqrt τ.im := by
      rw [← Complex.ofReal_mul]
      congr 1
      exact mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr τ.im_pos).ne' |>.mpr
        (Real.mul_self_sqrt τ.im_pos.le).symm
    calc (τ : ℂ) * ((Real.sqrt τ.im)⁻¹ : ℂ)
        = (τ.re + τ.im * Complex.I) * ((Real.sqrt τ.im)⁻¹ : ℂ) := by
          rw [← Complex.re_add_im τ, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      _ = ((τ.re * (Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) +
            ((τ.im : ℂ) * ((Real.sqrt τ.im)⁻¹ : ℝ)) * Complex.I := by push_cast; ring
      _ = ((τ.re * (Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) + (Real.sqrt τ.im : ℝ) * Complex.I := by rw [him]
  have hnorm_sq : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h1 := hg.1
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
    linarith
  rcases le_or_gt 0 τ.re with hre_nonneg | hre_neg
  · refine ⟨τ.re, τ.im, ⟨hre_nonneg, (le_abs_self τ.re).trans hg.2, τ.im_pos, hnorm_sq⟩, ?_⟩
    refine hLLc.trans (IsIsometric.trans ?_ (isIsometric_complex_planarParamLattice τ.re τ.im))
    refine isIsometric_iff_exists_map.mpr ⟨rotation a, ?_⟩
    rw [← hv_span, Submodule.map_span]
    congr 1; ext z; simp [ha_v₀, ha_v₁]
  · refine ⟨-τ.re, τ.im, ⟨by linarith, (neg_le_abs τ.re).trans hg.2, τ.im_pos, by nlinarith⟩, ?_⟩
    refine hLLc.trans (IsIsometric.trans ?_ (isIsometric_complex_planarParamLattice (-τ.re) τ.im))
    let refl : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rotation (-1))
    refine isIsometric_iff_exists_map.mpr ⟨(rotation a).trans refl, ?_⟩
    rw [← hv_span, Submodule.map_span]
    have hrefl_v₀ : refl (rotation a v₀) = -((Real.sqrt τ.im)⁻¹ : ℂ) := by
      simp [refl, ha_v₀]
    have hrefl_v₁ : refl (rotation a v₁) =
        ((-τ.re * (Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) + (Real.sqrt τ.im : ℝ) * Complex.I := by
      simp only [refl, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply,
        ha_v₁, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      norm_num
    have hset : ((rotation a).trans refl).toLinearEquiv.toLinearMap.restrictScalars ℤ ''
        Set.range ![v₀, v₁] =
        Set.range ![-((Real.sqrt τ.im)⁻¹ : ℂ),
          ((-τ.re * (Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) + (Real.sqrt τ.im : ℝ) * Complex.I] := by
      ext z
      simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_two, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.trans_apply]
      constructor
      · rintro ⟨_, (rfl | rfl), rfl⟩ <;> [exact Or.inl hrefl_v₀.symm; exact Or.inr hrefl_v₁.symm]
      · rintro (rfl | rfl)
        · exact ⟨v₀, Or.inl rfl, hrefl_v₀⟩
        · exact ⟨v₁, Or.inr rfl, hrefl_v₁⟩
    rw [hset]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) <;>
      · rintro z ⟨i, rfl⟩; fin_cases i <;> dsimp <;> rw [SetLike.mem_coe, mem_span_pair_iff]
        · exact ⟨-1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩

end PlanarClassification

end ZLattice

end
