module

public import PaperLib.Analysis.Complex.DistinguishedLog
public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Multidimensional Wiener–Lévy Theorem, Periodic Distinguished Logarithms, and Winding Decomposition

This module develops the function-level multidimensional Wiener algebra $W^d$ on
`EuclideanSpace ℝ (Fin d)` (`DiscreteConvolution.MemWienerAlgebra`), bridges coordinatewise
$2\pi$-periodic functions (`DiscreteConvolution.IsCoordTwoPiPeriodic`) with continuous maps on
`UnitAddTorus (Fin d)`, proves the Hermitian real-coefficient criterion, establishes the
multidimensional Wiener–Lévy holomorphic composition theorem via `TauCeti.holomorphicCalculusOn` and
cycle Cauchy integrals, proves uniform multidimensional trigonometric polynomial approximation, and
deduces the Calderón–Spitzer–Widom / Berger–Lindner periodic Wiener logarithm theorem together with
the unique Bohr–Calderón integer winding-shift decomposition for zero-free functions in $W^d$, as
well as the one-dimensional Bohr–Wiener–Lévy factorization and real winding-logarithm representation
on `DiscreteConvolution.AddLpOneAlgebra ℤ`.

## Main declarations

* `DiscreteConvolution.IsCoordTwoPiPeriodic`,
  `DiscreteConvolution.isCoordTwoPiPeriodic_iff_lattice`,
  `DiscreteConvolution.forall_of_isCoordTwoPiPeriodic_of_cube`,
  `DiscreteConvolution.toUnitAddTorus`, `DiscreteConvolution.fromUnitAddTorus`,
  `DiscreteConvolution.IsCoordTwoPiPeriodic.toContinuousMap`: coordinate $2\pi$-periodicity,
  lattice equivalence, cube determination, and torus descent.
* `DiscreteConvolution.MemWienerAlgebra`,
  `DiscreteConvolution.memWienerAlgebra_iff_exists_summable`: function-level multidimensional
  Wiener algebra $W^d$ and its $\star$-algebra / $1/f$ closure.
* `DiscreteConvolution.torusFourierEval_neg_eq_conj_iff_im_eq_zero`: characterization of Hermitian
  symmetry `f (-z) = conj (f z)` by `(a.ofConv n).im = 0`.
* `DiscreteConvolution.torusFourierEval_holomorphicCalculusOn`,
  `DiscreteConvolution.MemWienerAlgebra.comp_holomorphic`,
  `DiscreteConvolution.MemWienerAlgebra.exp`,
  `DiscreteConvolution.MemWienerAlgebra.clog_of_mapsTo_slitPlane`: character compatibility of the
  holomorphic functional calculus and the multidimensional Wiener–Lévy theorem.
* `DiscreteConvolution.exists_trigPoly_norm_sub_lt`,
  `DiscreteConvolution.memWienerAlgebra_of_exp_eq`,
  `DiscreteConvolution.memWienerAlgebra_distinguishedLog`: uniform trigonometric polynomial
  approximation and periodic Wiener logarithm theorems.
* `DiscreteConvolution.existsUnique_winding_and_wiener_of_zeroFree`,
  `DiscreteConvolution.im_ofConv_eq_zero_of_distinguishedLog_eq`: unique Bohr–Calderón winding-shift
  decomposition and real-coefficient consequence under Hermitian symmetry.
* `DiscreteConvolution.AddLpOneAlgebra.angleCharAlgHom_exp`,
  `DiscreteConvolution.AddLpOneAlgebra.exists_int_mul_exp_eq_of_angleChar_ne_zero`,
  `DiscreteConvolution.AddLpOneAlgebra.exists_winding_and_real_log_of_angleChar_ne_zero`:
  one-dimensional Bohr–Wiener–Lévy factorization and real winding-logarithm representation on
  `AddLpOneAlgebra ℤ`.
* `DiscreteConvolution.expCosAddISinFinTwo`, `DiscreteConvolution.expCoordZeroFinTwo`: nontrivial
  positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* A. P. Calderón, F. Spitzer, H. Widom, *Inversion of Toeplitz matrices*, Illinois J. Math. **3**
  (1959), 490–498, §2.
* W. Rudin, *Fourier Analysis on Groups*, Wiley-Interscience (1962), §6.2.
* D. Berger, A. Lindner, *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued
  distributions*, Bernoulli **28** (2022), 1276–1283.
* David Berger, Alexander Lindner, *A Cram\'er--Wold device for infinite divisibility of
  $\mathbb{Z}^d$-valued distributions*, arXiv:2011.08530 (2020) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace DiscreteConvolution

/-! ### Section 1: Coordinate $2\pi$-Periodicity, Cube Determination, and `UnitAddTorus` Bridge -/

section CoordPeriodic

variable {d : ℕ}

/-- `intVec` sends `Pi.single i m` to `(m : ℝ) • EuclideanSpace.single i 1`. -/
theorem intVec_single (i : Fin d) (m : ℤ) :
    intVec (Pi.single i m) = (m : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [intVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

/-- `intVec` sends the $i$-th standard basis vector `Pi.single i 1` to `EuclideanSpace.single i 1`.
-/
@[simp]
theorem intVec_single_one (i : Fin d) :
    intVec (Pi.single i (1 : ℤ)) = EuclideanSpace.single i (1 : ℝ) := by
  simpa using intVec_single i 1

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℂ` is **$2\pi$-periodic in every coordinate** if
translating by `2π` along each standard basis vector `EuclideanSpace.single i 1` leaves `f`
unchanged. -/
def IsCoordTwoPiPeriodic (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    f (z + (2 * Real.pi) • EuclideanSpace.single i 1) = f z

/-- Definitional equation for `IsCoordTwoPiPeriodic`. -/
theorem isCoordTwoPiPeriodic_def (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsCoordTwoPiPeriodic f = ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      f (z + (2 * Real.pi) • EuclideanSpace.single i 1) = f z :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Logical equivalence characterizing `IsCoordTwoPiPeriodic f` by invariance under `2π`-shifts
along each standard basis vector. -/
@[simp, grind =]
theorem isCoordTwoPiPeriodic_iff {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsCoordTwoPiPeriodic f ↔ ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      f (z + (2 * Real.pi) • EuclideanSpace.single i 1) = f z :=
  Iff.rfl

private lemma isCoordTwoPiPeriodic_add_zsmul_single {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) (m : ℤ) :
    f (z + (2 * Real.pi) • ((m : ℝ) • EuclideanSpace.single i (1 : ℝ))) = f z := by
  let v : EuclideanSpace ℝ (Fin d) := (2 * Real.pi) • EuclideanSpace.single i (1 : ℝ)
  have hind : ∀ n : ℤ, f (z + n • v) = f z := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_one_zsmul, ← add_assoc, hf _ i, ih]
    | pred k ih =>
      have hstep : z + (-(k : ℤ) - 1) • v + v = z + (-(k : ℤ)) • v := by
        rw [add_assoc, ← add_one_zsmul, sub_add_cancel]
      have hprev := hf (z + (-(k : ℤ) - 1) • v) i
      change f (z + (-(k : ℤ) - 1) • v + v) = f (z + (-(k : ℤ) - 1) • v) at hprev
      rw [hstep, ih] at hprev
      exact hprev.symm
  have hv : (2 * Real.pi) • ((m : ℝ) • EuclideanSpace.single i (1 : ℝ)) = m • v := by
    ext j
    simp only [v, PiLp.smul_apply, zsmul_eq_mul, smul_eq_mul]
    ring
  rw [hv]
  exact hind m

/-- Coordinate $2\pi$-periodicity is equivalent to invariance under the full lattice
$2\pi\mathbb{Z}^d$. -/
theorem isCoordTwoPiPeriodic_iff_lattice {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsCoordTwoPiPeriodic f ↔
      ∀ (z : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
        f (z + (2 * Real.pi) • intVec m) = f z := by
  refine ⟨fun hf z m ↦ ?_, fun h z i ↦ ?_⟩
  · have hsum : intVec m = ∑ i : Fin d, (m i : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, Finset.smul_sum]
    have hind : ∀ (s : Finset (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
        f (w + ∑ i ∈ s, (2 * Real.pi) • ((m i : ℝ) • EuclideanSpace.single i (1 : ℝ))) = f w := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro w; simp
      | cons i s his ih =>
        intro w
        have hassoc : w + ((2 * Real.pi) • ((m i : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
            ∑ x ∈ s, (2 * Real.pi) • ((m x : ℝ) • EuclideanSpace.single x (1 : ℝ))) =
            (w + (2 * Real.pi) • ((m i : ℝ) • EuclideanSpace.single i (1 : ℝ))) +
            ∑ x ∈ s, (2 * Real.pi) • ((m x : ℝ) • EuclideanSpace.single x (1 : ℝ)) :=
          (add_assoc _ _ _).symm
        rw [Finset.sum_cons, hassoc,
          ih (w + (2 * Real.pi) • ((m i : ℝ) • EuclideanSpace.single i (1 : ℝ))),
          isCoordTwoPiPeriodic_add_zsmul_single hf w i (m i)]
    exact hind Finset.univ z
  · simpa only [intVec_single_one] using h z (Pi.single i 1)

/-- Translating by `(2 * π) • intVec m` preserves any `IsCoordTwoPiPeriodic` function. -/
theorem IsCoordTwoPiPeriodic.add_two_pi_smul_intVec {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (z : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    f (z + (2 * Real.pi) • intVec m) = f z :=
  isCoordTwoPiPeriodic_iff_lattice.mp hf z m

/-- Every torus Fourier series `torusFourierEval a` is $2\pi$-periodic in every coordinate. -/
theorem isCoordTwoPiPeriodic_torusFourierEval (a : AddLpOneAlgebra (Fin d → ℤ)) :
    IsCoordTwoPiPeriodic (torusFourierEval a) :=
  isCoordTwoPiPeriodic_iff_lattice.mpr (torusFourierEval_periodic a)

private lemma exists_add_two_pi_smul_intVec_mem_Ico (v z : EuclideanSpace ℝ (Fin d)) :
    ∃ m : Fin d → ℤ,
      ∀ i : Fin d, (z + (2 * Real.pi) • intVec m) i ∈ Ico (v i) (v i + 2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨fun i ↦ -⌊(z i - v i) / (2 * Real.pi)⌋, fun i ↦ ?_⟩
  set k : ℤ := ⌊(z i - v i) / (2 * Real.pi)⌋
  have hle : (k : ℝ) * (2 * Real.pi) ≤ z i - v i :=
    (le_div_iff₀ h2pi).mp (Int.floor_le ((z i - v i) / (2 * Real.pi)))
  have hlt : z i - v i < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((z i - v i) / (2 * Real.pi)))
  simp only [PiLp.add_apply, PiLp.smul_apply, intVec_apply, Int.cast_neg, smul_eq_mul, mem_Ico]
  constructor <;> linarith

/-- **Cube determination for coordinate-$2\pi$-periodic functions**: if `P : ℂ → Prop` holds for all
values of `f` on a single closed period cube $\prod_i [v_i, v_i + 2\pi]$, then `P (f z)` holds for
every `z : EuclideanSpace ℝ (Fin d)`. -/
theorem forall_of_isCoordTwoPiPeriodic_of_cube {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) {P : ℂ → Prop} {v : EuclideanSpace ℝ (Fin d)}
    (hcube : ∀ z ∈ {z : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, z i ∈ Icc (v i) (v i + 2 * Real.pi)}, P (f z))
    (z : EuclideanSpace ℝ (Fin d)) : P (f z) := by
  obtain ⟨m, hm⟩ := exists_add_two_pi_smul_intVec_mem_Ico v z
  rw [← hf.add_two_pi_smul_intVec z m]
  exact hcube _ fun i ↦ Ico_subset_Icc_self (hm i)

/-- The range of a coordinate-$2\pi$-periodic function coincides with its image on any closed
period cube $\prod_i [v_i, v_i + 2\pi]$. -/
theorem range_eq_image_cube {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (v : EuclideanSpace ℝ (Fin d)) :
    range f = f '' {z : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, z i ∈ Icc (v i) (v i + 2 * Real.pi)} := by
  refine Subset.antisymm ?_ (image_subset_range f _)
  rintro _ ⟨z, rfl⟩
  exact forall_of_isCoordTwoPiPeriodic_of_cube hf (v := v)
    (fun w hw ↦ mem_image_of_mem f hw) z

private lemma isCompact_periodCube (v : EuclideanSpace ℝ (Fin d)) :
    IsCompact {z : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, z i ∈ Icc (v i) (v i + 2 * Real.pi)} := by
  have heq : {z : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, z i ∈ Icc (v i) (v i + 2 * Real.pi)} =
      (WithLp.toLp 2) '' (univ.pi fun i : Fin d ↦ Icc (v i) (v i + 2 * Real.pi)) := by
    ext z
    constructor
    · intro hz
      exact ⟨WithLp.ofLp z, fun i _ ↦ hz i, rfl⟩
    · rintro ⟨w, hw, rfl⟩ i
      exact hw i (mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- Every continuous coordinate-$2\pi$-periodic function on `EuclideanSpace ℝ (Fin d)` has compact
range in `ℂ`. -/
theorem IsCoordTwoPiPeriodic.isCompact_range {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (hc : Continuous f) : IsCompact (range f) := by
  rw [range_eq_image_cube hf 0]
  exact (isCompact_periodCube 0).image hc

/-- Canonical quotient projection from `EuclideanSpace ℝ (Fin d)` onto `UnitAddTorus (Fin d)`
sending coordinate `z i` to `(z i / (2π) : UnitAddCircle)`. -/
def toUnitAddTorus (z : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ ((z i / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- Definitional equation for `toUnitAddTorus`. -/
theorem toUnitAddTorus_def (z : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus z = fun i ↦ ((z i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- Coordinate evaluation of `toUnitAddTorus z` at `i : Fin d`. -/
@[simp, grind =] theorem toUnitAddTorus_apply (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toUnitAddTorus z i = ((z i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- `toUnitAddTorus` is continuous. -/
theorem continuous_toUnitAddTorus : Continuous (toUnitAddTorus (d := d)) :=
  continuous_pi fun i ↦
    continuous_quot_mk.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).div_const _)

/-- Fundamental-domain section `UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)` mapping each
coordinate `t i : UnitAddCircle` to `2π * (AddCircle.equivIco 1 0 (t i)) ∈ [0, 2π)`. -/
def fromUnitAddTorus (t : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * (AddCircle.equivIco 1 0 (t i) : ℝ))

/-- Definitional equation for `fromUnitAddTorus`. -/
theorem fromUnitAddTorus_def (t : UnitAddTorus (Fin d)) :
    fromUnitAddTorus t =
      WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * (AddCircle.equivIco 1 0 (t i) : ℝ)) := by rfl

/-- Coordinate evaluation of `fromUnitAddTorus t` at `i : Fin d`. -/
@[simp, grind =] theorem fromUnitAddTorus_apply (t : UnitAddTorus (Fin d)) (i : Fin d) :
    fromUnitAddTorus t i = 2 * Real.pi * (AddCircle.equivIco 1 0 (t i) : ℝ) := by rfl

/-- `fromUnitAddTorus` is a right inverse of `toUnitAddTorus`. -/
@[simp] theorem toUnitAddTorus_fromUnitAddTorus (t : UnitAddTorus (Fin d)) :
    toUnitAddTorus (fromUnitAddTorus t) = t := by
  ext i; simp only [toUnitAddTorus_apply, fromUnitAddTorus_apply,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne', AddCircle.coe_equivIco]

/-- `toUnitAddTorus` is surjective onto `UnitAddTorus (Fin d)`. -/
theorem toUnitAddTorus_surjective : Function.Surjective (toUnitAddTorus (d := d)) :=
  fun t ↦ ⟨fromUnitAddTorus t, toUnitAddTorus_fromUnitAddTorus t⟩

private lemma exists_intVec_fromUnitAddTorus_toUnitAddTorus (z : EuclideanSpace ℝ (Fin d)) :
    ∃ m : Fin d → ℤ, fromUnitAddTorus (toUnitAddTorus z) = z + (2 * Real.pi) • intVec m := by
  have hcoord : ∀ i : Fin d, ∃ m : ℤ,
      (AddCircle.equivIco 1 0 (toUnitAddTorus z i) : ℝ) = z i / (2 * Real.pi) + m := by
    intro i
    have hcoe : ((AddCircle.equivIco 1 0 (toUnitAddTorus z i) : ℝ) : UnitAddCircle) =
        ((z i / (2 * Real.pi) : ℝ) : UnitAddCircle) := AddCircle.coe_equivIco
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe)
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢
    linarith
  choose m hm using hcoord
  refine ⟨m, ?_⟩
  ext i
  simp only [fromUnitAddTorus_apply, hm i, PiLp.add_apply, PiLp.smul_apply, intVec_apply,
    smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- Pullback of any function `g : UnitAddTorus (Fin d) → ℂ` along `toUnitAddTorus` is
$2\pi$-periodic in every coordinate. -/
theorem isCoordTwoPiPeriodic_comp_toUnitAddTorus (g : UnitAddTorus (Fin d) → ℂ) :
    IsCoordTwoPiPeriodic (g ∘ toUnitAddTorus) := by
  intro z i
  dsimp only [Function.comp_apply]
  congr 1
  ext j
  simp only [toUnitAddTorus_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, mul_one, add_div, div_self Real.two_pi_pos.ne',
      QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  · simp [hji]

/-- Descend a continuous coordinate-$2\pi$-periodic function `f : EuclideanSpace ℝ (Fin d) → ℂ` to a
bundled continuous function on `UnitAddTorus (Fin d)`. -/
def IsCoordTwoPiPeriodic.toContinuousMap {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (hc : Continuous f) : C(UnitAddTorus (Fin d), ℂ) where
  toFun t := f (fromUnitAddTorus t)
  continuous_toFun := by
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      {z | ∀ i : Fin d, z i ∈ Icc 0 (0 + 2 * Real.pi)}
    have hK_compact : IsCompact K := isCompact_periodCube 0
    have hK_compactSpace : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    let q : K → UnitAddTorus (Fin d) := fun z ↦ toUnitAddTorus z.val
    have hq_cont : Continuous q := continuous_toUnitAddTorus.comp continuous_subtypeVal
    have hq_surj : Function.Surjective q := by
      intro t
      refine ⟨⟨fromUnitAddTorus t, fun i ↦ ?_⟩, toUnitAddTorus_fromUnitAddTorus t⟩
      have hmem := (AddCircle.equivIco 1 0 (t i)).property
      simp only [zero_add, mem_Ico] at hmem
      simp only [fromUnitAddTorus_apply, zero_add, mem_Icc]
      exact ⟨mul_nonneg Real.two_pi_pos.le hmem.1,
        mul_le_of_le_one_right Real.two_pi_pos.le hmem.2.le⟩
    have hq_quot : IsQuotientMap q :=
      hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
    rw [hq_quot.continuous_iff]
    have hcomp : (fun t ↦ f (fromUnitAddTorus t)) ∘ q = fun z : K ↦ f z.val := by
      ext z
      obtain ⟨m, hm⟩ := exists_intVec_fromUnitAddTorus_toUnitAddTorus z.val
      simp only [Function.comp_apply, q, hm, hf.add_two_pi_smul_intVec]
    rw [hcomp]
    exact hc.comp continuous_subtypeVal

/-- Definitional equation for `IsCoordTwoPiPeriodic.toContinuousMap` as an unbundled map. -/
theorem IsCoordTwoPiPeriodic.toContinuousMap_def {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (hc : Continuous f) :
    (hf.toContinuousMap hc : UnitAddTorus (Fin d) → ℂ) = fun t ↦ f (fromUnitAddTorus t) := by
  rfl

/-- Evaluating `hf.toContinuousMap hc` at `t : UnitAddTorus (Fin d)` evaluates `f` at the
fundamental-domain lift `fromUnitAddTorus t`. -/
@[simp, grind =]
theorem IsCoordTwoPiPeriodic.toContinuousMap_apply {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (hc : Continuous f) (t : UnitAddTorus (Fin d)) :
    hf.toContinuousMap hc t = f (fromUnitAddTorus t) := by
  rfl

/-- Evaluating `hf.toContinuousMap hc` at `toUnitAddTorus z` recovers `f z`. -/
theorem IsCoordTwoPiPeriodic.toContinuousMap_toUnitAddTorus {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsCoordTwoPiPeriodic f) (hc : Continuous f) (z : EuclideanSpace ℝ (Fin d)) :
    hf.toContinuousMap hc (toUnitAddTorus z) = f z := by
  rw [hf.toContinuousMap_apply hc]
  obtain ⟨m, hm⟩ := exists_intVec_fromUnitAddTorus_toUnitAddTorus z
  rw [hm, hf.add_two_pi_smul_intVec]

/-- Pulling back the multivariate Fourier monomial `UnitAddTorus.mFourier n` along `toUnitAddTorus`
yields the Euclidean character `z ↦ exp (I * ⟪intVec n, z⟫)`. -/
theorem mFourier_toUnitAddTorus (n : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier n (toUnitAddTorus z) =
      Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) := by
  rw [exp_I_inner_intVec_eq_prod]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toUnitAddTorus_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  field_simp [ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ]

end CoordPeriodic

/-! ### Section 2: Multidimensional Wiener Algebra `MemWienerAlgebra` & Coefficient Uniqueness -/

section WienerFunctionAlgebra

variable {d : ℕ}

/-- `DiscreteConvolution.MemWienerAlgebra f` asserts that `f : EuclideanSpace ℝ (Fin d) → ℂ`
belongs to the $d$-dimensional Wiener algebra $W^d$, i.e., `f = torusFourierEval a` for some
`a : AddLpOneAlgebra (Fin d → ℤ)`. -/
def MemWienerAlgebra (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ a : AddLpOneAlgebra (Fin d → ℤ), torusFourierEval a = f

/-- Definitional equation for `MemWienerAlgebra`. -/
theorem memWienerAlgebra_def (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    MemWienerAlgebra f = ∃ a : AddLpOneAlgebra (Fin d → ℤ), torusFourierEval a = f :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Logical equivalence characterizing `MemWienerAlgebra f` as realization by `torusFourierEval a`
for some `a : AddLpOneAlgebra (Fin d → ℤ)`. -/
@[simp, grind =]
theorem memWienerAlgebra_iff {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    MemWienerAlgebra f ↔ ∃ a : AddLpOneAlgebra (Fin d → ℤ), torusFourierEval a = f :=
  Iff.rfl

/-- Characterization of `MemWienerAlgebra` directly in terms of absolutely summable Fourier
coefficients `c : (Fin d → ℤ) → ℂ`. -/
theorem memWienerAlgebra_iff_exists_summable {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    MemWienerAlgebra f ↔ ∃ c : (Fin d → ℤ) → ℂ, Summable (fun n ↦ ‖c n‖) ∧
      ∀ z, f z = ∑' n, c n * Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨fun n ↦ a.ofConv n, a.summable_norm_ofConv, fun z ↦ ?_⟩,
    fun ⟨c, hc, hf⟩ ↦ ?_⟩
  · rw [← ha, torusFourierEval_def]
  · have hmem : Memℓp c 1 := by
      rw [memℓp_gen_iff zero_lt_one]
      simpa using hc
    refine ⟨AddLpOneAlgebra.toConv ⟨c, hmem⟩, ?_⟩
    ext z
    rw [torusFourierEval_def, hf z]
    rfl

/-- Every `torusFourierEval a` belongs to `MemWienerAlgebra`. -/
theorem memWienerAlgebra_torusFourierEval (a : AddLpOneAlgebra (Fin d → ℤ)) :
    MemWienerAlgebra (torusFourierEval a) := ⟨a, rfl⟩

/-- `0` belongs to the multidimensional Wiener algebra. -/
theorem MemWienerAlgebra.zero : MemWienerAlgebra (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨0, funext torusFourierEval_zero⟩

/-- `1` belongs to the multidimensional Wiener algebra. -/
theorem MemWienerAlgebra.one : MemWienerAlgebra (1 : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨1, funext torusFourierEval_one⟩

/-- Constant functions belong to the multidimensional Wiener algebra. -/
theorem MemWienerAlgebra.const (c : ℂ) :
    MemWienerAlgebra (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  ⟨AddLpOneAlgebra.single 0 c, funext fun _ ↦ by simp⟩

/-- `MemWienerAlgebra` is closed under addition. -/
theorem MemWienerAlgebra.add {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hg : MemWienerAlgebra g) : MemWienerAlgebra (f + g) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, funext (torusFourierEval_add a b)⟩

/-- `MemWienerAlgebra` is closed under negation. -/
theorem MemWienerAlgebra.neg {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemWienerAlgebra f) :
    MemWienerAlgebra (-f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨-a, funext fun z ↦ by simpa using map_neg (torusFourierEvalStarAlgHom z) a⟩

/-- `MemWienerAlgebra` is closed under subtraction. -/
theorem MemWienerAlgebra.sub {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hg : MemWienerAlgebra g) : MemWienerAlgebra (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- `MemWienerAlgebra` is closed under complex scalar multiplication. -/
theorem MemWienerAlgebra.smul (c : ℂ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) : MemWienerAlgebra (c • f) := by
  obtain ⟨a, rfl⟩ := hf; exact ⟨c • a, funext (torusFourierEval_smul c a)⟩

/-- `MemWienerAlgebra` is closed under pointwise multiplication. -/
theorem MemWienerAlgebra.mul {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hg : MemWienerAlgebra g) : MemWienerAlgebra (f * g) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a * b, funext (torusFourierEval_mul a b)⟩

private def conjCoeffs (a : AddLpOneAlgebra (Fin d → ℤ)) : AddLpOneAlgebra (Fin d → ℤ) :=
  have hmem : Memℓp (fun n : Fin d → ℤ ↦ starRingEnd ℂ (a.ofConv n)) 1 := by
    rw [memℓp_gen_iff zero_lt_one]; simpa using a.summable_norm_ofConv
  AddLpOneAlgebra.toConv ⟨fun n ↦ starRingEnd ℂ (a.ofConv n), hmem⟩

private lemma conjCoeffs_ofConv_apply (a : AddLpOneAlgebra (Fin d → ℤ)) (n : Fin d → ℤ) :
    (conjCoeffs a).ofConv n = starRingEnd ℂ (a.ofConv n) := by rfl

private lemma torusFourierEval_conjCoeffs (a : AddLpOneAlgebra (Fin d → ℤ))
    (z : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (conjCoeffs a) z = starRingEnd ℂ (torusFourierEval a (-z)) := by
  rw [torusFourierEval_def, torusFourierEval_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [conjCoeffs_ofConv_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, inner_neg_right, Complex.ofReal_neg]
  congr 2; ring

/-- `MemWienerAlgebra` is closed under Hermitian conjugation `z ↦ conj (f (-z))`. -/
theorem MemWienerAlgebra.conj_neg {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemWienerAlgebra f) :
    MemWienerAlgebra (fun z ↦ starRingEnd ℂ (f (-z))) := by
  obtain ⟨a, rfl⟩ := hf; exact ⟨conjCoeffs a, funext (torusFourierEval_conjCoeffs a)⟩

/-- Every lattice character `z ↦ exp (I * ⟪intVec k, z⟫)` belongs to `MemWienerAlgebra`. -/
theorem MemWienerAlgebra.exp_inner_intVec (k : Fin d → ℤ) :
    MemWienerAlgebra (fun z ↦ Complex.exp (Complex.I * (⟪intVec k, z⟫_ℝ : ℂ))) :=
  ⟨AddLpOneAlgebra.single k 1, funext fun _ ↦ by simp⟩

/-- `MemWienerAlgebra` is closed under finite sums. -/
theorem MemWienerAlgebra.finset_sum {ι : Type*} {s : Finset ι}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ i ∈ s, MemWienerAlgebra (f i)) :
    MemWienerAlgebra (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, funext fun _ ↦ by simp⟩
  | cons a s _ ih =>
    obtain ⟨c, hc⟩ := (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    exact ⟨c, funext fun z ↦ by rw [Finset.sum_cons]; exact congr_fun hc z⟩

/-- Every function in `MemWienerAlgebra` is continuous. -/
theorem MemWienerAlgebra.continuous {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemWienerAlgebra f) :
    Continuous f := by obtain ⟨a, rfl⟩ := hf; exact continuous_torusFourierEval a

/-- Every function in `MemWienerAlgebra` is $2\pi$-periodic in every coordinate. -/
theorem MemWienerAlgebra.isCoordTwoPiPeriodic {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) : IsCoordTwoPiPeriodic f := by
  obtain ⟨a, rfl⟩ := hf; exact isCoordTwoPiPeriodic_torusFourierEval a

/-- **Multidimensional Wiener $1/f$ closure**: if `f` belongs to `MemWienerAlgebra` and vanishes
nowhere on `EuclideanSpace ℝ (Fin d)`, then `f⁻¹` belongs to `MemWienerAlgebra`. -/
theorem MemWienerAlgebra.inv {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hne : ∀ z, f z ≠ 0) : MemWienerAlgebra f⁻¹ := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨u, hu⟩ := isUnit_addLpOneAlgebra_fin_iff.mpr hne
  refine ⟨↑u⁻¹, funext fun z ↦ ?_⟩
  have hmul : torusFourierEval (↑u * ↑u⁻¹) z = 1 := by simp
  rw [torusFourierEval_mul, hu] at hmul; exact eq_inv_of_mul_eq_one_right hmul

section TorusFourierUniqueness

/-- Normalized Haar probability measure on `UnitAddCircle` for torus Fourier coefficients. -/
local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircle :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The `n`-th multivariate Fourier coefficient on `UnitAddTorus (Fin d)` of the descended torus
map of `torusFourierEval a` recovers `a.ofConv n`. -/
theorem mFourierCoeff_torusFourierEval (a : AddLpOneAlgebra (Fin d → ℤ)) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
      ((isCoordTwoPiPeriodic_torusFourierEval a).toContinuousMap
        (continuous_torusFourierEval a)) n = a.ofConv n := by
  set F : C(UnitAddTorus (Fin d), ℂ) :=
    (isCoordTwoPiPeriodic_torusFourierEval a).toContinuousMap (continuous_torusFourierEval a)
  have hsum_norm : Summable fun k : Fin d → ℤ ↦ ‖a.ofConv k • UnitAddTorus.mFourier k‖ := by
    simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using a.summable_norm_ofConv
  obtain ⟨G, hG⟩ := hsum_norm.of_norm
  have hFG : G = F := by
    ext t
    obtain ⟨z, rfl⟩ := toUnitAddTorus_surjective t
    have heval := (ContinuousMap.evalCLM ℂ (toUnitAddTorus z)).hasSum hG
    have hterm : (fun k : Fin d → ℤ ↦
        (ContinuousMap.evalCLM ℂ (toUnitAddTorus z)) (a.ofConv k • UnitAddTorus.mFourier k)) =
        fun k ↦ a.ofConv k * Complex.exp (Complex.I * (⟪intVec k, z⟫_ℝ : ℂ)) := by
      ext k
      simp [ContinuousMap.evalCLM_apply, mFourier_toUnitAddTorus]
    rw [hterm] at heval
    have hF_eval : F (toUnitAddTorus z) = torusFourierEval a z :=
      (isCoordTwoPiPeriodic_torusFourierEval a).toContinuousMap_toUnitAddTorus
        (continuous_torusFourierEval a) z
    rw [hF_eval, torusFourierEval_def]
    exact heval.tsum_eq.symm
  rw [← hFG, ← UnitAddTorus.mFourierCoeff_toLp G n, ← UnitAddTorus.mFourierBasis_repr]
  let ℓ : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 n)).comp
      (ContinuousMap.toLp (E := ℂ) 2 volume ℂ)
  have hℓG : UnitAddTorus.mFourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 volume ℂ G) n =
      ℓ G := by
    rw [UnitAddTorus.mFourierBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis]
    rfl
  rw [hℓG]
  have hmap := hG.mapL ℓ
  have hterm : (fun k : Fin d → ℤ ↦ ℓ (a.ofConv k • UnitAddTorus.mFourier k)) =
      fun k ↦ if k = n then a.ofConv n else 0 := by
    ext k
    have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) n k
    change ⟪UnitAddTorus.mFourierLp 2 n,
      (ContinuousMap.toLp (E := ℂ) 2 volume ℂ) (a.ofConv k • UnitAddTorus.mFourier k)⟫_ℂ = _
    rw [map_smul, inner_smul_right, show ContinuousMap.toLp (E := ℂ) 2 volume ℂ
      (UnitAddTorus.mFourier k) = UnitAddTorus.mFourierLp 2 k from rfl, horth]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hnk : n ≠ k := Ne.symm hkn
      simp [hkn, hnk]
  rw [hterm] at hmap
  exact hmap.unique (hasSum_ite_eq n (a.ofConv n))

private theorem torusFourierEval_injective' : Function.Injective (torusFourierEval (d := d)) := by
  intro a b hab
  ext n
  have hF : (isCoordTwoPiPeriodic_torusFourierEval a).toContinuousMap
      (continuous_torusFourierEval a) =
      (isCoordTwoPiPeriodic_torusFourierEval b).toContinuousMap
      (continuous_torusFourierEval b) := by
    ext t
    simp [hab]
  rw [← mFourierCoeff_torusFourierEval a n, ← mFourierCoeff_torusFourierEval b n, hF]

end TorusFourierUniqueness

/-- **Hermitian real-coefficient criterion**: `torusFourierEval a` satisfies the Hermitian symmetry
`f (-z) = conj (f z)` for all `z` if and only if every Fourier coefficient `a.ofConv n` is real
(`(a.ofConv n).im = 0`). -/
theorem torusFourierEval_neg_eq_conj_iff_im_eq_zero {a : AddLpOneAlgebra (Fin d → ℤ)} :
    (∀ z, torusFourierEval a (-z) = starRingEnd ℂ (torusFourierEval a z)) ↔
      ∀ n : Fin d → ℤ, (a.ofConv n).im = 0 := by
  constructor
  · intro hsym
    have heval : torusFourierEval (conjCoeffs a) = torusFourierEval a := by
      ext z
      rw [torusFourierEval_conjCoeffs, hsym z, Complex.conj_conj]
    have heq : conjCoeffs a = a := torusFourierEval_injective' heval
    intro n
    have hn : starRingEnd ℂ (a.ofConv n) = a.ofConv n := by
      simpa only [conjCoeffs_ofConv_apply] using congrArg (fun x ↦ x.ofConv n) heq
    exact Complex.conj_eq_iff_im.mp hn
  · intro him z
    have heq : conjCoeffs a = a := by
      ext n
      exact Complex.conj_eq_iff_im.mpr (him n)
    have hz := torusFourierEval_conjCoeffs a (-z)
    rw [heq, neg_neg] at hz
    exact hz

/-- Evaluating `torusFourierEval c` at `0` sums all coefficients `∑' n, c.ofConv n`. -/
@[simp]
theorem torusFourierEval_apply_zero (c : AddLpOneAlgebra (Fin d → ℤ)) :
    torusFourierEval c 0 = ∑' n : Fin d → ℤ, c.ofConv n := by
  simp [torusFourierEval_def]

private def complZeroSingletonEquiv :
    ↑((↑({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))ᶜ) ≃ {m : Fin d → ℤ // m ≠ 0} :=
  Equiv.subtypeEquivRight fun m ↦ by simp

/-- `torusFourierEval c 0 = 0` holds if and only if the zero-mode coefficient equals minus the sum
of all nonzero-mode coefficients. -/
theorem torusFourierEval_zero_eq_zero_iff {c : AddLpOneAlgebra (Fin d → ℤ)} :
    torusFourierEval c 0 = 0 ↔
      c.ofConv 0 = -∑' n : {m : Fin d → ℤ // m ≠ 0}, c.ofConv n.val := by
  have hsum : Summable (fun n : Fin d → ℤ ↦ c.ofConv n) := c.summable_norm_ofConv.of_norm
  have hsplit := hsum.sum_add_tsum_compl (s := ({0} : Finset (Fin d → ℤ)))
  simp only [Finset.sum_singleton] at hsplit
  have hsub : (∑' x : ↑((↑({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))ᶜ), c.ofConv x.val) =
      ∑' n : {m : Fin d → ℤ // m ≠ 0}, c.ofConv n.val :=
    complZeroSingletonEquiv.tsum_eq fun n ↦ c.ofConv n.val
  rw [torusFourierEval_apply_zero, ← hsplit, hsub, add_eq_zero_iff_eq_neg]

/-- When `torusFourierEval c 0 = 0`, `torusFourierEval c z` expands as a Lévy–Khintchine lattice
series against `(exp (I * ⟪intVec n, z⟫) - 1)` over nonzero lattice vectors. -/
theorem torusFourierEval_eq_tsum_exp_sub_one_of_eval_zero {c : AddLpOneAlgebra (Fin d → ℤ)}
    (hc0 : torusFourierEval c 0 = 0) (z : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval c z =
      ∑' n : {m : Fin d → ℤ // m ≠ 0},
        c.ofConv n.val * (Complex.exp (Complex.I * (⟪intVec n.val, z⟫_ℝ : ℂ)) - 1) := by
  have hsum_z := summable_torusFourierEval_term c z
  have hsum_0 : Summable (fun n : Fin d → ℤ ↦ c.ofConv n) := c.summable_norm_ofConv.of_norm
  have hdiff : torusFourierEval c z =
      ∑' n : Fin d → ℤ, c.ofConv n * (Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) - 1) := by
    calc torusFourierEval c z = torusFourierEval c z - torusFourierEval c 0 := by
          rw [hc0, sub_zero]
      _ = (∑' n, c.ofConv n * Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ))) -
            ∑' n, c.ofConv n := by rw [torusFourierEval_def, torusFourierEval_apply_zero]
      _ = ∑' n, (c.ofConv n * Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) - c.ofConv n) :=
          (hsum_z.tsum_sub hsum_0).symm
      _ = ∑' n, c.ofConv n * (Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) - 1) :=
          tsum_congr fun n ↦ by ring
  have hsum_sub : Summable fun n : Fin d → ℤ ↦
      c.ofConv n * (Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) - 1) := by
    simpa only [mul_sub, mul_one] using hsum_z.sub hsum_0
  have hsplit := hsum_sub.sum_add_tsum_compl (s := ({0} : Finset (Fin d → ℤ)))
  simp only [Finset.sum_singleton, intVec_zero, inner_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_self, zero_add] at hsplit
  rw [hdiff, ← hsplit]
  exact complZeroSingletonEquiv.tsum_eq
    fun n ↦ c.ofConv n.val * (Complex.exp (Complex.I * (⟪intVec n.val, z⟫_ℝ : ℂ)) - 1)

end WienerFunctionAlgebra

/-! ### Section 3: Character Compatibility & the Multidimensional Wiener–Lévy Theorem -/

section WienerLevy

variable {d : ℕ}

/-- **Character compatibility for `TauCeti.holomorphicCalculusOn` on $\ell^1(\mathbb{Z}^d)$**:
applying the torus Fourier transform at `ξ` to `holomorphicCalculusOn a U ha h` evaluates the
holomorphic function `h` at `torusFourierEval a ξ`. -/
theorem torusFourierEval_holomorphicCalculusOn (a : AddLpOneAlgebra (Fin d → ℤ))
    {U : Set ℂ} (hU : IsOpen U) (hrange : range (torusFourierEval a) ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval
      (TauCeti.holomorphicCalculusOn a ⟨U, hU⟩
        (by rwa [spectrum_addLpOneAlgebra_fin_eq_range])
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ h hh)) ξ =
      h (torusFourierEval a ξ) := by
  let U_open : Opens ℂ := ⟨U, hU⟩
  have ha : spectrum ℂ a ⊆ (U_open : Set ℂ) := by rwa [spectrum_addLpOneAlgebra_fin_eq_range]
  let h_holo : TauCeti.holomorphicFunctions U_open := TauCeti.HolomorphicFunctions.of U_open h hh
  let φAlg : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ := (torusFourierEvalStarAlgHom ξ).toAlgHom
  let φCLM : AddLpOneAlgebra (Fin d → ℤ) →L[ℂ] ℂ :=
    φAlg.toLinearMap.mkContinuous 1 fun b ↦ by simpa [φAlg] using norm_torusFourierEval_le b ξ
  have hφ_apply (b : AddLpOneAlgebra (Fin d → ℤ)) : φCLM b = torusFourierEval b ξ := by
    simp [φCLM, φAlg]
  obtain ⟨Γ, hΓ, hn, hw⟩ := (spectrum.isCompact ℂ a).exists_cycle_windingNumber_eq_one hU ha
  have hΓ_res : Γ.IsIn (resolventSet ℂ a) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2
  have hcont : ContinuousOn
      (fun z ↦ TauCeti.HolomorphicFunctions.extend h_holo z • resolvent a z)
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((TauCeti.HolomorphicFunctions.differentiableOn_extend h_holo).continuousOn.mono
      fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1).smul
      (TauCeti.Contour.Cycle.continuousOn_resolvent hΓ_res)
  rw [← hφ_apply (TauCeti.holomorphicCalculusOn a U_open ha h_holo),
    TauCeti.holomorphicCalculusOn_eq_integral a U_open ha h_holo Γ hΓ hn hw,
    map_smul, smul_eq_mul,
    ← TauCeti.Contour.Cycle.integral_comp_comm
      (fun _ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont) φCLM]
  set w₀ : ℂ := torusFourierEval a ξ
  have hw₀_spec : w₀ ∈ spectrum ℂ a := by
    rw [spectrum_addLpOneAlgebra_fin_eq_range]
    exact mem_range_self ξ
  have hcongr : TauCeti.Contour.Cycle.integral
      (fun z ↦ φCLM (TauCeti.HolomorphicFunctions.extend h_holo z • resolvent a z)) Γ =
      TauCeti.Contour.Cycle.integral (fun z ↦ h z / (z - w₀)) Γ := by
    refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
    have hz_mem := TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz
    have hzU : z ∈ U := hz_mem.1
    have hu : IsUnit (algebraMap ℂ (AddLpOneAlgebra (Fin d → ℤ)) z - a) :=
      spectrum.notMem_iff.mp hz_mem.2
    have hmul_inv : (algebraMap ℂ (AddLpOneAlgebra (Fin d → ℤ)) z - a) * resolvent a z = 1 :=
      Ring.mul_inverse_cancel _ hu
    have hφ_mul : (z - w₀) * torusFourierEval (resolvent a z) ξ = 1 := by
      have h1 := congrArg (torusFourierEvalStarAlgHom ξ) hmul_inv
      simpa only [map_mul, map_sub, AlgHomClass.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, map_one, torusFourierEvalStarAlgHom_apply, w₀] using h1
    have hφ_res : φCLM (resolvent a z) = (z - w₀)⁻¹ := by
      rw [hφ_apply]
      exact eq_inv_of_mul_eq_one_right hφ_mul
    have hext : TauCeti.HolomorphicFunctions.extend h_holo z = h z := by
      rw [TauCeti.HolomorphicFunctions.extend_apply h_holo ⟨z, hzU⟩]
      exact TauCeti.HolomorphicFunctions.of_apply h hh ⟨z, hzU⟩
    rw [map_smul, smul_eq_mul, hext, hφ_res, div_eq_mul_inv]
  have hCU : Γ.IsIn U :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1
  have hoff : w₀ ∉ TauCeti.Contour.Cycle.trace Γ :=
    fun hw₀_tr ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hw₀_tr).2 hw₀_spec
  rw [hcongr, TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous hU hh hCU hn hoff,
    hw w₀ hw₀_spec, mul_one]
  have h2piI : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [h2piI]

/-- **Multidimensional Wiener–Lévy Theorem**: if `f` belongs to the $d$-dimensional Wiener algebra
`MemWienerAlgebra` and `h : ℂ → ℂ` is holomorphic on an open neighborhood `U` of `Set.range f`,
then `h ∘ f` belongs to `MemWienerAlgebra`. -/
theorem MemWienerAlgebra.comp_holomorphic {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) {U : Set ℂ} (hU : IsOpen U) (hrange : range f ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) : MemWienerAlgebra (h ∘ f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨TauCeti.holomorphicCalculusOn a ⟨U, hU⟩
    (by rwa [spectrum_addLpOneAlgebra_fin_eq_range])
    (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ h hh),
    funext (torusFourierEval_holomorphicCalculusOn a hU hrange hh)⟩

/-- Exponential closure of the multidimensional Wiener algebra (`f ∈ W^d → exp ∘ f ∈ W^d`). -/
theorem MemWienerAlgebra.exp {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemWienerAlgebra f) :
    MemWienerAlgebra (fun z ↦ Complex.exp (f z)) :=
  hf.comp_holomorphic isOpen_univ (subset_univ _) Complex.differentiable_exp.differentiableOn

/-- Principal-logarithm closure of the multidimensional Wiener algebra on `Complex.slitPlane`. -/
theorem MemWienerAlgebra.clog_of_mapsTo_slitPlane {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hslit : ∀ z, f z ∈ Complex.slitPlane) :
    MemWienerAlgebra (fun z ↦ Complex.log (f z)) :=
  hf.comp_holomorphic Complex.isOpen_slitPlane (by rintro _ ⟨z, rfl⟩; exact hslit z)
    fun _ hz ↦ (Complex.differentiableAt_log hz).differentiableWithinAt

end WienerLevy

/-! ### Section 4: Multidimensional Trigonometric Polynomial Approximation -/

section TrigPolyApprox

variable {d : ℕ}

/-- **Weierstrass trigonometric polynomial approximation on `EuclideanSpace ℝ (Fin d)`**: every
continuous coordinate-$2\pi$-periodic function `ψ : EuclideanSpace ℝ (Fin d) → ℂ` can be
approximated uniformly on all of `EuclideanSpace ℝ (Fin d)` within any `ε > 0` by a finite
trigonometric polynomial. -/
theorem exists_trigPoly_norm_sub_lt {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ_cont : Continuous ψ) (hper : IsCoordTwoPiPeriodic ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Γ : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ),
      ∀ z : EuclideanSpace ℝ (Fin d),
        ‖ψ z - ∑ k ∈ Γ, b k * Complex.exp (Complex.I * (⟪intVec k, z⟫_ℝ : ℂ))‖ < ε := by
  let Ψ : C(UnitAddTorus (Fin d), ℂ) := hper.toContinuousMap hψ_cont
  have hmem_top : Ψ ∈ (Submodule.span ℂ
      (range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨P, hP_span, hdist⟩ := Metric.mem_closure_iff.mp hmem_top ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_span
  refine ⟨c.support, fun k ↦ c k, fun z ↦ ?_⟩
  have hΨz : Ψ (toUnitAddTorus z) = ψ z := hper.toContinuousMap_toUnitAddTorus hψ_cont z
  have hPz : (c.sum fun k a ↦ a • UnitAddTorus.mFourier k) (toUnitAddTorus z) =
      ∑ k ∈ c.support, c k * Complex.exp (Complex.I * (⟪intVec k, z⟫_ℝ : ℂ)) := by
    simp [Finsupp.sum, sum_apply, mFourier_toUnitAddTorus]
  rw [← hΨz, ← hPz]
  have hle : ‖(Ψ - c.sum fun k a ↦ a • UnitAddTorus.mFourier k) (toUnitAddTorus z)‖ ≤
      ‖Ψ - c.sum fun k a ↦ a • UnitAddTorus.mFourier k‖ :=
    ContinuousMap.norm_coe_le_norm _ _
  rw [dist_eq_norm] at hdist
  exact hle.trans_lt hdist

end TrigPolyApprox

/-! ### Section 5: Periodic Wiener Logarithms and Bohr–Calderón Winding Decomposition -/

section WienerLogarithm

variable {d : ℕ}

private lemma preconnectedSpace_euclideanSpace : PreconnectedSpace (EuclideanSpace ℝ (Fin d)) :=
  ⟨isPreconnected_of_forall (0 : EuclideanSpace ℝ (Fin d)) fun y _ ↦
    ⟨range fun t : ℝ ↦ t • y, subset_univ _, ⟨0, zero_smul ℝ y⟩, ⟨1, one_smul ℝ y⟩,
      isPreconnected_range (continuous_id.smul continuous_const)⟩⟩

/-- **Calderón–Spitzer–Widom periodic logarithm theorem**: if `f` belongs to `MemWienerAlgebra` and
`ψ : EuclideanSpace ℝ (Fin d) → ℂ` is a continuous coordinate-$2\pi$-periodic logarithm of `f`
(`∀ z, exp (ψ z) = f z`), then `ψ` belongs to `MemWienerAlgebra`. -/
theorem memWienerAlgebra_of_exp_eq {f ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hψ_cont : Continuous ψ)
    (hexp : ∀ z, Complex.exp (ψ z) = f z) (hper : IsCoordTwoPiPeriodic ψ) :
    MemWienerAlgebra ψ := by
  obtain ⟨Γ, b, happrox⟩ := exists_trigPoly_norm_sub_lt hψ_cont hper
    (by positivity : 0 < Real.pi / 2)
  let p : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ ∑ k ∈ Γ, b k * Complex.exp (Complex.I * (⟪intVec k, z⟫_ℝ : ℂ))
  have hp : MemWienerAlgebra p :=
    MemWienerAlgebra.finset_sum fun k _ ↦
      (MemWienerAlgebra.exp_inner_intVec k).smul (b k)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ Complex.exp (-p z) * f z
  have hg : MemWienerAlgebra g := hp.neg.exp.mul hf
  have hg_eq : ∀ z, g z = Complex.exp (ψ z - p z) := fun z ↦ by
    dsimp only [g]
    rw [← hexp z, ← Complex.exp_add, neg_add_eq_sub]
  have hg_slit : ∀ z, g z ∈ Complex.slitPlane := by
    intro z
    rw [hg_eq z, Complex.mem_slitPlane_iff]
    left
    have him_abs : |(ψ z - p z).im| < Real.pi / 2 :=
      (Complex.abs_im_le_norm _).trans_lt (happrox z)
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him_abs))
  have hlog_g : (fun z ↦ Complex.log (g z)) = fun z ↦ ψ z - p z := by
    ext z
    have him_abs : |(ψ z - p z).im| < Real.pi / 2 :=
      (Complex.abs_im_le_norm _).trans_lt (happrox z)
    obtain ⟨h1, h2⟩ := abs_lt.mp him_abs
    rw [hg_eq z, Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hdiff_mem : MemWienerAlgebra (fun z ↦ ψ z - p z) := by
    rw [← hlog_g]
    exact hg.clog_of_mapsTo_slitPlane hg_slit
  have hsum : ψ = (fun z ↦ ψ z - p z) + p := funext fun z ↦ (sub_add_cancel (ψ z) (p z)).symm
  rw [hsum]
  exact hdiff_mem.add hp

/-- **Multivariate periodic distinguished logarithm theorem**: if `f` belongs to `MemWienerAlgebra`,
vanishes nowhere on `EuclideanSpace ℝ (Fin d)`, and its canonical continuous logarithm
`PaperLib.Complex.continuousLog f` is $2\pi$-periodic in every coordinate, then
`PaperLib.Complex.continuousLog f` belongs to `MemWienerAlgebra`. -/
theorem memWienerAlgebra_distinguishedLog {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hne : ∀ z, f z ≠ 0)
    (hper : IsCoordTwoPiPeriodic (PaperLib.Complex.continuousLog f)) :
    MemWienerAlgebra (PaperLib.Complex.continuousLog f) :=
  memWienerAlgebra_of_exp_eq hf (PaperLib.Complex.continuous_continuousLog hf.continuous hne)
    (PaperLib.Complex.exp_continuousLog hf.continuous hne) hper

private lemma inner_intVec_add_two_pi_single (k : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    Complex.I * (⟪intVec k, z + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) =
      Complex.I * (⟪intVec k, z⟫_ℝ : ℂ) + (k j : ℂ) * (2 * ↑Real.pi * Complex.I) := by
  have hj : ⟪intVec k, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = (k j : ℝ) := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial, intVec_apply]
  rw [inner_add_right, real_inner_smul_right, hj, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

/-- **Bohr–Calderón winding-shift decomposition**: for every zero-free function `f` in the
$d$-dimensional Wiener algebra `MemWienerAlgebra` normalized by `f 0 = 1`, there exists a unique
pair `(k, c) : (Fin d → ℤ) × AddLpOneAlgebra (Fin d → ℤ)` such that `torusFourierEval c 0 = 0` and
`PaperLib.Complex.continuousLog f z = I * ⟪intVec k, z⟫ + torusFourierEval c z` for all `z`. -/
theorem existsUnique_winding_and_wiener_of_zeroFree {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hf0 : f 0 = 1) (hne : ∀ z, f z ≠ 0) :
    ∃! p : (Fin d → ℤ) × AddLpOneAlgebra (Fin d → ℤ),
      torusFourierEval p.2 0 = 0 ∧
        ∀ z : EuclideanSpace ℝ (Fin d),
          PaperLib.Complex.continuousLog f z =
            Complex.I * (⟪intVec p.1, z⟫_ℝ : ℂ) + torusFourierEval p.2 z := by
  have _ : PreconnectedSpace (EuclideanSpace ℝ (Fin d)) := preconnectedSpace_euclideanSpace
  set ψ := PaperLib.Complex.continuousLog f
  have hψ : PaperLib.Complex.IsDistinguishedLog f ψ :=
    PaperLib.Complex.isDistinguishedLog_continuousLog hf.continuous hf0 hne
  have hwind : ∀ j : Fin d, ∃ kj : ℤ, ∀ z : EuclideanSpace ℝ (Fin d),
      ψ (z + (2 * Real.pi) • EuclideanSpace.single j 1) =
        ψ z + (kj : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    intro j
    exact TauCeti.exists_int_forall_eq_add_of_exp_eq hψ.continuous
      (hψ.continuous.comp (continuous_id.add continuous_const)) fun z ↦ by
        rw [hψ.exp_eq, hψ.exp_eq, hf.isCoordTwoPiPeriodic z j]
  choose k hk using hwind
  let ψ_tilde : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ ψ z - Complex.I * (⟪intVec k, z⟫_ℝ : ℂ)
  have hψ_tilde_cont : Continuous ψ_tilde :=
    hψ.continuous.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hψ_tilde_per : IsCoordTwoPiPeriodic ψ_tilde := by
    intro z j
    dsimp only [ψ_tilde]
    rw [hk j z, inner_intVec_add_two_pi_single]
    ring
  have htarget_mem : MemWienerAlgebra
      (f * fun z ↦ Complex.exp (Complex.I * (⟪intVec (-k), z⟫_ℝ : ℂ))) :=
    hf.mul (MemWienerAlgebra.exp_inner_intVec (-k))
  have hψ_tilde_exp : ∀ z, Complex.exp (ψ_tilde z) =
      (f * fun w ↦ Complex.exp (Complex.I * (⟪intVec (-k), w⟫_ℝ : ℂ))) z := by
    intro z
    dsimp only [ψ_tilde, Pi.mul_apply]
    rw [sub_eq_add_neg, Complex.exp_add, hψ.exp_eq z, intVec_neg, inner_neg_left,
      Complex.ofReal_neg, mul_neg]
  obtain ⟨c, hc⟩ := memWienerAlgebra_of_exp_eq htarget_mem hψ_tilde_cont hψ_tilde_exp hψ_tilde_per
  have hc0 : torusFourierEval c 0 = 0 := by
    rw [hc]
    simp [ψ_tilde, hψ.map_zero]
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin d),
      ψ z = Complex.I * (⟪intVec k, z⟫_ℝ : ℂ) + torusFourierEval c z := fun z ↦ by
    rw [hc]
    dsimp only [ψ_tilde]
    ring
  refine ⟨(k, c), ⟨hc0, hdecomp⟩, ?_⟩
  rintro ⟨k', c'⟩ ⟨-, hdecomp'⟩
  dsimp only at hdecomp'
  have hk_eq : k' = k := by
    ext j
    have h2piI : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heval1 := hdecomp ((2 * Real.pi) • EuclideanSpace.single j 1)
    have heval2 := hdecomp' ((2 * Real.pi) • EuclideanSpace.single j 1)
    have h0_1 := hdecomp 0
    have h0_2 := hdecomp' 0
    have hper1 : torusFourierEval c ((2 * Real.pi) • EuclideanSpace.single j 1) =
        torusFourierEval c 0 := by
      simpa using isCoordTwoPiPeriodic_torusFourierEval c 0 j
    have hper2 : torusFourierEval c' ((2 * Real.pi) • EuclideanSpace.single j 1) =
        torusFourierEval c' 0 := by
      simpa using isCoordTwoPiPeriodic_torusFourierEval c' 0 j
    have hin1 := inner_intVec_add_two_pi_single k 0 j
    have hin2 := inner_intVec_add_two_pi_single k' 0 j
    simp only [zero_add, inner_zero_right, Complex.ofReal_zero, mul_zero] at hin1 hin2 h0_1 h0_2
    rw [hin1, hper1, ← h0_1] at heval1
    rw [hin2, hper2, ← h0_2] at heval2
    have hlin : (k' j : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (k j : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      linear_combination heval1 - heval2
    exact Int.cast_inj.mp (mul_right_cancel₀ h2piI hlin)
  subst hk_eq
  have hc_eq : c' = c := by
    apply torusFourierEval_injective'
    ext z
    have h1 := hdecomp z
    have h2 := hdecomp' z
    linear_combination h1 - h2
  rw [hc_eq]

/-- If `f` in `MemWienerAlgebra` is zero-free with `f 0 = 1` and satisfies the Hermitian symmetry
`f (-z) = conj (f z)`, then the Wiener component `c` in any Bohr–Calderón decomposition
`continuousLog f z = I * ⟪intVec k, z⟫ + torusFourierEval c z` has real Fourier coefficients
(`∀ n, (c.ofConv n).im = 0`). -/
theorem im_ofConv_eq_zero_of_distinguishedLog_eq {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemWienerAlgebra f) (hf0 : f 0 = 1) (hne : ∀ z, f z ≠ 0)
    (hsym : ∀ z, f (-z) = starRingEnd ℂ (f z)) {k : Fin d → ℤ}
    {c : AddLpOneAlgebra (Fin d → ℤ)}
    (hdecomp : ∀ z, PaperLib.Complex.continuousLog f z =
      Complex.I * (⟪intVec k, z⟫_ℝ : ℂ) + torusFourierEval c z)
    (n : Fin d → ℤ) : (c.ofConv n).im = 0 := by
  refine torusFourierEval_neg_eq_conj_iff_im_eq_zero.mp (fun z ↦ ?_) n
  have hψ_sym := PaperLib.Complex.continuousLog_neg_eq_conj hf.continuous hf0 hne hsym z
  have hz := hdecomp z
  have hnz := hdecomp (-z)
  rw [inner_neg_right, Complex.ofReal_neg, mul_neg] at hnz
  have hconj := congrArg (starRingEnd ℂ) hz
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at hconj
  linear_combination -hnz + hψ_sym + hconj

end WienerLogarithm

/-! ### Section 5b: One-Dimensional Bohr–Wiener–Lévy Factorization on `AddLpOneAlgebra ℤ` -/

namespace AddLpOneAlgebra

section OneDimBohrWienerLevy

/-- `angleCharAlgHom θ` intertwines `NormedSpace.exp` on `AddLpOneAlgebra ℤ` with
`Complex.exp`. -/
@[simp]
theorem angleCharAlgHom_exp (θ : ℝ) (a : AddLpOneAlgebra ℤ) :
    angleCharAlgHom θ (NormedSpace.exp a) = Complex.exp (angleCharAlgHom θ a) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (angleCharAlgHom θ)
    (continuous_angleCharAlgHom θ) a
    ((NormedSpace.expSeries_radius_eq_top ℂ (AddLpOneAlgebra ℤ)).symm ▸ edist_lt_top _ _)

private def finOneEquivInt : (Fin 1 → ℤ) ≃ ℤ where
  toFun n := n 0
  invFun k _ := k
  left_inv n := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

private def toFinOne (a : AddLpOneAlgebra ℤ) : AddLpOneAlgebra (Fin 1 → ℤ) :=
  toConv ⟨fun n ↦ a.ofConv (n 0), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact (finOneEquivInt.summable_iff (f := fun k ↦ ‖a.ofConv k‖)).2 a.summable_norm_ofConv⟩

private def fromFinOne (c : AddLpOneAlgebra (Fin 1 → ℤ)) : AddLpOneAlgebra ℤ :=
  toConv ⟨fun k ↦ c.ofConv (fun _ ↦ k), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact (finOneEquivInt.symm.summable_iff (f := fun n ↦ ‖c.ofConv n‖)).2
      c.summable_norm_ofConv⟩

private lemma ofConv_toFinOne (a : AddLpOneAlgebra ℤ) (n : Fin 1 → ℤ) :
    (toFinOne a).ofConv n = a.ofConv (n 0) := rfl

private lemma ofConv_fromFinOne (c : AddLpOneAlgebra (Fin 1 → ℤ)) (k : ℤ) :
    (fromFinOne c).ofConv k = c.ofConv (fun _ ↦ k) := rfl

private lemma inner_intVec_finOne (n : Fin 1 → ℤ) (z : EuclideanSpace ℝ (Fin 1)) :
    ⟪intVec n, z⟫_ℝ = (n 0 : ℝ) * z 0 := by
  rw [inner_intVec, Fin.sum_univ_one]

private lemma torusFourierEval_toFinOne (a : AddLpOneAlgebra ℤ) (z : EuclideanSpace ℝ (Fin 1)) :
    torusFourierEval (toFinOne a) z = angleCharAlgHom (z 0) a := by
  rw [torusFourierEval_def, angleCharAlgHom_apply]
  refine (tsum_congr fun n ↦ ?_).trans
    (finOneEquivInt.tsum_eq fun k ↦
      a.ofConv k * Complex.exp (Complex.I * (k : ℂ) * (z 0 : ℂ)))
  change a.ofConv (n 0) * Complex.exp (Complex.I * (⟪intVec n, z⟫_ℝ : ℂ)) =
    a.ofConv (n 0) * Complex.exp (Complex.I * ((n 0 : ℤ) : ℂ) * (z 0 : ℂ))
  rw [inner_intVec_finOne, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]

private lemma angleCharAlgHom_fromFinOne (c : AddLpOneAlgebra (Fin 1 → ℤ)) (θ : ℝ) :
    angleCharAlgHom θ (fromFinOne c) =
      torusFourierEval c (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)) := by
  rw [angleCharAlgHom_apply, torusFourierEval_def]
  refine (tsum_congr fun k ↦ ?_).trans
    (finOneEquivInt.symm.tsum_eq fun n ↦
      c.ofConv n * Complex.exp
        (Complex.I * (⟪intVec n, WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)⟫_ℝ : ℂ)))
  change c.ofConv (fun _ ↦ k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
    c.ofConv (fun _ ↦ k) * Complex.exp
      (Complex.I * (⟪intVec (fun _ : Fin 1 ↦ k), WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)⟫_ℝ : ℂ))
  have hz0 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ) : EuclideanSpace ℝ (Fin 1)) 0 = θ := rfl
  rw [inner_intVec_finOne, hz0, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]

/-- **Bohr–Wiener–Lévy factorization on `AddLpOneAlgebra ℤ`**: every `a : AddLpOneAlgebra ℤ` whose
angle Fourier series `angleCharAlgHom θ a` is everywhere nonzero on `ℝ` factors in
`AddLpOneAlgebra ℤ` as `single m 1 * NormedSpace.exp w` for an integer winding number `m : ℤ` and
an element `w : AddLpOneAlgebra ℤ`. -/
theorem exists_int_mul_exp_eq_of_angleChar_ne_zero {a : AddLpOneAlgebra ℤ}
    (hne : ∀ θ : ℝ, angleCharAlgHom θ a ≠ 0) :
    ∃ (m : ℤ) (w : AddLpOneAlgebra ℤ), a = single m 1 * NormedSpace.exp w := by
  let c₀ : ℂ := angleCharAlgHom 0 a
  have hc₀ : c₀ ≠ 0 := hne 0
  let a₀ : AddLpOneAlgebra (Fin 1 → ℤ) := c₀⁻¹ • toFinOne a
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℂ := torusFourierEval a₀
  have hf₀ : MemWienerAlgebra f₀ := memWienerAlgebra_torusFourierEval a₀
  have hf₀_eval (z : EuclideanSpace ℝ (Fin 1)) : f₀ z = c₀⁻¹ * angleCharAlgHom (z 0) a := by
    simp [f₀, a₀, torusFourierEval_toFinOne]
  have hf₀_zero : f₀ 0 = 1 := by
    rw [hf₀_eval 0]
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h0]
    exact inv_mul_cancel₀ hc₀
  have hf₀_ne : ∀ z : EuclideanSpace ℝ (Fin 1), f₀ z ≠ 0 := fun z ↦ by
    rw [hf₀_eval z]
    exact mul_ne_zero (inv_ne_zero hc₀) (hne (z 0))
  obtain ⟨⟨k, c⟩, ⟨-, hdecomp⟩, -⟩ :=
    existsUnique_winding_and_wiener_of_zeroFree hf₀ hf₀_zero hf₀_ne
  refine ⟨k 0, (Complex.log c₀) • (1 : AddLpOneAlgebra ℤ) + fromFinOne c, ?_⟩
  apply ext_angleCharAlgHom
  intro θ
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)
  have hz0 : z 0 = θ := rfl
  have hexp_f₀ : Complex.exp (Complex.I * ((k 0 : ℂ) * (θ : ℂ)) + torusFourierEval c z) =
      c₀⁻¹ * angleCharAlgHom θ a := by
    have hin : (⟪intVec k, z⟫_ℝ : ℂ) = (k 0 : ℂ) * (θ : ℂ) := by
      rw [inner_intVec_finOne, hz0, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [← hin, ← hdecomp z, PaperLib.Complex.exp_continuousLog hf₀.continuous hf₀_ne z,
      hf₀_eval z, hz0]
  rw [map_mul, angleCharAlgHom_single, one_mul, angleCharAlgHom_exp, map_add, map_smul, map_one,
    smul_eq_mul, mul_one, angleCharAlgHom_fromFinOne,
    show (Complex.I * ((k 0 : ℤ) : ℂ) * (θ : ℂ)) = Complex.I * ((k 0 : ℂ) * (θ : ℂ)) by ring,
    ← Complex.exp_add,
    show Complex.I * ((k 0 : ℂ) * (θ : ℂ)) + (Complex.log c₀ + torusFourierEval c z) =
      Complex.log c₀ + (Complex.I * ((k 0 : ℂ) * (θ : ℂ)) + torusFourierEval c z) by ring,
    Complex.exp_add, Complex.exp_log hc₀, hexp_f₀, ← mul_assoc, mul_inv_cancel₀ hc₀, one_mul]

/-- **Real winding-logarithm representation on `AddLpOneAlgebra ℤ`**: if `a : AddLpOneAlgebra ℤ`
has real coordinates, satisfies `angleCharAlgHom 0 a = 1`, and vanishes nowhere on `ℝ`, then there
exist an integer winding number `m : ℤ` and an $\ell^1$ real sequence `b : ℤ → ℝ` with `b 0 = 0`
such that `angleCharAlgHom θ a = exp (I * m * θ + ∑' k : ℤ, b k * (exp (I * k * θ) - 1))` for all
`θ : ℝ`. -/
theorem exists_winding_and_real_log_of_angleChar_ne_zero {a : AddLpOneAlgebra ℤ}
    (hre : ∀ k : ℤ, (a.ofConv k).im = 0) (h0 : angleCharAlgHom 0 a = 1)
    (hne : ∀ θ : ℝ, angleCharAlgHom θ a ≠ 0) :
    ∃ (m : ℤ) (b : ℤ → ℝ), b 0 = 0 ∧ Summable (fun k : ℤ ↦ |b k|) ∧
      ∀ θ : ℝ, angleCharAlgHom θ a =
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ) +
          ∑' k : ℤ, (b k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1)) := by
  let a₁ : AddLpOneAlgebra (Fin 1 → ℤ) := toFinOne a
  let f : EuclideanSpace ℝ (Fin 1) → ℂ := torusFourierEval a₁
  have hf : MemWienerAlgebra f := memWienerAlgebra_torusFourierEval a₁
  have hf0 : f 0 = 1 := by
    rw [show f 0 = torusFourierEval a₁ 0 from rfl, torusFourierEval_toFinOne]
    exact h0
  have hf_ne : ∀ z : EuclideanSpace ℝ (Fin 1), f z ≠ 0 := fun z ↦ by
    rw [show f z = torusFourierEval a₁ z from rfl, torusFourierEval_toFinOne]
    exact hne (z 0)
  have hsym : ∀ z : EuclideanSpace ℝ (Fin 1), f (-z) = starRingEnd ℂ (f z) :=
    torusFourierEval_neg_eq_conj_iff_im_eq_zero.mpr fun n ↦ hre (n 0)
  obtain ⟨⟨k, c⟩, ⟨hc0, hdecomp⟩, -⟩ := existsUnique_winding_and_wiener_of_zeroFree hf hf0 hf_ne
  have hc_im : ∀ n : Fin 1 → ℤ, (c.ofConv n).im = 0 :=
    im_ofConv_eq_zero_of_distinguishedLog_eq hf hf0 hf_ne hsym hdecomp
  let c₀ : AddLpOneAlgebra ℤ := fromFinOne c
  let b : ℤ → ℝ := fun j ↦ if j = 0 then 0 else (c₀.ofConv j).re
  refine ⟨k 0, b, by simp [b], ?_, fun θ ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) c₀.summable_norm_ofConv
    dsimp [b]; split_ifs
    · rw [abs_zero]; exact norm_nonneg _
    · exact Complex.abs_re_le_norm (c₀.ofConv j)
  · let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ θ)
    have hz0 : z 0 = θ := rfl
    have hsum_exp : Summable fun j : ℤ ↦
        c₀.ofConv j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      refine Summable.of_norm <| c₀.summable_norm_ofConv.congr fun j ↦ ?_
      have hnorm1 : ‖Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hnorm1, mul_one]
    have hsum_coeff : Summable fun j : ℤ ↦ c₀.ofConv j := c₀.summable_norm_ofConv.of_norm
    have hterm : ∀ j : ℤ,
        (b j : ℂ) * (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) - 1) =
          c₀.ofConv j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) - c₀.ofConv j := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [b]
      · have hre_c : ((c₀.ofConv j).re : ℂ) = c₀.ofConv j :=
          Complex.ext rfl (hc_im (fun _ ↦ j)).symm
        simp [b, hj, hre_c, mul_sub]
    have hc0_sum : ∑' j : ℤ, c₀.ofConv j = 0 := by
      rw [← angleCharAlgHom_zero_apply c₀, angleCharAlgHom_fromFinOne]
      simpa only [show WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl] using hc0
    have htsum_b : (∑' j : ℤ, (b j : ℂ) * (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) - 1)) =
        torusFourierEval c z := by
      rw [tsum_congr hterm, hsum_exp.tsum_sub hsum_coeff, hc0_sum, sub_zero,
        ← angleCharAlgHom_apply, angleCharAlgHom_fromFinOne]
    have hin : Complex.I * ((k 0 : ℤ) : ℂ) * (θ : ℂ) = Complex.I * (⟪intVec k, z⟫_ℝ : ℂ) := by
      rw [inner_intVec_finOne, hz0, Complex.ofReal_mul, Complex.ofReal_intCast]; ring
    rw [htsum_b, hin, ← hdecomp z, PaperLib.Complex.exp_continuousLog hf.continuous hf_ne z,
      show f z = torusFourierEval a₁ z from rfl, torusFourierEval_toFinOne, hz0]

end OneDimBohrWienerLevy
end AddLpOneAlgebra

/-! ### Section 6: Nontrivial Positive and Negative Witnesses on `Fin 2` -/

section WitnessesFinTwo

/-- Positive witness function `f(z) = exp (cos (z 0) + I * sin (z 1))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def expCosAddISinFinTwo (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp ((Real.cos (z 0) : ℂ) + Complex.I * (Real.sin (z 1) : ℂ))

/-- Definitional equation for `expCosAddISinFinTwo` as a function on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem expCosAddISinFinTwo_def :
    expCosAddISinFinTwo = fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Real.cos (z 0) : ℂ) + Complex.I * (Real.sin (z 1) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `expCosAddISinFinTwo` at `z : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem expCosAddISinFinTwo_apply (z : EuclideanSpace ℝ (Fin 2)) :
    expCosAddISinFinTwo z =
      Complex.exp ((Real.cos (z 0) : ℂ) + Complex.I * (Real.sin (z 1) : ℂ)) := by
  rfl

private lemma memWienerAlgebra_cos_add_I_sin_finTwo :
    MemWienerAlgebra (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos (z 0) : ℂ) + Complex.I * (Real.sin (z 1) : ℂ)) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos (z 0) : ℂ) + Complex.I * (Real.sin (z 1) : ℂ)) =
      (1 / 2 : ℂ) • (fun z ↦ Complex.exp (Complex.I *
          (⟪intVec (Pi.single (0 : Fin 2) (1 : ℤ)), z⟫_ℝ : ℂ))) +
      (1 / 2 : ℂ) • (fun z ↦ Complex.exp (Complex.I *
          (⟪intVec (Pi.single (0 : Fin 2) (-1 : ℤ)), z⟫_ℝ : ℂ))) +
      (1 / 2 : ℂ) • (fun z ↦ Complex.exp (Complex.I *
          (⟪intVec (Pi.single (1 : Fin 2) (1 : ℤ)), z⟫_ℝ : ℂ))) -
      (1 / 2 : ℂ) • (fun z ↦ Complex.exp (Complex.I *
          (⟪intVec (Pi.single (1 : Fin 2) (-1 : ℤ)), z⟫_ℝ : ℂ))) := by
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_intVec_single,
      Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Complex.ofReal_neg, mul_neg,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
    have h0 : (z 0 : ℂ) * Complex.I = Complex.I * (z 0 : ℂ) := mul_comm _ _
    have h0' : -(z 0 : ℂ) * Complex.I = -(Complex.I * (z 0 : ℂ)) := by ring
    have h1 : (z 1 : ℂ) * Complex.I = Complex.I * (z 1 : ℂ) := mul_comm _ _
    have h1' : -(z 1 : ℂ) * Complex.I = -(Complex.I * (z 1 : ℂ)) := by ring
    rw [h0, h0', h1, h1']
    linear_combination
      ((Complex.exp (-(Complex.I * (z 1 : ℂ))) - Complex.exp (Complex.I * (z 1 : ℂ))) / 2) *
        Complex.I_sq
  rw [heq]
  exact (((MemWienerAlgebra.exp_inner_intVec _).smul _).add
    ((MemWienerAlgebra.exp_inner_intVec _).smul _)).add
    ((MemWienerAlgebra.exp_inner_intVec _).smul _) |>.sub
    ((MemWienerAlgebra.exp_inner_intVec _).smul _)

/-- `expCosAddISinFinTwo` belongs to `MemWienerAlgebra` and is everywhere nonzero on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem memWienerAlgebra_expCosAddISinFinTwo :
    MemWienerAlgebra expCosAddISinFinTwo ∧ ∀ z, expCosAddISinFinTwo z ≠ 0 :=
  ⟨memWienerAlgebra_cos_add_I_sin_finTwo.exp, fun _ ↦ Complex.exp_ne_zero _⟩

/-- **Positive witness on `Fin 2`**: `PaperLib.Complex.continuousLog expCosAddISinFinTwo` is
coordinate $2\pi$-periodic and belongs to `MemWienerAlgebra`. -/
theorem distinguishedLog_expCosAddISinFinTwo_memWienerAlgebra :
    IsCoordTwoPiPeriodic (PaperLib.Complex.continuousLog expCosAddISinFinTwo) ∧
      MemWienerAlgebra (PaperLib.Complex.continuousLog expCosAddISinFinTwo) := by
  have _ : PreconnectedSpace (EuclideanSpace ℝ (Fin 2)) := preconnectedSpace_euclideanSpace
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun z ↦ (Real.cos (z 0) : ℂ) + Complex.I * (Real.sin (z 1) : ℂ)
  have hg_mem : MemWienerAlgebra g := memWienerAlgebra_cos_add_I_sin_finTwo
  have hlog_eq : PaperLib.Complex.continuousLog expCosAddISinFinTwo = g := by
    obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hg_mem.continuous
      (PaperLib.Complex.continuous_continuousLog memWienerAlgebra_expCosAddISinFinTwo.1.continuous
        memWienerAlgebra_expCosAddISinFinTwo.2) fun z ↦
        (PaperLib.Complex.exp_continuousLog memWienerAlgebra_expCosAddISinFinTwo.1.continuous
          memWienerAlgebra_expCosAddISinFinTwo.2 z).symm
    have hk0 : (k : ℂ) * (2 * ↑Real.pi * Complex.I) = 0 := by
      have h0 := hk 0
      have hg0 : g 0 = 1 := by simp [g]
      have hf0 : expCosAddISinFinTwo 0 = Complex.exp 1 := by simp
      have hlog1 : Complex.log (Complex.exp 1) = 1 :=
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
      rw [PaperLib.Complex.continuousLog_zero, hf0, hlog1, hg0] at h0
      linear_combination -h0
    ext z
    rw [hk z, hk0, add_zero]
  have hper : IsCoordTwoPiPeriodic (PaperLib.Complex.continuousLog expCosAddISinFinTwo) := by
    rw [hlog_eq]
    exact hg_mem.isCoordTwoPiPeriodic
  exact ⟨hper, memWienerAlgebra_distinguishedLog memWienerAlgebra_expCosAddISinFinTwo.1
    memWienerAlgebra_expCosAddISinFinTwo.2 hper⟩

/-- Winding character witness `f(z) = exp (I * z 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def expCoordZeroFinTwo (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (z 0 : ℂ))

/-- Definitional equation for `expCoordZeroFinTwo` as a function on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem expCoordZeroFinTwo_def :
    expCoordZeroFinTwo =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (z 0 : ℂ)) := by
  rfl

/-- Pointwise evaluation of `expCoordZeroFinTwo` at `z : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem expCoordZeroFinTwo_apply (z : EuclideanSpace ℝ (Fin 2)) :
    expCoordZeroFinTwo z = Complex.exp (Complex.I * (z 0 : ℂ)) := by
  rfl

/-- `expCoordZeroFinTwo` belongs to `MemWienerAlgebra`, satisfies `f 0 = 1`, and vanishes nowhere.
-/
theorem memWienerAlgebra_expCoordZeroFinTwo :
    MemWienerAlgebra expCoordZeroFinTwo ∧ expCoordZeroFinTwo 0 = 1 ∧
      ∀ z, expCoordZeroFinTwo z ≠ 0 := by
  refine ⟨?_, by simp, fun _ ↦ Complex.exp_ne_zero _⟩
  have heq : expCoordZeroFinTwo = fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (⟪intVec (Pi.single (0 : Fin 2) (1 : ℤ)), z⟫_ℝ : ℂ)) := by
    ext z
    rw [expCoordZeroFinTwo_apply, inner_intVec_single, Int.cast_one, one_mul]
  rw [heq]
  exact MemWienerAlgebra.exp_inner_intVec _

/-- **Sharpness witness on `Fin 2` (non-periodicity)**: the continuous logarithm of
`expCoordZeroFinTwo` is NOT coordinate-$2\pi$-periodic. -/
theorem not_isCoordTwoPiPeriodic_distinguishedLog_expCoordZeroFinTwo :
    ¬ IsCoordTwoPiPeriodic (PaperLib.Complex.continuousLog expCoordZeroFinTwo) := by
  have hlog : PaperLib.Complex.continuousLog expCoordZeroFinTwo =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * (z 0 : ℂ) :=
    PaperLib.Complex.continuousLog_exp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))) (by simp)
  rw [hlog]
  intro hper
  have h0 := hper 0 0
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
    mul_one, PiLp.zero_apply, Complex.ofReal_zero, mul_zero] at h0
  have hne : Complex.I * ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  exact hne h0

/-- **Sharpness witness on `Fin 2` (dropping periodicity of `continuousLog`)**: although
`expCoordZeroFinTwo` belongs to `MemWienerAlgebra` with `f 0 = 1` and `∀ z, f z ≠ 0`, its
continuous logarithm does NOT belong to `MemWienerAlgebra`. -/
theorem not_memWienerAlgebra_distinguishedLog_expCoordZeroFinTwo :
    ¬ MemWienerAlgebra (PaperLib.Complex.continuousLog expCoordZeroFinTwo) := fun hW ↦
  not_isCoordTwoPiPeriodic_distinguishedLog_expCoordZeroFinTwo hW.isCoordTwoPiPeriodic

end WitnessesFinTwo

end DiscreteConvolution

end
