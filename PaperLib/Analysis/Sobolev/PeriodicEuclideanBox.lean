module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Periodic Euclidean Boxes, Spatial Periodicity, and Zero-Mean Subspaces

This module develops closed periodic Euclidean boxes `V_{d,L} = [0, L]^d ⊂ ℝ^d`, spatial
`L`-periodicity (`IsSpatiallyPeriodic`), fundamental-domain translation invariance of box integrals,
box dilation rescaling to the unit box `V_d = [0, 1]^d`, and zero-mean periodic subspaces
(`IsPeriodicZeroMean`).

## Main declarations

* `PeriodicBox.periodicBox`, `PeriodicBox.unitPeriodicBox`,
  `PeriodicBox.volume_periodicBox`, `PeriodicBox.volume_unitPeriodicBox`.
* `PeriodicBox.IsSpatiallyPeriodic`,
  `PeriodicBox.IsSpatiallyPeriodic.setIntegral_image_add_periodicBox`,
  `PeriodicBox.setIntegral_periodicBox_eq_smul_unitPeriodicBox`,
  `PeriodicBox.IsSpatiallyPeriodic.setIntegral_negOne_two_le_unitPeriodicBox`.
* `PeriodicBox.IsPeriodicZeroMean`,
  `PeriodicBox.IsSpatiallyPeriodic.isPeriodicZeroMean_sub_mean`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Pointwise Real

/-! ### 1. Periodic Euclidean Boxes -/

section Boxes

/-- The closed periodic Euclidean box `V_{d,L} = [0, L]^d ⊂ ℝ^d`. -/
def periodicBox (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc 0 L}

theorem periodicBox_def (d : ℕ) (L : ℝ) :
    periodicBox d L = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc 0 L} := rfl

@[simp, grind =]
theorem mem_periodicBox_iff {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodicBox d L ↔ ∀ j : Fin d, x j ∈ Set.Icc 0 L := Iff.rfl

/-- The unit periodic Euclidean box `V_d = [0, 1]^d ⊂ ℝ^d`. -/
def unitPeriodicBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := periodicBox d 1

theorem unitPeriodicBox_def (d : ℕ) : unitPeriodicBox d = periodicBox d 1 := rfl

@[simp, grind =]
theorem mem_unitPeriodicBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitPeriodicBox d ↔ ∀ j : Fin d, x j ∈ Set.Icc 0 1 := Iff.rfl

@[simp]
theorem periodicBox_one (d : ℕ) : periodicBox d 1 = unitPeriodicBox d := rfl

private lemma euclideanPiBox_eq_preimage (d : ℕ) (I : Set ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ I} =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl

private lemma isCompact_euclideanPiIcc (d : ℕ) (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc a b} := by
  rw [euclideanPiBox_eq_preimage]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma volume_euclideanPiBox {d : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    volume ({x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ I}) = volume I ^ d := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ I} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ hI).nullMeasurableSet, volume_pi_pi]
  simp

theorem isCompact_periodicBox (d : ℕ) (L : ℝ) : IsCompact (periodicBox d L) :=
  isCompact_euclideanPiIcc d 0 L

theorem isClosed_periodicBox (d : ℕ) (L : ℝ) : IsClosed (periodicBox d L) :=
  (isCompact_periodicBox d L).isClosed

theorem measurableSet_periodicBox (d : ℕ) (L : ℝ) : MeasurableSet (periodicBox d L) :=
  (isClosed_periodicBox d L).measurableSet

theorem convex_periodicBox (d : ℕ) (L : ℝ) : Convex ℝ (periodicBox d L) :=
  fun _ hx _ hy _ _ ha hb hab j ↦ by simpa using (convex_Icc (0 : ℝ) L) (hx j) (hy j) ha hb hab

theorem zero_mem_periodicBox (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ periodicBox d L := fun _ ↦ left_mem_Icc.mpr hL

theorem nonempty_periodicBox (d : ℕ) {L : ℝ} (hL : 0 ≤ L) : (periodicBox d L).Nonempty :=
  ⟨0, zero_mem_periodicBox d hL⟩

theorem volume_periodicBox_eq (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (periodicBox d L) = ENNReal.ofReal (L ^ d) := by
  rw [periodicBox_def, volume_euclideanPiBox measurableSet_Icc, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_pow hL]

theorem volume_periodicBox (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    MeasureTheory.volume.real (periodicBox d L) = L ^ d := by
  rw [Measure.real, volume_periodicBox_eq d hL, ENNReal.toReal_ofReal (pow_nonneg hL d)]

@[simp]
theorem volume_unitPeriodicBox_eq (d : ℕ) : MeasureTheory.volume (unitPeriodicBox d) = 1 := by
  rw [unitPeriodicBox_def, volume_periodicBox_eq d zero_le_one]; simp

@[simp]
theorem volume_unitPeriodicBox (d : ℕ) : MeasureTheory.volume.real (unitPeriodicBox d) = 1 := by
  rw [unitPeriodicBox_def, volume_periodicBox d zero_le_one, one_pow]

theorem isCompact_unitPeriodicBox (d : ℕ) : IsCompact (unitPeriodicBox d) :=
  isCompact_periodicBox d 1

theorem isClosed_unitPeriodicBox (d : ℕ) : IsClosed (unitPeriodicBox d) :=
  isClosed_periodicBox d 1

theorem measurableSet_unitPeriodicBox (d : ℕ) : MeasurableSet (unitPeriodicBox d) :=
  measurableSet_periodicBox d 1

theorem convex_unitPeriodicBox (d : ℕ) : Convex ℝ (unitPeriodicBox d) :=
  convex_periodicBox d 1

theorem zero_mem_unitPeriodicBox (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ unitPeriodicBox d :=
  zero_mem_periodicBox d zero_le_one

end Boxes

/-! ### 2. Spatial `L`-Periodicity and Box Integral Shift Invariance -/

section Periodicity

/-- A map `f : EuclideanSpace ℝ (Fin d) → E` is spatially `L`-periodic if
`f (x + L • e_j) = f x` for all `x` and all coordinate directions `j`. -/
def IsSpatiallyPeriodic {d : ℕ} {E : Type*} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin d), f (x + L • EuclideanSpace.single j 1) = f x

@[simp, grind =]
theorem isSpatiallyPeriodic_iff {d : ℕ} {E : Type*} (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    IsSpatiallyPeriodic L f ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin d), f (x + L • EuclideanSpace.single j 1) = f x :=
  Iff.rfl

theorem isSpatiallyPeriodic_const {d : ℕ} {E : Type*} (L : ℝ) (c : E) :
    IsSpatiallyPeriodic L (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun _ _ ↦ rfl

theorem isSpatiallyPeriodic_zero {d : ℕ} {E : Type*} [Zero E] (L : ℝ) :
    IsSpatiallyPeriodic L (0 : EuclideanSpace ℝ (Fin d) → E) := fun _ _ ↦ rfl

theorem IsSpatiallyPeriodic.comp {d : ℕ} {E F : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f) (g : E → F) :
    IsSpatiallyPeriodic L (g ∘ f) := fun x j ↦ congrArg g (hf x j)

theorem IsSpatiallyPeriodic.comp_add_right {d : ℕ} {E : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsSpatiallyPeriodic L (fun x ↦ f (x + a)) := fun x j ↦ by
  dsimp only; rw [add_right_comm, hf (x + a) j]

theorem IsSpatiallyPeriodic.add {d : ℕ} {E : Type*} [Add E] {L : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (hg : IsSpatiallyPeriodic L g) :
    IsSpatiallyPeriodic L (fun x ↦ f x + g x) := fun x j ↦ by dsimp only; rw [hf x j, hg x j]

theorem IsSpatiallyPeriodic.neg {d : ℕ} {E : Type*} [Neg E] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f) :
    IsSpatiallyPeriodic L (fun x ↦ -f x) := fun x j ↦ by dsimp only; rw [hf x j]

theorem IsSpatiallyPeriodic.sub {d : ℕ} {E : Type*} [Sub E] {L : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (hg : IsSpatiallyPeriodic L g) :
    IsSpatiallyPeriodic L (fun x ↦ f x - g x) := fun x j ↦ by dsimp only; rw [hf x j, hg x j]

theorem IsSpatiallyPeriodic.smul {d : ℕ} {R E : Type*} [SMul R E] {L : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → R} {f : EuclideanSpace ℝ (Fin d) → E}
    (ha : IsSpatiallyPeriodic L a) (hf : IsSpatiallyPeriodic L f) :
    IsSpatiallyPeriodic L (fun x ↦ a x • f x) := fun x j ↦ by dsimp only; rw [ha x j, hf x j]

theorem IsSpatiallyPeriodic.const_smul {d : ℕ} {R E : Type*} [SMul R E] {L : ℝ}
    (c : R) {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f) :
    IsSpatiallyPeriodic L (fun x ↦ c • f x) := (isSpatiallyPeriodic_const L c).smul hf

theorem IsSpatiallyPeriodic.mul {d : ℕ} {R : Type*} [Mul R] {L : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → R} (ha : IsSpatiallyPeriodic L a)
    (hb : IsSpatiallyPeriodic L b) :
    IsSpatiallyPeriodic L (fun x ↦ a x * b x) := fun x j ↦ by dsimp only; rw [ha x j, hb x j]

theorem IsSpatiallyPeriodic.norm {d : ℕ} {E : Type*} [Norm E] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f) :
    IsSpatiallyPeriodic L (fun x ↦ ‖f x‖) := hf.comp Norm.norm

theorem IsSpatiallyPeriodic.inner {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {a b : EuclideanSpace ℝ (Fin d) → H}
    (ha : IsSpatiallyPeriodic L a) (hb : IsSpatiallyPeriodic L b) :
    IsSpatiallyPeriodic L (fun x ↦ ⟪a x, b x⟫_ℝ) := fun x j ↦ by dsimp only; rw [ha x j, hb x j]

theorem IsSpatiallyPeriodic.apply_sub_single {d : ℕ} {E : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    f (x - L • EuclideanSpace.single j (1 : ℝ)) = f x := by
  simpa using (hf (x - L • EuclideanSpace.single j (1 : ℝ)) j).symm

theorem IsSpatiallyPeriodic.apply_add_zsmul_single {d : ℕ} {E : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (k : ℤ) :
    f (x + ((k : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : x + (((n + 1 : ℤ) : ℝ) * L) • EuclideanSpace.single j (1 : ℝ) =
        (x + (((n : ℤ) : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)) +
          L • EuclideanSpace.single j (1 : ℝ) := by
      push_cast; rw [add_mul, one_mul, add_smul, add_assoc]
    rw [heq, hf _ j, ih x]
  | pred n ih =>
    have heq : x + (((-n - 1 : ℤ) : ℝ) * L) • EuclideanSpace.single j (1 : ℝ) =
        (x + (((-n : ℤ) : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)) -
          L • EuclideanSpace.single j (1 : ℝ) := by
      push_cast; rw [sub_mul, one_mul, sub_smul, ← add_sub_assoc]
    rw [heq, hf.apply_sub_single _ j, ih x]

/-- Full integer lattice translation invariance of a spatially `L`-periodic map. -/
theorem IsSpatiallyPeriodic.apply_add_sum_int {d : ℕ} {E : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    f (x + ∑ j : Fin d, ((m j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)) = f x := by
  classical
  have hsum : ∀ (s : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin d)),
      f (y + ∑ j ∈ s, ((m j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)) = f y := by
    intro s y
    induction s using Finset.induction_on generalizing y with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← add_assoc, add_right_comm,
        hf.apply_add_zsmul_single _ j (m j), ih]
  exact hsum Finset.univ x

theorem IsSpatiallyPeriodic.comp_smul {d : ℕ} {E : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f) :
    IsSpatiallyPeriodic 1 (fun y ↦ f (L • y)) := fun y j ↦ by
  dsimp only; rw [smul_add, one_smul, hf (L • y) j]

theorem IsSpatiallyPeriodic.comp_inv_smul {d : ℕ} {E : Type*} {L : ℝ} (hL : L ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : IsSpatiallyPeriodic 1 g) :
    IsSpatiallyPeriodic L (fun x ↦ g (L⁻¹ • x)) := fun x j ↦ by
  dsimp only; rw [smul_add, smul_smul, inv_mul_cancel₀ hL]
  simpa only [one_smul] using hg (L⁻¹ • x) j

lemma coord_sum_smul_single {d : ℕ} (c : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ)) j = c j := by
  classical
  have heq : (∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ)) = WithLp.toLp 2 c := by
    ext l
    change (WithLp.ofLp (∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ))) l = c l
    simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]
  rw [heq]

private lemma exists_lattice_add_mem_periodicBox {d : ℕ} {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (m : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ periodicBox d L ∧
        x = y + ∑ j : Fin d, ((m j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ) := by
  let m : Fin d → ℤ := fun j ↦ ⌊x j / L⌋
  let shift : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin d, ((m j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)
  have hshift_coord : ∀ j : Fin d, shift j = (m j : ℝ) * L := fun j ↦
    coord_sum_smul_single (fun i ↦ (m i : ℝ) * L) j
  refine ⟨m, x - shift, fun j ↦ ?_, (sub_add_cancel x shift).symm⟩
  simp only [PiLp.sub_apply, hshift_coord j, Set.mem_Icc]
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x j / L)) hL.le
  have h2 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (x j / L)).le hL.le
  rw [div_mul_cancel₀ _ hL.ne'] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem IsSpatiallyPeriodic.exists_mem_periodicBox_eq {d : ℕ} {E : Type*} {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ periodicBox d L, f y = f x := by
  obtain ⟨m, y, hy, hxy⟩ := exists_lattice_add_mem_periodicBox hL x
  exact ⟨y, hy, by conv_rhs => rw [hxy, hf.apply_add_sum_int y m]⟩

theorem IsSpatiallyPeriodic.norm_le_sSup_periodicBox {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (hc : Continuous f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖f x‖ ≤ sSup ((fun y ↦ ‖f y‖) '' periodicBox d L) := by
  obtain ⟨y, hy, hyx⟩ := hf.exists_mem_periodicBox_eq hL x
  rw [← hyx]
  exact le_csSup ((isCompact_periodicBox d L).image hc.norm).bddAbove ⟨y, hy, rfl⟩

theorem IsSpatiallyPeriodic.exists_isMaxOn_periodicBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin d) → E}
    (hc : Continuous f) :
    ∃ x₀ ∈ periodicBox d L, ∀ y ∈ periodicBox d L, ‖f y‖ ≤ ‖f x₀‖ :=
  (isCompact_periodicBox d L).exists_isMaxOn (nonempty_periodicBox d hL.le) hc.norm.continuousOn

theorem IsSpatiallyPeriodic.bddAbove_range_norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (hc : Continuous f) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖) :=
  ⟨sSup ((fun y ↦ ‖f y‖) '' periodicBox d L), by
    rintro _ ⟨x, rfl⟩; exact hf.norm_le_sSup_periodicBox hL hc x⟩

private def halfOpenPeriodicBox (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Ico 0 L}

private lemma halfOpenPeriodicBox_subset (d : ℕ) (L : ℝ) :
    halfOpenPeriodicBox d L ⊆ periodicBox d L := fun _ hx j ↦ Ico_subset_Icc_self (hx j)

private lemma measurableSet_halfOpenPeriodicBox (d : ℕ) (L : ℝ) :
    MeasurableSet (halfOpenPeriodicBox d L) := by
  rw [halfOpenPeriodicBox, euclideanPiBox_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

private lemma volume_halfOpenPeriodicBox_eq (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (halfOpenPeriodicBox d L) = ENNReal.ofReal (L ^ d) := by
  rw [halfOpenPeriodicBox, volume_euclideanPiBox measurableSet_Ico, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_pow hL]

private lemma halfOpenPeriodicBox_ae_eq_periodicBox (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    halfOpenPeriodicBox d L =ᵐ[volume] periodicBox d L := by
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr (halfOpenPeriodicBox_subset d L)], ?_⟩
  rw [measure_sdiff (halfOpenPeriodicBox_subset d L)
    (measurableSet_halfOpenPeriodicBox d L).nullMeasurableSet
    (by rw [volume_halfOpenPeriodicBox_eq d hL]; exact ENNReal.ofReal_ne_top),
    volume_periodicBox_eq d hL, volume_halfOpenPeriodicBox_eq d hL, tsub_self]

private def scaledLatticeVec {d : ℕ} (L : ℝ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, ((m j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)

private lemma scaledLatticeVec_coord {d : ℕ} (L : ℝ) (m : Fin d → ℤ) (j : Fin d) :
    scaledLatticeVec L m j = (m j : ℝ) * L :=
  coord_sum_smul_single (fun i ↦ (m i : ℝ) * L) j

private def scaledLattice (d : ℕ) (L : ℝ) : AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := Set.range (scaledLatticeVec (d := d) L)
  zero_mem' := ⟨0, by ext j; simp [scaledLatticeVec_coord]⟩
  add_mem' := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    refine ⟨m₁ + m₂, ?_⟩
    ext j; simp only [scaledLatticeVec_coord, Pi.add_apply, Int.cast_add, PiLp.add_apply]; ring
  neg_mem' := by
    rintro _ ⟨m, rfl⟩
    refine ⟨-m, ?_⟩
    ext j; simp only [scaledLatticeVec_coord, Pi.neg_apply, Int.cast_neg, PiLp.neg_apply]; ring

private instance instCountableScaledLattice (d : ℕ) (L : ℝ) : Countable (scaledLattice d L) :=
  Function.Surjective.countable (f := fun m : Fin d → ℤ ↦
    (⟨scaledLatticeVec L m, m, rfl⟩ : scaledLattice d L)) fun ⟨_, m, hk⟩ ↦ ⟨m, Subtype.ext hk⟩

private lemma isAddFundamentalDomain_vadd_halfOpenPeriodicBox {d : ℕ} {L : ℝ} (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsAddFundamentalDomain (scaledLattice d L) (a +ᵥ halfOpenPeriodicBox d L) volume := by
  refine IsAddFundamentalDomain.mk'
    ((measurableSet_halfOpenPeriodicBox d L).const_vadd a).nullMeasurableSet fun x ↦ ?_
  let m : Fin d → ℤ := fun j ↦ -⌊(x j - a j) / L⌋
  refine ⟨⟨scaledLatticeVec L m, m, rfl⟩, ?_, ?_⟩
  · refine ⟨x + scaledLatticeVec L m - a, fun j ↦ ?_, by change a + _ = _ + x; abel⟩
    simp only [PiLp.sub_apply, PiLp.add_apply, scaledLatticeVec_coord, m, Int.cast_neg,
      Set.mem_Ico]
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((x j - a j) / L)) hL.le
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((x j - a j) / L)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨_, k, rfl⟩ ⟨y, hy, hyx⟩
    refine Subtype.ext (congrArg (scaledLatticeVec L) (funext fun j ↦ ?_))
    change a + y = scaledLatticeVec L k + x at hyx
    have hc : a j + y j = (k j : ℝ) * L + x j := by
      simpa [scaledLatticeVec_coord] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hyx
    have hfl : ⌊(x j - a j) / L⌋ = -k j := Int.floor_eq_iff.mpr ⟨by
      rw [le_div_iff₀ hL]; push_cast; linarith [(hy j).1], by
      rw [div_lt_iff₀ hL]; push_cast; linarith [(hy j).2]⟩
    simp only [m, hfl, neg_neg]

private lemma vadd_halfOpenPeriodicBox_ae_eq_vadd_periodicBox (d : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (a : EuclideanSpace ℝ (Fin d)) :
    a +ᵥ halfOpenPeriodicBox d L =ᵐ[volume] a +ᵥ periodicBox d L := by
  have hs : ∀ s t : Set (EuclideanSpace ℝ (Fin d)), (a +ᵥ s) \ (a +ᵥ t) = a +ᵥ (s \ t) :=
    fun _ _ ↦ by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
  exact ae_eq_set.mp (halfOpenPeriodicBox_ae_eq_periodicBox d hL)

private lemma image_add_periodicBox (d : ℕ) (L : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ y + a) '' periodicBox d L = a +ᵥ periodicBox d L := by
  ext x; simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]

theorem IsSpatiallyPeriodic.setIntegral_vadd_periodicBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ x in a +ᵥ periodicBox d L, f x = ∫ x in periodicBox d L, f x := by
  rw [← setIntegral_congr_set (vadd_halfOpenPeriodicBox_ae_eq_vadd_periodicBox d hL.le a),
    ← setIntegral_congr_set (halfOpenPeriodicBox_ae_eq_periodicBox d hL.le)]
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) +ᵥ halfOpenPeriodicBox d L =
      halfOpenPeriodicBox d L := zero_vadd _ _
  conv_rhs => rw [← hzero]
  refine (isAddFundamentalDomain_vadd_halfOpenPeriodicBox hL a).setIntegral_eq
    (isAddFundamentalDomain_vadd_halfOpenPeriodicBox hL 0) ?_
  rintro ⟨_, m, rfl⟩ x
  change f (scaledLatticeVec L m + x) = f x
  rw [add_comm]
  exact hf.apply_add_sum_int x m

/-- Shift invariance of box integrals written via `(fun y ↦ y + a) '' periodicBox d L`. -/
theorem IsSpatiallyPeriodic.setIntegral_image_add_periodicBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ x in (fun y ↦ y + a) '' periodicBox d L, f x = ∫ x in periodicBox d L, f x := by
  rw [image_add_periodicBox]; exact hf.setIntegral_vadd_periodicBox hL a

theorem IsSpatiallyPeriodic.setIntegral_periodicBox_add_right {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ x in periodicBox d L, f (x + a) = ∫ x in periodicBox d L, f x := by
  rw [← (measurePreserving_add_right volume a).setIntegral_image_emb
    (measurableEmbedding_addRight a) f (periodicBox d L)]
  exact hf.setIntegral_image_add_periodicBox hL a

theorem IsSpatiallyPeriodic.setIntegral_le_periodicBox_of_subset_image_add {d : ℕ} {L : ℝ}
    (hL : 0 < L) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : IsSpatiallyPeriodic L g)
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    {a : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : s ⊆ (fun y ↦ y + a) '' periodicBox d L) :
    ∫ x in s, g x ≤ ∫ x in periodicBox d L, g x := by
  have hint_shift : IntegrableOn g ((fun y ↦ y + a) '' periodicBox d L) volume := by
    rw [image_add_periodicBox]
    exact hg_cont.continuousOn.integrableOn_compact ((isCompact_periodicBox d L).vadd a)
  rw [← hg_per.setIntegral_image_add_periodicBox hL a]
  exact setIntegral_mono_set hint_shift (Eventually.of_forall hg_nn)
    (Eventually.of_forall fun _ hx ↦ hs hx)

theorem setIntegral_periodicBox_eq_smul_unitPeriodicBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} (hL : 0 < L)
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in periodicBox d L, g x = (L ^ d) • ∫ y in unitPeriodicBox d, g (L • y) := by
  have hsmul : L • unitPeriodicBox d = periodicBox d L := by
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne', mem_unitPeriodicBox_iff,
      mem_periodicBox_iff, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    refine forall_congr' fun j ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith [inv_pos.mpr hL], ?_⟩
      have hmul := mul_le_mul_of_nonneg_left h2 hL.le
      rw [mul_one] at hmul
      rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    · rintro ⟨h1, h2⟩
      refine ⟨mul_nonneg (inv_nonneg.mpr hL.le) h1, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hL.le)
      rwa [inv_mul_cancel₀ hL.ne'] at hmul
  have h := Measure.setIntegral_comp_smul_of_pos (μ := volume) g (unitPeriodicBox d) hL
  rw [finrank_euclideanSpace_fin, hsmul] at h
  have h' := congrArg ((L ^ d) • ·) h
  simp only [smul_smul, mul_inv_cancel₀ (pow_pos hL d).ne', one_smul] at h'
  exact h'.symm

private lemma setIntegral_biUnion_finset_le {α : Type*} {ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {A : ι → Set α}
    {g : α → ℝ} (hg_int : ∀ i ∈ s, IntegrableOn g (A i) μ) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x in ⋃ i ∈ s, A i, g x ∂μ ≤ ∑ i ∈ s, ∫ x in A i, g x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ht_int : IntegrableOn g (⋃ i ∈ t, A i) μ :=
      integrableOn_finset_iUnion.mpr fun i hi ↦ hg_int i (Finset.mem_insert_of_mem hi)
    have ha_int : IntegrableOn g (A a) μ := hg_int a (Finset.mem_insert_self a t)
    have hmono : ∫ x in A a ∪ ⋃ i ∈ t, A i, g x ∂μ ≤
        ∫ x, g x ∂(μ.restrict (A a) + μ.restrict (⋃ i ∈ t, A i)) :=
      integral_mono_measure (Measure.restrict_union_le _ _) (Eventually.of_forall hg_nn)
        (ha_int.integrable.add_measure ht_int.integrable)
    rw [integral_add_measure ha_int ht_int] at hmono
    exact hmono.trans (add_le_add_right
      (ih fun i hi ↦ hg_int i (Finset.mem_insert_of_mem hi)) _)

/-- Covering integral bound on the `3^d`-grid box `[-1, 2]^d` for `1`-periodic nonnegative `g`. -/
theorem IsSpatiallyPeriodic.setIntegral_negOne_two_le_unitPeriodicBox {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : IsSpatiallyPeriodic 1 g) (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (-1 : ℝ) 2}, g x ≤
      (3 : ℝ) ^ d * ∫ x in unitPeriodicBox d, g x := by
  classical
  let K : Finset (Fin d → Fin 3) := Finset.univ
  let shift : (Fin d → Fin 3) → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ WithLp.toLp 2 (fun j ↦ ((c j : ℤ) - 1 : ℝ))
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (-1 : ℝ) 2}
  have hB_sub : B ⊆ ⋃ c ∈ K, (fun y ↦ y + shift c) '' unitPeriodicBox d := by
    intro x hx
    have hstep : ∀ j : Fin d, ∃ k : Fin 3, x j - ((k : ℤ) - 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      rcases hx j with ⟨hx1, hx2⟩
      by_cases h0 : x j ≤ 0
      · exact ⟨0, by dsimp; exact ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · by_cases h1 : x j ≤ 1
        · exact ⟨1, by dsimp; exact ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        · exact ⟨2, by dsimp; exact ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    choose c hc using hstep
    refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_univ c, x - shift c, fun j ↦ ?_, sub_add_cancel x _⟩
    simpa [shift] using hc j
  have hbox_int : ∀ c : Fin d → Fin 3,
      IntegrableOn g ((fun y ↦ y + shift c) '' unitPeriodicBox d) volume := fun c ↦ by
    rw [unitPeriodicBox_def, image_add_periodicBox]
    exact hg_cont.continuousOn.integrableOn_compact ((isCompact_unitPeriodicBox d).vadd (shift c))
  have hmono := setIntegral_mono_set
    (integrableOn_finset_iUnion.mpr fun c _ ↦ hbox_int c) (Eventually.of_forall hg_nn)
    (Eventually.of_forall fun _ hx ↦ hB_sub hx)
  have hsum : ∫ x in ⋃ c ∈ K, (fun y ↦ y + shift c) '' unitPeriodicBox d, g x ≤
      ∑ c ∈ K, ∫ x in (fun y ↦ y + shift c) '' unitPeriodicBox d, g x :=
    setIntegral_biUnion_finset_le K (fun c _ ↦ hbox_int c) hg_nn
  have heach : ∀ c : Fin d → Fin 3,
      ∫ x in (fun y ↦ y + shift c) '' unitPeriodicBox d, g x =
        ∫ x in unitPeriodicBox d, g x := fun c ↦
    hg_per.setIntegral_image_add_periodicBox zero_lt_one (shift c)
  calc ∫ x in B, g x
      ≤ ∫ x in ⋃ c ∈ K, (fun y ↦ y + shift c) '' unitPeriodicBox d, g x := hmono
    _ ≤ ∑ c ∈ K, ∫ x in (fun y ↦ y + shift c) '' unitPeriodicBox d, g x := hsum
    _ = ∑ _c ∈ K, ∫ x in unitPeriodicBox d, g x := Finset.sum_congr rfl fun c _ ↦ heach c
    _ = (3 : ℝ) ^ d * ∫ x in unitPeriodicBox d, g x := by simp [K, Fintype.card_fin]

end Periodicity

/-! ### 3. Periodic Zero-Mean Subspaces -/

section ZeroMean

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `f : EuclideanSpace ℝ (Fin d) → E` has periodic zero mean on `periodicBox d L` if it is
spatially `L`-periodic and satisfies `∫ x in periodicBox d L, f x = 0`. -/
def IsPeriodicZeroMean (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  IsSpatiallyPeriodic L f ∧ ∫ x in periodicBox d L, f x = 0

@[simp, grind =]
theorem isPeriodicZeroMean_iff (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    IsPeriodicZeroMean L f ↔
      IsSpatiallyPeriodic L f ∧ ∫ x in periodicBox d L, f x = 0 := Iff.rfl

theorem IsPeriodicZeroMean.isSpatiallyPeriodic {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsPeriodicZeroMean L f) : IsSpatiallyPeriodic L f := hf.1

theorem IsPeriodicZeroMean.setIntegral_eq_zero {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsPeriodicZeroMean L f) : ∫ x in periodicBox d L, f x = 0 := hf.2

theorem isPeriodicZeroMean_zero (L : ℝ) :
    IsPeriodicZeroMean L (0 : EuclideanSpace ℝ (Fin d) → E) := ⟨isSpatiallyPeriodic_zero L, by simp⟩

theorem IsPeriodicZeroMean.add {L : ℝ} {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsPeriodicZeroMean L f) (hg : IsPeriodicZeroMean L g)
    (hf_int : IntegrableOn f (periodicBox d L) volume)
    (hg_int : IntegrableOn g (periodicBox d L) volume) :
    IsPeriodicZeroMean L (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf_int hg_int, hf.2, hg.2, add_zero]⟩

theorem IsPeriodicZeroMean.neg {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsPeriodicZeroMean L f) : IsPeriodicZeroMean L (fun x ↦ -f x) :=
  ⟨hf.1.neg, by rw [integral_neg, hf.2, neg_zero]⟩

theorem IsPeriodicZeroMean.sub {L : ℝ} {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsPeriodicZeroMean L f) (hg : IsPeriodicZeroMean L g)
    (hf_int : IntegrableOn f (periodicBox d L) volume)
    (hg_int : IntegrableOn g (periodicBox d L) volume) :
    IsPeriodicZeroMean L (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf_int hg_int, hf.2, hg.2, sub_zero]⟩

theorem IsPeriodicZeroMean.smul {L : ℝ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsPeriodicZeroMean L f) : IsPeriodicZeroMean L (fun x ↦ c • f x) :=
  ⟨hf.1.const_smul c, by rw [integral_smul, hf.2, smul_zero]⟩

theorem IsPeriodicZeroMean.continuousLinearMap_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {L : ℝ} (T : E →L[ℝ] F)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsPeriodicZeroMean L f)
    (hf_int : IntegrableOn f (periodicBox d L) volume) :
    IsPeriodicZeroMean L (T ∘ f) :=
  ⟨hf.1.comp T, by rw [Function.comp_def, T.integral_comp_comm hf_int, hf.2, map_zero]⟩

/-- Subtracting the spatial mean `(L ^ d)⁻¹ • ∫ y in periodicBox d L, f y` from a continuous
spatially `L`-periodic function produces a periodic zero-mean function. -/
theorem IsSpatiallyPeriodic.isPeriodicZeroMean_sub_mean [CompleteSpace E] {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsSpatiallyPeriodic L f) (hc : Continuous f) :
    IsPeriodicZeroMean L (fun x ↦ f x - (L ^ d)⁻¹ • ∫ y in periodicBox d L, f y) := by
  refine ⟨hf.sub (isSpatiallyPeriodic_const L _), ?_⟩
  have hf_int : IntegrableOn f (periodicBox d L) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hc_int : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (L ^ d)⁻¹ • ∫ y in periodicBox d L, f y)
      (periodicBox d L) volume :=
    integrableOn_const (by rw [volume_periodicBox_eq d hL.le]; exact ENNReal.ofReal_lt_top.ne)
  rw [integral_sub hf_int hc_int, setIntegral_const, volume_periodicBox d hL.le, smul_smul,
    mul_inv_cancel₀ (pow_pos hL d).ne', one_smul, sub_self]

end ZeroMean

end PeriodicBox
