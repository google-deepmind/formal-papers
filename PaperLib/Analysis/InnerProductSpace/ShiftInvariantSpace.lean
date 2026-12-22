module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Admissible Weights, Wiener Amalgam Spaces, and Shift-Invariant RKHS

Aldroubi–Gröchenig theory of singly generated shift-invariant subspaces
$V^2(\varphi) \subseteq L^2(\mathbb{R}^d, \mathbb{C})$ on `EuclideanSpace ℝ (Fin d)`.

## Main declarations
* `ShiftInvariant.IsAdmissibleWeight`, `ShiftInvariant.MemWienerAmalgamCont`: admissible Beurling
  weights and continuous Wiener amalgam space $W_0(L_w^1)$ with shift, $L^1$, and $L^2$ bounds.
* `ShiftInvariant.integerShiftFun`, `ShiftInvariant.integerShiftLp`,
  `ShiftInvariant.shiftInvariantSubspace`, `ShiftInvariant.shiftBasis`,
  `ShiftInvariant.HasShiftRieszBounds`, `ShiftInvariant.isRieszBasis_shiftBasis`: shift-invariant
  subspace $V^2(\varphi)$ and its integer-shift Riesz basis.
* `ShiftInvariant.gramSeq`, `ShiftInvariant.dualGenerator`, `ShiftInvariant.shiftInvariantEval`,
  `ShiftInvariant.shiftInvariantRKHS`: Wiener $1/f$ dual generator, biorthogonality, and RKHS.
* `ShiftInvariant.unitTentFun`: continuous unit-tent witness with Riesz bounds $(1/3, 1/3)$.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology DiscreteConvolution InnerProductSpace
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ShiftInvariant
/-! ### Admissible weights and Wiener amalgam spaces $W_0(L_w^1)$ -/
section AdmissibleWeight
variable {d : ℕ}
/-- An admissible Beurling weight on `EuclideanSpace ℝ (Fin d)`: continuous, symmetric, strictly
positive, submultiplicative, and non-quasianalytic along every lattice direction. -/
def IsAdmissibleWeight (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous w ∧ (∀ x, w (-x) = w x) ∧ (∀ x, 0 < w x) ∧ (∀ x y, w (x + y) ≤ w x * w y) ∧
    (∀ k : Fin d → ℤ, Summable fun n : ℕ ↦
      Real.log (w (((n + 1 : ℕ) : ℝ) • intVec k)) / ((n + 1 : ℕ) : ℝ) ^ 2)
/-- Definitional equation for `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_def (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleWeight w = (Continuous w ∧ (∀ x, w (-x) = w x) ∧ (∀ x, 0 < w x) ∧
      (∀ x y, w (x + y) ≤ w x * w y) ∧ (∀ k : Fin d → ℤ, Summable fun n : ℕ ↦
        Real.log (w (((n + 1 : ℕ) : ℝ) • intVec k)) / ((n + 1 : ℕ) : ℝ) ^ 2)) := by rfl
/-- Characterization of `IsAdmissibleWeight`. -/
@[simp, grind =] theorem isAdmissibleWeight_iff {w : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdmissibleWeight w ↔ Continuous w ∧ (∀ x, w (-x) = w x) ∧ (∀ x, 0 < w x) ∧
      (∀ x y, w (x + y) ≤ w x * w y) ∧ (∀ k : Fin d → ℤ, Summable fun n : ℕ ↦
        Real.log (w (((n + 1 : ℕ) : ℝ) • intVec k)) / ((n + 1 : ℕ) : ℝ) ^ 2) := by rfl
/-- Every admissible weight satisfies `1 ≤ w x` everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsAdmissibleWeight.one_le {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsAdmissibleWeight w) (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ w x := by
  obtain ⟨_, hsym, hpos, hsub, _⟩ := hw
  have h0 : 1 ≤ w 0 := by have h := hsub 0 0; rw [add_zero] at h; nlinarith [hpos 0]
  have hsq : 1 ≤ w x * w x := by
    have h := hsub x (-x); rw [add_neg_cancel, hsym x] at h; exact h0.trans h
  nlinarith [hpos x]
/-- Positive witness: the constant weight `1` is admissible. -/
theorem isAdmissibleWeight_const_one :
    IsAdmissibleWeight (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  ⟨continuous_const, fun _ ↦ rfl, fun _ ↦ zero_lt_one, fun _ _ ↦ by norm_num,
    fun _ ↦ by simp [summable_zero]⟩
/-- Negative witness: the zero weight is not admissible. -/
theorem not_isAdmissibleWeight_const_zero :
    ¬ IsAdmissibleWeight (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
  fun hw ↦ lt_irrefl (0 : ℝ) (hw.2.2.1 0)
end AdmissibleWeight
section WienerAmalgam
variable {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional equation for `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `unitCube d`. -/
@[simp, grind =] theorem mem_unitCube_iff (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- `0 ∈ unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩
/-- `unitCube d` is nonempty. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩
/-- `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [show unitCube d = (WithLp.toLp (p := 2)) '' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
    by ext x; simp only [mem_unitCube_iff, mem_image, mem_univ_pi]
       exact ⟨fun hx ↦ ⟨fun j ↦ x j, hx, by ext j; rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
/-- `unitCube d` is measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isCompact_unitCube d).measurableSet
/-- Local supremum `sup_{x ∈ [0, 1]^d} ‖φ (x + k)‖` of `φ` on the `k`-th unit cube. -/
def unitCubeSup (φ : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖φ (x + intVec k)‖) '' unitCube d)
/-- Definitional equation for `unitCubeSup`. -/
theorem unitCubeSup_def (φ : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    unitCubeSup φ k =
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖φ (x + intVec k)‖) '' unitCube d) := by rfl
/-- For continuous `φ`, `‖φ (x + intVec k)‖ ≤ unitCubeSup φ k` for every `x ∈ unitCube d`. -/
theorem norm_le_unitCubeSup (hφ : Continuous φ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (k : Fin d → ℤ) : ‖φ (x + intVec k)‖ ≤ unitCubeSup φ k :=
  le_csSup ((isCompact_unitCube d).image
    ((hφ.comp (continuous_id.add continuous_const)).norm)).bddAbove ⟨x, hx, rfl⟩
/-- For continuous `φ`, `0 ≤ unitCubeSup φ k`. -/
theorem unitCubeSup_nonneg (hφ : Continuous φ) (k : Fin d → ℤ) : 0 ≤ unitCubeSup φ k :=
  (norm_nonneg _).trans (norm_le_unitCubeSup hφ (zero_mem_unitCube d) k)
/-- Membership in the continuous weighted Wiener amalgam space $W_0(L_w^1)$. -/
def MemWienerAmalgamCont (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Continuous φ ∧ Summable fun k : Fin d → ℤ ↦ unitCubeSup φ k * w (intVec k)
/-- Definitional equation for `MemWienerAmalgamCont`. -/
theorem memWienerAmalgamCont_def (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) :
    MemWienerAmalgamCont w φ =
      (Continuous φ ∧ Summable fun k : Fin d → ℤ ↦ unitCubeSup φ k * w (intVec k)) := by rfl
/-- Characterization of `MemWienerAmalgamCont`. -/
@[simp, grind =] theorem memWienerAmalgamCont_iff :
    MemWienerAmalgamCont w φ ↔
      Continuous φ ∧ Summable fun k : Fin d → ℤ ↦ unitCubeSup φ k * w (intVec k) := by rfl
/-- If `w` is admissible and `φ ∈ W_0(L_w^1)`, then `k ↦ unitCubeSup φ k` is summable. -/
theorem MemWienerAmalgamCont.summable_unitCubeSup (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) : Summable fun k : Fin d → ℤ ↦ unitCubeSup φ k :=
  Summable.of_nonneg_of_le (unitCubeSup_nonneg hφ.1)
    (fun k ↦ by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hw.one_le (intVec k)) (unitCubeSup_nonneg hφ.1 k)) hφ.2
/-- Every `φ ∈ W_0(L_w^1)` for an admissible weight `w` belongs to $W_0(L^1)$. -/
theorem MemWienerAmalgamCont.to_const_one (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) : MemWienerAmalgamCont (fun _ ↦ 1) φ :=
  ⟨hφ.1, by simpa only [mul_one] using hφ.summable_unitCubeSup hw⟩
private def floorVec (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ := fun j ↦ ⌊x j⌋
private def fractVec (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - intVec (floorVec x)
private theorem norm_shift_le_unitCubeSup (hφ : Continuous φ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : ‖φ (x - intVec k)‖ ≤ unitCubeSup φ (floorVec x - k) := by
  have hmem : fractVec x ∈ unitCube d := fun j ↦ by
    simp only [fractVec, floorVec, PiLp.sub_apply, intVec_apply, mem_Icc]
    exact ⟨sub_nonneg.mpr (Int.floor_le (x j)),
      (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x j))).le⟩
  rw [show x - intVec k = fractVec x + intVec (floorVec x - k) by rw [fractVec, intVec_sub]; abel]
  exact norm_le_unitCubeSup hφ hmem (floorVec x - k)
/-- For `φ ∈ W_0(L_w^1)`, the integer-shift norms `k ↦ ‖φ (x - k)‖` are summable at every `x`. -/
theorem MemWienerAmalgamCont.summable_shift_norm (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ ‖φ (x - intVec k)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_shift_le_unitCubeSup hφ.1 x)
    ((Equiv.subLeft (floorVec x)).summable_iff.2 (hφ.summable_unitCubeSup hw))
/-- Uniform $\ell^1$ shift bound: `∑' k, ‖φ (x - intVec k)‖ ≤ ∑' k, unitCubeSup φ k`. -/
theorem MemWienerAmalgamCont.tsum_shift_norm_le (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖) ≤ ∑' k : Fin d → ℤ, unitCubeSup φ k :=
  ((hφ.summable_shift_norm hw x).tsum_le_tsum (norm_shift_le_unitCubeSup hφ.1 x)
    ((Equiv.subLeft (floorVec x)).summable_iff.2 (hφ.summable_unitCubeSup hw))).trans_eq
    ((Equiv.subLeft (floorVec x)).tsum_eq (unitCubeSup φ))
/-- Uniform pointwise sup bound on `φ ∈ W_0(L_w^1)`: `‖φ x‖ ≤ ∑' k, unitCubeSup φ k`. -/
theorem MemWienerAmalgamCont.norm_le (hw : IsAdmissibleWeight w) (hφ : MemWienerAmalgamCont w φ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖φ x‖ ≤ ∑' k : Fin d → ℤ, unitCubeSup φ k := by
  rw [show ‖φ x‖ = ‖φ (x - intVec 0)‖ by simp]
  exact ((hφ.summable_shift_norm hw x).le_tsum 0 fun _ _ ↦ norm_nonneg _).trans
    (hφ.tsum_shift_norm_le hw x)
/-- For `φ ∈ W_0(L_w^1)`, the squared shift norms `k ↦ ‖φ (x - intVec k)‖ ^ 2` are summable. -/
theorem MemWienerAmalgamCont.summable_shift_norm_sq (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ ‖φ (x - intVec k)‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hφ.norm_le hw _) (norm_nonneg _))
    ((hφ.summable_shift_norm hw x).mul_left (∑' l : Fin d → ℤ, unitCubeSup φ l))
/-- Uniform $\ell^2$ shift bound: `∑' k, ‖φ (x - intVec k)‖ ^ 2 ≤ (∑' k, unitCubeSup φ k) ^ 2`. -/
theorem MemWienerAmalgamCont.tsum_shift_norm_sq_le (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2) ≤ (∑' k : Fin d → ℤ, unitCubeSup φ k) ^ 2 := by
  have hC : 0 ≤ ∑' k : Fin d → ℤ, unitCubeSup φ k := tsum_nonneg (unitCubeSup_nonneg hφ.1)
  calc (∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2)
      ≤ ∑' k : Fin d → ℤ, (∑' l : Fin d → ℤ, unitCubeSup φ l) * ‖φ (x - intVec k)‖ :=
        (hφ.summable_shift_norm_sq hw x).tsum_le_tsum
          (fun k ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hφ.norm_le hw _) (norm_nonneg _))
          ((hφ.summable_shift_norm hw x).mul_left _)
    _ = (∑' l : Fin d → ℤ, unitCubeSup φ l) * ∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ := tsum_mul_left
    _ ≤ (∑' l : Fin d → ℤ, unitCubeSup φ l) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hφ.tsum_shift_norm_le hw x) hC
private def scaledBox (d : ℕ) (s : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Ico (s * (m j : ℝ)) (s * ((m j : ℝ) + 1))}
private theorem scaledBox_eq_preimage (d : ℕ) (s : ℝ) (m : Fin d → ℤ) :
    scaledBox d s m = (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi fun j ↦
      Set.Ico (s * (m j : ℝ)) (s * ((m j : ℝ) + 1)) := by ext x; simp [scaledBox]
private theorem measurableSet_scaledBox (d : ℕ) (s : ℝ) (m : Fin d → ℤ) :
    MeasurableSet (scaledBox d s m) :=
  scaledBox_eq_preimage d s m ▸ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
private theorem volume_scaledBox (d : ℕ) (s : ℝ) (m : Fin d → ℤ) :
    volume (scaledBox d s m) = ENNReal.ofReal s ^ d := by
  rw [scaledBox_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, mul_add]
private theorem pairwise_disjoint_scaledBox (d : ℕ) {s : ℝ} (hs : 0 < s) :
    Pairwise fun k l ↦ Disjoint (scaledBox d s k) (scaledBox d s l) := fun _ _ hkl ↦
  Set.disjoint_left.2 fun _ h1 h2 ↦ hkl <| funext fun j ↦
    (Int.floor_eq_iff.2 ⟨(le_div_iff₀' hs).2 (h1 j).1, (div_lt_iff₀' hs).2 (h1 j).2⟩).symm.trans
      (Int.floor_eq_iff.2 ⟨(le_div_iff₀' hs).2 (h2 j).1, (div_lt_iff₀' hs).2 (h2 j).2⟩)
private theorem iUnion_scaledBox (d : ℕ) {s : ℝ} (hs : 0 < s) :
    (⋃ k : Fin d → ℤ, scaledBox d s k) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨fun j ↦ ⌊x j / s⌋, fun j ↦
    ⟨(le_div_iff₀' hs).1 (Int.floor_le _), (div_lt_iff₀' hs).1 (Int.lt_floor_add_one _)⟩⟩
/-- Every `φ ∈ W_0(L_w^1)` (with admissible weight `w`) is Lebesgue integrable on `ℝ^d`. -/
theorem MemWienerAmalgamCont.integrable (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) : Integrable φ volume := ⟨hφ.1.aestronglyMeasurable, by
  refine (show ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖φ x‖ₑ ∂volume ≤
      ENNReal.ofReal (∑' k : Fin d → ℤ, unitCubeSup φ k) by
    rw [← setLIntegral_univ, ← iUnion_scaledBox d zero_lt_one,
      lintegral_iUnion (measurableSet_scaledBox d 1) (pairwise_disjoint_scaledBox d zero_lt_one),
      ENNReal.ofReal_tsum_of_nonneg (unitCubeSup_nonneg hφ.1) (hφ.summable_unitCubeSup hw)]
    refine tsum_le_tsum fun k ↦ ?_
    calc ∫⁻ x in scaledBox d 1 k, ‖φ x‖ₑ ∂volume
        ≤ ∫⁻ _ in scaledBox d 1 k, ENNReal.ofReal (unitCubeSup φ k) ∂volume :=
          setLIntegral_mono' (measurableSet_scaledBox d 1 k) fun x hx ↦ by
            have hmem : x - intVec k ∈ unitCube d := fun j ↦ by
              have hj := hx j; simp only [one_mul, PiLp.sub_apply, intVec_apply, mem_Icc] at hj ⊢
              exact ⟨sub_nonneg.mpr hj.1, by linarith [hj.2]⟩
            have hle := norm_le_unitCubeSup hφ.1 hmem k; rw [sub_add_cancel] at hle
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (unitCubeSup φ k) := by
          rw [setLIntegral_const, volume_scaledBox, ENNReal.ofReal_one, one_pow, mul_one]
  ).trans_lt ENNReal.ofReal_lt_top⟩
/-- Every `φ ∈ W_0(L_w^1)` (with admissible weight `w`) belongs to `L²(ℝ^d)`. -/
theorem MemWienerAmalgamCont.memLp_two (hw : IsAdmissibleWeight w)
    (hφ : MemWienerAmalgamCont w φ) : MemLp φ 2 volume :=
  (memLp_two_iff_integrable_sq_norm hφ.1.aestronglyMeasurable).2 <|
    ((hφ.integrable hw).norm.const_mul (∑' k : Fin d → ℤ, unitCubeSup φ k)).mono'
      (hφ.1.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (hφ.norm_le hw x) (norm_nonneg _))
/-- Negative witness: the constant function `1` does not belong to `W_0(L_1^1)` for `d ≥ 1`. -/
theorem not_memWienerAmalgamCont_const_one (d : ℕ) [NeZero d] :
    ¬ MemWienerAmalgamCont (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) := by
  intro h
  have hsup (k : Fin d → ℤ) : unitCubeSup (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) k = 1 := by
    rw [unitCubeSup_def, show ((fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖(1 : ℂ)‖) '' unitCube d) = {1}
      by ext r; simp only [norm_one, mem_image, mem_singleton_iff]
         exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, zero_mem_unitCube d, hr.symm⟩⟩,
      csSup_singleton]
  have h1 : Summable fun _ : Fin d → ℤ ↦ (1 : ℝ) := by simpa [hsup] using h.2
  have hinj : Function.Injective (fun n : ℕ ↦ (Pi.single ⟨0, NeZero.pos d⟩ (n : ℤ) : Fin d → ℤ)) :=
    fun _ _ hab ↦ by simpa using congrFun hab ⟨0, NeZero.pos d⟩
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (h1.comp_injective hinj).tendsto_atTop_zero)
end WienerAmalgam

/-! ### Integer shifts, shift-invariant space $V^2(\varphi)$, and Riesz basis characterization -/

section ShiftInvariantDefs
variable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
/-- Pointwise integer translate `(integerShiftFun φ k) x = φ (x - intVec k)`. -/
def integerShiftFun (φ : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ := φ (x - intVec k)
/-- Definitional equation for `integerShiftFun`. -/
theorem integerShiftFun_def (φ : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    integerShiftFun φ k = fun x ↦ φ (x - intVec k) := by rfl
/-- Pointwise evaluation `(integerShiftFun φ k) x = φ (x - intVec k)`. -/
@[simp, grind =] theorem integerShiftFun_apply (φ : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : integerShiftFun φ k x = φ (x - intVec k) := by rfl
/-- Integer translation preserves `MemLp _ 2 volume`. -/
theorem memLp_integerShiftFun (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    MemLp (integerShiftFun φ k) 2 volume :=
  hφ.comp_measurePreserving (measurePreserving_sub_right volume (intVec k))
/-- Integer shift `φ (· - k)` viewed in `Lp ℂ 2 volume`. -/
def integerShiftLp (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume :=
  (memLp_integerShiftFun hφ k).toLp (integerShiftFun φ k)
/-- Definitional equation for `integerShiftLp`. -/
theorem integerShiftLp_def (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    integerShiftLp hφ k = (memLp_integerShiftFun hφ k).toLp (integerShiftFun φ k) := by rfl
/-- Almost-everywhere evaluation of `integerShiftLp hφ k`. -/
theorem coeFn_integerShiftLp (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    (⇑(integerShiftLp hφ k) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ φ (x - intVec k) := (memLp_integerShiftFun hφ k).coeFn_toLp
/-- `integerShiftLp hφ 0 = hφ.toLp φ`. -/
@[simp] theorem integerShiftLp_zero (hφ : MemLp φ 2 volume) : integerShiftLp hφ 0 = hφ.toLp φ :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_integerShiftLp hφ 0, hφ.coeFn_toLp] with x hx1 hx2
    rw [hx1, intVec_zero, sub_zero, hx2]
/-- Integer translation preserves $L^2$ norm. -/
@[simp] theorem norm_integerShiftLp (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    ‖integerShiftLp hφ k‖ = ‖hφ.toLp φ‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_integerShiftLp hφ k),
    eLpNorm_congr_ae hφ.coeFn_toLp]
  exact congrArg ENNReal.toReal <| eLpNorm_comp_measurePreserving hφ.aestronglyMeasurable
    (measurePreserving_sub_right volume (intVec k))
/-- Translation invariance of the $L^2$ inner product: `⟪T_j φ, T_k φ⟫ = ⟪T_{j - k} φ, T_0 φ⟫`. -/
theorem inner_integerShiftLp_shift (hφ : MemLp φ 2 volume) (j k : Fin d → ℤ) :
    ⟪integerShiftLp hφ j, integerShiftLp hφ k⟫_ℂ =
      ⟪integerShiftLp hφ (j - k), integerShiftLp hφ 0⟫_ℂ := by
  have h1 : ∫ x, ⟪integerShiftLp hφ j x, integerShiftLp hφ k x⟫_ℂ =
      ∫ x, ⟪φ (x - intVec j), φ (x - intVec k)⟫_ℂ := integral_congr_ae <| by
    filter_upwards [coeFn_integerShiftLp hφ j, coeFn_integerShiftLp hφ k] with x h1 h2; rw [h1, h2]
  have h2 : ∫ x, ⟪integerShiftLp hφ (j - k) x, integerShiftLp hφ 0 x⟫_ℂ =
      ∫ x, ⟪φ (x - intVec (j - k)), φ x⟫_ℂ := integral_congr_ae <| by
    filter_upwards [coeFn_integerShiftLp hφ (j - k), coeFn_integerShiftLp hφ 0] with x h1 h2
    rw [h1, h2, intVec_zero, sub_zero]
  rw [L2.inner_def, L2.inner_def, h1, h2,
    ← integral_add_right_eq_self (fun x ↦ ⟪φ (x - intVec j), φ (x - intVec k)⟫_ℂ) (intVec k)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [show x + intVec k - intVec j = x - intVec (j - k) by rw [intVec_sub]; abel,
    add_sub_cancel_right]
/-- The closed shift-invariant subspace $V^2(\varphi) \subseteq L^2(\mathbb{R}^d, \mathbb{C})$
generated by the integer translates of `φ`. -/
def shiftInvariantSubspace (hφ : MemLp φ 2 volume) :
    Submodule ℂ (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :=
  (Submodule.span ℂ (Set.range (integerShiftLp hφ))).topologicalClosure
/-- Definitional equation for `shiftInvariantSubspace`. -/
theorem shiftInvariantSubspace_def (hφ : MemLp φ 2 volume) :
    shiftInvariantSubspace hφ =
      (Submodule.span ℂ (Set.range (integerShiftLp hφ))).topologicalClosure := by rfl
/-- `shiftInvariantSubspace hφ` is complete as a closed subspace of `L²(ℝ^d)`. -/
instance instCompleteSpaceShiftInvariantSubspace (hφ : MemLp φ 2 volume) :
    CompleteSpace (shiftInvariantSubspace hφ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
/-- Every integer shift `integerShiftLp hφ k` lies in `shiftInvariantSubspace hφ`. -/
theorem mem_shiftInvariantSubspace_integerShiftLp (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    integerShiftLp hφ k ∈ shiftInvariantSubspace hφ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
/-- The integer shifts of `φ` viewed as a family inside `shiftInvariantSubspace hφ`. -/
def shiftBasis (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) : shiftInvariantSubspace hφ :=
  ⟨integerShiftLp hφ k, mem_shiftInvariantSubspace_integerShiftLp hφ k⟩
/-- Coercion of `shiftBasis hφ k` to `Lp ℂ 2 volume` is `integerShiftLp hφ k`. -/
@[simp, grind =] theorem shiftBasis_apply (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    (shiftBasis hφ k : Lp ℂ 2 volume) = integerShiftLp hφ k := by rfl
/-- Fourier-side Riesz bounds for integer shifts of `φ`: `0 < m ≤ M`, `φ ∈ L²(ℝ^d)`, and for
almost every `ξ ∈ ℝ^d`, `(2π)^d ∑' j, ‖bochnerPlancherelEquiv φ (ξ + 2π j)‖ ^ 2` converges and
lies in `[m, M]`. -/
def HasShiftRieszBounds (φ : EuclideanSpace ℝ (Fin d) → ℂ) (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∃ hφ : MemLp φ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      let f := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp φ)
      Summable (fun j : Fin d → ℤ ↦ ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
      m ≤ (2 * Real.pi) ^ d * (∑' j : Fin d → ℤ, ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
      (2 * Real.pi) ^ d * (∑' j : Fin d → ℤ, ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ≤ M
/-- Definitional equation for `HasShiftRieszBounds`. -/
theorem hasShiftRieszBounds_def (φ : EuclideanSpace ℝ (Fin d) → ℂ) (m M : ℝ) :
    HasShiftRieszBounds φ m M = (0 < m ∧ m ≤ M ∧
      ∃ hφ : MemLp φ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          let f := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp φ)
          Summable (fun j : Fin d → ℤ ↦ ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
          m ≤ (2 * Real.pi) ^ d * (∑' j : Fin d → ℤ, ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
          (2 * Real.pi) ^ d * (∑' j : Fin d → ℤ, ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ≤ M) := by
  rfl
/-- Characterization of `HasShiftRieszBounds`. -/
@[simp, grind =] theorem hasShiftRieszBounds_iff {m M : ℝ} :
    HasShiftRieszBounds φ m M ↔ 0 < m ∧ m ≤ M ∧
      ∃ hφ : MemLp φ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          let f := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp φ)
          Summable (fun j : Fin d → ℤ ↦ ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
          m ≤ (2 * Real.pi) ^ d * (∑' j : Fin d → ℤ, ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
          (2 * Real.pi) ^ d * (∑' j : Fin d → ℤ, ‖f (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ≤ M := by
  rfl
/-- Extract `MemLp φ 2 volume` from `HasShiftRieszBounds φ m M`. -/
theorem HasShiftRieszBounds.memLp_two {m M : ℝ} (hR : HasShiftRieszBounds φ m M) :
    MemLp φ 2 volume := hR.2.2.1
/-- For `φ ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`, `HasShiftRieszBounds` may be verified on `bochnerFourier φ`. -/
theorem hasShiftRieszBounds_of_integrable {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hφ1 : Integrable φ volume) (hφ2 : MemLp φ 2 volume)
    (hbound : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Summable (fun j : Fin d → ℤ ↦ ‖bochnerFourier φ (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
      m ≤ (2 * Real.pi) ^ d *
        (∑' j : Fin d → ℤ, ‖bochnerFourier φ (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ∧
      (2 * Real.pi) ^ d *
        (∑' j : Fin d → ℤ, ‖bochnerFourier φ (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) ≤ M) :
    HasShiftRieszBounds φ m M := ⟨hm, hmM, hφ2, by
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ j : Fin d → ℤ,
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ2.toLp φ))
        (ξ + (2 * Real.pi) • intVec j) = bochnerFourier φ (ξ + (2 * Real.pi) • intVec j) :=
    ae_all_iff.2 fun j ↦ (measurePreserving_add_right volume
      ((2 * Real.pi) • intVec j)).quasiMeasurePreserving.ae_eq_comp
        (hφ1.coeFn_bochnerPlancherelEquiv_toLp hφ2)
  filter_upwards [hbound, hae] with ξ hξ hEq; simpa only [hEq] using hξ⟩
/-- Negative witness: the zero function does not satisfy `HasShiftRieszBounds 0 m M`. -/
theorem not_hasShiftRieszBounds_zero (m M : ℝ) :
    ¬ HasShiftRieszBounds (0 : EuclideanSpace ℝ (Fin d) → ℂ) m M := by
  rintro ⟨hm, -, hφ, hbound⟩
  have h0 : (⇑(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp 0)) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [show Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp 0) = 0 by
      rw [Lp.ext_iff.mpr (hφ.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm), map_zero]]
    exact Lp.coeFn_zero ℂ 2 volume
  have hae0 : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ j : Fin d → ℤ,
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp 0))
        (ξ + (2 * Real.pi) • intVec j) = 0 :=
    ae_all_iff.2 fun j ↦ (measurePreserving_add_right volume
      ((2 * Real.pi) • intVec j)).quasiMeasurePreserving.ae_eq_comp h0
  exact NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin d))) <| Measure.measure_univ_eq_zero.1 <|
    by simpa [ae_iff] using (show ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), False by
      filter_upwards [hbound, hae0] with ξ hξ h0j
      have hle := hξ.2.1; simp_rw [h0j] at hle; simp at hle; linarith)
end ShiftInvariantDefs

/-! ### Fourier translation law, periodization, and Riesz basis theorem -/

section RieszBasisProof
variable {d : ℕ}
private theorem norm_exp_neg_I_inner (a ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-(⟪a, ξ⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(⟪a, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by simp,
    Complex.norm_exp_ofReal_mul_I]
private theorem memLp_modulate (a : EuclideanSpace ℝ (Fin d))
    (g : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(⟪a, ξ⟫_ℝ : ℂ) * Complex.I) * g ξ) 2 volume :=
  (Lp.memLp g).norm.mono'
    ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(⟪a, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_neg_I_inner, one_mul])
private def modulateLpFun (a : EuclideanSpace ℝ (Fin d))
    (g : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume :=
  (memLp_modulate a g).toLp (fun ξ ↦ Complex.exp (-(⟪a, ξ⟫_ℝ : ℂ) * Complex.I) * g ξ)
private theorem modulateLpFun_add (a : EuclideanSpace ℝ (Fin d))
    (f g : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    modulateLpFun a (f + g) = modulateLpFun a f + modulateLpFun a g := Lp.ext_iff.mpr <| by
  filter_upwards [(memLp_modulate a (f + g)).coeFn_toLp,
    Lp.coeFn_add (modulateLpFun a f) (modulateLpFun a g), (memLp_modulate a f).coeFn_toLp,
    (memLp_modulate a g).coeFn_toLp, Lp.coeFn_add f g] with ξ h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h2 h5; rw [h2]
  change (memLp_modulate a (f + g)).toLp _ ξ =
    (memLp_modulate a f).toLp _ ξ + (memLp_modulate a g).toLp _ ξ
  rw [h1, h3, h4, h5, mul_add]
private theorem modulateLpFun_smul (a : EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    modulateLpFun a (c • f) = c • modulateLpFun a f := Lp.ext_iff.mpr <| by
  filter_upwards [(memLp_modulate a (c • f)).coeFn_toLp, Lp.coeFn_smul c (modulateLpFun a f),
    (memLp_modulate a f).coeFn_toLp, Lp.coeFn_smul c f] with ξ h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h4; rw [h2]
  change (memLp_modulate a (c • f)).toLp _ ξ = c * (memLp_modulate a f).toLp _ ξ
  rw [h1, h3, h4]; ring
private theorem norm_modulateLpFun_le (a : EuclideanSpace ℝ (Fin d))
    (g : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) : ‖modulateLpFun a g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, modulateLpFun, eLpNorm_congr_ae (memLp_modulate a g).coeFn_toLp]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) <|
    eLpNorm_mono (memLp_modulate a g).aestronglyMeasurable fun ξ ↦ by
      rw [norm_mul, norm_exp_neg_I_inner, one_mul]
private def modulateLp (a : EuclideanSpace ℝ (Fin d)) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume →L[ℂ]
      Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume :=
  LinearMap.mkContinuous
    { toFun := modulateLpFun a, map_add' := modulateLpFun_add a, map_smul' := modulateLpFun_smul a }
    1 (fun g ↦ (norm_modulateLpFun_le a g).trans_eq (one_mul _).symm)
private theorem bochnerPlancherelEquiv_translateLp (a : EuclideanSpace ℝ (Fin d))
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ
      (Lp.compMeasurePreservingₗᵢ ℂ (fun x ↦ x - a) (measurePreserving_sub_right volume a) f) =
      modulateLp a (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  let T := Lp.compMeasurePreservingₗᵢ (α := EuclideanSpace ℝ (Fin d)) (E := ℂ) (p := 2) ℂ
    (fun x ↦ x - a) (measurePreserving_sub_right volume a)
  refine DenseRange.induction_on (p := fun g ↦ Lp.bochnerPlancherelEquiv _ ℂ (T g) =
      modulateLp a (Lp.bochnerPlancherelEquiv _ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((Lp.bochnerPlancherelEquiv _ ℂ).continuous.comp T.continuous)
      ((modulateLp a).continuous.comp (Lp.bochnerPlancherelEquiv _ ℂ).continuous)) fun ψ ↦ ?_
  have hψ2 : MemLp (ψ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := ψ.memLp 2 two_ne_zero volume
  have hsh1 : Integrable (fun x ↦ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x - a)) volume :=
    ψ.integrable.comp_sub_right a
  have hsh2 : MemLp (fun x ↦ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x - a)) 2 volume :=
    hψ2.comp_measurePreserving (measurePreserving_sub_right volume a)
  have hto : ψ.toLp 2 = hψ2.toLp (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Lp.ext_iff.mpr ((ψ.coeFn_toLp (p := 2) two_ne_zero volume).trans hψ2.coeFn_toLp.symm)
  have htr : T (ψ.toLp 2) = hsh2.toLp (fun x ↦ ψ (x - a)) := Lp.ext_iff.mpr <| by
    have hq := (measurePreserving_sub_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) a).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_compMeasurePreserving (ψ.toLp 2)
        (measurePreserving_sub_right volume a),
      hq.ae_eq_comp (ψ.coeFn_toLp (p := 2) two_ne_zero volume), hsh2.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  change Lp.bochnerPlancherelEquiv _ ℂ (T (ψ.toLp 2)) =
    modulateLp a (Lp.bochnerPlancherelEquiv _ ℂ (ψ.toLp 2))
  rw [htr, hto]; apply Lp.ext_iff.mpr
  filter_upwards [hsh1.coeFn_bochnerPlancherelEquiv_toLp hsh2,
    (memLp_modulate a (Lp.bochnerPlancherelEquiv _ ℂ (hψ2.toLp ψ))).coeFn_toLp,
    ψ.integrable.coeFn_bochnerPlancherelEquiv_toLp hψ2] with ξ h1 h2 h3
  change (Lp.bochnerPlancherelEquiv _ ℂ (hsh2.toLp _)) ξ = (modulateLpFun a _) ξ
  dsimp only [modulateLpFun]
  rw [h1, h2, h3, bochnerFourier_def, bochnerFourier_def,
    ← integral_add_right_eq_self (fun x ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ψ (x - a)) a]
  simp only [add_sub_cancel_right, smul_eq_mul, Complex.real_smul]
  rw [show (∫ x, Complex.exp (-(⟪x + a, ξ⟫_ℝ : ℂ) * Complex.I) * ψ x) =
      Complex.exp (-(⟪a, ξ⟫_ℝ : ℂ) * Complex.I) *
        ∫ x, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * ψ x by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp
    rw [inner_add_left, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]; ring]; ring
private theorem coeFn_bochnerPlancherelEquiv_integerShiftLp
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : MemLp φ 2 volume) (k : Fin d → ℤ) :
    (⇑(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (integerShiftLp hφ k)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * Complex.I) *
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hφ.toLp φ)) ξ := by
  have htr : integerShiftLp hφ k =
      Lp.compMeasurePreservingₗᵢ ℂ (fun x ↦ x - intVec k)
        (measurePreserving_sub_right volume (intVec k)) (hφ.toLp φ) := Lp.ext_iff.mpr <| by
    have hq := (measurePreserving_sub_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (intVec k)).quasiMeasurePreserving
    filter_upwards [coeFn_integerShiftLp hφ k,
      Lp.coeFn_compMeasurePreserving (hφ.toLp φ) (measurePreserving_sub_right volume (intVec k)),
      hq.ae_eq_comp hφ.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h3.symm.trans h2.symm)
  rw [htr, bochnerPlancherelEquiv_translateLp]
  exact (memLp_modulate (intVec k) (Lp.bochnerPlancherelEquiv _ ℂ (hφ.toLp φ))).coeFn_toLp
private theorem volume_freqBox_lt_top (d : ℕ) : volume (scaledBox d (2 * Real.pi) 0) < ⊤ := by
  rw [volume_scaledBox]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
private theorem integral_exp_freqBox (n : Fin d → ℤ) :
    (∫ ξ in scaledBox d (2 * Real.pi) 0, Complex.exp (Complex.I * (⟪intVec n, ξ⟫_ℝ : ℂ)) ∂volume) =
      if n = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  rw [← integral_indicator (measurableSet_scaledBox d (2 * Real.pi) 0),
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hprod : (fun x : Fin d → ℝ ↦ (scaledBox d (2 * Real.pi) 0).indicator
        (fun ξ ↦ Complex.exp (Complex.I * (⟪intVec n, ξ⟫_ℝ : ℂ))) (WithLp.toLp 2 x)) =
      fun x : Fin d → ℝ ↦ ∏ j : Fin d, (Set.Ico (0 : ℝ) (2 * Real.pi)).indicator
        (fun t : ℝ ↦ Complex.exp (Complex.I * (n j : ℂ) * (t : ℂ))) (x j) := by
    ext x; by_cases hx : WithLp.toLp 2 x ∈ scaledBox d (2 * Real.pi) 0
    · rw [Set.indicator_of_mem hx, exp_I_inner_intVec_eq_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (by simpa [scaledBox] using hx j), ← Complex.exp_intCast_mul]
      congr 1; simp; ring
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨j, hj⟩ : ∃ j : Fin d, x j ∉ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        simpa [scaledBox] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  rw [hprod, integral_fintype_prod_volume_eq_prod]
  have h1d (j : Fin d) : (∫ t : ℝ, (Set.Ico (0 : ℝ) (2 * Real.pi)).indicator
        (fun t : ℝ ↦ Complex.exp (Complex.I * (n j : ℂ) * (t : ℂ))) t) =
      if n j = 0 then (2 * Real.pi : ℂ) else 0 := by
    rw [integral_indicator measurableSet_Ico, restrict_Ico_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    split_ifs with hnj
    · simp [hnj]
    · rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hnj)),
        show Complex.exp (Complex.I * (n j : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
          rw [show Complex.I * (n j : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            (n j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]]; simp
  simp_rw [h1d]; split_ifs with hn0
  · simp [hn0]
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, n j ≠ 0 := by
      by_contra hall; push Not at hall; exact hn0 (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
private theorem integrableOn_trigPoly_sq (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖∑ k ∈ s, c k * Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * Complex.I)‖ ^ 2)
      (scaledBox d (2 * Real.pi) 0) volume :=
  IntegrableOn.of_bound (volume_freqBox_lt_top d)
    (by fun_prop : Continuous _).aestronglyMeasurable ((∑ k ∈ s, ‖c k‖) ^ 2)
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le s _).trans (Finset.sum_le_sum fun k _ ↦
        by rw [norm_mul, norm_exp_neg_I_inner, mul_one])) 2)
private theorem integral_trigPoly_norm_sq_freqBox (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    (∫ ξ in scaledBox d (2 * Real.pi) 0,
        ‖∑ k ∈ s, c k * Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 ∂volume) =
      (2 * Real.pi) ^ d * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hexpand (ξ : EuclideanSpace ℝ (Fin d)) :
      ((‖∑ k ∈ s, c k * Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ s, ∑ l ∈ s,
          conj (c k) * c l * Complex.exp (Complex.I * (⟪intVec (k - l), ξ⟫_ℝ : ℂ)) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).trans <|
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      intVec_sub, inner_sub_left, Complex.ofReal_sub,
      show Complex.exp (Complex.I * ((⟪intVec k, ξ⟫_ℝ : ℂ) - (⟪intVec l, ξ⟫_ℝ : ℂ))) =
        Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * -Complex.I) *
          Complex.exp (-(⟪intVec l, ξ⟫_ℝ : ℂ) * Complex.I) by rw [← Complex.exp_add]; congr 1; ring]
    ring
  have hint_exp (m : Fin d → ℤ) :
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (⟪intVec m, ξ⟫_ℝ : ℂ))) (scaledBox d (2 * Real.pi) 0) volume :=
    IntegrableOn.of_bound (volume_freqBox_lt_top d)
      (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ by rw [norm_exp_I_inner_intVec])
  refine Complex.ofReal_injective ?_; change Complex.ofRealCLM _ = _
  rw [← Complex.ofRealCLM.integral_comp_comm (integrableOn_trigPoly_sq s c)]
  simp only [Complex.ofRealCLM_apply, hexpand]
  rw [integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ (hint_exp (k - l)).const_mul _,
    show ∑ k ∈ s, ∫ ξ in scaledBox d (2 * Real.pi) 0,
        ∑ l ∈ s, conj (c k) * c l * Complex.exp (Complex.I * (⟪intVec (k - l), ξ⟫_ℝ : ℂ)) =
        ∑ k ∈ s, ∑ l ∈ s, conj (c k) * c l *
          (if k - l = 0 then ((2 * Real.pi) ^ d : ℂ) else 0) from
      Finset.sum_congr rfl fun k _ ↦
        (integral_finsetSum _ fun l _ ↦ (hint_exp (k - l)).const_mul _).trans <|
          Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, integral_exp_freqBox],
    show ∑ k ∈ s, ∑ l ∈ s, conj (c k) * c l *
        (if k - l = 0 then ((2 * Real.pi) ^ d : ℂ) else 0) =
        ((2 * Real.pi) ^ d : ℂ) * ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [sub_ne_zero.2 hlk.symm])
        (fun hnk ↦ (hnk hk).elim)]
      simp only [sub_self, ↓reduceIte]; rw [Complex.conj_mul', Complex.ofReal_pow, mul_comm]]
  push_cast; rfl
/-- **Riesz sequence characterization**: if `HasShiftRieszBounds φ m M`, then the integer shifts
`integerShiftLp hR.memLp_two` form an `(m, M)`-Riesz sequence in `L²(ℝ^d)`. -/
theorem isRieszSequence_integerShiftLp {φ : EuclideanSpace ℝ (Fin d) → ℂ} {m M : ℝ}
    (hR : HasShiftRieszBounds φ m M) :
    IsRieszSequence ℂ (integerShiftLp hR.memLp_two) m M := by
  obtain ⟨hm, hmM, hφ, hbound⟩ := hR
  refine isRieszSequence_iff_finset.2 ⟨hm, hmM, fun s c ↦ ?_⟩
  let Φ := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ
  let φhat := Φ (hφ.toLp φ)
  let P : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ ∑ k ∈ s, c k * Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * Complex.I)
  have hP_per (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ) :
      P (ξ + (2 * Real.pi) • intVec j) = P ξ := Finset.sum_congr rfl fun k _ ↦ by
    congr 1; rw [inner_add_right, real_inner_smul_right, Complex.ofReal_add, neg_add, add_mul,
      Complex.exp_add, show Complex.exp (-((2 * Real.pi * ⟪intVec k, intVec j⟫_ℝ : ℝ) : ℂ) *
        Complex.I) = 1 by
          rw [show ⟪intVec k, intVec j⟫_ℝ = ((∑ i : Fin d, k i * j i : ℤ) : ℝ) by
            rw [inner_intVec]; simp [Int.cast_sum],
            show -((2 * Real.pi * ((∑ i : Fin d, k i * j i : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
              ((-∑ i : Fin d, k i * j i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I], mul_one]
  let F := ∑ k ∈ s, c k • integerShiftLp hφ k
  let Fhat := Φ F
  have hF_hat : (⇑Fhat : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun ξ ↦ P ξ * φhat ξ := by
    rw [show Fhat = ∑ k ∈ s, c k • Φ (integerShiftLp hφ k) by simp [Fhat, F, map_sum, map_smul]]
    have hterm_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ k ∈ s,
        (c k • Φ (integerShiftLp hφ k)) ξ =
          c k * Complex.exp (-(⟪intVec k, ξ⟫_ℝ : ℂ) * Complex.I) * φhat ξ :=
      (ae_ball_iff s.countable_toSet).2 fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (c k) (Φ (integerShiftLp hφ k)),
          coeFn_bochnerPlancherelEquiv_integerShiftLp hφ k] with ξ h1 h2
        simp only [Pi.smul_apply] at h1; rw [h1, smul_eq_mul, h2]; ring
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun k ↦ c k • Φ (integerShiftLp hφ k)),
      hterm_ae] with ξ h1 h2
    rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ h2 k hk
  have hnorm_F : ENNReal.ofReal (‖F‖ ^ 2) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖P ξ‖ₑ ^ 2 * ‖φhat ξ‖ₑ ^ 2 ∂volume := by
    have hF_sq : ‖F‖ ^ 2 = ∫ ξ, ‖P ξ * φhat ξ‖ ^ 2 ∂volume := by
      rw [← Lp.norm_bochnerPlancherelEquiv F, ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner Fhat Fhat),
        integral_congr_ae (Eventually.of_forall fun ξ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)]
      exact integral_congr_ae (hF_hat.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [hF_sq, ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp Fhat).ae_eq hF_hat).norm.integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ξ ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_mul, mul_pow]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hperiod : ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖P ξ‖ₑ ^ 2 * ‖φhat ξ‖ₑ ^ 2 ∂volume =
      ∫⁻ ξ in scaledBox d (2 * Real.pi) 0, ‖P ξ‖ₑ ^ 2 *
        (∑' j : Fin d → ℤ, ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ₑ ^ 2) ∂volume := by
    rw [← setLIntegral_univ, ← iUnion_scaledBox d h2pi,
      lintegral_iUnion (measurableSet_scaledBox d (2 * Real.pi))
        (pairwise_disjoint_scaledBox d h2pi)]
    have hshift (j : Fin d → ℤ) :
        ∫⁻ ξ in scaledBox d (2 * Real.pi) j, ‖P ξ‖ₑ ^ 2 * ‖φhat ξ‖ₑ ^ 2 ∂volume =
          ∫⁻ ξ in scaledBox d (2 * Real.pi) 0,
            ‖P ξ‖ₑ ^ 2 * ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ₑ ^ 2 ∂volume := by
      have hpres := measurePreserving_add_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ((2 * Real.pi) • intVec j)
      have hpre : (· + (2 * Real.pi) • intVec j) ⁻¹' scaledBox d (2 * Real.pi) j =
          scaledBox d (2 * Real.pi) 0 := by
        ext ξ; simp only [mem_preimage, scaledBox, mem_ofPred_eq, PiLp.add_apply,
          PiLp.smul_apply, intVec_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_zero,
          zero_add, mul_one, mem_Ico]
        exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
          fun h ↦ ⟨by linarith, by linarith⟩⟩
      rw [← hpres.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight _).measurableEmbedding,
        hpre]
      exact setLIntegral_congr_fun (measurableSet_scaledBox d (2 * Real.pi) 0) fun _ _ ↦ by
        simp only [hP_per]
    have hmeas (j : Fin d → ℤ) : AEMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ‖P ξ‖ₑ ^ 2 * ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ₑ ^ 2)
        (volume.restrict (scaledBox d (2 * Real.pi) 0)) :=
      ((by fun_prop : Continuous P).eNorm.measurable.pow_const 2).aemeasurable.mul
        ((((Lp.aestronglyMeasurable φhat).comp_measurePreserving
          (measurePreserving_add_right volume ((2 * Real.pi) • intVec j))).restrict.eNorm).pow_const
            2)
    simp_rw [hshift]; rw [← lintegral_tsum hmeas]
    exact lintegral_congr fun _ ↦ ENNReal.tsum_mul_left
  have hP_lint : ∫⁻ ξ in scaledBox d (2 * Real.pi) 0, ‖P ξ‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal ((2 * Real.pi) ^ d * ∑ k ∈ s, ‖c k‖ ^ 2) := by
    rw [← integral_trigPoly_norm_sq_freqBox s c,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_trigPoly_sq s c)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ξ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hae_cube : ∀ᵐ ξ ∂(volume.restrict (scaledBox d (2 * Real.pi) 0)),
      ENNReal.ofReal (m / (2 * Real.pi) ^ d) ≤
        (∑' j : Fin d → ℤ, ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ₑ ^ 2) ∧
      (∑' j : Fin d → ℤ, ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ₑ ^ 2) ≤
        ENNReal.ofReal (M / (2 * Real.pi) ^ d) := by
    refine ae_restrict_of_ae (hbound.mono fun ξ ⟨hsum, hlow, hup⟩ ↦ ?_)
    rw [show (∑' j : Fin d → ℤ, ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ₑ ^ 2) =
        ENNReal.ofReal (∑' j : Fin d → ℤ, ‖φhat (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
          exact tsum_congr fun j ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
    exact ⟨ENNReal.ofReal_le_ofReal ((div_le_iff₀' hpi).2 hlow),
      ENNReal.ofReal_le_ofReal ((le_div_iff₀' hpi).2 hup)⟩
  have hMpos : 0 < M := hm.trans_le hmM
  have hconst_int (r : ℝ) (hr : 0 ≤ r) :
      ∫⁻ ξ in scaledBox d (2 * Real.pi) 0,
        ‖P ξ‖ₑ ^ 2 * ENNReal.ofReal (r / (2 * Real.pi) ^ d) ∂volume =
        ENNReal.ofReal (r * ∑ k ∈ s, ‖c k‖ ^ 2) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm, hP_lint,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hMpos.le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).1 ?_⟩
  · rw [hnorm_F, hperiod, ← hconst_int m hm.le]
    exact lintegral_mono_ae (hae_cube.mono fun ξ hξ ↦ by gcongr; exact hξ.1)
  · rw [hnorm_F, hperiod, ← hconst_int M hMpos.le]
    exact lintegral_mono_ae (hae_cube.mono fun ξ hξ ↦ by gcongr; exact hξ.2)
/-- **Riesz basis theorem for shift-invariant spaces**: if `HasShiftRieszBounds φ m M`, then
`shiftBasis hR.memLp_two` is an `(m, M)`-Riesz basis of `shiftInvariantSubspace hR.memLp_two`. -/
theorem isRieszBasis_shiftBasis {φ : EuclideanSpace ℝ (Fin d) → ℂ} {m M : ℝ}
    (hR : HasShiftRieszBounds φ m M) : IsRieszBasis ℂ (shiftBasis hR.memLp_two) m M := by
  have hseq := isRieszSequence_integerShiftLp hR
  refine isRieszBasis_iff.2 ⟨isRieszSequence_iff_finset.2 ⟨hR.1, hR.2.1, fun s c ↦ ?_⟩, ?_⟩
  · have hval : ((∑ k ∈ s, c k • shiftBasis hR.memLp_two k : shiftInvariantSubspace hR.memLp_two) :
        Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) =
        ∑ k ∈ s, c k • integerShiftLp hR.memLp_two k := by rw [Submodule.coe_sum]; rfl
    have h := (isRieszSequence_iff_finset.1 hseq).2.2 s c; rwa [← hval] at h
  · rw [Metric.dense_iff]; intro f ε hε
    have hf : (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) ∈ closure (Submodule.span ℂ
        (Set.range (integerShiftLp hR.memLp_two)) : Set (Lp ℂ 2 volume)) := by
      have hmem : (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) ∈
          ((Submodule.span ℂ (Set.range (integerShiftLp hR.memLp_two))).topologicalClosure :
            Set (Lp ℂ 2 volume)) := f.property
      rwa [Submodule.topologicalClosure_coe] at hmem
    obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hf ε hε
    have hgV : g ∈ shiftInvariantSubspace hR.memLp_two := Submodule.le_topologicalClosure _ hg
    refine ⟨⟨g, hgV⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hdist, ?_⟩
    have hmap : Submodule.map (shiftInvariantSubspace hR.memLp_two).subtype
        (Submodule.span ℂ (Set.range (shiftBasis hR.memLp_two))) =
        Submodule.span ℂ (Set.range (integerShiftLp hR.memLp_two)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    obtain ⟨g', hg', hval⟩ := Submodule.mem_map.1 (hmap ▸ SetLike.mem_coe.1 hg)
    exact (show (⟨g, hgV⟩ : shiftInvariantSubspace hR.memLp_two) = g' from
      Subtype.ext hval.symm) ▸ hg'
end RieszBasisProof

/-! ### Gram sequence, Wiener inversion, dual generator, and RKHS structure -/

section DualGeneratorAndRKHS
variable {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℂ} {m M : ℝ}
private theorem hasSum_Lp_ae_eq {ι : Type*} [Countable ι]
    {u : ι → Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume}
    {g : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume} {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : HasSum u g) (hpt : ∀ᵐ x ∂volume, HasSum (fun k ↦ u k x) (F x)) :
    (⇑g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] F := by
  classical
  rcases finite_or_infinite ι with _ | _
  · let _ : Fintype ι := Fintype.ofFinite ι
    have hg : g = ∑ k : ι, u k := hsum.unique (hasSum_fintype u)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ u, hpt] with x hx1 hx2
    rw [hg, hx1]; exact (hasSum_fintype (fun k ↦ u k x)).unique hx2
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
    obtain ⟨ns, hns, hlim⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (e.hasSum_iff.2 hsum).tendsto_sum_nat).exists_seq_tendsto_ae
    have hsum_ae : ∀ᵐ x ∂volume, ∀ N : ℕ,
        (∑ i ∈ Finset.range N, u (e i) : Lp ℂ 2 volume) x = ∑ i ∈ Finset.range N, u (e i) x :=
      ae_all_iff.2 fun N ↦ Lp.coeFn_fun_finsetSum (Finset.range N) (fun i ↦ u (e i))
    filter_upwards [hlim, hsum_ae, hpt] with x hx1 hx2 hx3
    have h1 : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (ns k), u (e i) x) atTop (𝓝 (g x)) := by
      simpa only [Function.comp_apply, hx2] using hx1
    exact tendsto_nhds_unique h1 (((e.hasSum_iff.2 hx3).tendsto_sum_nat).comp hns.tendsto_atTop)
private theorem norm_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℂ}
    (ha : Summable fun k ↦ ‖a k‖ ^ 2) (hb : Summable fun k ↦ ‖b k‖ ^ 2) :
    ‖∑' k, a k * b k‖ ≤ √(∑' k, ‖a k‖ ^ 2) * √(∑' k, ‖b k‖ ^ 2) := by
  have hab : Summable fun k ↦ ‖a k * b k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [norm_mul]; nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)])
      ((ha.add hb).mul_left (1 / 2))
  refine (norm_tsum_le_tsum_norm hab).trans
    (le_of_tendsto hab.hasSum (Eventually.of_forall fun F ↦ ?_))
  have hsq : (∑ k ∈ F, ‖a k‖ * ‖b k‖) ^ 2 ≤ (∑' k, ‖a k‖ ^ 2) * (∑' k, ‖b k‖ ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq F (fun k ↦ ‖a k‖) (fun k ↦ ‖b k‖)).trans <|
      mul_le_mul (ha.sum_le_tsum F fun _ _ ↦ sq_nonneg _) (hb.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  simp_rw [norm_mul]; rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hsq
variable (hw : IsAdmissibleWeight w) (hφW : MemWienerAmalgamCont w φ)
include hw hφW
/-- For `φ ∈ W_0(L_w^1)`, the Gram sequence `k ↦ ⟪T_k φ, T_0 φ⟫_ℂ` is absolutely summable. -/
theorem summable_gram_norm :
    Summable fun k : Fin d → ℤ ↦
      ‖⟪integerShiftLp (hφW.memLp_two hw) k, integerShiftLp (hφW.memLp_two hw) 0⟫_ℂ‖ := by
  have hφ2 := hφW.memLp_two hw; have hsu := hφW.summable_unitCubeSup hw
  have hconv : HasSum
      (fun k : Fin d → ℤ ↦ ∑' n : Fin d → ℤ, unitCubeSup φ n * unitCubeSup φ (n - k))
      ((∑' n : Fin d → ℤ, unitCubeSup φ n) * (∑' n : Fin d → ℤ, unitCubeSup φ n)) := by
    have h1 : Summable fun n : Fin d → ℤ ↦ ‖unitCubeSup φ n‖ := by
      simpa only [Real.norm_of_nonneg (unitCubeSup_nonneg hφW.1 _)] using hsu
    have hdc := DiscreteConvolution.hasSum_tsum_mul_sub h1
      ((Equiv.neg (Fin d → ℤ)).summable_iff.2 h1)
    rw [(Equiv.neg (Fin d → ℤ)).tsum_eq (unitCubeSup φ)] at hdc
    exact hdc.congr_fun fun k ↦ tsum_congr fun n ↦ by simp only [Equiv.neg_apply]; congr 1; abel_nf
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hconv.summable
  rw [show ⟪integerShiftLp hφ2 k, integerShiftLp hφ2 0⟫_ℂ = ∫ x, ⟪φ (x - intVec k), φ x⟫_ℂ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_integerShiftLp hφ2 k, coeFn_integerShiftLp hφ2 0] with x h1 h2
    rw [h1, h2, intVec_zero, sub_zero]]
  have hnn : ∀ n : Fin d → ℤ, 0 ≤ unitCubeSup φ n * unitCubeSup φ (n - k) :=
    fun _ ↦ mul_nonneg (unitCubeSup_nonneg hφW.1 _) (unitCubeSup_nonneg hφW.1 _)
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).1 ?_
  have h0 : ENNReal.ofReal ‖∫ x, ⟪φ (x - intVec k), φ x⟫_ℂ‖ ≤
      ∫⁻ x, ‖⟪φ (x - intVec k), φ x⟫_ℂ‖ₑ ∂volume := by
    rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
  refine h0.trans ?_
  rw [← setLIntegral_univ, ← iUnion_scaledBox d zero_lt_one,
    lintegral_iUnion (measurableSet_scaledBox d 1) (pairwise_disjoint_scaledBox d zero_lt_one),
    ENNReal.ofReal_tsum_of_nonneg hnn (Summable.of_nonneg_of_le hnn (fun n ↦
      mul_le_mul_of_nonneg_left (hsu.le_tsum (n - k) fun _ _ ↦ unitCubeSup_nonneg hφW.1 _)
        (unitCubeSup_nonneg hφW.1 n)) (hsu.mul_right _))]
  refine tsum_le_tsum fun n ↦ ?_
  calc ∫⁻ x in scaledBox d 1 n, ‖⟪φ (x - intVec k), φ x⟫_ℂ‖ₑ ∂volume
      ≤ ∫⁻ _ in scaledBox d 1 n, ENNReal.ofReal (unitCubeSup φ n * unitCubeSup φ (n - k)) :=
        setLIntegral_mono' (measurableSet_scaledBox d 1 n) fun x hx ↦ by
          have hmem : x - intVec n ∈ unitCube d := fun j ↦ by
            have hj := hx j; simp only [one_mul, PiLp.sub_apply, intVec_apply, mem_Icc] at hj ⊢
            exact ⟨sub_nonneg.mpr hj.1, by linarith [hj.2]⟩
          have hx1 : ‖φ x‖ ≤ unitCubeSup φ n := by
            have h := norm_le_unitCubeSup hφW.1 hmem n; rwa [sub_add_cancel] at h
          have hx2 : ‖φ (x - intVec k)‖ ≤ unitCubeSup φ (n - k) := by
            have h := norm_le_unitCubeSup hφW.1 hmem (n - k)
            rwa [show x - intVec n + intVec (n - k) = x - intVec k by rw [intVec_sub]; abel] at h
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal <| (norm_inner_le_norm _ _).trans <|
            (mul_le_mul hx2 hx1 (norm_nonneg _)
              (unitCubeSup_nonneg hφW.1 _)).trans_eq (mul_comm _ _)
    _ = ENNReal.ofReal (unitCubeSup φ n * unitCubeSup φ (n - k)) := by
        rw [setLIntegral_const, volume_scaledBox, ENNReal.ofReal_one, one_pow, mul_one]
/-- The Gram sequence `k ↦ ⟪T_k φ, T_0 φ⟫_ℂ` in `AddLpOneAlgebra (Fin d → ℤ)`. -/
def gramSeq : AddLpOneAlgebra (Fin d → ℤ) :=
  AddLpOneAlgebra.toConv
    ⟨fun k ↦ ⟪integerShiftLp (hφW.memLp_two hw) k, integerShiftLp (hφW.memLp_two hw) 0⟫_ℂ,
      memℓp_gen <| by simpa using summable_gram_norm hw hφW⟩
/-- Coordinate evaluation of `gramSeq hw hφW`. -/
@[simp, grind =] theorem gramSeq_ofConv_apply (k : Fin d → ℤ) :
    (gramSeq hw hφW).ofConv k =
      ⟪integerShiftLp (hφW.memLp_two hw) k, integerShiftLp (hφW.memLp_two hw) 0⟫_ℂ := by rfl
variable (hR : HasShiftRieszBounds φ m M)
include hR
/-- The torus Fourier transform of `gramSeq` is everywhere real-valued and lies in `[m, M]`. -/
theorem torusFourierEval_gramSeq_bounds (ξ : EuclideanSpace ℝ (Fin d)) :
    (torusFourierEval (gramSeq hw hφW) ξ).im = 0 ∧
      m ≤ (torusFourierEval (gramSeq hw hφW) ξ).re ∧
      (torusFourierEval (gramSeq hw hφW) ξ).re ≤ M := by
  have hseq := isRieszSequence_integerShiftLp hR; have hφ2 := hφW.memLp_two hw
  let g := gramSeq hw hφW
  let box : ℕ → Finset (Fin d → ℤ) :=
    fun N ↦ Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) ((N : ℤ) + 1)
  have hcard (N : ℕ) : (box N).card = (N + 1) ^ d := by
    simp [box, Fintype.card_piFinset, Int.card_Ico]
  let c : (Fin d → ℤ) → ℂ := fun k ↦ Complex.exp (Complex.I * (⟪intVec k, -ξ⟫_ℝ : ℂ))
  let avg : ℕ → ℝ := fun N ↦ ((N + 1 : ℝ) ^ d)⁻¹ * ‖∑ k ∈ box N, c k • integerShiftLp hφ2 k‖ ^ 2
  have havg_bounds (N : ℕ) : m ≤ avg N ∧ avg N ≤ M := by
    have hpos : (0 : ℝ) < (N + 1 : ℝ) ^ d := by positivity
    have hriesz := (isRieszSequence_iff_finset.1 hseq).2.2 (box N) c
    rw [show ∑ k ∈ box N, ‖c k‖ ^ 2 = (N + 1 : ℝ) ^ d by
      simp_rw [c, norm_exp_I_inner_intVec]; simp [hcard N]] at hriesz
    exact ⟨by simp only [avg]; rw [le_inv_mul_iff₀ hpos]; linarith [hriesz.1],
      by simp only [avg]; rw [inv_mul_le_iff₀ hpos]; linarith [hriesz.2]⟩
  let wt : ℕ → (Fin d → ℤ) → ℝ := fun N n ↦
    (((box N).filter fun k ↦ k - n ∈ box N).card : ℝ) / (N + 1 : ℝ) ^ d
  have havg_eq (N : ℕ) : (avg N : ℂ) = ∑' n : Fin d → ℤ,
      (wt N n : ℂ) * (g.ofConv n * Complex.exp (Complex.I * (⟪intVec n, ξ⟫_ℝ : ℂ))) := by
    rw [show (avg N : ℂ) = (((N + 1 : ℝ) ^ d : ℂ))⁻¹ *
        ⟪∑ k ∈ box N, c k • integerShiftLp hφ2 k, ∑ l ∈ box N, c l • integerShiftLp hφ2 l⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [avg], sum_inner,
      show ∑ k ∈ box N, ⟪c k • integerShiftLp hφ2 k, ∑ l ∈ box N, c l • integerShiftLp hφ2 l⟫_ℂ =
          ∑ p ∈ box N ×ˢ box N,
            g.ofConv (p.1 - p.2) * Complex.exp (Complex.I * (⟪intVec (p.1 - p.2), ξ⟫_ℝ : ℂ)) by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ ↦ (inner_sum _ _ _).trans <|
          Finset.sum_congr rfl fun l _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, inner_integerShiftLp_shift hφ2 k l,
          ← gramSeq_ofConv_apply hw hφW (k - l), ← mul_assoc,
          show conj (c k) * c l = Complex.exp (Complex.I * (⟪intVec (k - l), ξ⟫_ℝ : ℂ)) by
            simp only [c, ← Complex.exp_conj, map_mul, Complex.conj_I, inner_neg_right,
              Complex.ofReal_neg, map_neg, Complex.conj_ofReal, intVec_sub, inner_sub_left,
              Complex.ofReal_sub, ← Complex.exp_add]; congr 1; ring, mul_comm]]
    let diffSet : Finset (Fin d → ℤ) := (box N ×ˢ box N).image fun p ↦ p.1 - p.2
    rw [tsum_eq_sum (s := diffSet) (fun n hn ↦ ?_)]
    · rw [← Finset.sum_fiberwise_of_maps_to (s := box N ×ˢ box N) (t := diffSet)
        (g := fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ p.1 - p.2)
        (f := fun p ↦ g.ofConv (p.1 - p.2) *
          Complex.exp (Complex.I * (⟪intVec (p.1 - p.2), ξ⟫_ℝ : ℂ)))
        (fun p hp ↦ Finset.mem_image.2 ⟨p, hp, rfl⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcard_fib : ((box N ×ˢ box N).filter fun p ↦ p.1 - p.2 = n).card =
          ((box N).filter fun k ↦ k - n ∈ box N).card :=
        Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ by
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
            exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 hp1).1, by
              rw [show p.1 - n = p.2 by rw [← hp2]; abel]; exact (Finset.mem_product.1 hp1).2⟩)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h <| by
            have h12 := (Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm
            rw [h] at h12
            exact neg_inj.1 (add_left_cancel (by simpa only [sub_eq_add_neg] using h12)))
          (fun k hk ↦ ⟨(k, k - n), Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨(Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2⟩, sub_sub_cancel k n⟩, rfl⟩)
      rw [show ∑ p ∈ (box N ×ˢ box N).filter (fun p ↦ p.1 - p.2 = n),
          g.ofConv (p.1 - p.2) * Complex.exp (Complex.I * (⟪intVec (p.1 - p.2), ξ⟫_ℝ : ℂ)) =
          (((box N).filter fun k ↦ k - n ∈ box N).card : ℂ) *
            (g.ofConv n * Complex.exp (Complex.I * (⟪intVec n, ξ⟫_ℝ : ℂ))) by
        rw [← hcard_fib, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]]
      simp only [wt, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_one]; ring
    · have hemp : (box N).filter (fun k ↦ k - n ∈ box N) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hk1 hk2; exact hn (Finset.mem_image.2
          ⟨(k, k - n), Finset.mem_product.2 ⟨hk1, hk2⟩, sub_sub_cancel k n⟩)
      simp [wt, hemp]
  have hwt_tendsto (n : Fin d → ℤ) : Tendsto (fun N : ℕ ↦ wt N n) atTop (𝓝 1) := by
    let M0 : ℕ := Finset.univ.sup fun j : Fin d ↦ (n j).natAbs
    have hprod_eq : ∀ N ≥ M0,
        wt N n = ∏ j : Fin d, ((N + 1 - (n j).natAbs : ℕ) : ℝ) / (N + 1 : ℝ) := fun N hN ↦ by
      have hcard_f : ((box N).filter fun k ↦ k - n ∈ box N).card =
          ∏ j : Fin d, (N + 1 - (n j).natAbs) := by
        rw [show (box N).filter (fun k ↦ k - n ∈ box N) = Fintype.piFinset fun j : Fin d ↦
            Finset.Ico (max (0 : ℤ) (n j)) (min ((N : ℤ) + 1) ((N : ℤ) + 1 + n j)) by
          ext k; simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico,
            Pi.sub_apply, max_le_iff, lt_min_iff]
          exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨⟨(h1 j).1, by linarith [(h2 j).1]⟩,
            ⟨(h1 j).2, by linarith [(h2 j).2]⟩⟩, fun h ↦ ⟨fun j ↦ ⟨(h j).1.1, (h j).2.1⟩,
              fun j ↦ ⟨by linarith [(h j).1.2], by linarith [(h j).2.2]⟩⟩⟩, Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hnj : (n j).natAbs ≤ N :=
          le_trans (Finset.le_sup (f := fun i : Fin d ↦ (n i).natAbs) (Finset.mem_univ j)) hN
        rw [Int.card_Ico]; omega
      simp only [wt, hcard_f, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hcoord (j : Fin d) :
        Tendsto (fun N : ℕ ↦ ((N + 1 - (n j).natAbs : ℕ) : ℝ) / (N + 1 : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 - ((n j).natAbs : ℝ) / (N + 1 : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact h1.congr' <| eventually_atTop.2 ⟨(n j).natAbs, fun N hN ↦ by
        dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp⟩
    have hprod : Tendsto (fun N : ℕ ↦ ∏ j : Fin d, ((N + 1 - (n j).natAbs : ℕ) : ℝ) / (N + 1 : ℝ))
        atTop (𝓝 1) := by simpa using tendsto_finsetProd Finset.univ fun j _ ↦ hcoord j
    exact hprod.congr' (eventually_atTop.2 ⟨M0, fun N hN ↦ (hprod_eq N hN).symm⟩)
  have hlim : Tendsto (fun N : ℕ ↦ (avg N : ℂ)) atTop (𝓝 (torusFourierEval g ξ)) := by
    simp_rw [havg_eq]; rw [torusFourierEval_def]
    refine tendsto_tsum_of_dominated_convergence g.summable_norm_ofConv (fun n ↦ ?_)
      (Eventually.of_forall fun N n ↦ ?_)
    · simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).comp (hwt_tendsto n)).mul_const _
    · have hle1 : wt N n ≤ 1 := (div_le_one (by positivity)).2 <| by
        have hle := Finset.card_filter_le (box N) (fun k ↦ k - n ∈ box N)
        rw [hcard N] at hle; exact_mod_cast hle
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ wt N n),
        norm_mul, norm_exp_I_inner_intVec, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
  have him : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (torusFourierEval g ξ).im) := by
    simpa only [Function.comp_def, Complex.ofReal_im] using
      (Complex.continuous_im.tendsto _).comp hlim
  have hre : Tendsto avg atTop (𝓝 (torusFourierEval g ξ).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hlim
  exact ⟨tendsto_nhds_unique him tendsto_const_nhds,
    ge_of_tendsto hre (Eventually.of_forall fun N ↦ (havg_bounds N).1),
    le_of_tendsto hre (Eventually.of_forall fun N ↦ (havg_bounds N).2)⟩
/-- By the multidimensional Wiener $1/f$ theorem, `gramSeq hw hφW` is invertible in
`AddLpOneAlgebra (Fin d → ℤ)` whenever `HasShiftRieszBounds φ m M`. -/
theorem isUnit_gramSeq : IsUnit (gramSeq hw hφW) := by
  rw [isUnit_addLpOneAlgebra_fin_iff]; intro ξ h0
  have hb := torusFourierEval_gramSeq_bounds hw hφW hR ξ
  rw [h0, Complex.zero_re] at hb; linarith [hR.1, hb.2.1]
/-- The $\ell^1(\mathbb{Z}^d)$ inverse `(gramSeq hw hφW)⁻¹` in `AddLpOneAlgebra (Fin d → ℤ)`. -/
def dualCoeffs : AddLpOneAlgebra (Fin d → ℤ) := (isUnit_gramSeq hw hφW hR).unit.inv
/-- `dualCoeffs * gramSeq = 1` in `AddLpOneAlgebra (Fin d → ℤ)`. -/
@[simp] theorem dualCoeffs_mul_gramSeq : dualCoeffs hw hφW hR * gramSeq hw hφW = 1 :=
  (isUnit_gramSeq hw hφW hR).unit.inv_val
/-- The biorthogonal dual generator `φ̃(x) = ∑' l, b_l φ(x - l)` of `φ ∈ W_0(L_w^1)`. -/
def dualGenerator (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' l : Fin d → ℤ, (dualCoeffs hw hφW hR).ofConv l * φ (x - intVec l)
/-- Definitional equation for `dualGenerator`. -/
theorem dualGenerator_def (x : EuclideanSpace ℝ (Fin d)) :
    dualGenerator hw hφW hR x =
      ∑' l : Fin d → ℤ, (dualCoeffs hw hφW hR).ofConv l * φ (x - intVec l) := by rfl
/-- `dualGenerator` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_dualGenerator : Continuous (dualGenerator hw hφW hR) :=
  continuous_tsum (fun l ↦ continuous_const.mul (hφW.1.comp (continuous_id.sub continuous_const)))
    ((dualCoeffs hw hφW hR).summable_norm_ofConv.mul_right (∑' n : Fin d → ℤ, unitCubeSup φ n))
    (fun l x ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hφW.norm_le hw _) (norm_nonneg _))
/-- `dualGenerator` belongs to the continuous Wiener amalgam space $W_0(L^1)$. -/
theorem memWienerAmalgamCont_dualGenerator :
    MemWienerAmalgamCont (fun _ ↦ 1) (dualGenerator hw hφW hR) := by
  let b := dualCoeffs hw hφW hR; have hcont := continuous_dualGenerator hw hφW hR
  refine ⟨hcont, ?_⟩; have hsu := hφW.summable_unitCubeSup hw
  have h1 : Summable fun l : Fin d → ℤ ↦ ‖‖b.ofConv l‖‖ := by simpa using b.summable_norm_ofConv
  have h2 : Summable fun n : Fin d → ℤ ↦ ‖unitCubeSup φ n‖ := by
    simpa only [Real.norm_of_nonneg (unitCubeSup_nonneg hφW.1 _)] using hsu
  refine Summable.of_nonneg_of_le (fun k ↦ by simpa using unitCubeSup_nonneg hcont k)
    (fun k ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub h1 h2).summable
  rw [mul_one, unitCubeSup_def]; refine csSup_le ((unitCube_nonempty d).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hterm : Summable fun l : Fin d → ℤ ↦ ‖b.ofConv l * φ (x + intVec k - intVec l)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun l ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hφW.norm_le hw _) (norm_nonneg _))
      (b.summable_norm_ofConv.mul_right _)
  refine (norm_tsum_le_tsum_norm hterm).trans (hterm.tsum_le_tsum (fun l ↦ ?_)
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (unitCubeSup_nonneg hφW.1 _))
      (fun l ↦ mul_le_mul_of_nonneg_left
        (hsu.le_tsum (k - l) fun _ _ ↦ unitCubeSup_nonneg hφW.1 _) (norm_nonneg _))
      (b.summable_norm_ofConv.mul_right _)))
  rw [norm_mul, show x + intVec k - intVec l = x + intVec (k - l) by rw [intVec_sub]; abel]
  exact mul_le_mul_of_nonneg_left (norm_le_unitCubeSup hφW.1 hx (k - l)) (norm_nonneg _)
/-- `dualGenerator` is Lebesgue integrable on `ℝ^d`. -/
theorem integrable_dualGenerator : Integrable (dualGenerator hw hφW hR) volume :=
  (memWienerAmalgamCont_dualGenerator hw hφW hR).integrable isAdmissibleWeight_const_one
/-- `dualGenerator` belongs to `L²(ℝ^d)`. -/
theorem memLp_two_dualGenerator : MemLp (dualGenerator hw hφW hR) 2 volume :=
  (memWienerAmalgamCont_dualGenerator hw hφW hR).memLp_two isAdmissibleWeight_const_one
/-- Each integer shift of `dualGenerator` is the unconditional $L^2$-sum
`∑' l, (dualCoeffs).ofConv l • integerShiftLp hφ (k + l)`. -/
theorem hasSum_integerShiftLp_dualGenerator (k : Fin d → ℤ) :
    HasSum (fun l : Fin d → ℤ ↦
        (dualCoeffs hw hφW hR).ofConv l • integerShiftLp hR.memLp_two (k + l))
      (integerShiftLp (memLp_two_dualGenerator hw hφW hR) k) := by
  let b := dualCoeffs hw hφW hR
  obtain ⟨g, hg⟩ := (show Summable fun l : Fin d → ℤ ↦
      ‖(b.ofConv l : ℂ) • integerShiftLp hR.memLp_two (k + l)‖ by
    simpa only [norm_smul, norm_integerShiftLp] using b.summable_norm_ofConv.mul_right _).of_norm
  have hpt : ∀ᵐ x ∂volume, HasSum
      (fun l : Fin d → ℤ ↦ ((b.ofConv l : ℂ) • integerShiftLp hR.memLp_two (k + l)) x)
      (dualGenerator hw hφW hR (x - intVec k)) := by
    have hae : ∀ᵐ x ∂volume, ∀ l : Fin d → ℤ,
        ((b.ofConv l : ℂ) • integerShiftLp hR.memLp_two (k + l)) x =
          b.ofConv l * φ (x - intVec k - intVec l) :=
      ae_all_iff.2 fun l ↦ by
        filter_upwards [Lp.coeFn_smul (b.ofConv l : ℂ) (integerShiftLp hR.memLp_two (k + l)),
          coeFn_integerShiftLp hR.memLp_two (k + l)] with x h1 h2
        simp only [Pi.smul_apply] at h1; rw [h1, smul_eq_mul, h2, intVec_add, sub_add_eq_sub_sub]
    filter_upwards [hae] with x hx; simp_rw [hx]
    exact (Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun l ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hφW.norm_le hw _) (norm_nonneg _))
      (b.summable_norm_ofConv.mul_right _)).hasSum
  exact (Lp.ext_iff.mpr <| (hasSum_Lp_ae_eq hg hpt).trans
    (coeFn_integerShiftLp (memLp_two_dualGenerator hw hφW hR) k).symm) ▸ hg
/-- Every integer shift of `dualGenerator` lies in `shiftInvariantSubspace hR.memLp_two`. -/
theorem mem_shiftInvariantSubspace_dualGenerator_shift (k : Fin d → ℤ) :
    integerShiftLp (memLp_two_dualGenerator hw hφW hR) k ∈
      shiftInvariantSubspace hR.memLp_two :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (hasSum_integerShiftLp_dualGenerator hw hφW hR k)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (mem_shiftInvariantSubspace_integerShiftLp hR.memLp_two (k + l)))
/-- **Biorthogonality**: `⟪integerShiftLp hφ j, integerShiftLp hdual k⟫_ℂ = if j = k then 1 else 0`.
-/
theorem inner_integerShiftLp_dualGenerator_eq_ite (j k : Fin d → ℤ) :
    ⟪integerShiftLp hR.memLp_two j,
        integerShiftLp (memLp_two_dualGenerator hw hφW hR) k⟫_ℂ =
      if j = k then 1 else 0 := by
  have hsum := (innerSL ℂ (integerShiftLp hR.memLp_two j)).hasSum
    (hasSum_integerShiftLp_dualGenerator hw hφW hR k)
  rw [← show (dualCoeffs hw hφW hR * gramSeq hw hφW).ofConv (j - k) = if j = k then 1 else 0 by
      rw [dualCoeffs_mul_gramSeq]; split_ifs with hjk
      · subst hjk; simp
      · exact AddLpOneAlgebra.ofConv_one_of_ne (sub_ne_zero.2 hjk),
    AddLpOneAlgebra.ofConv_mul_apply]
  refine hsum.tsum_eq.symm.trans (tsum_congr fun l ↦ ?_)
  simp only [innerSL_apply_apply, inner_smul_right, gramSeq_ofConv_apply]
  rw [inner_integerShiftLp_shift hR.memLp_two j (k + l), show j - (k + l) = j - k - l by abel]
/-- The integer shifts of `dualGenerator` coincide with the canonical dual Riesz basis
`(isRieszBasis_shiftBasis hR).isHilbertFrame.dualFamily` in `shiftInvariantSubspace hR.memLp_two`.
-/
theorem dualGeneratorShift_eq_dualFamily (k : Fin d → ℤ) :
    (⟨integerShiftLp (memLp_two_dualGenerator hw hφW hR) k,
        mem_shiftInvariantSubspace_dualGenerator_shift hw hφW hR k⟩ :
      shiftInvariantSubspace hR.memLp_two) =
      (isRieszBasis_shiftBasis hR).isHilbertFrame.dualFamily k :=
  congrFun ((isRieszBasis_shiftBasis hR).eq_dualFamily_of_biorthogonal
    (g := fun n ↦ ⟨integerShiftLp (memLp_two_dualGenerator hw hφW hR) n,
      mem_shiftInvariantSubspace_dualGenerator_shift hw hφW hR n⟩)
    (fun i j ↦ by
      change ⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) i,
        integerShiftLp hR.memLp_two j⟫_ℂ = if i = j then 1 else 0
      rw [← inner_conj_symm, inner_integerShiftLp_dualGenerator_eq_ite hw hφW hR j i]
      split_ifs with h1 h2 <;> simp_all)) k
/-- Pointwise evaluation functional on `shiftInvariantSubspace hR.memLp_two`:
`shiftInvariantEval hw hφW hR f x = ∑' k, ⟪T_k φ̃, f⟫ * φ(x - k)`. -/
def shiftInvariantEval (f : shiftInvariantSubspace hR.memLp_two)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : Fin d → ℤ,
    ⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ *
      φ (x - intVec k)
/-- Definitional equation for `shiftInvariantEval`. -/
theorem shiftInvariantEval_def (f : shiftInvariantSubspace hR.memLp_two)
    (x : EuclideanSpace ℝ (Fin d)) :
    shiftInvariantEval hw hφW hR f x = ∑' k : Fin d → ℤ,
      ⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ *
        φ (x - intVec k) := by rfl
private theorem dualCoeff_summable_and_le (f : shiftInvariantSubspace hR.memLp_two) :
    Summable (fun k : Fin d → ℤ ↦
      ‖⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ‖ ^ 2) ∧
    (∑' k : Fin d → ℤ,
      ‖⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ‖ ^ 2) ≤
      m⁻¹ * ‖f‖ ^ 2 := by
  have hdual := (isHilbertFrame_iff.1
    (isRieszBasis_shiftBasis hR).isHilbertFrame.isHilbertFrame_dualFamily).2.2 f
  rw [show (fun k : Fin d → ℤ ↦
      ‖⟪(isRieszBasis_shiftBasis hR).isHilbertFrame.dualFamily k, f⟫_ℂ‖ ^ 2) =
      fun k : Fin d → ℤ ↦
        ‖⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ‖ ^ 2 from
    funext fun k ↦ by rw [← dualGeneratorShift_eq_dualFamily hw hφW hR k]; rfl] at hdual
  exact ⟨hdual.1, hdual.2.2⟩
private theorem summable_shiftInvariantEval_term (f : shiftInvariantSubspace hR.memLp_two)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℤ ↦
      ⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ *
        φ (x - intVec k) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      rw [norm_mul]
      nlinarith [sq_nonneg
        (‖⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ‖ -
          ‖φ (x - intVec k)‖)])
    (((dualCoeff_summable_and_le hw hφW hR f).1.add
      (hφW.summable_shift_norm_sq hw x)).mul_left (1 / 2))
private theorem norm_shiftInvariantEval_le (f : shiftInvariantSubspace hR.memLp_two)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖shiftInvariantEval hw hφW hR f x‖ ≤
      ((√m)⁻¹ * ∑' k : Fin d → ℤ, unitCubeSup φ k) * ‖f‖ := by
  have hc := dualCoeff_summable_and_le hw hφW hR f
  have hC : 0 ≤ ∑' k : Fin d → ℤ, unitCubeSup φ k := tsum_nonneg (unitCubeSup_nonneg hφW.1)
  calc ‖shiftInvariantEval hw hφW hR f x‖
      ≤ √(∑' k : Fin d → ℤ, ‖⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k,
            (f : Lp ℂ 2 volume)⟫_ℂ‖ ^ 2) * √(∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2) :=
        norm_tsum_mul_le_sqrt_mul_sqrt hc.1 (hφW.summable_shift_norm_sq hw x)
    _ ≤ √(m⁻¹ * ‖f‖ ^ 2) * √((∑' k : Fin d → ℤ, unitCubeSup φ k) ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hc.2) (Real.sqrt_le_sqrt (hφW.tsum_shift_norm_sq_le hw x))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ((√m)⁻¹ * ∑' k : Fin d → ℤ, unitCubeSup φ k) * ‖f‖ := by
        rw [Real.sqrt_mul (inv_nonneg.mpr hR.1.le), Real.sqrt_inv,
          Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq hC]; ring
/-- Every `f ∈ shiftInvariantSubspace hR.memLp_two` has a continuous representative
`shiftInvariantEval hw hφW hR f`. -/
theorem continuous_shiftInvariantEval (f : shiftInvariantSubspace hR.memLp_two) :
    Continuous (shiftInvariantEval hw hφW hR f) := by
  let c : (Fin d → ℤ) → ℂ := fun k ↦
    ⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ
  let C : ℝ := ∑' k : Fin d → ℤ, unitCubeSup φ k
  have hC : 0 ≤ C := tsum_nonneg (unitCubeSup_nonneg hφW.1)
  have hc_sq : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 := (dualCoeff_summable_and_le hw hφW hR f).1
  have hunif :
      TendstoUniformly (fun F : Finset (Fin d → ℤ) ↦ fun x ↦ ∑ k ∈ F, c k * φ (x - intVec k))
      (shiftInvariantEval hw hφW hR f) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htail : Tendsto (fun F : Finset (Fin d → ℤ) ↦ ∑' k : {k // k ∉ F}, ‖c k‖ ^ 2)
        atTop (𝓝 0) := by
      have heq (F : Finset (Fin d → ℤ)) : (∑' k : {k // k ∉ F}, ‖c k‖ ^ 2) =
          (∑' k : Fin d → ℤ, ‖c k‖ ^ 2) - ∑ k ∈ F, ‖c k‖ ^ 2 :=
        eq_sub_of_add_eq' (hc_sq.sum_add_tsum_compl (s := F))
      have hsum_c : Tendsto (fun F : Finset (Fin d → ℤ) ↦ ∑ k ∈ F, ‖c k‖ ^ 2) atTop
          (𝓝 (∑' k : Fin d → ℤ, ‖c k‖ ^ 2)) := hc_sq.hasSum
      have hsub := (tendsto_const_nhds (x := ∑' k : Fin d → ℤ, ‖c k‖ ^ 2)).sub hsum_c
      rw [sub_self] at hsub; simp_rw [heq]; exact hsub
    filter_upwards [htail.eventually (gt_mem_nhds (by positivity : 0 < (ε / (C + 1)) ^ 2))]
      with F hF x
    rw [dist_eq_norm, shiftInvariantEval_def, sub_eq_of_eq_add'
      ((summable_shiftInvariantEval_term hw hφW hR f x).sum_add_tsum_compl (s := F)).symm]
    have hφ_le : (∑' k : {k // k ∉ F}, ‖φ (x - intVec k)‖ ^ 2) ≤ C ^ 2 := by
      have hadd : (∑ k ∈ F, ‖φ (x - intVec k)‖ ^ 2) +
          ∑' k : {k // k ∉ F}, ‖φ (x - intVec k)‖ ^ 2 = ∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2 :=
        (hφW.summable_shift_norm_sq hw x).sum_add_tsum_compl (s := F)
      have hnn : 0 ≤ ∑ k ∈ F, ‖φ (x - intVec k)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hφW.tsum_shift_norm_sq_le hw x]
    calc ‖∑' k : {k // k ∉ F}, c k * φ (x - intVec k)‖
        ≤ √(∑' k : {k // k ∉ F}, ‖c k‖ ^ 2) * √(∑' k : {k // k ∉ F}, ‖φ (x - intVec k)‖ ^ 2) :=
          norm_tsum_mul_le_sqrt_mul_sqrt (hc_sq.subtype _)
            ((hφW.summable_shift_norm_sq hw x).subtype _)
      _ ≤ √((ε / (C + 1)) ^ 2) * √(C ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hF.le) (Real.sqrt_le_sqrt hφ_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ε * (C / (C + 1)) := by rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hC]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
      _ = ε := mul_one ε
  refine hunif.continuous (Eventually.of_forall fun F ↦ ?_).frequently
  have : ∀ k ∈ F, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ c k * φ (x - intVec k) :=
    fun k _ ↦ continuous_const.mul (hφW.1.comp (continuous_id.sub continuous_const))
  fun_prop
/-- `shiftInvariantEval hw hφW hR f` agrees almost everywhere with `(f : Lp ℂ 2 volume)`. -/
theorem ae_eq_shiftInvariantEval (f : shiftInvariantSubspace hR.memLp_two) :
    (⇑(f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      shiftInvariantEval hw hφW hR f := by
  let c : (Fin d → ℤ) → ℂ := fun k ↦
    ⟪integerShiftLp (memLp_two_dualGenerator hw hφW hR) k, (f : Lp ℂ 2 volume)⟫_ℂ
  refine hasSum_Lp_ae_eq (u := fun k : Fin d → ℤ ↦ c k • integerShiftLp hR.memLp_two k) ?_ ?_
  · refine (((isRieszBasis_shiftBasis hR).isHilbertFrame.hasSum_dualFamily_inner f).mapL
      (shiftInvariantSubspace hR.memLp_two).subtypeL).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.coe_smul, shiftBasis_apply]
    rw [← dualGeneratorShift_eq_dualFamily hw hφW hR k]; rfl
  · have hae : ∀ᵐ x ∂volume, ∀ k : Fin d → ℤ,
        (c k • integerShiftLp hR.memLp_two k) x = c k * φ (x - intVec k) :=
      ae_all_iff.2 fun k ↦ by
        filter_upwards [Lp.coeFn_smul (c k) (integerShiftLp hR.memLp_two k),
          coeFn_integerShiftLp hR.memLp_two k] with x h1 h2
        simp only [Pi.smul_apply] at h1; rw [h1, smul_eq_mul, h2]
    filter_upwards [hae] with x hx
    simp_rw [hx]; exact (summable_shiftInvariantEval_term hw hφW hR f x).hasSum
/-- Evaluating `shiftInvariantEval` on the `k`-th shift of `dualGenerator` recovers
`dualGenerator (y - intVec k)` everywhere. -/
theorem shiftInvariantEval_dualGenerator_shift (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    shiftInvariantEval hw hφW hR
      ⟨integerShiftLp (memLp_two_dualGenerator hw hφW hR) k,
        mem_shiftInvariantSubspace_dualGenerator_shift hw hφW hR k⟩ y =
      dualGenerator hw hφW hR (y - intVec k) :=
  congrFun (Measure.eq_of_ae_eq
    ((ae_eq_shiftInvariantEval hw hφW hR _).symm.trans
      (coeFn_integerShiftLp (memLp_two_dualGenerator hw hφW hR) k))
    (continuous_shiftInvariantEval hw hφW hR _)
    ((continuous_dualGenerator hw hφW hR).comp (continuous_id.sub continuous_const))) y
private def shiftInvariantEvalCLM (x : EuclideanSpace ℝ (Fin d)) :
    shiftInvariantSubspace hR.memLp_two →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := shiftInvariantEval hw hφW hR f x
      map_add' f g := by
        simp only [shiftInvariantEval_def, Submodule.coe_add, inner_add_right, add_mul]
        exact (summable_shiftInvariantEval_term hw hφW hR f x).tsum_add
          (summable_shiftInvariantEval_term hw hφW hR g x)
      map_smul' c f := by
        simp only [shiftInvariantEval_def, Submodule.coe_smul, inner_smul_right, mul_assoc,
          RingHom.id_apply, smul_eq_mul]
        exact (summable_shiftInvariantEval_term hw hφW hR f x).tsum_mul_left c }
    ((√m)⁻¹ * ∑' k : Fin d → ℤ, unitCubeSup φ k) (norm_shiftInvariantEval_le hw hφW hR · x)
/-- **Canonical RKHS structure on $V^2(\varphi)$**: for `φ ∈ W_0(L_w^1)` satisfying
`HasShiftRieszBounds φ m M`, `shiftInvariantSubspace hR.memLp_two` is a reproducing kernel
Hilbert space of continuous functions on `EuclideanSpace ℝ (Fin d)`. -/
@[instance_reducible] def shiftInvariantRKHS :
    RKHS ℂ (shiftInvariantSubspace hR.memLp_two) (EuclideanSpace ℝ (Fin d)) ℂ where
  coeCLM := ContinuousLinearMap.pi (shiftInvariantEvalCLM hw hφW hR)
  coeCLM_injective f g hfg := Subtype.ext <| Lp.ext_iff.mpr <|
    (ae_eq_shiftInvariantEval hw hφW hR f).trans
      ((show shiftInvariantEval hw hφW hR f = shiftInvariantEval hw hφW hR g from hfg) ▸
        (ae_eq_shiftInvariantEval hw hφW hR g).symm)
/-- Under `shiftInvariantRKHS`, coercing `f ∈ V²(φ)` evaluates via `shiftInvariantEval`. -/
theorem shiftInvariantRKHS_apply (f : shiftInvariantSubspace hR.memLp_two)
    (x : EuclideanSpace ℝ (Fin d)) :
    let _ := shiftInvariantRKHS hw hφW hR
    f x = shiftInvariantEval hw hφW hR f x := by rfl
/-- Unconditional $V^2(\varphi)$-expansion of `RKHS.kerFun V x 1`:
`HasSum (fun k ↦ conj (φ (x - k)) • T_k φ̃) (RKHS.kerFun V x 1)`. -/
theorem hasSum_kerFun_shiftInvariantRKHS (x : EuclideanSpace ℝ (Fin d)) :
    let _ := shiftInvariantRKHS hw hφW hR
    HasSum (fun k : Fin d → ℤ ↦ conj (φ (x - intVec k)) •
        (⟨integerShiftLp (memLp_two_dualGenerator hw hφW hR) k,
          mem_shiftInvariantSubspace_dualGenerator_shift hw hφW hR k⟩ :
          shiftInvariantSubspace hR.memLp_two))
      (RKHS.kerFun (shiftInvariantSubspace hR.memLp_two) x 1) := by
  intro _; let hdual := (isRieszBasis_shiftBasis hR).isHilbertFrame.isHilbertFrame_dualFamily
  have hmem : Memℓp (fun k : Fin d → ℤ ↦ conj (φ (x - intVec k))) 2 := by
    refine memℓp_gen ?_; have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    simpa [h2, Real.rpow_two] using hφW.summable_shift_norm_sq hw x
  let a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ⟨fun k ↦ conj (φ (x - intVec k)), hmem⟩
  have hsyn := hdual.isBesselFamily.hasSum_synthesisCLM a
  have hker_eq : hdual.isBesselFamily.synthesisCLM a =
      RKHS.kerFun (shiftInvariantSubspace hR.memLp_two) x 1 := by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one,
      shiftInvariantRKHS_apply hw hφW hR f x, shiftInvariantEval_def]
    have hconj : HasSum (fun k : Fin d → ℤ ↦
        conj ⟪f, a k • (isRieszBasis_shiftBasis hR).isHilbertFrame.dualFamily k⟫_ℂ)
        (conj ⟪f, hdual.isBesselFamily.synthesisCLM a⟫_ℂ) :=
      ((Complex.continuous_conj.tendsto _).comp ((innerSL ℂ f).hasSum hsyn)).congr fun F ↦
        map_sum (starRingEnd ℂ) _ F
    rw [← inner_conj_symm _ f, ← hconj.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [show (a k : ℂ) = conj (φ (x - intVec k)) from rfl, inner_smul_right, map_mul,
      inner_conj_symm, ← dualGeneratorShift_eq_dualFamily hw hφW hR]; simp [mul_comm]
  simpa only [a, lp.coe_mk, hker_eq, ← dualGeneratorShift_eq_dualFamily hw hφW hR] using hsyn
/-- Pointwise evaluation of `RKHS.kerFun V x 1` at `y`:
`RKHS.kerFun V x 1 y = ∑' k, conj (φ (x - intVec k)) * dualGenerator (y - intVec k)`. -/
theorem kerFun_shiftInvariantRKHS_apply (x y : EuclideanSpace ℝ (Fin d)) :
    let _ := shiftInvariantRKHS hw hφW hR
    RKHS.kerFun (shiftInvariantSubspace hR.memLp_two) x 1 y =
      ∑' k : Fin d → ℤ, conj (φ (x - intVec k)) * dualGenerator hw hφW hR (y - intVec k) := by
  intro _
  have hsum := (RKHS.eval (shiftInvariantSubspace hR.memLp_two) y).hasSum
    (hasSum_kerFun_shiftInvariantRKHS hw hφW hR x)
  rw [RKHS.eval_apply] at hsum; rw [← hsum.tsum_eq]
  exact tsum_congr fun k ↦ by
    rw [map_smul, smul_eq_mul, RKHS.eval_apply, shiftInvariantRKHS_apply hw hφW hR,
      shiftInvariantEval_dualGenerator_shift hw hφW hR]
/-- Exact formula for the reproducing kernel `RKHS.kernel V y x 1`:
`RKHS.kernel V y x 1 = ∑' k, conj (φ (x - intVec k)) * dualGenerator (y - intVec k)`. -/
theorem kernel_shiftInvariantRKHS_apply (x y : EuclideanSpace ℝ (Fin d)) :
    let _ := shiftInvariantRKHS hw hφW hR
    RKHS.kernel (shiftInvariantSubspace hR.memLp_two) y x 1 =
      ∑' k : Fin d → ℤ, conj (φ (x - intVec k)) * dualGenerator hw hφW hR (y - intVec k) := by
  intro _; rw [← RKHS.kerFun_apply]; exact kerFun_shiftInvariantRKHS_apply hw hφW hR x y
/-- **Pointwise reproducing kernel norm bound**: by Cauchy–Schwarz and Young's
$\ell^1 * \ell^2 \to \ell^2$ inequality,
`‖RKHS.kerFun V x 1‖ ≤ √‖dualCoeffs hw hφW hR‖ * √(∑' k, ‖φ (x - intVec k)‖ ^ 2)`. -/
theorem norm_kerFun_shiftInvariantRKHS_le (x : EuclideanSpace ℝ (Fin d)) :
    let _ := shiftInvariantRKHS hw hφW hR
    ‖RKHS.kerFun (shiftInvariantSubspace hR.memLp_two) x 1‖ ≤
      √‖dualCoeffs hw hφW hR‖ * √(∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2) := by
  intro _; let b := dualCoeffs hw hφW hR; let φd := dualGenerator hw hφW hR
  have hneg (f : EuclideanSpace ℝ (Fin d) → ℂ) :
      (∑' k : Fin d → ℤ, ‖f (x - intVec k)‖ ^ 2) = ∑' k : Fin d → ℤ, ‖f (x + intVec k)‖ ^ 2 := by
    simpa only [Equiv.neg_apply, intVec_neg, sub_neg_eq_add] using
      ((Equiv.neg (Fin d → ℤ)).tsum_eq (fun k ↦ ‖f (x - intVec k)‖ ^ 2)).symm
  have ha_mem : Memℓp (fun k : Fin d → ℤ ↦ φ (x + intVec k)) 2 := by
    refine memℓp_gen ?_; have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    simpa [h2, Real.rpow_two, Function.comp_def, Equiv.neg_apply, intVec_neg, sub_neg_eq_add] using
      (Equiv.neg (Fin d → ℤ)).summable_iff.2 (hφW.summable_shift_norm_sq hw x)
  let a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ⟨fun k ↦ φ (x + intVec k), ha_mem⟩
  have hyoung : (∑' k : Fin d → ℤ, ‖φd (x - intVec k)‖ ^ 2) ≤
      ‖b‖ ^ 2 * (∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2) := by
    rw [hneg φd, hneg φ, ← b.tsum_norm_ofConv]
    simp_rw [show ∀ k : Fin d → ℤ, φd (x + intVec k) =
      ∑' l : Fin d → ℤ, b.ofConv l * a (k - l) from fun k ↦ tsum_congr fun l ↦ by
        rw [show x + intVec k - intVec l = x + intVec (k - l) by rw [intVec_sub]; abel]; rfl]
    exact ell1_conv_ell2_le b.ofConv a
  rw [← Real.sqrt_mul (norm_nonneg b)]; refine Real.le_sqrt_of_sq_le ?_
  rw [show ‖RKHS.kerFun (shiftInvariantSubspace hR.memLp_two) x 1‖ ^ 2 =
      (RKHS.kerFun (shiftInvariantSubspace hR.memLp_two) x 1 x).re by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RKHS.kerFun_inner, RCLike.inner_apply]; simp,
    kerFun_shiftInvariantRKHS_apply hw hφW hR x x]
  calc (∑' k : Fin d → ℤ, conj (φ (x - intVec k)) * φd (x - intVec k)).re
      ≤ ‖∑' k : Fin d → ℤ, conj (φ (x - intVec k)) * φd (x - intVec k)‖ := Complex.re_le_norm _
    _ ≤ √(∑' k : Fin d → ℤ, ‖conj (φ (x - intVec k))‖ ^ 2) *
          √(∑' k : Fin d → ℤ, ‖φd (x - intVec k)‖ ^ 2) :=
        norm_tsum_mul_le_sqrt_mul_sqrt
          (by simpa only [RCLike.norm_conj] using hφW.summable_shift_norm_sq hw x)
          ((memWienerAmalgamCont_dualGenerator hw hφW hR).summable_shift_norm_sq
            isAdmissibleWeight_const_one x)
    _ ≤ √(∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2) *
          √(‖b‖ ^ 2 * (∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2)) := by
        simp only [RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyoung) (Real.sqrt_nonneg _)
    _ = ‖b‖ * (∑' k : Fin d → ℤ, ‖φ (x - intVec k)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg b), ← mul_assoc,
          mul_comm (√_) ‖b‖, mul_assoc, Real.mul_self_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]

end DualGeneratorAndRKHS

/-! ### Nontrivial witness: continuous unit tent on `EuclideanSpace ℝ (Fin 1)` -/

section UnitTentWitness
/-- The continuous unit tent function supported on `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`:
`unitTentFun x = max (1 - |2 * x 0 - 1|) 0`. -/
def unitTentFun (x : EuclideanSpace ℝ (Fin 1)) : ℂ := ((max (1 - |2 * x 0 - 1|) 0 : ℝ) : ℂ)
/-- Definitional equation for `unitTentFun`. -/
theorem unitTentFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    unitTentFun x = ((max (1 - |2 * x 0 - 1|) 0 : ℝ) : ℂ) := by rfl
private theorem unitTentFun_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∉ Set.Ioo (0 : ℝ) 1) : unitTentFun x = 0 := by
  rw [unitTentFun_def, Complex.ofReal_eq_zero, max_eq_right_iff]
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
/-- `unitTentFun` belongs to the unweighted continuous Wiener amalgam space $W_0(L^1)$. -/
theorem memWienerAmalgamCont_unitTentFun :
    MemWienerAmalgamCont (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) unitTentFun := by
  have hcont : Continuous unitTentFun := Complex.continuous_ofReal.comp <|
    (continuous_const.sub ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
      continuous_const).abs).max continuous_const
  refine ⟨hcont, summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_⟩
  have hk0 : k 0 ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 (funext fun i ↦ by fin_cases i; exact h))
  have hnot_mem : ∀ x ∈ unitCube 1, (x + intVec k) 0 ∉ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ by
    have hx0 := hx 0; simp only [PiLp.add_apply, intVec_apply, mem_Ioo, not_and_or, not_lt]
    rcases (show k 0 ≤ -1 ∨ 1 ≤ k 0 by omega) with hle | hge
    · left; have : (k 0 : ℝ) ≤ -1 := (by exact_mod_cast hle); linarith [hx0.1, hx0.2]
    · right; have : (1 : ℝ) ≤ (k 0 : ℝ) := (by exact_mod_cast hge); linarith [hx0.1, hx0.2]
  have hsup0 : unitCubeSup unitTentFun k = 0 := by
    rw [unitCubeSup_def,
      show ((fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖unitTentFun (x + intVec k)‖) '' unitCube 1) = {0}
        by ext r; simp only [mem_image, mem_singleton_iff]
           exact ⟨by rintro ⟨x, hx, rfl⟩; rw [unitTentFun_eq_zero_of_notMem (hnot_mem x hx),
             norm_zero], fun hr ↦ ⟨0, zero_mem_unitCube 1, by
             rw [hr, unitTentFun_eq_zero_of_notMem (hnot_mem 0 (zero_mem_unitCube 1)), norm_zero]⟩⟩,
      csSup_singleton]
  simp [hsup0]
/-- `unitTentFun` satisfies exact tight Fourier Riesz bounds
`HasShiftRieszBounds unitTentFun (1 / 3) (1 / 3)`. -/
theorem hasShiftRieszBounds_unitTentFun : HasShiftRieszBounds unitTentFun (1 / 3) (1 / 3) := by
  have hW := memWienerAmalgamCont_unitTentFun
  refine hasShiftRieszBounds_of_integrable (by norm_num) le_rfl
    (hW.integrable isAdmissibleWeight_const_one) (hW.memLp_two isAdmissibleWeight_const_one)
    (Eventually.of_forall fun ξ ↦ ?_)
  let g : ℝ → ℂ := fun t ↦ ((max (1 - |2 * t - 1|) 0 : ℝ) : ℂ)
  let fξ : ℝ → ℂ := fun t ↦ g t * Complex.exp (-(t * ξ 0 : ℂ) * Complex.I)
  have hexp1 (t : ℝ) : ‖Complex.exp (-(t * ξ 0 : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(t * ξ 0 : ℂ) * Complex.I = ((-(t * ξ 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hL2 : MemLp fξ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound (by fun_prop : Continuous fξ).aestronglyMeasurable.restrict 1 <|
      Eventually.of_forall fun t ↦ by
        simp only [fξ, g, norm_mul, Complex.norm_real, hexp1, mul_one,
          Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [abs_nonneg (2 * t - 1)]) (by norm_num)
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn (a := 0) (b := 1) zero_lt_one hL2
  have hint_sq : (∫ t in (0 : ℝ)..1, ‖fξ t‖ ^ 2) = 1 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ (1 - |2 * t - 1|) ^ 2) fun t ht ↦ by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      simp only [fξ, g, norm_mul, Complex.norm_real, hexp1, mul_one]
      have hge : 0 ≤ 1 - |2 * t - 1| := by
        rcases le_total (2 * t - 1) 0 with h | h
        · rw [abs_of_nonpos h]; linarith [ht.1]
        · rw [abs_of_nonneg h]; linarith [ht.2]
      rw [max_eq_left hge, Real.norm_of_nonneg hge]]
    have hci : Continuous fun t : ℝ ↦ (1 - |2 * t - 1|) ^ 2 := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hci.intervalIntegrable _ _) (hci.intervalIntegrable _ _),
      show (∫ t in (0 : ℝ)..(1 / 2), (1 - |2 * t - 1|) ^ 2) = 1 / 6 by
        rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ 4 * t ^ 2) (fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only
          rw [abs_of_nonpos (by linarith [ht.2])]; ring),
          intervalIntegral.integral_const_mul, integral_pow]; norm_num,
      show (∫ t in (1 / 2 : ℝ)..1, (1 - |2 * t - 1|) ^ 2) = 1 / 6 by
        rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ 4 * (1 - t) ^ 2) (fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only
          rw [abs_of_nonneg (by linarith [ht.1])]; ring), intervalIntegral.integral_const_mul,
          show (∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 2) = ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 by
            simpa only [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
              intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (1 : ℝ)
                (a := (1 / 2 : ℝ)) (b := 1), integral_pow]; norm_num]; norm_num
  have hcoeff_eq (n : ℤ) :
      2 * Real.pi * ‖bochnerFourier unitTentFun (ξ + (2 * Real.pi) • intVec (fun _ ↦ n))‖ ^ 2 =
        ‖AddCircle.fourierCoeffOn (a := 0) (b := 1) zero_lt_one fξ n‖ ^ 2 := by
    let v : EuclideanSpace ℝ (Fin 1) := ξ + (2 * Real.pi) • intVec (fun _ ↦ n)
    rw [bochnerFourier_def, finrank_euclideanSpace_fin, Nat.cast_one]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show 2 * Real.pi * ‖((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin 1), Complex.exp (-(⟪x, v⟫_ℝ : ℂ) * Complex.I) •
          unitTentFun x‖ ^ 2 = ‖∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (-(⟪x, v⟫_ℝ : ℂ) * Complex.I) * unitTentFun x‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpi_pos.le _), mul_pow, ← mul_assoc,
        ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul hpi_pos.le,
        show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
        mul_inv_cancel₀ hpi_pos.ne', one_mul]; rfl]
    congr 2
    let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    have hpres : MeasurePreserving e1 volume volume :=
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).trans
        (PiLp.volume_preserving_toLp (Fin 1))
    rw [← hpres.integral_comp e1.measurableEmbedding, AddCircle.fourierCoeffOn_eq_integral,
        sub_zero, div_one,
      one_smul, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have he1 : (e1 t) 0 = t := rfl; dsimp only
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, AddCircle.fourier_coe_apply, smul_eq_mul,
        show ⟪e1 t, v⟫_ℝ = t * (ξ 0 + 2 * Real.pi * (n : ℝ)) by
          rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [v, he1, mul_comm],
        unitTentFun_def, he1]; dsimp only [fξ, g]
      rw [show ∀ a b c : ℂ, a * (b * c) = (a * c) * b from fun _ _ _ ↦ by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem ht,
        unitTentFun_eq_zero_of_notMem (fun h ↦ ht (Set.Ioo_subset_Ioc_self (he1 ▸ h))), mul_zero]
  let equiv1 : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hsum_fin : HasSum (fun j : Fin 1 → ℤ ↦
      (2 * Real.pi) ^ 1 * ‖bochnerFourier unitTentFun (ξ + (2 * Real.pi) • intVec j)‖ ^ 2)
      (1 / 3) := equiv1.hasSum_iff.1 <| by
    rw [hint_sq, sub_zero, inv_one, one_smul] at hparseval
    exact hparseval.congr_fun fun n ↦ by
      simp only [Function.comp_apply, pow_one]
      rw [show equiv1 n = fun _ ↦ n from funext fun i ↦ by fin_cases i; rfl]; exact hcoeff_eq n
  have htsum_eq : (2 * Real.pi) ^ 1 * (∑' j : Fin 1 → ℤ,
      ‖bochnerFourier unitTentFun (ξ + (2 * Real.pi) • intVec j)‖ ^ 2) = 1 / 3 := by
    rw [← tsum_mul_left]; exact hsum_fin.tsum_eq
  exact ⟨(hsum_fin.summable.mul_left ((2 * Real.pi) ^ 1)⁻¹).congr fun j ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : ((2 * Real.pi) ^ 1 : ℝ) ≠ 0), one_mul],
    htsum_eq.ge, htsum_eq.le⟩
end UnitTentWitness
end ShiftInvariant
