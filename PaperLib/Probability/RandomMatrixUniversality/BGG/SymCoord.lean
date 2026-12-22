module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Topology.Algebra.UnitaryGroup
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import PaperLib.Probability.RandomMatrixUniversality.BGG.MomentMatching
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WignerReduction

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real Symmetric Matrix Coordinates, GOE Density, and Orthogonal Action

Develops the real symmetric coordinate space `(Fin N → ℝ) × ({ij // ij.1 < ij.2} → ℝ)`,
identifies the `GOE(N)` matrix distribution with its explicit Gaussian Lebesgue density,
establishes real-vs-complex increasing eigenvalue compatibility, and proves that orthogonal
conjugation `adSymCLM U` has determinant `±1` and preserves both Lebesgue and `GOE(N)` measures.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### Measure-preserving split between `Upper N → ℝ` and `SymCoord N` -/

/-- Measurable equivalence splitting upper-triangular coordinates into diagonal and strict-upper
coordinates. -/
def upperEquivSymCoord (N : ℕ) :
    ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) ≃ᵐ
      (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
      (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1 = p.val.2)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
        { toFun := fun p ↦ p.val.val.1
          invFun := fun i ↦ ⟨⟨(i, i), le_rfl⟩, rfl⟩
          left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, heq⟩ ↦ by
            dsimp at heq; subst heq; rfl
          right_inv := fun _ ↦ rfl })
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
        { toFun := fun p ↦ ⟨p.val.val, lt_of_le_of_ne p.val.property p.property⟩
          invFun := fun q ↦ ⟨⟨q.val, q.property.le⟩, q.property.ne⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }))

/-- Definitional expansion of `ProbabilityTheory.upperEquivSymCoord`. -/
theorem upperEquivSymCoord_def (N : ℕ) :
    upperEquivSymCoord N =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
          (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1 = p.val.2)).trans
        (MeasurableEquiv.prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
            { toFun := fun p ↦ p.val.val.1
              invFun := fun i ↦ ⟨⟨(i, i), le_rfl⟩, rfl⟩
              left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, heq⟩ ↦ by
                dsimp at heq; subst heq; rfl
              right_inv := fun _ ↦ rfl })
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
            { toFun := fun p ↦ ⟨p.val.val, lt_of_le_of_ne p.val.property p.property⟩
              invFun := fun q ↦ ⟨⟨q.val, q.property.le⟩, q.property.ne⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl })) := (rfl)

/-- Action of `upperEquivSymCoord` on an upper-triangular coordinate vector. -/
theorem upperEquivSymCoord_apply {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    upperEquivSymCoord N x = (fun i ↦ x ⟨(i, i), le_rfl⟩, fun p ↦ x ⟨p.val, p.property.le⟩) := by
  rfl

private lemma upperEquivSymCoord_symm_diag {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) (i : Fin N) :
    (upperEquivSymCoord N).symm c ⟨(i, i), le_rfl⟩ = c.1 i := by
  have h := congr_fun (congr_arg Prod.fst ((upperEquivSymCoord N).apply_symm_apply c)) i
  rwa [upperEquivSymCoord_apply] at h

private lemma upperEquivSymCoord_symm_lt {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))
    (p : {ij : Fin N × Fin N // ij.1 < ij.2}) :
    (upperEquivSymCoord N).symm c ⟨p.val, p.property.le⟩ = c.2 p := by
  have h := congr_fun (congr_arg Prod.snd ((upperEquivSymCoord N).apply_symm_apply c)) p
  rwa [upperEquivSymCoord_apply] at h

private lemma upperEquivSymCoord_symm_add {N : ℕ}
    (a b : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (upperEquivSymCoord N).symm (a + b) =
      (upperEquivSymCoord N).symm a + (upperEquivSymCoord N).symm b := by
  apply (upperEquivSymCoord N).injective
  rw [MeasurableEquiv.apply_symm_apply, upperEquivSymCoord_apply]
  ext i <;> simp [upperEquivSymCoord_symm_diag, upperEquivSymCoord_symm_lt]

private lemma upperEquivSymCoord_symm_smul {N : ℕ} (r : ℝ)
    (a : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (upperEquivSymCoord N).symm (r • a) = r • (upperEquivSymCoord N).symm a := by
  apply (upperEquivSymCoord N).injective
  rw [MeasurableEquiv.apply_symm_apply, upperEquivSymCoord_apply]
  ext i <;> simp [upperEquivSymCoord_symm_diag, upperEquivSymCoord_symm_lt]

/-- `upperEquivSymCoord N` preserves Lebesgue volume. -/
theorem measurePreserving_upperEquivSymCoord_volume (N : ℕ) :
    MeasurePreserving (upperEquivSymCoord N) volume volume := by
  rw [upperEquivSymCoord_def]
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ (volume : Measure ℝ))
    (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1 = p.val.2)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin N ↦ (volume : Measure ℝ))
    { toFun := fun p : {p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // p.val.1 = p.val.2} ↦ p.val.val.1
      invFun := fun i ↦ ⟨⟨(i, i), le_rfl⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, heq⟩ ↦ by dsimp at heq; subst heq; rfl
      right_inv := fun _ ↦ rfl }
  have h3 := measurePreserving_piCongrLeft
    (fun _ : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ (volume : Measure ℝ))
    { toFun := fun p : {p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // ¬p.val.1 = p.val.2} ↦
        ⟨p.val.val, lt_of_le_of_ne p.val.property p.property⟩
      invFun := fun q ↦ ⟨⟨q.val, q.property.le⟩, q.property.ne⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (h2.prod h3).comp h1

/-! ### Real symmetric coordinate space and trace identities -/

/-- Reconstruct a real symmetric `N × N` matrix from its diagonal coordinates `c.1 : Fin N → ℝ`
and strict-upper coordinates `c.2 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ`. -/
def realSymOfCoord {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    Matrix (Fin N) (Fin N) ℝ :=
  realSymMatrixOfUpper ((upperEquivSymCoord N).symm c)

/-- Definitional expansion of `ProbabilityTheory.realSymOfCoord`. -/
theorem realSymOfCoord_def {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    realSymOfCoord c =
      Matrix.of fun i j ↦
        if h : i = j then c.1 i
        else if hlt : i < j then c.2 ⟨(i, j), hlt⟩
        else c.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩ := by
  ext i j
  rw [realSymOfCoord, Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [hlt.ne, hlt, ↓reduceDIte]
    rw [realSymMatrixOfUpper_apply_of_le _ hlt.le, upperEquivSymCoord_symm_lt c ⟨(i, j), hlt⟩]
  · simp only [↓reduceDIte]
    rw [realSymMatrixOfUpper_apply_of_le _ le_rfl, upperEquivSymCoord_symm_diag]
  · simp only [hgt.ne', not_lt.mpr hgt.le, ↓reduceDIte]
    rw [realSymMatrixOfUpper_apply_of_gt _ hgt, upperEquivSymCoord_symm_lt c ⟨(j, i), hgt⟩]

/-- Extract diagonal and strict-upper coordinates of a real `N × N` matrix. -/
def symCoordOfReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
  upperEquivSymCoord N (realUpperCoordOfReal A)

/-- Definitional expansion of `ProbabilityTheory.symCoordOfReal`. -/
theorem symCoordOfReal_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    symCoordOfReal A = (fun i ↦ A i i, fun p ↦ A p.val.1 p.val.2) := by
  rw [symCoordOfReal, upperEquivSymCoord_apply, realUpperCoordOfReal_def]

/-- Every matrix constructed by `realSymOfCoord` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_realSymOfCoord {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (realSymOfCoord c).IsHermitian :=
  isHermitian_realSymMatrixOfUpper ((upperEquivSymCoord N).symm c)

/-- `symCoordOfReal` is a left inverse of `realSymOfCoord`. -/
@[simp] theorem symCoordOfReal_realSymOfCoord {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symCoordOfReal (realSymOfCoord c) = c := by
  simp [symCoordOfReal, realSymOfCoord]

/-- `realSymOfCoord` is a left inverse of `symCoordOfReal` on symmetric matrices. -/
theorem realSymOfCoord_symCoordOfReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    realSymOfCoord (symCoordOfReal A) = A := by
  simp [realSymOfCoord, symCoordOfReal, realSymMatrixOfUpper_realUpperCoordOfReal hA]

/-- `realSymOfCoord` is linear. -/
theorem realSymOfCoord_add {N : ℕ}
    (a b : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    realSymOfCoord (a + b) = realSymOfCoord a + realSymOfCoord b := by
  rw [realSymOfCoord, upperEquivSymCoord_symm_add, realSymMatrixOfUpper_add]
  rfl

/-- `realSymOfCoord` commutes with scalar multiplication. -/
theorem realSymOfCoord_smul {N : ℕ} (r : ℝ)
    (a : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    realSymOfCoord (r • a) = r • realSymOfCoord a := by
  rw [realSymOfCoord, upperEquivSymCoord_symm_smul, realSymMatrixOfUpper_smul]
  rfl

/-- `symMatrixOfUpper x` is the complexification of `realSymOfCoord (upperEquivSymCoord N x)`. -/
theorem symMatrixOfUpper_eq_map_realSymOfCoord {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    symMatrixOfUpper x = (realSymOfCoord (upperEquivSymCoord N x)).map Complex.ofReal := by
  rw [realSymOfCoord, MeasurableEquiv.symm_apply_apply, map_ofReal_realSymMatrixOfUpper]

/-- Exact trace of the product of two real symmetric matrices in coordinates. -/
theorem trace_mul_realSymOfCoord {N : ℕ}
    (a b : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (realSymOfCoord a * realSymOfCoord b).trace =
      (∑ i : Fin N, a.1 i * b.1 i) +
      2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, a.2 p * b.2 p := by
  rw [realSymOfCoord, realSymOfCoord, trace_mul_realSymMatrixOfUpper]
  simp only [upperEquivSymCoord_symm_diag, upperEquivSymCoord_symm_lt]

/-- Exact Frobenius norm squared `Tr(A²)` of a real symmetric matrix in coordinates. -/
theorem trace_sq_realSymOfCoord {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (realSymOfCoord c ^ 2).trace =
      (∑ i : Fin N, (c.1 i) ^ 2) +
      2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 := by
  simpa only [sq] using trace_mul_realSymOfCoord c c

/-! ### `GOE` density on `SymCoord N` -/

/-- Normalizing constant of the `GOE(N)` Lebesgue density on `SymCoord N`. -/
def goeMatrixDensityConst (N : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (2 / (N : ℝ))))⁻¹ ^ N *
    (Real.sqrt (2 * Real.pi * (1 / (N : ℝ))))⁻¹ ^
      Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}

/-- Definitional expansion of `ProbabilityTheory.goeMatrixDensityConst`. -/
theorem goeMatrixDensityConst_def (N : ℕ) :
    goeMatrixDensityConst N =
      (Real.sqrt (2 * Real.pi * (2 / (N : ℝ))))⁻¹ ^ N *
        (Real.sqrt (2 * Real.pi * (1 / (N : ℝ))))⁻¹ ^
          Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} := (rfl)

/-- `goeMatrixDensityConst N` is strictly positive for `N ≥ 1`. -/
theorem goeMatrixDensityConst_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < goeMatrixDensityConst N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [goeMatrixDensityConst_def]
  have h1 : 0 < 2 * Real.pi * (2 / (N : ℝ)) := by positivity
  have h2 : 0 < 2 * Real.pi * (1 / (N : ℝ)) := by positivity
  positivity

/-- The `GOE(N)` probability measure on real symmetric coordinates `SymCoord N`. -/
def goeCoordMeasure (N : ℕ) :
    Measure ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  (Measure.pi (goeEntryMeasure N)).map (upperEquivSymCoord N)

/-- Definitional expansion of `ProbabilityTheory.goeCoordMeasure`. -/
theorem goeCoordMeasure_def (N : ℕ) :
    goeCoordMeasure N = (Measure.pi (goeEntryMeasure N)).map (upperEquivSymCoord N) := (rfl)

/-- `goeCoordMeasure N` is a probability measure. -/
instance isProbabilityMeasure_goeCoordMeasure (N : ℕ) :
    IsProbabilityMeasure (goeCoordMeasure N) := by
  rw [goeCoordMeasure_def]
  exact ⟨by rw [Measure.map_apply (upperEquivSymCoord N).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma lintegral_pi_prod_fin :
    ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞) (_hf : ∀ i, Measurable (f i))
      (s : Fin n → Set ℝ) (_hs : ∀ i, MeasurableSet (s i)),
      ∫⁻ x in Set.univ.pi s, (∏ i : Fin n, f i (x i)) ∂(volume : Measure (Fin n → ℝ)) =
        ∏ i : Fin n, ∫⁻ t in s i, f i t
  | 0, f, _, s, _ => by
      have hset : Set.univ.pi s = Set.univ := by ext x; simp
      rw [hset, Measure.restrict_univ]
      change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = 1
      rw [lintegral_one, Measure.pi_univ]
      simp
  | n + 1, f, hf, s, hs => by
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hpre :
          e ⁻¹' ((s 0) ×ˢ (Set.univ.pi fun j : Fin n ↦ s j.succ)) = Set.univ.pi s := by
        ext x
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
          e, MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · intro ⟨h0, htail⟩ i
          exact Fin.cases h0 htail i
        · intro hx
          exact ⟨hx 0, fun j ↦ hx j.succ⟩
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      have hmap := hmp.lintegral_comp_emb e.measurableEmbedding (fun p : ℝ × (Fin n → ℝ) ↦
        (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
          (fun q ↦ f 0 q.1 * ∏ j : Fin n, f j.succ (q.2 j)) p)
      have hfun_eq (x : Fin (n + 1) → ℝ) :
          (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin (n + 1), f i (y i)) x =
            (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
              (fun q ↦ f 0 q.1 * ∏ j : Fin n, f j.succ (q.2 j)) (e x) := by
        by_cases hx : x ∈ Set.univ.pi s
        · have hx' : e x ∈ s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ := by
            rwa [← Set.mem_preimage, hpre]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Fin.prod_univ_succ]
          rfl
        · have hx' : e x ∉ s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ := by
            rwa [← Set.mem_preimage, hpre]
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      change ∫⁻ x : Fin (n + 1) → ℝ,
          (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin (n + 1), f i (y i)) x
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) = _
      simp_rw [hfun_eq]
      rw [hmap]
      have hmeas_prod : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
            (fun q ↦ f 0 q.1 * ∏ j : Fin n, f j.succ (q.2 j)) p) :=
        (((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod Finset.univ fun j _ ↦
            (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))).indicator
          ((hs 0).prod (MeasurableSet.univ_pi fun j ↦ hs j.succ))
      rw [lintegral_prod _ hmeas_prod.aemeasurable]
      have hinner (y : ℝ) :
          ∫⁻ z : Fin n → ℝ,
            (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
              (fun q ↦ f 0 q.1 * ∏ j : Fin n, f j.succ (q.2 j)) (y, z)
              ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) =
            (s 0).indicator
              (fun t ↦ f 0 t * ∏ j : Fin n, ∫⁻ u in s j.succ, f j.succ u) y := by
        by_cases hy : y ∈ s 0
        · rw [Set.indicator_of_mem hy]
          have hrew : (fun z : Fin n → ℝ ↦
              (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
                (fun q ↦ f 0 q.1 * ∏ j : Fin n, f j.succ (q.2 j)) (y, z)) =
              fun z ↦ f 0 y * (Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
                (fun w ↦ ∏ j : Fin n, f j.succ (w j)) z := by
            funext z
            by_cases hz : z ∈ Set.univ.pi fun j : Fin n ↦ s j.succ
            · rw [Set.indicator_of_mem (Set.mk_mem_prod hy hz), Set.indicator_of_mem hz]
            · rw [Set.indicator_of_notMem (fun h ↦ hz (Set.mem_prod.mp h).2),
                Set.indicator_of_notMem hz, mul_zero]
          have hmeas_ind : Measurable ((Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
              (fun w : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (w j))) :=
            (Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
              (hf j.succ).comp (measurable_pi_apply j)).indicator
              (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ)
          rw [hrew, lintegral_const_mul _ hmeas_ind,
            lintegral_indicator (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ)]
          congr 1
          exact lintegral_pi_prod_fin n (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
            (fun j ↦ s j.succ) (fun j ↦ hs j.succ)
        · rw [Set.indicator_of_notMem hy]
          have h0 (z : Fin n → ℝ) :
              (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
                (fun q ↦ f 0 q.1 * ∏ j : Fin n, f j.succ (q.2 j)) (y, z) = 0 :=
            Set.indicator_of_notMem (fun h ↦ hy (Set.mem_prod.mp h).1) _
          simp_rw [h0, lintegral_zero]
      simp_rw [hinner, lintegral_indicator (hs 0), lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma measure_pi_withDensity_eq {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, IsProbabilityMeasure (volume.withDensity (f i))] :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) (Fintype.equivFin ι).symm
  set e := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) (Fintype.equivFin ι).symm
  have he_apply (z : Fin (Fintype.card ι) → ℝ) (i : ι) :
      e z i = z (Fintype.equivFin ι i) := by
    change Equiv.piCongrLeft (fun _ : ι ↦ ℝ) (Fintype.equivFin ι).symm z i = _
    simp [Equiv.piCongrLeft]
  have hpre : e ⁻¹' (Set.univ.pi s) = Set.univ.pi fun k : Fin (Fintype.card ι) ↦
      s ((Fintype.equivFin ι).symm k) := by
    rw [show (e : (Fin (Fintype.card ι) → ℝ) → (ι → ℝ)) =
      Equiv.piCongrLeft (fun _ : ι ↦ ℝ) (Fintype.equivFin ι).symm from
        MeasurableEquiv.coe_piCongrLeft _]
    exact Equiv.piCongrLeft_preimage_univ_pi _ _
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hmap := hmp.lintegral_comp_emb e.measurableEmbedding
    ((Set.univ.pi s).indicator fun x ↦ ∏ i : ι, f i (x i))
  rw [← hmap]
  have hfun (z : Fin (Fintype.card ι) → ℝ) :
      ((Set.univ.pi s).indicator fun x ↦ ∏ i : ι, f i (x i)) (e z) =
        (Set.univ.pi fun k : Fin (Fintype.card ι) ↦ s ((Fintype.equivFin ι).symm k)).indicator
          (fun w ↦ ∏ k : Fin (Fintype.card ι), f ((Fintype.equivFin ι).symm k) (w k)) z := by
    by_cases hz : z ∈ Set.univ.pi fun k ↦ s ((Fintype.equivFin ι).symm k)
    · have hz' : e z ∈ Set.univ.pi s := by rwa [← Set.mem_preimage, hpre]
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
      refine Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i ↦ ?_
      rw [he_apply, Equiv.symm_apply_apply]
    · have hz' : e z ∉ Set.univ.pi s := by rwa [← Set.mem_preimage, hpre]
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
  simp_rw [hfun]
  rw [lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hs _),
    lintegral_pi_prod_fin (Fintype.card ι) (fun k ↦ f ((Fintype.equivFin ι).symm k))
      (fun k ↦ hf _) (fun k ↦ s ((Fintype.equivFin ι).symm k)) (fun k ↦ hs _)]
  refine (Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i ↦ ?_).symm
  simp only [Equiv.symm_apply_apply, withDensity_apply _ (hs i)]

/-- Exact Lebesgue density of `goeCoordMeasure N` on `SymCoord N`:
`goeMatrixDensityConst N * exp(-(N / 4) Tr(A²))`. -/
theorem goeCoordMeasure_eq_withDensity {N : ℕ} (hN : 1 ≤ N) :
    goeCoordMeasure N =
      volume.withDensity (fun c ↦ ENNReal.ofReal
        (goeMatrixDensityConst N * Real.exp (-(N : ℝ) / 4 * (realSymOfCoord c ^ 2).trace))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set vd : ℝ≥0 := Real.toNNReal (2 / (N : ℝ))
  set vo : ℝ≥0 := Real.toNNReal (1 / (N : ℝ))
  have hvd_ne : vd ≠ 0 := by
    intro h; have := congr_arg NNReal.toReal h
    rw [Real.coe_toNNReal _ (by positivity)] at this
    exact (by positivity : (0 : ℝ) < 2 / N).ne' this
  have hvo_ne : vo ≠ 0 := by
    intro h; have := congr_arg NNReal.toReal h
    rw [Real.coe_toNNReal _ (by positivity)] at this
    exact (by positivity : (0 : ℝ) < 1 / N).ne' this
  have hgoe_dens : Measure.pi (goeEntryMeasure N) =
      (volume : Measure ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)).withDensity
        (fun x ↦ ∏ p,
          if p.val.1 = p.val.2 then gaussianPDF 0 vd (x p) else gaussianPDF 0 vo (x p)) := by
    have hfun : goeEntryMeasure N = fun p ↦ volume.withDensity
        (if p.val.1 = p.val.2 then gaussianPDF 0 vd else gaussianPDF 0 vo) := by
      funext p; rw [goeEntryMeasure_def]; split_ifs
      · exact gaussianReal_of_var_ne_zero 0 hvd_ne
      · exact gaussianReal_of_var_ne_zero 0 hvo_ne
    have hinst : ∀ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        IsProbabilityMeasure (volume.withDensity
          (if p.val.1 = p.val.2 then gaussianPDF 0 vd else gaussianPDF 0 vo)) := fun p ↦ by
      rw [← congr_fun hfun p]; infer_instance
    have hmeas : ∀ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        Measurable (if p.val.1 = p.val.2 then gaussianPDF 0 vd else gaussianPDF 0 vo) := fun p ↦ by
      split_ifs <;> exact measurable_gaussianPDF _ _
    rw [hfun]
    have h := measure_pi_withDensity_eq
      (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
        if p.val.1 = p.val.2 then gaussianPDF 0 vd else gaussianPDF 0 vo) hmeas
    refine h.trans ?_
    congr 1; funext x; refine Finset.prod_congr rfl fun p _ ↦ ?_; split_ifs <;> rfl
  rw [goeCoordMeasure_def, hgoe_dens]
  have hmp := measurePreserving_upperEquivSymCoord_volume N
  set e := upperEquivSymCoord N
  have hmap_wd :
      (volume.withDensity (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        ∏ p, if p.val.1 = p.val.2 then gaussianPDF 0 vd (x p) else gaussianPDF 0 vo (x p))).map e =
      volume.withDensity (fun c ↦
        ∏ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
          if p.val.1 = p.val.2 then gaussianPDF 0 vd (e.symm c p)
          else gaussianPDF 0 vo (e.symm c p)) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs]
    rw [← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
    have h1 := hmp.lintegral_comp_emb e.measurableEmbedding
      (s.indicator fun c ↦ ∏ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        if p.val.1 = p.val.2 then gaussianPDF 0 vd (e.symm c p) else gaussianPDF 0 vo (e.symm c p))
    rw [← h1]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : e x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx)]
      simp only [MeasurableEquiv.symm_apply_apply]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x ∉ e ⁻¹' s from hx)]
  rw [hmap_wd]
  congr 1; funext c
  have hprod_split :
      (∏ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        if p.val.1 = p.val.2 then gaussianPDF 0 vd (e.symm c p)
        else gaussianPDF 0 vo (e.symm c p)) =
      (∏ i : Fin N, gaussianPDF 0 vd (c.1 i)) *
      (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, gaussianPDF 0 vo (c.2 p)) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1 = p.val.2)
        (Finset.univ.filter fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1 ≠ p.val.2) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : (Finset.univ : Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2}) =
        (Finset.univ.filter fun p ↦ p.val.1 = p.val.2) ∪
        (Finset.univ.filter fun p ↦ p.val.1 ≠ p.val.2) := by
      ext p; simp [em]
    conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_nbij' (fun p ↦ p.val.1) (fun i ↦ ⟨(i, i), le_rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
        (fun p hp ↦ by
          rcases p with ⟨⟨i, j⟩, hij⟩
          have heq : i = j := (Finset.mem_filter.mp hp).2
          subst heq; rfl)
        (fun _ _ ↦ rfl) (fun p hp ↦ ?_)
      have heq : p.val.1 = p.val.2 := (Finset.mem_filter.mp hp).2
      have hval : e.symm c p = c.1 p.val.1 := by
        have hce := congr_arg (fun y ↦ y.1 p.val.1) (e.apply_symm_apply c)
        rw [upperEquivSymCoord_apply] at hce
        have hp_eq : p = ⟨(p.val.1, p.val.1), le_rfl⟩ := by
          rcases p with ⟨⟨i, j⟩, hij⟩; dsimp at heq; subst heq; rfl
        rw [hp_eq]; exact hce
      simp only [heq, ↓reduceIte]
      rw [hval, heq]
    · refine Finset.prod_bij
        (fun p hp ↦ ⟨p.val, lt_of_le_of_ne p.property (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ Subtype.ext
          (congr_arg (fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ q.val) h))
        (fun q _ ↦
          ⟨⟨q.val, q.property.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property.ne⟩, rfl⟩)
        (fun p hp ↦ ?_)
      have hne : p.val.1 ≠ p.val.2 := (Finset.mem_filter.mp hp).2
      have hlt : p.val.1 < p.val.2 := lt_of_le_of_ne p.property hne
      simp only [hne, ↓reduceIte]
      have hval : e.symm c p = c.2 ⟨p.val, hlt⟩ := by
        have hce := congr_arg (fun y ↦ y.2 ⟨p.val, hlt⟩) (e.apply_symm_apply c)
        rw [upperEquivSymCoord_apply] at hce
        exact hce
      rw [hval]
  rw [hprod_split]
  have hvd_val : (vd : ℝ) = 2 / (N : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hvo_val : (vo : ℝ) = 1 / (N : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hd_prod : (∏ i : Fin N, gaussianPDF 0 vd (c.1 i)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (2 / (N : ℝ))))⁻¹ ^ N *
        Real.exp (-(N : ℝ) / 4 * ∑ i : Fin N, (c.1 i) ^ 2)) := by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ (gaussianPDFReal_pos 0 vd (c.1 i) hvd_ne).le)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, hvd_val]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have ho_prod : (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, gaussianPDF 0 vo (c.2 p)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (1 / (N : ℝ))))⁻¹ ^
          Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} *
        Real.exp (-(N : ℝ) / 4 *
          (2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2))) := by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg
      (fun p _ ↦ (gaussianPDFReal_pos 0 vo (c.2 p) hvo_ne).le)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, hvo_val]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    field_simp
    ring
  rw [hd_prod, ho_prod, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [goeMatrixDensityConst_def, trace_sq_realSymOfCoord, mul_add, Real.exp_add]
  ring

/-! ### Real increasing eigenvalues and complexification compatibility -/

/-- The eigenvalues of a real symmetric `N × N` matrix in nondecreasing order
`λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{N-1}`. -/
def realIncreasingEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    Fin N → ℝ :=
  fun i ↦ hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)

/-- Definitional expansion of `ProbabilityTheory.realIncreasingEigenvalues`. -/
theorem realIncreasingEigenvalues_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) :
    realIncreasingEigenvalues A hA =
      fun i ↦ hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) := (rfl)

/-- `realIncreasingEigenvalues A hA` is nondecreasing on `Fin N`. -/
theorem monotone_realIncreasingEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) :
    Monotone (realIncreasingEigenvalues A hA) := fun _ _ hij ↦ by
  rw [realIncreasingEigenvalues_def]
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Real symmetric matrices remain Hermitian after embedding `ℝ → ℂ`. -/
theorem bgg_isHerm_map_ofReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  have h := congr_fun (congr_fun hA i) j
  simpa [Matrix.conjTranspose_apply] using congr_arg Complex.ofReal h

/-- `realIncreasingEigenvalues` coincides with the decreasing-reversed complex eigenvalues
`(A.map Complex.ofReal).IsHermitian.eigenvalues₀`. -/
theorem realIncreasingEigenvalues_eq_complex {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (hAc : (A.map Complex.ofReal).IsHermitian) (i : Fin N) :
    realIncreasingEigenvalues A hA i =
      hAc.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) := by
  rw [realIncreasingEigenvalues_def]
  suffices h : hA.eigenvalues₀ = hAc.eigenvalues₀ by rw [h]
  have hchar : (A.map Complex.ofReal).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (hA.eigenvalues j : ℂ)) := by
    rw [show A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) from rfl,
      Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card (Fin N)) ↦ (hA.eigenvalues₀ j : ℂ))
        Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have heq := hA.roots_charpoly_eq_eigenvalues₀
    have heq' := hA.roots_charpoly_eq_eigenvalues
    have hms : Multiset.map hA.eigenvalues Finset.univ.val =
        Multiset.map hA.eigenvalues₀ Finset.univ.val := by
      have h1 := heq'.symm.trans heq
      simpa using h1
    simpa only [Multiset.map_map, Function.comp_def] using
      congr_arg (Multiset.map Complex.ofReal) hms
  have hsort := hAc.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map,
    show (RCLike.re ∘ fun j ↦ (hA.eigenvalues₀ j : ℂ)) = hA.eigenvalues₀ from
      funext fun _ ↦ rfl] at hsort
  refine List.ofFn_inj.mp ?_
  rw [← hsort, Fin.univ_val_map, Multiset.coe_sort]
  symm
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hA.eigenvalues₀_antitone.sortedGE_ofFn

/-- Conjugating a real symmetric matrix by an orthogonal matrix preserves symmetry. -/
theorem bgg_isHerm_conj_unitary {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup (Fin N) ℝ) :
    (U.val * A * U.valᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp_rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  rw [hA]

/-- Conjugating a real symmetric matrix by an orthogonal matrix preserves its increasing
eigenvalues. -/
theorem realIncreasingEigenvalues_conj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (U : Matrix.unitaryGroup (Fin N) ℝ) :
    realIncreasingEigenvalues (U.val * A * U.valᵀ) (bgg_isHerm_conj_unitary hA U) =
      realIncreasingEigenvalues A hA := by
  have hUtU : U.valᵀ * U.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hchar : (U.val * A * U.valᵀ).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, one_mul]
  have heig : (bgg_isHerm_conj_unitary hA U).eigenvalues₀ = hA.eigenvalues₀ := by
    refine List.ofFn_inj.mp ?_
    rw [← (bgg_isHerm_conj_unitary hA U).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i
  rw [realIncreasingEigenvalues_def, realIncreasingEigenvalues_def, heig]

/-- For nondecreasing `x : Fin N → ℝ`, `realIncreasingEigenvalues (Matrix.diagonal x)` equals
`x`. -/
theorem realIncreasingEigenvalues_diagonal {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x) :
    realIncreasingEigenvalues (Matrix.diagonal x) (Matrix.isHermitian_diagonal x) = x := by
  let μ : Fin (Fintype.card (Fin N)) → ℝ := fun k ↦ x (k.cast (Fintype.card_fin N)).rev
  have hanti : Antitone μ := fun _ _ hab ↦ hx (Fin.rev_le_rev.mpr hab)
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  have hroots : (Matrix.diagonal x).charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hmap : Multiset.map x Finset.univ.val =
        Multiset.map μ (Multiset.map e Finset.univ.val) := by
      rw [Multiset.map_map]; congr 1; ext j
      have hje : ((e j).cast (Fintype.card_fin N)).rev = j := by simp [e]
      simp [μ, hje]
    rw [hmap]
    exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv e))
  have heig : (Matrix.isHermitian_diagonal x).eigenvalues₀ = μ := by
    have hsort := (Matrix.isHermitian_diagonal x).sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Multiset.map_map,
      show (RCLike.re ∘ μ) = μ from funext fun _ ↦ rfl] at hsort
    refine List.ofFn_inj.mp (hsort.symm.trans ?_)
    rw [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  funext i
  rw [realIncreasingEigenvalues_def, heig]
  simp [μ]

/-! ### Adjoint orthogonal action on `SymCoord N` and `GOE` invariance -/

/-- Orthogonal conjugation `c ↦ symCoordOfReal (U * realSymOfCoord c * Uᵀ)` as a continuous
linear endomorphism of `SymCoord N`. -/
def adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ symCoordOfReal (U.val * realSymOfCoord c * U.valᵀ)
      map_add' := fun a b ↦ by
        rw [realSymOfCoord_add, Matrix.mul_add, Matrix.add_mul]
        ext <;> simp [symCoordOfReal_def]
      map_smul' := fun r a ↦ by
        rw [realSymOfCoord_smul, Matrix.mul_smul, Matrix.smul_mul]
        ext <;> simp [symCoordOfReal_def] }

/-- Definitional expansion of `ProbabilityTheory.adSymCLM`. -/
theorem adSymCLM_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    adSymCLM U c = symCoordOfReal (U.val * realSymOfCoord c * U.valᵀ) := (rfl)

/-- Reconstructing the matrix of `adSymCLM U c` yields `U * realSymOfCoord c * Uᵀ`. -/
@[simp] theorem realSymOfCoord_adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    realSymOfCoord (adSymCLM U c) = U.val * realSymOfCoord c * U.valᵀ :=
  realSymOfCoord_symCoordOfReal (bgg_isHerm_conj_unitary (isHermitian_realSymOfCoord c) U)

/-- `adSymCLM` is a group action of `O(N)`. -/
theorem adSymCLM_mul {N : ℕ} (U V : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    adSymCLM (U * V) c = adSymCLM U (adSymCLM V c) := by
  rw [adSymCLM_def, adSymCLM_def, realSymOfCoord_adSymCLM]
  change symCoordOfReal (U.val * V.val * realSymOfCoord c * (U.val * V.val)ᵀ) = _
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- `adSymCLM 1` is the identity. -/
@[simp] theorem adSymCLM_one {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    adSymCLM (1 : Matrix.unitaryGroup (Fin N) ℝ) c = c := by
  rw [adSymCLM_def]
  change symCoordOfReal
    ((1 : Matrix (Fin N) (Fin N) ℝ) * realSymOfCoord c * (1 : Matrix _ _ ℝ)ᵀ) = c
  simp

/-- `adSymCLM U⁻¹` is the two-sided inverse of `adSymCLM U`. -/
@[simp] theorem adSymCLM_inv_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    adSymCLM U⁻¹ (adSymCLM U c) = c := by
  rw [← adSymCLM_mul, inv_mul_cancel, adSymCLM_one]

/-- `adSymCLM U` is the right inverse of `adSymCLM U⁻¹`. -/
@[simp] theorem adSymCLM_apply_inv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    adSymCLM U (adSymCLM U⁻¹ c) = c := by
  rw [← adSymCLM_mul, mul_inv_cancel, adSymCLM_one]

private def scaleSymEquiv (N : ℕ) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ≃ₗ[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) where
  toFun := fun c ↦ (c.1, fun p ↦ Real.sqrt 2 * c.2 p)
  invFun := fun c ↦ (c.1, fun p ↦ (Real.sqrt 2)⁻¹ * c.2 p)
  map_add' := fun a b ↦ Prod.ext rfl (funext fun p ↦ mul_add _ _ _)
  map_smul' := fun r a ↦ Prod.ext rfl (funext fun p ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv := fun c ↦ Prod.ext rfl (funext fun p ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp [hsq])
  right_inv := fun c ↦ Prod.ext rfl (funext fun p ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp [hsq])

/-- Standard product basis of `SymCoord N`. -/
def symCoordBasis (N : ℕ) :
    Module.Basis (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}) ℝ
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  (Pi.basisFun ℝ (Fin N)).prod (Pi.basisFun ℝ {ij : Fin N × Fin N // ij.1 < ij.2})

/-- Definitional expansion of `ProbabilityTheory.symCoordBasis`. -/
theorem symCoordBasis_def (N : ℕ) :
    symCoordBasis N =
      (Pi.basisFun ℝ (Fin N)).prod
        (Pi.basisFun ℝ {ij : Fin N × Fin N // ij.1 < ij.2}) := (rfl)

/-- Coordinates of a vector in `symCoordBasis N`. -/
theorem symCoordBasis_repr_apply {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))
    (α : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}) :
    (symCoordBasis N).repr c α = Sum.elim c.1 c.2 α := by
  cases α with
  | inl i => simp [symCoordBasis]
  | inr p => simp [symCoordBasis]

/-- The Jacobian determinant of orthogonal conjugation on `SymCoord N` has absolute value `1`. -/
theorem abs_det_adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) :
    |(adSymCLM U).det| = 1 := by
  have hUtU : U.valᵀ * U.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let e := scaleSymEquiv N
  let T : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →ₗ[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
    (e : _ →ₗ[ℝ] _) ∘ₗ (adSymCLM U).toLinearMap ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  have hdet_eq : LinearMap.det (adSymCLM U).toLinearMap = LinearMap.det T :=
    (LinearMap.det_conj (adSymCLM U).toLinearMap e).symm
  have hdot_T (a b : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
      (∑ i : Fin N, (T a).1 i * (T b).1 i) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (T a).2 p * (T b).2 p) =
      (∑ i : Fin N, a.1 i * b.1 i) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, a.2 p * b.2 p) := by
    have htr (x y : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
        (∑ i : Fin N, (e x).1 i * (e y).1 i) +
          (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (e x).2 p * (e y).2 p) =
        (realSymOfCoord x * realSymOfCoord y).trace := by
      rw [trace_mul_realSymOfCoord]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (Real.sqrt 2 * x.2 p) * (Real.sqrt 2 * y.2 p) = 2 * (x.2 p * y.2 p)
      calc (Real.sqrt 2 * x.2 p) * (Real.sqrt 2 * y.2 p)
          = (Real.sqrt 2 * Real.sqrt 2) * (x.2 p * y.2 p) := by ring
        _ = 2 * (x.2 p * y.2 p) := by rw [Real.mul_self_sqrt (by positivity)]
    have h1 := htr (adSymCLM U (e.symm a)) (adSymCLM U (e.symm b))
    have h2 := htr (e.symm a) (e.symm b)
    simp only [LinearEquiv.apply_symm_apply] at h2
    change (∑ i : Fin N, (e (adSymCLM U (e.symm a))).1 i * (e (adSymCLM U (e.symm b))).1 i) +
        (∑ p, (e (adSymCLM U (e.symm a))).2 p * (e (adSymCLM U (e.symm b))).2 p) = _
    rw [h1, h2, realSymOfCoord_adSymCLM, realSymOfCoord_adSymCLM]
    calc (U.val * realSymOfCoord (e.symm a) * U.valᵀ *
            (U.val * realSymOfCoord (e.symm b) * U.valᵀ)).trace
        = (U.val * realSymOfCoord (e.symm a) * (U.valᵀ * U.val) *
            realSymOfCoord (e.symm b) * U.valᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U.val * realSymOfCoord (e.symm a) * realSymOfCoord (e.symm b) * U.valᵀ).trace := by
          rw [hUtU, Matrix.mul_one]
      _ = (U.valᵀ * U.val * realSymOfCoord (e.symm a) * realSymOfCoord (e.symm b)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (realSymOfCoord (e.symm a) * realSymOfCoord (e.symm b)).trace := by
          rw [hUtU, one_mul]
  let b := symCoordBasis N
  let M := LinearMap.toMatrix b b T
  have hMtM : Mᵀ * M = 1 := by
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, M, LinearMap.toMatrix_apply, b, symCoordBasis_repr_apply]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hdot_T (symCoordBasis N α) (symCoordBasis N β)]
    cases α with
    | inl i =>
      cases β with
      | inl j =>
        simp [symCoordBasis, Pi.single_apply, eq_comm]
      | inr q =>
        simp [symCoordBasis]
    | inr p =>
      cases β with
      | inl j =>
        simp [symCoordBasis]
      | inr q =>
        simp [symCoordBasis, Pi.single_apply, eq_comm]
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [hMtM, Matrix.det_one]
  have habs : |M.det| = 1 := by
    have := sq_eq_one_iff.mp hsq
    rcases this with h | h <;> simp [h]
  change |LinearMap.det (adSymCLM U).toLinearMap| = 1
  rw [hdet_eq, ← LinearMap.det_toMatrix b T]
  exact habs

/-- Orthogonal conjugation preserves Lebesgue measure on `SymCoord N`. -/
theorem measurePreserving_adSymCLM_volume {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) :
    MeasurePreserving (adSymCLM U) volume volume := by
  refine ⟨(adSymCLM U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (adSymCLM U).continuous.measurable hs]
  have hinj : Set.InjOn (adSymCLM U) (adSymCLM U ⁻¹' s) := fun a _ b _ h ↦ by
    have := congr_arg (adSymCLM U⁻¹) h; simpa using this
  have himg : adSymCLM U '' (adSymCLM U ⁻¹' s) = s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨adSymCLM U⁻¹ y, by simpa using hy, adSymCLM_apply_inv U y⟩
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure (Fin N → ℝ)).prod
      (volume : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)))
    ((adSymCLM U).continuous.measurable hs)
    (fun x _ ↦ (adSymCLM U).hasFDerivAt.hasFDerivWithinAt) hinj (fun _ ↦ 1)
  rw [himg] at hchg
  simp only [abs_det_adSymCLM, ENNReal.ofReal_one, one_mul, setLIntegral_one] at hchg
  exact hchg.symm

/-- `goeCoordMeasure N` is invariant under orthogonal conjugation `adSymCLM U`. -/
theorem measurePreserving_adSymCLM_goe {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℝ) :
    MeasurePreserving (adSymCLM U) (goeCoordMeasure N) (goeCoordMeasure N) := by
  have hUtU : U.valᵀ * U.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  refine ⟨(adSymCLM U).continuous.measurable, ?_⟩
  rw [goeCoordMeasure_eq_withDensity hN]
  ext s hs
  rw [Measure.map_apply (adSymCLM U).continuous.measurable hs,
    withDensity_apply _ ((adSymCLM U).continuous.measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator ((adSymCLM U).continuous.measurable hs), ← lintegral_indicator hs]
  have hmp := measurePreserving_adSymCLM_volume U
  have hemb : MeasurableEmbedding (adSymCLM U) :=
    { injective := fun a b h ↦ by have := congr_arg (adSymCLM U⁻¹) h; simpa using this
      measurable := (adSymCLM U).continuous.measurable
      measurableSet_image' := fun t ht ↦ by
        have : adSymCLM U '' t = adSymCLM U⁻¹ ⁻¹' t := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; simpa using hx
          · intro hy; exact ⟨adSymCLM U⁻¹ y, hy, adSymCLM_apply_inv U y⟩
        rw [this]
        exact (adSymCLM U⁻¹).continuous.measurable ht }
  have h1 := hmp.lintegral_comp_emb hemb
    (s.indicator fun c ↦ ENNReal.ofReal
      (goeMatrixDensityConst N * Real.exp (-(N : ℝ) / 4 * (realSymOfCoord c ^ 2).trace)))
  rw [← h1]
  refine lintegral_congr fun c ↦ ?_
  have htr : (realSymOfCoord (adSymCLM U c) ^ 2).trace = (realSymOfCoord c ^ 2).trace := by
    rw [sq, sq, realSymOfCoord_adSymCLM]
    calc (U.val * realSymOfCoord c * U.valᵀ * (U.val * realSymOfCoord c * U.valᵀ)).trace
        = (U.val * realSymOfCoord c * (U.valᵀ * U.val) * realSymOfCoord c * U.valᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U.val * realSymOfCoord c * realSymOfCoord c * U.valᵀ).trace := by
          rw [hUtU, Matrix.mul_one]
      _ = (U.valᵀ * U.val * realSymOfCoord c * realSymOfCoord c).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (realSymOfCoord c * realSymOfCoord c).trace := by
          rw [hUtU, one_mul]
  by_cases hc : adSymCLM U c ∈ s
  · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (Set.mem_preimage.mpr hc), htr]
  · rw [Set.indicator_of_notMem hc,
      Set.indicator_of_notMem (show c ∉ adSymCLM U ⁻¹' s from hc)]

end ProbabilityTheory
