module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeightedBanach

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Nuclear Operators and Nuclear Trace on Weighted `c₀` Spaces

Foundations (under standard Lean axioms) for nuclear (completely continuous) operators on
ultrametric
weighted `c₀`
Banach spaces `WeightedC0 p I w` over `ℂ_[p]`:
- matrix entries `matrixEntry`, weighted row supremum `rowSup`, and row-decay nuclearity
  `IsNuclear` for continuous linear maps `WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'`;
- two-sided ideal properties (`IsNuclear.comp_right`, `IsNuclear.comp_left`), finite coordinate
  truncations `truncProj`, and compact weight-decay inclusions `weightInclusionCLM`;
- unconditional `nuclearTrace`, ultrametric bound `‖nuclearTrace u‖ ≤ ‖u‖`, cyclicity
  `nuclearTrace (u.comp v) = nuclearTrace (v.comp u)`, and `nuclearTrace_homotopy_eq`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix
open Filter Topology

section NuclearDefs

/-- Matrix entry `(i, j)` of a continuous linear map between weighted `c₀` spaces. -/
def matrixEntry {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) : ℂ_[p] :=
  u (WeightedC0.single j 1) i

/-- Weighted `i`-th row supremum `sup_j ‖u_{i,j}‖ * (w' i / w j)` of a continuous linear map. -/
def rowSup {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) : ℝ :=
  sSup (insert 0 (Set.range fun j : I => ‖matrixEntry u i j‖ * ((w' i).val / (w j).val)))

/-- A continuous linear map between weighted `c₀` spaces is nuclear (completely continuous) if its
weighted row suprema tend to `0` along the cofinite filter. -/
def IsNuclear {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') : Prop :=
  Tendsto (rowSup u) cofinite (nhds 0)

/-- Coordinate truncation projection onto a finite subset `S : Finset I`. -/
def truncProj {p : ℕ} [Fact p.Prime] {I : Type*} {w : I → PosReal} (S : Finset I) :
    WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
  WeightedC0.diagCLM (fun i => @ite _ (i ∈ S) (Classical.propDecidable _) (1 : ℂ_[p]) 0) 1
    zero_le_one fun i => by by_cases h : i ∈ S <;> simp [h]

/-- Nuclear trace `∑' i, u_{i, i}` of an endomorphism of `WeightedC0 p I w`. -/
def nuclearTrace {p : ℕ} [Fact p.Prime] {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) : ℂ_[p] :=
  ∑' i : I, matrixEntry u i i

/-- Principal `S × S` submatrix of an endomorphism `u` on a finite subset `S : Finset I`. -/
def principalMatrix {p : ℕ} [Fact p.Prime] {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (S : Finset I) : Matrix S S ℂ_[p] :=
  fun i j => matrixEntry u i.val j.val

end NuclearDefs

section NuclearBasic

variable {p : ℕ} [Fact p.Prime]

lemma matrixEntry_def {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    matrixEntry u i j = u (WeightedC0.single j 1) i := rfl

lemma nuclearTrace_def {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace u = ∑' i : I, matrixEntry u i i := rfl

@[simp]
lemma principalMatrix_apply {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (S : Finset I) (i j : S) :
    principalMatrix u S i j = matrixEntry u i.val j.val := rfl

lemma weighted_matrixEntry_le_norm {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    ‖matrixEntry u i j‖ * ((w' i).val / (w j).val) ≤ ‖u‖ := by
  have h1 : ‖matrixEntry u i j‖ * (w' i).val ≤ ‖u (WeightedC0.single (w := w) j 1)‖ :=
    WeightedC0.term_le_norm _ i
  have h2 : ‖u (WeightedC0.single (w := w) j 1)‖ ≤
      ‖u‖ * ‖WeightedC0.single (w := w) j 1‖ := u.le_opNorm _
  have h3 : ‖WeightedC0.single (p := p) (w := w) j 1‖ = (w j).val := by
    rw [WeightedC0.norm_single, norm_one, one_mul]
  rw [h3] at h2
  have hle : ‖matrixEntry u i j‖ * (w' i).val ≤ ‖u‖ * (w j).val := h1.trans h2
  rw [mul_div_assoc', div_le_iff₀ (w j).property]
  exact hle

lemma bddAbove_rowSup {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    BddAbove (insert 0
      (Set.range fun j : I => ‖matrixEntry u i j‖ * ((w' i).val / (w j).val))) := by
  refine ⟨‖u‖, ?_⟩
  rintro x (rfl | ⟨j, rfl⟩)
  · exact norm_nonneg u
  · exact weighted_matrixEntry_le_norm u i j

lemma rowSup_nonneg {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    0 ≤ rowSup u i :=
  le_csSup (bddAbove_rowSup u i) (Set.mem_insert 0 _)

lemma rowSup_le_norm {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup u i ≤ ‖u‖ :=
  csSup_le (Set.insert_nonempty 0 _) (by
    rintro x (rfl | ⟨j, rfl⟩)
    · exact norm_nonneg u
    · exact weighted_matrixEntry_le_norm u i j)

lemma weighted_matrixEntry_le_rowSup {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    ‖matrixEntry u i j‖ * ((w' i).val / (w j).val) ≤ rowSup u i :=
  le_csSup (bddAbove_rowSup u i) (Set.mem_insert_of_mem 0 ⟨j, rfl⟩)

lemma rowSup_le_iff {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} {i : J} {C : ℝ} (hC : 0 ≤ C) :
    rowSup u i ≤ C ↔ ∀ j : I, ‖matrixEntry u i j‖ * ((w' i).val / (w j).val) ≤ C := by
  constructor
  · intro h j; exact (weighted_matrixEntry_le_rowSup u i j).trans h
  · intro h
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hC
    · exact h j

lemma norm_matrixEntry_diag_le_rowSup {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (i : I) :
    ‖matrixEntry u i i‖ ≤ rowSup u i := by
  have h := weighted_matrixEntry_le_rowSup u i i
  rwa [div_self (w i).property.ne', mul_one] at h

lemma norm_matrixEntry_diag_le_norm {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (i : I) :
    ‖matrixEntry u i i‖ ≤ ‖u‖ :=
  (norm_matrixEntry_diag_le_rowSup u i).trans (rowSup_le_norm u i)

lemma apply_eq_tsum_matrixEntry {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (f : WeightedC0 p I w) (i : J) :
    u f i = ∑' j : I, matrixEntry u i j * f j := by
  have hs := WeightedC0.hasSum_single f
  have hs_u : HasSum (fun j : I => u (WeightedC0.single (w := w) j (f j))) (u f) :=
    hs.map u.toLinearMap.toAddMonoidHom u.continuous
  have hs_i : HasSum (fun j : I => (u (WeightedC0.single (w := w) j (f j))) i) (u f i) :=
    hs_u.map (WeightedC0.coordCLM (w := w') i).toLinearMap.toAddMonoidHom
      (WeightedC0.coordCLM (w := w') i).continuous
  rw [← hs_i.tsum_eq]
  refine tsum_congr fun j => ?_
  have hsmul : WeightedC0.single (p := p) (w := w) j (f j) =
      f j • WeightedC0.single (w := w) j 1 := by
    rw [← WeightedC0.single_smul, mul_one]
  change (u (WeightedC0.single (w := w) j (f j))) i = matrixEntry u i j * f j
  rw [hsmul, map_smul, WeightedC0.smul_apply, matrixEntry, mul_comm]

lemma summable_matrixEntry_mul {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (f : WeightedC0 p I w) (i : J) :
    Summable fun j : I => matrixEntry u i j * f j := by
  have hs := WeightedC0.hasSum_single f
  have hs_u := hs.map u.toLinearMap.toAddMonoidHom u.continuous
  have hs_i := hs_u.map (WeightedC0.coordCLM (w := w') i).toLinearMap.toAddMonoidHom
    (WeightedC0.coordCLM (w := w') i).continuous
  refine hs_i.summable.congr fun j => ?_
  change (u (WeightedC0.single (w := w) j (f j))) i = matrixEntry u i j * f j
  have hsmul : WeightedC0.single (p := p) (w := w) j (f j) =
      f j • WeightedC0.single (w := w) j 1 := by
    rw [← WeightedC0.single_smul, mul_one]
  rw [hsmul, map_smul, WeightedC0.smul_apply, matrixEntry, mul_comm]

lemma matrixEntry_comp {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal}
    (u : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w'')
    (v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : K) (k : I) :
    matrixEntry (u.comp v) i k = ∑' j : J, matrixEntry u i j * matrixEntry v j k := by
  change u (v (WeightedC0.single k 1)) i = _
  rw [apply_eq_tsum_matrixEntry]
  rfl

lemma norm_apply_coord_mul_le_rowSup {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (f : WeightedC0 p I w) (i : J) :
    ‖u f i‖ * (w' i).val ≤ rowSup u i * ‖f‖ := by
  rw [apply_eq_tsum_matrixEntry]
  have hbd : ‖∑' j : I, matrixEntry u i j * f j‖ ≤ rowSup u i * ‖f‖ / (w' i).val := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (rowSup_nonneg u i) (norm_nonneg f)) (w' i).property.le) fun j => ?_
    rw [norm_mul, le_div_iff₀ (w' i).property]
    have h1 := weighted_matrixEntry_le_rowSup u i j
    have h2 := WeightedC0.term_le_norm f j
    calc
      ‖matrixEntry u i j‖ * ‖f j‖ * (w' i).val
          = (‖matrixEntry u i j‖ * ((w' i).val / (w j).val)) * (‖f j‖ * (w j).val) := by
            field_simp [(w j).property.ne']
      _ ≤ rowSup u i * ‖f‖ := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (w j).property.le)
            (rowSup_nonneg u i)
  exact (le_div_iff₀ (w' i).property).mp hbd

lemma norm_le_of_forall_rowSup_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : J, rowSup u i ≤ C) : ‖u‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound u hC fun f => ?_
  refine (WeightedC0.norm_le_iff (mul_nonneg hC (norm_nonneg f))).mpr fun i => ?_
  exact (norm_apply_coord_mul_le_rowSup u f i).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg f))

@[simp]
lemma truncProj_apply {I : Type*} {w : I → PosReal} (S : Finset I)
    (f : WeightedC0 p I w) (i : I) :
    (truncProj S f) i = @ite _ (i ∈ S) (Classical.propDecidable _) (f i) 0 := by
  change (@ite _ (i ∈ S) (Classical.propDecidable _) (1 : ℂ_[p]) 0) * f i = _
  by_cases h : i ∈ S <;> simp [h]

lemma norm_truncProj_le_one {I : Type*} {w : I → PosReal} (S : Finset I) :
    ‖truncProj (p := p) (w := w) S‖ ≤ 1 :=
  WeightedC0.norm_diagCLM_le _ 1 zero_le_one _

@[simp]
lemma matrixEntry_truncProj_comp {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    matrixEntry ((truncProj S).comp u) i j =
      @ite _ (i ∈ S) (Classical.propDecidable _) (matrixEntry u i j) 0 := by
  simp only [matrixEntry, ContinuousLinearMap.comp_apply, truncProj_apply]

lemma rowSup_truncProj_comp {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup ((truncProj S).comp u) i =
      @ite _ (i ∈ S) (Classical.propDecidable _) (rowSup u i) 0 := by
  by_cases hi : i ∈ S
  · simp only [rowSup, matrixEntry_truncProj_comp, hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
    refine le_antisymm ?_ (rowSup_nonneg _ i)
    refine (rowSup_le_iff le_rfl).mpr fun j => ?_
    simp [matrixEntry_truncProj_comp, hi]

lemma norm_sub_truncProj_comp_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i : J, i ∉ S → rowSup u i ≤ ε) :
    ‖u - (truncProj S).comp u‖ ≤ ε := by
  refine norm_le_of_forall_rowSup_le hε fun i => (rowSup_le_iff hε).mpr fun j => ?_
  have hent : matrixEntry (u - (truncProj S).comp u) i j =
      @ite _ (i ∈ S) (Classical.propDecidable _) 0 (matrixEntry u i j) := by
    change u (WeightedC0.single j 1) i - ((truncProj S) (u (WeightedC0.single j 1))) i = _
    rw [truncProj_apply]
    by_cases hi : i ∈ S <;> simp [hi, matrixEntry]
  rw [hent]
  by_cases hi : i ∈ S
  · simp [hi, hε]
  · simp only [hi, ↓reduceIte]
    exact (weighted_matrixEntry_le_rowSup u i j).trans (h i hi)

lemma rowSup_zero {I J : Type*} {w : I → PosReal} {w' : J → PosReal} (i : J) :
    rowSup (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') i = 0 := by
  refine le_antisymm ((rowSup_le_iff le_rfl).mpr fun j => ?_) (rowSup_nonneg _ i)
  simp [matrixEntry]

lemma rowSup_add_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup (u + v) i ≤ max (rowSup u i) (rowSup v i) := by
  refine (rowSup_le_iff (le_max_of_le_left (rowSup_nonneg u i))).mpr fun j => ?_
  have hent : matrixEntry (u + v) i j = matrixEntry u i j + matrixEntry v i j := rfl
  rw [hent]
  have hna := PadicComplex.isNonarchimedean p (matrixEntry u i j) (matrixEntry v i j)
  have hpos : 0 ≤ (w' i).val / (w j).val := div_nonneg (w' i).property.le (w j).property.le
  calc
    ‖matrixEntry u i j + matrixEntry v i j‖ * ((w' i).val / (w j).val)
        ≤ max ‖matrixEntry u i j‖ ‖matrixEntry v i j‖ * ((w' i).val / (w j).val) :=
          mul_le_mul_of_nonneg_right hna hpos
    _ = max (‖matrixEntry u i j‖ * ((w' i).val / (w j).val))
            (‖matrixEntry v i j‖ * ((w' i).val / (w j).val)) := max_mul_of_nonneg _ _ hpos
    _ ≤ max (rowSup u i) (rowSup v i) :=
          max_le_max (weighted_matrixEntry_le_rowSup u i j)
            (weighted_matrixEntry_le_rowSup v i j)

lemma rowSup_smul {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (c : ℂ_[p]) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup (c • u) i = ‖c‖ * rowSup u i := by
  refine le_antisymm ?_ ?_
  · refine (rowSup_le_iff (mul_nonneg (norm_nonneg c) (rowSup_nonneg u i))).mpr fun j => ?_
    have hent : matrixEntry (c • u) i j = c * matrixEntry u i j := rfl
    rw [hent, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_matrixEntry_le_rowSup u i j) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, rowSup_nonneg]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine (rowSup_le_iff (div_nonneg (rowSup_nonneg _ i) hcpos.le)).mpr fun j => ?_
      rw [le_div_iff₀' hcpos]
      have h := weighted_matrixEntry_le_rowSup (c • u) i j
      have hent : matrixEntry (c • u) i j = c * matrixEntry u i j := rfl
      rw [hent, norm_mul, mul_assoc] at h
      exact h

lemma rowSup_neg {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup (-u) i = rowSup u i := by
  have h := rowSup_smul (-1 : ℂ_[p]) u i
  simpa using h

lemma rowSup_comp_le_right {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal}
    (u : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w'')
    (v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : K) :
    rowSup (u.comp v) i ≤ rowSup u i * ‖v‖ := by
  refine (rowSup_le_iff (mul_nonneg (rowSup_nonneg u i) (norm_nonneg v))).mpr fun k => ?_
  have h1 := norm_apply_coord_mul_le_rowSup u (v (WeightedC0.single (w := w) k 1)) i
  have h2 : ‖v (WeightedC0.single (w := w) k 1)‖ ≤ ‖v‖ * (w k).val := by
    calc ‖v (WeightedC0.single (w := w) k 1)‖
        ≤ ‖v‖ * ‖WeightedC0.single (p := p) (w := w) k 1‖ := v.le_opNorm _
      _ = ‖v‖ * (w k).val := by rw [WeightedC0.norm_single, norm_one, one_mul]
  have hle : ‖matrixEntry (u.comp v) i k‖ * (w'' i).val ≤ rowSup u i * (‖v‖ * (w k).val) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (rowSup_nonneg u i))
  rw [mul_div_assoc', div_le_iff₀ (w k).property]
  exact hle.trans_eq (by ring)

lemma IsNuclear.of_tendsto_row_bound {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} {b : J → ℝ}
    (hb_nn : ∀ i, 0 ≤ b i)
    (hb : ∀ i j, ‖matrixEntry u i j‖ * ((w' i).val / (w j).val) ≤ b i)
    (ht : Tendsto b cofinite (nhds 0)) : IsNuclear u :=
  squeeze_zero (rowSup_nonneg u) (fun i => (rowSup_le_iff (hb_nn i)).mpr (hb i)) ht

lemma IsNuclear.zero {I J : Type*} {w : I → PosReal} {w' : J → PosReal} :
    IsNuclear (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') := by
  change Tendsto (rowSup 0) cofinite (nhds 0)
  have heq : rowSup (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') = fun _ => 0 :=
    funext rowSup_zero
  rw [heq]
  exact tendsto_const_nhds

lemma IsNuclear.add {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) (hv : IsNuclear v) :
    IsNuclear (u + v) := by
  refine squeeze_zero (rowSup_nonneg _) (fun i =>
    (rowSup_add_le u v i).trans (max_le (le_add_of_nonneg_right (rowSup_nonneg v i))
      (le_add_of_nonneg_left (rowSup_nonneg u i)))) ?_
  simpa only [add_zero] using Filter.Tendsto.add hu hv

lemma IsNuclear.smul {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (c : ℂ_[p]) {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) :
    IsNuclear (c • u) := by
  change Tendsto (rowSup (c • u)) cofinite (nhds 0)
  have heq : rowSup (c • u) = fun i => ‖c‖ * rowSup u i := funext (rowSup_smul c u)
  rw [heq]
  simpa only [mul_zero] using hu.const_mul ‖c‖

lemma IsNuclear.neg {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) :
    IsNuclear (-u) := by
  change Tendsto (rowSup (-u)) cofinite (nhds 0)
  have heq : rowSup (-u) = rowSup u := funext (rowSup_neg u)
  rw [heq]
  exact hu

lemma IsNuclear.sub {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) (hv : IsNuclear v) :
    IsNuclear (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

lemma IsNuclear.of_truncProj_comp {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') :
    IsNuclear ((truncProj S).comp u) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
  have hni : i ∉ S := hi
  rw [rowSup_truncProj_comp, ite_eq_right hni]

lemma IsNuclear.of_finite {I J : Type*} [Finite J] {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') : IsNuclear u := by
  change Tendsto (rowSup u) cofinite (nhds 0)
  have hbot : (cofinite : Filter J) = ⊥ := Filter.cofinite_eq_bot_iff.mpr inferInstance
  rw [hbot]
  exact tendsto_bot

lemma IsNuclear.comp_right {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal} {u : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w''}
    (hu : IsNuclear u) (v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') :
    IsNuclear (u.comp v) :=
  squeeze_zero (rowSup_nonneg _) (rowSup_comp_le_right u v)
    (by simpa only [zero_mul] using hu.mul_const ‖v‖)

lemma IsNuclear.comp_left {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal} (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w'')
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) :
    IsNuclear (v.comp u) := by
  classical
  rw [IsNuclear, Metric.tendsto_nhds]
  intro ε hε
  have hv1 : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
  let δ : ℝ := ε / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hF_fin : { j : J | δ ≤ rowSup u j }.Finite := by
    have hcompl : { j : J | δ ≤ rowSup u j } = { j : J | rowSup u j < δ }ᶜ := by
      ext j; simp [not_lt]
    rw [hcompl]; exact hu (Iio_mem_nhds hδ)
  let F : Finset J := hF_fin.toFinset
  have hS_each : ∀ j ∈ F,
      { i : K | ε / 2 ≤
        ‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val) * (‖u‖ + 1) }.Finite := by
    intro j _
    have hpos : 0 < (ε / 2) * (w' j).val / (‖u‖ + 1) :=
      div_pos (mul_pos (half_pos hε) (w' j).property) (by linarith [norm_nonneg u])
    refine (WeightedC0.finite_ge_of_tendsto_zero (v (WeightedC0.single (w := w') j 1)) hpos).subset
      ?_
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [div_le_iff₀ (by linarith [norm_nonneg u] : 0 < ‖u‖ + 1)]
    have hmul := mul_le_mul_of_nonneg_right hi (w' j).property.le
    calc
      ε / 2 * (w' j).val ≤
          ‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val) * (‖u‖ + 1) * (w' j).val := hmul
      _ = ‖(v (WeightedC0.single (w := w') j 1)) i‖ * (w'' i).val * (‖u‖ + 1) := by
            rw [matrixEntry]; field_simp [(w' j).property.ne']
  let S : Set K := ⋃ j ∈ F,
    { i : K | ε / 2 ≤ ‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val) * (‖u‖ + 1) }
  have hS_fin : S.Finite := F.finite_toSet.biUnion hS_each
  filter_upwards [hS_fin.compl_mem_cofinite] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rowSup_nonneg _ i)]
  have hle : rowSup (v.comp u) i ≤ ε / 2 := by
    refine (rowSup_le_iff (half_pos hε).le).mpr fun k => ?_
    rw [matrixEntry_comp, mul_div_assoc', div_le_iff₀ (w k).property]
    have htsum : ‖∑' j : J, matrixEntry v i j * matrixEntry u j k‖ ≤
        (ε / 2) * (w k).val / (w'' i).val := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (div_nonneg (mul_nonneg (half_pos hε).le (w k).property.le) (w'' i).property.le) fun j => ?_
      rw [norm_mul, le_div_iff₀ (w'' i).property]
      have hrew : ‖matrixEntry v i j‖ * ‖matrixEntry u j k‖ * (w'' i).val =
          (‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val)) *
            (‖matrixEntry u j k‖ * ((w' j).val / (w k).val)) * (w k).val := by
        field_simp [(w' j).property.ne', (w k).property.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (w k).property.le
      by_cases hj : j ∈ F
      · have hnot : ¬ (ε / 2 ≤
            ‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val) * (‖u‖ + 1)) := by
          intro hge; exact hi (Set.mem_biUnion hj hge)
        have hlt := lt_of_not_ge hnot
        have hu1 : ‖matrixEntry u j k‖ * ((w' j).val / (w k).val) ≤ ‖u‖ + 1 :=
          (weighted_matrixEntry_le_norm u j k).trans (by linarith)
        calc
          (‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val)) *
              (‖matrixEntry u j k‖ * ((w' j).val / (w k).val))
              ≤ (‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val)) * (‖u‖ + 1) :=
                mul_le_mul_of_nonneg_left hu1 (mul_nonneg (norm_nonneg _)
                  (div_nonneg (w'' i).property.le (w' j).property.le))
          _ ≤ ε / 2 := hlt.le
      · have hlt : rowSup u j < δ :=
          lt_of_not_ge fun hge => hj (hF_fin.mem_toFinset.mpr hge)
        have hv_le : ‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val) ≤ ‖v‖ + 1 :=
          (weighted_matrixEntry_le_norm v i j).trans (by linarith)
        have hu_le : ‖matrixEntry u j k‖ * ((w' j).val / (w k).val) ≤ δ :=
          (weighted_matrixEntry_le_rowSup u j k).trans hlt.le
        calc
          (‖matrixEntry v i j‖ * ((w'' i).val / (w' j).val)) *
              (‖matrixEntry u j k‖ * ((w' j).val / (w k).val))
              ≤ (‖v‖ + 1) * δ :=
                mul_le_mul hv_le hu_le (mul_nonneg (norm_nonneg _)
                  (div_nonneg (w' j).property.le (w k).property.le)) hv1.le
          _ = ε / 2 := by simp only [δ]; field_simp [hv1.ne']
    exact (le_div_iff₀ (w'' i).property).mp htsum
  exact hle.trans_lt (half_lt_self hε)

lemma IsNuclear.pow {I : Type*} {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {k : ℕ} (hk : 1 ≤ k) : IsNuclear (u ^ k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ']
    exact hu.comp_right (u ^ k)

/-- Existence of a finite coordinate set outside which `rowSup u i ≤ δ`. -/
lemma IsNuclear.exists_finset_rowSup_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset J, ∀ i : J, i ∉ F → rowSup u i ≤ δ := by
  classical
  have hfin : { i : J | δ ≤ rowSup u i }.Finite := by
    have hcompl : { i : J | δ ≤ rowSup u i } = { i : J | rowSup u i < δ }ᶜ := by
      ext i; simp [not_lt]
    rw [hcompl]; exact hu (Iio_mem_nhds hδ)
  refine ⟨hfin.toFinset, fun i hi => ?_⟩
  exact (lt_of_not_ge fun hge => hi (hfin.mem_toFinset.mpr hge)).le

/-- Weight-decay inclusion `WeightedC0 p I w₂ →L WeightedC0 p I w₁` when
`w₁ i / w₂ i → 0`. -/
def weightInclusionCLM {I : Type*} {w₁ w₂ : I → PosReal} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i : I, (w₁ i).val ≤ C * (w₂ i).val) :
    WeightedC0 p I w₂ →L[ℂ_[p]] WeightedC0 p I w₁ :=
  let L : WeightedC0 p I w₂ →ₗ[ℂ_[p]] WeightedC0 p I w₁ :=
    { toFun := fun f =>
        { toFun := f.toFun
          tendsto_zero := by
            have ht : Tendsto (fun i : I => C * (‖f.toFun i‖ * (w₂ i).val)) cofinite (nhds 0) := by
              simpa only [mul_zero] using f.tendsto_zero.const_mul C
            refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (w₁ i).property.le)
                (fun i => ?_) ht
            calc
              ‖f.toFun i‖ * (w₁ i).val ≤ ‖f.toFun i‖ * (C * (w₂ i).val) :=
                mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
              _ = C * (‖f.toFun i‖ * (w₂ i).val) := by ring }
      map_add' := fun _ _ => WeightedC0.ext fun _ => rfl
      map_smul' := fun _ _ => WeightedC0.ext fun _ => rfl }
  L.mkContinuous C fun f =>
    (WeightedC0.norm_le_iff (mul_nonneg hC (norm_nonneg f))).mpr fun i => by
      change ‖f i‖ * (w₁ i).val ≤ C * ‖f‖
      calc
        ‖f i‖ * (w₁ i).val ≤ ‖f i‖ * (C * (w₂ i).val) :=
          mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
        _ = C * (‖f i‖ * (w₂ i).val) := by ring
        _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (WeightedC0.term_le_norm f i) hC

@[simp]
lemma weightInclusionCLM_apply {I : Type*} {w₁ w₂ : I → PosReal} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i : I, (w₁ i).val ≤ C * (w₂ i).val) (f : WeightedC0 p I w₂) (i : I) :
    weightInclusionCLM hC hle f i = f i := rfl

lemma isNuclear_weightInclusionCLM {I : Type*} {w₁ w₂ : I → PosReal} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i : I, (w₁ i).val ≤ C * (w₂ i).val)
    (ht : Tendsto (fun i : I => (w₁ i).val / (w₂ i).val) cofinite (nhds 0)) :
    IsNuclear (weightInclusionCLM (p := p) hC hle) := by
  refine IsNuclear.of_tendsto_row_bound (fun i => div_nonneg (w₁ i).property.le
      (w₂ i).property.le) ?_ ht
  intro i j
  rw [matrixEntry, weightInclusionCLM_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [WeightedC0.single_apply_ne h, norm_zero, zero_mul]
    exact div_nonneg (w₁ i).property.le (w₂ i).property.le

end NuclearBasic

section NuclearTrace

variable {p : ℕ} [Fact p.Prime]

lemma IsNuclear.summable_diag {I : Type*} {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) :
    Summable fun i : I => matrixEntry u i i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_matrixEntry_diag_le_rowSup u) hu

@[simp]
lemma nuclearTrace_zero {I : Type*} {w : I → PosReal} :
    nuclearTrace (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) = 0 := by
  simp [nuclearTrace, matrixEntry]

lemma nuclearTrace_add {I : Type*} {w : I → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (hv : IsNuclear v) :
    nuclearTrace (u + v) = nuclearTrace u + nuclearTrace v :=
  hu.summable_diag.tsum_add hv.summable_diag

lemma nuclearTrace_smul {I : Type*} {w : I → PosReal}
    (c : ℂ_[p]) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace (c • u) = c * nuclearTrace u := by
  simp only [nuclearTrace, matrixEntry, FunLike.coe_smul, Pi.smul_apply,
    WeightedC0.smul_apply, tsum_mul_left]

lemma nuclearTrace_sub {I : Type*} {w : I → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (hv : IsNuclear v) :
    nuclearTrace (u - v) = nuclearTrace u - nuclearTrace v :=
  hu.summable_diag.tsum_sub hv.summable_diag

/-- Ultrametric trace norm bound: `‖nuclearTrace u‖ ≤ ‖u‖` for every endomorphism `u`. -/
lemma norm_nuclearTrace_le {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    ‖nuclearTrace u‖ ≤ ‖u‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg u)
    (norm_matrixEntry_diag_le_norm u)

lemma nuclearTrace_truncProj_comp {I : Type*} {w : I → PosReal} (S : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace ((truncProj S).comp u) = Matrix.trace (principalMatrix u S) := by
  rw [nuclearTrace, Matrix.trace]
  have hsupp : ∀ i : I, i ∉ S → matrixEntry ((truncProj S).comp u) i i = 0 := fun i hi => by
    rw [matrixEntry_truncProj_comp, ite_eq_right hi]
  rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrixEntry_truncProj_comp, ite_eq_left i.property]
  rfl

/-- Matrix entries of powers of `truncProj S ∘ u` agree with powers of `principalMatrix u S`
on `S × S` and vanish for rows outside `S`. -/
lemma matrixEntry_truncProj_comp_pow {I : Type*} [DecidableEq I] {w : I → PosReal} (S : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : I, i ∉ S → ∀ j : I, matrixEntry (((truncProj S).comp u) ^ k) i j = 0) ∧
      (∀ (i j : S), matrixEntry (((truncProj S).comp u) ^ k) i.val j.val =
        ((principalMatrix u S) ^ k) i j) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one, pow_one]
      refine ⟨fun i hi j => by rw [matrixEntry_truncProj_comp, ite_eq_right hi], fun i j => ?_⟩
      rw [matrixEntry_truncProj_comp, ite_eq_left i.property]; rfl
    | succ m =>
      obtain ⟨hzero, hmat⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hpow : ((truncProj S).comp u) ^ (m + 2) =
          ((truncProj S).comp u).comp (((truncProj S).comp u) ^ (m + 1)) := by
        rw [pow_succ']; rfl
      refine ⟨fun i hi j => ?_, fun i j => ?_⟩
      · rw [hpow, matrixEntry_comp]
        have h0 : ∀ r : I, matrixEntry ((truncProj S).comp u) i r *
            matrixEntry (((truncProj S).comp u) ^ (m + 1)) r j = 0 := fun r => by
          rw [matrixEntry_truncProj_comp, ite_eq_right hi, zero_mul]
        simp_rw [h0]
        exact tsum_zero
      · rw [hpow, matrixEntry_comp, pow_succ' (principalMatrix u S), Matrix.mul_apply]
        have hsupp : ∀ r : I, r ∉ S →
            matrixEntry ((truncProj S).comp u) i.val r *
              matrixEntry (((truncProj S).comp u) ^ (m + 1)) r j.val = 0 := fun r hr => by
          rw [hzero r hr j.val, mul_zero]
        rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [matrixEntry_truncProj_comp, ite_eq_left i.property, hmat r j]
        rfl

lemma nuclearTrace_truncProj_comp_pow {I : Type*} [DecidableEq I] {w : I → PosReal} (S : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (((truncProj S).comp u) ^ k) = Matrix.trace ((principalMatrix u S) ^ k) := by
  obtain ⟨hzero, hmat⟩ := matrixEntry_truncProj_comp_pow S u k hk
  rw [nuclearTrace, Matrix.trace]
  rw [tsum_eq_sum (fun i hi => hzero i hi i), ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => hmat i i

private lemma summable_nuclearTrace_prod {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p I w) :
    Summable fun q : J × I => matrixEntry u q.1 q.2 * matrixEntry v q.2 q.1 := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hv1 : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε hv1
  have hF_fin : { i : J | δ ≤ rowSup u i }.Finite := by
    have hcompl : { i : J | δ ≤ rowSup u i } = { i : J | rowSup u i < δ }ᶜ := by
      ext i; simp [not_lt]
    rw [hcompl]; exact hu (Iio_mem_nhds hδ)
  let F : Finset J := hF_fin.toFinset
  have hS_each : ∀ i ∈ F,
      { j : I | ε ≤ ‖matrixEntry u i j * matrixEntry v j i‖ }.Finite := by
    intro i _
    have hpos : 0 < ε * (w' i).val / (‖u‖ + 1) :=
      div_pos (mul_pos hε (w' i).property) (by linarith [norm_nonneg u])
    refine (WeightedC0.finite_ge_of_tendsto_zero
      (v (WeightedC0.single (w := w') i 1)) hpos).subset ?_
    intro j hj
    simp only [Set.mem_ofPred_eq, norm_mul] at hj ⊢
    rw [div_le_iff₀ (by linarith [norm_nonneg u] : 0 < ‖u‖ + 1)]
    have hrew : ‖matrixEntry u i j‖ * ‖matrixEntry v j i‖ * (w' i).val =
        (‖matrixEntry u i j‖ * ((w' i).val / (w j).val)) *
          (‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).val) := by
      have hv_ent : matrixEntry v j i = (v (WeightedC0.single (w := w') i 1)) j := rfl
      rw [hv_ent]
      field_simp [(w j).property.ne']
    calc
      ε * (w' i).val ≤ ‖matrixEntry u i j‖ * ‖matrixEntry v j i‖ * (w' i).val :=
        mul_le_mul_of_nonneg_right hj (w' i).property.le
      _ = (‖matrixEntry u i j‖ * ((w' i).val / (w j).val)) *
            (‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).val) := hrew
      _ ≤ (‖u‖ + 1) * (‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).val) :=
            mul_le_mul_of_nonneg_right ((weighted_matrixEntry_le_norm u i j).trans (by linarith))
              (mul_nonneg (norm_nonneg _) (w j).property.le)
      _ = ‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).val * (‖u‖ + 1) := mul_comm _ _
  let B : Set (J × I) := ⋃ i ∈ F,
    ({i} : Set J) ×ˢ { j : I | ε ≤ ‖matrixEntry u i j * matrixEntry v j i‖ }
  have hB_fin : B.Finite :=
    F.finite_toSet.biUnion fun i hi => (Set.finite_singleton i).prod (hS_each i hi)
  filter_upwards [hB_fin.compl_mem_cofinite] with q hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_cases hi : q.1 ∈ F
  · refine lt_of_not_ge fun hge => hq (Set.mem_biUnion hi ⟨rfl, hge⟩)
  · have hlt : rowSup u q.1 < δ :=
      lt_of_not_ge fun hge => hi (hF_fin.mem_toFinset.mpr hge)
    have hrew : ‖matrixEntry u q.1 q.2 * matrixEntry v q.2 q.1‖ =
        (‖matrixEntry u q.1 q.2‖ * ((w' q.1).val / (w q.2).val)) *
        (‖matrixEntry v q.2 q.1‖ * ((w q.2).val / (w' q.1).val)) := by
      rw [norm_mul]; field_simp [(w q.2).property.ne', (w' q.1).property.ne']
    rw [hrew]
    calc
      (‖matrixEntry u q.1 q.2‖ * ((w' q.1).val / (w q.2).val)) *
          (‖matrixEntry v q.2 q.1‖ * ((w q.2).val / (w' q.1).val))
          ≤ rowSup u q.1 * (‖v‖ + 1) :=
            mul_le_mul (weighted_matrixEntry_le_rowSup u q.1 q.2)
              ((weighted_matrixEntry_le_norm v q.2 q.1).trans (by linarith))
              (mul_nonneg (norm_nonneg _) (div_nonneg (w q.2).property.le (w' q.1).property.le))
              (rowSup_nonneg u q.1)
      _ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_right hlt hv1
      _ = ε := div_mul_cancel₀ ε hv1.ne'

/-- Cyclicity of nuclear trace across distinct weighted `c₀` spaces:
`nuclearTrace (u.comp v) = nuclearTrace (v.comp u)` whenever `u` is nuclear. -/
theorem nuclearTrace_comp_comm {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace (u.comp v) = nuclearTrace (v.comp u) := by
  let F : J → I → ℂ_[p] := fun j i => matrixEntry u j i * matrixEntry v i j
  have hf : Summable (Function.uncurry F) := summable_nuclearTrace_prod hu v
  have h1 : ∀ j : J, Summable (F j) := fun j =>
    hf.comp_injective (i := fun i : I => (j, i)) fun _ _ h => (Prod.mk.inj h).2
  have h2 : ∀ i : I, Summable (fun j : J => F j i) := fun i =>
    hf.comp_injective (i := fun j : J => (j, i)) fun _ _ h => (Prod.mk.inj h).1
  have hL : nuclearTrace (u.comp v) = ∑' j : J, ∑' i : I, F j i := by
    rw [nuclearTrace_def]
    congr 1; funext j
    exact matrixEntry_comp u v j j
  have hR : nuclearTrace (v.comp u) = ∑' i : I, ∑' j : J, F j i := by
    rw [nuclearTrace_def]
    congr 1; funext i
    rw [matrixEntry_comp v u i i]
    congr 1; funext j
    exact mul_comm _ _
  exact hL.trans ((Summable.tsum_comm' hf h1 h2).symm.trans hR.symm)

/-- Homotopy alternating-trace formula on a bounded chain complex of weighted `c₀` spaces indexed
by `ℕ`, with cohomology concentrated in top degree `M + 1` via a contracting homotopy `s` and
projection `π`. -/
theorem nuclearTrace_homotopy_eq {M : ℕ}
    {I : ℕ → Type*} {w : ∀ r : ℕ, I r → PosReal}
    (d : ∀ r : ℕ, WeightedC0 p (I r) (w r) →L[ℂ_[p]] WeightedC0 p (I (r + 1)) (w (r + 1)))
    (s : ∀ r : ℕ, WeightedC0 p (I (r + 1)) (w (r + 1)) →L[ℂ_[p]] WeightedC0 p (I r) (w r))
    (π : WeightedC0 p (I (M + 1)) (w (M + 1)) →L[ℂ_[p]] WeightedC0 p (I (M + 1)) (w (M + 1)))
    (u : ∀ r : ℕ, WeightedC0 p (I r) (w r) →L[ℂ_[p]] WeightedC0 p (I r) (w r))
    (hu : ∀ r ≤ M + 1, IsNuclear (u r))
    (hcomm : ∀ r ≤ M, (u (r + 1)).comp (d r) = (d r).comp (u r))
    (h0 : (s 0).comp (d 0) = ContinuousLinearMap.id ℂ_[p] _)
    (hmid : ∀ r < M,
      (d r).comp (s r) + (s (r + 1)).comp (d (r + 1)) = ContinuousLinearMap.id ℂ_[p] _)
    (htop : (d M).comp (s M) = ContinuousLinearMap.id ℂ_[p] _ - π) :
    ∑ r ∈ Finset.range (M + 2), (-1 : ℂ_[p]) ^ r * nuclearTrace (u r) =
      (-1 : ℂ_[p]) ^ (M + 1) * nuclearTrace (π.comp (u (M + 1))) := by
  let t : ℕ → ℂ_[p] := fun r => nuclearTrace (((s r).comp (d r)).comp (u r))
  have ht_shift : ∀ r ≤ M,
      nuclearTrace (((d r).comp (s r)).comp (u (r + 1))) = t r := by
    intro r hr
    have h1 : ((d r).comp (s r)).comp (u (r + 1)) = (d r).comp ((s r).comp (u (r + 1))) := rfl
    rw [h1, ← nuclearTrace_comp_comm ((hu (r + 1) (Nat.succ_le_succ hr)).comp_left (s r)) (d r)]
    have h2 : ((s r).comp (u (r + 1))).comp (d r) = (s r).comp ((u (r + 1)).comp (d r)) := rfl
    rw [h2, hcomm r hr]
    rfl
  have htr0 : nuclearTrace (u 0) = t 0 := by
    have hcomp : u 0 = ((s 0).comp (d 0)).comp (u 0) := by
      rw [h0, ContinuousLinearMap.id_comp]
    rw [hcomp]
  have htr_mid : ∀ r < M, nuclearTrace (u (r + 1)) = t r + t (r + 1) := by
    intro r hr
    have hid := hmid r hr
    have hcomp : u (r + 1) =
        ((d r).comp (s r)).comp (u (r + 1)) +
        ((s (r + 1)).comp (d (r + 1))).comp (u (r + 1)) := by
      have := congrArg (fun f => f.comp (u (r + 1))) hid
      simpa only [ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp] using this.symm
    have hu' : IsNuclear (u (r + 1)) := hu (r + 1) (Nat.succ_le_succ hr.le)
    rw [hcomp, nuclearTrace_add (hu'.comp_left _) (hu'.comp_left _), ht_shift r hr.le]
  have htr_top : nuclearTrace (u (M + 1)) = t M + nuclearTrace (π.comp (u (M + 1))) := by
    have hcomp : u (M + 1) =
        ((d M).comp (s M)).comp (u (M + 1)) + π.comp (u (M + 1)) := by
      have := congrArg (fun f => f.comp (u (M + 1))) htop
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] at this
      rw [this, sub_add_cancel]
    have hu' : IsNuclear (u (M + 1)) := hu (M + 1) le_rfl
    conv_lhs => rw [hcomp]
    rw [nuclearTrace_add (hu'.comp_left _) (hu'.comp_left _), ht_shift M le_rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', htr_top, htr0]
  have hsum_mid :
      (∑ r ∈ Finset.range M, (-1 : ℂ_[p]) ^ (r + 1) * nuclearTrace (u (r + 1))) =
      ∑ r ∈ Finset.range M,
        ((-1 : ℂ_[p]) ^ (r + 1) * t r + (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [htr_mid r (Finset.mem_range.mp hr), mul_add]
  rw [hsum_mid, Finset.sum_add_distrib]
  have htel : ∀ k : ℕ,
      (∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t r) +
      (∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) +
      (-1 : ℂ_[p]) ^ 0 * t 0 = (-1 : ℂ_[p]) ^ k * t k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : (-1 : ℂ_[p]) ^ k * t k + (-1 : ℂ_[p]) ^ (k + 1) * t k = 0 := by
        rw [pow_succ]; ring
      calc
        ((∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t r) +
            (-1 : ℂ_[p]) ^ (k + 1) * t k) +
          ((∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) +
            (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1)) + (-1 : ℂ_[p]) ^ 0 * t 0
            = ((∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t r) +
              (∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) +
              (-1 : ℂ_[p]) ^ 0 * t 0) +
              (-1 : ℂ_[p]) ^ (k + 1) * t k + (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1) := by ring
        _ = ((-1 : ℂ_[p]) ^ k * t k + (-1 : ℂ_[p]) ^ (k + 1) * t k) +
              (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1) := by rw [ih]
        _ = (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1) := by rw [hstep, zero_add]
  rw [htel M, mul_add]
  have hlast : (-1 : ℂ_[p]) ^ M * t M + (-1 : ℂ_[p]) ^ (M + 1) * t M = 0 := by
    rw [pow_succ]; ring
  rw [← add_assoc, hlast, zero_add]

end NuclearTrace

end Dwork

end
