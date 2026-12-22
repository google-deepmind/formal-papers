module

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact 2D `Q_1` Bilinear Galerkin Assembly, Divergence-Free Advection, and SUPG Matrices

Exact cell-by-cell iterated interval-integral assembly of 2D bilinear `Q_1` finite element matrices
on `[x₀, x₀ + (m + 1) h]² ⊂ EuclideanSpace ℝ (Fin 2)`: 1D grid nodes and hats (`hatFun1D`,
`cellHat1D`, `cellHatDeriv1D`), 1D reference mass/stiffness integrals, 2D tensor-product basis
(`q1CellVal`, `q1CellDx`, `q1CellDy`), variable-coefficient stiffness (`q1VarStiffness2D`),
skew-symmetric divergence-free advection (`q1Advection2D`), SUPG streamline diffusion
(`q1StreamlineDiff2D`), and the combined operator (`q1SUPG2D`).

## Main declarations

* `Matrix.gridNode1D`, `Matrix.q1ClosedSquare`, `Matrix.q1OpenSquare`, `Matrix.hatFun1D`,
  `Matrix.cellHat1D`, `Matrix.cellHatDeriv1D`, `Matrix.hasDerivAt_cellHat1D`,
  `Matrix.hatFun1D_eq_cellHat1D`, `Matrix.sum_integral_cellHat1D_mul`,
  `Matrix.sum_integral_cellHatDeriv1D_mul`.
* `Matrix.q1CellVal`, `Matrix.q1CellDx`, `Matrix.q1CellDy`, `Matrix.hasDerivAt_q1CellVal_x`,
  `Matrix.hasDerivAt_q1CellVal_y`, `Matrix.q1CellVal_match_vertical_edge`,
  `Matrix.q1CellVal_match_horizontal_edge`.
* `Matrix.q1VarStiffness2D`, `Matrix.isSymm_q1VarStiffness2D`, `Matrix.q1VarStiffness2D_const`,
  `Matrix.dotProduct_mulVec_q1VarStiffness2D`, `Matrix.posDef_q1VarStiffness2D`,
  `Matrix.entryZeroNorm_q1VarStiffness2D_le`.
* `Matrix.q1Advection2D`, `Matrix.IsDivFreeVelocity2D`, `Matrix.transpose_q1Advection2D_of_divFree`,
  `Matrix.dotProduct_q1Advection2D_self`, `Matrix.entryZeroNorm_q1Advection2D_le`.
* `Matrix.q1StreamlineDiff2D`, `Matrix.posSemidef_q1StreamlineDiff2D`, `Matrix.q1SUPG2D`,
  `Matrix.symmPart_q1SUPG2D_of_divFree`, `Matrix.posDef_symmPart_q1SUPG2D`,
  `Matrix.isStrictlyAccretive_q1SUPG2D`, `Matrix.isUnit_q1SUPG2D`,
  `Matrix.entryZeroNorm_q1SUPG2D_le`.
* `Matrix.q1SUPG2D_twoByTwo_const_witness`, `Matrix.q1SUPG2D_twoByTwo_straining_witness`,
  `Matrix.q1VarStiffness2D_zero_not_posDef_two`, `Matrix.q1VarStiffness2D_h_zero_not_posDef_two`.

## References

* Sethupathy Subramanian, Udaya Kumar, *Stable Galerkin Finite Element Scheme for the Simulation
  of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields*, arXiv:1608.01185
  (2016) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Matrix

namespace Matrix

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev pt2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

section Helpers

private lemma cont_toLp2 : Continuous (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private lemma contOn_sum {ι X : Type*} [TopologicalSpace X] {s : Set X} (t : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intOn_Ioc {F : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntegrableOn F (Ioc a b ×ˢ Ioc c d) :=
  (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma int_int_eq_prod {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ z in Ioc a b ×ˢ Ioc c d, F z.1 z.2 := by
  simp_rw [integral_of_le hab, integral_of_le hcd]
  exact (setIntegral_prod (fun z : ℝ × ℝ ↦ F z.1 z.2) (intOn_Ioc hF)).symm

private lemma int_int_swap {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap <| by
    rw [uIoc_of_le hab, uIoc_of_le hcd]; exact intOn_Ioc hF

private lemma int_int_add {F G : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hG : ContinuousOn (fun z : ℝ × ℝ ↦ G z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, (F x y + G x y)) =
      (∫ x in a..b, ∫ y in c..d, F x y) + (∫ x in a..b, ∫ y in c..d, G x y) := by
  rw [int_int_eq_prod hab hcd (hF.add hG), int_int_eq_prod hab hcd hF, int_int_eq_prod hab hcd hG]
  exact integral_add (intOn_Ioc hF) (intOn_Ioc hG)

private lemma int_int_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ∀ i ∈ s, ContinuousOn (fun z : ℝ × ℝ ↦ F i z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, ∑ i ∈ s, F i x y) =
      ∑ i ∈ s, ∫ x in a..b, ∫ y in c..d, F i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hr := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [int_int_add hab hcd (hF i (Finset.mem_insert_self i s)) (contOn_sum s hr), ih hr]

private lemma int_int_nn {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hnn : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, 0 ≤ F x y) :
    0 ≤ ∫ x in a..b, ∫ y in c..d, F x y :=
  integral_nonneg hab fun x hx ↦ integral_nonneg hcd fun y hy ↦ hnn x hx y hy

private lemma eq_zero_of_int_int_eq_zero {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hnn : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, 0 ≤ F x y)
    (hzero : ∫ x in a..b, ∫ y in c..d, F x y = 0) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, F x y = 0 := by
  intro x hx y hy; by_contra hne
  have hpos : 0 < F x y :=
    lt_of_le_of_ne (hnn x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)) (Ne.symm hne)
  rw [int_int_eq_prod hab.le hcd.le hF] at hzero
  have hm : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc a b ×ˢ Ioc c d)] fun z : ℝ × ℝ ↦ F z.1 z.2 :=
    ae_restrict_of_forall_mem hm fun p hp ↦
      hnn p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_ae (intOn_Ioc hF)).mp hzero
  have hbox : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  have hca : ContinuousAt (fun z : ℝ × ℝ ↦ F z.1 z.2) (x, y) :=
    (hF (x, y) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self ⟨hx, hy⟩)).continuousAt <|
      Filter.mem_of_superset (hbox.mem_nhds ⟨hx, hy⟩)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  obtain ⟨U, hUs, hUo, hUm⟩ := _root_.mem_nhds_iff.mp
    ((hca.eventually (Ioi_mem_nhds hpos)).and (hbox.mem_nhds ⟨hx, hy⟩))
  have h1 : volume ({p : ℝ × ℝ | F p.1 p.2 ≠ 0} ∩ (Ioc a b ×ˢ Ioc c d)) = 0 := by
    have ha : volume.restrict (Ioc a b ×ˢ Ioc c d) {p : ℝ × ℝ | F p.1 p.2 ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae0
    rwa [Measure.restrict_apply₀' hm.nullMeasurableSet] at ha
  have hsub : U ⊆ {p : ℝ × ℝ | F p.1 p.2 ≠ 0} ∩ (Ioc a b ×ˢ Ioc c d) := fun p hp ↦
    ⟨(hUs hp).1.ne', prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self (hUs hp).2⟩
  exact (hUo.measure_pos volume ⟨(x, y), hUm⟩).ne' (measure_mono_null hsub h1)

private lemma int_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma isHerm_of_symm {α : Type*} {A : Matrix α α ℝ} (h : A.IsSymm) :
    A.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h.eq

end Helpers

/-! ### 1D Uniform Grid, Square Domains, and Cell-Local `P_1` Hat Functions -/

section GridAndHat1D

/-- `k`-th grid node `x_k = x₀ + k * h` of a 1D uniform mesh starting at `x₀` with width `h`. -/
def gridNode1D (x₀ h : ℝ) (k : ℕ) : ℝ := x₀ + (k : ℝ) * h
theorem gridNode1D_def (x₀ h : ℝ) (k : ℕ) :
    gridNode1D x₀ h k = x₀ + (k : ℝ) * h := by rfl
@[simp, grind =] theorem gridNode1D_zero (x₀ h : ℝ) : gridNode1D x₀ h 0 = x₀ := by
  simp [gridNode1D_def]
theorem gridNode1D_succ (x₀ h : ℝ) (k : ℕ) :
    gridNode1D x₀ h (k + 1) = gridNode1D x₀ h k + h := by
  simp only [gridNode1D_def, Nat.cast_add, Nat.cast_one]; ring
@[simp] theorem gridNode1D_sub_self (x₀ h : ℝ) (k : ℕ) :
    gridNode1D x₀ h (k + 1) - gridNode1D x₀ h k = h := by
  rw [gridNode1D_succ, add_sub_cancel_left]
theorem gridNode1D_mono (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) {k l : ℕ} (hkl : k ≤ l) :
    gridNode1D x₀ h k ≤ gridNode1D x₀ h l := by
  simp only [gridNode1D_def]; have : (k : ℝ) ≤ l := Nat.cast_le.mpr hkl; nlinarith
theorem gridNode1D_strictMono (x₀ : ℝ) {h : ℝ} (hh : 0 < h) {k l : ℕ} (hkl : k < l) :
    gridNode1D x₀ h k < gridNode1D x₀ h l := by
  simp only [gridNode1D_def]; have : (k : ℝ) < l := Nat.cast_lt.mpr hkl; nlinarith

private abbrev seg (x₀ h : ℝ) (k : ℕ) : Set ℝ :=
  Icc (gridNode1D x₀ h k) (gridNode1D x₀ h (k + 1))
private abbrev box (x₀ h : ℝ) (k l : ℕ) : Set (ℝ × ℝ) := seg x₀ h k ×ˢ seg x₀ h l
private noncomputable abbrev cInt (x₀ h : ℝ) (k l : ℕ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1),
    ∫ y in gridNode1D x₀ h l..gridNode1D x₀ h (l + 1), F x y

/-- Closed uniform grid square `[x₀, x₀ + (m + 1) h]²` inside `EuclideanSpace ℝ (Fin 2)`. -/
def q1ClosedSquare (m : ℕ) (x₀ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc x₀ (gridNode1D x₀ h (m + 1)) ∧
    z 1 ∈ Icc x₀ (gridNode1D x₀ h (m + 1))}
theorem q1ClosedSquare_def (m : ℕ) (x₀ h : ℝ) : q1ClosedSquare m x₀ h =
    {z | z 0 ∈ Icc x₀ (gridNode1D x₀ h (m + 1)) ∧
      z 1 ∈ Icc x₀ (gridNode1D x₀ h (m + 1))} := by rfl
@[simp, grind =] theorem mem_q1ClosedSquare_iff {m : ℕ} {x₀ h : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ q1ClosedSquare m x₀ h ↔
      z 0 ∈ Icc x₀ (gridNode1D x₀ h (m + 1)) ∧
        z 1 ∈ Icc x₀ (gridNode1D x₀ h (m + 1)) := by rfl

/-- Open uniform grid square `(x₀, x₀ + (m + 1) h)²` inside `EuclideanSpace ℝ (Fin 2)`. -/
def q1OpenSquare (m : ℕ) (x₀ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Ioo x₀ (gridNode1D x₀ h (m + 1)) ∧
    z 1 ∈ Ioo x₀ (gridNode1D x₀ h (m + 1))}
theorem q1OpenSquare_def (m : ℕ) (x₀ h : ℝ) : q1OpenSquare m x₀ h =
    {z | z 0 ∈ Ioo x₀ (gridNode1D x₀ h (m + 1)) ∧
      z 1 ∈ Ioo x₀ (gridNode1D x₀ h (m + 1))} := by rfl
@[simp, grind =] theorem mem_q1OpenSquare_iff {m : ℕ} {x₀ h : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ q1OpenSquare m x₀ h ↔
      z 0 ∈ Ioo x₀ (gridNode1D x₀ h (m + 1)) ∧
        z 1 ∈ Ioo x₀ (gridNode1D x₀ h (m + 1)) := by rfl
theorem q1OpenSquare_subset_q1ClosedSquare (m : ℕ) (x₀ h : ℝ) :
    q1OpenSquare m x₀ h ⊆ q1ClosedSquare m x₀ h := fun _ hz ↦
  ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

private lemma node_ge {x₀ h : ℝ} (hh : 0 ≤ h) (n : ℕ) : x₀ ≤ gridNode1D x₀ h n := by
  simpa using gridNode1D_mono x₀ hh (Nat.zero_le n)

private lemma box_mapsTo_closed {m : ℕ} {x₀ h : ℝ} (hh : 0 ≤ h) (k l : Fin (m + 1)) :
    MapsTo (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) (box x₀ h k.val l.val) (q1ClosedSquare m x₀ h) :=
  fun _ ⟨hp1, hp2⟩ ↦ ⟨⟨(node_ge hh k.val).trans hp1.1,
    hp1.2.trans (gridNode1D_mono x₀ hh (Nat.succ_le_of_lt k.isLt))⟩,
   ⟨(node_ge hh l.val).trans hp2.1,
    hp2.2.trans (gridNode1D_mono x₀ hh (Nat.succ_le_of_lt l.isLt))⟩⟩

private lemma interior_mem_open {m : ℕ} {x₀ h : ℝ} (hh : 0 < h)
    (k l : Fin (m + 1)) {x y : ℝ}
    (hx : x ∈ Ioo (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1)))
    (hy : y ∈ Ioo (gridNode1D x₀ h l.val) (gridNode1D x₀ h (l.val + 1))) :
    pt2 x y ∈ q1OpenSquare m x₀ h :=
  ⟨⟨(node_ge hh.le k.val).trans_lt hx.1,
    hx.2.trans_le (gridNode1D_mono x₀ hh.le (Nat.succ_le_of_lt k.isLt))⟩,
   ⟨(node_ge hh.le l.val).trans_lt hy.1,
    hy.2.trans_le (gridNode1D_mono x₀ hh.le (Nat.succ_le_of_lt l.isLt))⟩⟩

private lemma closed_nonneg_of_open_pos {m : ℕ} {x₀ h : ℝ} (hh : 0 < h) {a : E2 → ℝ}
    (ha : ContinuousOn a (q1ClosedSquare m x₀ h))
    (hpos : ∀ z ∈ q1OpenSquare m x₀ h, 0 < a z) :
    ∀ z ∈ q1ClosedSquare m x₀ h, 0 ≤ a z := fun z hz ↦ by
  have hlt : x₀ < gridNode1D x₀ h (m + 1) := by
    simpa only [gridNode1D_zero] using gridNode1D_strictMono x₀ hh (Nat.succ_pos m)
  have himg : (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) ''
      (Ioo x₀ (gridNode1D x₀ h (m + 1)) ×ˢ Ioo x₀ (gridNode1D x₀ h (m + 1))) ⊆
      q1OpenSquare m x₀ h := fun _ ⟨⟨_, _⟩, ⟨hu, hv⟩, heq⟩ ↦ heq ▸ ⟨hu, hv⟩
  have hze : pt2 (z 0) (z 1) = z := by ext i; fin_cases i <;> rfl
  obtain ⟨u, hum, hut⟩ := mem_closure_iff_seq_limit.mp <| closure_mono himg <|
    image_closure_subset_closure_image cont_toLp2 ⟨(z 0, z 1), by
      rw [closure_prod_eq, closure_Ioo hlt.ne]; exact ⟨hz.1, hz.2⟩, hze⟩
  exact ge_of_tendsto' ((ha z hz).tendsto.comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut <|
      Filter.Eventually.of_forall fun n ↦ q1OpenSquare_subset_q1ClosedSquare m x₀ h (hum n))
    fun n ↦ (hpos (u n) (hum n)).le

variable {m : ℕ}

/-- Global piecewise-linear 1D nodal hat function `φ_i(x) = max(0, 1 - |x - x_{i+1}| / h)`. -/
noncomputable def hatFun1D (x₀ h : ℝ) (i : Fin m) (x : ℝ) : ℝ :=
  max 0 (1 - |x - gridNode1D x₀ h (i.val + 1)| / h)
theorem hatFun1D_def (x₀ h : ℝ) (i : Fin m) (x : ℝ) :
    hatFun1D x₀ h i x = max 0 (1 - |x - gridNode1D x₀ h (i.val + 1)| / h) := by rfl
theorem continuous_hatFun1D (x₀ h : ℝ) (i : Fin m) : Continuous (hatFun1D x₀ h i) := by
  unfold hatFun1D; fun_prop

/-- Kronecker-delta nodal property of `Matrix.hatFun1D` at interior grid nodes when `0 < h`. -/
theorem hatFun1D_gridNode {x₀ h : ℝ} (hh : 0 < h) (i j : Fin m) :
    hatFun1D x₀ h i (gridNode1D x₀ h (j.val + 1)) = if i = j then 1 else 0 := by
  rw [hatFun1D_def]; by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ite_false, max_eq_left_iff, sub_nonpos, le_div_iff₀ hh, one_mul]
    rw [show gridNode1D x₀ h (j.val + 1) - gridNode1D x₀ h (i.val + 1) =
          ((j.val : ℝ) - (i.val : ℝ)) * h by
        simp only [gridNode1D_def, Nat.cast_add, Nat.cast_one]; ring,
      abs_mul, abs_of_pos hh]
    have h1 : (1 : ℝ) ≤ |(j.val : ℝ) - (i.val : ℝ)| := by
      rcases lt_or_gt_of_ne (fun e ↦ hij (Fin.ext e)) with hlt | hlt
      · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
      · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
    nlinarith

/-- Smooth affine cell-local hat function on cell `k` (`[x_k, x_{k+1}]`). -/
noncomputable def cellHat1D (k : Fin (m + 1)) (i : Fin m) (x₀ h x : ℝ) : ℝ :=
  if i.val = k.val then (x - gridNode1D x₀ h k.val) / h
  else if i.val + 1 = k.val then (gridNode1D x₀ h (k.val + 1) - x) / h else 0
theorem cellHat1D_def (k : Fin (m + 1)) (i : Fin m) (x₀ h x : ℝ) :
    cellHat1D k i x₀ h x = if i.val = k.val then (x - gridNode1D x₀ h k.val) / h
      else if i.val + 1 = k.val then (gridNode1D x₀ h (k.val + 1) - x) / h else 0 := by rfl

/-- Constant cell-local derivative of `Matrix.cellHat1D k i x₀ h`. -/
noncomputable def cellHatDeriv1D (k : Fin (m + 1)) (i : Fin m) (h : ℝ) : ℝ :=
  if i.val = k.val then h⁻¹ else if i.val + 1 = k.val then -h⁻¹ else 0
theorem cellHatDeriv1D_def (k : Fin (m + 1)) (i : Fin m) (h : ℝ) :
    cellHatDeriv1D k i h =
      if i.val = k.val then h⁻¹ else if i.val + 1 = k.val then -h⁻¹ else 0 := by rfl
theorem cellHat1D_support {k : Fin (m + 1)} {i : Fin m} {x₀ h x : ℝ}
    (hne : cellHat1D k i x₀ h x ≠ 0) : i.val = k.val ∨ i.val + 1 = k.val := by
  by_contra hc; push Not at hc; exact hne (by simp [cellHat1D_def, hc.1, hc.2])
theorem cellHatDeriv1D_support {k : Fin (m + 1)} {i : Fin m} {h : ℝ}
    (hne : cellHatDeriv1D k i h ≠ 0) : i.val = k.val ∨ i.val + 1 = k.val := by
  by_contra hc; push Not at hc; exact hne (by simp [cellHatDeriv1D_def, hc.1, hc.2])

/-- Exact global derivative of `Matrix.cellHat1D` at every `x : ℝ` (including `h = 0`). -/
theorem hasDerivAt_cellHat1D (k : Fin (m + 1)) (i : Fin m) (x₀ h x : ℝ) :
    HasDerivAt (cellHat1D k i x₀ h) (cellHatDeriv1D k i h) x := by
  have heq : cellHat1D k i x₀ h =
      if i.val = k.val then fun t ↦ (t - gridNode1D x₀ h k.val) * h⁻¹
      else if i.val + 1 = k.val then fun t ↦ (gridNode1D x₀ h (k.val + 1) - t) * h⁻¹
      else fun _ ↦ 0 := by ext t; simp only [cellHat1D_def, div_eq_mul_inv]; split_ifs <;> rfl
  rw [heq, cellHatDeriv1D_def]; split_ifs
  · simpa using ((hasDerivAt_id x).sub_const (gridNode1D x₀ h k.val)).mul_const h⁻¹
  · simpa using ((hasDerivAt_id x).const_sub (gridNode1D x₀ h (k.val + 1))).mul_const h⁻¹
  · exact hasDerivAt_const x 0
theorem continuous_cellHat1D (k : Fin (m + 1)) (i : Fin m) (x₀ h : ℝ) :
    Continuous (cellHat1D k i x₀ h) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cellHat1D k i x₀ h x).continuousAt

/-- On every closed cell `[x_k, x_{k+1}]` with `0 < h`, `hatFun1D` coincides with `cellHat1D`. -/
theorem hatFun1D_eq_cellHat1D {x₀ h : ℝ} (hh : 0 < h) (k : Fin (m + 1)) (i : Fin m)
    {x : ℝ} (hx : x ∈ Icc (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1))) :
    hatFun1D x₀ h i x = cellHat1D k i x₀ h x := by
  rw [hatFun1D_def, cellHat1D_def]; by_cases h1 : i.val = k.val
  · simp only [h1, ite_true]; rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    rw [show 1 - (gridNode1D x₀ h (k.val + 1) - x) / h = (x - gridNode1D x₀ h k.val) / h by
      rw [gridNode1D_succ]; field_simp [hh.ne']; ring]
    exact max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh.le)
  · by_cases h2 : i.val + 1 = k.val
    · simp only [h1, h2, ite_false, ite_true]; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      rw [show 1 - (x - gridNode1D x₀ h k.val) / h = (gridNode1D x₀ h (k.val + 1) - x) / h by
        rw [gridNode1D_succ]; field_simp [hh.ne']; ring]
      exact max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh.le)
    · simp only [h1, h2, ite_false, max_eq_left_iff, sub_nonpos, le_div_iff₀ hh, one_mul]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have : gridNode1D x₀ h (i.val + 1) + h ≤ x := by
          rw [← gridNode1D_succ]
          exact (gridNode1D_mono x₀ hh.le (by omega : i.val + 2 ≤ k.val)).trans hx.1
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hle := gridNode1D_mono x₀ hh.le (by omega : k.val + 1 ≤ i.val)
        have := gridNode1D_succ x₀ h i.val; rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]

private def nodeInd (n : ℕ) (i : Fin m) : ℝ := if i.val + 1 = n then 1 else 0

/-- Nodal value of `cellHat1D` at the left endpoint `x_k` when `h ≠ 0`. -/
theorem cellHat1D_left (k : Fin (m + 1)) (i : Fin m) {x₀ h : ℝ} (hh : h ≠ 0) :
    cellHat1D k i x₀ h (gridNode1D x₀ h k.val) = if i.val + 1 = k.val then 1 else 0 := by
  rw [cellHat1D_def]; by_cases h1 : i.val = k.val
  · simp [h1]
  · by_cases h2 : i.val + 1 = k.val <;> simp [h1, h2, div_self hh]

/-- Nodal value of `cellHat1D` at the right endpoint `x_{k+1}` when `h ≠ 0`. -/
theorem cellHat1D_right (k : Fin (m + 1)) (i : Fin m) {x₀ h : ℝ} (hh : h ≠ 0) :
    cellHat1D k i x₀ h (gridNode1D x₀ h (k.val + 1)) = if i.val = k.val then 1 else 0 := by
  rw [cellHat1D_def]; by_cases h1 : i.val = k.val
  · simp [h1, div_self hh]
  · by_cases h2 : i.val + 1 = k.val <;> simp [h1, h2]

private lemma cellHat1D_right_nodeInd (k : Fin (m + 1)) (i : Fin m) {x₀ h : ℝ} (hh : h ≠ 0) :
    cellHat1D k i x₀ h (gridNode1D x₀ h (k.val + 1)) = nodeInd (k.val + 1) i := by
  rw [cellHat1D_right k i hh, nodeInd]; congr 1
  exact propext ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

@[simp] theorem cellHat1D_left_zero (i : Fin m) (x₀ h : ℝ) :
    cellHat1D (0 : Fin (m + 1)) i x₀ h x₀ = 0 := by rw [cellHat1D_def]; split_ifs <;> simp_all
@[simp] theorem cellHat1D_right_last (i : Fin m) (x₀ h : ℝ) :
    cellHat1D (Fin.last m) i x₀ h (gridNode1D x₀ h (m + 1)) = 0 := by
  rw [cellHat1D_def]; simp only [Fin.val_last, i.isLt.ne, ite_false]; split_ifs <;> simp

/-- Continuity matching of `cellHat1D` across every interior node `x_{k+1}` when `h ≠ 0`. -/
theorem cellHat1D_match_edge (k : Fin m) (i : Fin m) {x₀ h : ℝ} (hh : h ≠ 0) :
    cellHat1D k.castSucc i x₀ h (gridNode1D x₀ h (k.val + 1)) =
      cellHat1D k.succ i x₀ h (gridNode1D x₀ h (k.val + 1)) := by
  have hL := cellHat1D_right_nodeInd k.castSucc i (x₀ := x₀) hh
  have hR : cellHat1D k.succ i x₀ h (gridNode1D x₀ h k.succ.val) = nodeInd k.succ.val i :=
    cellHat1D_left k.succ i hh
  simpa only [Fin.val_castSucc, Fin.val_succ] using hL.trans hR.symm

private lemma sum_cell_pair (i j : Fin m) {c d : ℝ} (f : Fin (m + 1) → ℝ)
    (heq : ∀ k : Fin (m + 1), i.val = k.val → j.val = k.val → f k = c)
    (heq' : ∀ k : Fin (m + 1), i.val + 1 = k.val → j.val + 1 = k.val → f k = c)
    (hlr : ∀ k : Fin (m + 1), i.val = k.val → j.val + 1 = k.val → f k = d)
    (hrl : ∀ k : Fin (m + 1), i.val + 1 = k.val → j.val = k.val → f k = d)
    (hz : ∀ k : Fin (m + 1),
      ¬ ((i.val = k.val ∨ i.val + 1 = k.val) ∧ (j.val = k.val ∨ j.val + 1 = k.val)) → f k = 0) :
    ∑ k : Fin (m + 1), f k =
      if i.val = j.val then 2 * c else if i.val + 1 = j.val ∨ j.val + 1 = i.val then d else 0 := by
  by_cases hij : i.val = j.val
  · have hi : i.castSucc ≠ i.succ := fun e ↦ by have := congrArg Fin.val e; simp at this
    simp only [hij, ite_true]
    rw [← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset _))]
    · rw [Finset.sum_pair hi, heq i.castSucc rfl hij.symm, heq' i.succ rfl (by simp [hij])]; ring
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hz k fun hc ↦ hc.1.elim (fun h1 ↦ hk.1 (Fin.ext (by simpa using h1.symm)))
        (fun h1 ↦ hk.2 (Fin.ext (by simpa using h1.symm)))
  · simp only [hij, ite_false]; by_cases h1 : i.val + 1 = j.val
    · simp only [Or.inl h1, ite_true]
      exact (Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _) fun k _ hk ↦
        hz k fun _ ↦ hk (Fin.ext (by simp only [Fin.val_castSucc]; omega))).trans
        (hrl j.castSucc h1 rfl)
    · by_cases h2 : j.val + 1 = i.val
      · simp only [Or.inr h2, ite_true]
        exact (Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _) fun k _ hk ↦
          hz k fun _ ↦ hk (Fin.ext (by simp only [Fin.val_castSucc]; omega))).trans
          (hlr i.castSucc rfl h2)
      · simp only [h1, h2, or_self, ite_false]
        exact Finset.sum_eq_zero fun k _ ↦ hz k (by omega)

/-- Exact 1D `P_1` mass assembly: summing cell-local hat integrals equals `p1Mass1D m h i j`. -/
theorem sum_integral_cellHat1D_mul (m : ℕ) (x₀ h : ℝ) (i j : Fin m) :
    ∑ k : Fin (m + 1), ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
      cellHat1D k i x₀ h x * cellHat1D k j x₀ h x = p1Mass1D m h i j := by
  by_cases hh : h = 0
  · subst hh; simp [gridNode1D_succ, p1Mass1D_apply]
  have i_asc : ∀ a, ∫ x in a..(a + h), ((x - a) / h) * ((x - a) / h) = h / 3 := fun a ↦ by
    rw [show (fun x ↦ (x - a) / h * ((x - a) / h)) = fun x ↦ (x - a) ^ 2 / h ^ 2 from
        funext fun _ ↦ by ring, intervalIntegral.integral_div,
      integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) a,
      sub_self, add_sub_cancel_left, integral_pow]
    field_simp [hh]; ring
  have i_desc : ∀ a, ∫ x in a..(a + h), ((a + h - x) / h) * ((a + h - x) / h) = h / 3 :=
    fun a ↦ by
      rw [show (fun x ↦ (a + h - x) / h * ((a + h - x) / h)) = fun x ↦ (a + h - x) ^ 2 / h ^ 2
        from funext fun _ ↦ by ring, intervalIntegral.integral_div,
        integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (a + h),
        sub_self, add_sub_cancel_left, integral_pow]
      field_simp [hh]; ring
  have i_cross : ∀ a, ∫ x in a..(a + h), ((x - a) / h) * ((a + h - x) / h) = h / 6 :=
    fun a ↦ by
      have hc1 : Continuous fun u : ℝ ↦ h * u := by fun_prop
      have hc2 : Continuous fun u : ℝ ↦ u ^ 2 := by fun_prop
      rw [show (fun x ↦ (x - a) / h * ((a + h - x) / h)) =
          fun x ↦ (h * (x - a) - (x - a) ^ 2) / h ^ 2 from funext fun _ ↦ by ring,
        intervalIntegral.integral_div, integral_comp_sub_right (fun u ↦ h * u - u ^ 2) a,
        sub_self, add_sub_cancel_left,
        integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      field_simp [hh]; ring
  rw [sum_cell_pair i j (c := h / 3) (d := h / 6) _
    (fun k hi hj ↦ by
      simp only [cellHat1D_def, hi, hj, ite_true, gridNode1D_succ]; exact i_asc _)
    (fun k hi hj ↦ by
      have h1 : i.val ≠ k.val := by omega
      have h2 : j.val ≠ k.val := by omega
      simp only [cellHat1D_def, h1, h2, hi, hj, ite_false, ite_true, gridNode1D_succ]
      exact i_desc _)
    (fun k hi hj ↦ by
      have h2 : j.val ≠ k.val := by omega
      simp only [cellHat1D_def, hi, h2, hj, ite_false, ite_true, gridNode1D_succ]
      exact i_cross _)
    (fun k hi hj ↦ by
      have h1 : i.val ≠ k.val := by omega
      simp only [cellHat1D_def, h1, hi, hj, ite_false, ite_true, gridNode1D_succ]
      simpa only [mul_comm] using i_cross _)
    (fun k hc ↦ by
      have h0 : ∀ x, cellHat1D k i x₀ h x * cellHat1D k j x₀ h x = 0 := fun x ↦ by
        by_contra hnz
        exact hc ⟨cellHat1D_support (left_ne_zero_of_mul hnz),
          cellHat1D_support (right_ne_zero_of_mul hnz)⟩
      simp [h0])]
  simp only [p1Mass1D_apply, massTridiag_apply]; split_ifs <;> ring

/-- Exact 1D `P_1` stiffness assembly: summing cell-local derivative integrals equals
`p1Stiffness1D m h i j`. -/
theorem sum_integral_cellHatDeriv1D_mul (m : ℕ) (x₀ h : ℝ) (i j : Fin m) :
    ∑ k : Fin (m + 1), ∫ _x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
      cellHatDeriv1D k i h * cellHatDeriv1D k j h = p1Stiffness1D m h i j := by
  by_cases hh : h = 0
  · subst hh; simp [gridNode1D_succ, p1Stiffness1D_apply]
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self]
  rw [sum_cell_pair i j (c := h⁻¹) (d := -h⁻¹) _
    (fun k hi hj ↦ by simp only [cellHatDeriv1D_def, hi, hj, ite_true]; field_simp [hh])
    (fun k hi hj ↦ by
      have h1 : i.val ≠ k.val := by omega
      have h2 : j.val ≠ k.val := by omega
      simp only [cellHatDeriv1D_def, h1, h2, hi, hj, ite_false, ite_true]; field_simp [hh])
    (fun k hi hj ↦ by
      have h2 : j.val ≠ k.val := by omega
      simp only [cellHatDeriv1D_def, hi, h2, hj, ite_false, ite_true]; field_simp [hh])
    (fun k hi hj ↦ by
      have h1 : i.val ≠ k.val := by omega
      simp only [cellHatDeriv1D_def, h1, hi, hj, ite_false, ite_true]; field_simp [hh])
    (fun k hc ↦ by
      by_contra hnz; have h' := right_ne_zero_of_mul hnz
      exact hc ⟨cellHatDeriv1D_support (left_ne_zero_of_mul h'),
        cellHatDeriv1D_support (right_ne_zero_of_mul h')⟩)]
  simp only [p1Stiffness1D_apply, poissonTridiag_apply]; split_ifs <;> ring

end GridAndHat1D

/-! ### 2D `Q_1` Bilinear Cell Basis, Derivatives, Edge Matching, and Stencil Helpers -/

section CellBasis2D
variable {m : ℕ}

/-- Cell-local 2D `Q_1` bilinear basis `φ_p(x, y) = φ_{p₁}(x) φ_{p₂}(y)` on cell `(k, l)`. -/
noncomputable def q1CellVal (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h x y : ℝ) : ℝ :=
  cellHat1D k p.1 x₀ h x * cellHat1D l p.2 x₀ h y
theorem q1CellVal_def (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h x y : ℝ) :
    q1CellVal k l p x₀ h x y = cellHat1D k p.1 x₀ h x * cellHat1D l p.2 x₀ h y := by rfl

/-- Cell-local `x`-partial derivative `∂_x φ_p(x, y) = φ'_{p₁}(x) φ_{p₂}(y)` on `(k, l)`. -/
noncomputable def q1CellDx (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h y : ℝ) : ℝ :=
  cellHatDeriv1D k p.1 h * cellHat1D l p.2 x₀ h y
theorem q1CellDx_def (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h y : ℝ) :
    q1CellDx k l p x₀ h y = cellHatDeriv1D k p.1 h * cellHat1D l p.2 x₀ h y := by rfl

/-- Cell-local `y`-partial derivative `∂_y φ_p(x, y) = φ_{p₁}(x) φ'_{p₂}(y)` on `(k, l)`. -/
noncomputable def q1CellDy (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h x : ℝ) : ℝ :=
  cellHat1D k p.1 x₀ h x * cellHatDeriv1D l p.2 h
theorem q1CellDy_def (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h x : ℝ) :
    q1CellDy k l p x₀ h x = cellHat1D k p.1 x₀ h x * cellHatDeriv1D l p.2 h := by rfl

/-- Exact `x`-derivative of `Matrix.q1CellVal` at every point `(x, y)`. -/
theorem hasDerivAt_q1CellVal_x (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h x y : ℝ) :
    HasDerivAt (fun t ↦ q1CellVal k l p x₀ h t y) (q1CellDx k l p x₀ h y) x := by
  simpa only [q1CellVal_def, q1CellDx_def] using
    (hasDerivAt_cellHat1D k p.1 x₀ h x).mul_const (cellHat1D l p.2 x₀ h y)

/-- Exact `y`-derivative of `Matrix.q1CellVal` at every point `(x, y)`. -/
theorem hasDerivAt_q1CellVal_y (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h x y : ℝ) :
    HasDerivAt (fun t ↦ q1CellVal k l p x₀ h x t) (q1CellDy k l p x₀ h x) y := by
  simpa only [q1CellVal_def, q1CellDy_def] using
    (hasDerivAt_cellHat1D l p.2 x₀ h y).const_mul (cellHat1D k p.1 x₀ h x)

theorem continuous_q1CellVal (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h : ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ q1CellVal k l p x₀ h z.1 z.2) :=
  ((continuous_cellHat1D k p.1 x₀ h).comp continuous_fst).mul
    ((continuous_cellHat1D l p.2 x₀ h).comp continuous_snd)
theorem continuous_q1CellDx (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h : ℝ) :
    Continuous (fun y : ℝ ↦ q1CellDx k l p x₀ h y) :=
  continuous_const.mul (continuous_cellHat1D l p.2 x₀ h)
theorem continuous_q1CellDy (k l : Fin (m + 1)) (p : Fin m × Fin m) (x₀ h : ℝ) :
    Continuous (fun x : ℝ ↦ q1CellDy k l p x₀ h x) :=
  (continuous_cellHat1D k p.1 x₀ h).mul continuous_const

@[simp] theorem q1CellVal_eq_zero_left_edge (l : Fin (m + 1)) (p : Fin m × Fin m)
    (x₀ h y : ℝ) : q1CellVal 0 l p x₀ h x₀ y = 0 := by simp [q1CellVal_def]
@[simp] theorem q1CellVal_eq_zero_right_edge (l : Fin (m + 1)) (p : Fin m × Fin m)
    (x₀ h y : ℝ) : q1CellVal (Fin.last m) l p x₀ h (gridNode1D x₀ h (m + 1)) y = 0 := by
  simp [q1CellVal_def]
@[simp] theorem q1CellVal_eq_zero_bottom_edge (k : Fin (m + 1)) (p : Fin m × Fin m)
    (x₀ h x : ℝ) : q1CellVal k 0 p x₀ h x x₀ = 0 := by simp [q1CellVal_def]
@[simp] theorem q1CellVal_eq_zero_top_edge (k : Fin (m + 1)) (p : Fin m × Fin m)
    (x₀ h x : ℝ) : q1CellVal k (Fin.last m) p x₀ h x (gridNode1D x₀ h (m + 1)) = 0 := by
  simp [q1CellVal_def]

/-- Continuity matching of `Matrix.q1CellVal` across every interior vertical cell edge. -/
theorem q1CellVal_match_vertical_edge (k : Fin m) (l : Fin (m + 1)) (p : Fin m × Fin m)
    {x₀ h : ℝ} (hh : h ≠ 0) (y : ℝ) :
    q1CellVal k.castSucc l p x₀ h (gridNode1D x₀ h (k.val + 1)) y =
      q1CellVal k.succ l p x₀ h (gridNode1D x₀ h (k.val + 1)) y := by
  simp only [q1CellVal_def, cellHat1D_match_edge k p.1 hh]

/-- Continuity matching of `Matrix.q1CellVal` across every interior horizontal cell edge. -/
theorem q1CellVal_match_horizontal_edge (k : Fin (m + 1)) (l : Fin m) (p : Fin m × Fin m)
    {x₀ h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    q1CellVal k l.castSucc p x₀ h x (gridNode1D x₀ h (l.val + 1)) =
      q1CellVal k l.succ p x₀ h x (gridNode1D x₀ h (l.val + 1)) := by
  simp only [q1CellVal_def, cellHat1D_match_edge l p.2 hh]

private abbrev ninePointAdj (p q : Fin m × Fin m) : Prop :=
  (p.1.val = q.1.val ∨ p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧
  (p.2.val = q.2.val ∨ p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
private abbrev cellSupp (k l : Fin (m + 1)) (p : Fin m × Fin m) : Prop :=
  (p.1.val = k.val ∨ p.1.val + 1 = k.val) ∧ (p.2.val = l.val ∨ p.2.val + 1 = l.val)
private lemma q1CellVal_supp {k l : Fin (m + 1)} {p : Fin m × Fin m} {x₀ h x y : ℝ}
    (hne : q1CellVal k l p x₀ h x y ≠ 0) : cellSupp k l p :=
  ⟨cellHat1D_support (left_ne_zero_of_mul hne), cellHat1D_support (right_ne_zero_of_mul hne)⟩
private lemma q1CellDx_supp {k l : Fin (m + 1)} {p : Fin m × Fin m} {x₀ h y : ℝ}
    (hne : q1CellDx k l p x₀ h y ≠ 0) : cellSupp k l p :=
  ⟨cellHatDeriv1D_support (left_ne_zero_of_mul hne),
   cellHat1D_support (right_ne_zero_of_mul hne)⟩
private lemma q1CellDy_supp {k l : Fin (m + 1)} {p : Fin m × Fin m} {x₀ h x : ℝ}
    (hne : q1CellDy k l p x₀ h x ≠ 0) : cellSupp k l p :=
  ⟨cellHat1D_support (left_ne_zero_of_mul hne),
   cellHatDeriv1D_support (right_ne_zero_of_mul hne)⟩
private lemma linGrad_supp {k l : Fin (m + 1)} {p : Fin m × Fin m}
    {x₀ h x y c₁ c₂ : ℝ}
    (hne : c₁ * q1CellDx k l p x₀ h y + c₂ * q1CellDy k l p x₀ h x ≠ 0) :
    cellSupp k l p := by
  by_cases h1 : c₁ * q1CellDx k l p x₀ h y ≠ 0
  · exact q1CellDx_supp (right_ne_zero_of_mul h1)
  · push Not at h1; rw [h1, zero_add] at hne; exact q1CellDy_supp (right_ne_zero_of_mul hne)

private lemma ninePoint_of_cellSum {x₀ h : ℝ}
    {K : Fin (m + 1) → Fin (m + 1) → ℝ → ℝ → ℝ}
    {p q : Fin m × Fin m} (hS : ∑ k, ∑ l, cInt x₀ h k.val l.val (K k l) ≠ 0)
    (hK : ∀ k l x y, K k l x y ≠ 0 → cellSupp k l p ∧ cellSupp k l q) :
    ninePointAdj p q := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  by_contra hnot; refine hl ?_
  have hz : ∀ x y, K k l x y = 0 := fun x y ↦ by
    by_contra hnz; obtain ⟨hp, hq⟩ := hK k l x y hnz; exact hnot (by omega)
  simp only [cInt, hz, intervalIntegral.integral_zero]

private lemma entryZeroNorm_le_ninePoint {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ}
    (hA : ∀ p q : Fin m × Fin m, A p q ≠ 0 → ninePointAdj p q) :
    A.entryZeroNorm ≤ 9 * (m * m) := by
  classical
  have hsub : A.entryZeroNorm ≤ (q1Mass2D m 6).entryZeroNorm := by
    rw [entryZeroNorm_eq_card_filter, entryZeroNorm_eq_card_filter]
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨h1, h2⟩ := hA r.1 r.2 hr
    rw [q1Mass2D_apply, p1Mass1D_apply, p1Mass1D_apply, massTridiag_apply, massTridiag_apply]
    have hm1 : massTridiag m r.1.1 r.2.1 ≠ 0 := by
      rw [massTridiag_apply]; rcases h1 with h | h | h <;> simp [h] <;> split_ifs <;> norm_num
    have hm2 : massTridiag m r.1.2 r.2.2 ≠ 0 := by
      rw [massTridiag_apply]; rcases h2 with h | h | h <;> simp [h] <;> split_ifs <;> norm_num
    rw [ ← massTridiag_apply, ← massTridiag_apply]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hm1) (mul_ne_zero (by norm_num) hm2)
  exact hsub.trans (entryZeroNorm_q1Mass2D_le m 6)

private lemma dotProduct_mulVec_cellSum {x₀ h : ℝ} (hh : 0 ≤ h)
    (K : Fin (m + 1) → Fin (m + 1) →
      (Fin m × Fin m) → (Fin m × Fin m) → ℝ → ℝ → ℝ)
    (hK : ∀ k l p q, ContinuousOn (fun z : ℝ × ℝ ↦ K k l p q z.1 z.2) (box x₀ h k.val l.val))
    (v : Fin m × Fin m → ℝ) :
    v ⬝ᵥ (Matrix.of (fun p q ↦ ∑ k, ∑ l, cInt x₀ h k.val l.val (K k l p q)) *ᵥ v) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), cInt x₀ h k.val l.val fun x y ↦
        ∑ p, ∑ q, v p * (v q * K k l p q x y) := by
  simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
  have hcell : ∀ k l : Fin (m + 1),
      (∑ p, ∑ q, v p * (v q * cInt x₀ h k.val l.val (K k l p q))) =
        cInt x₀ h k.val l.val fun x y ↦ ∑ p, ∑ q, v p * (v q * K k l p q x y) := fun k l ↦ by
    have hk : gridNode1D x₀ h k.val ≤ gridNode1D x₀ h (k.val + 1) :=
      gridNode1D_mono x₀ hh (Nat.le_succ k.val)
    have hl : gridNode1D x₀ h l.val ≤ gridNode1D x₀ h (l.val + 1) :=
      gridNode1D_mono x₀ hh (Nat.le_succ l.val)
    have hc : ∀ p q, ContinuousOn (fun z : ℝ × ℝ ↦ v p * (v q * K k l p q z.1 z.2))
        (box x₀ h k.val l.val) := fun p q ↦
      continuousOn_const.mul (continuousOn_const.mul (hK k l p q))
    symm; dsimp only [cInt]
    rw [int_int_sum Finset.univ hk hl fun p _ ↦ contOn_sum Finset.univ fun q _ ↦ hc p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [int_int_sum Finset.univ hk hl fun q _ ↦ hc p q]
    exact Finset.sum_congr rfl fun q _ ↦ by simp_rw [intervalIntegral.integral_const_mul]
  calc _ = ∑ p, ∑ q, ∑ k, ∑ l, v p * (v q * cInt x₀ h k.val l.val (K k l p q)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k, ∑ p, ∑ q, ∑ l, _ :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ p, ∑ q, _ := Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hcell k l

private lemma sum_deriv_telescope {x₀ h a b : ℝ} (hh : 0 < h) (hab : a ≤ b)
    (G dG : Fin (m + 1) → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hG : ∀ k, ContinuousOn (fun z : ℝ × ℝ ↦ G k z.1 z.2) (seg x₀ h k.val ×ˢ Icc a b))
    (hdG : ∀ k, ContinuousOn (fun z : ℝ × ℝ ↦ dG k z.1 z.2) (seg x₀ h k.val ×ˢ Icc a b))
    (hder : ∀ k,
      ∀ s ∈ Ioo (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1)), ∀ t ∈ Ioo a b,
      HasDerivAt (fun u ↦ G k u t) (dG k s t) s)
    (hL : ∀ k, ∀ t ∈ Ioo a b, G k (gridNode1D x₀ h k.val) t = F k.val t)
    (hR : ∀ k, ∀ t ∈ Ioo a b, G k (gridNode1D x₀ h (k.val + 1)) t = F (k.val + 1) t)
    (hF : ∀ n ≤ m + 1, ContinuousOn (F n) (Icc a b))
    (h0 : ∀ t, F 0 t = 0) (hm : ∀ t, F (m + 1) t = 0) :
    ∑ k : Fin (m + 1), ∫ t in a..b,
      ∫ s in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1), dG k s t = 0 := by
  have hterm : ∀ k : Fin (m + 1), (∫ t in a..b,
      ∫ s in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1), dG k s t) =
      (∫ t in a..b, F (k.val + 1) t) - ∫ t in a..b, F k.val t := fun k ↦ by
    have hk : gridNode1D x₀ h k.val ≤ gridNode1D x₀ h (k.val + 1) :=
      gridNode1D_mono x₀ hh.le (Nat.le_succ k.val)
    rw [int_congr_Ioo hab fun t ht ↦ by
      have hGc : ContinuousOn (fun s ↦ G k s t) (seg x₀ h k.val) :=
        (hG k).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, Ioo_subset_Icc_self ht⟩
      have hdGi : IntervalIntegrable (fun s ↦ dG k s t) volume
          (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1)) :=
        ((hdG k).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, Ioo_subset_Icc_self ht⟩).intervalIntegrable_of_Icc hk
      rw [integral_eq_sub_of_hasDerivAt_of_le hk hGc (fun s hs ↦ hder k s hs t ht) hdGi,
        hR k t ht, hL k t ht]]
    exact integral_sub ((hF (k.val + 1) (Nat.succ_le_of_lt k.isLt)).intervalIntegrable_of_Icc hab)
      ((hF k.val k.isLt.le).intervalIntegrable_of_Icc hab)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    Fin.sum_univ_eq_sum_range (fun n ↦ (∫ t in a..b, F (n + 1) t) - ∫ t in a..b, F n t),
    Finset.sum_range_sub (fun n ↦ ∫ t in a..b, F n t)]; simp [h0, hm]

end CellBasis2D

/-! ### Variable-Coefficient 2D `Q_1` Galerkin Stiffness Matrix -/

section VarStiffness2D

section Explicit
variable (m : ℕ) (x₀ h : ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Variable-coefficient 2D `Q_1` bilinear Galerkin stiffness matrix assembled cell-by-cell over
`[x₀, x₀ + (m + 1) h]²`. -/
noncomputable def q1VarStiffness2D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
      ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
        a (WithLp.toLp 2 ![x, y]) *
          (q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
           q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x)

theorem q1VarStiffness2D_def : q1VarStiffness2D m x₀ h a =
    Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
        ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          a (WithLp.toLp 2 ![x, y]) *
            (q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
             q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) := by rfl

@[simp, grind =] theorem q1VarStiffness2D_apply (p q : Fin m × Fin m) :
    q1VarStiffness2D m x₀ h a p q = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
        ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          a (WithLp.toLp 2 ![x, y]) *
            (q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
             q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) := by rfl

/-- `Matrix.q1VarStiffness2D m x₀ h a` is unconditionally symmetric. -/
theorem isSymm_q1VarStiffness2D : (q1VarStiffness2D m x₀ h a).IsSymm :=
  IsSymm.ext fun p q ↦ by
    simp only [q1VarStiffness2D_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; ext x; congr 1; ext y; ring

theorem transpose_q1VarStiffness2D : (q1VarStiffness2D m x₀ h a)ᵀ = q1VarStiffness2D m x₀ h a :=
  (isSymm_q1VarStiffness2D m x₀ h a).eq
theorem q1VarStiffness2D_zero : q1VarStiffness2D m x₀ h 0 = 0 := by
  ext p q; simp [q1VarStiffness2D_apply]

/-- Scaling homogeneity of `Matrix.q1VarStiffness2D`. -/
theorem q1VarStiffness2D_const_mul (α : ℝ) :
    q1VarStiffness2D m x₀ h (fun z ↦ α * a z) = α • q1VarStiffness2D m x₀ h a := by
  ext p q; simp only [q1VarStiffness2D_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

/-- Exact constant-coefficient reduction:
`q1VarStiffness2D m x₀ h (fun _ ↦ c) = c • q1Stiffness2D m h` unconditionally. -/
theorem q1VarStiffness2D_const (c : ℝ) :
    q1VarStiffness2D m x₀ h (fun _ ↦ c) = c • q1Stiffness2D m h := by
  have h1 : q1VarStiffness2D m x₀ h (fun _ ↦ (1 : ℝ)) = q1Stiffness2D m h := by
    ext p q; simp only [q1VarStiffness2D_apply, q1Stiffness2D_apply, one_mul]
    have hcell : ∀ k l : Fin (m + 1), cInt x₀ h k.val l.val (fun x y ↦
        q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
        q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) =
        (∫ _x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
          cellHatDeriv1D k p.1 h * cellHatDeriv1D k q.1 h) *
        (∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          cellHat1D l p.2 x₀ h y * cellHat1D l q.2 x₀ h y) +
        (∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
          cellHat1D k p.1 x₀ h x * cellHat1D k q.1 x₀ h x) *
        (∫ _y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          cellHatDeriv1D l p.2 h * cellHatDeriv1D l q.2 h) := fun k l ↦ by
      have hi : ∀ x : ℝ, (∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          (q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
           q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x)) =
          (cellHatDeriv1D k p.1 h * cellHatDeriv1D k q.1 h) *
          (∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
            cellHat1D l p.2 x₀ h y * cellHat1D l q.2 x₀ h y) +
          (cellHat1D k p.1 x₀ h x * cellHat1D k q.1 x₀ h x) *
          (∫ _y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
            cellHatDeriv1D l p.2 h * cellHatDeriv1D l q.2 h) := fun x ↦ by
        have hfx : IntervalIntegrable
            (fun y ↦ q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y) volume
            (gridNode1D x₀ h l.val) (gridNode1D x₀ h (l.val + 1)) :=
          ((continuous_q1CellDx k l p x₀ h).mul
            (continuous_q1CellDx k l q x₀ h)).intervalIntegrable _ _
        have hfy : IntervalIntegrable
            (fun _y : ℝ ↦ q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) volume
            (gridNode1D x₀ h l.val) (gridNode1D x₀ h (l.val + 1)) :=
          continuous_const.intervalIntegrable _ _
        rw [intervalIntegral.integral_add hfx hfy]
        congr 1
        · rw [show (fun y ↦ q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y) = fun y ↦
            (cellHatDeriv1D k p.1 h * cellHatDeriv1D k q.1 h) *
              (cellHat1D l p.2 x₀ h y * cellHat1D l q.2 x₀ h y) from funext fun _ ↦ by
              simp only [q1CellDx_def]; ring, intervalIntegral.integral_const_mul]
        · rw [show (fun _y : ℝ ↦ q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) = fun _y ↦
            (cellHat1D k p.1 x₀ h x * cellHat1D k q.1 x₀ h x) *
              (cellHatDeriv1D l p.2 h * cellHatDeriv1D l q.2 h) from funext fun _ ↦ by
              simp only [q1CellDy_def]; ring, intervalIntegral.integral_const_mul]
      dsimp only [cInt]; simp_rw [hi]
      let cy := ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
        cellHat1D l p.2 x₀ h y * cellHat1D l q.2 x₀ h y
      let cdy := ∫ _y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
        cellHatDeriv1D l p.2 h * cellHatDeriv1D l q.2 h
      have hc1 : IntervalIntegrable
          (fun _x : ℝ ↦ (cellHatDeriv1D k p.1 h * cellHatDeriv1D k q.1 h) * cy) volume
          (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1)) :=
        continuous_const.intervalIntegrable _ _
      have hc2 : IntervalIntegrable
          (fun x : ℝ ↦ (cellHat1D k p.1 x₀ h x * cellHat1D k q.1 x₀ h x) * cdy) volume
          (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1)) :=
        (((continuous_cellHat1D k p.1 x₀ h).mul
          (continuous_cellHat1D k q.1 x₀ h)).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hc1 hc2]
      congr 1 <;> exact intervalIntegral.integral_mul_const _ _
    simp_rw [show ∀ k l : Fin (m + 1), cInt x₀ h k.val l.val (fun x y ↦
        q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
        q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) = _ from hcell,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_integral_cellHat1D_mul, sum_integral_cellHatDeriv1D_mul]
  rw [show q1VarStiffness2D m x₀ h (fun _ ↦ c) =
    q1VarStiffness2D m x₀ h (fun _ ↦ c * (1 : ℝ)) by simp only [mul_one],
    q1VarStiffness2D_const_mul, h1]

private lemma support_q1VarStiffness2D {m : ℕ} {x₀ h : ℝ} {a : E2 → ℝ}
    {p q : Fin m × Fin m} (hne : q1VarStiffness2D m x₀ h a p q ≠ 0) : ninePointAdj p q :=
  ninePoint_of_cellSum (by rwa [q1VarStiffness2D_apply] at hne) fun k l x y hnz ↦ by
    have h' := right_ne_zero_of_mul hnz
    by_cases h1 : q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y ≠ 0
    · exact ⟨q1CellDx_supp (left_ne_zero_of_mul h1), q1CellDx_supp (right_ne_zero_of_mul h1)⟩
    · push Not at h1; rw [h1, zero_add] at h'
      exact ⟨q1CellDy_supp (left_ne_zero_of_mul h'), q1CellDy_supp (right_ne_zero_of_mul h')⟩

/-- **9-point stencil sparsity bound for `Matrix.q1VarStiffness2D`**: `‖K_a‖₀ ≤ 9 m²`. -/
theorem entryZeroNorm_q1VarStiffness2D_le :
    (q1VarStiffness2D m x₀ h a).entryZeroNorm ≤ 9 * (m * m) :=
  entryZeroNorm_le_ninePoint fun _ _ h ↦ support_q1VarStiffness2D h

end Explicit

variable {m : ℕ} {x₀ h : ℝ} {a : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Energy quadratic form identity for `Matrix.q1VarStiffness2D`. -/
theorem dotProduct_mulVec_q1VarStiffness2D (hh : 0 ≤ h)
    (ha : ContinuousOn a (q1ClosedSquare m x₀ h)) (v : Fin m × Fin m → ℝ) :
    v ⬝ᵥ (q1VarStiffness2D m x₀ h a *ᵥ v) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
          ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
            a (WithLp.toLp 2 ![x, y]) *
              ((∑ p : Fin m × Fin m, v p * q1CellDx k l p x₀ h y) ^ 2 +
               (∑ p : Fin m × Fin m, v p * q1CellDy k l p x₀ h x) ^ 2) := by
  let K : Fin (m + 1) → Fin (m + 1) → (Fin m × Fin m) → (Fin m × Fin m) → ℝ → ℝ → ℝ :=
    fun k l p q x y ↦ a (pt2 x y) * (q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
      q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x)
  have hK : ∀ k l p q, ContinuousOn (fun z : ℝ × ℝ ↦ K k l p q z.1 z.2) (box x₀ h k.val l.val) :=
    fun k l p q ↦ (ha.comp cont_toLp2.continuousOn (box_mapsTo_closed hh k l)).mul
      ((((continuous_q1CellDx k l p x₀ h).comp continuous_snd).mul
        ((continuous_q1CellDx k l q x₀ h).comp continuous_snd)).add
       (((continuous_q1CellDy k l p x₀ h).comp continuous_fst).mul
        ((continuous_q1CellDy k l q x₀ h).comp continuous_fst))).continuousOn
  rw [q1VarStiffness2D_def, dotProduct_mulVec_cellSum hh K hK v]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [cInt]; congr 1; ext x; congr 1; ext y
  have hsq : ∀ f : Fin m × Fin m → ℝ, (∑ p, v p * f p) ^ 2 =
      ∑ p, ∑ q, v p * (v q * (f p * f q)) := fun f ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsq (fun p ↦ q1CellDx k l p x₀ h y), hsq (fun p ↦ q1CellDy k l p x₀ h x),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by dsimp [K]; ring

private lemma eq_zero_of_sum_cellHatDeriv1D_eq_zero (hh : h ≠ 0) (w : Fin m → ℝ)
    (h0 : ∀ k : Fin (m + 1), ∑ i : Fin m, w i * cellHatDeriv1D k i h = 0) (i : Fin m) :
    w i = 0 := by
  have hind : ∀ n : ℕ, (hn : n < m) → w ⟨n, hn⟩ = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro hn; have hz := h0 0
      rw [Finset.sum_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)] at hz
      · simp only [cellHatDeriv1D_def, Fin.val_zero, ite_true] at hz
        exact (mul_eq_zero.mp hz).resolve_right (inv_ne_zero hh)
      · intro j _ hj; have : j.val ≠ 0 := fun e ↦ hj (Fin.ext e); simp [cellHatDeriv1D_def, this]
    | succ n ih =>
      intro hn; have hz := h0 ⟨n + 1, Nat.lt_succ_of_lt hn⟩
      rw [Finset.sum_eq_single_of_mem ⟨n + 1, hn⟩ (Finset.mem_univ _)] at hz
      · simp only [cellHatDeriv1D_def, ite_true] at hz
        exact (mul_eq_zero.mp hz).resolve_right (inv_ne_zero hh)
      · intro j _ hj; by_cases h1 : j.val = n
        · rw [show j = ⟨n, Nat.lt_of_succ_lt hn⟩ from Fin.ext h1, ih (Nat.lt_of_succ_lt hn),
            zero_mul]
        · have hne1 : j.val ≠ n + 1 := fun e ↦ hj (Fin.ext e)
          have hne2 : j.val + 1 ≠ n + 1 := by omega
          simp only [cellHatDeriv1D_def, hne1, hne2, ite_false, mul_zero]
  exact hind i.val i.isLt

/-- **Positive definiteness of `Matrix.q1VarStiffness2D`**: if `0 < h`, `a` is continuous on
`q1ClosedSquare m x₀ h`, and `0 < a z` on `q1OpenSquare m x₀ h`, then
`(q1VarStiffness2D m x₀ h a).PosDef`. -/
theorem posDef_q1VarStiffness2D (hh : 0 < h) (ha_cont : ContinuousOn a (q1ClosedSquare m x₀ h))
    (ha_pos : ∀ z ∈ q1OpenSquare m x₀ h, 0 < a z) : (q1VarStiffness2D m x₀ h a).PosDef := by
  have ha_nn := closed_nonneg_of_open_pos hh ha_cont ha_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHerm_of_symm (isSymm_q1VarStiffness2D m x₀ h a), fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_q1VarStiffness2D hh.le ha_cont v]
  let E : Fin (m + 1) → Fin (m + 1) → ℝ → ℝ → ℝ := fun k l x y ↦ a (pt2 x y) *
    ((∑ p : Fin m × Fin m, v p * q1CellDx k l p x₀ h y) ^ 2 +
     (∑ p : Fin m × Fin m, v p * q1CellDy k l p x₀ h x) ^ 2)
  have hEnn : ∀ k l x y, x ∈ seg x₀ h k.val → y ∈ seg x₀ h l.val → 0 ≤ E k l x y :=
    fun k l x y hx hy ↦ mul_nonneg (ha_nn _ <| box_mapsTo_closed hh.le k l (mk_mem_prod hx hy))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcell_nn : ∀ k l : Fin (m + 1), 0 ≤ cInt x₀ h k.val l.val (E k l) := fun k l ↦
    int_int_nn (gridNode1D_mono x₀ hh.le (Nat.le_succ _))
      (gridNode1D_mono x₀ hh.le (Nat.le_succ _)) fun x hx y hy ↦ hEnn k l x y hx hy
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hcell_nn k l)
    fun hzero ↦ hv ?_
  have hdx0 : ∀ (k : Fin (m + 1)) (j : Fin m), ∑ i : Fin m, v (i, j) * cellHatDeriv1D k i h = 0 :=
    fun k j ↦ by
      set l : Fin (m + 1) := j.castSucc
      have hcz : cInt x₀ h k.val l.val (E k l) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hcell_nn k l').mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
            Finset.sum_nonneg fun l' _ ↦ hcell_nn k' l').mp hzero.symm k (Finset.mem_univ _))
          l (Finset.mem_univ _)
      have hklt : gridNode1D x₀ h k.val < gridNode1D x₀ h (k.val + 1) :=
        gridNode1D_strictMono x₀ hh (lt_add_one k.val)
      have hllt : gridNode1D x₀ h l.val < gridNode1D x₀ h (l.val + 1) :=
        gridNode1D_strictMono x₀ hh (lt_add_one l.val)
      have hcontE : ContinuousOn (fun z : ℝ × ℝ ↦ E k l z.1 z.2) (box x₀ h k.val l.val) :=
        (ha_cont.comp cont_toLp2.continuousOn (box_mapsTo_closed hh.le k l)).mul <|
          ((contOn_sum Finset.univ fun p _ ↦ continuousOn_const.mul
            ((continuous_q1CellDx k l p x₀ h).comp continuous_snd).continuousOn).pow 2).add
          ((contOn_sum Finset.univ fun p _ ↦ continuousOn_const.mul
            ((continuous_q1CellDy k l p x₀ h).comp continuous_fst).continuousOn).pow 2)
      have hpt :=
        eq_zero_of_int_int_eq_zero hklt hllt hcontE (fun x hx y hy ↦ hEnn k l x y hx hy) hcz
      let xm := (gridNode1D x₀ h k.val + gridNode1D x₀ h (k.val + 1)) / 2
      have hxm : xm ∈ Ioo (gridNode1D x₀ h k.val) (gridNode1D x₀ h (k.val + 1)) := by
        dsimp only [xm]; constructor <;> linarith [hklt]
      let g : ℝ → ℝ := fun y ↦ ∑ p : Fin m × Fin m, v p * q1CellDx k l p x₀ h y
      have hg0 : ∀ y ∈ Ioo (gridNode1D x₀ h l.val) (gridNode1D x₀ h (l.val + 1)), g y = 0 :=
        fun y hy ↦ by
          have hs0 := (mul_eq_zero.mp (hpt xm hxm y hy)).resolve_left
            (ha_pos _ (interior_mem_open hh k l hxm hy)).ne'
          have : 0 ≤ g y ^ 2 := sq_nonneg _
          have : 0 ≤ (∑ p : Fin m × Fin m, v p * q1CellDy k l p x₀ h xm) ^ 2 := sq_nonneg _
          exact sq_eq_zero_iff.mp (by linarith)
      have hgc : Continuous g := continuousOn_univ.mp <| contOn_sum Finset.univ
        fun p _ ↦ continuousOn_const.mul (continuous_q1CellDx k l p x₀ h).continuousOn
      obtain ⟨u, hum, hut⟩ := mem_closure_iff_seq_limit.mp <| by
        rw [closure_Ioo hllt.ne]; exact right_mem_Icc.mpr hllt.le
      have hgend : g (gridNode1D x₀ h (l.val + 1)) = 0 := tendsto_nhds_unique
        (hgc.continuousAt.tendsto.comp hut)
        (tendsto_const_nhds.congr fun n ↦ (hg0 (u n) (hum n)).symm)
      have heval : g (gridNode1D x₀ h (l.val + 1)) =
          ∑ i : Fin m, v (i, j) * cellHatDeriv1D k i h := by
        simp only [g, Fintype.sum_prod_type, q1CellDx_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · rw [cellHat1D_right l j hh.ne']; simp [l]
        · intro j' _ hj'; rw [cellHat1D_right l j' hh.ne']
          have : j'.val ≠ l.val := fun e ↦ hj' (Fin.ext (by simpa [l] using e)); simp [this]
      rwa [heval] at hgend
  ext ⟨i, j⟩
  exact eq_zero_of_sum_cellHatDeriv1D_eq_zero hh.ne' (fun i' ↦ v (i', j)) (fun k ↦ hdx0 k j) i

end VarStiffness2D

/-! ### 2D `Q_1` Galerkin Advection Matrix and Divergence-Free Skew-Symmetry -/

section Advection2D

section Explicit
variable (m : ℕ) (x₀ h : ℝ) (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))

/-- 2D `Q_1` bilinear Galerkin advection matrix:
`(A_w)_{p, q} = ∑_{k, l} ∫∫ (w · ∇ φ_q) φ_p dy dx`. -/
noncomputable def q1Advection2D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
      ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
        (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l q x₀ h y +
         w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l q x₀ h x) *
          q1CellVal k l p x₀ h x y

theorem q1Advection2D_def : q1Advection2D m x₀ h w =
    Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
        ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l q x₀ h y +
           w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l q x₀ h x) *
            q1CellVal k l p x₀ h x y := by rfl

@[simp, grind =] theorem q1Advection2D_apply (p q : Fin m × Fin m) :
    q1Advection2D m x₀ h w p q = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
        ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l q x₀ h y +
           w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l q x₀ h x) *
            q1CellVal k l p x₀ h x y := by rfl

theorem q1Advection2D_zero : q1Advection2D m x₀ h 0 = 0 := by
  ext p q; simp [q1Advection2D_apply]

/-- Divergence-free velocity field predicate on `[x₀, x₀ + (m + 1) h]²`. -/
def IsDivFreeVelocity2D : Prop :=
  ContinuousOn w (q1ClosedSquare m x₀ h) ∧
  ∃ dw₀ dw₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContinuousOn dw₀ (q1ClosedSquare m x₀ h) ∧
    ContinuousOn dw₁ (q1ClosedSquare m x₀ h) ∧
    (∀ z ∈ q1OpenSquare m x₀ h,
      HasDerivAt (fun t ↦ w (WithLp.toLp 2 ![t, z 1]) 0) (dw₀ z) (z 0)) ∧
    (∀ z ∈ q1OpenSquare m x₀ h,
      HasDerivAt (fun t ↦ w (WithLp.toLp 2 ![z 0, t]) 1) (dw₁ z) (z 1)) ∧
    (∀ z ∈ q1OpenSquare m x₀ h, dw₀ z + dw₁ z = 0)

theorem isDivFreeVelocity2D_def :
    IsDivFreeVelocity2D m x₀ h w = (ContinuousOn w (q1ClosedSquare m x₀ h) ∧
      ∃ dw₀ dw₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn dw₀ (q1ClosedSquare m x₀ h) ∧
        ContinuousOn dw₁ (q1ClosedSquare m x₀ h) ∧
        (∀ z ∈ q1OpenSquare m x₀ h,
          HasDerivAt (fun t ↦ w (WithLp.toLp 2 ![t, z 1]) 0) (dw₀ z) (z 0)) ∧
        (∀ z ∈ q1OpenSquare m x₀ h,
          HasDerivAt (fun t ↦ w (WithLp.toLp 2 ![z 0, t]) 1) (dw₁ z) (z 1)) ∧
        (∀ z ∈ q1OpenSquare m x₀ h, dw₀ z + dw₁ z = 0)) := by rfl

@[simp, grind =] theorem isDivFreeVelocity2D_iff :
    IsDivFreeVelocity2D m x₀ h w ↔ (ContinuousOn w (q1ClosedSquare m x₀ h) ∧
      ∃ dw₀ dw₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn dw₀ (q1ClosedSquare m x₀ h) ∧
        ContinuousOn dw₁ (q1ClosedSquare m x₀ h) ∧
        (∀ z ∈ q1OpenSquare m x₀ h,
          HasDerivAt (fun t ↦ w (WithLp.toLp 2 ![t, z 1]) 0) (dw₀ z) (z 0)) ∧
        (∀ z ∈ q1OpenSquare m x₀ h,
          HasDerivAt (fun t ↦ w (WithLp.toLp 2 ![z 0, t]) 1) (dw₁ z) (z 1)) ∧
        (∀ z ∈ q1OpenSquare m x₀ h, dw₀ z + dw₁ z = 0)) := Iff.rfl

/-- Every constant velocity field is divergence-free on `q1ClosedSquare m x₀ h`. -/
theorem isDivFreeVelocity2D_const (c : EuclideanSpace ℝ (Fin 2)) :
    IsDivFreeVelocity2D m x₀ h (fun _ ↦ c) :=
  ⟨continuousOn_const, 0, 0, continuousOn_const, continuousOn_const,
    fun z _ ↦ hasDerivAt_const (z 0) (c 0), fun z _ ↦ hasDerivAt_const (z 1) (c 1),
    fun _ _ ↦ by simp⟩

private lemma support_q1Advection2D {m : ℕ} {x₀ h : ℝ} {w : E2 → E2} {p q : Fin m × Fin m}
    (hne : q1Advection2D m x₀ h w p q ≠ 0) : ninePointAdj p q :=
  ninePoint_of_cellSum (by rwa [q1Advection2D_apply] at hne) fun _ _ _ _ hnz ↦
    ⟨q1CellVal_supp (right_ne_zero_of_mul hnz), linGrad_supp (left_ne_zero_of_mul hnz)⟩

/-- **9-point stencil sparsity bound for `Matrix.q1Advection2D`**: `‖A_w‖₀ ≤ 9 m²`. -/
theorem entryZeroNorm_q1Advection2D_le :
    (q1Advection2D m x₀ h w).entryZeroNorm ≤ 9 * (m * m) :=
  entryZeroNorm_le_ninePoint fun _ _ h ↦ support_q1Advection2D h

end Explicit

variable {m : ℕ} {x₀ h : ℝ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

theorem IsDivFreeVelocity2D.continuousOn (hw : IsDivFreeVelocity2D m x₀ h w) :
    ContinuousOn w (q1ClosedSquare m x₀ h) := hw.1

private lemma cont_w_coord (hh : 0 ≤ h) (hw : ContinuousOn w (q1ClosedSquare m x₀ h))
    (k l : Fin (m + 1)) (idx : Fin 2) :
    ContinuousOn (fun z : ℝ × ℝ ↦ w (pt2 z.1 z.2) idx) (box x₀ h k.val l.val) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) idx).continuousOn.comp hw (mapsTo_univ _ _)).comp
    cont_toLp2.continuousOn (box_mapsTo_closed hh k l)

private lemma hasDerivAt_mul3 {f g r : ℝ → ℝ} {f' g' r' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hr : HasDerivAt r r' x) :
    HasDerivAt (fun t ↦ f t * g t * r t) (f' * g x * r x + f x * (g' * r x + g x * r')) x := by
  convert (hf.mul hg).mul hr using 1; dsimp only [Pi.mul_apply]; ring

/-- **Exact skew-symmetry of `Matrix.q1Advection2D` for divergence-free velocity fields** via
cell-by-cell FTC integration by parts and interior-edge flux telescoping. -/
theorem transpose_q1Advection2D_of_divFree (hh : 0 ≤ h) (hw : IsDivFreeVelocity2D m x₀ h w) :
    (q1Advection2D m x₀ h w)ᵀ = -q1Advection2D m x₀ h w := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · ext p q; simp [q1Advection2D_apply, gridNode1D_succ]
  obtain ⟨hwc, dw₀, dw₁, hdw₀, hdw₁, hder0, hder1, hdiv⟩ := hw
  ext p q; rw [transpose_apply, Matrix.neg_apply, eq_neg_iff_add_eq_zero]
  simp only [q1Advection2D_apply, ← Finset.sum_add_distrib]
  let X : Fin (m + 1) → Fin (m + 1) → ℝ → ℝ → ℝ := fun k l x y ↦
    dw₀ (pt2 x y) * q1CellVal k l p x₀ h x y * q1CellVal k l q x₀ h x y +
      w (pt2 x y) 0 * (q1CellDx k l p x₀ h y * q1CellVal k l q x₀ h x y +
        q1CellVal k l p x₀ h x y * q1CellDx k l q x₀ h y)
  let Y : Fin (m + 1) → Fin (m + 1) → ℝ → ℝ → ℝ := fun k l x y ↦
    dw₁ (pt2 x y) * q1CellVal k l p x₀ h x y * q1CellVal k l q x₀ h x y +
      w (pt2 x y) 1 * (q1CellDy k l p x₀ h x * q1CellVal k l q x₀ h x y +
        q1CellVal k l p x₀ h x y * q1CellDy k l q x₀ h x)
  have hcX : ∀ k l, ContinuousOn (fun z : ℝ × ℝ ↦ X k l z.1 z.2) (box x₀ h k.val l.val) := fun k l ↦
    (((hdw₀.comp cont_toLp2.continuousOn (box_mapsTo_closed hh_pos.le k l)).mul
      (continuous_q1CellVal k l p x₀ h).continuousOn).mul
      (continuous_q1CellVal k l q x₀ h).continuousOn).add
      ((cont_w_coord hh_pos.le hwc k l 0).mul
        ((((continuous_q1CellDx k l p x₀ h).comp continuous_snd).continuousOn.mul
          (continuous_q1CellVal k l q x₀ h).continuousOn).add
         ((continuous_q1CellVal k l p x₀ h).continuousOn.mul
          ((continuous_q1CellDx k l q x₀ h).comp continuous_snd).continuousOn)))
  have hcY : ∀ k l, ContinuousOn (fun z : ℝ × ℝ ↦ Y k l z.1 z.2) (box x₀ h k.val l.val) := fun k l ↦
    (((hdw₁.comp cont_toLp2.continuousOn (box_mapsTo_closed hh_pos.le k l)).mul
      (continuous_q1CellVal k l p x₀ h).continuousOn).mul
      (continuous_q1CellVal k l q x₀ h).continuousOn).add
      ((cont_w_coord hh_pos.le hwc k l 1).mul
        ((((continuous_q1CellDy k l p x₀ h).comp continuous_fst).continuousOn.mul
          (continuous_q1CellVal k l q x₀ h).continuousOn).add
         ((continuous_q1CellVal k l p x₀ h).continuousOn.mul
          ((continuous_q1CellDy k l q x₀ h).comp continuous_fst).continuousOn)))
  have hsplit : ∀ k l : Fin (m + 1),
      cInt x₀ h k.val l.val (fun x y ↦ (w (pt2 x y) 0 * q1CellDx k l p x₀ h y +
        w (pt2 x y) 1 * q1CellDy k l p x₀ h x) * q1CellVal k l q x₀ h x y) +
      cInt x₀ h k.val l.val (fun x y ↦ (w (pt2 x y) 0 * q1CellDx k l q x₀ h y +
        w (pt2 x y) 1 * q1CellDy k l q x₀ h x) * q1CellVal k l p x₀ h x y) =
      cInt x₀ h k.val l.val (X k l) + cInt x₀ h k.val l.val (Y k l) := fun k l ↦ by
    have hk := gridNode1D_mono x₀ hh_pos.le (Nat.le_succ k.val)
    have hl := gridNode1D_mono x₀ hh_pos.le (Nat.le_succ l.val)
    have hcA : ∀ a b : Fin m × Fin m, ContinuousOn (fun z : ℝ × ℝ ↦
        (w (pt2 z.1 z.2) 0 * q1CellDx k l a x₀ h z.2 +
         w (pt2 z.1 z.2) 1 * q1CellDy k l a x₀ h z.1) *
         q1CellVal k l b x₀ h z.1 z.2) (box x₀ h k.val l.val) := fun a b ↦
      (((cont_w_coord hh_pos.le hwc k l 0).mul
        ((continuous_q1CellDx k l a x₀ h).comp continuous_snd).continuousOn).add
       ((cont_w_coord hh_pos.le hwc k l 1).mul
        ((continuous_q1CellDy k l a x₀ h).comp continuous_fst).continuousOn)).mul
        (continuous_q1CellVal k l b x₀ h).continuousOn
    rw [← int_int_add hk hl (hcA p q) (hcA q p), ← int_int_add hk hl (hcX k l) (hcY k l)]
    refine int_congr_Ioo hk fun x hx ↦ int_congr_Ioo hl fun y hy ↦ ?_
    dsimp [X, Y]; linear_combination -q1CellVal k l p x₀ h x y * q1CellVal k l q x₀ h x y *
      hdiv _ (interior_mem_open hh_pos k l hx hy)
  have hsumX : ∀ l : Fin (m + 1), ∑ k : Fin (m + 1), cInt x₀ h k.val l.val (X k l) = 0 := fun l ↦ by
    have hl := gridNode1D_mono x₀ hh_pos.le (Nat.le_succ l.val)
    rw [Finset.sum_congr rfl fun k _ ↦
      int_int_swap (gridNode1D_mono x₀ hh_pos.le (Nat.le_succ k.val)) hl (hcX k l)]
    exact sum_deriv_telescope hh_pos hl
      (fun k x y ↦ w (pt2 x y) 0 * q1CellVal k l p x₀ h x y * q1CellVal k l q x₀ h x y)
      (fun k ↦ X k l)
      (fun n y ↦ w (pt2 (gridNode1D x₀ h n) y) 0 * (nodeInd n p.1 * cellHat1D l p.2 x₀ h y) *
        (nodeInd n q.1 * cellHat1D l q.2 x₀ h y))
      (fun k ↦ (((cont_w_coord hh_pos.le hwc k l 0).mul
        (continuous_q1CellVal k l p x₀ h).continuousOn).mul
        (continuous_q1CellVal k l q x₀ h).continuousOn)) (fun k ↦ hcX k l)
      (fun k x hx y hy ↦ hasDerivAt_mul3
        (by simpa using hder0 _ (interior_mem_open hh_pos k l hx hy))
        (hasDerivAt_q1CellVal_x k l p x₀ h x y) (hasDerivAt_q1CellVal_x k l q x₀ h x y))
      (fun k _ _ ↦ by simp only [q1CellVal_def, cellHat1D_left k _ hh_pos.ne', nodeInd])
      (fun k _ _ ↦ by simp only [q1CellVal_def, cellHat1D_right_nodeInd k _ hh_pos.ne'])
      (fun n hn ↦ by
        have hseg : ContinuousOn (fun y : ℝ ↦ w (pt2 (gridNode1D x₀ h n) y) 0)
            (seg x₀ h l.val) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn.comp hwc
            (mapsTo_univ _ _)).comp
            (cont_toLp2.comp (continuous_const.prodMk continuous_id)).continuousOn
            (fun y (hy : y ∈ seg x₀ h l.val) ↦
              ⟨⟨node_ge hh_pos.le n, gridNode1D_mono x₀ hh_pos.le hn⟩,
               ⟨(node_ge hh_pos.le l.val).trans hy.1,
                hy.2.trans (gridNode1D_mono x₀ hh_pos.le (Nat.succ_le_of_lt l.isLt))⟩⟩)
        exact (hseg.mul (continuousOn_const.mul (continuous_cellHat1D l p.2 x₀ h).continuousOn)).mul
          (continuousOn_const.mul (continuous_cellHat1D l q.2 x₀ h).continuousOn))
      (fun _ ↦ by simp [nodeInd]) (fun _ ↦ by simp [nodeInd, p.1.isLt.ne])
  have hsumY : ∀ k : Fin (m + 1), ∑ l : Fin (m + 1), cInt x₀ h k.val l.val (Y k l) = 0 := fun k ↦
    sum_deriv_telescope hh_pos (gridNode1D_mono x₀ hh_pos.le (Nat.le_succ k.val))
      (fun l y x ↦ w (pt2 x y) 1 * q1CellVal k l p x₀ h x y * q1CellVal k l q x₀ h x y)
      (fun l y x ↦ Y k l x y)
      (fun n x ↦ w (pt2 x (gridNode1D x₀ h n)) 1 * (cellHat1D k p.1 x₀ h x * nodeInd n p.2) *
        (cellHat1D k q.1 x₀ h x * nodeInd n q.2))
      (fun l ↦ (((cont_w_coord hh_pos.le hwc k l 1).mul
        (continuous_q1CellVal k l p x₀ h).continuousOn).mul
        (continuous_q1CellVal k l q x₀ h).continuousOn).comp continuous_swap.continuousOn
        fun _ h ↦ ⟨h.2, h.1⟩)
      (fun l ↦ (hcY k l).comp continuous_swap.continuousOn fun _ h ↦ ⟨h.2, h.1⟩)
      (fun l y hy x hx ↦ hasDerivAt_mul3
        (by simpa using hder1 _ (interior_mem_open hh_pos k l hx hy))
        (hasDerivAt_q1CellVal_y k l p x₀ h x y) (hasDerivAt_q1CellVal_y k l q x₀ h x y))
      (fun l _ _ ↦ by simp only [q1CellVal_def, cellHat1D_left l _ hh_pos.ne', nodeInd])
      (fun l _ _ ↦ by simp only [q1CellVal_def, cellHat1D_right_nodeInd l _ hh_pos.ne'])
      (fun n hn ↦ by
        have hseg : ContinuousOn (fun x : ℝ ↦ w (pt2 x (gridNode1D x₀ h n)) 1)
            (seg x₀ h k.val) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn.comp hwc
            (mapsTo_univ _ _)).comp
            (cont_toLp2.comp (continuous_id.prodMk continuous_const)).continuousOn
            (fun x (hx : x ∈ seg x₀ h k.val) ↦ ⟨⟨(node_ge hh_pos.le k.val).trans hx.1,
              hx.2.trans (gridNode1D_mono x₀ hh_pos.le (Nat.succ_le_of_lt k.isLt))⟩,
              ⟨node_ge hh_pos.le n, gridNode1D_mono x₀ hh_pos.le hn⟩⟩)
        exact (hseg.mul ((continuous_cellHat1D k p.1 x₀ h).continuousOn.mul continuousOn_const)).mul
          ((continuous_cellHat1D k q.1 x₀ h).continuousOn.mul continuousOn_const))
      (fun _ ↦ by simp [nodeInd]) (fun _ ↦ by simp [nodeInd, p.2.isLt.ne])
  change ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), (_ + _) = 0
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [hsumX, hsumY, Finset.sum_const_zero, add_zero]

/-- Skew-symmetry quadratic identity: `v ⬝ᵥ (q1Advection2D m x₀ h w *ᵥ v) = 0`. -/
theorem dotProduct_q1Advection2D_self (hh : 0 ≤ h) (hw : IsDivFreeVelocity2D m x₀ h w)
    (v : Fin m × Fin m → ℝ) : v ⬝ᵥ (q1Advection2D m x₀ h w *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (q1Advection2D m x₀ h w *ᵥ v) =
      v ⬝ᵥ ((q1Advection2D m x₀ h w)ᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [transpose_q1Advection2D_of_divFree hh hw, neg_mulVec, dotProduct_neg] at h1; linarith

end Advection2D

/-! ### SUPG Streamline-Diffusion Stabilization and Combined Operator -/

section SUPG2D

section Explicit
variable (m : ℕ) (x₀ h : ℝ) (a τSupg : EuclideanSpace ℝ (Fin 2) → ℝ)
variable (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))

/-- SUPG streamline-diffusion stabilization matrix:
`(S_{τ, w})_{p, q} = ∑_{k, l} ∫∫ τ(x, y) (w · ∇ φ_p)(w · ∇ φ_q) dy dx`. -/
noncomputable def q1StreamlineDiff2D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
      ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
        τSupg (WithLp.toLp 2 ![x, y]) *
          (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l p x₀ h y +
           w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l p x₀ h x) *
          (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l q x₀ h y +
           w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l q x₀ h x)

theorem q1StreamlineDiff2D_def : q1StreamlineDiff2D m x₀ h τSupg w =
    Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
        ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          τSupg (WithLp.toLp 2 ![x, y]) *
            (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l p x₀ h y +
             w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l p x₀ h x) *
            (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l q x₀ h y +
             w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l q x₀ h x) := by rfl

@[simp, grind =] theorem q1StreamlineDiff2D_apply (p q : Fin m × Fin m) :
    q1StreamlineDiff2D m x₀ h τSupg w p q = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
        ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
          τSupg (WithLp.toLp 2 ![x, y]) *
            (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l p x₀ h y +
             w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l p x₀ h x) *
            (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l q x₀ h y +
             w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l q x₀ h x) := by rfl

/-- `Matrix.q1StreamlineDiff2D` is unconditionally symmetric. -/
theorem isSymm_q1StreamlineDiff2D : (q1StreamlineDiff2D m x₀ h τSupg w).IsSymm :=
  IsSymm.ext fun p q ↦ by
    simp only [q1StreamlineDiff2D_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; ext x; congr 1; ext y; ring

theorem transpose_q1StreamlineDiff2D :
    (q1StreamlineDiff2D m x₀ h τSupg w)ᵀ = q1StreamlineDiff2D m x₀ h τSupg w :=
  (isSymm_q1StreamlineDiff2D m x₀ h τSupg w).eq
theorem q1StreamlineDiff2D_zero_left : q1StreamlineDiff2D m x₀ h 0 w = 0 := by
  ext p q; simp [q1StreamlineDiff2D_apply]
theorem q1StreamlineDiff2D_zero_right : q1StreamlineDiff2D m x₀ h τSupg 0 = 0 := by
  ext p q; simp [q1StreamlineDiff2D_apply]

private lemma support_q1StreamlineDiff2D {m : ℕ} {x₀ h : ℝ} {τSupg : E2 → ℝ} {w : E2 → E2}
    {p q : Fin m × Fin m} (hne : q1StreamlineDiff2D m x₀ h τSupg w p q ≠ 0) : ninePointAdj p q :=
  ninePoint_of_cellSum (by rwa [q1StreamlineDiff2D_apply] at hne) fun _ _ _ _ hnz ↦
    ⟨linGrad_supp (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)),
     linGrad_supp (right_ne_zero_of_mul hnz)⟩

/-- **9-point stencil sparsity bound for `Matrix.q1StreamlineDiff2D`**: `‖S_{τ,w}‖₀ ≤ 9 m²`. -/
theorem entryZeroNorm_q1StreamlineDiff2D_le :
    (q1StreamlineDiff2D m x₀ h τSupg w).entryZeroNorm ≤ 9 * (m * m) :=
  entryZeroNorm_le_ninePoint fun _ _ h ↦ support_q1StreamlineDiff2D h

/-- Combined 2D `Q_1` bilinear SUPG operator `K_a + A_w + S_{τ, w}`. -/
noncomputable def q1SUPG2D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  q1VarStiffness2D m x₀ h a + q1Advection2D m x₀ h w + q1StreamlineDiff2D m x₀ h τSupg w
theorem q1SUPG2D_def : q1SUPG2D m x₀ h a τSupg w =
    q1VarStiffness2D m x₀ h a + q1Advection2D m x₀ h w +
      q1StreamlineDiff2D m x₀ h τSupg w := by rfl
@[simp, grind =] theorem q1SUPG2D_apply (p q : Fin m × Fin m) :
    q1SUPG2D m x₀ h a τSupg w p q = q1VarStiffness2D m x₀ h a p q + q1Advection2D m x₀ h w p q +
      q1StreamlineDiff2D m x₀ h τSupg w p q := by rfl
theorem q1SUPG2D_zero_velocity : q1SUPG2D m x₀ h a τSupg 0 = q1VarStiffness2D m x₀ h a := by
  rw [q1SUPG2D_def, q1Advection2D_zero, q1StreamlineDiff2D_zero_right, add_zero, add_zero]

/-- **9-point stencil sparsity bound for `Matrix.q1SUPG2D`**: `‖L_SUPG‖₀ ≤ 9 m²`. -/
theorem entryZeroNorm_q1SUPG2D_le :
    (q1SUPG2D m x₀ h a τSupg w).entryZeroNorm ≤ 9 * (m * m) := by
  refine entryZeroNorm_le_ninePoint fun p q hne ↦ ?_; rw [q1SUPG2D_apply] at hne
  by_cases h1 : q1VarStiffness2D m x₀ h a p q ≠ 0
  · exact support_q1VarStiffness2D h1
  · by_cases h2 : q1Advection2D m x₀ h w p q ≠ 0
    · exact support_q1Advection2D h2
    · push Not at h1 h2; rw [h1, h2, add_zero, zero_add] at hne
      exact support_q1StreamlineDiff2D hne

end Explicit

variable {m : ℕ} {x₀ h : ℝ} {a τSupg : EuclideanSpace ℝ (Fin 2) → ℝ}
variable {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- Streamline-diffusion quadratic form identity for continuous `τSupg` and `w`. -/
theorem dotProduct_mulVec_q1StreamlineDiff2D (hh : 0 ≤ h)
    (hτ : ContinuousOn τSupg (q1ClosedSquare m x₀ h)) (hw : ContinuousOn w (q1ClosedSquare m x₀ h))
    (v : Fin m × Fin m → ℝ) : v ⬝ᵥ (q1StreamlineDiff2D m x₀ h τSupg w *ᵥ v) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ x in gridNode1D x₀ h k.val..gridNode1D x₀ h (k.val + 1),
          ∫ y in gridNode1D x₀ h l.val..gridNode1D x₀ h (l.val + 1),
            τSupg (WithLp.toLp 2 ![x, y]) *
              (∑ p : Fin m × Fin m, v p * (w (WithLp.toLp 2 ![x, y]) 0 * q1CellDx k l p x₀ h y +
                w (WithLp.toLp 2 ![x, y]) 1 * q1CellDy k l p x₀ h x)) ^ 2 := by
  let K : Fin (m + 1) → Fin (m + 1) → (Fin m × Fin m) → (Fin m × Fin m) → ℝ → ℝ → ℝ :=
    fun k l p q x y ↦ τSupg (pt2 x y) *
      (w (pt2 x y) 0 * q1CellDx k l p x₀ h y + w (pt2 x y) 1 * q1CellDy k l p x₀ h x) *
      (w (pt2 x y) 0 * q1CellDx k l q x₀ h y + w (pt2 x y) 1 * q1CellDy k l q x₀ h x)
  have hK : ∀ k l p q, ContinuousOn (fun z : ℝ × ℝ ↦ K k l p q z.1 z.2) (box x₀ h k.val l.val) :=
    fun k l p q ↦ by
      have hg : ∀ r, ContinuousOn (fun z : ℝ × ℝ ↦
          w (pt2 z.1 z.2) 0 * q1CellDx k l r x₀ h z.2 +
          w (pt2 z.1 z.2) 1 * q1CellDy k l r x₀ h z.1) (box x₀ h k.val l.val) := fun r ↦
        ((cont_w_coord hh hw k l 0).mul
          ((continuous_q1CellDx k l r x₀ h).comp continuous_snd).continuousOn).add
          ((cont_w_coord hh hw k l 1).mul
          ((continuous_q1CellDy k l r x₀ h).comp continuous_fst).continuousOn)
      exact ((hτ.comp cont_toLp2.continuousOn (box_mapsTo_closed hh k l)).mul (hg p)).mul (hg q)
  rw [q1StreamlineDiff2D_def, dotProduct_mulVec_cellSum hh K hK v]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [cInt]; congr 1; ext x; congr 1; ext y; rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by dsimp [K]; ring

/-- Positive semidefiniteness of `Matrix.q1StreamlineDiff2D` for continuous `τSupg ≥ 0` and `w`. -/
theorem posSemidef_q1StreamlineDiff2D (hh : 0 ≤ h)
    (hτ_cont : ContinuousOn τSupg (q1ClosedSquare m x₀ h))
    (hτ_nn : ∀ z ∈ q1ClosedSquare m x₀ h, 0 ≤ τSupg z)
    (hw_cont : ContinuousOn w (q1ClosedSquare m x₀ h)) :
    (q1StreamlineDiff2D m x₀ h τSupg w).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHerm_of_symm (isSymm_q1StreamlineDiff2D m x₀ h τSupg w), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_q1StreamlineDiff2D hh hτ_cont hw_cont v]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    int_int_nn (gridNode1D_mono x₀ hh (Nat.le_succ _)) (gridNode1D_mono x₀ hh (Nat.le_succ _))
      fun x hx y hy ↦ mul_nonneg (hτ_nn _ <| box_mapsTo_closed hh k l (mk_mem_prod hx hy))
        (sq_nonneg _)

/-- Exact symmetric part of `Matrix.q1SUPG2D` for a divergence-free velocity field:
`(1 / 2) • (L + Lᵀ) = K_a + S_{τ, w}`. -/
theorem symmPart_q1SUPG2D_of_divFree (hh : 0 ≤ h) (a τSupg : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hw : IsDivFreeVelocity2D m x₀ h w) :
    (1 / 2 : ℝ) • (q1SUPG2D m x₀ h a τSupg w + (q1SUPG2D m x₀ h a τSupg w)ᵀ) =
      q1VarStiffness2D m x₀ h a + q1StreamlineDiff2D m x₀ h τSupg w := by
  rw [q1SUPG2D_def, transpose_add, transpose_add, transpose_q1VarStiffness2D,
    transpose_q1Advection2D_of_divFree hh hw, transpose_q1StreamlineDiff2D]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring

/-- Positive definiteness of the symmetric part of `Matrix.q1SUPG2D`. -/
theorem posDef_symmPart_q1SUPG2D (hh : 0 < h) (ha_cont : ContinuousOn a (q1ClosedSquare m x₀ h))
    (ha_pos : ∀ z ∈ q1OpenSquare m x₀ h, 0 < a z)
    (hτ_cont : ContinuousOn τSupg (q1ClosedSquare m x₀ h))
    (hτ_nn : ∀ z ∈ q1ClosedSquare m x₀ h, 0 ≤ τSupg z) (hw : IsDivFreeVelocity2D m x₀ h w) :
    ((1 / 2 : ℝ) • (q1SUPG2D m x₀ h a τSupg w + (q1SUPG2D m x₀ h a τSupg w)ᵀ)).PosDef := by
  rw [symmPart_q1SUPG2D_of_divFree hh.le a τSupg hw]
  exact (posDef_q1VarStiffness2D hh ha_cont ha_pos).add_posSemidef
    (posSemidef_q1StreamlineDiff2D hh.le hτ_cont hτ_nn hw.continuousOn)

/-- Strict accretivity of `Matrix.q1SUPG2D` via `PaperLib.Analysis.Matrix.NumericalRange`. -/
theorem isStrictlyAccretive_q1SUPG2D (hh : 0 < h) (ha_cont : ContinuousOn a (q1ClosedSquare m x₀ h))
    (ha_pos : ∀ z ∈ q1OpenSquare m x₀ h, 0 < a z)
    (hτ_cont : ContinuousOn τSupg (q1ClosedSquare m x₀ h))
    (hτ_nn : ∀ z ∈ q1ClosedSquare m x₀ h, 0 ≤ τSupg z) (hw : IsDivFreeVelocity2D m x₀ h w) :
    (q1SUPG2D m x₀ h a τSupg w).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_posDef_add_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simpa [smul_smul] using (posDef_symmPart_q1SUPG2D hh ha_cont ha_pos hτ_cont hτ_nn hw).smul
    (zero_lt_two : (0 : ℝ) < 2)

/-- Invertibility (`IsUnit`) of `Matrix.q1SUPG2D` via strict accretivity. -/
theorem isUnit_q1SUPG2D (hh : 0 < h) (ha_cont : ContinuousOn a (q1ClosedSquare m x₀ h))
    (ha_pos : ∀ z ∈ q1OpenSquare m x₀ h, 0 < a z)
    (hτ_cont : ContinuousOn τSupg (q1ClosedSquare m x₀ h))
    (hτ_nn : ∀ z ∈ q1ClosedSquare m x₀ h, 0 ≤ τSupg z) (hw : IsDivFreeVelocity2D m x₀ h w) :
    IsUnit (q1SUPG2D m x₀ h a τSupg w) :=
  (isStrictlyAccretive_q1SUPG2D hh ha_cont ha_pos hτ_cont hτ_nn hw).isUnit

end SUPG2D

/-! ### Concrete `m = 2` Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma not_posDef_of_eq_zero' {α : Type*} [Nonempty α] {A : Matrix α α ℝ} (hA : A = 0) :
    ¬ A.PosDef := fun hpd ↦ by
  rw [hA] at hpd
  have hpos := hpd.2 (x := Finsupp.single (Classical.arbitrary α) (1 : ℝ))
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp at hpos

/-- Positive witness at `m = 2, x₀ = 0, h = 1 / 3` with constant unit diffusion `a ≡ 1`, `τ ≡ 0`,
`w ≡ 0`: `q1SUPG2D` reduces identically to `q1Stiffness2D`, is positive definite, strictly
accretive, invertible, and obeys `‖L‖₀ ≤ 36`. -/
theorem q1SUPG2D_twoByTwo_const_witness :
    q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) 0 0 = q1Stiffness2D 2 (1 / 3) ∧
    (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) 0 0).PosDef ∧
    (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) 0 0).IsStrictlyAccretive ∧
    IsUnit (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) 0 0) ∧
    (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) 0 0).entryZeroNorm ≤ 36 := by
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have heq : q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) 0 0 = q1Stiffness2D 2 (1 / 3) := by
    rw [q1SUPG2D_zero_velocity, q1VarStiffness2D_const, one_smul]
  have hw := isDivFreeVelocity2D_const 2 0 (1 / 3) 0
  exact ⟨heq, heq ▸ posDef_q1Stiffness2D 2 hh,
    isStrictlyAccretive_q1SUPG2D hh continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const (fun _ _ ↦ le_rfl) hw,
    isUnit_q1SUPG2D hh continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const (fun _ _ ↦ le_rfl) hw,
    (entryZeroNorm_q1SUPG2D_le 2 0 (1 / 3) (fun _ ↦ 1) 0 0).trans (by norm_num)⟩

/-- Positive witness at `m = 2, x₀ = 0, h = 1 / 3` with non-constant hyperbolic straining velocity
`w(x, y) = (x, -y)` (`∂_x w₀ = 1`, `∂_y w₁ = -1`, `div w = 0`) and stabilization `τ ≡ 1 / 10`. -/
theorem q1SUPG2D_twoByTwo_straining_witness :
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0, -z 1]
    IsDivFreeVelocity2D 2 0 (1 / 3) w ∧
    (q1Advection2D 2 0 (1 / 3) w)ᵀ = -q1Advection2D 2 0 (1 / 3) w ∧
    (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) (fun _ ↦ 1 / 10) w).IsStrictlyAccretive ∧
    IsUnit (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) (fun _ ↦ 1 / 10) w) ∧
    (q1SUPG2D 2 0 (1 / 3) (fun _ ↦ 1) (fun _ ↦ 1 / 10) w).entryZeroNorm ≤ 36 := by
  intro w; have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hw_cont : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg
  have hw : IsDivFreeVelocity2D 2 0 (1 / 3) w := by
    refine ⟨hw_cont.continuousOn, fun _ ↦ 1, fun _ ↦ -1, continuousOn_const, continuousOn_const,
      fun z _ ↦ ?_, fun z _ ↦ ?_, fun _ _ ↦ by norm_num⟩
    · have h : (fun t ↦ w (pt2 t (z 1)) 0) = id := funext fun _ ↦ rfl
      rw [h]; exact hasDerivAt_id (z 0)
    · have h : (fun t ↦ w (pt2 (z 0) t) 1) = fun t ↦ -t := funext fun _ ↦ rfl
      rw [h]; exact (hasDerivAt_id (z 1)).neg
  exact ⟨hw, transpose_q1Advection2D_of_divFree hh.le hw,
    isStrictlyAccretive_q1SUPG2D hh continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const (fun _ _ ↦ by norm_num) hw,
    isUnit_q1SUPG2D hh continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const (fun _ _ ↦ by norm_num) hw,
    (entryZeroNorm_q1SUPG2D_le 2 0 (1 / 3) (fun _ ↦ 1) (fun _ ↦ 1 / 10) w).trans (by norm_num)⟩

/-- Sharpness counterexample at `m = 2`: vanishing diffusion `a ≡ 0` gives `q1VarStiffness2D = 0`,
not positive definite. -/
theorem q1VarStiffness2D_zero_not_posDef_two :
    q1VarStiffness2D 2 0 (1 / 3) 0 = 0 ∧ ¬ (q1VarStiffness2D 2 0 (1 / 3) 0).PosDef :=
  ⟨q1VarStiffness2D_zero 2 0 (1 / 3), not_posDef_of_eq_zero' (q1VarStiffness2D_zero 2 0 (1 / 3))⟩

/-- Sharpness counterexample at `m = 2`: degenerate mesh width `h = 0` gives `q1VarStiffness2D = 0`
even for unit diffusion `a ≡ 1`. -/
theorem q1VarStiffness2D_h_zero_not_posDef_two :
    q1VarStiffness2D 2 0 0 (fun _ ↦ 1) = 0 ∧ ¬ (q1VarStiffness2D 2 0 0 (fun _ ↦ 1)).PosDef := by
  have hzero : q1VarStiffness2D 2 0 0 (fun _ ↦ 1) = 0 := by
    ext p q; simp [q1VarStiffness2D_apply, gridNode1D_succ]
  exact ⟨hzero, not_posDef_of_eq_zero' hzero⟩

/-- Negative non-tautology witness at `m = 2, x₀ = 0, h = 1 / 3`: the purely expanding field
`w(x, y) = (x, 0)` has constant divergence `1 ≠ 0` on `(0, 1)²` and fails `IsDivFreeVelocity2D`. -/
theorem not_isDivFreeVelocity2D_twoByTwo_expanding :
    ¬ IsDivFreeVelocity2D 2 0 (1 / 3) (fun z ↦ WithLp.toLp 2 ![z 0, 0]) := by
  rintro ⟨_, dw₀, dw₁, _, _, hdw₀, hdw₁, hdiv⟩
  set z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hz₀ : z₀ ∈ q1OpenSquare 2 0 (1 / 3) := by
    rw [mem_q1OpenSquare_iff]; constructor <;> norm_num [z₀, gridNode1D_def]
  have h0 : dw₀ z₀ = 1 :=
    (hdw₀ z₀ hz₀).unique (by simpa [z₀] using hasDerivAt_id' (1 / 2 : ℝ))
  have h1 : dw₁ z₀ = 0 :=
    (hdw₁ z₀ hz₀).unique (by simpa [z₀] using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ))
  have hsum := hdiv z₀ hz₀
  linarith

end Witnesses

end Matrix
