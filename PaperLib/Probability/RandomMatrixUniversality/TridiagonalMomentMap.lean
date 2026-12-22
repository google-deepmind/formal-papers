module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tridiagonal Moment Map and Coordinate Packings for the Dumitriu--Edelman Jacobian

This module establishes the coordinate packings, simplex volume, Vandermonde product, and
tridiagonal moment-map half of the Dumitriu--Edelman change of variables:

* `ProbabilityTheory.tmVdmProd`: ordered Vandermonde product `∏_{i < j} (x i - x j)`
  with `@[simp]` base cases, scaling, permutation invariance of its square, and equality with
  `(Matrix.vandermonde x).det ^ 2`.
* `ProbabilityTheory.packTri`, `ProbabilityTheory.packSpec`: Lebesgue-measure-preserving packings
  of `(Fin (m + 1) → ℝ) × (Fin m → ℝ)` into `Fin (2 * m + 1) → ℝ`.
* `ProbabilityTheory.openSimplex` and `ProbabilityTheory.volume_openSimplex`: the open `m`-simplex
  has Lebesgue volume `(m ! : ℝ)⁻¹`.
* `ProbabilityTheory.triMomentMap`: the tridiagonal moment map `v ↦ ((T(v)^{k+1})_{0,0})`, its
  global differentiability, injectivity on `ProbabilityTheory.triDomain`, and exact lower-triangular
  Jacobian determinant `2 ^ m * ∏ j, b j ^ (4 * (m - j) - 1)`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Section 1: Vandermonde Product and Coordinate Packings -/

/-- Ordered Vandermonde product `∏_{i < j} (x i - x j)`, positive on strictly decreasing tuples. -/
def tmVdmProd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)

theorem vandermondeProd_eq_prod_Ioi {n : ℕ} (x : Fin n → ℝ) :
    tmVdmProd x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by rfl

@[simp] theorem vandermondeProd_zero (x : Fin 0 → ℝ) : tmVdmProd x = 1 := by
  simp [tmVdmProd]

@[simp] theorem vandermondeProd_one (x : Fin 1 → ℝ) : tmVdmProd x = 1 := by
  simp [tmVdmProd]

/-- The square of `tmVdmProd x` equals `(Matrix.vandermonde x).det ^ 2`. -/
theorem vandermondeProd_sq_eq_det_vandermonde_sq {n : ℕ} (x : Fin n → ℝ) :
    (tmVdmProd x) ^ 2 = (Matrix.vandermonde x).det ^ 2 := by
  rw [tmVdmProd, Matrix.det_vandermonde, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- `tmVdmProd x` is strictly positive whenever `x` is strictly antitone. -/
theorem vandermondeProd_pos_of_strictAnti {n : ℕ} {x : Fin n → ℝ} (hx : StrictAnti x) :
    0 < tmVdmProd x := by
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- `tmVdmProd x` is nonzero iff `x` is injective. -/
theorem vandermondeProd_ne_zero_iff {n : ℕ} {x : Fin n → ℝ} :
    tmVdmProd x ≠ 0 ↔ Function.Injective x := by
  rw [← pow_ne_zero_iff two_ne_zero, vandermondeProd_sq_eq_det_vandermonde_sq,
    pow_ne_zero_iff two_ne_zero, Matrix.det_vandermonde_ne_zero_iff]

/-- Scaling property of `tmVdmProd`. -/
theorem vandermondeProd_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    tmVdmProd (fun i ↦ c * x i) = c ^ (n.choose 2) * tmVdmProd x := by
  have hterm (i : Fin n) :
      ∏ j ∈ Finset.Ioi i, (c * x i - c * x j) =
        c ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (x i - x j) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [tmVdmProd, tmVdmProd]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2
  have hcard (i : Fin n) : (Finset.Ioi i).card = n - 1 - i.val := by
    rw [Fin.card_Ioi]
  simp_rw [hcard]
  clear x c hterm hcard
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hsub : ∀ x : Fin k, k - (x.val + 1) = k - 1 - x.val := fun x ↦ by omega
    simp_rw [hsub, ih]

/-- `(tmVdmProd x) ^ 2` is invariant under every permutation of the coordinates. -/
theorem vandermondeProd_comp_perm_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (tmVdmProd (x ∘ σ)) ^ 2 = (tmVdmProd x) ^ 2 := by
  rw [vandermondeProd_sq_eq_det_vandermonde_sq, vandermondeProd_sq_eq_det_vandermonde_sq]
  have hsub : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [hsub, Matrix.det_permute, mul_pow]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- `tmVdmProd` is continuous. -/
theorem continuous_tm_vdmProd (n : ℕ) : Continuous (@tmVdmProd n) := by
  unfold tmVdmProd
  fun_prop

/-- Generic measurable equivalence packing `(α → ℝ) × (β → ℝ)` into `γ → ℝ` via `e : α ⊕ β ≃ γ`. -/
private def packEquiv {α β γ : Type*} (e : α ⊕ β ≃ γ) :
    ((α → ℝ) × (β → ℝ)) ≃ᵐ (γ → ℝ) :=
  { toFun := fun p k ↦ Sum.elim p.1 p.2 (e.symm k)
    invFun := fun v ↦ (fun i ↦ v (e (Sum.inl i)), fun j ↦ v (e (Sum.inr j)))
    left_inv := fun ⟨a, b⟩ ↦ by ext i <;> simp
    right_inv := fun v ↦ by
      ext k
      cases h : e.symm k with
      | inl i =>
        have hk : k = e (Sum.inl i) := (e.symm_apply_eq.mp h)
        simp [hk]
      | inr j =>
        have hk : k = e (Sum.inr j) := (e.symm_apply_eq.mp h)
        simp [hk]
    measurable_toFun := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      cases h : e.symm k with
      | inl i => simpa [h, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
      | inr j => simpa [h, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
    measurable_invFun := Measurable.prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e (Sum.inl i)))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e (Sum.inr j))) }

private lemma volume_preserving_packEquiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) :
    MeasurePreserving (packEquiv e) volume volume := by
  refine ⟨(packEquiv e).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : (packEquiv e) ⁻¹' (Set.pi Set.univ s) =
      (Set.pi Set.univ fun i : α ↦ s (e (Sum.inl i))) ×ˢ
      (Set.pi Set.univ fun j : β ↦ s (e (Sum.inr j))) := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, packEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa using h (e (Sum.inl i)), fun j ↦ by simpa using h (e (Sum.inr j))⟩
    · rintro ⟨ha, hb⟩ k
      cases hk : e.symm k with
      | inl i =>
        have hke : k = e (Sum.inl i) := e.symm_apply_eq.mp hk
        simpa [hke] using ha i
      | inr j =>
        have hke : k = e (Sum.inr j) := e.symm_apply_eq.mp hk
        simpa [hke] using hb j
  rw [(packEquiv e).map_apply, hpre, Measure.volume_eq_prod, Measure.prod_prod,
    MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi,
    ← Fintype.prod_sum_type (fun x : α ⊕ β ↦ (volume : Measure ℝ) (s (e x))),
    e.prod_comp (fun k ↦ (volume : Measure ℝ) (s k))]

/-- Interleaving index bijection `Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1)`:
`inl i ↦ 2 * i` and `inr j ↦ 2 * j + 1`. -/
def triIndexEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩ else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [Nat.mul_mod_right]
    | inr j => simp [show (2 * j.val + 1) % 2 = 1 by omega, show (2 * j.val + 1) / 2 =
      j.val by omega]
  right_inv k := by
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

@[simp] theorem triIndexEquiv_inl (m : ℕ) (i : Fin (m + 1)) :
    triIndexEquiv m (Sum.inl i) = ⟨2 * i.val, by omega⟩ := by
  unfold triIndexEquiv; rfl

@[simp] theorem triIndexEquiv_inr (m : ℕ) (j : Fin m) :
    triIndexEquiv m (Sum.inr j) = ⟨2 * j.val + 1, by omega⟩ := by
  unfold triIndexEquiv; rfl

/-- Interleaving coordinate packing for tridiagonal parameters `(a, b)`. -/
def packTri (m : ℕ) : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (2 * m + 1) → ℝ) :=
  packEquiv (triIndexEquiv m)

@[simp] theorem packTri_symm_fst (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (i : Fin (m + 1)) :
    ((packTri m).symm v).1 i = v ⟨2 * i.val, by omega⟩ := by
  simp [packTri, packEquiv]

@[simp] theorem packTri_symm_snd (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    ((packTri m).symm v).2 j = v ⟨2 * j.val + 1, by omega⟩ := by
  simp [packTri, packEquiv]

/-- `packTri m` preserves Lebesgue measure. -/
theorem volume_preserving_packTri (m : ℕ) : MeasurePreserving (packTri m) volume volume :=
  volume_preserving_packEquiv (triIndexEquiv m)

/-- Concatenation index bijection `Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1)`:
`inl i ↦ i` and `inr j ↦ m + 1 + j`. -/
def specIndexEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : m + 1 + m = 2 * m + 1))

@[simp] theorem specIndexEquiv_inl (m : ℕ) (i : Fin (m + 1)) :
    specIndexEquiv m (Sum.inl i) = ⟨i.val, by omega⟩ := by
  ext; simp [specIndexEquiv]

@[simp] theorem specIndexEquiv_inr (m : ℕ) (j : Fin m) :
    specIndexEquiv m (Sum.inr j) = ⟨m + 1 + j.val, by omega⟩ := by
  ext; simp [specIndexEquiv]

/-- Block coordinate packing for spectral parameters `(λ, w')`. -/
def packSpec (m : ℕ) : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (2 * m + 1) → ℝ) :=
  packEquiv (specIndexEquiv m)

@[simp] theorem packSpec_symm_fst (m : ℕ) (u : Fin (2 * m + 1) → ℝ) (i : Fin (m + 1)) :
    ((packSpec m).symm u).1 i = u ⟨i.val, by omega⟩ := by
  simp [packSpec, packEquiv]

@[simp] theorem packSpec_symm_snd (m : ℕ) (u : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    ((packSpec m).symm u).2 j = u ⟨m + 1 + j.val, by omega⟩ := by
  simp [packSpec, packEquiv]

/-- `packSpec m` preserves Lebesgue measure. -/
theorem volume_preserving_packSpec (m : ℕ) : MeasurePreserving (packSpec m) volume volume :=
  volume_preserving_packEquiv (specIndexEquiv m)

/-- Positive-subdiagonal domain in packed tridiagonal coordinates. -/
def triDomain (m : ℕ) : Set (Fin (2 * m + 1) → ℝ) :=
  {v | ∀ j : Fin m, 0 < ((packTri m).symm v).2 j}

theorem mem_triDomain {m : ℕ} {v : Fin (2 * m + 1) → ℝ} :
    v ∈ triDomain m ↔ ∀ j : Fin m, 0 < ((packTri m).symm v).2 j := by rfl

theorem measurableSet_triDomain (m : ℕ) : MeasurableSet (triDomain m) := by
  have h : triDomain m =
      ⋂ j : Fin m, {v : Fin (2 * m + 1) → ℝ | 0 < v ⟨2 * j.val + 1, by omega⟩} := by
    ext v; simp [triDomain]
  rw [h]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply _)

/-- Open standard `m`-simplex `{w : Fin m → ℝ | (∀ j, 0 < w j) ∧ ∑ j, w j < 1}`. -/
def openSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {w | (∀ j : Fin m, 0 < w j) ∧ ∑ j : Fin m, w j < 1}

theorem mem_openSimplex {m : ℕ} {w : Fin m → ℝ} :
    w ∈ openSimplex m ↔ (∀ j : Fin m, 0 < w j) ∧ ∑ j : Fin m, w j < 1 := by rfl

theorem measurableSet_openSimplex (m : ℕ) : MeasurableSet (openSimplex m) := by
  have h1 : MeasurableSet {w : Fin m → ℝ | ∀ j : Fin m, 0 < w j} := by
    have : {w : Fin m → ℝ | ∀ j : Fin m, 0 < w j} =
        ⋂ j : Fin m, {w : Fin m → ℝ | 0 < w j} := by ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  have h2 : MeasurableSet {w : Fin m → ℝ | ∑ j : Fin m, w j < 1} :=
    measurableSet_lt (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const
  exact h1.inter h2

/-- Scaled open simplex of side `t`: `{w : Fin m → ℝ | (∀ j, 0 < w j) ∧ ∑ j, w j < t}`. -/
private def openSimplexScaled (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  {w | (∀ j : Fin m, 0 < w j) ∧ ∑ j : Fin m, w j < t}

private lemma measurableSet_openSimplexScaled (m : ℕ) (t : ℝ) :
    MeasurableSet (openSimplexScaled m t) := by
  have h1 : MeasurableSet {w : Fin m → ℝ | ∀ j : Fin m, 0 < w j} := by
    have : {w : Fin m → ℝ | ∀ j : Fin m, 0 < w j} =
        ⋂ j : Fin m, {w : Fin m → ℝ | 0 < w j} := by ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  exact h1.inter (measurableSet_lt
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const)

private lemma volume_openSimplexScaled (m : ℕ) :
    ∀ {t : ℝ}, 0 < t → volume (openSimplexScaled m t) = ENNReal.ofReal (t ^ m / (m ! : ℝ)) := by
  induction m with
  | zero =>
    intro t ht
    have hset : openSimplexScaled 0 t = Set.univ := by
      ext w; simp [openSimplexScaled, ht]
    rw [hset]
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) := by
      ext w; simp
    rw [huniv, MeasureTheory.volume_pi_pi]
    simp
  | succ k ih =>
    intro t ht
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (0 : Fin (k + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin k → ℝ)) :=
      {p | p.1 ∈ Ioo 0 t ∧ p.2 ∈ openSimplexScaled k (t - p.1)}
    have hS : MeasurableSet S := by
      have h1 : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ∈ Ioo 0 t} :=
        measurableSet_Ioo.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 < p.2 j} := by
        have : {p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 < p.2 j} =
            ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | 0 < p.2 j} := by ext p; simp
        rw [this]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have h3 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∑ j : Fin k, p.2 j < t - p.1} :=
        measurableSet_lt
          (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      have hSeq : S = {p | p.1 ∈ Ioo 0 t} ∩
          ({p | ∀ j, 0 < p.2 j} ∩ {p | ∑ j, p.2 j < t - p.1}) := by
        ext p; simp [S, openSimplexScaled, and_assoc]
      rw [hSeq]; exact h1.inter (h2.inter h3)
    have he1 (w : Fin (k + 1) → ℝ) : (e w).1 = w 0 := rfl
    have he2 (w : Fin (k + 1) → ℝ) (j : Fin k) : (e w).2 j = w j.succ := rfl
    have hpre : e ⁻¹' S = openSimplexScaled (k + 1) t := by
      ext w
      simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioo, openSimplexScaled, he1, he2,
        Fin.sum_univ_succ]
      constructor
      · rintro ⟨⟨hw0, _⟩, hpos, hsum⟩
        refine ⟨fun j ↦ Fin.cases hw0 (fun i ↦ hpos i) j, by linarith⟩
      · rintro ⟨hpos, hsum⟩
        have hpos_tail : 0 ≤ ∑ i : Fin k, w i.succ :=
          Finset.sum_nonneg fun i _ ↦ (hpos i.succ).le
        exact ⟨⟨hpos 0, by linarith⟩, fun i ↦ hpos i.succ, by linarith⟩
    rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply hS]
    have hsec (x : ℝ) :
        volume (Prod.mk x ⁻¹' S) =
          (Ioo 0 t).indicator (fun x ↦ ENNReal.ofReal ((t - x) ^ k / (k ! : ℝ))) x := by
      by_cases hx : x ∈ Ioo 0 t
      · rw [indicator_of_mem hx]
        have hslice : Prod.mk x ⁻¹' S = openSimplexScaled k (t - x) := by
          ext y; simp only [mem_preimage, S, mem_ofPred_eq, hx, true_and]
        rw [hslice, ih (sub_pos.mpr hx.2)]
      · rw [indicator_of_notMem hx]
        have hslice : Prod.mk x ⁻¹' S = ∅ := by
          ext y; simp only [mem_preimage, S, mem_ofPred_eq, hx, false_and, mem_empty_iff_false]
        simp [hslice]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ioo, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le ht.le]
      have hderiv : ∀ x ∈ uIcc 0 t,
          HasDerivAt (fun u ↦ -((t - u) ^ (k + 1) / ((k + 1)! : ℝ)))
            ((t - x) ^ k / (k ! : ℝ)) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun u ↦ t - u) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub t
        have h2 : HasDerivAt (fun u ↦ (t - u) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (t - x) ^ k * (-1)) x := h1.pow (k + 1)
        convert (h2.div_const ((k + 1)! : ℝ)).neg using 1
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      have hint : IntervalIntegrable (fun x ↦ (t - x) ^ k / (k ! : ℝ)) volume 0 t :=
        ((continuous_const.sub continuous_id).pow k |>.div_const _).intervalIntegrable 0 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    · have hc : Continuous (fun x : ℝ ↦ (t - x) ^ k / (k ! : ℝ)) :=
        ((continuous_const.sub continuous_id).pow k).div_const _
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        div_nonneg (pow_nonneg (sub_pos.mpr hx.2).le k) (Nat.cast_nonneg _)

/-- **Volume of the open `m`-simplex**: `volume (openSimplex m) = ENNReal.ofReal ((m ! : ℝ)⁻¹)`. -/
theorem volume_openSimplex (m : ℕ) :
    volume (openSimplex m) = ENNReal.ofReal ((m ! : ℝ)⁻¹) := by
  have h := volume_openSimplexScaled m zero_lt_one
  simpa [openSimplex, openSimplexScaled] using h

/-- Full probability weight vector on `Fin (m + 1)` extending `w : Fin m → ℝ` by `1 - ∑ w`. -/
def fullWeights {m : ℕ} (w : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc w (1 - ∑ j : Fin m, w j)

@[simp] theorem fullWeights_castSucc {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    fullWeights w j.castSucc = w j := by simp [fullWeights]

@[simp] theorem fullWeights_last {m : ℕ} (w : Fin m → ℝ) :
    fullWeights w (Fin.last m) = 1 - ∑ j : Fin m, w j := by simp [fullWeights]

theorem sum_fullWeights {m : ℕ} (w : Fin m → ℝ) : ∑ i : Fin (m + 1), fullWeights w i = 1 := by
  rw [Fin.sum_univ_castSucc]; simp

theorem fullWeights_pos {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ openSimplex m) (i : Fin (m + 1)) :
    0 < fullWeights w i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [fullWeights_last]; exact sub_pos.mpr hw.2
  · rw [fullWeights_castSucc]; exact hw.1 j

/-- Spectral parameter domain in packed coordinates: strictly decreasing eigenvalues and open
simplex weights. -/
def specDomain (m : ℕ) : Set (Fin (2 * m + 1) → ℝ) :=
  {u | StrictAnti ((packSpec m).symm u).1 ∧ ((packSpec m).symm u).2 ∈ openSimplex m}

theorem mem_specDomain {m : ℕ} {u : Fin (2 * m + 1) → ℝ} :
    u ∈ specDomain m ↔
      StrictAnti ((packSpec m).symm u).1 ∧ ((packSpec m).symm u).2 ∈ openSimplex m := by rfl

theorem measurableSet_specDomain (m : ℕ) : MeasurableSet (specDomain m) := by
  have hanti : MeasurableSet {u : Fin (2 * m + 1) → ℝ | StrictAnti ((packSpec m).symm u).1} := by
    have heq : {u : Fin (2 * m + 1) → ℝ | StrictAnti ((packSpec m).symm u).1} =
        ⋂ i : Fin (m + 1), ⋂ j : {j : Fin (m + 1) // i < j},
          {u : Fin (2 * m + 1) → ℝ | u ⟨j.val.val, by omega⟩ < u ⟨i.val, by omega⟩} := by
      ext u
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
      exact ⟨fun h i j hij ↦ h hij, fun h i j hij ↦ h i j hij⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hsimp : MeasurableSet {u : Fin (2 * m + 1) → ℝ | ((packSpec m).symm u).2 ∈ openSimplex m} :=
    (measurableSet_openSimplex m).preimage (measurable_snd.comp (packSpec m).symm.measurable)
  exact hanti.inter hsimp

/-! ### Section 2: General Coordinate Jacobian Matrix Formula -/

/-- Matrix entry `(p, q)` of the Fréchet derivative of a map `Fin N → ℝ → Fin N → ℝ` in the
standard basis equals the coordinate partial derivative along coordinate `q`. -/
theorem toMatrix_fderiv_pi_apply {N : ℕ} {f : (Fin N → ℝ) → (Fin N → ℝ)} {v : Fin N → ℝ}
    (hf : DifferentiableAt ℝ f v) (p q : Fin N) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin N)) (Pi.basisFun ℝ (Fin N))
        (fderiv ℝ f v).toLinearMap p q =
      deriv (fun t : ℝ ↦ f (Function.update v q t) p) (v q) := by
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin N)) (Pi.basisFun ℝ (Fin N))
      (fderiv ℝ f v).toLinearMap p q = (fderiv ℝ f v) (Pi.single q 1) p := by
    simp
  rw [hmat]
  let e_q : Fin N → ℝ := Pi.single q 1
  let γ : ℝ → (Fin N → ℝ) := fun t ↦ v + (t - v q) • e_q
  have hγ_eq : ∀ t, γ t = Function.update v q t := fun t ↦ by
    ext k
    by_cases hkq : k = q
    · subst hkq; simp [γ, e_q]
    · simp [γ, e_q, hkq]
  have hγ_val : γ (v q) = v := by simp [γ]
  have hγ_deriv : HasDerivAt γ e_q (v q) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - v q) 1 (v q) := (hasDerivAt_id (v q)).sub_const (v q)
    simpa [γ] using (h1.smul_const e_q).const_add v
  have hf' : HasFDerivAt f (fderiv ℝ f v) (γ (v q)) := hγ_val.symm ▸ hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (γ t)) ((fderiv ℝ f v) e_q) (v q) :=
    hf'.comp_hasDerivAt (v q) hγ_deriv
  have hproj : HasDerivAt (fun t ↦ f (Function.update v q t) p)
      ((fderiv ℝ f v) e_q p) (v q) := by
    have h2 := ((ContinuousLinearMap.proj p : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
      (v q) hcomp
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, hγ_eq] using h2
  exact hproj.deriv.symm

/-! ### Section 3: Tridiagonal Moment Map, Exact Triangular Structure, and Jacobian -/

/-- The real symmetric tridiagonal matrix attached to packed coordinates `v`. -/
def triMat (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then v ⟨2 * i.val, by omega⟩
    else if h : i.val + 1 = j.val then v ⟨2 * i.val + 1, by omega⟩
    else if h' : j.val + 1 = i.val then v ⟨2 * j.val + 1, by omega⟩
    else 0

@[simp] theorem triMat_apply (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (i j : Fin (m + 1)) :
    triMat m v i j =
      if i = j then v ⟨2 * i.val, by omega⟩
      else if h : i.val + 1 = j.val then v ⟨2 * i.val + 1, by omega⟩
      else if h' : j.val + 1 = i.val then v ⟨2 * j.val + 1, by omega⟩
      else 0 := by
  unfold triMat; rfl

/-- Every `triMat m v` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_triMat (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : (triMat m v).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, triMat_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ j.val + 1 = i.val := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, hji, h1, h2]

/-- The tridiagonal moment map `v ↦ ((T(v)^{k+1})_{0,0})`. -/
def triMomentMap (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : Fin (2 * m + 1) → ℝ :=
  fun k ↦ (triMat m v ^ (k.val + 1)) 0 0

theorem triMomentMap_apply (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (k : Fin (2 * m + 1)) :
    triMomentMap m v k = (triMat m v ^ (k.val + 1)) 0 0 := by rfl

/-- Partial product `∏_{l < r} b_l` of the first `r` subdiagonal entries. -/
private def subdiagProd {m : ℕ} (b : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < r), b l

private lemma subdiagProd_zero {m : ℕ} (b : Fin m → ℝ) : subdiagProd b 0 = 1 := by
  simp [subdiagProd]

private lemma subdiagProd_succ {m : ℕ} (b : Fin m → ℝ) {r : ℕ} (hr : r < m) :
    subdiagProd b (r + 1) = subdiagProd b r * b ⟨r, hr⟩ := by
  unfold subdiagProd
  have hset : Finset.univ.filter (fun l : Fin m ↦ l.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun l : Fin m ↦ l.val < r)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- Partial product `∏_{i ≤ l < s} b_l`. -/
private def subdiagProdIco {m : ℕ} (b : Fin m → ℝ) (i s : ℕ) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ l.val ∧ l.val < s), b l

private lemma subdiagProdIco_self {m : ℕ} (b : Fin m → ℝ) (s : ℕ) :
    subdiagProdIco b s s = 1 := by
  unfold subdiagProdIco
  have h : Finset.univ.filter (fun l : Fin m ↦ s ≤ l.val ∧ l.val < s) = ∅ := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  simp [h]

private lemma subdiagProdIco_zero {m : ℕ} (b : Fin m → ℝ) (s : ℕ) :
    subdiagProdIco b 0 s = subdiagProd b s := by
  simp [subdiagProdIco, subdiagProd]

private lemma subdiagProdIco_step {m : ℕ} (b : Fin m → ℝ) {i s : ℕ} (his : i < s) (hi : i < m) :
    subdiagProdIco b (i + 1) s * b ⟨i, hi⟩ = subdiagProdIco b i s := by
  unfold subdiagProdIco
  have hset : Finset.univ.filter (fun l : Fin m ↦ i ≤ l.val ∧ l.val < s) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun l : Fin m ↦ i + 1 ≤ l.val ∧ l.val < s)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- Row `0` of `triMat m v ^ k`. -/
private def triPowRow (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (k : ℕ) (i : Fin (m + 1)) : ℝ :=
  (triMat m v ^ k) 0 i

private lemma triPowRow_zero (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (i : Fin (m + 1)) :
    triPowRow m v 0 i = if i = 0 then 1 else 0 := by
  simp [triPowRow, Matrix.one_apply, eq_comm]

private lemma triPowRow_succ (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (k : ℕ) (i : Fin (m + 1)) :
    triPowRow m v (k + 1) i =
      (if hi : 0 < i.val then
          triPowRow m v k ⟨i.val - 1, by omega⟩ * v ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) +
      triPowRow m v k i * v ⟨2 * i.val, by omega⟩ +
      (if hi : i.val < m then
          triPowRow m v k ⟨i.val + 1, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ else 0) := by
  unfold triPowRow
  rw [pow_succ, Matrix.mul_apply]
  let f : Fin (m + 1) → ℝ := fun j ↦ (triMat m v ^ k) 0 j * triMat m v j i
  have hzero : ∀ j : Fin (m + 1), j ≠ i → j.val + 1 ≠ i.val → i.val + 1 ≠ j.val → f j = 0 := by
    intro j hji h1 h2
    simp only [f, triMat_apply, hji, h1, h2, ↓reduceDIte, ↓reduceIte, mul_zero]
  have hdiag : f i = (triMat m v ^ k) 0 i * v ⟨2 * i.val, by omega⟩ := by
    simp [f, triMat_apply]
  have hprev (hi : 0 < i.val) :
      f ⟨i.val - 1, by omega⟩ =
        (triMat m v ^ k) 0 ⟨i.val - 1, by omega⟩ * v ⟨2 * (i.val - 1) + 1, by omega⟩ := by
    have hne : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h1 : (i.val - 1) + 1 = i.val := by omega
    simp [f, triMat_apply, hne, h1]
  have hnext (hi : i.val < m) :
      f ⟨i.val + 1, by omega⟩ =
        (triMat m v ^ k) 0 ⟨i.val + 1, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ := by
    have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h1 : ¬ (i.val + 1) + 1 = i.val := by omega
    simp [f, triMat_apply, hne, h1]
  have hsum : ∑ j : Fin (m + 1), f j =
      (if hi : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) + f i +
      (if hi : i.val < m then f ⟨i.val + 1, by omega⟩ else 0) := by
    have hsplit : ∑ j : Fin (m + 1), f j =
        f i + ∑ j ∈ Finset.univ.erase i, f j := by rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hsplit]
    by_cases h0 : 0 < i.val
    · have hp_mem : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hp_mem]
      by_cases hm : i.val < m
      · have hn_mem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈
            (Finset.univ.erase i).erase ⟨i.val - 1, by omega⟩ :=
          Finset.mem_erase.mpr
            ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
             Finset.mem_erase.mpr
              ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hn_mem, Finset.sum_eq_zero]
        · simp [h0, hm]; ring
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hzero j hj.2.2
            (by intro h; apply hj.2.1; ext; dsimp; omega)
            (by intro h; apply hj.1; ext; dsimp; omega)
      · rw [Finset.sum_eq_zero]
        · simp [h0, hm]; ring
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hzero j hj.2 (by intro h; apply hj.1; ext; dsimp; omega) (by omega)
    · by_cases hm : i.val < m
      · have hn_mem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hn_mem, Finset.sum_eq_zero]
        · simp [h0, hm]
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hzero j hj.2 (by omega) (by intro h; apply hj.1; ext; dsimp; omega)
      · rw [Finset.sum_eq_zero]
        · simp [h0, hm]
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact hzero j hj (by omega) (by omega)
  change ∑ j : Fin (m + 1), f j = _
  rw [hsum, hdiag]
  congr 1
  · congr 1
    split_ifs with h0
    · exact hprev h0
    · rfl
  · split_ifs with hm
    · exact hnext hm
    · rfl

private lemma triPowRow_eq_zero_of_lt (m : ℕ) (v : Fin (2 * m + 1) → ℝ) :
    ∀ k (i : Fin (m + 1)), k < i.val → triPowRow m v k i = 0 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [triPowRow_zero, ite_eq_right_iff]
    intro h; subst h; simp at hi
  | succ k ih =>
    intro i hi
    rw [triPowRow_succ]
    have h1 : (if h0 : 0 < i.val then
        triPowRow m v k ⟨i.val - 1, by omega⟩ * v ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) = 0 := by
      split_ifs with h0
      · rw [ih ⟨i.val - 1, by omega⟩ (by dsimp; omega), zero_mul]
      · rfl
    have h2 : triPowRow m v k i = 0 := ih i (by omega)
    have h3 : (if hm : i.val < m then
        triPowRow m v k ⟨i.val + 1, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ else 0) = 0 := by
      split_ifs with hm
      · rw [ih ⟨i.val + 1, by omega⟩ (by dsimp; omega), zero_mul]
      · rfl
    rw [h1, h2, h3]; ring

private lemma triPowRow_diag (m : ℕ) (v : Fin (2 * m + 1) → ℝ) :
    ∀ r (hr : r < m + 1), triPowRow m v r ⟨r, hr⟩ = subdiagProd ((packTri m).symm v).2 r := by
  intro r
  induction r with
  | zero => intro hr; simp [triPowRow_zero, subdiagProd_zero]
  | succ r ih =>
    intro hr
    rw [triPowRow_succ]
    have h0 : 0 < r + 1 := Nat.succ_pos r
    rw [dite_eq_left h0, triPowRow_eq_zero_of_lt m v r ⟨r + 1, hr⟩ (by dsimp; omega),
      zero_mul, add_zero]
    have h3 : (if hm : r + 1 < m then
        triPowRow m v r ⟨r + 1 + 1, by omega⟩ * v ⟨2 * (r + 1) + 1, by omega⟩ else 0) = 0 := by
      split_ifs with hm
      · rw [triPowRow_eq_zero_of_lt m v r ⟨r + 2, by omega⟩ (by dsimp; omega), zero_mul]
      · rfl
    rw [h3, add_zero, subdiagProd_succ _ (by omega : r < m)]
    simpa [packTri_symm_snd] using congrArg (· * v ⟨2 * r + 1, by omega⟩) (ih (by omega))

private lemma triPowRow_congr_lt (m : ℕ) {v v' : Fin (2 * m + 1) → ℝ} :
    ∀ k (i : Fin (m + 1)),
      (∀ idx : Fin (2 * m + 1), idx.val < k + i.val → v idx = v' idx) →
      triPowRow m v k i = triPowRow m v' k i := by
  intro k
  induction k with
  | zero => intro i _; rw [triPowRow_zero, triPowRow_zero]
  | succ k ih =>
    intro i hagree
    rw [triPowRow_succ, triPowRow_succ]
    have h1 : (if h0 : 0 < i.val then
          triPowRow m v k ⟨i.val - 1, by omega⟩ * v ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) =
        (if h0 : 0 < i.val then
          triPowRow m v' k ⟨i.val - 1, by omega⟩ * v' ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) := by
      split_ifs with h0
      · by_cases hlt : k < i.val - 1
        · rw [triPowRow_eq_zero_of_lt m v k _ hlt, triPowRow_eq_zero_of_lt m v' k _ hlt,
            zero_mul, zero_mul]
        · rw [ih ⟨i.val - 1, by omega⟩ (fun idx hidx ↦ hagree idx (by dsimp at hidx; omega)),
            hagree ⟨2 * (i.val - 1) + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    have h2 : triPowRow m v k i * v ⟨2 * i.val, by omega⟩ =
        triPowRow m v' k i * v' ⟨2 * i.val, by omega⟩ := by
      by_cases hlt : k < i.val
      · rw [triPowRow_eq_zero_of_lt m v k i hlt, triPowRow_eq_zero_of_lt m v' k i hlt,
          zero_mul, zero_mul]
      · rw [ih i (fun idx hidx ↦ hagree idx (by omega)),
          hagree ⟨2 * i.val, by omega⟩ (by dsimp; omega)]
    have h3 : (if hm : i.val < m then
          triPowRow m v k ⟨i.val + 1, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ else 0) =
        (if hm : i.val < m then
          triPowRow m v' k ⟨i.val + 1, by omega⟩ * v' ⟨2 * i.val + 1, by omega⟩ else 0) := by
      split_ifs with hm
      · by_cases hlt : k < i.val + 1
        · rw [triPowRow_eq_zero_of_lt m v k _ hlt, triPowRow_eq_zero_of_lt m v' k _ hlt,
            zero_mul, zero_mul]
        · rw [ih ⟨i.val + 1, by omega⟩ (fun idx hidx ↦ hagree idx (by dsimp at hidx; omega)),
            hagree ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    rw [h1, h2, h3]

private lemma subdiagProd_update_of_ge {m : ℕ} (v : Fin (2 * m + 1) → ℝ)
    {idx : Fin (2 * m + 1)} {r : ℕ} (hidx : 2 * r ≤ idx.val) (t : ℝ) :
    subdiagProd ((packTri m).symm (Function.update v idx t)).2 r =
      subdiagProd ((packTri m).symm v).2 r := by
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hlr : l.val < r := (Finset.mem_filter.mp hl).2
  have hne : (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ idx := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [Function.update_of_ne hne]

private lemma triPowRow_even_sub (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (s : Fin (m + 1)) (t : ℝ) :
    ∀ d (i : Fin (m + 1)), i.val + d = s.val →
      triPowRow m (Function.update v ⟨2 * s.val, by omega⟩ t) (2 * s.val + 1 - i.val) i -
      triPowRow m (Function.update v ⟨2 * s.val, by omega⟩ 0) (2 * s.val + 1 - i.val) i =
        subdiagProd ((packTri m).symm v).2 s.val *
          subdiagProdIco ((packTri m).symm v).2 i.val s.val * t := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have his : i = s := Fin.ext (by omega)
    subst his
    let q : Fin (2 * m + 1) := ⟨2 * i.val, by omega⟩
    have hkeq : 2 * i.val + 1 - i.val = i.val + 1 := by omega
    rw [hkeq, triPowRow_succ m _ i.val i, triPowRow_succ m _ i.val i]
    have hagree : ∀ idx : Fin (2 * m + 1), idx.val < 2 * i.val →
        Function.update v q t idx = Function.update v q 0 idx := fun idx hidx ↦ by
      have hne : idx ≠ q := by intro h; subst h; simp [q] at hidx
      simp [Function.update_of_ne hne]
    have ht1 : (if h0 : 0 < i.val then
          triPowRow m (Function.update v q t) i.val ⟨i.val - 1, by omega⟩ *
            Function.update v q t ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) =
        (if h0 : 0 < i.val then
          triPowRow m (Function.update v q 0) i.val ⟨i.val - 1, by omega⟩ *
            Function.update v q 0 ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) := by
      split_ifs with h0
      · rw [triPowRow_congr_lt m i.val ⟨i.val - 1, by omega⟩
            (fun idx h ↦ hagree idx (by dsimp at h; omega)),
          hagree ⟨2 * (i.val - 1) + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    have ht3t : (if hm : i.val < m then
          triPowRow m (Function.update v q t) i.val ⟨i.val + 1, by omega⟩ *
            Function.update v q t ⟨2 * i.val + 1, by omega⟩ else 0) = 0 := by
      split_ifs with hm
      · rw [triPowRow_eq_zero_of_lt m _ i.val ⟨i.val + 1, by omega⟩ (by dsimp; omega), zero_mul]
      · rfl
    have ht30 : (if hm : i.val < m then
          triPowRow m (Function.update v q 0) i.val ⟨i.val + 1, by omega⟩ *
            Function.update v q 0 ⟨2 * i.val + 1, by omega⟩ else 0) = 0 := by
      split_ifs with hm
      · rw [triPowRow_eq_zero_of_lt m _ i.val ⟨i.val + 1, by omega⟩ (by dsimp; omega), zero_mul]
      · rfl
    have hdiag_t : triPowRow m (Function.update v q t) i.val i =
        subdiagProd ((packTri m).symm v).2 i.val := by
      rw [triPowRow_diag m _ i.val i.isLt, subdiagProd_update_of_ge v (by simp [q])]
    have hdiag_0 : triPowRow m (Function.update v q 0) i.val i =
        subdiagProd ((packTri m).symm v).2 i.val := by
      rw [triPowRow_diag m _ i.val i.isLt, subdiagProd_update_of_ge v (by simp [q])]
    change (_ + _ * Function.update v q t q + _) - (_ + _ * Function.update v q 0 q + _) = _
    rw [ht1, ht3t, ht30, hdiag_t, hdiag_0, subdiagProdIco_self]
    simp [q]
  | succ d ih =>
    intro i hi
    have his : i.val < s.val := by omega
    have him : i.val < m := by omega
    let q : Fin (2 * m + 1) := ⟨2 * s.val, by omega⟩
    have hkeq : 2 * s.val + 1 - i.val = (2 * s.val - i.val) + 1 := by omega
    rw [hkeq, triPowRow_succ m _ (2 * s.val - i.val) i, triPowRow_succ m _ (2 * s.val - i.val) i]
    have hagree : ∀ idx : Fin (2 * m + 1), idx.val < 2 * s.val →
        Function.update v q t idx = Function.update v q 0 idx := fun idx hidx ↦ by
      have hne : idx ≠ q := by intro h; subst h; simp [q] at hidx
      simp [Function.update_of_ne hne]
    have ht1 : (if h0 : 0 < i.val then
          triPowRow m (Function.update v q t) (2 * s.val - i.val) ⟨i.val - 1, by omega⟩ *
            Function.update v q t ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) =
        (if h0 : 0 < i.val then
          triPowRow m (Function.update v q 0) (2 * s.val - i.val) ⟨i.val - 1, by omega⟩ *
            Function.update v q 0 ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) := by
      split_ifs with h0
      · rw [triPowRow_congr_lt m (2 * s.val - i.val) ⟨i.val - 1, by omega⟩
            (fun idx h ↦ hagree idx (by dsimp at h; omega)),
          hagree ⟨2 * (i.val - 1) + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    have ht2 : triPowRow m (Function.update v q t) (2 * s.val - i.val) i *
          Function.update v q t ⟨2 * i.val, by omega⟩ =
        triPowRow m (Function.update v q 0) (2 * s.val - i.val) i *
          Function.update v q 0 ⟨2 * i.val, by omega⟩ := by
      rw [triPowRow_congr_lt m (2 * s.val - i.val) i (fun idx h ↦ hagree idx (by omega)),
        hagree ⟨2 * i.val, by omega⟩ (by dsimp; omega)]
    have hne_b : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ q := by
      intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
    change (_ + _ + _) - (_ + _ + _) = _
    rw [ht1, ht2, dite_eq_left him, dite_eq_left him,
      Function.update_of_ne hne_b, Function.update_of_ne hne_b]
    have hstep := ih ⟨i.val + 1, by omega⟩ (by dsimp; omega)
    have hk2 : 2 * s.val + 1 - (i.val + 1) = 2 * s.val - i.val := by omega
    rw [hk2] at hstep
    have hcomb :
        (triPowRow m (Function.update v q t) (2 * s.val - i.val) ⟨i.val + 1, by omega⟩ *
          v ⟨2 * i.val + 1, by omega⟩) -
        (triPowRow m (Function.update v q 0) (2 * s.val - i.val) ⟨i.val + 1, by omega⟩ *
          v ⟨2 * i.val + 1, by omega⟩) =
        subdiagProd ((packTri m).symm v).2 s.val *
          subdiagProdIco ((packTri m).symm v).2 i.val s.val * t := by
      rw [← sub_mul, hstep]
      have hprod := subdiagProdIco_step ((packTri m).symm v).2 his him
      simp only [packTri_symm_snd] at hprod
      calc subdiagProd ((packTri m).symm v).2 s.val *
              subdiagProdIco ((packTri m).symm v).2 (i.val + 1) s.val * t *
              v ⟨2 * i.val + 1, by omega⟩
          = subdiagProd ((packTri m).symm v).2 s.val *
              (subdiagProdIco ((packTri m).symm v).2 (i.val + 1) s.val *
                v ⟨2 * i.val + 1, by omega⟩) * t := by ring
        _ = subdiagProd ((packTri m).symm v).2 s.val *
              subdiagProdIco ((packTri m).symm v).2 i.val s.val * t := by rw [hprod]
    linarith

private lemma triPowRow_odd_sub (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (s : Fin m) (t : ℝ) :
    ∀ d (i : Fin (m + 1)), i.val + d = s.val →
      triPowRow m (Function.update v ⟨2 * s.val + 1, by omega⟩ t) (2 * s.val + 2 - i.val) i -
      triPowRow m (Function.update v ⟨2 * s.val + 1, by omega⟩ 0) (2 * s.val + 2 - i.val) i =
        subdiagProd ((packTri m).symm v).2 s.val *
          subdiagProdIco ((packTri m).symm v).2 i.val s.val * t ^ 2 := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have his : i.val = s.val := by omega
    let q : Fin (2 * m + 1) := ⟨2 * s.val + 1, by omega⟩
    have hkeq : 2 * s.val + 2 - i.val = (s.val + 1) + 1 := by omega
    rw [hkeq, triPowRow_succ m _ (s.val + 1) i, triPowRow_succ m _ (s.val + 1) i]
    have hagree : ∀ idx : Fin (2 * m + 1), idx.val < 2 * s.val + 1 →
        Function.update v q t idx = Function.update v q 0 idx := fun idx hidx ↦ by
      have hne : idx ≠ q := by intro h; subst h; simp [q] at hidx
      simp [Function.update_of_ne hne]
    have ht1 : (if h0 : 0 < i.val then
          triPowRow m (Function.update v q t) (s.val + 1) ⟨i.val - 1, by omega⟩ *
            Function.update v q t ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) =
        (if h0 : 0 < i.val then
          triPowRow m (Function.update v q 0) (s.val + 1) ⟨i.val - 1, by omega⟩ *
            Function.update v q 0 ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) := by
      split_ifs with h0
      · rw [triPowRow_congr_lt m (s.val + 1) ⟨i.val - 1, by omega⟩
            (fun idx h ↦ hagree idx (by dsimp at h; omega)),
          hagree ⟨2 * (i.val - 1) + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    have ht2 : triPowRow m (Function.update v q t) (s.val + 1) i *
          Function.update v q t ⟨2 * i.val, by omega⟩ =
        triPowRow m (Function.update v q 0) (s.val + 1) i *
          Function.update v q 0 ⟨2 * i.val, by omega⟩ := by
      rw [triPowRow_congr_lt m (s.val + 1) i (fun idx h ↦ hagree idx (by omega)),
        hagree ⟨2 * i.val, by omega⟩ (by dsimp; omega)]
    have him : i.val < m := by omega
    have hq_eq : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 1)) = q := Fin.ext (by simp [q, his])
    have hi1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = ⟨s.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hico : subdiagProdIco ((packTri m).symm v).2 i.val s.val = 1 := by
      rw [his, subdiagProdIco_self]
    change (_ + _ + _) - (_ + _ + _) = _
    rw [ht1, ht2, dite_eq_left him, dite_eq_left him, hq_eq, hi1,
      triPowRow_diag m _ (s.val + 1) (by omega), triPowRow_diag m _ (s.val + 1) (by omega),
      subdiagProd_succ _ s.isLt, subdiagProd_succ _ s.isLt,
      subdiagProd_update_of_ge v (by simp), subdiagProd_update_of_ge v (by simp), hico]
    simp only [packTri_symm_snd]
    change (_ + _ + (subdiagProd ((packTri m).symm v).2 s.val * Function.update v q t q *
        Function.update v q t q)) -
      (_ + _ + (subdiagProd ((packTri m).symm v).2 s.val * Function.update v q 0 q *
        Function.update v q 0 q)) = _
    simp [q]; ring
  | succ d ih =>
    intro i hi
    have his : i.val < s.val := by omega
    have him : i.val < m := by omega
    let q : Fin (2 * m + 1) := ⟨2 * s.val + 1, by omega⟩
    have hkeq : 2 * s.val + 2 - i.val = (2 * s.val + 1 - i.val) + 1 := by omega
    rw [hkeq, triPowRow_succ m _ (2 * s.val + 1 - i.val) i, triPowRow_succ m _ (2 * s.val +
      1 - i.val) i]
    have hagree : ∀ idx : Fin (2 * m + 1), idx.val < 2 * s.val + 1 →
        Function.update v q t idx = Function.update v q 0 idx := fun idx hidx ↦ by
      have hne : idx ≠ q := by intro h; subst h; simp [q] at hidx
      simp [Function.update_of_ne hne]
    have ht1 : (if h0 : 0 < i.val then
          triPowRow m (Function.update v q t) (2 * s.val + 1 - i.val) ⟨i.val - 1, by omega⟩ *
            Function.update v q t ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) =
        (if h0 : 0 < i.val then
          triPowRow m (Function.update v q 0) (2 * s.val + 1 - i.val) ⟨i.val - 1, by omega⟩ *
            Function.update v q 0 ⟨2 * (i.val - 1) + 1, by omega⟩ else 0) := by
      split_ifs with h0
      · rw [triPowRow_congr_lt m (2 * s.val + 1 - i.val) ⟨i.val - 1, by omega⟩
            (fun idx h ↦ hagree idx (by dsimp at h; omega)),
          hagree ⟨2 * (i.val - 1) + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    have ht2 : triPowRow m (Function.update v q t) (2 * s.val + 1 - i.val) i *
          Function.update v q t ⟨2 * i.val, by omega⟩ =
        triPowRow m (Function.update v q 0) (2 * s.val + 1 - i.val) i *
          Function.update v q 0 ⟨2 * i.val, by omega⟩ := by
      rw [triPowRow_congr_lt m (2 * s.val + 1 - i.val) i (fun idx h ↦ hagree idx (by omega)),
        hagree ⟨2 * i.val, by omega⟩ (by dsimp; omega)]
    have hne_b : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ q := by
      intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
    change (_ + _ + _) - (_ + _ + _) = _
    rw [ht1, ht2, dite_eq_left him, dite_eq_left him,
      Function.update_of_ne hne_b, Function.update_of_ne hne_b]
    have hstep := ih ⟨i.val + 1, by omega⟩ (by dsimp; omega)
    have hk2 : 2 * s.val + 2 - (i.val + 1) = 2 * s.val + 1 - i.val := by omega
    rw [hk2] at hstep
    have hcomb :
        (triPowRow m (Function.update v q t) (2 * s.val + 1 - i.val) ⟨i.val + 1, by omega⟩ *
          v ⟨2 * i.val + 1, by omega⟩) -
        (triPowRow m (Function.update v q 0) (2 * s.val + 1 - i.val) ⟨i.val + 1, by omega⟩ *
          v ⟨2 * i.val + 1, by omega⟩) =
        subdiagProd ((packTri m).symm v).2 s.val *
          subdiagProdIco ((packTri m).symm v).2 i.val s.val * t ^ 2 := by
      rw [← sub_mul, hstep]
      have hprod := subdiagProdIco_step ((packTri m).symm v).2 his him
      simp only [packTri_symm_snd] at hprod
      calc subdiagProd ((packTri m).symm v).2 s.val *
              subdiagProdIco ((packTri m).symm v).2 (i.val + 1) s.val * t ^ 2 *
              v ⟨2 * i.val + 1, by omega⟩
          = subdiagProd ((packTri m).symm v).2 s.val *
              (subdiagProdIco ((packTri m).symm v).2 (i.val + 1) s.val *
                v ⟨2 * i.val + 1, by omega⟩) * t ^ 2 := by ring
        _ = subdiagProd ((packTri m).symm v).2 s.val *
              subdiagProdIco ((packTri m).symm v).2 i.val s.val * t ^ 2 := by rw [hprod]
    linarith

/-- Exact dependence of coordinate `2 * s` of `triMomentMap m` on `v (2 * s)`. -/
private lemma triMomentMap_even_update (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (s : Fin (m + 1)) (t : ℝ) :
    triMomentMap m (Function.update v ⟨2 * s.val, by omega⟩ t) ⟨2 * s.val, by omega⟩ =
      triMomentMap m (Function.update v ⟨2 * s.val, by omega⟩ 0) ⟨2 * s.val, by omega⟩ +
        (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * t := by
  have h := triPowRow_even_sub m v s t s.val 0 (by simp)
  simp only [Fin.val_zero, Nat.sub_zero, subdiagProdIco_zero, ← sq] at h
  change triPowRow m (Function.update v ⟨2 * s.val, by omega⟩ t) (2 * s.val + 1) 0 =
    triPowRow m (Function.update v ⟨2 * s.val, by omega⟩ 0) (2 * s.val + 1) 0 + _
  linarith

/-- Exact dependence of coordinate `2 * s + 1` of `triMomentMap m` on `v (2 * s + 1)`. -/
private lemma triMomentMap_odd_update (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (s : Fin m) (t : ℝ) :
    triMomentMap m (Function.update v ⟨2 * s.val + 1, by omega⟩ t) ⟨2 * s.val + 1, by omega⟩ =
      triMomentMap m (Function.update v ⟨2 * s.val + 1, by omega⟩ 0) ⟨2 * s.val + 1, by omega⟩ +
        (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * t ^ 2 := by
  have h := triPowRow_odd_sub m v s t s.val 0 (by simp)
  simp only [Fin.val_zero, Nat.sub_zero, subdiagProdIco_zero, ← sq] at h
  change triPowRow m (Function.update v ⟨2 * s.val + 1, by omega⟩ t) (2 * s.val + 2) 0 =
    triPowRow m (Function.update v ⟨2 * s.val + 1, by omega⟩ 0) (2 * s.val + 2) 0 + _
  linarith

/-- `triMomentMap m` is globally differentiable on `Fin (2 * m + 1) → ℝ`. -/
theorem differentiable_triMomentMap (m : ℕ) : Differentiable ℝ (triMomentMap m) := by
  have hrow : ∀ k (i : Fin (m + 1)), Differentiable ℝ (fun v ↦ triPowRow m v k i) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp_rw [triPowRow_zero]
      exact differentiable_const _
    | succ k ih =>
      intro i
      simp_rw [triPowRow_succ]
      refine (Differentiable.add (Differentiable.add ?_ ?_) ?_)
      · split_ifs with h0
        · exact (ih _).mul (differentiable_apply _)
        · exact differentiable_const 0
      · exact (ih i).mul (differentiable_apply _)
      · split_ifs with hm
        · exact (ih _).mul (differentiable_apply _)
        · exact differentiable_const 0
  exact differentiable_pi.mpr fun k ↦ hrow (k.val + 1) 0

/-- `triMomentMap m` is injective on `triDomain m`. -/
theorem injOn_triMomentMap (m : ℕ) : Set.InjOn (triMomentMap m) (triDomain m) := by
  intro v hv v' hv' heq
  have hcoord : ∀ r (hr : r < 2 * m + 1), v ⟨r, hr⟩ = v' ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      have hprev : ∀ idx : Fin (2 * m + 1), idx.val < r → v idx = v' idx := fun idx hidx ↦
        ih idx.val hidx idx.isLt
      by_cases heven : r % 2 = 0
      · let s : Fin (m + 1) := ⟨r / 2, by omega⟩
        have hrs : 2 * s.val = r := by dsimp [s]; omega
        let q : Fin (2 * m + 1) := ⟨2 * s.val, by omega⟩
        have h1 : triMomentMap m v q = triMomentMap m (Function.update v q 0) q +
            (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * v q := by
          simpa [q] using triMomentMap_even_update m v s (v q)
        have h2 : triMomentMap m v' q = triMomentMap m (Function.update v' q 0) q +
            (subdiagProd ((packTri m).symm v').2 s.val) ^ 2 * v' q := by
          simpa [q] using triMomentMap_even_update m v' s (v' q)
        have hbase : triMomentMap m (Function.update v q 0) q =
            triMomentMap m (Function.update v' q 0) q := by
          refine triPowRow_congr_lt m (2 * s.val + 1) 0 fun idx hidx ↦ ?_
          by_cases hidxq : idx = q
          · subst hidxq; simp
          · have hlt : idx.val < r := by
              have hne : idx.val ≠ 2 * s.val := fun h ↦ hidxq (Fin.ext h)
              dsimp at hidx; omega
            rw [Function.update_of_ne hidxq, Function.update_of_ne hidxq, hprev idx hlt]
        have hsub : subdiagProd ((packTri m).symm v).2 s.val =
            subdiagProd ((packTri m).symm v').2 s.val := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlr : l.val < s.val := (Finset.mem_filter.mp hl).2
          simpa [packTri_symm_snd] using hprev ⟨2 * l.val + 1, by omega⟩ (by dsimp; omega)
        have hpos : 0 < subdiagProd ((packTri m).symm v).2 s.val :=
          Finset.prod_pos fun l _ ↦ hv l
        have hmq : triMomentMap m v q = triMomentMap m v' q := congrFun heq q
        have hmul : (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * v q =
            (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * v' q := by
          rw [← hsub] at h2; linarith
        have hvq : v q = v' q := mul_left_cancel₀ (pow_ne_zero 2 hpos.ne') hmul
        have hq_eq : (⟨r, hr⟩ : Fin (2 * m + 1)) = q := Fin.ext hrs.symm
        rw [hq_eq]; exact hvq
      · let s : Fin m := ⟨r / 2, by omega⟩
        have hrs : 2 * s.val + 1 = r := by dsimp [s]; omega
        let q : Fin (2 * m + 1) := ⟨2 * s.val + 1, by omega⟩
        have h1 : triMomentMap m v q = triMomentMap m (Function.update v q 0) q +
            (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * v q ^ 2 := by
          simpa [q] using triMomentMap_odd_update m v s (v q)
        have h2 : triMomentMap m v' q = triMomentMap m (Function.update v' q 0) q +
            (subdiagProd ((packTri m).symm v').2 s.val) ^ 2 * v' q ^ 2 := by
          simpa [q] using triMomentMap_odd_update m v' s (v' q)
        have hbase : triMomentMap m (Function.update v q 0) q =
            triMomentMap m (Function.update v' q 0) q := by
          refine triPowRow_congr_lt m (2 * s.val + 1 + 1) 0 fun idx hidx ↦ ?_
          by_cases hidxq : idx = q
          · subst hidxq; simp
          · have hlt : idx.val < r := by
              have hne : idx.val ≠ 2 * s.val + 1 := fun h ↦ hidxq (Fin.ext h)
              dsimp at hidx; omega
            rw [Function.update_of_ne hidxq, Function.update_of_ne hidxq, hprev idx hlt]
        have hsub : subdiagProd ((packTri m).symm v).2 s.val =
            subdiagProd ((packTri m).symm v').2 s.val := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlr : l.val < s.val := (Finset.mem_filter.mp hl).2
          simpa [packTri_symm_snd] using hprev ⟨2 * l.val + 1, by omega⟩ (by dsimp; omega)
        have hpos : 0 < subdiagProd ((packTri m).symm v).2 s.val :=
          Finset.prod_pos fun l _ ↦ hv l
        have hmq : triMomentMap m v q = triMomentMap m v' q := congrFun heq q
        have hmul : (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * v q ^ 2 =
            (subdiagProd ((packTri m).symm v).2 s.val) ^ 2 * v' q ^ 2 := by
          rw [← hsub] at h2; linarith
        have hsq : v q ^ 2 = v' q ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hpos.ne') hmul
        have hvpos : 0 < v q := by simpa [q] using hv s
        have hv'pos : 0 < v' q := by simpa [q] using hv' s
        have hvq : v q = v' q := by nlinarith
        have hq_eq : (⟨r, hr⟩ : Fin (2 * m + 1)) = q := Fin.ext hrs.symm
        rw [hq_eq]; exact hvq
  ext k; exact hcoord k.val k.isLt

/-- **Exact Jacobian determinant of `triMomentMap m`**: on `triDomain m`,
`|(fderiv ℝ (triMomentMap m) v).det| = 2 ^ m * ∏ j : Fin m, b j ^ (4 * (m - j) - 1)`. -/
theorem abs_det_fderiv_triMomentMap (m : ℕ) {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ triDomain m) :
    |(fderiv ℝ (triMomentMap m) v).det| =
      2 ^ m * ∏ j : Fin m, (((packTri m).symm v).2 j) ^ (4 * (m - j.val) - 1) := by
  let b := ((packTri m).symm v).2
  let J := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (2 * m + 1)))
    (Pi.basisFun ℝ (Fin (2 * m + 1))) (fderiv ℝ (triMomentMap m) v).toLinearMap
  have hJ_apply (p q : Fin (2 * m + 1)) :
      J p q = deriv (fun t : ℝ ↦ triMomentMap m (Function.update v q t) p) (v q) :=
    toMatrix_fderiv_pi_apply (differentiable_triMomentMap m v) p q
  have hlower : J.IsLowerTriangular := by
    intro p q hpq
    rw [hJ_apply]
    have hconst : (fun t : ℝ ↦ triMomentMap m (Function.update v q t) p) =
        fun _ ↦ triMomentMap m v p := funext fun t ↦ by
      refine triPowRow_congr_lt m (p.val + 1) 0 fun idx hidx ↦ ?_
      have hne : idx ≠ q := by
        intro h; subst h; have : p.val < idx.val := hpq; dsimp at hidx; omega
      exact Function.update_of_ne hne t v
    rw [hconst, deriv_const]
  have hdiag_even (s : Fin (m + 1)) :
      J (triIndexEquiv m (Sum.inl s)) (triIndexEquiv m (Sum.inl s)) =
        (subdiagProd b s.val) ^ 2 := by
    rw [hJ_apply]
    simp only [triIndexEquiv_inl]
    have hf : (fun t : ℝ ↦ triMomentMap m (Function.update v ⟨2 * s.val, by omega⟩ t)
        ⟨2 * s.val, by omega⟩) =
        fun t ↦ triMomentMap m (Function.update v ⟨2 * s.val, by omega⟩ 0) ⟨2 * s.val, by omega⟩ +
          (subdiagProd b s.val) ^ 2 * t := funext fun t ↦ triMomentMap_even_update m v s t
    rw [hf]
    have hd : HasDerivAt (fun t : ℝ ↦
        triMomentMap m (Function.update v ⟨2 * s.val, by omega⟩ 0) ⟨2 * s.val, by omega⟩ +
          (subdiagProd b s.val) ^ 2 * t) ((subdiagProd b s.val) ^ 2) (v ⟨2 * s.val, by omega⟩) := by
      have h1 := ((hasDerivAt_id (v ⟨2 * s.val, by omega⟩)).const_mul
        ((subdiagProd b s.val) ^ 2)).const_add
        (triMomentMap m (Function.update v ⟨2 * s.val, by omega⟩ 0) ⟨2 * s.val, by omega⟩)
      simpa using h1
    exact hd.deriv
  have hdiag_odd (s : Fin m) :
      J (triIndexEquiv m (Sum.inr s)) (triIndexEquiv m (Sum.inr s)) =
        2 * (subdiagProd b s.val) ^ 2 * b s := by
    rw [hJ_apply]
    simp only [triIndexEquiv_inr]
    have hf : (fun t : ℝ ↦ triMomentMap m (Function.update v ⟨2 * s.val + 1, by omega⟩ t)
        ⟨2 * s.val + 1, by omega⟩) =
        fun t ↦ triMomentMap m (Function.update v ⟨2 * s.val + 1, by omega⟩ 0)
          ⟨2 * s.val + 1, by omega⟩ + (subdiagProd b s.val) ^ 2 * t ^ 2 :=
      funext fun t ↦ triMomentMap_odd_update m v s t
    rw [hf]
    have hd : HasDerivAt (fun t : ℝ ↦
        triMomentMap m (Function.update v ⟨2 * s.val + 1, by omega⟩ 0) ⟨2 * s.val + 1, by omega⟩ +
          (subdiagProd b s.val) ^ 2 * t ^ 2)
        ((subdiagProd b s.val) ^ 2 * (2 * v ⟨2 * s.val + 1, by omega⟩))
        (v ⟨2 * s.val + 1, by omega⟩) := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v ⟨2 * s.val + 1, by omega⟩)
          (v ⟨2 * s.val + 1, by omega⟩) := by
            simpa using hasDerivAt_pow 2 (v ⟨2 * s.val + 1, by omega⟩)
      exact (hp.const_mul ((subdiagProd b s.val) ^ 2)).const_add _
    rw [hd.deriv]; simp only [b, packTri_symm_snd]; ring
  have hdet_eq : (fderiv ℝ (triMomentMap m) v).det =
      2 ^ m * ∏ j : Fin m, b j ^ (4 * (m - j.val) - 1) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (2 * m + 1))),
      Matrix.det_of_isLowerTriangular J hlower]
    rw [← (triIndexEquiv m).prod_comp (fun k ↦ J k k), Fintype.prod_sum_type]
    simp_rw [hdiag_even, hdiag_odd]
    have hprod_even : ∏ s : Fin (m + 1), (subdiagProd b s.val) ^ 2 =
        ∏ j : Fin m, b j ^ (2 * (m - j.val)) := by
      simp_rw [subdiagProd, ← Finset.prod_pow, Finset.prod_filter]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun s : Fin (m + 1) ↦ j.val < s.val)).card = m - j.val := by
        have hfilt : Finset.univ.filter (fun s : Fin (m + 1) ↦ j.val < s.val) =
            Finset.Ioi (⟨j.val, by omega⟩ : Fin (m + 1)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
            Fin.lt_def]
        rw [hfilt, Fin.card_Ioi]; dsimp
      rw [hcard, mul_comm]
    have hprod_odd : ∏ s : Fin m, (2 * (subdiagProd b s.val) ^ 2 * b s) =
        2 ^ m * ∏ j : Fin m, b j ^ (2 * (m - 1 - j.val) + 1) := by
      have hsplit : ∏ s : Fin m, (2 * (subdiagProd b s.val) ^ 2 * b s) =
          (∏ _ : Fin m, (2 : ℝ)) * (∏ s : Fin m, (subdiagProd b s.val) ^ 2) * (∏ s : Fin m,
            b s) := by
        simp_rw [Finset.prod_mul_distrib]
      rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmid : ∏ s : Fin m, (subdiagProd b s.val) ^ 2 =
          ∏ j : Fin m, b j ^ (2 * (m - 1 - j.val)) := by
        simp_rw [subdiagProd, ← Finset.prod_pow, Finset.prod_filter]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun s : Fin m ↦ j.val < s.val)).card = m - 1 - j.val := by
          have hfilt : Finset.univ.filter (fun s : Fin m ↦ j.val < s.val) = Finset.Ioi j := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
              Fin.lt_def]
          rw [hfilt, Fin.card_Ioi]
        rw [hcard, mul_comm]
      rw [hmid, mul_assoc, ← Finset.prod_mul_distrib]
      simp_rw [pow_succ]
    rw [hprod_even, hprod_odd]
    calc (∏ j : Fin m, b j ^ (2 * (m - j.val))) *
          (2 ^ m * ∏ j : Fin m, b j ^ (2 * (m - 1 - j.val) + 1))
        = 2 ^ m * ((∏ j : Fin m, b j ^ (2 * (m - j.val))) *
            ∏ j : Fin m, b j ^ (2 * (m - 1 - j.val) + 1)) := by ring
      _ = 2 ^ m * ∏ j : Fin m, b j ^ (4 * (m - j.val) - 1) := by
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← pow_add]
          congr 1
          have hj : j.val < m := j.isLt
          omega
  rw [hdet_eq, abs_of_pos]
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ pow_pos (hv j) _)

/-- Row `0` of `(triMat m v) ^ k` vanishes strictly to the right of column `k`. -/
theorem triMat_pow_apply_eq_zero_of_lt (m : ℕ) (v : Fin (2 * m + 1) → ℝ)
    {k : ℕ} {i : Fin (m + 1)} (h : k < i.val) : (triMat m v ^ k) 0 i = 0 :=
  triPowRow_eq_zero_of_lt m v k i h

/-- On the superdiagonal `k = i`, `(triMat m v ^ i) 0 i = ∏_{l < i} b_l`. -/
theorem triMat_pow_apply_diag (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (i : Fin (m + 1)) :
    (triMat m v ^ i.val) 0 i =
      ∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < i.val), ((packTri m).symm v).2 l :=
  triPowRow_diag m v i.val i.isLt

end ProbabilityTheory

end
