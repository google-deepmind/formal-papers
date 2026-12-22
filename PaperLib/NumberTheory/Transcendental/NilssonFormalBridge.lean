module

public import PaperLib.FieldTheory.DifferentialGalois.CyclicVector
public import PaperLib.FieldTheory.RatFunc.LocalResidue
public import PaperLib.NumberTheory.Transcendental.NilssonFormalExpansion
public import PaperLib.NumberTheory.Transcendental.NilssonSector
public import PaperLib.RingTheory.LaurentSeries.NilssonRing
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Canonical Nilsson Map, Linearity, Differentiation, and Operator Transfer

Builds the canonical analytic-to-formal bridge `formalNilsson` on top of
`NilssonFormalExpansion`, establishing:
- Uniqueness (`formalNilsson_eq_of_rep`) and injectivity (`formalNilsson_eq_zero_iff_eqOn_zero`).
- Closure of `IsNilssonSector` under `0`, scalar multiplication, addition, and finite `ℂ`-linear
  combinations, together with `ℂ`-linearity (`formalNilsson_sum_smul`) and preservation of
  `ℂ`-linear independence (`linearIndependent_formalNilsson`).
- Exact growth-order equality (`nilssonOrder_eq_nilssonValReal_formalNilsson`).
- Closure under `deriv` and `iteratedDeriv` with commutation with `dzFormalNilsson`
  (`formalNilsson_deriv`, `formalNilsson_iteratedDeriv`).
- Analytic-to-formal differential-operator annihilation transfer
  (`formalAnnihilates_of_annihilatesOn`), `ratFuncDeriv`, and row-operator relation transfer
  (`annihilatesOn_of_rowOp_relation`).

All results are proved under standard Lean axioms.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries Topology

namespace PaperLib.SiegelShidlovsky

open Sector

private lemma sectorMap_coe (σ₀ w : ℂ) :
    sectorMap (σ₀ : OnePoint ℂ) w = σ₀ + Complex.exp w := sectorMap_some σ₀ w

private lemma sectorMap_infty (w : ℂ) :
    sectorMap (OnePoint.infty : OnePoint ℂ) w = Complex.exp (-w) := sectorMap_none w

private lemma exists_common_pos_of_finset {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (hmono : ∀ i ∈ s, ∀ δ₁ δ₂, δ₁ ≤ δ₂ → P i δ₂ → P i δ₁)
    (hex : ∀ i ∈ s, ∃ δ > 0, P i δ) : ∃ δ > 0, ∀ i ∈ s, P i δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨δ₂, hδ₂, h2⟩ := ih (fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hex i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hmono i (Finset.mem_insert_self i s) _ _ (min_le_left _ _) h1
    · exact hmono i (Finset.mem_insert_of_mem his) _ _ (min_le_right _ _) (h2 i his)

private lemma norm_exp_lt_of_mem_strip {R' θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw : w ∈ sectorStrip (min R' (Real.log (δ / 2))) θ₁ θ₂) : ‖Complex.exp w‖ < δ := by
  rw [mem_sectorStrip] at hw; rw [Complex.norm_exp]
  have h1 := Real.exp_lt_exp.mpr (lt_of_lt_of_le hw.1 (min_le_right _ _))
  rw [Real.exp_log (by positivity)] at h1; linarith

private lemma analyticAt_append {m₁ m₂ : ℕ} {g₁ : Fin m₁ → ℂ → ℂ} {g₂ : Fin m₂ → ℂ → ℂ}
    (hg₁ : ∀ l, AnalyticAt ℂ (g₁ l) 0) (hg₂ : ∀ l, AnalyticAt ℂ (g₂ l) 0) :
    ∀ l : Fin (m₁ + m₂), AnalyticAt ℂ (Fin.append g₁ g₂ l) 0 :=
  Fin.addCases (fun i ↦ by simpa using hg₁ i) (fun i ↦ by simpa using hg₂ i)

/-! ### 1. Canonical `formalNilsson`, Uniqueness, Injectivity, and Linearity -/

/-- Canonical formal Nilsson expansion in `HahnSeries.NilssonRing` of `f` in
`IsNilssonSector σ R θ₁ θ₂ f`. -/
noncomputable def formalNilsson (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ)
    (hf : IsNilssonSector σ R θ₁ θ₂ f) : HahnSeries.NilssonRing :=
  let h := (isNilssonSector_iff.mp hf).2
  formalNilssonOfData h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.choose

private lemma formalNilssonOfData_eq_of_rep {σ : OnePoint ℂ} {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    {f : ℂ → ℂ} {m₁ m₂ : ℕ} {α₁ : Fin m₁ → ℂ} {k₁ : Fin m₁ → ℕ} {g₁ : Fin m₁ → ℂ → ℂ} {R₁ : ℝ}
    {α₂ : Fin m₂ → ℂ} {k₂ : Fin m₂ → ℕ} {g₂ : Fin m₂ → ℂ → ℂ} {R₂ : ℝ}
    (hg₁ : ∀ l, AnalyticAt ℂ (g₁ l) 0) (hg₂ : ∀ l, AnalyticAt ℂ (g₂ l) 0)
    (hrep₁ : ∀ w ∈ sectorStrip R₁ θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m₁, g₁ l (Complex.exp w) * Complex.exp (α₁ l * w) * w ^ k₁ l)
    (hrep₂ : ∀ w ∈ sectorStrip R₂ θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m₂, g₂ l (Complex.exp w) * Complex.exp (α₂ l * w) * w ^ k₂ l) :
    formalNilssonOfData m₁ α₁ k₁ g₁ = formalNilssonOfData m₂ α₂ k₂ g₂ := by
  have hrep0 : ∀ w ∈ sectorStrip (min R₁ R₂) θ₁ θ₂, (0 : ℂ → ℂ) (sectorMap σ w) =
      ∑ l : Fin (m₁ + m₂), Fin.append g₁ (fun j u ↦ (-1 : ℂ) * g₂ j u) l (Complex.exp w) *
        Complex.exp (Fin.append α₁ α₂ l * w) * w ^ Fin.append k₁ k₂ l := fun w hw ↦ by
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, neg_mul, one_mul,
      Finset.sum_neg_distrib, ← hrep₁ w (sectorStrip_mono (min_le_left _ _) hw),
      ← hrep₂ w (sectorStrip_mono (min_le_right _ _) hw), add_neg_cancel]; rfl
  have h0 := (formalNilssonOfData_eq_zero_iff hθ
    (analyticAt_append hg₁ fun j ↦
      show AnalyticAt ℂ (fun u ↦ (-1 : ℂ) * g₂ j u) 0 from analyticAt_const.mul (hg₂ j))
    hrep0).mpr ⟨min R₁ R₂, le_rfl, fun _ _ ↦ rfl⟩
  rw [formalNilssonOfData_append, formalNilssonOfData_const_mul, neg_one_smul] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

/-- Uniqueness of `formalNilsson`: independent of the chosen Nilsson representation when `θ₁ < θ₂`.
-/
theorem formalNilsson_eq_of_rep {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    {f : ℂ → ℂ} (hf : IsNilssonSector σ R θ₁ θ₂ f)
    {m : ℕ} {α : Fin m → ℂ} {k : Fin m → ℕ} {g : Fin m → ℂ → ℂ} {R' : ℝ}
    (hg : ∀ l, AnalyticAt ℂ (g l) 0)
    (hrep : ∀ w ∈ sectorStrip R' θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l) :
    formalNilsson σ R θ₁ θ₂ f hf = formalNilssonOfData m α k g :=
  formalNilssonOfData_eq_of_rep hθ
    (isNilssonSector_iff.mp hf).2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1 hg
    (isNilssonSector_iff.mp hf).2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    hrep

/-- Injectivity of `formalNilsson` on connected sectors (`θ₁ < θ₂`). -/
theorem formalNilsson_eq_zero_iff_eqOn_zero {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    {f : ℂ → ℂ} (hf : IsNilssonSector σ R θ₁ θ₂ f) :
    formalNilsson σ R θ₁ θ₂ f hf = 0 ↔ Set.EqOn f 0 (sectorSet σ R θ₁ θ₂) := by
  rcases (isNilssonSector_iff.mp hf).2 with ⟨m, α, k, g, R', hR', hg, hrep⟩
  rw [formalNilsson_eq_of_rep hθ hf hg hrep, formalNilssonOfData_eq_zero_iff hθ hg hrep]
  refine ⟨fun ⟨R'', hR'', hzero⟩ ↦ ?_,
    fun heq ↦ ⟨R', le_rfl, fun w hw ↦ heq (mem_sectorSet.mpr ⟨w, sectorStrip_mono hR' hw, rfl⟩)⟩⟩
  obtain ⟨z₀, hz₀⟩ := sectorSet_nonempty σ hθ
  refine hf.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_sectorSet σ hθ).isPreconnected (sectorSet_mono σ (le_trans hR'' hR') hz₀) ?_
  filter_upwards [(isOpen_sectorSet σ R'' θ₁ θ₂).mem_nhds hz₀] with z hz
  rcases mem_sectorSet.mp hz with ⟨w, hw, rfl⟩; exact hzero w hw

/-- The zero function belongs to `IsNilssonSector σ R θ₁ θ₂`. -/
theorem isNilssonSector_zero (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) :
    IsNilssonSector σ R θ₁ θ₂ (fun _ ↦ 0) :=
  isNilssonSector_iff.mpr ⟨fun _ _ ↦ analyticAt_const, 0, Fin.elim0, Fin.elim0, Fin.elim0, R,
    le_rfl, fun l ↦ l.elim0, fun _ _ ↦ by simp⟩

/-- Closure of `IsNilssonSector` under constant multiplication. -/
theorem isNilssonSector_const_mul {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (c : ℂ) {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) : IsNilssonSector σ R θ₁ θ₂ (fun z ↦ c * f z) := by
  rcases isNilssonSector_iff.mp hf with ⟨han, m, α, k, g, R', hR', hg, hrep⟩
  refine isNilssonSector_iff.mpr ⟨fun z hz ↦ analyticAt_const.mul (han z hz), m, α, k,
    fun l u ↦ c * g l u, R', hR', fun l ↦ analyticAt_const.mul (hg l), fun w hw ↦ ?_⟩
  rw [hrep w hw, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closure of `IsNilssonSector` under addition. -/
theorem isNilssonSector_add {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : IsNilssonSector σ R θ₁ θ₂ f₁) (hf₂ : IsNilssonSector σ R θ₁ θ₂ f₂) :
    IsNilssonSector σ R θ₁ θ₂ (fun z ↦ f₁ z + f₂ z) := by
  rcases isNilssonSector_iff.mp hf₁ with ⟨han₁, m₁, α₁, k₁, g₁, R₁, hR₁, hg₁, hrep₁⟩
  rcases isNilssonSector_iff.mp hf₂ with ⟨han₂, m₂, α₂, k₂, g₂, R₂, _, hg₂, hrep₂⟩
  refine isNilssonSector_iff.mpr ⟨fun z hz ↦ (han₁ z hz).add (han₂ z hz), m₁ + m₂,
    Fin.append α₁ α₂, Fin.append k₁ k₂, Fin.append g₁ g₂, min R₁ R₂,
    le_trans (min_le_left _ _) hR₁, analyticAt_append hg₁ hg₂, fun w hw ↦ ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right,
    ← hrep₁ w (sectorStrip_mono (min_le_left _ _) hw),
    ← hrep₂ w (sectorStrip_mono (min_le_right _ _) hw)]

/-- Closure of `IsNilssonSector` under finite `ℂ`-linear combinations. -/
theorem isNilssonSector_sum_smul {ι : Type*} {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ}
    (s : Finset ι) (c : ι → ℂ) (f : ι → ℂ → ℂ)
    (hf : ∀ j : ι, IsNilssonSector σ R θ₁ θ₂ (f j)) :
    IsNilssonSector σ R θ₁ θ₂ (fun z ↦ ∑ j ∈ s, c j * f j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNilssonSector_zero σ R θ₁ θ₂
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isNilssonSector_add (isNilssonSector_const_mul (c a) (hf a)) ih

/-- `ℂ`-linearity of `formalNilsson` on finite linear combinations when `θ₁ < θ₂`. -/
theorem formalNilsson_sum_smul {ι : Type*} {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    (s : Finset ι) (c : ι → ℂ) (f : ι → ℂ → ℂ)
    (hf : ∀ j : ι, IsNilssonSector σ R θ₁ θ₂ (f j))
    (hsum : IsNilssonSector σ R θ₁ θ₂ (fun z ↦ ∑ j ∈ s, c j * f j z)) :
    formalNilsson σ R θ₁ θ₂ (fun z ↦ ∑ j ∈ s, c j * f j z) hsum =
      ∑ j ∈ s, c j • formalNilsson σ R θ₁ θ₂ (f j) (hf j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,
      formalNilsson_eq_of_rep hθ hsum (m := 0) (α := Fin.elim0) (k := Fin.elim0)
        (g := Fin.elim0) (R' := R) (fun l ↦ l.elim0) (fun _ _ ↦ by simp),
      formalNilssonOfData_def]
    simp
  | insert a s ha ih =>
    have htail := isNilssonSector_sum_smul s c f hf
    rcases (isNilssonSector_iff.mp (hf a)).2 with ⟨m₁, α₁, k₁, g₁, R₁, _, hg₁, hrep₁⟩
    rcases (isNilssonSector_iff.mp htail).2 with ⟨m₂, α₂, k₂, g₂, R₂, _, hg₂, hrep₂⟩
    have hadd := formalNilsson_eq_of_rep hθ hsum (m := m₁ + m₂)
      (α := Fin.append α₁ α₂) (k := Fin.append k₁ k₂)
      (g := Fin.append (fun l u ↦ c a * g₁ l u) g₂) (R' := min R₁ R₂)
      (analyticAt_append (fun l ↦ analyticAt_const.mul (hg₁ l)) hg₂) fun w hw ↦ by
        rw [Finset.sum_insert ha, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
        rw [hrep₁ w (sectorStrip_mono (min_le_left _ _) hw),
          hrep₂ w (sectorStrip_mono (min_le_right _ _) hw), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hadd, formalNilssonOfData_append, formalNilssonOfData_const_mul,
      ← formalNilsson_eq_of_rep hθ (hf a) hg₁ hrep₁,
      ← formalNilsson_eq_of_rep hθ htail hg₂ hrep₂, ih htail, Finset.sum_insert ha]

/-- `formalNilsson` preserves `ℂ`-linear independence of sectorial Nilsson functions (`θ₁ < θ₂`).
-/
theorem linearIndependent_formalNilsson {ι : Type*} {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ}
    (hθ : θ₁ < θ₂) {f : ι → ℂ → ℂ} (hf : ∀ j : ι, IsNilssonSector σ R θ₁ θ₂ (f j))
    (hli : LinearIndependent ℂ (fun j : ι ↦ Set.domRestrict (sectorSet σ R θ₁ θ₂) (f j))) :
    LinearIndependent ℂ (fun j : ι ↦ formalNilsson σ R θ₁ θ₂ (f j) (hf j)) := by
  rw [linearIndependent_iff'] at hli ⊢; intro s c hc
  have hsum := isNilssonSector_sum_smul s c f hf
  rw [← formalNilsson_sum_smul hθ s c f hf hsum, formalNilsson_eq_zero_iff_eqOn_zero hθ] at hc
  refine hli s c ?_; ext ⟨z, hz⟩
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply] using hc hz

/-- Exact order equality `nilssonOrder = HahnSeries.nilssonValReal` for `formalNilsson`. -/
theorem nilssonOrder_eq_nilssonValReal_formalNilsson {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ}
    (hθ : θ₁ < θ₂) {f : ℂ → ℂ} (hf : IsNilssonSector σ R θ₁ θ₂ f)
    (hne : formalNilsson σ R θ₁ θ₂ f hf ≠ 0) :
    nilssonOrder σ R θ₁ θ₂ f = HahnSeries.nilssonValReal (formalNilsson σ R θ₁ θ₂ f hf) := by
  rcases (isNilssonSector_iff.mp hf).2 with ⟨m, α, k, g, R', hR', hg, hrep⟩
  have heq := formalNilsson_eq_of_rep hθ hf hg hrep; rw [heq] at hne ⊢
  exact nilssonOrder_eq_nilssonValReal_of_rep hθ hR' hg hrep hne

/-! ### 2. Differentiation and Commutation with `dzFormalNilsson` -/

private lemma exists_deriv_nilsson_rep {σ : OnePoint ℂ} {R R' θ₁ θ₂ : ℝ} (hR' : R' ≤ R)
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (sectorSet σ R θ₁ θ₂))
    {m : ℕ} {α : Fin m → ℂ} {k : Fin m → ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ l, AnalyticAt ℂ (g l) 0)
    (hrep : ∀ w ∈ sectorStrip R' θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l) :
    ∃ (α' : Fin (m + m) → ℂ) (k' : Fin (m + m) → ℕ) (g' : Fin (m + m) → ℂ → ℂ) (R₁ : ℝ),
      R₁ ≤ R' ∧ (∀ l, AnalyticAt ℂ (g' l) 0) ∧
      formalNilssonOfData (m + m) α' k' g' = dzFormalNilsson σ (formalNilssonOfData m α k g) ∧
      (∀ w ∈ sectorStrip R₁ θ₁ θ₂,
        deriv f (sectorMap σ w) =
          ∑ l : Fin (m + m), g' l (Complex.exp w) * Complex.exp (α' l * w) * w ^ k' l) := by
  obtain ⟨δ, hδ, hdiff⟩ := exists_common_pos_of_finset (Finset.univ : Finset (Fin m))
    (fun l δ ↦ ∀ u : ℂ, ‖u‖ < δ → DifferentiableAt ℂ (g l) u)
    (fun _ _ _ _ hle h u hu ↦ h u (lt_of_lt_of_le hu hle))
    (fun l _ ↦ by
      rcases Metric.eventually_nhds_iff.mp (hg l).eventually_analyticAt with ⟨δ, hδ, hδ_an⟩
      exact ⟨δ, hδ, fun u hu ↦ (hδ_an (by simpa [dist_zero_right] using hu)).differentiableAt⟩)
  let R₁ := min R' (Real.log (δ / 2))
  let g1 : Fin m → ℂ → ℂ := fun l u ↦ u * deriv (g l) u + α l * g l u
  let g2 : Fin m → ℂ → ℂ := fun l u ↦ (k l : ℂ) * g l u
  have hg1 (l : Fin m) : AnalyticAt ℂ (g1 l) 0 :=
    (analyticAt_id.mul (hg l).deriv).add (analyticAt_const.mul (hg l))
  have hg2 (l : Fin m) : AnalyticAt ℂ (g2 l) 0 := analyticAt_const.mul (hg l)
  have hderiv_F : ∀ w ∈ sectorStrip R₁ θ₁ θ₂, deriv (fun w' ↦ f (sectorMap σ w')) w =
      ∑ l : Fin m, (g1 l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l +
        g2 l (Complex.exp w) * Complex.exp (α l * w) * w ^ (k l - 1)) := fun w hw ↦ by
    have hev : (fun w' ↦ f (sectorMap σ w')) =ᶠ[𝓝 w]
        fun w' ↦ ∑ l : Fin m, g l (Complex.exp w') * Complex.exp (α l * w') * w' ^ k l :=
      Filter.eventually_of_mem ((isOpen_sectorStrip R₁ θ₁ θ₂).mem_nhds hw) fun w' hw' ↦
        hrep w' (sectorStrip_mono (min_le_left _ _) hw')
    rw [hev.deriv_eq]
    refine (HasDerivAt.fun_sum fun l _ ↦ ?_).deriv
    have hcomp := (hdiff l (Finset.mem_univ l) (Complex.exp w)
      (norm_exp_lt_of_mem_strip hδ hw)).hasDerivAt.comp w (Complex.hasDerivAt_exp w)
    have hexp := ((hasDerivAt_id' w).const_mul (α l)).cexp
    refine ((hcomp.fun_mul hexp).fun_mul (hasDerivAt_pow (k l) w)).congr_deriv ?_
    dsimp [g1, g2, Function.comp_apply]; ring
  have heuler_form : formalNilssonOfData (m + m) (Fin.append α α)
      (Fin.append k (fun l ↦ k l - 1)) (Fin.append g1 g2) =
      HahnSeries.eulerDerivNilsson (formalNilssonOfData m α k g) := by
    rw [formalNilssonOfData_append, formalNilssonOfData_def, formalNilssonOfData_def,
      formalNilssonOfData_def, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ext n p
    simp only [Polynomial.coeff_add, HahnSeries.coeff_eulerDerivNilsson, Polynomial.coeff_monomial]
    by_cases hkl : k l = n
    · subst hkl
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), smul_zero, add_zero,
        eulerDerivHahn_hahnOfAnalyticAt (α l) (hg l)]
      rcases Nat.eq_zero_or_pos (k l) with h0 | hpos
      · simp [g1, g2, h0, hahnOfAnalyticAt_zero]
      · rw [Finsupp.single_eq_of_ne (by omega), add_zero]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hkl), Finsupp.single_eq_of_ne (Ne.symm hkl), map_zero,
        zero_add, zero_add]
      by_cases hkl1 : k l = n + 1
      · rw [show k l - 1 = n by omega, Finsupp.single_eq_same, hkl1, Finsupp.single_eq_same]
        dsimp [g2]; rw [hkl1, hahnOfAnalyticAt_const_mul]; push_cast; rfl
      · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (Ne.symm hkl1), smul_zero]
  let e_σ : ℂ := match σ with | some _ => -1 | none => 1
  let s_σ : ℂ := match σ with | some _ => 1 | none => -1
  have hdz_eq (P : HahnSeries.NilssonRing) : dzFormalNilsson σ P =
      Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex e_σ) s_σ) *
        HahnSeries.eulerDerivNilsson P := by
    cases σ with
    | coe σ₀ => exact dzFormalNilsson_some_apply σ₀ P
    | infty => exact dzFormalNilsson_none_apply P
  have hchain_sol : ∀ w ∈ sectorStrip R₁ θ₁ θ₂, deriv f (sectorMap σ w) =
      s_σ * Complex.exp (e_σ * w) * deriv (fun w' ↦ f (sectorMap σ w')) w := fun w hw ↦ by
    have hmem : sectorMap σ w ∈ sectorSet σ R θ₁ θ₂ :=
      mem_sectorSet.mpr ⟨w, sectorStrip_mono (le_trans (min_le_left _ _) hR') hw, rfl⟩
    cases σ with
    | coe σ₀ =>
      have hmap : HasDerivAt (sectorMap (σ₀ : OnePoint ℂ)) (Complex.exp w) w := by
        rw [show sectorMap (σ₀ : OnePoint ℂ) = fun w' ↦ σ₀ + Complex.exp w' from
          funext (sectorMap_coe σ₀)]; simpa using (Complex.hasDerivAt_exp w).const_add σ₀
      have hch := ((hf_an _ hmem).differentiableAt.hasDerivAt.comp w hmap).deriv
      change deriv f _ = 1 * Complex.exp (-1 * w) * deriv (f ∘ sectorMap (σ₀ : OnePoint ℂ)) w
      rw [hch, neg_one_mul, Complex.exp_neg, one_mul, mul_comm (deriv f _), ← mul_assoc,
        inv_mul_cancel₀ (Complex.exp_ne_zero w), one_mul]
    | infty =>
      have hmap : HasDerivAt (sectorMap (OnePoint.infty : OnePoint ℂ)) (-Complex.exp (-w)) w := by
        rw [show sectorMap (OnePoint.infty : OnePoint ℂ) = fun w' ↦ Complex.exp (-w') from
          funext sectorMap_infty]
        exact (hasDerivAt_neg' (x := w)).cexp.congr_deriv (by ring)
      have hch := ((hf_an _ hmem).differentiableAt.hasDerivAt.comp w hmap).deriv
      change deriv f _ = -1 * Complex.exp (1 * w) * deriv (f ∘ sectorMap OnePoint.infty) w
      rw [hch, one_mul, Complex.exp_neg]; have hne := Complex.exp_ne_zero w; field_simp [hne]
  refine ⟨Fin.append (fun l ↦ α l + e_σ) (fun l ↦ α l + e_σ), Fin.append k (fun l ↦ k l - 1),
    Fin.append (fun l u ↦ s_σ * g1 l u) (fun l u ↦ s_σ * g2 l u), R₁, min_le_left _ _,
    analyticAt_append (fun l ↦ analyticAt_const.mul (hg1 l)) (fun l ↦ analyticAt_const.mul (hg2 l)),
    ?_, fun w hw ↦ ?_⟩
  · rw [hdz_eq, ← heuler_form]
    simp only [formalNilssonOfData_def, Finset.mul_sum, Polynomial.C_mul_monomial]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [single_mul_hahnOfAnalyticAt, ← hahnOfAnalyticAt_const_mul]; congr 1
    refine Fin.addCases (fun _ ↦ by simp only [Fin.append_left])
      (fun _ ↦ by simp only [Fin.append_right]) l
  · rw [hchain_sol w hw, hderiv_F w hw, Finset.mul_sum, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show Complex.exp ((α l + e_σ) * w) = Complex.exp (e_σ * w) * Complex.exp (α l * w) by
        rw [← Complex.exp_add]; congr 1; ring]; ring

/-- Closure of `IsNilssonSector` under complex differentiation `deriv`. -/
theorem isNilssonSector_deriv {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) : IsNilssonSector σ R θ₁ θ₂ (deriv f) := by
  rcases isNilssonSector_iff.mp hf with ⟨han, m, α, k, g, R', hR', hg, hrep⟩
  obtain ⟨α', k', g', R₁, hR₁, hg', _, hrep'⟩ := exists_deriv_nilsson_rep hR' han hg hrep
  exact isNilssonSector_iff.mpr
    ⟨fun z hz ↦ (han z hz).deriv, m + m, α', k', g', R₁, le_trans hR₁ hR', hg', hrep'⟩

/-- `formalNilsson` intertwines `deriv` with `dzFormalNilsson σ` when `θ₁ < θ₂`. -/
theorem formalNilsson_deriv {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) :
    formalNilsson σ R θ₁ θ₂ (deriv f) (isNilssonSector_deriv hf) =
      dzFormalNilsson σ (formalNilsson σ R θ₁ θ₂ f hf) := by
  rcases (isNilssonSector_iff.mp hf).2 with ⟨m, α, k, g, R', hR', hg, hrep⟩
  obtain ⟨_, _, _, _, _, hg', hform', hrep'⟩ :=
    exists_deriv_nilsson_rep hR' hf.analyticOnNhd hg hrep
  rw [formalNilsson_eq_of_rep hθ (isNilssonSector_deriv hf) hg' hrep', hform',
    ← formalNilsson_eq_of_rep hθ hf hg hrep]

/-- Closure of `IsNilssonSector` under iterated complex differentiation. -/
theorem isNilssonSector_iteratedDeriv {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) (n : ℕ) :
    IsNilssonSector σ R θ₁ θ₂ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih => simpa [iteratedDeriv_succ] using isNilssonSector_deriv ih

private lemma formalNilsson_congr {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f₁ f₂ : ℂ → ℂ} (h : f₁ = f₂)
    (hf₁ : IsNilssonSector σ R θ₁ θ₂ f₁) (hf₂ : IsNilssonSector σ R θ₁ θ₂ f₂) :
    formalNilsson σ R θ₁ θ₂ f₁ hf₁ = formalNilsson σ R θ₁ θ₂ f₂ hf₂ := by subst h; rfl

/-- `formalNilsson` intertwines `iteratedDeriv n` with `(dzFormalNilsson σ)^[n]` (`θ₁ < θ₂`). -/
theorem formalNilsson_iteratedDeriv {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) (n : ℕ) :
    formalNilsson σ R θ₁ θ₂ (iteratedDeriv n f) (isNilssonSector_iteratedDeriv hf n) =
      (dzFormalNilsson σ)^[n] (formalNilsson σ R θ₁ θ₂ f hf) := by
  induction n with
  | zero => exact formalNilsson_congr iteratedDeriv_zero _ hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, ← formalNilsson_deriv hθ]
    exact formalNilsson_congr iteratedDeriv_succ _ _

/-! ### 3. Operator Transfer and Row-Operator Relations -/

private lemma exists_nilsson_rep_evalRatFunc (σ : OnePoint ℂ) (r : RatFunc ℂ) (R θ₁ θ₂ : ℝ) :
    ∃ (d : ℤ) (g : ℂ → ℂ) (R' : ℝ), R' ≤ R ∧ AnalyticAt ℂ g 0 ∧
      HahnSeries.laurentToComplexHahn (laurentAt σ r) = hahnOfAnalyticAt (d : ℂ) g ∧
      (∀ w ∈ sectorStrip R' θ₁ θ₂,
        r.denom.eval (sectorMap σ w) ≠ 0 ∧
        evalRatFunc r (sectorMap σ w) = g (Complex.exp w) * Complex.exp ((d : ℂ) * w)) := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, fun _ ↦ 0, R, le_rfl, analyticAt_const, by simp [hahnOfAnalyticAt_zero],
      fun _ _ ↦ by simp⟩
  set p := r.num; set q := r.denom; have hq0 : q ≠ 0 := r.denom_ne_zero
  have hr_mul : r * algebraMap ℂ[X] (RatFunc ℂ) q = algebraMap ℂ[X] (RatFunc ℂ) p := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hq0)
  cases σ with
  | coe σ₀ =>
    set mq := q.rootMultiplicity σ₀ with hmq_def
    obtain ⟨q₁, hq_eq, hq₁_ndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 σ₀
    have hq₁_eval : q₁.eval σ₀ ≠ 0 := fun h0 ↦ hq₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    let g : ℂ → ℂ := fun u ↦ p.eval (σ₀ + u) / q₁.eval (σ₀ + u)
    have hshift_an (s : ℂ[X]) : AnalyticAt ℂ (fun u ↦ s.eval (σ₀ + u)) 0 :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) s) (σ₀ + 0) trivial).comp
        (analyticAt_const.add analyticAt_id)
    have hg_an : AnalyticAt ℂ g 0 := (hshift_an p).div (hshift_an q₁) (by simpa using hq₁_eval)
    have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), q₁.eval (σ₀ + u) ≠ 0 :=
      (hshift_an q₁).continuousAt.eventually_ne (by simpa using hq₁_eval)
    rcases Metric.eventually_nhds_iff.mp hnear with ⟨δ, hδ, hδ_ne⟩
    refine ⟨-(mq : ℤ), g, min R (Real.log (δ / 2)), min_le_left _ _, hg_an, ?_, ?_⟩
    · have hq_hahn : HahnSeries.laurentToComplexHahn
          (RatFunc.laurentAtFinite σ₀ (algebraMap ℂ[X] (RatFunc ℂ) q)) =
          hahnOfAnalyticAt (mq : ℂ) (fun u ↦ q₁.eval (σ₀ + u)) := by
        have hq_alg : algebraMap ℂ[X] (RatFunc ℂ) q =
            (RatFunc.X - RatFunc.C σ₀) ^ mq * algebraMap ℂ[X] (RatFunc ℂ) q₁ := by
          conv_lhs => rw [hq_eq, ← hmq_def]; simp
        rw [hq_alg, map_mul, map_pow, RatFunc.laurentAtFinite_X_sub_C, map_mul, map_pow,
          HahnSeries.laurentToComplexHahn_single, HahnSeries.single_pow, one_pow,
          ← hahnOfAnalyticAt_polynomial_shift,
          show mq • HahnSeries.intToLexComplex 1 = HahnSeries.toLexComplex (mq : ℂ) by
            rw [← map_nsmul, nsmul_eq_mul, mul_one]; ext <;> simp,
          single_mul_hahnOfAnalyticAt, zero_add, one_smul]
      have hq_ne : HahnSeries.laurentToComplexHahn
          (RatFunc.laurentAtFinite σ₀ (algebraMap ℂ[X] (RatFunc ℂ) q)) ≠ 0 := fun h0 ↦
        RatFunc.algebraMap_ne_zero hq0 <| RatFunc.laurentAtFinite_injective σ₀ <| by
          rw [map_zero]; exact HahnSeries.laurentToComplexHahn_injective (by rw [h0, map_zero])
      refine mul_right_cancel₀ hq_ne ?_
      rw [show (σ₀ : OnePoint ℂ) = some σ₀ from rfl, laurentAt_some,
        ← map_mul, ← map_mul, hr_mul, hq_hahn, ← hahnOfAnalyticAt_mul _ _ hg_an (hshift_an q₁),
        show (((-(mq : ℤ) : ℤ) : ℂ)) + (mq : ℂ) = 0 by push_cast; ring,
        ← hahnOfAnalyticAt_polynomial_shift σ₀ p]
      exact (hahnOfAnalyticAt_congr_nhds 0 (hnear.mono fun u hu ↦ div_mul_cancel₀ _ hu)).symm
    · intro w hw
      have hq₁_w := hδ_ne (by simpa [dist_zero_right] using norm_exp_lt_of_mem_strip hδ hw)
      have hq_w : q.eval (σ₀ + Complex.exp w) =
          Complex.exp w ^ mq * q₁.eval (σ₀ + Complex.exp w) := by
        conv_lhs => rw [hq_eq, ← hmq_def]; simp
      refine ⟨by rw [sectorMap_coe, hq_w]
                 exact mul_ne_zero (pow_ne_zero mq (Complex.exp_ne_zero w)) hq₁_w, ?_⟩
      rw [sectorMap_coe, evalRatFunc_def, hq_w]; dsimp [p, g]
      rw [show Complex.exp (((-(mq : ℤ) : ℤ) : ℂ) * w) = (Complex.exp w ^ mq)⁻¹ by
        push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul]]; ring
  | infty =>
    set dp := p.natDegree; set dq := q.natDegree
    let rev (s : ℂ[X]) : ℂ[X] :=
      ∑ i ∈ Finset.range (s.natDegree + 1), Polynomial.monomial (s.natDegree - i) (s.coeff i)
    have hqrev_ne : (rev q).eval 0 ≠ 0 := by
      have h0 : (rev q).eval 0 = q.leadingCoeff := by
        dsimp [rev]
        rw [show Polynomial.eval 0 _ = ∑ i ∈ Finset.range (dq + 1),
            (Polynomial.monomial (dq - i) (q.coeff i)).eval 0 from
              map_sum (Polynomial.evalRingHom 0) _ _, Finset.sum_range_succ,
          Finset.sum_eq_zero (fun x hx ↦ by
            rw [Polynomial.eval_monomial,
              zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hx)), mul_zero]),
          zero_add, Nat.sub_self, Polynomial.eval_monomial, pow_zero, mul_one,
          Polynomial.coeff_natDegree]
      exact h0 ▸ Polynomial.leadingCoeff_ne_zero.mpr hq0
    let g : ℂ → ℂ := fun u ↦ (rev p).eval u / (rev q).eval u
    have hrev_an (s : ℂ[X]) : AnalyticAt ℂ (fun u ↦ (rev s).eval u) 0 :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (rev s)) 0 trivial
    have hg_an : AnalyticAt ℂ g 0 := (hrev_an p).div (hrev_an q) hqrev_ne
    have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), (rev q).eval u ≠ 0 :=
      (hrev_an q).continuousAt.eventually_ne hqrev_ne
    rcases Metric.eventually_nhds_iff.mp hnear with ⟨δ, hδ, hδ_ne⟩
    refine ⟨(dq : ℤ) - (dp : ℤ), g, min R (Real.log (δ / 2)), min_le_left _ _, hg_an, ?_, ?_⟩
    · have hq_ne : HahnSeries.laurentToComplexHahn
          (RatFunc.laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) q)) ≠ 0 := fun h0 ↦
        RatFunc.algebraMap_ne_zero hq0 <| RatFunc.laurentAtInfty_injective <| by
          rw [map_zero]; exact HahnSeries.laurentToComplexHahn_injective (by rw [h0, map_zero])
      refine mul_right_cancel₀ hq_ne ?_
      rw [show (OnePoint.infty : OnePoint ℂ) = none from rfl, laurentAt_none,
        ← map_mul, ← map_mul, hr_mul, ← hahnOfAnalyticAt_polynomial_rev q,
        ← hahnOfAnalyticAt_mul _ _ hg_an (hrev_an q), ← hahnOfAnalyticAt_polynomial_rev p,
        show (((dq : ℤ) - (dp : ℤ) : ℤ) : ℂ) + (-(dq : ℤ) : ℂ) = (-(dp : ℤ) : ℂ) by
          push_cast; ring]
      exact (hahnOfAnalyticAt_congr_nhds _ (hnear.mono fun u hu ↦ div_mul_cancel₀ _ hu)).symm
    · have hrev_eval (s : ℂ[X]) (w : ℂ) : s.eval (Complex.exp (-w)) =
          (rev s).eval (Complex.exp w) * Complex.exp (-(s.natDegree : ℂ) * w) := by
        rw [Polynomial.eval_eq_sum_range,
          show (rev s).eval (Complex.exp w) = ∑ i ∈ Finset.range (s.natDegree + 1),
            (Polynomial.monomial (s.natDegree - i) (s.coeff i)).eval (Complex.exp w) from
            map_sum (Polynomial.evalRingHom (Complex.exp w)) _ _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ s.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.eval_monomial, mul_assoc]; congr 1
        rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1; rw [Nat.cast_sub hi_le]; ring
      intro w hw
      have hqrev_w := hδ_ne (by simpa [dist_zero_right] using norm_exp_lt_of_mem_strip hδ hw)
      refine ⟨by rw [sectorMap_infty, hrev_eval q w]
                 exact mul_ne_zero hqrev_w (Complex.exp_ne_zero _), ?_⟩
      rw [sectorMap_infty, evalRatFunc_def, hrev_eval p w, hrev_eval q w, mul_div_mul_comm]
      dsimp [g]; congr 1; rw [← Complex.exp_sub]; congr 1; push_cast; ring

/-- **Analytic-to-formal operator annihilation transfer**: if `L : ComplexRatDiffOp` annihilates
`f` on `sectorSet σ R θ₁ θ₂` (`θ₁ < θ₂`), then its local formal operator at `σ` annihilates
`formalNilsson σ R θ₁ θ₂ f hf`. -/
theorem formalAnnihilates_of_annihilatesOn {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    {L : ComplexRatDiffOp} {f : ℂ → ℂ} (hf : IsNilssonSector σ R θ₁ θ₂ f)
    (hann : AnnihilatesOn L (sectorSet σ R θ₁ θ₂) f) :
    ∑ k ∈ Finset.range (L.natDegree + 1),
      HahnSeries.laurentToNilsson (laurentAt σ (L.coeff k)) *
        (dzFormalNilsson σ)^[k] (formalNilsson σ R θ₁ θ₂ f hf) = 0 := by
  have hsum_rep : ∀ N : ℕ, ∃ (m : ℕ) (α : Fin m → ℂ) (kp : Fin m → ℕ) (g : Fin m → ℂ → ℂ)
      (R' : ℝ), R' ≤ R ∧ (∀ l, AnalyticAt ℂ (g l) 0) ∧
      formalNilssonOfData m α kp g = ∑ k ∈ Finset.range N,
          HahnSeries.laurentToNilsson (laurentAt σ (L.coeff k)) *
            (dzFormalNilsson σ)^[k] (formalNilsson σ R θ₁ θ₂ f hf) ∧
      (∀ w ∈ sectorStrip R' θ₁ θ₂, (∀ k < N, (L.coeff k).denom.eval (sectorMap σ w) ≠ 0) ∧
        (∑ k ∈ Finset.range N,
            evalRatFunc (L.coeff k) (sectorMap σ w) * iteratedDeriv k f (sectorMap σ w)) =
          ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ kp l) := fun N ↦ by
    induction N with
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, R, le_rfl, fun l ↦ l.elim0,
        by simp [formalNilssonOfData_def],
        fun _ _ ↦ ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, by simp⟩⟩
    | succ N ih =>
      obtain ⟨m₁, α₁, k₁, g₁, R₁, hR₁, hg₁, hform₁, hrep₁⟩ := ih
      have hfN := isNilssonSector_iteratedDeriv hf N
      rcases (isNilssonSector_iff.mp hfN).2 with ⟨m₂, α₂, k₂, g₂, Rf, _, hg₂, hrepf⟩
      have hformN := formalNilsson_eq_of_rep hθ hfN hg₂ hrepf
      rw [formalNilsson_iteratedDeriv hθ hf N] at hformN
      obtain ⟨dc, gc, Rc, _, hgc, hgc_hahn, hrepc⟩ :=
        exists_nilsson_rep_evalRatFunc σ (L.coeff N) R θ₁ θ₂
      refine ⟨m₁ + m₂, Fin.append α₁ (fun l ↦ (dc : ℂ) + α₂ l), Fin.append k₁ k₂,
        Fin.append g₁ (fun l u ↦ gc u * g₂ l u), min R₁ (min Rc Rf),
        le_trans (min_le_left _ _) hR₁,
        analyticAt_append hg₁ (fun l ↦ hgc.mul (hg₂ l)), ?_, fun w hw ↦ ?_⟩
      · rw [formalNilssonOfData_append, hform₁, Finset.sum_range_succ,
          HahnSeries.laurentToNilsson_apply, hgc_hahn, hformN, formalNilssonOfData_def,
          formalNilssonOfData_def, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [Polynomial.C_mul_monomial, hahnOfAnalyticAt_mul (dc : ℂ) (α₂ l) hgc (hg₂ l)]
      · obtain ⟨hden₁, hsum₁⟩ := hrep₁ w (sectorStrip_mono (min_le_left _ _) hw)
        obtain ⟨hden₂, hval⟩ :=
          hrepc w (sectorStrip_mono (le_trans (min_le_right _ _) (min_le_left _ _)) hw)
        refine ⟨fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hden₁ k) (fun h ↦ h ▸ hden₂),
          ?_⟩
        rw [Finset.sum_range_succ, hsum₁, hval,
          hrepf w (sectorStrip_mono (le_trans (min_le_right _ _) (min_le_right _ _)) hw),
          Finset.mul_sum, Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_mul, Complex.exp_add]; ring
  obtain ⟨m, α, kp, g, R', hR', hg, hform, hrep⟩ := hsum_rep (L.natDegree + 1)
  rw [← hform]
  refine (formalNilssonOfData_eq_zero_iff (σ := σ) (f := evalComplexRatDiffOp L f) hθ hg
    (fun w hw ↦ by rw [evalComplexRatDiffOp_def]; exact (hrep w hw).2)).mpr
      ⟨R', le_rfl, fun w hw ↦ annihilatesOn_iff.mp hann (sectorMap σ w)
        (mem_sectorSet.mpr ⟨w, sectorStrip_mono hR' hw, rfl⟩)
        fun k hk ↦ (hrep w hw).1 k (Nat.lt_succ_of_le hk)⟩

/-- Formal `K`-linear derivation `RatFunc.deriv` on `RatFunc K`. -/
noncomputable def ratFuncDeriv (K : Type*) [Field K] :
    Derivation K (RatFunc K) (RatFunc K) where
  toFun := RatFunc.deriv
  map_add' := RatFunc.deriv_add
  map_smul' := RatFunc.deriv_smul
  map_one_eq_zero' := RatFunc.deriv_one
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, RatFunc.deriv_mul]; ring

/-- Unapplied definitional equality for `ratFuncDeriv`. -/
theorem ratFuncDeriv_def (K : Type*) [Field K] : ⇑(ratFuncDeriv K) = RatFunc.deriv := by rfl

/-- Evaluation of `ratFuncDeriv` on a rational function. -/
@[simp, grind =]
theorem ratFuncDeriv_apply (K : Type*) [Field K] (r : RatFunc K) :
    ratFuncDeriv K r = RatFunc.deriv r := by rfl

private lemma evalRatFunc_eq_evalFun (r : RatFunc ℂ) (z : ℂ) :
    evalRatFunc r z = RatFunc.evalFun r z := by rw [evalRatFunc_def, RatFunc.evalFun_def]

private lemma denom_sum_eval_ne_zero {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ) {z : ℂ}
    (h : ∀ i ∈ s, (f i).denom.eval z ≠ 0) : (∑ i ∈ s, f i).denom.eval z ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact RatFunc.denom_add_eval_ne_zero (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma evalRatFunc_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ) {z : ℂ}
    (h : ∀ i ∈ s, (f i).denom.eval z ≠ 0) :
    evalRatFunc (∑ i ∈ s, f i) z = ∑ i ∈ s, evalRatFunc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalRatFunc_eq_evalFun,
      RatFunc.evalFun_add (h a (Finset.mem_insert_self a s))
        (denom_sum_eval_ne_zero s f fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ← evalRatFunc_eq_evalFun, ← evalRatFunc_eq_evalFun,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- **Row-operator relation to scalar operator annihilation**: a linear relation of order `r` under
`Derivation.rowOp (ratFuncDeriv ℂ) A` on `S : Fin N → ℂ[X]` produces a monic annihilating
differential operator `∂^r - ∑ k, a_k ∂^k` for `remFn S Y` on `U`. -/
theorem annihilatesOn_of_rowOp_relation {N r : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) {U : Set ℂ} (hU : IsOpen U)
    {Y : ℂ → Fin N → ℂ} (hY : IsAnalyticVecSolution A U Y)
    (S : Fin N → Polynomial ℂ) (a : Fin r → RatFunc ℂ)
    (hrel : (Derivation.rowOp (ratFuncDeriv ℂ) A)^[r]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) =
      ∑ k : Fin r, a k • (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k.val]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) :
    AnnihilatesOn
      (TauCeti.OreExtension.X ^ r -
        ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val)
      U (remFn S Y) := by
  have hY' := isAnalyticVecSolution_iff.mp hY
  let v : ℕ → Fin N → RatFunc ℂ := fun k ↦
    (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k] (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))
  have hv_succ (k : ℕ) (j : Fin N) :
      v (k + 1) j = RatFunc.deriv (v k j) + ∑ i : Fin N, v k i * A i j := by
    change (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k + 1] _ j = _
    rw [Function.iterate_succ_apply', Derivation.rowOp_apply, ratFuncDeriv_apply]
  have hv_prop : ∀ k : ℕ, (∀ z ∈ U, ∀ i : Fin N, (v k i).denom.eval z ≠ 0) ∧
      (∀ z ∈ U, iteratedDeriv k (remFn S Y) z = ∑ i : Fin N, evalRatFunc (v k i) z * Y z i) := by
    intro k; induction k with
    | zero =>
      exact ⟨fun _ _ _ ↦ by simp [v], fun _ _ ↦ by simp [v, remFn_apply, iteratedDeriv_zero]⟩
    | succ k ih =>
      obtain ⟨hden_k, heval_k⟩ := ih
      have hdm (z : ℂ) (hz : z ∈ U) (i j : Fin N) : (v k i * A i j).denom.eval z ≠ 0 :=
        RatFunc.denom_mul_eval_ne_zero (hden_k z hz i) (hY'.1 z hz i j)
      refine ⟨fun z hz j ↦ by
        rw [hv_succ]
        exact RatFunc.denom_add_eval_ne_zero (RatFunc.denom_deriv_eval_ne_zero (hden_k z hz j))
          (denom_sum_eval_ne_zero Finset.univ _ fun i _ ↦ hdm z hz i j), fun z hz ↦ ?_⟩
      have hev : iteratedDeriv k (remFn S Y) =ᶠ[𝓝 z]
          fun w ↦ ∑ i : Fin N, evalRatFunc (v k i) w * Y w i :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ heval_k w hw
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hterm (i : Fin N) : HasDerivAt (fun w ↦ evalRatFunc (v k i) w * Y w i)
          (evalRatFunc (RatFunc.deriv (v k i)) z * Y z i +
            evalRatFunc (v k i) z * ∑ j : Fin N, evalRatFunc (A i j) z * Y z j) z := by
        have h1 : HasDerivAt (evalRatFunc (v k i)) (evalRatFunc (RatFunc.deriv (v k i)) z) z := by
          rw [funext (evalRatFunc_eq_evalFun (v k i)), evalRatFunc_eq_evalFun]
          exact RatFunc.hasDerivAt_evalFun (hden_k z hz i)
        have h2 : HasDerivAt (fun w ↦ Y w i) (∑ j : Fin N, evalRatFunc (A i j) z * Y z j) z := by
          rw [← hY'.2.2 z hz i]; exact (hY'.2.1 i z hz).differentiableAt.hasDerivAt
        exact h1.mul h2
      rw [(HasDerivAt.fun_sum fun i _ ↦ hterm i).deriv, Finset.sum_add_distrib,
        show (∑ i : Fin N, evalRatFunc (v k i) z * ∑ j : Fin N, evalRatFunc (A i j) z * Y z j) =
          ∑ j : Fin N, (∑ i : Fin N, evalRatFunc (v k i) z * evalRatFunc (A i j) z) * Y z j by
            simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← add_mul]; congr 1; symm
      rw [hv_succ, evalRatFunc_eq_evalFun,
        RatFunc.evalFun_add (RatFunc.denom_deriv_eval_ne_zero (hden_k z hz j))
          (denom_sum_eval_ne_zero Finset.univ _ fun i _ ↦ hdm z hz i j),
        ← evalRatFunc_eq_evalFun, ← evalRatFunc_eq_evalFun,
        evalRatFunc_sum Finset.univ _ fun i _ ↦ hdm z hz i j]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [evalRatFunc_eq_evalFun, RatFunc.evalFun_mul (hden_k z hz i) (hY'.1 z hz i j),
          ← evalRatFunc_eq_evalFun, ← evalRatFunc_eq_evalFun]
  let L₀ : ComplexRatDiffOp :=
    TauCeti.OreExtension.X ^ r -
      ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val
  have hcoeff (n : ℕ) : L₀.coeff n =
      if n = r then (1 : RatFunc ℂ) else if h : n < r then -(a ⟨n, h⟩) else 0 := by
    dsimp [L₀]
    rw [TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.X_pow_eq_monomial,
      TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.finsetSum_coeff]
    have hsum : (∑ k : Fin r, ((TauCeti.OreExtension.C (a k) *
          TauCeti.OreExtension.X ^ k.val : ComplexRatDiffOp).coeff n)) =
        if h : n < r then a ⟨n, h⟩ else 0 := by
      simp_rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨n, h⟩]
        · simp
        · exact fun k _ hne ↦ by simp [show k.val ≠ n from fun e ↦ hne (Fin.ext e)]
        · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.val ≠ n from fun e ↦ h (e ▸ k.isLt)]
    rw [hsum]
    by_cases h1 : n = r
    · subst h1; simp
    · have h1' : r ≠ n := Ne.symm h1; by_cases h2 : n < r <;> simp [h1, h1', h2]
  have hdeg : L₀.natDegree = r := le_antisymm
    (TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ by
      rw [hcoeff i]; simp [Nat.ne_of_gt hi, Nat.not_lt.mpr hi.le])
    (TauCeti.OreExtension.le_natDegree_of_ne_zero (by rw [hcoeff r]; simp))
  rw [annihilatesOn_iff]; intro z hz hden_L
  change evalComplexRatDiffOp L₀ (remFn S Y) z = 0
  rw [evalComplexRatDiffOp_def, hdeg, Finset.sum_range_succ, hcoeff r]
  simp only [↓reduceIte, evalRatFunc_one, one_mul]
  have ha_den (k : Fin r) : (a k).denom.eval z ≠ 0 := by
    have hne := hden_L k.val (by rw [hdeg]; exact k.isLt.le)
    change (L₀.coeff k.val).denom.eval z ≠ 0 at hne
    rw [hcoeff k.val] at hne; simp only [Nat.ne_of_lt k.isLt, ↓reduceIte, k.isLt,
      ↓reduceDIte] at hne
    simpa using RatFunc.denom_neg_eval_ne_zero hne
  have hlow : (∑ k ∈ Finset.range r, evalRatFunc (L₀.coeff k) z * iteratedDeriv k (remFn S Y) z) =
      -(∑ k : Fin r, evalRatFunc (a k) z * iteratedDeriv k.val (remFn S Y) z) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k.val]; simp only [Nat.ne_of_lt k.isLt, ↓reduceIte, k.isLt, ↓reduceDIte]
    rw [evalRatFunc_eq_evalFun, RatFunc.evalFun_neg (ha_den k), ← evalRatFunc_eq_evalFun]; ring
  rw [hlow, (hv_prop r).2 z hz]
  have hr_sum : (∑ i : Fin N, evalRatFunc (v r i) z * Y z i) =
      ∑ k : Fin r, evalRatFunc (a k) z * iteratedDeriv k.val (remFn S Y) z := by
    have hvi (i : Fin N) : evalRatFunc (v r i) z =
        ∑ k : Fin r, evalRatFunc (a k) z * evalRatFunc (v k.val i) z := by
      have hrel_i : v r i = ∑ k : Fin r, a k * v k.val i := by
        simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hrel i
      rw [hrel_i, evalRatFunc_sum Finset.univ _ fun k _ ↦
        RatFunc.denom_mul_eval_ne_zero (ha_den k) ((hv_prop k.val).1 z hz i)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [evalRatFunc_eq_evalFun, RatFunc.evalFun_mul (ha_den k) ((hv_prop k.val).1 z hz i),
          ← evalRatFunc_eq_evalFun, ← evalRatFunc_eq_evalFun]
    simp_rw [hvi, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hv_prop k.val).2 z hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hr_sum, neg_add_cancel]

end PaperLib.SiegelShidlovsky
